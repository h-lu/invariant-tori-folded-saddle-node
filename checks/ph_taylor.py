"""Validated Taylor steps and local variational equations for the PH layer."""

from dataclasses import dataclass

from flint import acb, arb, arb_series, ctx

from ph_field import val

# The step is a dyadic fraction of the (variable) final time T.
TICKS = 1 << 26


@dataclass(frozen=True)
class Rule:
    bits: int = 208
    degree: int = 53
    radius: int = 7


def require(condition, message):
    """All proof tests run also with the interpreter's -O flag."""
    if not condition:
        raise ArithmeticError(message)


def plusminus(bound):
    return arb(0, bound.abs_upper())


def complex_box(x, d):
    width = plusminus(d)
    return acb(x + width, width)


def tube(field, state, U, p, T, V, remaining, rule):
    """Picard bounds in complex time, Cauchy tails, and real crossing test."""
    c, r = state[:2]
    d = arb("1e-7")
    widths = ((c + field.kc / 4) / 9, arb(1) / 50, arb(1) / 10000, arb(1) / 10000)
    C, R, W, P = [complex_box(y, width)
                  for y, width in zip([c, r, U, p], widths)]
    E = complex_box(arb(0), d)
    (f, g, l, a, b), l1 = field.values(C, R, W, P, V)
    rhs = (f + E * a, g, E * a, E * b)
    bounds = [v.abs_upper() for v in rhs]
    out = (C, R, l + E * l1, a, b)
    require(all(v.is_finite() for v in (*rhs, *out)), "singular complex tube")
    # The floating-point guess only selects an integer. The following
    # inequalities on Arb balls certify that many ticks.
    limits = [(w - d) / (T * rule.radius * v) for w, v in zip(widths, bounds)]
    guess = int(0.99 * min(float(x) for x in limits) * TICKS)
    ticks = min(remaining, guess)
    require(ticks >= 1, "empty step")
    h = T * ticks / TICKS
    require(all(d + rule.radius * h * v < w for v, w in zip(bounds, widths)),
            "failed Picard inclusion")
    sup = [v.abs_upper() for v in out]
    sizes = sup[:2] + [rule.radius * h * q for q in sup[2:]]
    tails = [s / ((rule.radius - 1) * rule.radius ** rule.degree) for s in sizes]
    # A change of final time contributes the vector field times dh.
    rates = bounds[:2] + sup[2:]
    c_range = c + plusminus(h * bounds[0])
    r_range = r + plusminus(h * bounds[1])
    require(c_range > 0 and r_range > 0 and r_range < 1, "nonphysical orbit")
    sign = 0
    if c_range.overlaps(field.section):
        at_section, _ = field.fast(field.section, r_range, U, field.release_factor(p))
        require(at_section > 0 or at_section < 0, "ambiguous intersection")
        sign = 1 if at_section > 0 else -1
    return ticks, h, tails, d, rates, sign, c_range, r_range


def fundamental(jac, h):
    """Taylor coefficients of the 2x2 fast fundamental matrix S."""
    cap = ctx.cap
    a, b = jac[0][:2]
    c, d = jac[1][:2]
    u, v, w, z = (arb_series([t]) for t in (1, 0, 0, 1))
    try:
        for j in range(1, cap):
            ctx.cap = j
            mul = h / j
            u[j] = mul * (a * u + b * w)[j - 1]
            v[j] = mul * (a * v + b * z)[j - 1]
            w[j] = mul * (c * u + d * w)[j - 1]
            z[j] = mul * (c * v + d * z)[j - 1]
    finally:
        ctx.cap = cap
    return u, v, w, z


def local_derivatives(field, state, U, p, V, h, d, tails, direction):
    """D of the five step outputs, a fast D^2[v,v] and the eps partial.

    The last three outputs are increments. The input columns of D are
    c, r, U, p. The direction v is a ball pair carried from the previous
    steps. Cauchy bounds apply to the exact step as a function of these
    inputs, so the linear equations only need to compute Taylor jets.
    """
    (c, r, _, ia, ib), l1 = field.series(*state[:2], U, p, V, h)
    jac, hess = field.spatial(c, r, U, p)
    u, v, w, z = fundamental(jac, h)
    invdet = 1 / (u * z - v * w)

    def forced(f, g):
        A = (h * invdet * (z * f - v * g)).integral()
        B = (h * invdet * (u * g - w * f)).integral()
        return u * A + v * B, w * A + z * B

    def column(x, y, forcing, tail_factor):
        q = [x, y]
        for row, extra in zip(jac[2:], forcing):
            q.append((h * (row[0] * x + row[1] * y + extra)).integral())
        return [val(s) + plusminus(t * tail_factor) for s, t in zip(q, tails)]

    cols = [column(u, w, (0, 0, 0), 1 / d),
            column(v, z, (0, 0, 0), 1 / d)]
    for k in (2, 3):
        xy = forced(jac[0][k], 0)
        cols.append(column(*xy, [row[k] for row in jac[2:]], 1 / d))
    matrix = list(zip(*cols))

    X = direction[0] * u + direction[1] * v
    Y = direction[0] * w + direction[1] * z
    X2, XY, Y2 = X * X, 2 * X * Y, Y * Y
    second_force = [cc * X2 + cr * XY + rr * Y2 for cc, cr, rr in hess]
    xy = forced(*second_force[:2])
    norm = sum(abs(q) for q in direction)
    second = column(*xy, second_force[2:], 2 * norm * norm / (d * d))

    # U_eps and p_eps are the local slow integrals, for fixed input.
    # The additional c force A is evaluated before integrating.
    extra = [row[2] * ia + row[3] * ib for row in jac]
    extra[2] += l1
    xy = forced(extra[0] + field.values(c, r, U, p, V)[0][3], 0)
    eps = column(*xy, extra[2:], 1 / d)
    return matrix, second, eps
