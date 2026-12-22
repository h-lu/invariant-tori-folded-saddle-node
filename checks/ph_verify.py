"""Computer-assisted verification for the two specified PH systems.

Run with python3 checks/ph_verify.py. Only python-flint is required.
All proof checks use outward-rounded balls. Strings in CENTRES specify exact
decimals, and no approximate solver or previously computed orbit is needed.
"""

import argparse

from flint import arb, arb_mat, ctx

from ph_field import Field, val
from ph_taylor import (
    Rule, TICKS, local_derivatives, plusminus, require, tube,
)

# Initial r on c=1/5, U, p, T, V in this order.
CENTRES = {
    "0.4": (
        "0.789596289430824284951299206539426569265821444",
        "0.679697312365731869413959526265041821766248167",
        "0.515049963922166337598626173887268807342070775",
        "22.568925584312732493482988509149374879923942300",
        "0.092639363831160419140734523029418098075279974",
    ),
    "0.05": (
        "0.711940576988976213776791230451402173493194382",
        "2.321349086927259507139072669437510843825500730",
        "0.147390767436658352262637745663961584081351647",
        "19.146409828208781516443038663610840910731681679",
        "0.129010682076415623811774884964429045690717136",
    ),
}
BOX_RADIUS = "1e-27"

# Strictly enclosing decimal endpoints used in the paper. Both runs test
# the same closed cube. A different Taylor order and time disk give a
# different step partition in the refined calculation.
BOUNDS = {
    "0.4": {
        "normal_drift": ("-4.302", "-4.301"),
        "curvature": ("-0.000603", "-0.000602"),
        "a": ("7139.69", "7139.70"),
        "e": ("-72662", "-72661"),
        "beta": ("-16.542", "-16.541"),
        "gamma": ("-1248.87", "-1248.86"),
        "eta": ("-0.01216", "-0.01215"),
        "rho": ("121.30", "121.31"),
        "L": ("-0.079983", "-0.079982"),
        "S_eps": ("-1527.01", "-1527.00"),
        "V1": ("12.45196", "12.45197"),
    },
    "0.05": {
        "normal_drift": ("-31.268", "-31.267"),
        "curvature": ("-0.01089", "-0.01088"),
        "a": ("2872.47", "2872.48"),
        "e": ("-689447", "-689446"),
        "beta": ("-9.647", "-9.646"),
        "gamma": ("118.67", "118.68"),
        "eta": ("0.00515", "0.00516"),
        "rho": ("212.66", "212.67"),
        "L": ("-0.107628", "-0.107627"),
        "S_eps": ("-1353.28", "-1353.27"),
        "V1": ("6.31802", "6.31803"),
    },
}


def dot(row, col):
    require(len(row) == len(col), "dot product dimensions")
    return sum((x * y for x, y in zip(row, col)), arb(0))


def maxabs(arr):
    require(all(v.is_finite() for v in arr), "nonfinite enclosure")
    return max(v.abs_upper() for v in arr)


def col(arr):
    return arb_mat([[x] for x in arr])


def advance(field, centre, box, point, state, jets, remaining, rule):
    """Propagate point and whole-box enclosures with a common step length."""
    _, U, p, T, V = box
    _, U0, p0, T0, V0 = centre
    ticks, h, tails, d, rates, sign, cs, rs = tube(
        field, state, U, p, T, V, remaining, rule)
    h0 = T0 * ticks / TICKS
    base = [x.mid() for x in point[:2]]
    require(all(x.contains(y) for x, y in zip(state, point)), "centre not covered")
    polys, _ = field.series(*base, U0, p0, V0, h0)
    reference = [val(x) + plusminus(t) for x, t in zip(polys, tails)]
    direction = (jets[0][0], jets[1][0])
    mat, second, eps = local_derivatives(field, state, U, p, V, h, d, tails, direction)

    # Use the differential at the step, not a product of interval estimates
    # for individual elementary operations on the initial data.
    point_diff = [q - b for q, b in zip(point, base)]
    state_diff = [q - b for q, b in zip(state, base)] + [U - U0, p - p0]
    dV = (0, 0, 0, h * field.scale * field.stimulus, h * field.scale_p)
    new_point = []
    new_state = []
    for i, row in enumerate(mat):
        z0 = reference[i] + dot(row[:2], point_diff)
        z = (reference[i] + dot(row, state_diff)
             + dV[i] * (V - V0) + plusminus(rates[i] * (h - h0)))
        if i >= 2:
            z0 += point[i]
            z += state[i]
        new_point.append(z0)
        new_state.append(z.union(z0))

    # Columns r0, U, p, r0 r0 and eps. The eps column accounts for the
    # accumulated changes of U and p at the entrance to this step.
    new_jets = []
    for i, row in enumerate(mat):
        force = (0, row[2], row[3], second[i],
                 eps[i] + row[2] * state[3] + row[3] * state[4])
        new_jets.append([row[0] * jets[0][j] + row[1] * jets[1][j] +
                         force[j] + (jets[i][j] if i >= 2 else 0)
                         for j in range(5)])
    return ticks, new_point, new_state, new_jets, sign, cs, rs


def enclose(K, rule, progress=False):
    """Q at the exact centre, and five derivative arrays on the box."""
    field = Field(K)
    centre = list(map(arb, CENTRES[K]))
    radius = arb(BOX_RADIUS)
    box = [x + plusminus(radius) for x in centre]
    point = [field.section, centre[0], arb(0), arb(0), arb(0)]
    state = [field.section, box[0], arb(0), arb(0), arb(0)]
    jets = [[arb(0) for _ in range(5)] for _ in range(5)]
    jets[1][0] = arb(1)
    signs = []
    c_range, r_range = state[:2]
    remaining, steps = TICKS, 0
    while remaining > 0:
        ticks, point, state, jets, sign, cs, rs = advance(
            field, centre, box, point, state, jets, remaining, rule)
        if sign and (not signs or signs[-1] != sign):
            signs.append(sign)
        c_range = c_range.union(cs)
        r_range = r_range.union(rs)
        remaining -= ticks
        steps += 1
        if progress and (steps % 250 == 0 or remaining == 0):
            print("step", steps, "ticks left", remaining,
                  "max point radius", maxabs([x.rad() for x in point]).str(4),
                  "box", maxabs([x.rad() for x in state]).str(4), flush=True)
    require(signs == [1, -1, 1], "possible extra upward section crossing")
    _, U, p, T, V = box
    rate = field.values(*state[:2], U, p, V)[0]
    require(rate[0] > arb("0.35"), "nontransverse return")
    jac, _ = field.spatial(*state[:2], U, p)
    dV = [0, 0, 0, T * field.scale * field.stimulus, T * field.scale_p]
    point[0] -= field.section
    point[1] -= centre[0]
    D = [row[:3] + [rate[i], dV[i]] for i, row in enumerate(jets)]
    D[1][0] -= 1
    drr = [row[3] for row in jets]
    drT = [dot(row[:2], [jets[0][0], jets[1][0]]) for row in jac]
    dTT = [dot(row[:2], rate[:2]) for row in jac]
    deps = [row[4] for row in jets]
    print("steps", steps, "possible crossing signs", signs)
    print("tube c", c_range.lower().str(8), c_range.upper().str(8))
    print("tube r", r_range.lower().str(8), r_range.upper().str(8))
    print("final dc/dt", rate[0].str(16))
    return point, D, drr, drT, dTT, deps


def identity(n):
    return arb_mat([[int(i == j) for j in range(n)] for i in range(n)])


def contraction_test(residual, D):
    """Banach fixed point test on the closed cube with specified centre."""
    C = arb_mat(D).mid().inv().mid()
    err = (identity(5) - C * arb_mat(D)).tolist()
    k = max(sum(x.abs_upper() for x in row).upper() for row in err)
    jump = maxabs((C * col(residual)).entries())
    ratio = jump / arb(BOX_RADIUS) + k
    print("max residual", maxabs(residual).str(12))
    print("Newton jump bound", jump.str(12))
    print("contraction bound", k.str(12))
    print("inclusion ratio", ratio.str(12))
    require(ratio < 1, "failed contraction or inclusion")
    require(k < arb("1e-12") and jump < arb("1e-34") and ratio < arb("1e-6"),
            "coarse bounds for the root test exceeded")


def solve(matrix, rhs):
    """Enclose the solution of an interval linear system, checking regularity."""
    A = arb_mat(matrix)
    require(A.det().abs_lower() > 0, "singular linear system")
    return A.solve(col(rhs)).entries()


def coefficients(D, drr, drT, dTT, deps):
    """First and second derivatives restricted to the manifold of cycles."""
    M = [row[:4] for row in D[:3]] + [[0, 0, 1, 0]]
    b = solve(M, [0, 0, 1, 0])
    t = solve(M, [0, 0, 0, 1])
    require(all(x.contains(0) for x in b[1:3]), "inconsistent fold kernel")
    I = [row[:4] for row in D[3:]]
    N = [arb(1), -t[1]]
    Ix = [dot(row, b) for row in I]
    Nz = dot(N, Ix)
    require(abs(Nz) > 0, "tangential drift derivative")
    ell = [-Ix[1] / Nz, Ix[0] / Nz]
    M[3] = [0, *ell, 0]
    # The two middle components of b vanish exactly at a root.
    H = [rr * b[0]**2 + 2 * rT * b[0] * b[3] + TT * b[3]**2
         for rr, rT, TT in zip(drr, drT, dTT)]
    second = solve(M, [-v for v in H[:3]] + [0])
    curvature = dot(N, second[1:3])
    require(abs(curvature) > 0, "zero fold curvature")
    n = [-v / curvature for v in N]
    Iz = [dot(row, t) for row in I]
    I2 = [(dot(row, second) + y) / 2 for row, y in zip(I, H[3:])]
    IV = [row[4] for row in D[3:]]
    cols = (Ix, Iz, I2, IV)
    minus_a, e, gamma, P = [dot(n, v) for v in cols]
    zero, beta, eta, Q = [dot(ell, v) for v in cols]
    require(zero.contains(0), "inconsistent shear")
    a = -minus_a
    require(a > 0 and beta < 0 and e < 0, "orientation or simple crossing")
    rho = (P - e * Q / beta) / a
    L = (gamma - 2 * e * eta / beta) / (2 * a)
    require(rho > 0 and L < 0, "transversality or cubic test")
    ix = (0, 1, 3, 4)
    branch = solve([D[i][:4] for i in ix], [-deps[i] for i in ix])
    S = deps[2] + dot(D[2][:4], branch)
    shift = (beta - S) / rho
    return dict(slope=t[1], curvature=curvature, normal_drift=Nz, a=a, e=e,
                beta=beta, gamma=gamma, eta=eta, P=P, Q=Q,
                rho=rho, L=L, S_eps=S, V1=shift)


def verify(K, rule, progress=False):
    ctx.prec = rule.bits
    ctx.cap = rule.degree + 1
    print("K", K, "precision", rule.bits, "degree", rule.degree, "time radius", rule.radius)
    print("cube centre (r0, U, p, T, V)", *CENTRES[K])
    print("cube radius", BOX_RADIUS, flush=True)
    residual, D, *more = enclose(K, rule, progress)
    contraction_test(residual, D)
    values = coefficients(D, *more)
    for key, val_ in values.items():
        print(key, val_.str(20))
    for key, (lo, hi) in BOUNDS[K].items():
        require(arb(lo) < values[key] < arb(hi), "failed enclosure for " + key)
    print("PASS", K, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--K", choices=list(CENTRES))
    parser.add_argument("--progress", action="store_true")
    parser.add_argument("--refine", action="store_true",
                        help="repeat with more bits, a higher degree and shorter steps")
    options = parser.parse_args()
    rule = Rule(bits=248, degree=57, radius=8) if options.refine else Rule()
    for value in [options.K] if options.K else CENTRES:
        verify(value, rule, options.progress)
