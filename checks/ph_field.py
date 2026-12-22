"""Rational layer field, its derivatives, and Taylor recursions.

All literals in the vector field are rational. Functions accept Arb balls,
Taylor series over such balls, or complex Acb balls. Set ctx.prec before
constructing a Field instance. Coordinate order is c, r, U, p, V.
"""

from flint import arb, arb_series, ctx


class Field:
    """Physical time and the small parameter of the rescaled PH equations."""

    def __init__(self, K, number=arb):
        self.K = number(K)
        self.section = self.kc = number(1) / 5
        self.kp = number(13) / 100
        self.beta = number(5405) / 1000
        self.Vp = number(1) / 4
        self.kp2 = number(1) / 100
        self.ke2 = number(144) / 10000
        self.kdeg2 = self.K * self.K
        self.release = number(74) / 10
        self.leak = number(148) / 100000
        self.kr_inv = number(10) / 3
        self.tau_inv = number(10) / 66
        self.scale = self.beta * self.Vp
        self.scale_p = self.scale / 10 / (number(472938) / 100000000)
        self.source = number(1) / 10
        self.stimulus = number(9) / 2

    def release_factor(self, p):
        v = p / (p + self.kp)
        return self.release * v * v * v

    def fast(self, c, r, U, factor):
        """The layer field. The release factor is constant in layer time."""
        c2 = c * c
        s = r * c / (self.kc + c)
        z = self.beta * U - (1 + self.beta) * c
        f = (factor * s * s * s + self.leak) * z - self.Vp * c2 / (c2 + self.kp2)
        g = self.tau_inv * (1 - r * (1 + self.kr_inv * c))
        return f, g

    def values(self, c, r, U, p, V):
        """Five time derivatives and direct divergence correction at eps=0."""
        c2 = c * c
        s = r * c / (c + self.kc)
        s_c = self.kc * r / ((c + self.kc) * (c + self.kc))
        z = self.beta * U - (1 + self.beta) * c
        k = self.release_factor(p)
        b = k * s * s * s + self.leak
        f = b * z - self.Vp * c2 / (c2 + self.kp2)
        jr = -self.tau_inv * (1 + self.kr_inv * c)
        g = self.tau_inv + r * jr
        fc = (3 * k * s * s * s_c * z - (1 + self.beta) * b
              - 2 * self.Vp * self.kp2 * c / ((c2 + self.kp2) * (c2 + self.kp2)))
        A = self.scale * (self.source + self.stimulus * V - c2 / (c2 + self.ke2))
        Bp = -self.scale_p * c2 / (c2 + self.kdeg2)
        B = self.scale_p * V + Bp * p
        Ac = -2 * self.scale * self.ke2 * c / ((c2 + self.ke2) * (c2 + self.ke2))
        return (f, g, fc + jr, A, B), Ac + Bp

    @staticmethod
    def hill(c, c2, k2):
        """w=c^2/(k^2+c^2), followed by three ordinary c derivatives."""
        h = 1 / (k2 + c2)
        h2 = h * h
        return (c2 * h, 2 * k2 * c * h2,
                2 * k2 * (k2 - 3 * c2) * h2 * h,
                24 * k2 * c * (c2 - k2) * h2 * h2)

    def spatial(self, c, r, U, p):
        """Five rows of the 4-column Jacobian and the fast Hessian (cc,cr,rr)."""
        c2, r2 = c * c, r * r
        r3 = r2 * r
        t = 1 / (c + self.kc)
        s = c * t
        s1 = self.kc * t * t
        s2 = -2 * s1 * t
        s3 = -3 * s2 * t
        k = self.release_factor(p)
        log_p = 3 * self.kp / (p * (p + self.kp))
        b = k * s * s * s
        b1 = 3 * k * s * s * s1
        b2 = 3 * k * s * (2 * s1 * s1 + s * s2)
        b3 = 3 * k * (2 * s1 * s1 * s1 + 6 * s * s1 * s2 + s * s * s3)
        z = self.beta * U - (1 + self.beta) * c
        dz = -(1 + self.beta)
        d = b * z
        d1 = b1 * z + b * dz
        d2 = b2 * z + 2 * b1 * dz
        d3 = b3 * z + 3 * b2 * dz
        _, w1, w2, w3 = self.hill(c, c2, self.kp2)
        _, a1, a2, _ = self.hill(c, c2, self.ke2)
        v, v1, v2, _ = self.hill(c, c2, self.kdeg2)
        fc = r3 * d1 + self.leak * dz - self.Vp * w1
        fcc = r3 * d2 - self.Vp * w2
        fcr = 3 * r2 * d1
        jcr = -self.tau_inv * self.kr_inv
        jac = (
            (fc, 3 * r2 * d, self.beta * (b * r3 + self.leak), log_p * r3 * d),
            (jcr * r, jcr * c - self.tau_inv, 0, 0),
            (fcc + jcr, fcr, self.beta * r3 * b1, log_p * r3 * d1),
            (-self.scale * a1, 0, 0, 0),
            (-self.scale_p * p * v1, 0, 0, -self.scale_p * v),
        )
        hess = (
            (fcc, fcr, 6 * r * d),
            (0, jcr, 0),
            (r3 * d3 - self.Vp * w3, 3 * r2 * d2, 6 * r * d1),
            (-self.scale * a2, 0, 0),
            (-self.scale_p * p * v2, 0, 0),
        )
        return jac, hess

    def series(self, c0, r0, U, p, V, h):
        """Taylor jet on normalized time s in [0,1]. No remainder added here."""
        cap = ctx.cap
        c, r = arb_series([c0]), arb_series([r0])
        factor = self.release_factor(p)
        try:
            for j in range(1, cap):
                ctx.cap = j
                f, g = self.fast(c, r, U, factor)
                c[j] = (h / j) * f[j - 1]
                r[j] = (h / j) * g[j - 1]
        finally:
            ctx.cap = cap
        q, correction = self.values(c, r, U, p, V)
        return (c, r, *((h * x).integral() for x in q[2:])), correction


def val(poly):
    """Enclose the finite polynomial evaluated at s=1."""
    if poly.prec < ctx.cap:
        raise ArithmeticError("truncated series")
    return sum(poly.coeffs(), arb(0))
