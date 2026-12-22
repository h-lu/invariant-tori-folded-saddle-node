"""Independent exact calculation of m0 and m1 for the coupled oscillator.

Differentiate the unscaled phase equations first. Integrate the equations
for the periodic *linear* change by Laurent harmonics. No complex ball
arithmetic or stored data files are needed here.
"""

import sympy as sp

h, t, d = sp.symbols("h t d", nonzero=True)
s0, s2 = sp.symbols("s0 s2")
C = (t+1/t)/2
S = (t-1/t)/(2*sp.I)
k = h/2+h**2/4


def require_zero(value):
    items = list(value) if isinstance(value, sp.MatrixBase) else [value]
    for expression in items:
        if sp.expand(expression) != 0:
            raise ArithmeticError(str(expression))


def mean(value):
    return sp.expand(value).coeff(t, 0)


def primitive(value):
    """Use the Fourier primitive and test its derivative exactly."""
    terms = sp.expand(value)
    out = 0
    for term in sp.Add.make_args(terms):
        exponent = term.as_powers_dict().get(t, 0)
        if exponent:
            out += h*term/(sp.I*exponent)
    require_zero(sp.I*t*sp.diff(out, t)/h-value+mean(value))
    require_zero(mean(out))
    return out


def leading_orbit():
    R, Y = s0-h*h*C, h*S
    m, Z = s0-k, s0-k-h*C
    P1 = -Z*Y-R*R
    P2 = -R-2*Y+Z+(-R/2-Z)*C
    P3 = m-Z+Y+(-R/2-Z)*S
    require_zero(mean(P2))
    require_zero(mean(P3))
    Y1 = -mean(P1)+primitive(P2)
    W1 = primitive(P3)
    R1 = s2+primitive(P1+Y1)
    Z1 = W1-mean(-R1-2*Y1+W1+(-R1/2-W1-R**2/8)*C-(R+Z)*P2)
    m1 = -mean(-Z1+Y1+(-R1/2-Z1-R**2/8)*S-(R+Z)*P3)
    return R, Y, Z, m, R1, m1


def linear_coefficients(orbit):
    R, Y, Z, m, R1, _ = orbit
    r, y, z = sp.symbols("r y z")
    field = sp.Matrix([(1+r)*(y-r*r),
                       d*d*(-r-2*y+z+sp.sqrt(1+r)*C),
                       d*d*(d*d*m-z+y+sp.sqrt(1+r)*S)])/(1+r+z)
    scale = sp.diag(d, d**2, d**2)
    matrix = scale.inv()*field.jacobian([r, y, z])*scale/d
    # Higher terms in y,z,m start at order four in this matrix.
    matrix = matrix.subs({r: d**2*R+d**4*R1, y: d**2*Y, z: d**2*Z})
    series = matrix.applyfunc(lambda expr: sp.series(expr, d, 0, 4).removeO().expand())
    M = [series.applyfunc(lambda expr: expr.coeff(d, n)) for n in range(4)]
    N = [sp.eye(3)]
    J = []
    for n in range(4):
        rhs = sum((M[i]*N[n-i] for i in range(n+1)), sp.zeros(3))
        J.append(rhs.applyfunc(mean))
        if n < 3:
            rhs -= sum((N[i]*J[n-i] for i in range(n+1)), sp.zeros(3))
            require_zero(rhs.applyfunc(mean))
            N.append(rhs.applyfunc(primitive))
    return J


def main():
    orbit = leading_orbit()
    coefficients = linear_coefficients(orbit)
    J = sum((d**i*A for i, A in enumerate(coefficients)), sp.zeros(3))
    tr = sp.trace(J)
    sigma = (tr**2-sp.trace(J*J))/2
    residual = sp.expand(J.det()-tr*sigma)
    require_zero(residual.coeff(d, 1) - 2*(s0+1))
    cross = residual.coeff(d, 3).subs(s0, -1)
    require_zero(cross-2*s2+3*h**3/2+1)
    correction = sp.solve(cross, s2)[0]
    m0 = orbit[3].subs(s0, -1)
    m1 = sp.factor(orbit[5].subs({s0: -1, s2: correction}))
    require_zero(m0+1+k)
    require_zero(m1-(6-6*h-7*h**2-h**3-2*h**4)/4)
    check = coefficients[3].subs(s0, -1)
    require_zero(check[0, 0]-(h**4/2+h**3+2*k+2-2*s2))
    require_zero(check[1, 1]+h**4/2+2*k+4)
    require_zero(coefficients[2][2, 0].subs(s0, -1)+h**3/2)
    print("s2 =", correction)
    print("m0 =", m0)
    print("m1 =", m1)
    print("PASS  exact periodic linearization and second parameter coefficient")


if __name__ == "__main__":
    main()
