#!/usr/bin/env python3
"""Exact identities for the toral FSN II paper.  Run with Python and SymPy.

Each equality tested here is an algebraic or elementary calculus statement.
The dynamical arguments are in the paper.  No floating point values enter.
"""
from __future__ import annotations

import sympy as sp

Q = sp.Rational
imaginary = sp.I
tests = 0


def check(name, value):
    """Fail explicitly even with python -O."""
    global tests
    residual = sp.factor(sp.trigsimp(sp.cancel(value)))
    if residual != 0:
        raise AssertionError(f"{name}: residual {residual}")
    tests += 1
    print(f"ok  {name}")


def phase_mean(expression, theta):
    return sp.integrate(sp.expand(expression), (theta, 0, 2 * sp.pi)) / (2 * sp.pi)


def coefficient(expression, var, order):
    return sp.series(expression, var, 0, order + 1).removeO().expand().coeff(var, order)


def scaled_map():
    """Subtract the time step of the integrable field. Check the exact drift."""
    R, Y, Z, v, delta = sp.symbols("R Y Z v delta", real=True)
    x, y, z = sp.symbols("x y z", real=True)
    a, beta = sp.symbols("a beta", nonzero=True, real=True)
    rho, d, e, j, alpha, gamma, eta = sp.symbols("rho d e j alpha gamma eta", real=True)
    chi = (alpha + 1) / 6
    g2, h2 = gamma + d / 2, eta + j / 2
    # Arbitrary terms that should drop out at the orders in the proof.
    u0, u1, u2, u3, u4 = sp.symbols("u0:5")
    F = (y + x**2 / 2 + alpha * x * y + chi * x**3
         + delta**2 * (rho * v - d - a) * x
         + u0*x**2*z + u1*y*z + u2*delta**2*z + u3*x**4 + u4*y**2)
    G = -a*x + d*y + e*z + g2*x**2 + u1*x*y + u2*x*z + u0*delta**2*x
    H = j*y + beta*z + h2*x**2 + u3*x*y + u4*delta**2*x
    layer = {y: -x**2/2, z: 0, delta: 0}
    check("log multiplier constraint", coefficient(F.diff(x).subs(layer), x, 2) - Q(1, 2))
    check("surface gamma", coefficient(G.subs(layer), x, 2) - gamma)
    check("surface eta", coefficient(H.subs(layer), x, 2) - eta)
    scaled = {x: delta*R, y: delta**2*Y, z: delta**2*Z}
    displacement = sp.Matrix([F/delta, G, H]).subs(scaled).applyfunc(sp.expand)
    W = displacement.applyfunc(lambda expr: expr.coeff(delta, 1))
    N = (displacement.applyfunc(lambda expr: expr.coeff(delta, 2))
         - W.jacobian([R, Y, Z]) * W / 2)
    for name, expr in zip(["R", "Y", "Z"], W - sp.Matrix([Y+R**2/2, -a*R, 0])):
        check(f"principal part {name}", expr)
    D = d + a/2
    expected = sp.Matrix([(rho*v-D)*R + (alpha-Q(1,2))*R*Y + (chi-Q(1,4))*R**3,
                          D*Y + e*Z + (g2+a/4)*R**2, j*Y + beta*Z + h2*R**2])
    for name, expr in zip(["R", "Y", "Z"], N - expected):
        check(f"second-order field {name}", expr)

    def derivative(scalar, vector=W):
        return (sp.Matrix([scalar]).jacobian([R,Y,Z]) * vector)[0]

    E = sp.exp(Y/a)
    energy = (E*(R**2 + 2*Y - 2*a) + 2*a)/4
    check("first integral", derivative(energy))
    # Stronger than checking the average. The differences are exact
    # derivatives along every closed oval, with the primitives below.
    primitive = E * (e*Z*R/a + D*R*Y/a
                     + (D/a + alpha - Q(1,2) + (g2+a/4)/a)*R**3/3)
    radial_target = E*((rho*v+e*Z/a)*R**2 + gamma*R**4/(3*a))
    check("energy drift modulo a total derivative",
          2*derivative(energy,N) - radial_target - derivative(primitive))
    check("weak drift modulo a total derivative",
          N[2] - beta*Z - eta*R**2 - derivative(j*R))
    theta = sp.Symbol("theta", real=True)
    check("quadratic moment", phase_mean((2*sp.cos(theta))**2, theta)-2)
    check("quartic moment", phase_mean((2*sp.cos(theta))**4, theta)-6)
    action = sp.Symbol("I")
    weak_graph = -2*eta*action/beta
    drift = rho*v + e*weak_graph/a + gamma*action/a
    check("reduced radial cubic", drift.diff(action)/2 - (gamma-2*e*eta/beta)/(2*a))

    # Frequency of R'' + aR = R R', in phase theta.  The coefficient
    # of cos(theta) in d(cos(theta) u2)/dtheta determines the shift.
    u2 = sp.sin(2*theta) / 6 + u0*sp.cos(theta) + u1*sp.sin(theta)
    check("period equation, second harmonic",
          sp.diff(u2, theta, 2) + u2 + sp.sin(2*theta)/2)
    nonlinear = sp.diff(sp.cos(theta)*u2, theta)
    sigma = -phase_mean(nonlinear*sp.cos(theta), theta)
    check("frequency correction in scaled amplitude", sigma+Q(1,24))
    freq = sp.symbols("freq", positive=True)
    omega = freq * (1 + sigma * 4 * action / freq**2)
    check("frequency derivative in I", omega.diff(action)+1/(6*freq))


def cancelling_moments():
    """Third harmonic, weighted oval moments, and the quintic coefficient."""
    theta, b, c1, c2 = sp.symbols("theta b c1 c2", real=True)
    a, I = sp.symbols("a I", positive=True)
    gamma = sp.Symbol("gamma")
    C, S = sp.cos(theta), sp.sin(theta)
    u = b*C + b**2*sp.sin(2*theta)/6 + b**3*(c1*C+c2*S-sp.cos(3*theta)/32)
    frequency = 1-b**2/24
    equation = (frequency**2*sp.diff(u, theta, 2) + u
                - frequency*u*sp.diff(u, theta)).expand()
    for order in (1, 2, 3):
        check(f"oval through order {order}", sp.expand_trig(equation.coeff(b, order)))

    def moment(n, degree):
        power = sp.expand(u**n)
        return sum(phase_mean(power.coeff(b, k), theta)*(4*I/a)**(k//2)
                   for k in range(n, degree+1, 2))*a**(n//2)

    M2, M4, M6 = moment(2, 4), moment(4, 6), moment(6, 6)
    check("unweighted M2", M2-2*I-(Q(1,72)+c1)*16*I**2/a)
    check("unweighted M4", M4-6*I**2-(Q(5,192)+3*c1/2)*64*I**3/a)
    check("unweighted M6", M6-20*I**3)
    check("unweighted fourth moment difference",
          coefficient(M4-3*M2**2/2, I, 3)-1/(3*a))
    R, Y = 2*sp.sqrt(I)*C, -2*sp.sqrt(a*I)*S
    R2Y2 = phase_mean(R**2*Y**2, theta)
    R4Y2 = phase_mean(R**4*Y**2, theta)
    check("mixed moment R2 Y2", R2Y2-2*a*I**2)
    check("mixed moment R4 Y2", R4Y2-4*a*I**3)
    # <R^j Y> = -<R^(j+2)>/2 from the derivative of R^(j+1).
    E2 = M2-M4/(2*a)+R2Y2/(2*a**2)
    E4 = M4-M6/(2*a)+R4Y2/(2*a**2)
    check("weighted E2", coefficient(E2-M2, I, 2)+2/a)
    check("weighted E4", coefficient(E4-M4, I, 3)+8/a)
    drift = gamma*(E4-3*E2*M2/2)/(6*a)
    check("cancellation of cubic contributions", coefficient(drift, I, 2))
    check("quintic at cancellation", coefficient(drift, I, 3)+5*gamma/(18*a**2))


def direct_return():
    """Independent calculation in the unscaled Poincare-map formula.

    Use a generic 2-by-2 critical block with unrestricted first corrections
    in entries that cannot influence the required two Laurent coefficients.
    The third component of the zero-harmonic solve is retained exactly.
    """
    w = sp.Symbol("omega", positive=True)
    a = w**2
    d, e, j, beta, gamma, eta, alpha = sp.symbols("d e j beta gamma eta alpha", real=True)
    u1, u2, u3, u4, u5 = sp.symbols("u1:6", real=True)
    t = sp.Symbol("delta", real=True)
    i = imaginary
    chi, g2, h2 = (alpha+1)/6, gamma+d/2, eta+j/2
    K = sp.Matrix([[0,1,0],[-a,d,e],[0,j,beta]])
    h11 = -K.inv() * sp.Matrix([1,2*g2,2*h2])
    check("mean correction X", h11[0]-2*(gamma-e*eta/beta)/a)
    check("mean correction Y", h11[1]+1)
    check("mean correction Z", h11[2]+2*eta/beta)

    # (lambda^2 I-A) restricted to the first two rows. Elimination of
    # the third row can only change the coefficients denoted by u_i.
    T = sp.Matrix([[2*i*w*t+(d-a)*t**2+u1*t**3, -1+u2*t**2],
                   [a*t**2 + u3*t**4, 2*i*w*t-(2*a+d)*t**2+u4*t**3]])
    b20 = sp.Matrix([1+2*i*w*alpha*t+u5*t**2, 2*g2*t**2+u1*t**3])
    det = T.det().expand()
    numerators = (T.adjugate()*b20).applyfunc(sp.expand)
    check("second harmonic determinant, leading", det.coeff(t,2)+3*a)
    check("second harmonic determinant, next", det.coeff(t,3)+6*i*w*a)
    xm = numerators[0].coeff(t,1)/det.coeff(t,2)
    x0 = (numerators[0].coeff(t,2)-xm*det.coeff(t,3))/det.coeff(t,2)
    y0 = numerators[1].coeff(t,2)/det.coeff(t,2)
    check("second harmonic pole", xm+2*i/(3*w))
    check("second harmonic constant", x0-(d-2*a-2*g2)/(3*a)-4*alpha/3)
    check("second harmonic Y", y0-Q(1,3))

    # A right eigenvector starts (1, iw t + (d+a/2)t^2, ...).
    # Solve the left eigenvector ratio and multiply by bar(lambda).
    right_y = i*w*t + (d+a/2)*t**2
    ratio = (1+u1*t**2)/(i*w*t-(d+a/2)*t**2+u2*t**3)
    left_x = (1-i*w*t)/(1+ratio*right_y+u3*t**2)
    lx1 = coefficient(left_x, t, 1)
    ly_m1 = sp.limit(t*left_x*ratio, t, 0)
    check("rotated left X", lx1-(a/2-d)/(2*i*w))
    check("rotated left Y pole", ly_m1-1/(2*i*w))
    T20 = (x0+alpha*(y0-i*w*xm))/2 + lx1*xm + ly_m1*2*g2*xm
    check("real part from second harmonic", T20+gamma/a+Q(1,2)-alpha/2)
    T11 = h11[0]+alpha*h11[1]
    check("unscaled map Lyapunov coefficient",
          (3*chi+T11+T20)/2 - (gamma-2*e*eta/beta)/(2*a))


def examples():
    theta, r, y, z, eps, mu, k = sp.symbols("theta r y z eps mu k", real=True)
    C, S = sp.cos(theta), sp.sin(theta)
    speed = 1+r*C
    g = speed*(r+z+y-4*C)
    check("reference-phase derivative", phase_mean(g.diff(r).subs({r:0,y:0,z:0}),theta)+1)
    check("residence-time derivative", phase_mean((g/speed).subs(y,-r**2).diff(r).subs(r,0),theta)-1)
    A, B = C**2*(C+k*S), C**2*(k*C-S)
    check("planar Hopf quadratic average", phase_mean(A,theta))
    check("planar Hopf cubic calculation", phase_mean(A*B,theta)-k/4)
    check("planar cubic with odd sine", phase_mean(S*C**3,theta))
    K = r+r**2
    check("phase-dependent slow coordinate", sp.diff(K,r)*K-(r+3*r**2+2*r**3))
    weight = sp.exp(2*y/eps)
    check("weighted area factor for the centre example",
          sp.diff(weight*(y+r**2),r)+sp.diff(weight*eps*(mu-r),y)-2*mu*weight)
    energy = weight*(r**2+y-eps/2)+eps/2
    check("exact centre integral", energy.diff(r)*(y+r**2)-energy.diff(y)*eps*r)

    # Polynomial oscillator in the original physical slow coordinates.
    x, m, r0, z0 = sp.symbols("x m r0 z0", real=True)
    w = sp.Symbol("omega", positive=True)
    U = -2*(-r-2*r**2+z)/(1+r+z)
    V = (mu-z+r**2)/(1+r+z)
    check("model normal drift", coefficient(U.subs({z:0,r:-x/2}),x,1)+1)
    check("model gamma", coefficient(U.subs({z:0,r:-x/2}),x,2)-Q(1,2))
    check("model eta", coefficient(V.subs({z:0,r:-x/2,mu:0}),x,2)-Q(1,4))
    check("model e", U.diff(z).subs({r:0,z:0})+2)
    check("model beta", V.diff(z).subs({r:0,z:0,mu:0})+1)
    check("model q", V.diff(mu).subs({r:0,z:0})-1)
    phase_rhs = sp.Matrix([(1+r)*(y-r**2), eps*(-r-2*y+z+sp.sqrt(1+r)*C),
                           eps*(mu-z+y+sp.sqrt(1+r)*S)])/(1+r+z)
    first = sp.Matrix([r0-C/w**2, S/w, z0-C/w])
    values = {var:eps*val for var,val in zip((r,y,z),first)}
    values[mu] = eps*m
    for name,F,val in zip(("r","y","z"),phase_rhs,first):
        check(f"first harmonic {name}", F.subs(values).diff(eps).subs(eps,0)-w*val.diff(theta))
    mean2 = [phase_mean(F.subs(values).diff(eps,2).subs(eps,0)/2,theta) for F in phase_rhs[1:]]
    sol = sp.solve(mean2, (r0,z0),dict=True)[0]
    check("mean z",sol[z0]-m)
    check("mean r",sol[r0]-m-1/(4*w**2)-1/(2*w))
    divergence = phase_rhs.jacobian((r,y,z)).trace()
    trace1 = phase_mean(divergence.subs(values).diff(eps).subs(eps,0),theta)
    check("full log determinant",trace1+2*r0+3)
    root = sp.solve(trace1.subs(sol)+1,m)[0]
    check("first shift coefficient",root.subs(w,2*sp.pi)+1+1/(4*sp.pi)+1/(16*sp.pi**2))


def main():
    scaled_map()
    cancelling_moments()
    direct_return()
    examples()
    print(f"{tests} exact identities passed (SymPy {sp.__version__})")


if __name__ == "__main__":
    main()
