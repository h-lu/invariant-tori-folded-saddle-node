#!/usr/bin/env python3
"""Exact calculation of the next real cubic in the feedback oscillator.

The polynomial variables p1,n1 represent exp(+/- 2 pi i phi).  The
coefficient field is the Gaussian rationals.  h = 1/(2 pi), the gain b,
and the unknown mean U of the second radial correction are indeterminates.
Only the two decimal values printed at the end are approximate.
"""
from __future__ import annotations

from itertools import product
from math import factorial

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.rings import ring


def check(name, residual):
    """Check a scalar or a matrix identity even when Python runs with -O."""
    entries = list(residual) if isinstance(residual, sp.MatrixBase) else [residual]
    for index, entry in enumerate(entries):
        delta = sp.expand(entry)
        if delta != 0:
            raise AssertionError(f"{name}, component {index}: {delta}")
    print(f"ok  {name}")


def averaged_fields():
    """Construct the periodic normal form through order four in d = sqrt(eps)."""
    P, d, x, y, z, p1, n1, h, U, b = ring("d,x,y,z,p1,n1,h,U,b", QQ_I)
    imag = QQ_I.from_sympy(sp.I)
    variables = (x, y, z)

    def project(poly, degree=None):
        """Keep spatial degrees 1:3, reduce p1*n1=1 and optionally take [d^j]."""
        terms = {}
        for powers, value in poly.items():
            j, nx, ny, nz, pos, neg, *params = powers
            if degree is not None and j != degree:
                continue
            if not 1 <= nx+ny+nz <= 3:
                continue
            n = pos-neg
            key = (j if degree is None else 0, nx, ny, nz, max(n, 0), max(-n, 0), *params)
            terms[key] = terms.get(key, QQ_I.zero) + value
        return P.from_dict(terms)

    def split(poly):
        """Compute the mean and the zero-mean primitive of the oscillatory part."""
        mean, primitive = {}, {}
        for key, value in poly.items():
            j, nx, ny, nz, pos, neg, nh, nU, nb = key
            if pos == neg:
                mean[key] = value
            else:
                index = (j, nx, ny, nz, pos, neg, nh+1, nU, nb)
                primitive[index] = value / (imag*(pos-neg))
        return P.from_dict(mean), P.from_dict(primitive)

    # Physical orbit plus scaled deviation. The oscillatory part of R2
    # first occurs at order four with zero mean. See the calculation in
    # the appendix for why the other unknown constants do not contribute.
    cosine, sine = (p1+n1)/2, imag*(n1-p1)/2
    mu1 = -P(3)/2-h/2-h*h/4
    radial = d*x+d**2*(-P(3)/2-h*h*cosine)+d**4*U
    slow_y = d**2*(y+h*sine)
    slow_z = d**2*(z+mu1-h*cosine)
    mu = d**2*mu1
    root = 1+radial/2-radial**2/8+radial**3/16
    inverse = sum((-radial-slow_z)**j for j in range(5))
    dr = (1+radial)*(slow_y-radial**2+d**2*b*radial**3)*inverse
    dy = (-radial-3*slow_y+slow_z+root*cosine)*inverse
    dz = (mu-slow_z+slow_y+root*sine)*inverse
    # The subtraction of the periodic orbit annihilates constant terms.
    field = {j: (project(dr, j+1), project(dy, j), project(dz, j)) for j in range(1, 5)}

    means, changes = {}, {}
    for j in range(1, 5):
        means[j], changes[j] = [], []
        for component in range(3):
            # Coefficient of the transformed RHS before solving for H_j.
            current = field[j][component]
            for r in range(1, j):
                for orders in product(range(1, j-r+1), repeat=r):
                    if sum(orders) >= j:
                        continue
                    for slots in product(range(3), repeat=r):
                        term = field[j-sum(orders)][component]
                        for slot in slots:
                            term = term.diff(variables[slot])
                        if not term:
                            continue
                        for slot, order in zip(slots, orders):
                            term *= changes[order][slot]
                        current += term/factorial(r)
            for k in range(1, j):
                for slot in range(3):
                    current -= changes[k][component].diff(variables[slot])*means[j-k][slot]
            mean, primitive = split(project(current))
            means[j].append(mean)
            changes[j].append(primitive)
    return [sp.Matrix([v.as_expr() for v in means[j]]) for j in range(1, 5)]


d, x, y, z, h, U, b = sp.symbols("d x y z h U b", real=True)
VARS = (x, y, z)


def verify_fields():
    """Match all twelve polynomials in the appendix, term for term."""
    replacements = {sp.Symbol(str(v)): v for v in (*VARS, h, U, b)}
    fields = [v.xreplace(replacements) for v in averaged_fields()]
    k = h/2+h**2/4
    m = sp.Rational(3, 2)+k
    expected = [
        [y-x**2, -x, 0],
        [3*x, x**2-3*y+z, y-z],
        [(m-z)*(y-x**2), -(3+2*k)*x-x**3+3*x*y, -h**3*x/2-x*(y-z)],
        [(sp.Rational(9, 2)+3*k+h**3+h**4/2-2*U)*x + (m+b)*x**3 - m*x*y+x*y*z-3*x*z,
         (6+4*k-h**4/2)*x**2-(9+3*k+h**4/2)*y+(3-h/2-3*h**2/4)*z
         - 3*x**2*y-x**2*z+3*y*z-z**2,
         h**3*(3*x**2+y)/4 + (3+k+x**2-z)*(y-z)]]
    for j, (v, formula) in enumerate(zip(fields, expected), 1):
        check(f"averaged field A{j}", v-sp.Matrix(formula))
    return sum((d**j*v for j, v in enumerate(fields)), sp.zeros(3, 1))


def truncate(value):
    if isinstance(value, sp.MatrixBase):
        return value.applyfunc(truncate)
    expr = sp.expand(value)
    return sum(d**j*expr.coeff(d, j) for j in range(4))


def coefficient(matrix, order):
    return matrix.applyfunc(lambda t: sp.expand(t).coeff(d, order))


def solve_series(matrix, rhs):
    """Solve a regular matrix series by successive residual corrections."""
    mat, vec = truncate(matrix), truncate(rhs)
    inverse = coefficient(mat, 0).inv()
    solution = inverse*coefficient(vec, 0)
    for j in range(1, 4):
        term = inverse*coefficient(vec-mat*solution, j)
        solution += d**j*term.applyfunc(sp.expand)
    return truncate(solution)


def hopf_cubic(A):
    origin = dict.fromkeys(VARS, 0)
    J = A.jacobian(VARS).subs(origin)
    sigma = truncate((sp.trace(J)**2-sp.trace(J*J))/2)
    cross = truncate(J.det()-sp.trace(J)*sigma)
    check("spectral equation", cross-d**3*(-3*h**3/2+2*U+sp.Rational(1, 2)))
    mean = sp.solve(cross.coeff(d, 3), U)[0]
    check("second radial mean", mean-3*h**3/4+sp.Rational(1, 4))
    A, J, sigma = (f.subs(U, mean) for f in (A, J, sigma))
    check("squared frequency", sigma-1-d**2*(3*h**2/4+3*h/2-sp.Rational(11, 2)))
    omega = 1+sigma.coeff(d, 2)*d**2/2
    M, e1 = sp.I*omega*sp.eye(3)-J, sp.Matrix([1, 0, 0])
    q = solve_series(e1.T.col_join(M[1:, :]), e1)
    p = solve_series(q.T.col_join(M.T[1:, :]), e1).T
    check("right eigenvector", truncate(M*q))
    check("left eigenvector", truncate(p*M))
    check("normalization", truncate((p*q)[0])-1)

    def derivative(*vectors):
        field = A
        for v in vectors:
            field = truncate(field.jacobian(VARS)*v)
        return field.subs(origin)

    qb = q.conjugate()
    rhs = derivative(q, qb)
    G = J.copy()
    # The third row begins at order one. An arbitrary unknown term of
    # degree three after division can alter only the third component at
    # that order. Verify algebraically that it drops out of the answer.
    for col in range(3):
        G[2, col] = sp.cancel(G[2, col]/d)
    rhs[2] = sp.cancel(rhs[2]/d)+d**3*sp.Symbol("unknown", real=True)
    t0 = solve_series(G, rhs)
    t2 = solve_series(2*sp.I*omega*sp.eye(3)-J, derivative(q, q))
    bracket = derivative(q, q, qb)-2*derivative(q, t0)+derivative(qb, t2)
    cubic = truncate((p*bracket)[0]/2)
    expected = (-2*sp.I/3-sp.I*d**2*(h**2/12+h/6+sp.Rational(28, 3))
                + d**3*(h**4-5*h**3/2+3*h**2/2+h-3+3*b/2))
    check("complex Hopf cubic in A", cubic-expected)
    slope = sp.factor(cubic.as_real_imag()[0].coeff(d, 3)/4)
    check("coefficient of eps in the x-normalized map cubic",
          slope-(2*h**4-5*h**3+3*h**2+2*h-6+3*b)/8)
    return slope


def main():
    slope = hopf_cubic(verify_fields())
    print(f"ell/eps at eps=0: {slope}")
    for gain in (0, 4):
        print(f"b={gain}   {sp.N(slope.subs({h: 1/(2*sp.pi), b: gain}), 18)}")
    print(f"exact feedback identities passed (SymPy {sp.__version__})")


if __name__ == "__main__":
    main()
