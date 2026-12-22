#!/usr/bin/env python3
"""Numerical check of the full polynomial oscillator, independent of averaging.

Use phase in turns as time. Solve for the single-turn periodic orbit and
unit-modulus conjugate pair directly. Integrate variational equations through
order three, then evaluate the standard map cubic. This is floating point
evidence, not an interval certificate or a proof of a bifurcation.
"""
from __future__ import annotations

import argparse
import csv
import functools
import math
from dataclasses import dataclass
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import root

from map_cubic import map_cubic

GRID = tuple(0.04 / (4**index) for index in range(6))
SHIFT = -(1 + 1/(4*np.pi) + 1/(16*np.pi**2))
CUBIC = -0.25


@functools.cache
def vector_field(order, damping=2, gain=0):
    """Differentiate the rational phase equations, supplying dense tensors."""
    r, y, z, eps, mu, cosine, sine = sp.symbols("r y z eps mu C S", real=True)
    u = (r, y, z)
    rhs = [(1+r)*(y-r**2+eps*gain*r**3)/(1+r+z),
           eps*(-r-damping*y+z+sp.sqrt(1+r)*cosine)/(1+r+z),
           eps*(mu-z+y+sp.sqrt(1+r)*sine)/(1+r+z)]
    level = rhs
    derivatives = list(rhs)
    for _ in range(order):
        level = [sp.diff(f, variable) for f in level for variable in u]
        derivatives.extend(level)
    if order == 3:
        forcing = [sp.diff(f, mu) for f in rhs]
        derivatives += forcing + [sp.diff(f, variable) for f in forcing for variable in u]
    return sp.lambdify((*u, eps, mu, cosine, sine), derivatives, modules="numpy", cse=True)


def return_jet(initial, eps, mu, order, tol, damping=2, gain=0):
    """Return value and derivatives of the exact one-turn phase map."""
    evaluate = vector_field(order, damping, gain)

    def equations(phase, state):
        phi = math.tau * phase
        deriv = np.asarray(evaluate(*state[:3], eps, mu, math.cos(phi), math.sin(phi)))
        result = np.empty_like(state)
        result[:3] = deriv[:3]
        f1 = deriv[3:12].reshape(3, 3)
        first = state[3:12].reshape(3, 3)
        result[3:12] = (f1 @ first).ravel()
        if order == 1:
            return result
        f2 = deriv[12:39].reshape(3, 3, 3)
        f3 = deriv[39:120].reshape(3, 3, 3, 3)
        second = state[12:39].reshape(3, 3, 3)
        third = state[39:120].reshape(3, 3, 3, 3)
        result[12:39] = (np.einsum("ai,ijk->ajk", f1, second)
                         + np.einsum("aij,ib,jc->abc", f2, first, first)).ravel()
        mix = np.einsum("aij,ibc,jd->abcd", f2, second, first)
        result[39:120] = (np.einsum("ai,ibcd->abcd", f1, third)
                       + np.einsum("aijk,ib,jc,kd->abcd", f3, first, first, first)
                       + mix + mix.swapaxes(2, 3) + mix.swapaxes(1, 3)).ravel()
        # Parameter and mixed state-parameter derivatives at fixed input.
        par = state[120:123]
        mixed = state[123:].reshape(3, 3)
        result[120:123] = f1@par + deriv[120:123]
        result[123:] = (f1@mixed + deriv[123:].reshape(3, 3) @ first
                        + np.einsum("ijk,j,ka->ia", f2, par, first)).ravel()
        return result

    start = np.zeros(12 if order == 1 else 132)
    start[:3] = initial
    start[3:12] = np.eye(3).ravel()
    solve = solve_ivp(equations, (0., 1.), start, method="DOP853",
                      rtol=tol, atol=tol*0.01, max_step=0.125)
    if not solve.success:
        raise ArithmeticError(solve.message)
    if np.min(1 + solve.y[0] + solve.y[2]) < 0.5:
        raise ArithmeticError("The orbit left the phase chart")
    out = solve.y[:, -1]
    values = (out[:3], out[3:12].reshape(3, 3))
    if order == 1:
        return values
    return (*values, out[12:39].reshape(3, 3, 3), out[39:120].reshape(3, 3, 3, 3),
            out[120:123], out[123:].reshape(3, 3))


def shooting_data(point, eps, m, tol, damping=2, gain=0):
    """Avoid subtracting O(eps) slow states to find O(eps**2) residuals.

    Write r=eps R, y=eps Y, z=eps Z with
    Y=Y0+sin(2 pi phase)/(2 pi)+eps U and
    Z=Z0+(1-cos(2 pi phase))/(2 pi)+eps V.
    These substitutions are exact at every eps. U and V start at zero.
    The last nine variables are the physical first variational matrix.
    """
    evaluate = vector_field(1, damping, gain)
    R0, Y0, Z0 = point

    def equations(phase, state):
        phi = math.tau*phase
        c, s = math.cos(phi), math.sin(phi)
        R, U, V = state[:3]
        Y = Y0+s/math.tau+eps*U
        Z = Z0+(1-c)/math.tau+eps*V
        denominator = 1+eps*(R+Z)
        factor = R/(1+math.sqrt(1+eps*R))-R-Z
        result = np.empty_like(state)
        result[:3] = [(1+eps*R)*(Y-eps*R**2+gain*eps**3*R**3)/denominator,
                      (-R-damping*Y+Z+factor*c)/denominator,
                      (m-Z+Y+factor*s)/denominator]
        jac = np.asarray(evaluate(eps*R, eps*Y, eps*Z, eps, eps*m, c, s)[3:]).reshape(3, 3)
        result[3:] = (jac @ state[3:].reshape(3, 3)).ravel()
        return result

    start = np.r_[R0, 0., 0., np.eye(3).ravel()]
    solve = solve_ivp(equations, (0., 1.), start, method="DOP853",
                      rtol=tol, atol=tol*0.01, max_step=0.125)
    if not solve.success:
        raise ArithmeticError(solve.message)
    out = solve.y[:, -1]
    return np.array([out[0]-R0, out[1], out[2]]), out[3:].reshape(3, 3)


def upper_multiplier(A):
    lam = max(np.linalg.eigvals(A), key=lambda x: x.imag)
    if lam.imag <= 0:
        raise ArithmeticError("Complex pair lost while shooting")
    return lam


def normal_form(A, B, C, point):
    lam, weak, ell_r, symmetry, p, q = map_cubic(A, B, C)
    # On the section extend the layer coordinate x = -2r(1+r)/(1+r+z)
    # unchanged in y. In the r-normalization the physical eigenvector has
    # first x-component dx(q). The coefficient scales by its squared modulus.
    r, _, z = point
    dx = np.array([-2*((1+2*r)*(1+r+z)-r*(1+r)), 0., 2*r*(1+r)])/(1+r+z)**2
    ell_x = ell_r / abs(dx@q)**2
    return lam, weak, ell_r, ell_x, symmetry, p, q


@dataclass
class Result:
    eps: float
    mu: float
    mu_over_eps: float
    angle_over_sqrt_eps: float
    weak_minus_one_over_eps: float
    dlogmod_dmu: float
    ell_r: float
    ell_x: float
    fixed_residual: float
    unit_residual: float
    symmetry_residual: float
    r0: float
    y0: float
    z0: float


def critical_point(eps, tol, damping=2, gain=0):
    """Find a critical point without inputting the predicted shift or cubic."""
    def shoot(point, m):
        residual, A = shooting_data(point, eps, m, tol, damping, gain)
        return residual, np.log(abs(upper_multiplier(A)))/eps

    def all_residuals(u):
        a, b = shoot(u[:3], u[3])
        return np.r_[a, b]

    # The finite-difference step in scaled variables is chosen above the
    # roundoff in the divided residual for the smallest eps.
    options = {"xtol": 5e-11, "eps": 2e-10}
    solution = root(all_residuals, np.zeros(4), method="hybr", options=options)
    if np.linalg.norm(solution.fun, ord=np.inf) > 2e-8:
        raise ArithmeticError(solution.message)
    point, m = solution.x[:3], solution.x[3]
    initial = eps*point
    # Re-integrate in physical coordinates, with no harmonic subtraction.
    final, A, B, C, par, mixed = return_jet(initial, eps, eps*m, 3, tol, damping, gain)
    lam, weak, ell_r, ell_x, symmetry, p, q = normal_form(A, B, C, initial)
    tangent = np.linalg.solve(np.eye(3)-A, par)
    total_derivative = mixed + np.einsum("ijk,k->ij", B, tangent)
    slope = np.real((p @ total_derivative @ q)/lam)

    # Check the variational slope by re-solving on both sides.
    step = 0.002
    logs = []
    for m2 in (m-step, m+step):
        local = root(lambda point2: shoot(point2, m2)[0], point, method="hybr", options=options)
        if np.linalg.norm(local.fun, ord=np.inf) > 2e-8:
            raise ArithmeticError(local.message)
        logs.append(shoot(local.x, m2)[1])
    if not logs[0] > 0 > logs[1]:
        raise ArithmeticError("Incorrect side of the multiplier crossing")
    if abs(slope-(logs[1]-logs[0])/(2*step)) > 1e-6:
        raise ArithmeticError("The variational and difference slopes disagree")
    return Result(eps, eps*m, m, np.angle(lam)/math.sqrt(eps),
                  (weak-1)/eps, slope, ell_r, ell_x,
                  np.linalg.norm(final-initial, ord=np.inf), abs(abs(lam)-1),
                  symmetry, *initial)


def validate(results):
    for row in results:
        if not np.isfinite(list(vars(row).values())).all():
            raise AssertionError(row)
        if max(row.fixed_residual, row.unit_residual, row.symmetry_residual) > 5e-10:
            raise AssertionError(row)
        if max(row.ell_x, row.dlogmod_dmu, row.weak_minus_one_over_eps) >= 0:
            raise AssertionError(row)
    # The limits are used only for posterior comparisons.
    for name, predicted in (("mu_over_eps", SHIFT), ("ell_x", CUBIC),
                            ("angle_over_sqrt_eps", 1.),
                            ("weak_minus_one_over_eps", -1.), ("dlogmod_dmu", -1.)):
        errors = np.abs([getattr(row,name)-predicted for row in results])
        if errors[-1] > 0.001 or errors[-1] > 0.1*errors[0]:
            raise AssertionError((name, errors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, help="write all computed quantities")
    parser.add_argument("--refine", action="store_true", help="repeat at a second tolerance")
    args = parser.parse_args()
    results = [critical_point(eps, 8e-13) for eps in GRID]
    validate(results)
    print(" eps         mu/eps        angle/sqrt    (weak-1)/eps  modulus slope  ell_x")
    for r in results:
        print(f"{r.eps:10.6g} {r.mu_over_eps:13.9f} {r.angle_over_sqrt_eps:13.9f} "
              f"{r.weak_minus_one_over_eps:13.9f} {r.dlogmod_dmu:13.9f} {r.ell_x:13.9f}")
    print(f"prediction {SHIFT:13.9f} {1.:13.9f} {-1.:13.9f} {-1.:13.9f} {CUBIC:13.9f}")
    for item in ("fixed_residual", "unit_residual", "symmetry_residual"):
        print(f"max {item} = {max(getattr(r,item) for r in results):.3e}")
    if args.refine:
        repeated = [critical_point(eps, 8e-14) for eps in GRID]
        validate(repeated)
        for name in ("mu_over_eps","angle_over_sqrt_eps","weak_minus_one_over_eps",
                     "dlogmod_dmu","ell_x"):
            error = max(abs(getattr(x,name)-getattr(y,name)) for x,y in zip(results,repeated))
            print(f"max refinement difference in {name} = {error:.3e}")
            if error > 1e-6:
                raise AssertionError((name, error))
    if args.csv:
        with args.csv.open("w", newline="", encoding="utf-8") as out:
            writer = csv.DictWriter(out, fieldnames=list(vars(results[0])), lineterminator="\n")
            writer.writeheader()
            writer.writerows(vars(item) for item in results)


if __name__ == "__main__":
    main()
