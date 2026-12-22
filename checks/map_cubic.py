"""Real Neimark–Sacker coefficient from the first three map derivatives.

All tensors are unscaled Fréchet derivatives. Use the right eigenvector
with first component one. The left eigenvector here is a complex row.
"""

import itertools

import numpy as np


def map_cubic(A, B, C):
    """Kuznetsov--Sacker coefficient. Left row uses bilinear contraction."""
    spectrum, basis = np.linalg.eig(A)
    index = spectrum.imag.argmax()
    lam = spectrum[index]
    if lam.imag <= 0:
        raise ArithmeticError("No conjugate pair in the return spectrum")
    factor = basis[0, index]
    q = basis[:, index]/factor
    p = np.linalg.inv(basis)[index]*factor
    if abs(p@q-1) > 1e-10 or np.linalg.norm(p@A-lam*p) > 1e-8:
        raise ArithmeticError("eigenvector normalization")
    weak = spectrum[np.argmin(abs(spectrum.imag))]

    def bilinear(u, v):
        return np.einsum("ijk,j,k->i", B, u, v)

    h11 = np.linalg.solve(np.eye(3)-A, bilinear(q, q.conj()))
    h20 = np.linalg.solve(lam**2 * np.eye(3)-A, bilinear(q, q))
    triple = np.einsum("ijkl,j,k,l->i", C, q, q, q.conj())
    cubic = p @ (triple+2*bilinear(q, h11)+bilinear(q.conj(), h20))/2
    ell_r = (lam.conjugate()*cubic).real
    symmetry = max(np.max(abs(B-B.swapaxes(1, 2))),
                   *(np.max(abs(C-C.transpose((0, *perm))))
                     for perm in itertools.permutations((1, 2, 3))))
    return lam, weak.real, ell_r, symmetry, p, q
