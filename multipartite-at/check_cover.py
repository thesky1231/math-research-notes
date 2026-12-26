#!/usr/bin/env python3
"""Small numerical diagnostics for the Fourier-grid product cover.

Run with Python 3.9+ and NumPy. This script exercises finite matrix
identities, the averaging step, and the scalar majorant on small examples.
These examples are outside the theorem's size range. Floating-point tests
are diagnostics only. They do not certify any universal estimate.
"""
import os
from itertools import product
from math import exp, pi, sqrt

for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np

if not __debug__:
    raise SystemExit("Run without -O to enable all assertions.")


def columns(x):
    k = len(x)
    freqs = (np.arange(k) - (k-1)/2) * (2j*pi/k)
    return np.exp(freqs[:, None] * x[None, :]) / sqrt(k)


def slopes(x):
    k = len(x)
    v = columns(x)
    dv = ((np.arange(k) - (k-1)/2) * (2j*pi/k))[:, None] * v
    return np.stack([np.outer(dv[:, i], v[:, i].conj())
                     + np.outer(v[:, i], dv[:, i].conj()) for i in range(k)])


def distance_sq(u):
    return sum((np.linalg.svd(u, compute_uv=False)-1)**2)


def decomposition(u, h, t):
    k = len(t)
    y = np.einsum("i,ijk->jk", t, h)
    b = np.eye(k)-y
    w = u.conj().T @ b @ u
    assert np.linalg.eigvalsh(b)[0] > .5
    loss = -np.linalg.slogdet(u)[1]
    gap = np.trace(w).real-k-np.linalg.slogdet(w)[1]
    dual = (np.trace(u @ u.conj().T @ y).real + np.linalg.slogdet(b)[1] + gap)/2
    assert abs(loss-dual) < 1e-10
    return loss, gap


def lagrange_test(centers):
    k = len(centers)
    z = np.exp(2j*pi*centers/k)
    m = z[None, :]**np.arange(k)[:, None]/sqrt(k)
    b = np.linalg.inv(m) @ np.diag(np.arange(k)/k) @ m
    diffs = z[:, None]-z[None, :]
    np.fill_diagonal(diffs, 1)
    derivative = np.prod(diffs, axis=1)
    d = np.abs(derivative)
    s = derivative/d
    h = s[:, None]*(b-b.conj().T)*np.conj(s[None, :])
    left = k*(z[None, :]-z[:, None])*np.conj(z[None, :])*h
    right = d[None, :]/d[:, None]-d[:, None]/d[None, :]
    assert np.max(np.abs(left-right)) < 1e-9


def averaged_tests(centers, choices):
    k = len(centers)
    h = slopes(centers)
    loss = gap = kdist = q2 = q4 = tail = 0.
    for rows in product(*choices):
        prob = float(np.prod([v[0] for v in rows]))
        t = np.array([v[1] if v[2] else 0. for v in rows])
        y = centers + np.array([v[1] for v in rows])
        l, g = decomposition(columns(y), h, t)
        loss += prob*l
        gap += prob*g
        kdist += prob*distance_sq(columns(y-t))
        q2 += prob*sum(t**2)
        q4 += prob*sum(t**4)
        tail += prob*sum(not v[2] for v in rows)
    a = pi*pi/6*(1-1/(k*k))
    assert loss >= a*q2-700*q4+gap/2-1e-10
    assert kdist <= 7000*q4+8*gap+1e-10
    assert loss >= a*q2-1200*q4+kdist/16-1e-10
    assert tail <= 4e8*kdist+1e-10


def scalar_tests():
    count = 0
    for k in (4, 5, 16, 10000):
        a = pi*pi/6*(1-1/(k*k))
        for n in (200000, 10**7, 10**12):
            for index in range(1001):
                s = index/100000
                u = n*s*s
                v = exp(-n*(a*s*s-3000*s**4))
                upper = exp(-a*u)+30000/n*exp(-a*u/2)
                assert v <= upper*(1+1e-11) + 1e-300
                count += 1
    return count


def main():
    rng = np.random.default_rng(4706)
    matrices = balanced = conditional = 0
    for k in [4, 5, 6, 7, 8, 10, 14, 18, 26]:
        for amp in [0., .0001, .005, .1, .5]:
            centers = np.arange(k) + amp*(rng.random(k)-.5)
            lagrange_test(centers)
            t = rng.normal(size=k)
            t = .004*t/np.max(np.abs(t))
            decomposition(columns(centers+t), slopes(centers), t)
            matrices += 1
            if k <= 8:
                choices = [[(.5, x, True), (.5, -x, True)] for x in t]
                averaged_tests(centers, choices)
                balanced += 1
            if k <= 6:
                # Conditional near-sample mean is zero. The outlying atom
                # is left unchanged in the collapsed transversal.
                choices = [[(.4, .0007, True), (.4, -.0007, True), (.2, .13, False)]
                           for _ in range(k)]
                averaged_tests(centers, choices)
                conditional += 1
    print("Pointwise determinant and Lagrange identities:", matrices)
    print("Independent sign averages:", balanced)
    print("Mixed near and outlying averages:", conditional)
    print("Scalar majorant samples:", scalar_tests())
    print("All numerical diagnostics passed.")


if __name__ == "__main__":
    main()
