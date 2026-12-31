#!/usr/bin/env python3
# /// script
# dependencies = ["mpmath>=1.3,<2"]
# ///
"""Compute a principal-sheet contour via real Gamma integrals and directly.

Run with uv run --script example.py
The two calculations enter on the upper ray and leave on the lower one.
The discrepancy is a numerical check. There is no certified error bound.
"""

import argparse

from mpmath import mp


def gamma_sum(t, k, modes):
    """Sum the odd modes after putting r = exp(y)/(k+1) in each integral."""
    c = mp.log(2)
    omega = mp.pi / c
    weights = []
    for m in range(modes):
        eta = (2 * m + 1) * omega
        weights.append(mp.exp(-mp.pi * eta / 2) / (c * mp.gamma(1 - mp.j * eta)))

    log_t = mp.log(t)
    # The step resolves the highest retained frequency in log r.
    n = max(48, 4 * modes)
    total = mp.mpc(0)
    for j in range(-46 * n, 4 * n + 1):
        r = mp.exp(mp.mpf(j) / n) / (k + 1)
        z = mp.exp(-mp.j * omega * mp.log(r))
        zz = z * z
        poly = 0
        for w in reversed(weights):
            poly = w + zz * poly
        turns = mp.exp(-2 * omega * k * r) * (-mp.expm1(-2 * omega * r))
        phase = mp.exp(-mp.j * (r / c) * log_t)
        total += z * poly * turns * mp.gamma(1 + mp.j * r / c) * phase
    return total / n


def direct(t, k, theta):
    """Integrate in w = log(t) + v log(2), with the connector at Re w = 0."""
    c = mp.log(2)
    log_t = mp.log(t)
    a = theta + 2 * mp.pi * k
    b = a + 2 * mp.pi
    stop = mp.log(110 / mp.cos(theta))

    def integrand(w):
        v = (w - log_t) / c
        z = mp.log(v) / c
        return mp.exp(-mp.exp(w)) / (2 * mp.j * c * c * v * mp.sin(mp.pi * z))

    rays = mp.quad(lambda u: integrand(u + mp.j * a) - integrand(u + mp.j * b),
                   [0, stop / 2, stop])
    seam = mp.quad(lambda y: mp.j * integrand(mp.j * y), [a, (a + b) / 2, b])
    return rays - seam


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--x", default="0.5", help="real input in (0,1)")
    parser.add_argument("--k", type=int, default=0, help="lower ray index")
    parser.add_argument("--modes", type=int, default=16, help="odd modes retained")
    args = parser.parse_args()
    with mp.workdps(36):
        try:
            x = mp.mpf(args.x)
        except (ValueError, ZeroDivisionError):
            parser.error("--x must be a real number")
        if not 0 < x < 1 or args.k < 0 or args.modes < 1:
            parser.error("require 0 < x < 1, k >= 0 and modes >= 1")
        t = -mp.log(x)
        approx = gamma_sum(t, args.k, args.modes)
        ref = direct(t, args.k, mp.pi / 4)
        print(f"Gamma sum ({args.modes} modes)  {mp.nstr(approx, 17)}")
        print(f"Direct integral       {mp.nstr(ref, 17)}")
        print(f"Absolute discrepancy  {mp.nstr(abs(approx - ref), 5)}")


if __name__ == "__main__":
    main()
