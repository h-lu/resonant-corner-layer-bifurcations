"""Finite exact-arithmetic checks for the article, without any PDE solver.

Run with --write to replace the three generated files in data/. Without
that option compare in memory. No check here proves a limiting assertion.
"""

from __future__ import annotations

import argparse
import itertools
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"


def require(condition: bool, context: object) -> None:
    if not condition:
        raise ArithmeticError(str(context))


def table(rows: list[tuple]) -> str:
    return "".join("\t".join(map(str, row)) + "\n" for row in rows)


def add(*polys):
    out = [Q(0)] * max(map(len, polys))
    for poly in polys:
        for j, value in enumerate(poly):
            out[j] += value
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def times(poly, other):
    out = [Q(0)] * (len(poly) + len(other) - 1)
    for i, a in enumerate(poly):
        for j, b in enumerate(other):
            out[i + j] += a * b
    return add(out)


def scale(poly, factor):
    return add([factor * value for value in poly])


def derivative(poly):
    return [j * poly[j] for j in range(1, len(poly))] or [Q(0)]


def evaluate(poly, x):
    return sum(value * x**i for i, value in enumerate(poly))


def sphere_average(poly, d, j):
    """Normalized integral with density proportional to (1-x²)^(j+(d-2)/2)."""
    moment = Q(1)
    value = Q(0)
    for i in range(0, len(poly), 2):
        value += poly[i] * moment
        moment *= Q(i + 1, i + 2 * j + d + 1)
    return value


def monic(d, ell, j):
    """Use the differential equation directly, not the three-term recursion."""
    n = ell - j
    p = [Q(0)] * n + [Q(1)]
    for i in range(n - 2, -1, -2):
        p[i] = -p[i + 2] * Q((i + 2) * (i + 1), (n - i) * (n + i + 2 * j + d - 1))
    return p


def recurrence_entry(d, ell, j):
    return Q((ell - j) * (ell + j + d - 2), (2 * ell + d - 1) * (2 * ell + d - 3))


def dimension(d, ell):
    return comb(ell + d, d) - (comb(ell + d - 2, d) if ell >= 2 else 0)


@lru_cache(maxsize=None)
def one_moment(n):
    return 0 if n % 2 else prod(range(1, n, 2))


@lru_cache(maxsize=None)
def gaussian_numerator(ell):
    """Integrate (L1 L2 L3)^ell in three independent normal coordinates.

    Write the coordinates as (z,x,y). The vectors in the (x,y) plane
    are (1,0), (-1/2,+sqrt(3)/2), (-1/2,-sqrt(3)/2). Their product of
    linear forms is z³ + 3 z (x²+y²)/4 - i x³/4 + 3 i x y²/4.
    """
    moment = Q(0)
    for a in range(ell + 1):
        for b in range(ell + 1 - a):
            for c in range(ell + 1 - a - b):
                for e in range(ell + 1 - a - b - c):
                    f = ell - a - b - c - e
                    z, x, y = 3 * a + b + c, 2 * b + 3 * e + f, 2 * c + 2 * f
                    if z % 2 or x % 2 or y % 2:
                        continue
                    require((e + f) % 2 == 0, "imaginary monomial survived")
                    multi = factorial(ell) // prod(factorial(t) for t in (a, b, c, e, f))
                    sign = (-1) ** (e + (e + f) // 2)
                    term = sign * multi * Q(3 ** (b + c + f), 4 ** (ell - a))
                    moment += term * prod(one_moment(t) for t in (z, x, y))
    return moment


def spherical_checks():
    rows = [("N", "ell", "negative_offset", "compression_entries",
             "zonal_gap", "normalized_zonal_cubic_squared", "three_form_average")]
    entries = 0
    for N, ell in itertools.product(range(3, 10), range(2, 17, 2)):
        d = N - 1
        offset = sum(dimension(d, i) for i in range(ell))
        require(offset == comb(ell + d - 1, d) + comb(ell + d - 2, d), (N, ell))
        require(sum(dimension(d - 1, i) for i in range(ell + 1)) == dimension(d, ell),
                ("separation dimensions", N, ell))
        compression = []
        for j in range(ell + 1):
            p = monic(d, ell, j)
            p2 = times(p, p)
            expectation = sphere_average([0, 0] + p2, d, j) / sphere_average(p2, d, j)
            target = recurrence_entry(d, ell + 1, j) + recurrence_entry(d, ell, j)
            require(expectation == target, ("compression", N, ell, j))
            compression.append(((d + 1) * expectation - 1) / d)
            entries += 1
        gap = compression[0] - max(compression[1:])
        require(gap > 0 and dimension(d - 1, 0) == 1, ("simple largest entry", N, ell))
        zonal = monic(d, ell, 0)
        norm2 = sphere_average(times(zonal, zonal), d, 0)
        cubic = sphere_average(times(times(zonal, zonal), zonal), d, 0)
        require(sum(zonal) > 0 and cubic > 0, ("oriented zonal moment", N, ell))
        cubic2 = cubic**2 / norm2**3
        half = ell // 2
        radial = prod(N + 2 * i for i in range(3 * half))
        exact = gaussian_numerator(ell) / radial
        identity = (Q(factorial(ell), factorial(half))**3
                    * Q(3, 2)**(3 * half) / radial)
        require(exact == identity and exact > 0, ("Gaussian integral", N, ell))
        # The three complex harmonics have L² norm <= 1 in probability measure.
        require(cubic2 * dimension(d, ell)**3 >= exact**4, ("tensor bound", N, ell))
        rows.append((N, ell, offset, ell + 1, gap, cubic2, exact))
    return table(rows), entries


def normal_checks():
    # Differentiation in z after factoring out sech(z)^m. The variable is t=tanh(z).
    def dz(poly, m):
        return add(times([1, 0, -1], derivative(poly)), times([0, -m], poly))

    for m, poly, level in ((3, [1], -5), (1, [-1, 0, 5], 3)):
        kinetic = scale(dz(dz(poly, m), m), -1)
        shifted = times([-8 - level, 0, 12], poly)
        require(add(kinetic, shifted) == [0], ("comparison spectrum", level))
    w = [-2, 0, 3]
    require(scale(dz(dz(w, 0), 0), Q(1, 2)) == add(times(w, w), [-1]),
            "comparison equation")
    leftover = Q(3**2, 2 * 4) - 1
    upper = -2 + 2 * leftover * Q(5, 3) + (1 + leftover) * Q(1, 3)
    require(upper == -Q(29, 24), "normal sign coefficient")
    return {"even_levels_in_scaled_units": [-5, 3], "moment_remainder": str(leftover),
            "sign_upper_in_units_q0_squared_over_astar": str(upper)}


def integral_average(poly, center, radius):
    """Integral on [-1,1] of poly(center + radius*s), divided by 2."""
    return sum(coefficient * Q(comb(i, k), k + 1)
               * center**(i - k) * radius**k
               for i, coefficient in enumerate(poly) for k in range(0, i + 1, 2))


def schur_checks():
    """Construct real symmetric arrow matrices with a prescribed eigenvalue.

    The remaining block has both signs. Verify the eigenpair by direct
    multiplication, then compare the two scalar Schur complements.
    """
    tests = 0
    for exponent, sign, sep, shift in itertools.product(
            [8, 40, 128, 256], [-1, 0, 1], [1, 3], [Q(-1), Q(1, 17), Q(5)]):
        mu = Q(sign, 10**exponent)
        gap = Q(1, 10**sep)
        diagonal = [-2*gap, gap, Q(1)]
        v = [Q(1, 7)*gap**2, shift*gap**3, -gap**4]
        tail = [-w / (d-mu) for d, w in zip(diagonal, v)]
        first = mu - sum(w*t for w, t in zip(v, tail))
        matrix = [[first] + v]
        for i, (d, w) in enumerate(zip(diagonal, v)):
            row = [w, 0, 0, 0]
            row[i+1] = d
            matrix.append(row)
        eigenvector = [1] + tail
        require([sum(a*b for a, b in zip(row, eigenvector)) for row in matrix]
                == [mu*t for t in eigenvector], "Schur eigenpair")
        gx = first - sum(w*w/d for d, w in zip(diagonal, v))
        correction = sum(w*w / (d*(d-mu)) for d, w in zip(diagonal, v))
        require(gx == mu*(1+correction) and correction > 0, "Schur scalar identity")
        tests += 1
    return tests


def spectral_coordinates(m, calibrated, q, curvature, center, radius, eta, totals):
    """Check the eigenvalue equation and the singular-point derivatives in §7.

    Work in Q[t,Y]/(Y² + m(t)) after clearing the denominator q(t).
    Reduce each power of Y to a polynomial or Y times a polynomial.
    """
    q_level = [[0], add([2], scale(times(q, m), Q(1, 13))),
               scale(q, Q(1, 11)), scale(q, Q(1, 13))]
    reduced = [[0], [0]]
    for degree, polynomial in enumerate(q_level):
        for _ in range(degree // 2):
            polynomial = times(polynomial, scale(m, -1))
        reduced[degree % 2] = add(reduced[degree % 2], polynomial)
    shift = scale(m, -Q(1, 11))
    require(reduced[0] == times(q, shift) and reduced[1] == [2], "affine level coordinate")
    require(scale(m, -reduced[1][0]**2) == scale(times(times(q, q), calibrated), -4),
            "centered level square")
    totals["spectral_reductions"] += 1

    # Differentiate the original equation Y²+m(t)=0 directly.
    if eta > 0:
        for side in (-1, 1):
            t = center + side * radius
            mu_y = evaluate(q_level[1], t) / evaluate(q, t)
            t_yy = -2 / evaluate(derivative(m), t)
            normalized = radius * t_yy / mu_y**2
            require(normalized == side / (4 * evaluate(curvature, t)), "fold curvature")
            totals["fold_curvatures"] += 1
    elif eta == 0:
        mu_y = evaluate(q_level[1], center) / evaluate(q, center)
        y_t_squared = -evaluate(derivative(derivative(m)), center) / 2
        require(mu_y > 0 and evaluate(derivative(shift), center) == 0, "crossing tangent")
        require(mu_y**2 * y_t_squared == 4 * evaluate(curvature, center), "crossing slopes")
        totals["crossing_slope_pairs"] += 1


def interpolation_checks():
    totals = {"spectral_reductions": 0, "fold_curvatures": 0, "crossing_slope_pairs": 0}
    rows = [("delta", "center_factor", "eta", "half_distance_over_delta",
             "mean_residual", "slope_residual", "kind", "roots_at_zero",
             "minimum_level_separation_squared_or_na")]
    # Use a nonconstant calibration s=q(t)^2 and a slowly varying curvature.
    # The polynomials here are scalar test functions, without a PDE solver.
    q = [1, Q(1, 17)]
    calibration = times(q, q)
    curvature = [1, Q(1, 19), Q(1, 23)]
    tiny = Q(1, 10**168)
    radii = {-Q(1): Q(0), -tiny: Q(0), Q(0): Q(0),
             tiny: Q(1, 10**84), Q(1, 4): Q(1, 2), Q(1): Q(1)}
    for delta, c, eta in itertools.product(
            [Q(1, 16), Q(1, 2**56), Q(1, 10**128)],
            [-Q(1), -Q(1, 2), Q(0), Q(1, 2), Q(1)], radii):
        center = c * delta
        radius = delta * radii[eta]
        require(radius**2 == delta**2 * max(eta, 0), "half-distance")
        square = times([-center, Q(1)], [-center, Q(1)])
        target = min(eta, 0) * delta**2
        calibrated = add(scale(times(curvature, add(square, [-radius**2])), -1), [target])
        m = times(calibration, calibrated)
        spectral_coordinates(m, calibrated, q, curvature, center, radius, eta, totals)
        for function in (calibrated, m):
            # Upper bound on the full interval |t|<=1/4 from the coefficients.
            second = derivative(derivative(function))
            bound = second[0] + sum(abs(x) * Q(1, 4)**i for i, x in enumerate(second) if i)
            require(bound < 0, ("concavity", delta, c, eta))
        left, right = evaluate(m, center - radius), evaluate(m, center + radius)
        mean_error = (left + right) / 2 - target * evaluate(calibration, center)
        slope = integral_average(derivative(m), center, radius)
        direct = ((right-left)/(2*radius) if radius else evaluate(derivative(m), center))
        slope_error = slope - target * evaluate(derivative(calibration), center)
        require(mean_error == slope_error == 0 and slope == direct, ("targets", delta, c, eta))
        if radius:
            require(evaluate(derivative(m), center - radius) > 0
                    > evaluate(derivative(m), center + radius), "fold orientation")
        root_count = 1 if m[0] == 0 else 2 * int(m[0] < 0)
        require(root_count == 1 + int(c*c > eta) - int(c*c < eta), ("roots", c, eta))
        kind = "gap" if eta > 0 else "crossing" if eta == 0 else "two_graphs"
        split = "na"
        if eta < 0:
            # Test a nonlinear analytic level with nonzero even and cubic terms.
            # At the two real roots Y²=-m the quotient D(t,-m) is 1/q(t).
            def level(t, y):
                return 2*y/evaluate(q, t) + y**2/11 + y*(y**2+evaluate(m, t))/13

            y = evaluate(q, center) * delta * (1 if eta == -1 else Q(1, 10**84))
            require(y**2 == -evaluate(m, center), "two calibrated roots")
            difference = level(center, y) - level(center, -y)
            split = difference**2
            require(difference > 0 and split == -16*target
                    and evaluate(derivative(calibrated), center) == 0, "minimum separation")
            require(evaluate(derivative(m), center) != 0, "nontrivial derivative correction")
        rows.append((delta, c, eta, radii[eta], mean_error, slope_error, kind, root_count, split))
    return table(rows), totals


def times_complex(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def norm2(a):
    return a[0]**2 + a[1]**2


def convolve(u, v):
    waves = {(1, 1): u, (1, -1): v, (-1, -1): (u[0], -u[1]), (-1, 1): (v[0], -v[1])}
    square = {}
    for (k, a), (l, b) in itertools.product(waves.items(), repeat=2):
        freq = (k[0] + l[0], k[1] + l[1])
        previous = square.get(freq, (0, 0))
        prod_ab = times_complex(a, b)
        square[freq] = tuple(x + y for x, y in zip(previous, prod_ab))
    require(set(waves).isdisjoint(square), "quadratic resonance among formal phases")
    return square


def phase_counts(B, C, sign):
    """Endpoint multiplicity bounds from normal Hessians and phase Betti numbers."""
    require(B > 0 and C not in [-B, B] and sign in [-1, 1], "regular coefficients")
    counts = [0] * 5
    counts[4 if sign < 0 else 0] = 1
    spaces = []

    def contribute(normal, betti, multiplicity):
        offset = sum(v < 0 for v in normal)
        for j, value in enumerate(betti):
            counts[offset+j] += multiplicity * value
        spaces.append([offset, offset+len(betti)-1])

    if sign < 0:
        r2 = 1 / B
        contribute([2, C*r2-1, C*r2-1], [1, 1], 2)
    if sign * (B+C) < 0:
        r2 = -sign / (B+C)
        contribute([2*r2*(B+C), 2*r2*(B-C)], [1, 2, 1], 1)
    return counts, spaces


def sector_checks():
    results = {}
    for name, C in [("C>B", Q(3)), ("C<-B", Q(-3)), ("-B<C<B", Q(1, 2))]:
        left, left_spaces = phase_counts(Q(1), C, -1)
        right, right_spaces = phase_counts(Q(1), C, 1)
        if not right_spaces:
            # On the right only the central root exists. A fold changes the total by two.
            folds = (sum(left) - sum(right)) // 2
        else:
            # The central root has index four on the left and zero on the right.
            absent = [min(lo for lo, _ in left_spaces) > 0, max(hi for _, hi in right_spaces) < 4]
            require(all(absent), ("support of endpoint indices", name))
            required_changes = [set((0, 1)), set((3, 4))]
            require(required_changes[0].isdisjoint(required_changes[1]), "different folds")
            folds = sum(absent)
        results[name] = {"negative": left, "positive": right, "folds": folds}
    require([results[key]["folds"] for key in results] == [4, 2, 4], "fold counts")
    return results


def wave_checks():
    # Four independent formal inverse pairings, indexed by absolute frequencies.
    pairings = [(0, 0), (2, 2), (2, 0), (0, 2)]
    samples = [(0, 0), (2, -3), (-1, 0), (1, 4), (0, 1), (3, 3)]
    quartics = 0
    for u, v in itertools.product(samples, repeat=2):
        square = convolve(u, v)
        x, y = norm2(u), norm2(v)
        for key in pairings:
            true = -sum(norm2(z) for freq, z in square.items() if tuple(map(abs, freq)) == key)
            B = -4 * (key == (0, 0)) - 2 * (key == (2, 2))
            C = -4 * (key != (2, 2))
            require(true == B * (x*x + y*y) + 2 * C * x*y, ("quartic", u, v, key))
            quartics += 1

    norm_checks = 0
    for B, C, j in itertools.product([Q(1), Q(2, 3)],
                                     [Q(-3), Q(-1), Q(0), Q(1), Q(3), Q(1, 10**36)-1],
                                     range(33)):
        x, y = Q(j, 32), 1 - Q(j, 32)
        computed = x * (B*x + C*y)**2 + y * (B*y + C*x)**2
        identity = B**2 * (1 - 4*x*y) + (B + C)**2 * x*y
        require(computed == identity, ("field norm", B, C, x))
        require(computed >= min(B**2, (B+C)**2 / 4), "degree bound")
        norm_checks += 1
    # At each annulus the sector angles divided by pi are 1/6,1/6,1/6.
    quarter_area = (1 - Q(1, 2)**2) / 4
    endpoints = sector_checks()
    outside = endpoints["C>B"]["folds"]
    inside = endpoints["C<-B"]["folds"]
    generic = quarter_area * (2 * outside + inside) / 3
    require(quarter_area == Q(3, 16) and generic == Q(5, 8), "sector lower bound")
    return {"quartic_convolutions": quartics, "squared_field_norms": norm_checks,
            "quadrant_area_in_units_pi_astar": str(quarter_area),
            "sector_counts": [outside, inside, outside], "endpoint_bounds": endpoints,
            "generic_bound_in_units_pi_astar_over_rho": str(generic)}


def outputs():
    sphere, entries = spherical_checks()
    interpolation, coordinates = interpolation_checks()
    report = {"arithmetic": "integers and fractions", "normal": normal_checks(),
              "schur_matrices": schur_checks(),
              "sphere_cases": len(sphere.splitlines()) - 1, "compression_entries": entries,
              "polynomial_cases": len(interpolation.splitlines()) - 1,
              "spectral_coordinates": coordinates, "waves": wave_checks()}
    return {"sphere.tsv": sphere, "interpolation.tsv": interpolation,
            "checks.json": json.dumps(report, sort_keys=True, indent=2) + "\n"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the three data files")
    args = parser.parse_args()
    for name, contents in outputs().items():
        path = DATA / name
        if args.write:
            DATA.mkdir(exist_ok=True)
            path.write_bytes(contents.encode("utf-8"))
        else:
            require(path.read_bytes() == contents.encode("utf-8"), f"data mismatch in {name}")
        print(("Generated " if args.write else "Verified ") + name)


if __name__ == "__main__":
    main()
