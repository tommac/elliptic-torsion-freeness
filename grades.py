"""Finite checks of the universal pair in Sections 2 and 3.

Run with python3 -I -B grades.py.  No external data or packages are used.
Products are computed modulo p^9 and s^9.  To read eight coefficients of D
in the graded Lie module we retain the ninth scalar coefficient in the
algebra, since D reduces to s in characteristic two.

These are examples.  Finite rank tests do not establish generation for all
primes or truncations, analytic linearization, or the arithmetic theorems.
"""

N = 8
PRECISION = 9
PRIMES = (2, 3, 5, 7, 11)
SHIFTS = (-1, 0, 1)


def check(ok, description):
    if not ok:
        raise ArithmeticError(description)


class Pair:
    """Sparse elements with keys (basis index in 1,X,Y,XY, degree in s)."""

    def __init__(self, p, a):
        self.p, self.mod = p, p ** PRECISION
        x = a * a - 1
        # Each triple is a coefficient, basis index, and power of s.
        self.table = (
            (((1, 0, 0),), ((1, 1, 0),), ((1, 2, 0),), ((1, 3, 0),)),
            (((1, 1, 0),), ((x, 0, 0),), ((1, 3, 0),), ((x, 2, 0),)),
            (((1, 2, 0),), ((1, 0, 1), (-1, 3, 0)), ((x, 0, 0),),
             ((1, 2, 1), (-x, 1, 0))),
            (((1, 3, 0),), ((1, 1, 1), (-x, 2, 0)), ((x, 1, 0),),
             ((1, 3, 1), (-x * x, 0, 0))),
        )
        self.basis = [{(i, 0): 1} for i in range(4)]
        self.one, self.X, self.Y, xy = self.basis
        self.s = {(0, 1): 1}
        self.D = self.lin((2, xy), (-1, self.s))
        self.letters = [self.lin((a, self.one), (1, z)) for z in (self.X, self.Y)]

    def normalize(self, terms):
        return {k: c % self.mod for k, c in terms.items() if c % self.mod}

    def lin(self, *parts):
        out = {}
        for c, z in parts:
            for k, b in z.items():
                out[k] = out.get(k, 0) + c * b
        return self.normalize(out)

    def mul(self, z, w):
        out = {}
        for (i, j), c in z.items():
            for (r, t), b in w.items():
                if j + t > N:
                    continue
                for factor, u, shift in self.table[i][r]:
                    degree = j + t + shift
                    if degree <= N:
                        k = (u, degree)
                        out[k] = out.get(k, 0) + c * b * factor
        return self.normalize(out)

    def bar(self, z):
        # The involution sends XY to s - XY.
        out = {(i, j): (c if i == 0 else -c) for (i, j), c in z.items()}
        for (i, j), c in z.items():
            if i == 3 and j < N:
                k = (0, j + 1)
                out[k] = out.get(k, 0) + c
        return self.normalize(out)

    def conjugate(self, g, z):
        return self.mul(self.mul(g, z), self.bar(g))

    def power(self, g, exponent):
        acc = self.one
        while exponent:
            if exponent & 1:
                acc = self.mul(acc, g)
            exponent //= 2
            if exponent:
                g = self.mul(g, g)
        return acc

    def grade(self, g, k):
        """Read (g-1)/p^k mod p on X,Y,D through s^(N-1)."""
        p, divisor = self.p, self.p ** k
        diff = self.lin((1, g), (-1, self.one))
        check(all(c % divisor == 0 for c in diff.values()), "congruence depth")
        check(self.mul(g, self.bar(g)) == self.one, "norm of word")

        def coeff(i, j):
            return (diff.get((i, j), 0) // divisor) % p

        d = [(-coeff(0, j + 1)) % p for j in range(N)]
        check(coeff(0, 0) == 0, "constant scalar")
        check(all(coeff(3, j) == 2 * d[j] % p for j in range(N)), "D coordinates")
        return [coeff(i, j) for i in (1, 2) for j in range(N)] + d


def insert(rows, v, p):
    """Insert a row into a modular echelon basis, returning independence."""
    for i in range(len(v)):
        if v[i] == 0:
            continue
        if i not in rows:
            inv = pow(v[i], -1, p)
            rows[i] = [(inv * c) % p for c in v]
            return True
        v = [(c - v[i] * d) % p for c, d in zip(v, rows[i])]
    return False


def identities(r, a):
    mul, lin = r.mul, r.lin
    X, Y, D = r.X, r.Y, r.D
    x = a * a - 1
    for u in r.basis:
        for v in r.basis:
            check(r.bar(mul(u, v)) == mul(r.bar(v), r.bar(u)), "anti-involution")
            for w in r.basis:
                check(mul(mul(u, v), w) == mul(u, mul(v, w)), "associativity")
    check(mul(X, X) == mul(Y, Y) == lin((x, r.one)), "squares")
    check(lin((1, mul(X, Y)), (1, mul(Y, X))) == r.s, "polarization")

    def bracket(u, v):
        return lin((1, mul(u, v)), (-1, mul(v, u)))

    check(bracket(X, Y) == D, "[X,Y]")
    check(bracket(X, D) == lin((4 * x, Y), (-2, mul(r.s, X))), "[X,D]")
    check(bracket(Y, D) == lin((2, mul(r.s, Y)), (-4 * x, X)), "[Y,D]")
    for g in r.letters:
        check(mul(g, r.bar(g)) == r.one, "norm of generator")
        for z in r.basis:
            first = r.conjugate(g, z)
            second = r.conjugate(g, first)
            quadratic = lin((1, second), (2 - 4 * a * a, first), (1, z))
            check(r.conjugate(g, quadratic) == quadratic, "adjoint cubic")


def grades(r):
    """Use genuine words in A,B for all test vectors in grades 2 and 4."""
    p = r.p
    seeds = [r.power(g, p * p) for g in r.letters]
    for i, seed in enumerate(seeds):
        check(r.grade(seed, 2) == [int(j == i * N) for j in range(3 * N)],
              "initial direction")
    rows, words, projection = {}, [], {}
    queue = list(seeds)
    while queue:
        g = queue.pop()
        v = r.grade(g, 2)
        if insert(rows, v, p):
            words.append((g, v))
            insert(projection, v[:2 * N], p)
            queue.extend(r.conjugate(letter, g) for letter in r.letters)
    check(len(projection) == 2 * N, "X,Y projection in grade 2")
    if p != 2:
        check(len(rows) == 3 * N, "odd grade 2")

    lifted, fourth = {}, {}
    for g, v in words:
        # Lift the grade via group powers, independently recomputing its entries.
        u = r.power(g, p)
        check(r.grade(u, 3) == v, "grade 3 lift")
        w = r.grade(r.power(u, p), 4)
        check(w == v, "grade 4 lift")
        insert(lifted, w, p)
        insert(fourth, w, p)
    for g, v in words:
        # The actual group commutator has leading term [v,Y].
        comm = r.mul(r.conjugate(g, seeds[1]), r.bar(seeds[1]))
        w = r.grade(comm, 4)
        expected = [0] * N + [0] + [(-2 * c) % p for c in v[2 * N:-1]] + v[:N]
        check(w == expected, "leading term of group commutator")
        insert(fourth, w, p)
    check(len(fourth) == 3 * N, "full grade 4")
    return len(rows), len(projection), len(lifted), len(fourth)


def main():
    count = 0
    print("Eight coefficients on each of X,Y,D. Word arithmetic modulo p^9 and s^9.")
    print("Ranks below refer to the tested families of words only.")
    print("p  c in a=1+c*p^3   grade 2  X,Y projection   lifts   grade 4 with brackets")
    for p in PRIMES:
        for c in SHIFTS:
            a = 1 + c * p ** 3
            r = Pair(p, a)
            identities(r, a)
            rank, xy, lifted, full = grades(r)
            print(f"{p:2d} {c:8d} {rank:17d} {xy:15d} {lifted:7d} {full:18d}")
            count += 1
    print(f"PASS: {count} parameter pairs, {64 * count} basis associativity checks, "
          f"{8 * count} adjoint cubic checks, rank {3 * N} in every grade 4 test.")


if __name__ == "__main__":
    main()
