"""Dimension tests and mixed-cover ramification, independent of the arithmetic inputs."""
from itertools import combinations, product
from math import gcd, prod
from sympy import Matrix, Poly, QQ, Rational, real_root, sqrt, symbols


def projection_tests():
    # Enumerate all pairs of subsets of the seven nonzero 0/1 triples.
    # A triple can belong to both pools. Check actual independent choices
    # against the three dimensions. Work over Q and over F_2 separately.
    cols = [v for v in product(range(2), repeat=3) if any(v)]
    pairs = 0
    for p in (0, 2):
        def independent(mask):
            idx = [i for i in range(len(cols)) if mask >> i & 1]
            if not idx:
                return True
            if len(idx) > 3:
                return False
            mat = Matrix([cols[i] for i in idx])
            for indices in combinations(range(3), len(idx)):
                det = int(mat.extract(range(len(idx)), indices).det())
                if (det % p if p else det):
                    return True
            return False

        space = range(1 << len(cols))
        ind = [independent(i) for i in space]
        subsets = [[j for j in space if j & mask == j and ind[j]] for mask in space]
        dim = [max(j.bit_count() for j in s) for s in subsets]
        for a, b in product(space, repeat=2):
            realized = {(r.bit_count(), s.bit_count())
                        for r in subsets[a] for s in subsets[b]
                        if not r & s and ind[r | s]}
            e, f, total = dim[a], dim[b], dim[a | b]
            expected = {(r, s) for r in range(e+1) for s in range(f+1)
                        if r+s <= total}
            assert expected == realized
            assert all(f+min(r, total-f)-r >= s for r,s in realized)
            pairs += 1
    return pairs


def actual_branch():
    x = symbols('x')
    rho, a = sqrt(Rational(2,3)), real_root(Rational(2,3), 3)
    field = QQ.algebraic_field(rho, a)
    square = Poly((3*x*x-2)*(6*x*x-5), x, domain=field)
    assert square.sqf_part().degree() == 4
    for offset, b23 in [(a-rho, 1), (0, 0)]:
        cube = Poly(3*(x+offset)**3-2, x, domain=field)
        assert cube.sqf_part().degree() == 3
        common = square.gcd(cube)
        assert common.degree() == b23
        if b23:
            assert common.monic() == Poly(x-rho, x, domain=field)


def check_covers():
    count = 0
    for r, s in product(range(2, 9),range(1,6)):
        n2, n3 = 2**r, 3**s
        n = n2*n3
        # In a tower, above a point with index two the base-changed cubic
        # still has full local index three. Also compute the reverse tower.
        for b2, b3 in product(range(4, 13),range(3, 12)):
            for cross in range(min(b2,b3)+1):
                chi2 = 2*n2-b2*(n2//2)
                chi3 = 2*n3-b3*(n3//3)*2
                chi = n3*chi2-((b3-cross)*n2+cross*(n2//2))*(n3//3)*2
                rev = n2*chi3-((b2-cross)*n3+cross*(n3//3))*(n2//2)
                local = 2*n-sum(m*(n-n//k) for k,m in
                                  [(2,b2-cross),(3,b3-cross),(6,cross)])
                assert gcd(n2,n3)==1 and prod([n2,n3]) == n
                assert chi == rev == local and chi % 2 == 0
                assert 6*chi == n*(12-3*b2-4*b3+2*cross)
                if (n, b2, b3) == (12, 4, 3) and cross <= 1:
                    assert 1-chi//2 == (13,11)[cross]
                    assert 3*(n//4+n//3) == 21
                count += 1
    return count


if __name__ == '__main__':
    actual_branch()
    pairs, towers = projection_tests(), check_covers()
    print(f"Rank tests: {pairs} pairs of vector configurations, "
          f"{towers} two-tower comparisons and both exact branch gcds.")
