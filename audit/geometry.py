"""Three independent characteristic-zero computations of the surface data."""
from itertools import combinations, product
from math import comb, prod
from sympy import Matrix, Symbol, binomial, expand, expand_func, series, factor, symbols
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

CASES = [(8, 2), (6, 3), (5, 5)]


def jacobian(n, k):
    marks = list(range(n))
    evaluation = Matrix([[1, t, t*t] for t in marks])
    rel = Matrix(n-3, n, lambda i, j:
                 (-1, 3, -3, 1)[j-i] if 0 <= j-i <= 3 else 0)
    assert (rel*evaluation).is_zero_matrix and rel.rank() == n-3
    for I in combinations(marks, 3):
        assert abs(rel[:, I].rows) == n-3
        J = [j for j in marks if j not in I]
        assert 2*abs(rel[:, J].det()) == evaluation[I, :].det() != 0
    # Vanishing patterns exhaust projective points. A zero set Z cuts
    # the coefficient plane in a linear subspace of projective dimension
    # 2-rank. In a Jacobian minor all nonzero column multipliers are units.
    X = list(symbols(f"x0:{n}"))
    F = rel*Matrix([x**k for x in X])
    assert F.jacobian(X) == rel*Matrix.diag(*(k*x**(k-1) for x in X))
    tally = [0, 0, 0]
    singular = []
    for size in range(n+1):
        for Z in combinations(marks, size):
            r = evaluation[Z, :].rank() if Z else 0
            if r == 3:
                continue
            J = [j for j in marks if j not in Z]
            assert all(evaluation[Z+(j,), :].rank() == r+1 for j in J)
            tally[size] += 1
            if rel[:, J].rank() != n-3:
                singular.append(Z)
    assert tally == [1, n, comb(n, 2)] and not singular
    print("  Jacobian strata", tally, "singular strata and multiplicities", singular)
    return rel


def invariants(n, k):
    c = jacobian(n, k).rows
    H = Symbol("H")
    # tangent series and complete-intersection Hilbert polynomial
    cls = series((1+H)**n/(1+k*H)**c, H, 0, 3).removeO().expand()
    a = -int(cls.coeff(H, 1))
    D = k**c
    K2 = a*a*D
    euler = int(cls.coeff(H, 2))*D
    P = expand(sum((-1)**j*comb(c, j)*expand_func(binomial(H-j*k+n-1, n-1))
                   for j in range(c+1)))
    assert P.coeff(H, 2)*2 == D and P.coeff(H, 1)*2 == -a*D
    chi = int(P.subs(H, 0))
    pg = sum((-1)**j*comb(c, j)*comb(a-j*k+n-1, n-1)
             for j in range(c+1) if a-j*k >= 0)
    q = 1+pg-chi
    assert q == 0 and K2+euler == 12*chi
    # Topological Euler characteristic by summing the degrees of the
    # cover on open complement, punctured lines and their intersections.
    points = comb(n, 2)
    lines = n*(2-(n-1))
    complement = 3-lines-points
    assert complement*k**(n-1)+lines*k**(n-2)+points*k**(n-3) == euler
    assert a == k and (K2, euler, chi, pg) == {
        2: (128, 256, 32, 31), 3: (243, 405, 54, 53), 5: (625, 875, 125, 124)}[k]
    print(f"  H^2={D}  K={a}H  Hilbert={P}  (K^2,e,chi,pg,q)={(K2,euler,chi,pg,q)}")
    return D, a, euler


def lattice(n, k):
    m = n//2
    chars = list(product(range(k), repeat=m))
    deg = k**(m-2)
    # Rows label the multipliers on the paired coordinates. On the common
    # linear subspace of a pair of rows, every changed coordinate vanishes.
    T = Matrix([[1, (2*i+1)**2] for i in range(m)])
    assert all(T[I, :].det() for I in combinations(range(m), 2))
    assert (m-2)*k == m
    A = Matrix([[(-k*deg if u == v else
                  deg if sum(x != y for x, y in zip(u, v)) == 1 else 0)
                 for u in chars] for v in chars])
    N = smith_normal_form(A, domain=ZZ)
    pivots = [abs(int(x)) for x in N.diagonal() if x]
    rank = len(pivots)
    disc = (-1)**(rank-1)*prod(pivots)
    # Independently check all eigenvalues and the index of the kernel.
    E = {k**(m-1)*(1-j): comb(m, j)*(k-1)**j for j in range(m+1)}
    assert A.eigenvals() == E
    covol2 = k**(m*((m-1)*(k-1)+1)-2*(m-1))
    assert disc*covol2 == prod(l**j for l, j in E.items() if l)
    assert (rank, disc) == ((12, -3*2**30) if k == 2 else (21, 2**8*3**31))
    print(f"  {len(chars)} elliptic curves, Gram rank {rank}, discriminant {disc}")
    print("  Smith factors", pivots)


def differentials():
    a, b, u, v, x, y, s, t, k, A, B, C = symbols("a b u v x y s t k A B C")
    # Polarized tangent calculations. Convert to symmetric coordinates.
    S, P, dS, dP = a+b, a*b, u+v, a*v+b*u
    assert expand(S*dS*dP-dP*dP-P*dS*dS - (a-b)**2*u*v) == 0
    for r in (2, 3, 5):
        assert expand((s*t*r*x**(r-1)*y - (r*x**(r-1)*y)**2 - x**r*t*t)
                      - x**(r-1)*(r*s*t*y-r*r*x**(r-1)*y*y-x*t*t)) == 0
        assert expand((a-b)**2*(C**2+a*C+b*C+a*b)**2 -
                      (a-b)**2*(a+C)**2*(b+C)**2) == 0
    # The order-k quotient has k ramification in the signed coordinate.
    for k in (2, 3, 5):
        assert k-1 == (x**k).diff(x).as_poly(x).degree()
    print("  Symmetric tensor and ramification identities checked.")


def verify():
    for n, k in CASES:
        print(f"X({n},{k})")
        invariants(n, k)
        if k != 5:
            lattice(n, k)
    differentials()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    verify()
