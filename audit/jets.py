"""Exact simplex moments, pole costs, thresholds and multiplicity budgets."""
from fractions import Fraction as Q
from math import factorial, prod, lcm
from itertools import combinations

# exponent, degree, c2, order, slope parameter, threshold denominators, cap
DATA = [(2, 32, 256, 5, 34, [10**8, 10**6, 40000, 3300, 720, 300], 22),
        (3, 27, 405, 3, 53, [10**6, 50000, 2200, 430], 16),
        (5, 25, 875, 3, 7, [10**6, 3300, 280, 83], 13)]


def check(k, D, c2, m, M, N, cap):
    s = 2*m+1
    H = sum(Q(1, i) for i in range(1, m+1))
    V = sum(Q(1, i*i) for i in range(1, m+1))
    # Ordered pairs of simplex variables. Root squares add to K^2-2c2.
    r2 = Q(k*k, 1)-Q(2*c2, D)
    cov = Q(0)
    for i in range(1, m+1):
        for j in range(1, m+1):
            cov += (r2*(1+(i == j))+Q(2*c2, D))/(i*j)
    assert cov == k*k*H**2-k*(k+4)*V
    margin = cov/(s*(s+1))-2*k*H/(s*M)
    assert margin > 0 and cov == {2: Q(1481, 450), 3: Q(5, 3), 5: Q(205, 9)}[k]
    # The increment in slot j costs (m+1-j)p^j. Carry from earlier
    # slots cannot lower that cost. Argument slots have energy j p^j.
    assert len(N) == m+1 and min(N) > 0
    W = sum(Q(1, u) for u in N)
    assert Q(1, M)-(k+3)*W >= Q(1, 10*M)
    assert W < Q(1, 50)
    for j in range(m+1):
        assert all(m+1-i >= m+1-j for i in range(j+1))
        if j:
            assert Q(2*j-1, j)+W < Q(37, 20)
    # Each group has a fixed set of normal slots, always containing 0.
    # Sum all ratios exactly before taking any integer parts.
    terms, factors = [], []
    coeff = [Q(m+1)]
    for j in range(1, m+1):
        coeff = [a+b*Q(m+1-j, j) for a, b in zip(coeff+[0], [0]+coeff)]
    for c in range(1, m+2):
        ratio = Q(0)
        for J in combinations(range(1, m+1), c-1):
            ratio += Q((m+1)*prod(m+1-j for j in J), prod(J))
        assert ratio == coeff[c-1]
        factors.append(c*factorial(c)*ratio)
        terms.append(factors[-1]*Q(37, 20)*D*(k+3)*N[c-1]**c)
    total = sum(terms)+(k+3)*D
    assert total.denominator == 1 and total < 10**cap and 20*M < 10**cap
    assert total == {2: 7892416320383424000160, 3: 4982125639248162,
                     5: 9557861927880}[k]
    print(f"k={k}  margin={margin}  weight/t={W}  lcm={lcm(*N)}")
    print("  c c! times normal ratios:", " ".join(map(str, factors)))
    print("  terms:", " ".join(map(str, terms)), f" total={total} < 10^{cap}")


def verify():
    for z in DATA:
        check(*z)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    verify()
