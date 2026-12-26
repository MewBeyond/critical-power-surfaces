"""Check the overlap between finite windows and prime-adjunction examples."""
from fractions import Fraction as Q
from math import isqrt
from itertools import accumulate


def sieve(m):
    flags = bytearray([1])*(m+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(m)+1):
        if flags[p]:
            flags[p*p::p] = bytes((m-p*p)//p+1)
    return flags


def linear(m):
    least = [0]*(m+1)
    primes = []
    for n in range(2,m+1):
        if not least[n]:
            least[n]=n
            primes.append(n)
        for p in primes:
            if p>least[n] or p*n>m:
                break
            assert least[p*n]==0
            least[p*n]=p
    return primes


def main():
    cutoff = 2**16
    end = 8*cutoff+5
    flags = sieve(end)
    assert linear(end)==[i for i,yes in enumerate(flags) if yes]
    count = list(accumulate(flags))
    failed = [j for j in range(1,cutoff+1) if count[8*j+5]>j-1]
    assert failed==list(range(1,1060))
    assert count[8477]==count[8485]==1059
    slope = Q(1,256)+sum(Q(1,2**(i-1)*(19-i)) for i in range(1,9))
    error = 1+sum(Q(2,19-i) for i in range(1,9))
    assert slope==Q(11929991,98017920) and error<=3
    assert end>=2**19 and slope*end+3<=cutoff-1 and slope*8<1
    print("Two sieves agree through",end,"and every h >= 1060 passes the prime overlap test.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
