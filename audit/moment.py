"""Two monomial counts, every residue of the new bounds and the mean lemma."""
from itertools import combinations_with_replacement
from math import comb, prod
from sympy import symbols, Poly, expand


def count(k,m,padding,r):
    # Coefficient of z^r with m capped and 'padding' unrestricted variables.
    # Convolution is compared to inclusion-exclusion.
    a = [1]+[0]*r
    for j in range(m+padding):
        cap = k if j<m else r+1
        a = [sum(a[max(0,i-cap+1):i+1]) for i in range(r+1)]
    alt = sum((-1)**i*comb(m,i)*comb(m+padding+r-i*k-1,r-i*k)
              for i in range(min(m,r//k)+1))
    assert a[r]==alt
    return alt


def parameters(k,h):
    r = {2:h//4+1,3:(h+1)//2,5:h}[k]
    n = 2*h+2*r+2 if k==2 else 2*h+4+(h+1)//2
    return r,n


def blocks():
    data = [(2,16,40,4,102091,[4,6,8,10,94,123,156,193,2096,2678,3360,4150,
                             48065,60801,75930,93736]),
            (3,6,15,3,801,[1,7,9,78,105,955]),
            (5,4,10,4,1001,[1,7,45,364])]
    for k,s,m,b,n,chart in data:
        assert len(chart)==s and count(k,m,1,b)==n>=k**s
        for h in range(s):
            r,q = parameters(k,h)
            assert parameters(k,h+s)==(r+b,q+m)
            assert count(k,q-3,3,r)==chart[h]>=k**h
        # The margins are affine in h on residue classes of period four.
        for j in range(1,5):
            h0 = j if (k,j)!=(2,1) else 5
            values = []
            for h in (h0,h0+4):
                r,q = parameters(k,h)
                t = (k-1)*h+r-1
                D = (k-1)*q-3*k+r+t+1
                slope = (k-1)*q-4*k
                first = slope-2*(t-2)
                last = (k-1)*(16*h+9)-4*k-4*D
                assert first=={2:0,3:2,5:2+2*(h%2)}[k]
                assert last==(1+4*(h%4) if k==2 else (k-1 if h%2 else k+7))
                values.append([slope,first,last-1,2*q-5*h-2,t-r,q-3,16*h+9-q])
            assert all(0<=u<=v for u,v in zip(*values))
        assert k*k<=32


def layers():
    # Exhaustive diagrams of short decreasing quotient lengths, with zeros.
    total = 0
    for k in range(2,10):
        for reverse in combinations_with_replacement(range(9),k):
            e = sum(reverse)
            if not e:
                continue
            f = reverse[::-1]
            widths = [sum(v>u for v in f) for u in range(f[0])]
            shift = sum(2*i*v for i,v in enumerate(f))
            assert sum(widths)==e and shift==sum(l*(l-1) for l in widths)
            # Check the product directly as well as the local inequalities.
            for l in set(widths):
                assert k**(l-1)<=l**(k-1)
                assert prod(f[:l])*l**l<=e**l
            assert k**shift*prod(v**v for v in f)**(k-1)<=e**((k-1)*e)
            total += 1
    return total


def general():
    # Cover all p>=7, p odd, and both parities of h.
    i,j = symbols('i j')
    b=3+i
    diff=expand(prod(b+u for u in range(1,6))-120*(2*b+1)**2)
    assert Poly(diff,i).all_coeffs()==[1,30,355,1590,2584,840]
    a=2+i
    assert expand(2+12*a+15*a*(a-1)-2*(8*a+1))==15*i*i+41*i+22
    for c in (7,9,11,13):
        p=c+8*i
        small=(c+6)//8+i
        pair=(p-1)/2
        assert expand(8*small-(p-1)) in range(8)
        if c==7:
            assert count(7,4,3,1)==7
        for eps in (0,1):
            h=2*j+eps
            r=pair*j+small*eps
            n=2*h+4+j+eps
            t=(p-1)*h+r-1
            D=(p-1)*n-3*p+r+t+1
            first = expand((p-1)*n-4*p-2*(t-2))
            last = expand((p-1)*(16*h+9)-4*p-4*D)
            assert expand(first-2-eps*(p-1-2*small))==0
            assert expand(last-(p+7-8*small*eps))==0
            assert all(min(Poly(a,i,j).coeffs())>=0 for a in
                       (first,last-1,p-1-pair,p-1-small,n-h-3,16*h+9-n))
            assert expand(n-3-5*j-4*eps)>=0


def main():
    blocks()
    general()
    n = layers()
    print("Mean-degree test:",n,"diagrams, 26 residual blocks, arbitrary odd margins.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
