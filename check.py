"""Arithmetic controls for the binary-optimal family. Python 3, standard library."""
from pathlib import Path
from decimal import Decimal, localcontext, ROUND_CEILING
from fractions import Fraction as Q
from collections import Counter
import csv

here = Path(__file__).resolve().parent

def exponent(i):
    assert i >= 1
    return i-1 if i<=3 else (3 << (i-3))-2

def witness(w):
    return sum(1 << (exponent(w)-exponent(i)) for i in range(1,w+1))

def upper_chain(n):
    a = [1]
    for b in bin(n)[3:]:
        a.append(2*a[-1])
        if b=='1':
            a.append(a[-1]+1)
    return a

def C(R):
    return max(Q(1), Q(R**3, 8*(R-1)**2))

def hansen(w, prec):
    # Least integral gaps under eq. (23) for the chosen derivative 1,2,...,w.
    # Use B=1/(1-log_2(phi)), F0=2^f0-w. Numerical comparison only.
    with localcontext() as ctx:
        ctx.prec=prec
        two=Decimal(2)
        phi=(1+Decimal(5).sqrt())/2
        f=w-1
        f0=f*two.ln()/(two.ln()-phi.ln())
        F0=two**f0-w
        h=[]
        for k in range(f):
            t=(f0-k+2)*(F0+sum((k-i)*a for i,a in enumerate(h)))
            h.append(int(t.to_integral_value(rounding=ROUND_CEILING)))
        return 1+sum(h)

def check_family():
    x=1
    num=den=1
    records=[]
    E=[1,3,7,29,465,24745,12591273,51544066569]
    for w in range(1,22):
        L=exponent(w)
        if w>=2:
            old=x
            x=(x<<(L-exponent(w-1)))+1
        assert x==witness(w) and x.bit_length()==L+1 and x.bit_count()==w
        if w<=8: assert E[w-1].bit_count()==w
        if w<=11:
            a=upper_chain(x)
            assert a[-1]==x and len(a)-1==L+w-1
            assert all(c==2*b or c==b+1 for b,c in zip(a,a[1:]))
        if w==10:
            (here/'weight10.txt').write_text('\n'.join(map(str,a))+'\n')
        if w>=5:
            assert sum(map(exponent,range(3,w)))==L+6-2*w
            # Exact exponentiated inequality at the start of the proposed interval.
            if w<=17:
                assert (old**5*den << L) > (num << (4*(w-2)+5*exponent(w-1)))
        if 3<=w<=16:
            num*=x**3
            den*=8*(x-1)**2
        h=hansen(w,100)
        assert h==hansen(w,200)
        records.append([w,L,L+1,L+w-1,h,x if w<=10 else '',E[w-1] if w<=8 else ''])
        if w<=10 or w==20:
            print(f'w={w:2}, bits={L+1:7}, length={L+w-1:7}, Hansen(23) bits={h}, witness={x if w<=10 else "see formula"}')
    with (here/'sizes.csv').open('w',newline='') as f:
        writer=csv.writer(f)
        writer.writerow(['weight','lambda','bits','length','Hansen_eq23_bits_approx','witness_through_10','Flammenkamp_least_through_8'])
        writer.writerows(records)

def check_blocks():
    for b in range(61):
        assert (2+b)**5<=2*16**(1+b)
        for d in range(2,61):
            D=2**(d-1)
            for R in (Q(2),Q(5),Q(7),Q(29),Q(D+1),Q(4*D+1,4),Q(5*D+1,5)):
                gain=min(1+D,R)+b*min(D,R)
                assert gain**5<=16**(d+b)*C(R)
                if R<=7:
                    assert gain**2<=3**(d+b)
    print('Block checks passed, d = 1..60, b = 0..60.')

def exhaustive(depth=9):
    # Every increasing operand-labelled chain to depth, including unused entries.
    # Accumulate the exponentiated path bound for all gates. Test interval
    # claims directly on all endpoints including noncentral scaled integers.
    count=Counter()
    intervals=[(exponent(w),witness(w),w) for w in range(2,6)]
    def extend(chain,num,den):
        n=chain[-1]
        r=len(chain)-1
        q=(n&-n).bit_length()-1
        assert n**5*den<=num<< (4*r+q)
        L=n.bit_length()-1
        for ell,x,w in intervals:
            b=L-ell
            if b>=0 and abs(n-(x<<b)) < 1<<b:
                assert r>=L+w-1
        count[r]+=1
        if r==depth:return
        for j,u in enumerate(chain):
            for v in chain[:j+1]:
                c=u+v
                if c<=n:continue
                a,z=c**3,8*u*u*v
                if a<=z: a=z=1
                extend(chain+[c],num*a,den*z)
    extend([1],1,1)
    print('All operand-labelled programs through depth',depth,dict(count))

if __name__=='__main__':
    assert __debug__
    check_family()
    check_blocks()
    exhaustive()
