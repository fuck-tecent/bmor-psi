import math
from sympy import mobius, totient
def U(n): return int(math.floor(n**(1/16)))
def B1(n): return int(math.floor(n**(1/4)))
def R(n):
    r=n//B1(n); return int(math.floor(math.log2(r))) if r>=1 else 0
def divs(a):
    ds,i=[],1
    while i*i<=a:
        if a%i==0:
            ds.append(i)
            if i*i!=a: ds.append(a//i)
        i+=1
    return ds
def w(Uv,a): return sum(int(mobius(d)) for d in divs(a) if d>Uv)
def theta_signed(n,q):
    Uv,B=U(n),B1(n); t=0.0
    for a in range(Uv+1,B+1):
        d=q//math.gcd(a,q); mu=int(mobius(d))
        if mu: t+=w(Uv,a)*mu/(float(totient(d))*a)
    return t
print("M188: the signed theta_q and  T(n) = sum_{q<=R} q phi(q) theta_q^2")
print(f"{'n':>18} {'R':>4} {'theta_1':>10} {'T(n)':>11} {'T/R':>8} {'max|th|':>9} {'max q':>6}")
for e in [4,5,6,7,8,9,10,11,12,13,14]:
    n=10**e; Rv=R(n)
    th={q:theta_signed(n,q) for q in range(1,Rv+1)}
    T=sum(q*float(totient(q))*th[q]**2 for q in range(1,Rv+1))
    mq=max(th,key=lambda q:abs(th[q]))
    print(f"{n:>18} {Rv:>4} {th[1]:>10.5f} {T:>11.5f} {T/Rv:>8.4f} {abs(th[mq]):>9.5f} {mq:>6}")
