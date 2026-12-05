import math
from sympy import mobius
def divs(a):
    ds,i=[],1
    while i*i<=a:
        if a%i==0:
            ds.append(i)
            if i*i!=a: ds.append(a//i)
        i+=1
    return ds
def w(Uv,a): return sum(int(mobius(d)) for d in divs(a) if d>Uv)
for Uv in [1,3,5,10]:
    print(f"--- U = {Uv} fixed:  Theta_0(X) = sum_{{U<a<=X}} |w(a)|/a  vs  log X ---")
    print(f"{'X':>9} {'Theta_0':>10} {'log X':>9} {'Th0/log X':>10} {'Th0/loglogX':>12}")
    for X in [10,30,100,300,1000,3000,10000,30000]:
        T=sum(abs(w(Uv,a))/a for a in range(Uv+1,X+1))
        lg=math.log(X)
        print(f"{X:>9} {T:>10.4f} {lg:>9.4f} {T/lg:>10.5f} {T/math.log(lg) if lg>1 else float('nan'):>12.5f}")
    print()
