import Mathlib

/-!
Rational prices for the single-mark Chen estimate. The price template
is adapted from Goldbach-Proofs, Apache-2.0, in
Conjectures/Goldbach/PortWangSieveS7ThirdBandSingleMarkUpper/Price.lean.
The degree-twelve polynomial covers the full second sieve interval.
-/

noncomputable section
namespace ChenMass

def PricePoly (v : ℝ) : ℝ :=
  v^2 + 2/3*v^3 + 2/3*v^4 + 8/15*v^5 + 23/45*v^6 + 46/105*v^7 +
    44/105*v^8 + 352/945*v^9 + 563/1575*v^10 + 1126/3465*v^11 + v^12

def Pure (z x y t : ℝ) : ℝ :=
  4/(z*t) * (1 + if t ≤ 3 then 0 else PricePoly ((t-3)/(t-1))) * ((y-x)*(x+y)/(2*x*y))

end ChenMass
end
