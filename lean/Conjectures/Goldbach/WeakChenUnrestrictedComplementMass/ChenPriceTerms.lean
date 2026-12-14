import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPrice

/-!
Homogenization of PricePoly for integer rounding, following the proof
of WangS7.Grid.terms_cast in Goldbach-Proofs, Apache-2.0,
Conjectures/Goldbach/PortWangSieveS7ThirdBandSingleMarkUpper/Price.lean.
-/

namespace ChenMass

def terms (u v : ℕ) : ℕ :=
  51975*v^12 + 51975*u^2*v^10 + 34650*u^3*v^9 + 34650*u^4*v^8 +
    27720*u^5*v^7 + 26565*u^6*v^6 + 22770*u^7*v^5 + 21780*u^8*v^4 +
    19360*u^9*v^3 + 18579*u^10*v^2 + 16890*u^11*v + 51975*u^12

theorem terms_eq (u v : ℕ) (hv : 0 < v) :
    1 + PricePoly ((u:ℝ)/v) = (terms u v:ℝ)/(51975*(v:ℝ)^12) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  unfold PricePoly terms
  push_cast
  field_simp
  ring

end ChenMass
