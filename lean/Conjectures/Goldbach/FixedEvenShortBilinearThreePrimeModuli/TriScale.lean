import Mathlib

/- TriScale -/
section

/-! The scales of the two dispersion steps. The factor L absorbs divisor and
smooth truncation losses. The target logarithmic saving will be obtained
from a power saving. -/

noncomputable section
namespace Tri

def L (x : ℕ) : ℝ := (x:ℝ)^(0.000001:ℝ)
def M (x U : ℕ) : ℝ := (x:ℝ) / U
def F (Q U : ℕ) : ℝ := (U:ℝ) / Q
def B (x D Q U : ℕ) : ℝ := (Q:ℝ) * (D:ℝ)^2 / M x U

structure Scale (x D Q U : ℕ) : Prop where
  hx : 2 ≤ x
  hd : 0 < D
  hq : 0 < Q
  hu : 0 < U
  dlo : (x:ℝ)^(0.14868:ℝ) ≤ D
  dhi : (D:ℝ) ≤ (x:ℝ)^(0.151:ℝ)
  qlo : (x:ℝ)^(0.500001:ℝ) ≤ (D:ℝ)*Q
  qhi : (D:ℝ)*Q ≤ (x:ℝ)^(0.547:ℝ)
  ulo : (x:ℝ)^(0.49998:ℝ) ≤ (U:ℝ) * Real.sqrt D
  uhi : (U:ℝ) ≤ (x:ℝ)^(0.435:ℝ)

end Tri
end

end
