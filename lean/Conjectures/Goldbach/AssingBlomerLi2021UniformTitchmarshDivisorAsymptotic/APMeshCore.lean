import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitWindow

/-! The smoothed single block of moduli, with no restrictions on the summand. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

def kernel (x Q c b : ℕ) (a : ℤ) (r : ℝ) (t : ℕ) : ℝ :=
  ∑ q ∈ mods a c b Q (2*Q), Complete.cut (L x ^ 10000) r ((q:ℝ)/Q) * ker (Z x) a q t

def SmoothPay : Prop := ∀ᶠ x : ℕ in atTop, ∀ {Q c b : ℕ} {a : ℤ}, Basic x a c b →
  Near x Q → ∀ {r : ℝ}, r ≤ 2 → MangoldtPay x (cop a c) (kernel x Q c b a r)

end TDAP.Mesh
end
