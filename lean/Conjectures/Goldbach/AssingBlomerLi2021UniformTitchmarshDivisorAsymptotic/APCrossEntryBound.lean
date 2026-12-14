import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntrySigns
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomCS

/-! The signed profile estimate for a restricted collection of moduli. -/
noncomputable section
open Dwork.Tau.Mean.Geom MeasureTheory Finset
open scoped Classical ComplexConjugate

namespace TDAP.Geo

theorem cross_bound {R s H : ℕ} (hR : 2 ≤ R) (hs : 0 < s) (hH : 0 < H)
    (A : ZMod H → Prop) {T Y C κ : ℝ} (hT : 0 < T) (hY : 0 < Y) (hC : 0 < C)
    (he : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C)
    (hsmall : 128*Y*κ < ((R*s:ℕ):ℝ))
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (hn : ∀ t, β₂ t ≠ 0 → |t.2| ≤ κ)
    (l σ : ℤ) (hσ : σ ≠ 0) (S : Finset ℕ) (b : ℕ → ℂ)
    {B : ℝ} (hleft : (left (R*s) H (seed T (fun x => expo (-(l:ℝ)*x)) β₁)).re ≤ B) :
    ‖∑ c ∈ crossSet R s H A C, ((C / |(c:ℝ)|:ℝ):ℂ) *
       ∑ n ∈ S, b n * K R l (σ*n) c * profile β₁ β₂ T Y l (σ*n) ((c:ℝ)/C)‖ ≤
      (H:ℝ)^2 * Real.sqrt B * Real.sqrt (128000*Y*(∑ n ∈ S, ‖b n‖^2)) := by
  refine cross_bound_of hR A hT hY hC he hb₁ hb₂ l σ hσ S b ?_
  intro φ hφ hI hD
  exact geom_cs hR hs hH A hT hY hsmall hb₁ hb₂ hn (mode_measurable l) hφ hI hleft hD

end TDAP.Geo
