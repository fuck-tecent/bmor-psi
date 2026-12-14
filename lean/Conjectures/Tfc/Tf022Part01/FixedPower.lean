import Conjectures.Tfc.Tf022Part01.MomentBalance
open MeasureTheory
namespace HardCap
theorem intermediate_integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {q s : ℝ} (hs : 2 ≤ s) (hsq : s ≤ q)
    (h₂ : Integrable (fun x => |f x|^2) μ) (hq : Integrable (fun x => |f x|^q) μ)
    (hm : AEStronglyMeasurable f μ) :
    Integrable (fun x => |f x|^s) μ ∧
    (∫ x, |f x|^s ∂μ) ≤ (∫ x, |f x|^2 ∂μ)+(∫ x, |f x|^q ∂μ) := by
  have hbound (x : X) : |f x|^s ≤ |f x|^2+|f x|^q := by
    rcases le_total |f x| 1 with h|h
    · have hh := Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg (f x)) h hs
      have hsq' : |f x| ^ s ≤ |f x| ^ (2:ℝ) := by apply hh; intro _ he; linarith
      rw [Real.rpow_two] at hsq'
      linarith [Real.rpow_nonneg (abs_nonneg (f x)) q]
    · linarith [Real.rpow_le_rpow_of_exponent_le h hsq, sq_nonneg |f x|]
  have hI : Integrable (fun x => |f x|^s) μ := (h₂.add hq).mono'
    (hm.aemeasurable.abs.pow_const s).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) s)] using hbound x)
  exact ⟨hI,by rw [← integral_add h₂ hq]; exact integral_mono_ae hI (h₂.add hq) (ae_of_all _ hbound)⟩
end HardCap
