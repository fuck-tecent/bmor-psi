import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open MeasureTheory
namespace SignedArcs

theorem mask_split {S T : Set ℝ} (H : Set ℝ) (f : ℝ → ℂ)
    (hT : MeasurableSet T) (hH : MeasurableSet H)
    (hf : IntegrableOn f S) :
    (∫ x in S ∩ H, f x) =
      (∫ x in S ∩ T, f x) + (∫ x in (S \ T) ∩ H, f x) -
      (∫ x in (S ∩ T) \ H, f x) := by
  have h1 := integral_inter_add_sdiff hT (hf.mono_set
    (Set.inter_subset_left : S ∩ H ⊆ S))
  have h2 := integral_inter_add_sdiff hH (hf.mono_set
    (Set.inter_subset_left : S ∩ T ⊆ S))
  have he : (S ∩ H) ∩ T = (S ∩ T) ∩ H := by
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hd : (S ∩ H) \ T = (S \ T) ∩ H := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [he, hd] at h1
  rw [← h1, ← h2]
  abel

theorem removed_mask_error {S T : Set ℝ} {a : ℝ} {Sfun phase : ℝ → ℂ} (hST : volume (S ∩ T) ≠ ⊤)
    (hphase : ∀ x : ℝ, ‖phase x‖ = 1)
    (hR : MeasurableSet ((S ∩ T) \ {x : ℝ | a ≤ ‖Sfun x‖})) :
    ‖∫ x in (S ∩ T) \ {x : ℝ | a ≤ ‖Sfun x‖}, Sfun x ^ 2 * phase x‖ ≤
      a ^ 2 * volume.real (S ∩ T) := by
  let R := (S ∩ T) \ {x : ℝ | a ≤ ‖Sfun x‖}
  have hsub : R ⊆ S ∩ T := Set.sdiff_subset
  have hfin : volume R ≠ ⊤ := ne_top_of_le_ne_top hST (measure_mono hsub)
  haveI : IsFiniteMeasure (volume.restrict R) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_top_iff_ne_top.mpr hfin⟩
  have hb : ∀ᵐ x ∂volume.restrict R, ‖Sfun x ^ 2 * phase x‖ ≤ a ^ 2 := by
    rw [ae_restrict_iff' hR]
    filter_upwards with x hx
    rw [norm_mul, norm_pow, hphase, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (lt_of_not_ge hx.2).le 2
  refine (norm_integral_le_of_norm_le_const hb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.toReal_mono hST (measure_mono hsub)

end SignedArcs
