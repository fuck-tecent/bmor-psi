import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.MaskSplit
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArcMeasure
import Mathlib.Tactic.Abel

open MeasureTheory Set
open scoped Interval
namespace SignedArcs

theorem signed_masks_split_error (Sfun phase : ℝ → ℂ) (a : ℝ)
    (old grown : Set ℝ) (hOld : MeasurableSet old) (hGrown : MeasurableSet grown)
    (hS : Continuous Sfun) (hPhase : Continuous phase) (hn : ∀ x : ℝ, ‖phase x‖ = 1)
    (V : ℝ) (hV : 0 ≤ V) (hvol : volume grown ≤ ENNReal.ofReal V) :
    let U := Set.Ioc (0 : ℝ) 1
    let L := {x : ℝ | a ≤ ‖Sfun x‖}
    let f := fun x => Sfun x ^ 2 * phase x
    ‖(∫ x in (0:ℝ)..1, (oldᶜ ∩ L).indicator f x) -
      (∫ x in (U \ old) ∩ grown, f x) -
      (∫ x in (0:ℝ)..1, ((oldᶜ \ grown) ∩ L).indicator f x)‖ ≤ a^2*V := by
  dsimp
  let U := Set.Ioc (0 : ℝ) 1
  let L := {x : ℝ | a ≤ ‖Sfun x‖}
  let f := fun x => Sfun x ^ 2 * phase x
  let S := U \ old
  have hU : MeasurableSet U := measurableSet_Ioc
  have hL : MeasurableSet L := measurableSet_le continuous_const.measurable hS.norm.measurable
  have hS' : MeasurableSet S := hU.diff hOld
  have hf : IntegrableOn f S := (hS.pow 2 |>.mul hPhase).integrableOn_Icc.mono_set
    (Set.sdiff_subset.trans Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change ‖(∫ x in U, (oldᶜ ∩ L).indicator f x) - (∫ x in S ∩ grown, f x) -
    (∫ x in U, ((oldᶜ \ grown) ∩ L).indicator f x)‖ ≤ _
  rw [setIntegral_indicator (hOld.compl.inter hL), setIntegral_indicator ((hOld.compl.diff hGrown).inter hL)]
  have he1 : U ∩ (oldᶜ ∩ L) = S ∩ L := by
    ext x; simp only [S, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
  have he2 : U ∩ ((oldᶜ \ grown) ∩ L) = (S \ grown) ∩ L := by
    ext x; simp only [S, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
  rw [he1, he2, mask_split L f hGrown hL hf]
  have hsvol := (measure_mono (Set.inter_subset_right : S ∩ grown ⊆ grown)).trans hvol
  have hfint : volume (S ∩ grown) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsvol
  have herr := removed_mask_error (Sfun := Sfun) (phase := phase) (a := a)
    hfint hn ((hS'.inter hGrown).diff hL)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsvol
  rw [ENNReal.toReal_ofReal hV] at hr
  have hab : (∫ x in S ∩ grown, f x) + (∫ x in (S \ grown) ∩ L, f x) -
        (∫ x in (S ∩ grown) \ L, f x) - (∫ x in S ∩ grown, f x) -
        (∫ x in (S \ grown) ∩ L, f x) = -(∫ x in (S ∩ grown) \ L, f x) := by abel
  rw [hab, norm_neg]
  exact herr.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))

end SignedArcs
