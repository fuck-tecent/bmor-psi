import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuHybridMean

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaLiouvilleUniformShifts.CuHybridMean. Each character now has a
measurable exceptional set of its own instead of a common interval.
-/

open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace ASingle.MA.Hybrid

private theorem inside (A B : ℝ → ℝ) {T Y δ V W : ℝ} (hT : T ≤ Y)
    (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hA : Continuous A) (hB : Continuous B)
    (hb : ∀ t, 0 ≤ B t)
    (hgood : (volume {t : ℝ | |t| ≤ Y ∧ δ < A t}).toReal ≤ V)
    (hbad : ∀ t, |t| ≤ T → A t * B t ≤ W) :
    (∫ t in Set.Icc (-T) T, A t * B t) ≤
      δ * (∫ t in Set.Icc (-T) T, B t) + V * W := by
  let S := {t : ℝ | |t| ≤ Y ∧ δ < A t}
  have hm : MeasurableSet S :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isOpen_lt continuous_const hA).measurableSet
  have hs : S ⊆ Set.Icc (-Y) Y := fun _ ht => abs_le.mp ht.1
  let g := S.indicator (fun _ => W)
  have hi : IntegrableOn (fun _ => W) S volume :=
    continuous_const.integrableOn_Icc.mono_set hs
  have hg : Integrable g volume := hi.integrable_indicator hm
  have hgn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun t =>
    Set.indicator_nonneg (fun _ _ => hW) t
  have hcost : (∫ t in Set.Icc (-T) T, g t) ≤ V*W := by
    refine (setIntegral_le_integral hg hgn).trans ?_
    unfold g
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hgood hW
  have hd : IntegrableOn (fun t => δ * B t) (Set.Icc (-T) T) volume :=
    (continuous_const.mul hB).integrableOn_Icc
  refine (setIntegral_mono_on (hA.mul hB).integrableOn_Icc
    (hd.add hg.integrableOn) measurableSet_Icc ?_).trans ?_
  · intro t ht
    have ht' := abs_le.mpr ht
    simp only [Pi.add_apply,g]
    by_cases he : δ < A t
    · rw [Set.indicator_of_mem (show t ∈ S from ⟨ht'.trans hT,he⟩)]
      exact (hbad t ht').trans (le_add_of_nonneg_left (mul_nonneg hδ (hb t)))
    · rw [Set.indicator_of_notMem (show t ∉ S from fun h => he h.2),add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt he) (hb t)
  · simp only [Pi.add_apply]
    rw [integral_add hd hg.integrableOn,integral_const_mul]
    exact add_le_add le_rfl hcost

theorem sparse_mean {ι : Type*} [Fintype ι] (A B : ι → ℝ → ℝ)
    {q : ℕ} (hq : Fintype.card ι ≤ q)
    {T Y δ V W φ K X : ℝ} (hT : T ≤ Y) (hφ : 0 < φ)
    (hδ : 0 ≤ δ) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hb : ∀ i t, 0 ≤ B i t)
    (hgood : ∀ i, (volume {t : ℝ | |t| ≤ Y ∧ δ < A i t}).toReal ≤ V)
    (hbad : ∀ i t, |t| ≤ T → A i t * B i t ≤ W)
    (hls : (∑ i, ∫ t in Set.Icc (-T) T, B i t) ≤ φ * K * T / X) :
    CU.MA.on (fun t => φ⁻¹ * ∑ i, A i t * B i t) T ≤
      δ * (K*T/X) + φ⁻¹ * ((q:ℝ) * ((2*V)*W)) := by
  have hi : (∫ t in Set.Icc (-T) T, ∑ i, A i t * B i t) ≤
      δ * (φ * K * T / X) + (q:ℝ)*((2*V)*W) := by
    rw [integral_finsetSum _ (f := fun i t => A i t * B i t)
      (fun i _ => ((hA i).mul (hB i)).integrableOn_Icc)]
    refine (sum_le_sum (fun i _ => inside (A i) (B i) hT hδ hW (hA i) (hB i)
      (hb i) (hgood i) (hbad i))).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hls hδ) ?_
    exact mul_le_mul (Nat.cast_le.mpr hq)
      (mul_le_mul_of_nonneg_right (by linarith) hW) (by positivity) (by positivity)
  rw [CU.MA.on,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ φ⁻¹)).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

end ASingle.MA.Hybrid
end
