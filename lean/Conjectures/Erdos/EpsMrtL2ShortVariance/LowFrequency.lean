import Conjectures.Erdos.EpsMrtL2ShortVariance.ExponentialWindow

namespace MrtShortVariance

open Finset MeasureTheory OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

theorem exponentialSum_integrable {ι : Type*} (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) : Integrable (exponentialSum S a r δ) := by
  unfold exponentialSum
  exact integrable_finsetSum S (fun i _ => (exponentialTail_integrable hδ (r i)).ofReal.const_mul _)

theorem exponentialTail_mass {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    (∫ x : ℝ, exponentialTail δ r x) = δ := by
  unfold exponentialTail
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have he (x : ℝ) : Real.exp (-(x - r) / δ) =
      Real.exp (r / δ) * Real.exp (-(1 / δ) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hδ)),
    neg_mul, mul_comm (1 / δ), mul_one_div, Real.exp_neg]
  field_simp

theorem exponentialSum_mass_le {ι : Type*} (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : ℝ, ‖exponentialSum S a r δ x‖) ≤ δ * ∑ i ∈ S, ‖a i‖ := by
  have hti (i : ι) : Integrable (fun x => ‖a i‖ * exponentialTail δ (r i) x) :=
    (exponentialTail_integrable hδ (r i)).const_mul _
  calc
    _ ≤ ∫ x : ℝ, ∑ i ∈ S, ‖a i‖ * exponentialTail δ (r i) x := by
      apply integral_mono (exponentialSum_integrable S a r hδ).norm
        (integrable_finsetSum S (fun i _ => hti i))
      intro x
      unfold exponentialSum
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i _
      have hn : 0 ≤ exponentialTail δ (r i) x := by
        unfold exponentialTail
        exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]
    _ = _ := by
      rw [integral_finsetSum S (fun i _ => hti i), mul_sum]
      apply sum_congr rfl
      intro i _
      rw [integral_const_mul, exponentialTail_mass hδ, mul_comm]

theorem low_frequency_energy_of_exponentialSum {ι : Type*}
    (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ) {δ T K ε : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) (hwidth : δ * T ≤ 1) (hK : 0 ≤ K)
    (hb : ∀ x, ‖exponentialSum S a r δ x‖ ≤ K * δ)
    (havg : (∫ x : ℝ, ‖exponentialSum S a r δ x‖) ≤ ε * δ) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial S a (fun i => -r i) t‖ ^ 2) ≤
      (4 * Real.pi) * K * ε := by
  let W := exponentialSum S a r δ
  let F := fun t => ‖mrtExponentialPolynomial S a (fun i => -r i) t‖ ^ 2
  let G := fun t => cauchyWeight δ t * F t
  have hW := exponentialSum_integrable S a r hδ
  have hW₂ : Integrable (fun x => ‖W x‖ ^ 2) := by
    apply (hW.norm.const_mul (K * δ)).mono'
    · exact ((measurable_exponentialSum S a r δ).norm.pow_const 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  have hF : Continuous F := (mrtExponentialPolynomial_continuous _ _ _).norm.pow 2
  have hG : Integrable G := by
    let B := ∑ i ∈ S, ‖a i‖
    have hc := cauchyWeight_integrable hδ
    apply (hc.const_mul (B ^ 2)).mono'
    · exact ((cauchyWeight_continuous δ).mul hF).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => by
        have hw : 0 ≤ cauchyWeight δ t := by unfold cauchyWeight; positivity
        change ‖cauchyWeight δ t * F t‖ ≤ B ^ 2 * cauchyWeight δ t
        rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _)), mul_comm (B ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (halasz_polynomial_norm_le S a _ t) 2) hw)
  have hconst : 0 < δ ^ 2 / (4 * Real.pi) := by positivity
  have hweight (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : δ ^ 2 / (4 * Real.pi) ≤ cauchyWeight δ t := by
    have h := abs_le.mpr ht
    have hs : |δ * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left h hδ.le).trans hwidth
    have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs, one_pow] at hs'
    unfold cauchyWeight
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith only [mul_le_mul_of_nonneg_right hs' hpi.le]
  have hmono : (δ ^ 2 / (4 * Real.pi)) * (∫ t in -T..T, F t) ≤ ∫ t : ℝ, G t := by
    rw [← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.integral_mono_on (by linarith) (hF.intervalIntegrable _ _ |>.const_mul _)
      hG.intervalIntegrable (fun t ht => mul_le_mul_of_nonneg_right (hweight t ht) (sq_nonneg _))).trans
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun t => by unfold G cauchyWeight F; positivity) hG
  have haverage : (∫ x : ℝ, ‖W x‖ ^ 2) ≤ K * δ * (ε * δ) := by
    calc
      _ ≤ ∫ x : ℝ, (K * δ) * ‖W x‖ := by
        apply integral_mono hW₂ (hW.norm.const_mul _)
        intro x
        change ‖W x‖ ^ 2 ≤ (K * δ) * ‖W x‖
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left havg (by positivity)
  change _ ≤ _ at hmono
  rw [show (∫ t : ℝ, G t) = ∫ x : ℝ, ‖W x‖ ^ 2 from (exponentialTail_energy S a r hδ).symm]
    at hmono
  change (∫ t in -T..T, F t) ≤ _
  apply (mul_le_mul_iff_right₀ hconst).mp
  apply (hmono.trans haverage).trans_eq
  field_simp

end

end MrtShortVariance
