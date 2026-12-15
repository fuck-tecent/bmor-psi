import Mathlib

noncomputable section
namespace DeltaRankin
open MeasureTheory Set Real Complex
open scoped ENNReal
variable {ι : Type} [Countable ι]

lemma intSum {α : Type} [MeasurableSpace α] {μ : Measure α} {f : ι → α → ℂ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (h : ∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ < ⊤) :
    Integrable (fun x => ∑' i, f i x) μ := by
  refine ⟨?_, (lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm).trans_lt h⟩
  fun_prop

-- Adapted from Mathlib MellinEqDirichlet and DominatedConvergence, Apache 2.0.
lemma mellinInt {a : ι → ℂ} {p : ι → ℝ} {F : ℝ → ℂ} {s : ℂ}
    (hp : ∀ i, a i = 0 ∨ 0 < p i) (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ a i * rexp (-p i * t)) (F t))
    (h_sum : Summable fun i ↦ ‖a i‖ / (p i) ^ s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * F t) (Ioi 0) := by
  let f (i : ι) (t : ℝ) := (t:ℂ)^(s-1) * (a i * rexp (-p i * t))
  have hi (i : ι) : IntegrableOn (f i) (Ioi 0) := by
    unfold f
    rcases hp i with hai | hpi
    · simp [hai]
    simp_rw [← mul_assoc, mul_comm _ (a i), mul_assoc]
    have := Complex.GammaIntegral_convergent hs
    rw [← mul_zero (p i), ← integrableOn_Ioi_comp_mul_left_iff _ _ hpi] at this
    refine (IntegrableOn.congr_fun (this.const_mul (1 / p i ^ (s - 1)))
      (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi).const_mul _
    simp_rw [mul_comm (↑(rexp _) : ℂ), ← mul_assoc, neg_mul, ofReal_mul]
    rw [mul_cpow_ofReal_nonneg hpi.le ht.le, ← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (ofReal_ne_zero.mpr hpi.ne')
  have hj : Summable fun i => ∫ t in Ioi (0:ℝ), ‖f i t‖ := by
    unfold f
    apply Summable.of_norm
    convert! h_sum.mul_left (Real.Gamma s.re) using 2 with i
    simp_rw [← mul_assoc, mul_comm _ (a i), mul_assoc, norm_mul (a i), integral_const_mul]
    rw [← mul_div_assoc, mul_comm (Real.Gamma _), mul_div_assoc, norm_mul ‖a i‖, norm_norm]
    rcases hp i with hai | hpi
    · simp [hai]
    congr 1
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hpi
    simp_rw [← neg_mul (p i), one_div, inv_rpow hpi.le, ← div_eq_inv_mul] at this
    rw [norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)), ← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp,
      norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

  have hm (i : ι) : AEStronglyMeasurable (f i) (volume.restrict (Ioi 0)) := (hi i).1
  refine IntegrableOn.congr_fun (f := fun t => ∑' i, f i t) (intSum hm ?_) ?_ measurableSet_Ioi
  · rw [lintegral_tsum (fun i => (hm i).eNorm), lt_top_iff_ne_top]
    have he (i : ι) : ∫⁻ t in Ioi (0:ℝ), ‖f i t‖ₑ = ‖∫ t in Ioi (0:ℝ), ‖f i t‖‖ₑ := by
      dsimp [eNorm]
      rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg (fun t ↦ norm_nonneg (f i t)))]
      simp only [coe_nnNorm]
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hj.abs
  · exact fun t ht => ((hF t ht).mul_left _).tsum_eq
