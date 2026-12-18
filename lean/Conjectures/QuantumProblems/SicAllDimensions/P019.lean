import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
import Mathlib.NumberTheory.ZetaValues
import Conjectures.QuantumProblems.SicAllDimensions.P013
import Conjectures.QuantumProblems.SicAllDimensions.P017
import Conjectures.QuantumProblems.SicAllDimensions.P018

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
def trigammaRemainderSum (t : ℝ) : ℂ :=
  ∑' n : ℕ, (deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * t) -
    (((n + 1 : ℕ) : ℂ) * t)⁻¹)
def trigammaRemainderMellinTransform (s : ℂ) : ℂ :=
  riemannZeta (2 - s) * riemannZeta s * Complex.Gamma s * Complex.Gamma (2 - s)
theorem trigammaRemainderMellinTransform_reflect (s : ℂ) :
    trigammaRemainderMellinTransform (2 - s) = trigammaRemainderMellinTransform s := by
  simp only [trigammaRemainderMellinTransform, sub_sub_cancel]
  ring
theorem verticalIntegrable_trigamma_remainder_mellin (σ : ℝ)
    (hσ : 0 < σ) (hσ2 : σ < 2) (hσ1 : σ ≠ 1) :
    VerticalIntegrable trigammaRemainderMellinTransform σ := by
  have hr (x : ℝ) (hx1 : 1 < x) (hx2 : x < 2) :
      VerticalIntegrable trigammaRemainderMellinTransform x := by
    simpa only [VerticalIntegrable, trigammaRemainderMellinTransform, mul_assoc, mul_left_comm,
      mul_comm] using
      verticalIntegrable_riemannZeta_mul hx1
        (verticalIntegrable_trigamma_mellin x (by linarith) hx2 hx1.ne')
  rcases lt_or_gt_of_ne hσ1 with hleft | hright
  · have hi := (hr (2 - σ) (by linarith) (by linarith)).comp_neg
    apply hi.congr
    filter_upwards with y
    have he : ((2 - σ : ℝ) : ℂ) + (-y : ℝ) * I = 2 - ((σ : ℂ) + y * I) := by
      push_cast
      ring
    simpa only [he] using trigammaRemainderMellinTransform_reflect ((σ : ℂ) + y * I)
  · exact hr σ hright hσ2
private lemma hasSum_nat_mul_inv_sq (t : ℝ) :
    HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℂ) * t)⁻¹ ^ 2)
      ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ) ^ 2)) := by
  have hreal : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hsq : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹ ^ 2))
      ((Real.pi : ℂ) ^ 2 / 6) := by
    have h := Complex.hasSum_ofReal.mpr hreal
    push_cast at h
    simpa only [one_div, inv_pow, Nat.cast_add, Nat.cast_one] using h
  convert! hsq.mul_right ((t : ℂ)⁻¹ ^ 2) using 1
  · ext n
    simp [mul_pow, mul_comm]
  · simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
private lemma trigamma_remainder_term (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < 2)
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * t) - (((n + 1 : ℕ) : ℂ) * t)⁻¹ =
      (((n + 1 : ℕ) : ℂ) * t)⁻¹ ^ 2 +
        mellinInv σ (fun s => riemannZeta (2 - s) * Complex.Gamma s *
          Complex.Gamma (2 - s)) (((n + 1 : ℕ) : ℝ) * t) := by
  have h := trigamma_sub_inv_sq_eq_mellinInv_add_inv σ hσ1 hσ2
    (((n + 1 : ℕ) : ℝ) * t) (mul_pos (by positivity) ht)
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at h
  linear_combination h
theorem hasSum_trigamma_remainder (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < 2)
    (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * t) -
      (((n + 1 : ℕ) : ℂ) * t)⁻¹)
      ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ) ^ 2) + mellinInv σ
        (fun s => trigammaRemainderMellinTransform s) t) := by
  have hm := hasSum_mellinInv_nat_mul hσ1
    (verticalIntegrable_trigamma_mellin σ (by linarith) hσ2 hσ1.ne') t ht
  simpa only [trigammaRemainderMellinTransform, mul_assoc, mul_left_comm, mul_comm] using
    ((hasSum_nat_mul_inv_sq t).add hm).congr_fun (trigamma_remainder_term σ hσ1 hσ2 t ht)
theorem trigammaRemainderSum_eq_mellinInv (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < 2)
    (t : ℝ) (ht : 0 < t) :
    trigammaRemainderSum t = (Real.pi : ℂ) ^ 2 / (6 * (t : ℂ) ^ 2) +
      mellinInv σ trigammaRemainderMellinTransform t :=
  (hasSum_trigamma_remainder σ hσ1 hσ2 t ht).tsum_eq
theorem mellinInv_trigamma_remainder_reflection (σ : ℝ) (t : ℝ) (ht : 0 < t) :
    mellinInv (2 - σ) trigammaRemainderMellinTransform t =
    (t : ℂ)⁻¹ ^ 2 * mellinInv σ trigammaRemainderMellinTransform t⁻¹ := by
  simpa [Complex.cpow_neg, inv_pow] using
    mellinInv_reflection 2 trigammaRemainderMellinTransform_reflect σ t ht
private lemma trigamma_remainder_mellin_regularized (s : ℂ) (hs : s ≠ 1) (t : ℝ) :
    (s - 1) ^ 2 * (trigammaRemainderMellinTransform s * (t : ℂ) ^ (-s)) =
      -(riemannZeta₁ s * riemannZeta₁ (2 - s) *
        Complex.Gamma s * Complex.Gamma (2 - s) * (t : ℂ) ^ (-s)) := by
  unfold trigammaRemainderMellinTransform
  have hs' : 2 - s ≠ 1 := by intro h; apply hs; linear_combination -h
  rw [riemannZeta_eq_inv_sub_mul hs, riemannZeta_eq_inv_sub_mul hs',
    show (2 : ℂ) - s - 1 = -(s - 1) by ring]
  field_simp
private lemma hasDerivAt_trigamma_remainder_mellin_regularized (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℂ => -(riemannZeta₁ s * riemannZeta₁ (2 - s) *
      Complex.Gamma s * Complex.Gamma (2 - s) * (t : ℂ) ^ (-s)))
      ((t : ℂ)⁻¹ * Real.log t) 1 := by
  have hz := (differentiable_riemannZeta₁ 1).hasDerivAt
  have hg := Complex.differentiableAt_Gamma_one.hasDerivAt
  have hd : HasDerivAt (fun s : ℂ => 2 - s) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub 2
  have hz' := (show HasDerivAt riemannZeta₁ (deriv riemannZeta₁ 1) (2 - 1) by
    convert! hz using 1; norm_num).comp 1 hd
  have hg' := (show HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) (2 - 1) by
    convert! hg using 1; norm_num).comp 1 hd
  have hp := (hasDerivAt_id (1 : ℂ)).neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  convert! (((hz.mul hz').mul hg).mul hg').mul hp |>.neg using 1
  norm_num [Complex.cpow_neg_one, Complex.ofReal_log ht.le]
theorem tendsto_trigamma_remainder_mellin_residue (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s : ℂ => (s - 1) *
      (trigammaRemainderMellinTransform s * (t : ℂ) ^ (-s) - (-(t : ℂ)⁻¹) / (s - 1) ^ 2))
      (𝓝[≠] 1) (𝓝 ((t : ℂ)⁻¹ * Real.log t)) := by
  apply (hasDerivAt_trigamma_remainder_mellin_regularized t ht).tendsto_slope.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  simp only [riemannZeta₁_one,
    show (2 : ℂ) - 1 = 1 by norm_num,
    Complex.Gamma_one, one_mul, mul_one, Complex.cpow_neg_one]
  rw [← trigamma_remainder_mellin_regularized s hs1 t]
  field_simp
theorem exists_norm_trigamma_remainder_mellin_le (a b : ℝ) (ha : 0 < a) (hb : b < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖trigammaRemainderMellinTransform s‖ ≤
        C / (1 + s.im ^ 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_zeta_mul_Gamma_mul_reflected_le 2 a b (by linarith) (by linarith)
  refine ⟨C, hC0, fun s hsa hsb hsi => ?_⟩
  rw [show trigammaRemainderMellinTransform s =
      (riemannZeta s * Complex.Gamma s) *
        (riemannZeta (2 - s) * Complex.Gamma (2 - s)) by
    unfold trigammaRemainderMellinTransform
    ring]
  exact hC s hsa hsb hsi
theorem tendsto_integral_trigamma_remainder_horizontal
    (a b : ℝ) (ha : 0 < a) (hb : b < 2) (hab : a ≤ b) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun y : ℝ => ∫ x : ℝ in a..b,
      trigammaRemainderMellinTransform (x + y * I) *
        (t : ℂ) ^ (-(x + y * I))) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_trigamma_remainder_mellin_le a b ha hb
  apply tendsto_integral_horizontal_mul_cpow
    (fun s => trigammaRemainderMellinTransform s) a b C _ t ht
  intro s hs hsi
  rw [uIcc_of_le hab] at hs
  exact hC s hs.1 hs.2 hsi
private lemma differentiableAt_remainder_mellin_kernel (s : ℂ)
    (hs : 0 < s.re) (hs2 : s.re < 2) (hs1 : s ≠ 1) (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℂ (fun s => trigammaRemainderMellinTransform s * (t : ℂ) ^ (-s)) s := by
  unfold trigammaRemainderMellinTransform
  convert! (differentiableAt_trigamma_mellin_kernel s hs hs2 hs1 t ht).mul
    (differentiableAt_riemannZeta hs1) using 1
  ext z
  dsimp only [Pi.mul_apply]
  ring
private lemma mellinInv_trigamma_remainder_shift (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) (hb : b < 2) (t : ℝ) (ht : 0 < t) :
    mellinInv b trigammaRemainderMellinTransform t =
    mellinInv a trigammaRemainderMellinTransform t + (t : ℂ)⁻¹ * Real.log t := by
  apply mellinInv_eq_add_of_double_pole trigammaRemainderMellinTransform a b 1
    (-(t : ℂ)⁻¹) ((t : ℂ)⁻¹ * Real.log t) ha1 hb1 t ht
  · intro s hsa hsb hs1
    simpa using differentiableAt_remainder_mellin_kernel s
      (ha.trans_le hsa) (hsb.trans_lt hb) (by simpa using hs1) 1 zero_lt_one
  · simpa using tendsto_trigamma_remainder_mellin_residue t ht
  · exact verticalIntegrable_trigamma_remainder_mellin a ha (by linarith) ha1.ne
  · exact verticalIntegrable_trigamma_remainder_mellin b (by linarith) hb hb1.ne'
  · exact tendsto_integral_trigamma_remainder_horizontal a b ha hb (by linarith) t ht
theorem trigammaRemainderSum_add_eq (t : ℝ) (ht : 0 < t) :
    trigammaRemainderSum t + (Real.pi : ℂ) ^ 2 / 6 =
      (Real.pi : ℂ) ^ 2 / (6 * (t : ℂ) ^ 2) +
        (t : ℂ)⁻¹ * Real.log t + (t : ℂ)⁻¹ ^ 2 * trigammaRemainderSum t⁻¹ := by
  rw [trigammaRemainderSum_eq_mellinInv (3 / 2) (by norm_num) (by norm_num) t ht,
    trigammaRemainderSum_eq_mellinInv (3 / 2) (by norm_num) (by norm_num) t⁻¹ (inv_pos.mpr ht),
    mellinInv_trigamma_remainder_shift (2 - 3 / 2) (3 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t ht,
    mellinInv_trigamma_remainder_reflection (3 / 2) t ht]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ring
end SIC
end
end

section
noncomputable section
open Complex Real Filter MeasureTheory Set
open scoped Topology
namespace SIC
def digammaMellinTransform (s : ℂ) : ℂ :=
  -riemannZeta (1 - s) * Complex.Gamma s * Complex.Gamma (1 - s)
private lemma integral_trigamma_add_one (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ in 0..t, deriv Complex.digamma ((x : ℂ) + 1)) =
      Complex.digamma t + (t : ℂ)⁻¹ + Real.eulerMascheroniConstant := by
  have ha (x : ℝ) (hx : x ∈ uIcc 0 t) :
      AnalyticAt ℂ Complex.digamma ((x : ℂ) + 1) := by
    rw [uIcc_of_le ht.le] at hx
    apply analyticAt_digamma_of_re_pos
    simp only [add_re, ofReal_re, one_re]
    linarith [hx.1]
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) :
      HasDerivAt (fun x : ℝ => Complex.digamma ((x : ℂ) + 1))
        (deriv Complex.digamma ((x : ℂ) + 1)) x := by
    simpa using ((ha x hx).differentiableAt.hasDerivAt.comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const 1)).comp_ofReal
  have hc : ContinuousOn (fun x : ℝ => deriv Complex.digamma ((x : ℂ) + 1)) (uIcc 0 t) :=
    fun x hx => ((ha x hx).deriv.continuousAt.comp
      (f := fun x : ℝ => (x : ℂ) + 1) (by fun_prop)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    Complex.ofReal_zero, zero_add, Complex.digamma_one,
    Complex.digamma_apply_add_one _ (fun n hn => by
      have := congrArg Complex.re hn
      simp at this
      have := Nat.cast_nonneg (α := ℝ) n
      linarith)]
  ring
private lemma mellinInv_digamma_translate (σ : ℝ) (hσ : σ ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    (t : ℂ) * mellinInv (σ + 1) (fun s =>
      (riemannZeta (2 - s) * Complex.Gamma s * Complex.Gamma (2 - s)) / (1 - s)) t =
      mellinInv σ digammaMellinTransform t := by
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have hs : (σ : ℂ) + y * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    exact hσ (by simpa using this)
  have he : ((σ + 1 : ℝ) : ℂ) + y * I = ((σ : ℂ) + y * I) + 1 := by
    push_cast
    ring
  rw [he, show (2 : ℂ) - (((σ : ℂ) + y * I) + 1) = 1 - ((σ : ℂ) + y * I) by ring,
    Complex.Gamma_add_one _ hs,
    show -(((σ : ℂ) + y * I) + 1) = -((σ : ℂ) + y * I) + (-1) by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_neg_one]
  unfold digammaMellinTransform
  rw [show (1 : ℂ) - (((σ : ℂ) + y * I) + 1) = -((σ : ℂ) + y * I) by ring]
  field_simp [hs, Complex.ofReal_ne_zero.mpr ht.ne']
theorem mellinInv_digamma_add_inv (σ : ℝ) (hσ : -1 < σ) (hσ0 : σ < 0)
    (t : ℝ) (ht : 0 < t) :
    mellinInv σ digammaMellinTransform t =
      Complex.digamma t + (t : ℂ)⁻¹ + Real.eulerMascheroniConstant := by
  rw [← mellinInv_digamma_translate σ hσ0.ne t ht,
    ← integral_mellinInv_zero_to (by linarith : σ + 1 < 1)
      (verticalIntegrable_trigamma_mellin (σ + 1) (by linarith) (by linarith)
        (by linarith)) t ht,
    ← integral_trigamma_add_one t ht]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [uIoc_of_le ht.le] at hx
  rw [mellinInv_trigamma_sub_inv_sq _ (by linarith) (by linarith) x hx.1,
    deriv_digamma_add_one_of_re_pos _ (by simpa using hx.1)]
private lemma differentiableAt_Gamma_of_neg_one_lt (s : ℂ) (hs : -1 < s.re)
    (hs0 : s ≠ 0) : DifferentiableAt ℂ Complex.Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro n hn
  cases n with
  | zero => exact hs0 (by simpa using hn)
  | succ n =>
    have := congrArg Complex.re hn
    simp only [Nat.cast_add, Nat.cast_one, neg_re, add_re, natCast_re, one_re] at this
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
theorem differentiableAt_digammaMellinTransform (s : ℂ) (hs : -1 < s.re)
    (hs2 : s.re < 2) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ digammaMellinTransform s := by
  have hz : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  have hd : DifferentiableAt ℂ (fun s : ℂ => 1 - s) s :=
    differentiableAt_id.const_sub 1
  exact (((differentiableAt_riemannZeta hz).comp s hd).neg.mul
    (differentiableAt_Gamma_of_neg_one_lt s hs hs0)).mul
      ((differentiableAt_Gamma_of_neg_one_lt (1 - s) (by simp; linarith)
        (sub_ne_zero.mpr hs1.symm)).comp s hd)
theorem exists_norm_digammaMellinTransform_le (a b : ℝ) (ha : -1 < a) (hb : b < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖digammaMellinTransform s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_Gamma_le a b ha
  obtain ⟨Cz, hCz0, hCz⟩ := exists_norm_zeta_mul_Gamma_le (1 - b) (1 - a) (by linarith)
  refine ⟨Cg * Cz, mul_nonneg hCg0 hCz0, fun s hsa hsb hsi => ?_⟩
  have hz : ‖riemannZeta (1 - s) * Complex.Gamma (1 - s)‖ ≤ Cz / (1 + s.im ^ 2) := by
    simpa using hCz (1 - s) (by simp; linarith) (by simp; linarith) (by simpa)
  calc
    _ = ‖Complex.Gamma s‖ * ‖riemannZeta (1 - s) * Complex.Gamma (1 - s)‖ := by
      simp [digammaMellinTransform, mul_comm, mul_left_comm]
    _ ≤ Cg * (Cz / (1 + s.im ^ 2)) :=
      mul_le_mul (hCg s hsa hsb hsi) hz (norm_nonneg _) hCg0
    _ = _ := by ring
theorem verticalIntegrable_digammaMellinTransform (σ : ℝ) (hσ : -1 < σ)
    (hσ2 : σ < 2) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) :
    VerticalIntegrable digammaMellinTransform σ := by
  obtain ⟨C, _, hC⟩ := exists_norm_digammaMellinTransform_le σ σ hσ hσ2
  apply verticalIntegrable_of_quadratic_decay digammaMellinTransform σ C
  · apply continuous_iff_continuousAt.mpr
    intro y
    apply (differentiableAt_digammaMellinTransform (σ + y * I)
      (by simpa) (by simpa) (by
        intro h; apply hσ0; simpa using congrArg Complex.re h) (by
        intro h; apply hσ1; simpa using congrArg Complex.re h)).continuousAt.comp
      (f := fun y : ℝ => (σ : ℂ) + y * I)
    fun_prop
  · intro y hy
    simpa using hC (σ + y * I) (by simp) (by simp) (by simpa)
theorem digammaMellinTransform_regularized_zero (s : ℂ) (hs : s ≠ 0) (t : ℝ) :
    s ^ 2 * (digammaMellinTransform s * (t : ℂ) ^ (-s)) =
      riemannZeta₁ (1 - s) * Complex.Gamma (s + 1) * Complex.Gamma (1 - s) *
        (t : ℂ) ^ (-s) := by
  have h : 1 - s ≠ 1 := by intro h; apply hs; linear_combination -h
  rw [digammaMellinTransform, riemannZeta_eq_inv_sub_mul h, Complex.Gamma_add_one s hs]
  rw [show (1 : ℂ) - s - 1 = -s by ring]
  field_simp
set_option maxHeartbeats 4000000 in
theorem hasDerivAt_digammaMellinTransform_regularized_zero (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℂ => riemannZeta₁ (1 - s) * Complex.Gamma (s + 1) *
      Complex.Gamma (1 - s) * (t : ℂ) ^ (-s))
      (-(Real.eulerMascheroniConstant : ℂ) - Real.log t) 0 := by
  have hz : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) (1 - 0) := by
    simpa using (differentiable_riemannZeta₁ 1).hasDerivAt
  have hg₁ : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) ((0 : ℂ) + 1) := by
    simpa using Complex.differentiableAt_Gamma_one.hasDerivAt
  have hg₂ : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) (1 - (0 : ℂ)) := by
    simpa using Complex.differentiableAt_Gamma_one.hasDerivAt
  have hp := (hasDerivAt_id (0 : ℂ)).neg.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  convert! (((hz.comp 0 ((hasDerivAt_id (0 : ℂ)).const_sub 1)).mul
    (hg₁.comp 0 ((hasDerivAt_id (0 : ℂ)).add_const 1))).mul
    (hg₂.comp 0 ((hasDerivAt_id (0 : ℂ)).const_sub 1))).mul hp using 1
  simp [Complex.ofReal_log ht.le]
  ring
theorem tendsto_digammaMellinTransform_residue_zero (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s : ℂ => s *
      (digammaMellinTransform s * (t : ℂ) ^ (-s) - 1 / s ^ 2))
      (𝓝[≠] 0) (𝓝 (-(Real.eulerMascheroniConstant : ℂ) - Real.log t)) := by
  apply (hasDerivAt_digammaMellinTransform_regularized_zero t ht).tendsto_slope.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero, zero_add, neg_zero,
    riemannZeta₁_one, Complex.Gamma_one, Complex.cpow_zero, mul_one]
  rw [← digammaMellinTransform_regularized_zero s hs0 t]
  field_simp
theorem tendsto_digammaMellinTransform_residue_one (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s : ℂ => (s - 1) * digammaMellinTransform s * (t : ℂ) ^ (-s))
      (𝓝[≠] 1) (𝓝 (-(t : ℂ)⁻¹ / 2)) := by
  have hz : ContinuousAt (fun s : ℂ => riemannZeta (1 - s)) 1 :=
    (differentiableAt_riemannZeta (by norm_num : (1 : ℂ) - 1 ≠ 1)).continuousAt.comp
      (f := fun s : ℂ => 1 - s) (by fun_prop)
  have hg : ContinuousAt (fun s : ℂ => Complex.Gamma (2 - s)) 1 := by
    apply (show ContinuousAt Complex.Gamma (2 - (1 : ℂ)) by
      rw [show (2 : ℂ) - 1 = 1 by norm_num]
      exact Complex.continuousAt_Gamma_one).comp
        (f := fun s : ℂ => 2 - s)
    fun_prop
  have hp : ContinuousAt (fun s : ℂ => (t : ℂ) ^ (-s)) 1 :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hh := (((hz.mul Complex.continuousAt_Gamma_one).mul hg).mul hp).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  simp only [Pi.mul_apply, sub_self, riemannZeta_zero, Complex.Gamma_one,
    show (2 : ℂ) - 1 = 1 by norm_num, mul_one, Complex.cpow_neg_one] at hh
  convert! hh.congr' ?_ using 1
  · congr 1
    ring
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  dsimp only [Pi.mul_apply]
  rw [show (2 : ℂ) - s = (1 - s) + 1 by ring,
    Complex.Gamma_add_one _ (sub_ne_zero.mpr hs1.symm), digammaMellinTransform]
  ring
theorem tendsto_integral_digammaMellinTransform_horizontal (a b : ℝ)
    (ha : -1 < a) (hb : b < 2) (hab : a ≤ b) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun y : ℝ => ∫ x : ℝ in a..b,
      digammaMellinTransform (x + y * I) * (t : ℂ) ^ (-(x + y * I)))
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_digammaMellinTransform_le a b ha hb
  apply tendsto_integral_horizontal_mul_cpow
    digammaMellinTransform a b C _ t ht
  intro s hs hsi
  rw [uIcc_of_le hab] at hs
  exact hC s hs.1 hs.2 hsi
private lemma mellinInv_digamma_shift_zero (a b : ℝ)
    (ha : -1 < a) (ha0 : a < 0) (hb0 : 0 < b) (hb : b < 1) (t : ℝ) (ht : 0 < t) :
    mellinInv b digammaMellinTransform t = mellinInv a digammaMellinTransform t +
      (-(Real.eulerMascheroniConstant : ℂ) - Real.log t) := by
  apply mellinInv_eq_add_of_double_pole digammaMellinTransform a b 0 1 _ ha0 hb0 t ht
  · intro s hsa hsb hs0
    apply differentiableAt_digammaMellinTransform s (by linarith) (by linarith)
      (by simpa using hs0)
    intro h
    have := congrArg Complex.re h
    simp only [one_re] at this
    linarith
  · simpa using tendsto_digammaMellinTransform_residue_zero t ht
  · exact verticalIntegrable_digammaMellinTransform a ha (by linarith) ha0.ne (by linarith)
  · exact verticalIntegrable_digammaMellinTransform b (by linarith) (by linarith) hb0.ne' hb.ne
  · exact tendsto_integral_digammaMellinTransform_horizontal a b ha (by linarith)
      (by linarith) t ht
private lemma mellinInv_digamma_shift_one (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) (hb : b < 2) (t : ℝ) (ht : 0 < t) :
    mellinInv b digammaMellinTransform t = mellinInv a digammaMellinTransform t -
      (t : ℂ)⁻¹ / 2 := by
  rw [sub_eq_add_neg, ← neg_div]
  apply mellinInv_eq_add_of_double_pole digammaMellinTransform a b 1 0 _ ha1 hb1 t ht
  · intro s hsa hsb hs1
    apply differentiableAt_digammaMellinTransform s (by linarith) (by linarith)
      _ (by simpa using hs1)
    intro h
    simp [h] at hsa
    linarith
  · simpa [mul_assoc] using tendsto_digammaMellinTransform_residue_one t ht
  · exact verticalIntegrable_digammaMellinTransform a (by linarith) (by linarith) ha.ne' ha1.ne
  · exact verticalIntegrable_digammaMellinTransform b (by linarith) hb (by linarith) hb1.ne'
  · exact tendsto_integral_digammaMellinTransform_horizontal a b (by linarith) hb
      (by linarith) t ht
theorem mellinInv_digamma_sub_log_add_half_inv (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < 2)
    (t : ℝ) (ht : 0 < t) :
    mellinInv σ digammaMellinTransform t =
      Complex.digamma t - Complex.log t + (t : ℂ)⁻¹ / 2 := by
  rw [mellinInv_digamma_shift_one (1 / 2) σ (by norm_num) (by norm_num) hσ1 hσ2 t ht,
    mellinInv_digamma_shift_zero (-(1 / 2)) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t ht,
    mellinInv_digamma_add_inv (-(1 / 2)) (by norm_num) (by norm_num) t ht,
    Complex.ofReal_log ht.le]
  ring
end SIC
end
end

section
noncomputable section
open Complex Real Filter MeasureTheory Set
open scoped Topology
namespace SIC
def digammaRemainderSum (t : ℝ) : ℂ :=
  ∑' n : ℕ, (Complex.digamma (((n + 1 : ℕ) : ℂ) * t) -
    Complex.log (((n + 1 : ℕ) : ℂ) * t) + (((n + 1 : ℕ) : ℂ) * t)⁻¹ / 2)
def digammaRemainderMellinTransform (s : ℂ) : ℂ :=
  riemannZeta s * digammaMellinTransform s
theorem hasSum_digamma_remainder (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < 2)
    (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => Complex.digamma (((n + 1 : ℕ) : ℂ) * t) -
      Complex.log (((n + 1 : ℕ) : ℂ) * t) + (((n + 1 : ℕ) : ℂ) * t)⁻¹ / 2)
      (mellinInv σ digammaRemainderMellinTransform t) := by
  have h := hasSum_mellinInv_nat_mul hσ1
    (verticalIntegrable_digammaMellinTransform σ (by linarith) hσ2
      (by linarith) hσ1.ne') t ht
  apply h.congr_fun
  intro n
  simpa using (mellinInv_digamma_sub_log_add_half_inv σ hσ1 hσ2
    (((n + 1 : ℕ) : ℝ) * t) (mul_pos (by positivity) ht)).symm
theorem digammaRemainderSum_eq_mellinInv (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < 2)
    (t : ℝ) (ht : 0 < t) :
    digammaRemainderSum t = mellinInv σ digammaRemainderMellinTransform t :=
  (hasSum_digamma_remainder σ hσ1 hσ2 t ht).tsum_eq
theorem digammaRemainderMellinTransform_reflect (s : ℂ) :
    digammaRemainderMellinTransform (1 - s) = digammaRemainderMellinTransform s := by
  simp only [digammaRemainderMellinTransform, digammaMellinTransform, sub_sub_cancel]
  ring
private lemma cpow_reflected_digamma_kernel (t : ℝ) (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ (-(1 - s)) = (t : ℂ)⁻¹ * ((t⁻¹ : ℝ) : ℂ) ^ (-s) := by
  rw [show -(1 - s) = (-1 : ℂ) + s by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),
    ofReal_inv, Complex.inv_cpow_ofReal_nonneg ht.le]
  simp only [Complex.cpow_neg, Complex.cpow_one, inv_inv]
theorem mellinInv_digamma_remainder_reflection (σ : ℝ) (t : ℝ) (ht : 0 < t) :
    mellinInv (1 - σ) digammaRemainderMellinTransform t =
      (t : ℂ)⁻¹ * mellinInv σ digammaRemainderMellinTransform t⁻¹ := by
  simpa [Complex.cpow_neg_one] using
    mellinInv_reflection 1 digammaRemainderMellinTransform_reflect σ t ht
private lemma differentiableAt_digammaRemainderMellinTransform (s : ℂ)
    (hs : -1 < s.re) (hs2 : s.re < 2) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ digammaRemainderMellinTransform s :=
  (differentiableAt_riemannZeta hs1).mul
    (differentiableAt_digammaMellinTransform s hs hs2 hs0 hs1)
theorem exists_norm_digammaRemainderMellinTransform_le (a b : ℝ)
    (ha : -1 < a) (hb : b < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖digammaRemainderMellinTransform s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_zeta_mul_Gamma_mul_reflected_le 1 a b ha (by linarith)
  refine ⟨C, hC0, fun s hsa hsb hsi => ?_⟩
  simpa [digammaRemainderMellinTransform, digammaMellinTransform, mul_assoc,
    mul_left_comm] using hC s hsa hsb hsi
theorem verticalIntegrable_digammaRemainderMellinTransform (σ : ℝ)
    (hσ : -1 < σ) (hσ2 : σ < 2) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) :
    VerticalIntegrable digammaRemainderMellinTransform σ := by
  obtain ⟨C, _, hC⟩ := exists_norm_digammaRemainderMellinTransform_le σ σ hσ hσ2
  apply verticalIntegrable_of_quadratic_decay digammaRemainderMellinTransform σ C
  · apply continuous_iff_continuousAt.mpr
    intro y
    apply (differentiableAt_digammaRemainderMellinTransform (σ + y * I)
      (by simpa) (by simpa) (by
        intro h; apply hσ0; simpa using congrArg Complex.re h) (by
        intro h; apply hσ1; simpa using congrArg Complex.re h)).continuousAt.comp
      (f := fun y : ℝ => (σ : ℂ) + y * I)
    fun_prop
  · intro y hy
    simpa using hC (σ + y * I) (by simp) (by simp) (by simpa)
private lemma hasDerivAt_digamma_remainder_regularized_zero (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℂ => riemannZeta s * (riemannZeta₁ (1 - s) *
      Complex.Gamma (s + 1) * Complex.Gamma (1 - s) * (t : ℂ) ^ (-s)))
      (((Real.log t : ℂ) + Real.eulerMascheroniConstant - Complex.log (2 * Real.pi)) / 2)
      0 := by
  have hz := (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
  rw [deriv_riemannZeta_zero] at hz
  convert! hz.mul (hasDerivAt_digammaMellinTransform_regularized_zero t ht) using 1
  norm_num [riemannZeta_zero]
  ring
theorem tendsto_digamma_remainder_residue_zero (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s : ℂ => s * (digammaRemainderMellinTransform s * (t : ℂ) ^ (-s) -
      (-1 / 2) / s ^ 2)) (𝓝[≠] 0)
      (𝓝 (((Real.log t : ℂ) + Real.eulerMascheroniConstant - Complex.log (2 * Real.pi)) / 2)) := by
  apply (hasDerivAt_digamma_remainder_regularized_zero t ht).tendsto_slope.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero, zero_add, neg_zero,
    riemannZeta_zero, riemannZeta₁_one, Complex.Gamma_one, Complex.cpow_zero, mul_one]
  rw [← digammaMellinTransform_regularized_zero s hs0 t, digammaRemainderMellinTransform]
  field_simp
private lemma tendsto_one_sub_nhds_ne_zero :
    Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] 1) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun s : ℂ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 1 - s ≠ 0
    exact sub_ne_zero.mpr (show s ≠ 1 from hs).symm
theorem tendsto_digamma_remainder_residue_one (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s : ℂ => (s - 1) *
      (digammaRemainderMellinTransform s * (t : ℂ) ^ (-s) - (-(t : ℂ)⁻¹ / 2) / (s - 1) ^ 2))
      (𝓝[≠] 1) (𝓝 ((t : ℂ)⁻¹ *
        ((Real.log t : ℂ) - Real.eulerMascheroniConstant + Complex.log (2 * Real.pi)) / 2)) := by
  have h := ((tendsto_digamma_remainder_residue_zero t⁻¹ (inv_pos.mpr ht)).comp
    tendsto_one_sub_nhds_ne_zero).const_mul (-(t : ℂ)⁻¹)
  rw [Real.log_inv, Complex.ofReal_neg] at h
  convert! h.congr' ?_ using 1
  · congr 1
    ring
  filter_upwards with s
  dsimp only [Function.comp_def]
  rw [digammaRemainderMellinTransform_reflect,
    show (t : ℂ) ^ (-s) = (t : ℂ)⁻¹ * ((t⁻¹ : ℝ) : ℂ) ^ (-(1 - s)) by
      simpa using cpow_reflected_digamma_kernel t ht (1 - s),
    show ((1 : ℂ) - s) ^ 2 = (s - 1) ^ 2 by ring]
  ring
private lemma tendsto_integral_digamma_remainder_horizontal (a b : ℝ)
    (ha : -1 < a) (hb : b < 2) (hab : a ≤ b) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun y : ℝ => ∫ x : ℝ in a..b,
      digammaRemainderMellinTransform (x + y * I) * (t : ℂ) ^ (-(x + y * I)))
      (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_digammaRemainderMellinTransform_le a b ha hb
  apply tendsto_integral_horizontal_mul_cpow
    digammaRemainderMellinTransform a b C _ t ht
  intro s hs hsi
  rw [uIcc_of_le hab] at hs
  exact hC s hs.1 hs.2 hsi
private lemma mellinInv_digamma_remainder_shift_zero (a b : ℝ)
    (ha : -1 < a) (ha0 : a < 0) (hb0 : 0 < b) (hb : b < 1) (t : ℝ) (ht : 0 < t) :
    mellinInv b digammaRemainderMellinTransform t =
      mellinInv a digammaRemainderMellinTransform t +
        ((Real.log t : ℂ) + Real.eulerMascheroniConstant - Complex.log (2 * Real.pi)) / 2 := by
  apply mellinInv_eq_add_of_double_pole digammaRemainderMellinTransform a b 0 (-1 / 2)
    _ ha0 hb0 t ht
  · intro s hsa hsb hs0
    apply differentiableAt_digammaRemainderMellinTransform s (by linarith) (by linarith)
      (by simpa using hs0)
    intro h
    have := congrArg Complex.re h
    simp only [one_re] at this
    linarith
  · simpa using tendsto_digamma_remainder_residue_zero t ht
  · exact verticalIntegrable_digammaRemainderMellinTransform a ha (by linarith)
      ha0.ne (by linarith)
  · exact verticalIntegrable_digammaRemainderMellinTransform b (by linarith) (by linarith)
      hb0.ne' hb.ne
  · exact tendsto_integral_digamma_remainder_horizontal a b ha (by linarith)
      (by linarith) t ht
private lemma mellinInv_digamma_remainder_shift_one (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) (hb : b < 2) (t : ℝ) (ht : 0 < t) :
    mellinInv b digammaRemainderMellinTransform t =
      mellinInv a digammaRemainderMellinTransform t + (t : ℂ)⁻¹ *
        ((Real.log t : ℂ) - Real.eulerMascheroniConstant + Complex.log (2 * Real.pi)) / 2 := by
  apply mellinInv_eq_add_of_double_pole digammaRemainderMellinTransform a b 1
    (-(t : ℂ)⁻¹ / 2) _ ha1 hb1 t ht
  · intro s hsa hsb hs1
    apply differentiableAt_digammaRemainderMellinTransform s (by linarith) (by linarith)
      _ (by simpa using hs1)
    intro h
    simp [h] at hsa
    linarith
  · simpa using tendsto_digamma_remainder_residue_one t ht
  · exact verticalIntegrable_digammaRemainderMellinTransform a (by linarith)
      (by linarith) ha.ne' ha1.ne
  · exact verticalIntegrable_digammaRemainderMellinTransform b (by linarith) hb
      (by linarith) hb1.ne'
  · exact tendsto_integral_digamma_remainder_horizontal a b (by linarith) hb
      (by linarith) t ht
theorem digammaRemainderSum_add_eq (t : ℝ) (ht : 0 < t) :
    digammaRemainderSum t + Complex.log (2 * Real.pi) / 2 -
        (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log t : ℂ) / 2 =
      (t : ℂ)⁻¹ * (digammaRemainderSum t⁻¹ + Complex.log (2 * Real.pi) / 2 -
        (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log t⁻¹ : ℂ) / 2) := by
  rw [digammaRemainderSum_eq_mellinInv (3 / 2) (by norm_num) (by norm_num) t ht,
    digammaRemainderSum_eq_mellinInv (3 / 2) (by norm_num) (by norm_num) t⁻¹ (inv_pos.mpr ht),
    mellinInv_digamma_remainder_shift_one (1 / 2) (3 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t ht,
    mellinInv_digamma_remainder_shift_zero (1 - 3 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) t ht,
    mellinInv_digamma_remainder_reflection (3 / 2) t ht,
    Real.log_inv, Complex.ofReal_neg]
  ring
end SIC
end
end

section
noncomputable section
open Complex Real Set Filter
namespace SIC
theorem summable_barnesGamma21Series (omega₁ omega₂ : ℂ)
    (hratio : omega₂ / omega₁ ∈ Complex.slitPlane) :
    Summable (fun n : ℕ =>
      deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * omega₂ / omega₁) -
        omega₁ / (((n + 1 : ℕ) : ℂ) * omega₂)) := by
  have homega₁ := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hratio)).2
  have homega₂ := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hratio)).1
  apply (summable_deriv_digamma_mul_sub_inv (omega₂ / omega₁) hratio).congr
  intro n
  have hn : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.add_one_ne_zero n
  congr 1
  · ring_nf
  · field_simp [homega₁, homega₂, hn]
noncomputable def barnesGamma21 (omega₁ omega₂ : ℂ) : ℂ :=
  -((omega₁ ^ 2)⁻¹ * ∑' n : ℕ,
      (deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * omega₂ / omega₁) -
        omega₁ / (((n + 1 : ℕ) : ℂ) * omega₂)) +
    π ^ 2 / (6 * omega₁ ^ 2) - Complex.log omega₂ / (omega₁ * omega₂) +
    (Real.eulerMascheroniConstant : ℂ) / (omega₁ * omega₂))
private lemma barnesGamma21_eq_trigammaRemainderSum (omega₁ omega₂ : ℝ) :
    barnesGamma21 omega₁ omega₂ =
      -(((omega₁ : ℂ) ^ 2)⁻¹ * trigammaRemainderSum (omega₂ / omega₁) +
        (Real.pi : ℂ) ^ 2 / (6 * (omega₁ : ℂ) ^ 2) -
        Complex.log omega₂ / ((omega₁ : ℂ) * omega₂) +
        (Real.eulerMascheroniConstant : ℂ) / ((omega₁ : ℂ) * omega₂)) := by
  unfold barnesGamma21 trigammaRemainderSum
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_comm, mul_left_comm]
theorem barnesGamma21_symm_of_pos (omega₁ omega₂ : ℝ) (h₁ : 0 < omega₁) (h₂ : 0 < omega₂) :
    barnesGamma21 omega₁ omega₂ = barnesGamma21 omega₂ omega₁ := by
  have h := trigammaRemainderSum_add_eq (omega₂ / omega₁) (div_pos h₂ h₁)
  rw [inv_div, Real.log_div h₂.ne' h₁.ne'] at h
  push_cast at h
  rw [Complex.ofReal_log h₁.le, Complex.ofReal_log h₂.le] at h
  rw [barnesGamma21_eq_trigammaRemainderSum, barnesGamma21_eq_trigammaRemainderSum]
  have h₁0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have h₂0 := Complex.ofReal_ne_zero.mpr h₂.ne'
  field_simp at h ⊢
  linear_combination -h
theorem summable_barnesGamma22Series (omega₁ omega₂ : ℂ)
    (hratio : omega₂ / omega₁ ∈ Complex.slitPlane) :
    Summable (fun n : ℕ =>
      Complex.digamma (((n + 1 : ℕ) : ℂ) * omega₂ / omega₁) -
        Complex.log (((n + 1 : ℕ) : ℂ) * omega₂ / omega₁) +
        omega₁ / (2 * ((n + 1 : ℕ) : ℂ) * omega₂)) := by
  have homega₁ := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hratio)).2
  have homega₂ := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hratio)).1
  apply (summable_digamma_mul_sub_log_add_half_inv (omega₂ / omega₁) hratio).congr
  intro n
  have hn : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.add_one_ne_zero n
  congr 1
  · congr 1 <;> ring_nf
  · field_simp [homega₁, homega₂, hn]
noncomputable def barnesGamma22 (omega₁ omega₂ : ℂ) : ℂ :=
  -(omega₁⁻¹ * ∑' n : ℕ,
      (Complex.digamma (((n + 1 : ℕ) : ℂ) * omega₂ / omega₁) -
        Complex.log (((n + 1 : ℕ) : ℂ) * omega₂ / omega₁) +
        omega₁ / (2 * ((n + 1 : ℕ) : ℂ) * omega₂)) +
    (omega₁⁻¹ + omega₂⁻¹) * Complex.log omega₁ / 2 -
    ((Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * π) : ℂ)) / (2 * omega₁) +
    (omega₁ - omega₂) / (2 * omega₁ * omega₂) * Complex.log (omega₂ / omega₁) -
    (Real.eulerMascheroniConstant : ℂ) / 2 * (omega₁⁻¹ + omega₂⁻¹))
private lemma barnesGamma22_eq_digammaRemainderSum (omega₁ omega₂ : ℝ) :
    barnesGamma22 omega₁ omega₂ =
      -((omega₁ : ℂ)⁻¹ * digammaRemainderSum (omega₂ / omega₁) +
        ((omega₁ : ℂ)⁻¹ + (omega₂ : ℂ)⁻¹) * Complex.log omega₁ / 2 -
        ((Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * π) : ℂ)) / (2 * omega₁) +
        ((omega₁ : ℂ) - omega₂) / (2 * omega₁ * omega₂) *
          Complex.log ((omega₂ : ℂ) / omega₁) -
        (Real.eulerMascheroniConstant : ℂ) / 2 * ((omega₁ : ℂ)⁻¹ + (omega₂ : ℂ)⁻¹)) := by
  unfold barnesGamma22 digammaRemainderSum
  push_cast
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_comm, mul_left_comm]
private lemma log_div_pos_periods (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Complex.log ((a : ℂ) / b) = Complex.log a - Complex.log b := by
  rw [← Complex.ofReal_div, ← Complex.ofReal_log (div_pos ha hb).le,
    Real.log_div ha.ne' hb.ne', Complex.ofReal_sub,
    Complex.ofReal_log ha.le, Complex.ofReal_log hb.le]
theorem barnesGamma22_symm_of_pos (omega₁ omega₂ : ℝ) (h₁ : 0 < omega₁) (h₂ : 0 < omega₂) :
    barnesGamma22 omega₁ omega₂ = barnesGamma22 omega₂ omega₁ := by
  have h := digammaRemainderSum_add_eq (omega₂ / omega₁) (div_pos h₂ h₁)
  rw [inv_div, Real.log_div h₂.ne' h₁.ne', Real.log_div h₁.ne' h₂.ne'] at h
  push_cast at h
  rw [Complex.ofReal_log h₁.le, Complex.ofReal_log h₂.le] at h
  rw [barnesGamma22_eq_digammaRemainderSum, barnesGamma22_eq_digammaRemainderSum,
    log_div_pos_periods omega₂ omega₁ h₂ h₁, log_div_pos_periods omega₁ omega₂ h₁ h₂,
    Complex.ofReal_log (by positivity : 0 ≤ 2 * π)]
  push_cast
  have h₁0 := Complex.ofReal_ne_zero.mpr h₁.ne'
  have h₂0 := Complex.ofReal_ne_zero.mpr h₂.ne'
  field_simp at h ⊢
  linear_combination -h
private lemma barnesGamma21_eq_tsum_ratio (omega₁ omega₂ : ℂ) :
    barnesGamma21 omega₁ omega₂ =
      -((omega₁ ^ 2)⁻¹ * ∑' n : ℕ,
        (deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * (omega₂ / omega₁)) -
          (((n + 1 : ℕ) : ℂ) * (omega₂ / omega₁))⁻¹) +
        π ^ 2 / (6 * omega₁ ^ 2) - Complex.log omega₂ / (omega₁ * omega₂) +
        (Real.eulerMascheroniConstant : ℂ) / (omega₁ * omega₂)) := by
  simp only [barnesGamma21, div_eq_mul_inv, mul_inv, inv_inv,
    mul_assoc, mul_comm, mul_left_comm]
private lemma barnesGamma22_eq_tsum_ratio (omega₁ omega₂ : ℂ) :
    barnesGamma22 omega₁ omega₂ =
      -(omega₁⁻¹ * ∑' n : ℕ,
        (Complex.digamma (((n + 1 : ℕ) : ℂ) * (omega₂ / omega₁)) -
          Complex.log (((n + 1 : ℕ) : ℂ) * (omega₂ / omega₁)) +
          (((n + 1 : ℕ) : ℂ) * (omega₂ / omega₁))⁻¹ / 2) +
        (omega₁⁻¹ + omega₂⁻¹) * Complex.log omega₁ / 2 -
        ((Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * π) : ℂ)) / (2 * omega₁) +
        (omega₁ - omega₂) / (2 * omega₁ * omega₂) * Complex.log (omega₂ / omega₁) -
        (Real.eulerMascheroniConstant : ℂ) / 2 * (omega₁⁻¹ + omega₂⁻¹)) := by
  simp only [barnesGamma22, div_eq_mul_inv, mul_inv, inv_inv,
    mul_assoc, mul_comm, mul_left_comm]
theorem differentiableAt_barnesGamma21_comp {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hgslit : g z ∈ Complex.slitPlane) (hratio : g z / f z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w => barnesGamma21 (f w) (g w)) z := by
  have hf0 := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hratio)).2
  have hg0 := Complex.slitPlane_ne_zero hgslit
  have hsum := (differentiableOn_tsum_trigamma_remainder.differentiableAt
    (Complex.isOpen_slitPlane.mem_nhds hratio)).comp z (hg.div hf hf0)
  have hquad := (differentiableAt_const (π ^ 2 : ℂ)).div ((hf.pow 2).const_mul 6)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hf0))
  have hlog := (hg.clog hgslit).div (hf.mul hg) (mul_ne_zero hf0 hg0)
  have heuler := (differentiableAt_const (Real.eulerMascheroniConstant : ℂ)).div
    (hf.mul hg) (mul_ne_zero hf0 hg0)
  simp_rw [barnesGamma21_eq_tsum_ratio]
  exact (((((hf.pow 2).inv (pow_ne_zero _ hf0)).mul hsum).add hquad |>.sub hlog).add
    heuler).neg
theorem differentiableAt_barnesGamma22_comp {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hfslit : f z ∈ Complex.slitPlane) (hratio : g z / f z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w => barnesGamma22 (f w) (g w)) z := by
  have hf0 := Complex.slitPlane_ne_zero hfslit
  have hg0 := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hratio)).1
  have hsum := (differentiableOn_tsum_digamma_remainder.differentiableAt
    (Complex.isOpen_slitPlane.mem_nhds hratio)).comp z (hg.div hf hf0)
  have hinv := (hf.inv hf0).add (hg.inv hg0)
  have hden := (hf.const_mul 2).mul hg
  have hden0 : (2 : ℂ) * f z * g z ≠ 0 := by simp [hf0, hg0]
  have hconstant := (differentiableAt_const
    ((Real.eulerMascheroniConstant : ℂ) - (Real.log (2 * π) : ℂ))).div
    (hf.const_mul 2) (by simp [hf0])
  have hlog := ((hf.sub hg).div hden hden0).mul ((hg.div hf hf0).clog hratio)
  simp_rw [barnesGamma22_eq_tsum_ratio]
  exact ((((((hf.inv hf0).mul hsum).add ((hinv.mul (hf.clog hfslit)).div_const 2)).sub
    hconstant).add hlog).sub (hinv.const_mul ((Real.eulerMascheroniConstant : ℂ) / 2))).neg
private lemma slitPlane_div_pos {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {a : ℝ} (ha : 0 < a) : z / a ∈ Complex.slitPlane := by
  rcases hz with h | h
  · left
    simpa using div_pos h ha
  · right
    simpa using div_ne_zero h ha.ne'
private lemma slitPlane_pos_div {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {a : ℝ} (ha : 0 < a) : (a : ℂ) / z ∈ Complex.slitPlane := by
  have hz0 := Complex.slitPlane_ne_zero hz
  rcases hz with h | h
  · left
    simpa [Complex.div_re] using div_pos (mul_pos ha h) (Complex.normSq_pos.mpr hz0)
  · right
    simpa [Complex.div_im] using div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha.ne' h))
      (Complex.normSq_pos.mpr hz0).ne'
private lemma eqOn_slitPlane_of_eq_pos {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.slitPlane)
    (hg : DifferentiableOn ℂ g Complex.slitPlane)
    (hpos : ∀ t : ℝ, 0 < t → f t = g t) : Set.EqOn f g Complex.slitPlane := by
  apply (hf.analyticOnNhd Complex.isOpen_slitPlane).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd Complex.isOpen_slitPlane)
    (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.2
    Complex.one_mem_slitPlane
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hreal : Tendsto (fun n : ℕ => (1 : ℝ) + (((n + 1 : ℕ) : ℝ))⁻¹) atTop
      (nhds 1) := by simpa using tendsto_const_nhds.add hinv
  apply mem_closure_of_tendsto (Complex.continuous_ofReal.tendsto 1 |>.comp hreal)
  filter_upwards with n
  refine ⟨hpos _ (by positivity), ?_⟩
  change ((1 + (((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) ≠ 1
  intro h
  have heq := Complex.ofReal_injective h
  have hpos : (0 : ℝ) < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
  linarith
theorem barnesGamma21_symm (omega₁ : ℝ) (omega₂ : ℂ)
    (h₁ : 0 < omega₁) (h₂ : omega₂ ∈ Complex.slitPlane) :
    barnesGamma21 omega₁ omega₂ = barnesGamma21 omega₂ omega₁ := by
  apply eqOn_slitPlane_of_eq_pos (f := barnesGamma21 omega₁)
    (g := fun z => barnesGamma21 z omega₁) ?_ ?_
    (fun t ht => barnesGamma21_symm_of_pos omega₁ t h₁ ht) h₂
  · intro z hz
    exact (differentiableAt_barnesGamma21_comp (differentiableAt_const _) differentiableAt_id
      hz (slitPlane_div_pos hz h₁)).differentiableWithinAt
  · intro z hz
    exact (differentiableAt_barnesGamma21_comp differentiableAt_id (differentiableAt_const _)
      (Complex.ofReal_mem_slitPlane.mpr h₁) (slitPlane_pos_div hz h₁)).differentiableWithinAt
theorem barnesGamma22_symm (omega₁ : ℝ) (omega₂ : ℂ)
    (h₁ : 0 < omega₁) (h₂ : omega₂ ∈ Complex.slitPlane) :
    barnesGamma22 omega₁ omega₂ = barnesGamma22 omega₂ omega₁ := by
  apply eqOn_slitPlane_of_eq_pos (f := barnesGamma22 omega₁)
    (g := fun z => barnesGamma22 z omega₁) ?_ ?_
    (fun t ht => barnesGamma22_symm_of_pos omega₁ t h₁ ht) h₂
  · intro z hz
    exact (differentiableAt_barnesGamma22_comp (differentiableAt_const _) differentiableAt_id
      (Complex.ofReal_mem_slitPlane.mpr h₁) (slitPlane_div_pos hz h₁)).differentiableWithinAt
  · intro z hz
    exact (differentiableAt_barnesGamma22_comp differentiableAt_id (differentiableAt_const _)
      hz (slitPlane_pos_div hz h₁)).differentiableWithinAt
lemma barnesGamma21_rescale (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 * barnesGamma21 a b = barnesGamma21 1 (b / a) +
      a / b * (Complex.log b - Complex.log (b / a)) := by
  rw [barnesGamma21_eq_tsum_ratio, barnesGamma21_eq_tsum_ratio]
  simp only [div_one, one_pow, inv_one, one_mul]
  simp only [div_eq_mul_inv, mul_assoc]
  generalize (∑' n : ℕ, (_ : ℂ)) = S
  field_simp
  ring
lemma barnesGamma22_rescale (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * barnesGamma22 a b = barnesGamma22 1 (b / a) -
      (1 + a / b) * Complex.log a / 2 := by
  rw [barnesGamma22_eq_tsum_ratio, barnesGamma22_eq_tsum_ratio]
  simp only [div_one, inv_one, one_mul, Complex.log_one, mul_zero, zero_div, add_zero]
  simp only [div_eq_mul_inv, mul_assoc]
  generalize (∑' n : ℕ, (_ : ℂ)) = S
  field_simp
  ring
end SIC
end
end

section
noncomputable section
open Complex Real
namespace SIC
def BarnesDoubleGammaIndex := {p : ℕ × ℕ // p ≠ (0, 0)}
private def barnesDoubleGammaIndexSwap : BarnesDoubleGammaIndex ≃ BarnesDoubleGammaIndex :=
  Equiv.subtypeEquiv (Equiv.prodComm ℕ ℕ) (by
    intro p
    simp [Prod.ext_iff, and_comm])
noncomputable local instance : DecidableEq BarnesDoubleGammaIndex := Classical.decEq _
private def barnesDoubleGammaIndexVector (p : BarnesDoubleGammaIndex) : Fin 2 → ℤ :=
  ![(p.1.2 : ℤ), (p.1.1 : ℤ)]
private lemma barnesDoubleGammaIndexVector_injective :
    Function.Injective barnesDoubleGammaIndexVector := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · have h := congrFun hpq 1
    change (p.1.1 : ℤ) = q.1.1 at h
    exact_mod_cast h
  · have h := congrFun hpq 0
    change (p.1.2 : ℤ) = q.1.2 at h
    exact_mod_cast h
def barnesDoubleGammaLatticePoint (omega₁ omega₂ : ℂ)
    (p : BarnesDoubleGammaIndex) : ℂ :=
  (p.1.1 : ℂ) * omega₁ + (p.1.2 : ℂ) * omega₂
private lemma barnesDoubleGammaLatticePoint_slit_bounds (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) (p : BarnesDoubleGammaIndex) :
    1 ≤ digammaRayConstant tau * ‖barnesDoubleGammaLatticePoint 1 tau p‖ ∧
    ‖barnesDoubleGammaLatticePoint 1 I p‖ ≤
      digammaRayConstant tau * ‖barnesDoubleGammaLatticePoint 1 tau p‖ := by
  have h := nat_add_le_digammaRayConstant_mul_norm tau htau p.1.2 p.1.1
  simp only [Nat.cast_add] at h
  have hp : 1 ≤ p.1.2 + p.1.1 := by
    have hp : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 := by
      by_contra! h
      exact p.2 (Prod.ext h.1 h.2)
    omega
  have hnorm : ‖barnesDoubleGammaLatticePoint 1 I p‖ ≤
      (p.1.2 : ℝ) + p.1.1 := by
    simpa [barnesDoubleGammaLatticePoint, add_comm] using
      norm_add_le ((p.1.1 : ℂ) * 1) ((p.1.2 : ℂ) * I)
  simpa only [barnesDoubleGammaLatticePoint, mul_one, add_comm] using
    And.intro ((by exact_mod_cast hp : (1 : ℝ) ≤ (p.1.2 : ℝ) + p.1.1).trans h)
      (hnorm.trans h)
lemma barnesDoubleGammaLatticePoint_one_ne_zero (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) (p : BarnesDoubleGammaIndex) :
    barnesDoubleGammaLatticePoint 1 tau p ≠ 0 := by
  intro hzero
  have h := (barnesDoubleGammaLatticePoint_slit_bounds tau htau p).1
  norm_num [hzero] at h
lemma barnesDoubleGammaLatticePoint_one_injective (tau : ℂ) (htau : 0 < tau.im) :
    Function.Injective (barnesDoubleGammaLatticePoint 1 tau) := by
  intro p q hpq
  apply Subtype.ext
  have him := congrArg Complex.im hpq
  simp only [barnesDoubleGammaLatticePoint, Complex.add_im, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, mul_zero,
    zero_mul, add_zero] at him
  have hnR : (p.1.2 : ℝ) = q.1.2 :=
    mul_right_cancel₀ htau.ne' (by simpa only [zero_add] using him)
  have hn : p.1.2 = q.1.2 := by exact_mod_cast hnR
  have hre : (p.1.1 : ℝ) = q.1.1 := by
    simpa [barnesDoubleGammaLatticePoint, hn] using congrArg Complex.re hpq
  have hm : p.1.1 = q.1.1 := by exact_mod_cast hre
  exact Prod.ext hm hn
lemma barnesDoubleGammaLatticePoint_one_ofReal_injective (τ : ℝ)
    (hirr : Irrational τ) :
    Function.Injective (barnesDoubleGammaLatticePoint 1 (τ : ℂ)) := by
  intro p q hpq
  apply Subtype.ext
  have hcoords : (p.1.1 : ℤ) = q.1.1 ∧ (p.1.2 : ℤ) = q.1.2 :=
    (intCast_add_intCast_mul_eq_iff_of_irrational τ hirr
      (p.1.1 : ℤ) (p.1.2 : ℤ) (q.1.1 : ℤ) (q.1.2 : ℤ)).mp (by
        simpa [barnesDoubleGammaLatticePoint] using hpq)
  exact Prod.ext (by exact_mod_cast hcoords.1) (by exact_mod_cast hcoords.2)
lemma summable_barnesDoubleGammaLatticePoint_inv_cube (tau : ℂ)
    (htau : 0 < tau.im) :
    Summable (fun p : BarnesDoubleGammaIndex =>
      ‖(barnesDoubleGammaLatticePoint 1 tau p)⁻¹‖ ^ 3) := by
  let tauH : UpperHalfPlane := ⟨tau, htau⟩
  have h := (EisensteinSeries.summable_norm_eisSummand
    (k := (3 : ℤ)) (by norm_num) tauH).comp_injective
      barnesDoubleGammaIndexVector_injective
  simpa [Function.comp_def, EisensteinSeries.eisSummand, barnesDoubleGammaIndexVector,
    tauH, barnesDoubleGammaLatticePoint, zpow_neg, norm_inv, norm_pow, add_comm,
    mul_comm] using h
noncomputable def barnesGenusTwoFactor (w : ℂ) : ℂ :=
  (1 + w) * Complex.exp (-w + w ^ 2 / 2)
noncomputable def barnesDoubleGammaInvFactor (z omega₁ omega₂ : ℂ)
    (p : BarnesDoubleGammaIndex) : ℂ :=
  let a := barnesDoubleGammaLatticePoint omega₁ omega₂ p
  (1 + z / a) * Complex.exp (-z / a + z ^ 2 / (2 * a ^ 2))
lemma barnesDoubleGammaInvFactor_eq_genusTwoFactor (z omega₁ omega₂ : ℂ)
    (p : BarnesDoubleGammaIndex) :
    barnesDoubleGammaInvFactor z omega₁ omega₂ p =
      barnesGenusTwoFactor (z / barnesDoubleGammaLatticePoint omega₁ omega₂ p) := by
  simp only [barnesDoubleGammaInvFactor, barnesGenusTwoFactor, neg_div]
  congr 3
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring
lemma norm_barnesGenusTwoFactor_sub_one_le (w : ℂ) :
    ‖barnesGenusTwoFactor w - 1‖ ≤
      2 * (1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) * ‖w‖ ^ 3 := by
  let x : ℂ := -w + w ^ 2 / 2
  let R : ℂ := Complex.exp x - (1 + x + x ^ 2 / 2)
  have hR : ‖R‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
    simpa [R, Finset.sum_range_succ, Nat.factorial] using
      Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
  have hx : ‖x‖ ≤ ‖w‖ * (1 + ‖w‖) := by
    calc
      ‖x‖ ≤ ‖-w‖ + ‖w ^ 2 / 2‖ := norm_add_le _ _
      _ = ‖w‖ + ‖w‖ ^ 2 / 2 := by
        rw [norm_neg, norm_div, norm_pow]
        norm_num
      _ ≤ ‖w‖ * (1 + ‖w‖) := by nlinarith [norm_nonneg w]
  have hx' : ‖x‖ ≤ (1 + ‖w‖) ^ 2 := by
    calc
      ‖x‖ ≤ ‖w‖ * (1 + ‖w‖) := hx
      _ ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have hR' : ‖R‖ ≤
      ‖w‖ ^ 3 * (1 + ‖w‖) ^ 3 * Real.exp ((1 + ‖w‖) ^ 2) := by
    calc
      ‖R‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := hR
      _ ≤ (‖w‖ * (1 + ‖w‖)) ^ 3 * Real.exp ((1 + ‖w‖) ^ 2) := by
        gcongr
      _ = ‖w‖ ^ 3 * (1 + ‖w‖) ^ 3 * Real.exp ((1 + ‖w‖) ^ 2) := by
        rw [mul_pow]
  have hmain : ‖(1 + w) * R‖ ≤
      (1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) * ‖w‖ ^ 3 := by
    calc
      ‖(1 + w) * R‖ = ‖1 + w‖ * ‖R‖ := norm_mul _ _
      _ ≤ (1 + ‖w‖) *
          (‖w‖ ^ 3 * (1 + ‖w‖) ^ 3 * Real.exp ((1 + ‖w‖) ^ 2)) := by
        gcongr
        simpa using norm_add_le (1 : ℂ) w
      _ = (1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) * ‖w‖ ^ 3 := by ring
  have hpoly :
      ‖w ^ 3 / 2 - 3 * w ^ 4 / 8 + w ^ 5 / 8‖ ≤
        (1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) * ‖w‖ ^ 3 := by
    calc
      ‖w ^ 3 / 2 - 3 * w ^ 4 / 8 + w ^ 5 / 8‖ ≤
          ‖w ^ 3 / 2‖ + ‖3 * w ^ 4 / 8‖ + ‖w ^ 5 / 8‖ := by
        calc
          _ ≤ ‖w ^ 3 / 2 - 3 * w ^ 4 / 8‖ + ‖w ^ 5 / 8‖ := norm_add_le _ _
          _ ≤ (‖w ^ 3 / 2‖ + ‖3 * w ^ 4 / 8‖) + ‖w ^ 5 / 8‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖w‖ ^ 3 * (1 / 2 + 3 * ‖w‖ / 8 + ‖w‖ ^ 2 / 8) := by
        simp only [norm_div, norm_pow, norm_mul]
        norm_num
        ring
      _ ≤ ‖w‖ ^ 3 * (1 + ‖w‖) ^ 2 := by
        gcongr
        nlinarith [norm_nonneg w]
      _ ≤ ‖w‖ ^ 3 *
          ((1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2)) := by
        gcongr
        have he : 1 ≤ Real.exp ((1 + ‖w‖) ^ 2) :=
          Real.one_le_exp (sq_nonneg (1 + ‖w‖))
        have hbase : 1 ≤ 1 + ‖w‖ := by nlinarith [norm_nonneg w]
        calc
          (1 + ‖w‖) ^ 2 ≤ (1 + ‖w‖) ^ 4 := by
            nlinarith [sq_nonneg ((1 + ‖w‖) ^ 2 - 1)]
          _ ≤ (1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) := by
            exact le_mul_of_one_le_right (by positivity) he
      _ = (1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) * ‖w‖ ^ 3 := by ring
  have hdecomp :
      barnesGenusTwoFactor w - 1 =
        (1 + w) * R + (w ^ 3 / 2 - 3 * w ^ 4 / 8 + w ^ 5 / 8) := by
    dsimp [barnesGenusTwoFactor, R, x]
    ring
  rw [hdecomp]
  calc
    ‖(1 + w) * R + (w ^ 3 / 2 - 3 * w ^ 4 / 8 + w ^ 5 / 8)‖ ≤
        ‖(1 + w) * R‖ + ‖w ^ 3 / 2 - 3 * w ^ 4 / 8 + w ^ 5 / 8‖ := norm_add_le _ _
    _ ≤ 2 * ((1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) * ‖w‖ ^ 3) := by
      linarith
    _ = 2 * (1 + ‖w‖) ^ 4 * Real.exp ((1 + ‖w‖) ^ 2) * ‖w‖ ^ 3 := by ring
lemma barnesDoubleGammaInvFactor_eq_zero_iff (z omega₁ omega₂ : ℂ)
    (p : BarnesDoubleGammaIndex)
    (ha : barnesDoubleGammaLatticePoint omega₁ omega₂ p ≠ 0) :
    barnesDoubleGammaInvFactor z omega₁ omega₂ p = 0 ↔
      z = -barnesDoubleGammaLatticePoint omega₁ omega₂ p := by
  let a := barnesDoubleGammaLatticePoint omega₁ omega₂ p
  change (1 + z / a) * Complex.exp (-z / a + z ^ 2 / (2 * a ^ 2)) = 0 ↔ z = -a
  constructor
  · intro h
    have hfirst : 1 + z / a = 0 :=
      (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
    have hzdiv : z / a = -1 := by linear_combination hfirst
    rw [div_eq_iff ha] at hzdiv
    simpa using hzdiv
  · rintro rfl
    have hdiv : -a / a = -1 := by rw [neg_div, div_self ha]
    rw [hdiv]
    simp
@[simp]
lemma barnesDoubleGammaInvFactor_zero (omega₁ omega₂ : ℂ)
    (p : BarnesDoubleGammaIndex) :
    barnesDoubleGammaInvFactor 0 omega₁ omega₂ p = 1 := by
  simp [barnesDoubleGammaInvFactor]
lemma deriv_barnesDoubleGammaInvFactor_neg_ne_zero (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) (p : BarnesDoubleGammaIndex) :
    deriv (fun z => barnesDoubleGammaInvFactor z 1 tau p)
        (-barnesDoubleGammaLatticePoint 1 tau p) ≠ 0 := by
  let a := barnesDoubleGammaLatticePoint 1 tau p
  have ha : a ≠ 0 := barnesDoubleGammaLatticePoint_one_ne_zero tau htau p
  have hd : HasDerivAt (fun z => barnesDoubleGammaInvFactor z 1 tau p)
      (a⁻¹ * Complex.exp (3 / 2)) (-a) := by
    unfold barnesDoubleGammaInvFactor
    apply (((hasDerivAt_const (-a) 1).add ((hasDerivAt_id (-a)).div_const a)).mul
      (((((hasDerivAt_id (-a)).neg.div_const a).add
        (((hasDerivAt_id (-a)).pow 2).div_const (2 * a ^ 2))).cexp))).congr_deriv
    dsimp only [id_eq, Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    field_simp
    norm_num
    ring
  rw [hd.deriv]
  exact mul_ne_zero (inv_ne_zero ha) (Complex.exp_ne_zero _)
private lemma barnesDoubleGammaLatticePoint_slit_inv_bounds (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) (p : BarnesDoubleGammaIndex) :
      ‖(barnesDoubleGammaLatticePoint 1 tau p)⁻¹‖ ≤ digammaRayConstant tau ∧
      ‖(barnesDoubleGammaLatticePoint 1 tau p)⁻¹‖ ≤
        digammaRayConstant tau * ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖ := by
  obtain ⟨h1, h2⟩ := barnesDoubleGammaLatticePoint_slit_bounds tau htau p
  have ha : 0 < ‖barnesDoubleGammaLatticePoint 1 tau p‖ := norm_pos_iff.mpr
    (barnesDoubleGammaLatticePoint_one_ne_zero tau htau p)
  have hi : 0 < ‖barnesDoubleGammaLatticePoint 1 I p‖ := norm_pos_iff.mpr
    (barnesDoubleGammaLatticePoint_one_ne_zero I (Or.inr (by simp)) p)
  simp only [norm_inv]
  constructor
  · exact (inv_le_iff_one_le_mul₀ ha).2 h1
  · rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha hi]
    simpa using h2
lemma norm_barnesDoubleGammaInvFactor_sub_one_le
    {z tau : ℂ} (htau : tau ∈ Complex.slitPlane) {B : ℝ}
    (hB : ‖z‖ * digammaRayConstant tau ≤ B) (p : BarnesDoubleGammaIndex) :
    ‖barnesDoubleGammaInvFactor z 1 tau p - 1‖ ≤
      (2 * (1 + B) ^ 4 * Real.exp ((1 + B) ^ 2) * B ^ 3) *
        ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖ ^ 3 := by
  let a := barnesDoubleGammaLatticePoint 1 tau p
  have hb := barnesDoubleGammaLatticePoint_slit_inv_bounds tau htau p
  have hw : ‖z / a‖ ≤ B := by
    rw [div_eq_mul_inv, norm_mul]
    exact (mul_le_mul_of_nonneg_left hb.1 (norm_nonneg z)).trans hB
  have hw' : ‖z / a‖ ≤ B * ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖ := by
    calc
      _ = ‖z‖ * ‖a⁻¹‖ := by rw [div_eq_mul_inv, norm_mul]
      _ ≤ ‖z‖ * (digammaRayConstant tau *
          ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖) :=
        mul_le_mul_of_nonneg_left hb.2 (norm_nonneg z)
      _ ≤ B * ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  rw [barnesDoubleGammaInvFactor_eq_genusTwoFactor]
  calc
    _ ≤ 2 * (1 + ‖z / a‖) ^ 4 * Real.exp ((1 + ‖z / a‖) ^ 2) * ‖z / a‖ ^ 3 :=
      norm_barnesGenusTwoFactor_sub_one_le _
    _ ≤ 2 * (1 + B) ^ 4 * Real.exp ((1 + B) ^ 2) *
        (B * ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖) ^ 3 := by
      gcongr
    _ = _ := by ring
lemma summable_norm_barnesDoubleGammaInvFactor_sub_one (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    Summable (fun p : BarnesDoubleGammaIndex =>
      ‖barnesDoubleGammaInvFactor z 1 tau p - 1‖) := by
  let B := ‖z‖ * digammaRayConstant tau
  have hs := (summable_barnesDoubleGammaLatticePoint_inv_cube I
    (by simp)).mul_left (2 * (1 + B) ^ 4 * Real.exp ((1 + B) ^ 2) * B ^ 3)
  exact hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_barnesDoubleGammaInvFactor_sub_one_le htau le_rfl p)
private lemma summable_norm_invFactor_complement_sub_one
    (p : BarnesDoubleGammaIndex) (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    Summable (fun q : BarnesDoubleGammaIndex =>
      ‖(if q = p then (1 : ℂ) else barnesDoubleGammaInvFactor z 1 tau q) - 1‖) := by
  apply (summable_norm_barnesDoubleGammaInvFactor_sub_one z tau
    htau).of_nonneg_of_le
  · exact fun _ => norm_nonneg _
  · intro q
    by_cases hq : q = p <;> simp [hq]
private lemma hasProdLocallyUniformly_invFactor_restricted
    (P : BarnesDoubleGammaIndex → Prop) [DecidablePred P] (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    HasProdLocallyUniformly
      (fun p : BarnesDoubleGammaIndex => fun z : ℂ =>
        if P p then barnesDoubleGammaInvFactor z 1 tau p else 1)
      (fun z => ∏' p : BarnesDoubleGammaIndex,
        if P p then barnesDoubleGammaInvFactor z 1 tau p else 1) := by
  apply hasProdLocallyUniformly_of_forall_compact
  intro K hK
  obtain ⟨B, _, hB⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  let C := B * digammaRayConstant tau
  let u : BarnesDoubleGammaIndex → ℝ := fun p =>
    (2 * (1 + C) ^ 4 * Real.exp ((1 + C) ^ 2) * C ^ 3) *
      ‖(barnesDoubleGammaLatticePoint 1 I p)⁻¹‖ ^ 3
  have hu : Summable u :=
    (summable_barnesDoubleGammaLatticePoint_inv_cube I (by simp)).mul_left _
  have hmajor : ∀ p : BarnesDoubleGammaIndex, ∀ z ∈ K,
      ‖(if P p then barnesDoubleGammaInvFactor z 1 tau p else (1 : ℂ)) - 1‖ ≤ u p := by
    intro p z hz
    have hnorm : ‖z‖ ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hB hz
    have hbound := norm_barnesDoubleGammaInvFactor_sub_one_le htau
      (show ‖z‖ * digammaRayConstant tau ≤ C from
        mul_le_mul_of_nonneg_right hnorm (digammaRayConstant_pos tau htau).le) p
    by_cases hp : P p
    · simpa only [ite_eq_left hp] using hbound
    · simpa only [ite_eq_right hp, sub_self, norm_zero] using (norm_nonneg _).trans hbound
  simpa [add_comm] using
    hu.hasProdUniformlyOn_one_add hK (Filter.Eventually.of_forall hmajor)
      (fun p => by
        apply Continuous.continuousOn
        by_cases hp : P p
        · simp only [ite_eq_left hp]
          unfold barnesDoubleGammaInvFactor
          fun_prop
        · simp only [ite_eq_right hp]; fun_prop)
lemma hasProdLocallyUniformly_barnesDoubleGammaInvFactor (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    HasProdLocallyUniformly
      (fun p : BarnesDoubleGammaIndex => fun z : ℂ =>
        barnesDoubleGammaInvFactor z 1 tau p)
      (fun z => ∏' p : BarnesDoubleGammaIndex,
        barnesDoubleGammaInvFactor z 1 tau p) := by
  simpa only [ite_true] using
    hasProdLocallyUniformly_invFactor_restricted (fun _ => True) tau htau
private lemma hasProdLocallyUniformly_invFactor_complement
    (p : BarnesDoubleGammaIndex) (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    HasProdLocallyUniformly
      (fun q : BarnesDoubleGammaIndex => fun z : ℂ =>
        if q = p then 1 else barnesDoubleGammaInvFactor z 1 tau q)
      (fun z => ∏' q : BarnesDoubleGammaIndex,
        if q = p then 1 else barnesDoubleGammaInvFactor z 1 tau q) := by
  simpa only [ite_not] using
    hasProdLocallyUniformly_invFactor_restricted (fun q => q ≠ p) tau htau
private lemma differentiable_invFactor_restricted_tprod
    (P : BarnesDoubleGammaIndex → Prop) [DecidablePred P] (tau : ℂ)
    (hprod : HasProdLocallyUniformly
      (fun p : BarnesDoubleGammaIndex => fun z : ℂ =>
        if P p then barnesDoubleGammaInvFactor z 1 tau p else 1)
      (fun z => ∏' p : BarnesDoubleGammaIndex,
        if P p then barnesDoubleGammaInvFactor z 1 tau p else 1)) :
    Differentiable ℂ (fun z => ∏' p : BarnesDoubleGammaIndex,
      if P p then barnesDoubleGammaInvFactor z 1 tau p else 1) := by
  rw [← differentiableOn_univ]
  apply hprod.tendstoLocallyUniformlyOn.differentiableOn
  · exact Filter.Eventually.of_forall fun s => by
      apply Differentiable.differentiableOn
      simpa [Finset.prod_fn] using Differentiable.finsetProd (u := s) (fun p hp => by
        by_cases hP : P p
        · simp only [ite_eq_left hP]
          unfold barnesDoubleGammaInvFactor
          fun_prop
        · simp only [ite_eq_right hP]
          fun_prop)
  · exact isOpen_univ
lemma differentiable_barnesDoubleGammaInvFactor_tprod (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    Differentiable ℂ (fun z => ∏' p : BarnesDoubleGammaIndex,
      barnesDoubleGammaInvFactor z 1 tau p) := by
  simpa only [ite_true] using
    differentiable_invFactor_restricted_tprod (fun _ => True) tau
      (by simpa only [ite_true] using
        hasProdLocallyUniformly_barnesDoubleGammaInvFactor tau htau)
private lemma differentiable_invFactor_complement_tprod
    (p : BarnesDoubleGammaIndex) (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    Differentiable ℂ (fun z => ∏' q : BarnesDoubleGammaIndex,
      if q = p then 1 else barnesDoubleGammaInvFactor z 1 tau q) := by
  simpa only [ite_not] using
    differentiable_invFactor_restricted_tprod (fun q => q ≠ p) tau
      (by simpa only [ite_not] using
        hasProdLocallyUniformly_invFactor_complement p tau htau)
private lemma invFactor_tprod_eq_factor_mul_complement
    (p : BarnesDoubleGammaIndex) (z tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    (∏' q : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor z 1 tau q) =
      barnesDoubleGammaInvFactor z 1 tau p *
        ∏' q : BarnesDoubleGammaIndex,
          if q = p then 1 else barnesDoubleGammaInvFactor z 1 tau q := by
  have hs := summable_norm_invFactor_complement_sub_one p z tau htau
  have hm : Multipliable (fun q : BarnesDoubleGammaIndex =>
      if q = p then (1 : ℂ) else barnesDoubleGammaInvFactor z 1 tau q) := by
    simpa [add_comm] using multipliable_one_add_of_summable hs
  have hm' : Multipliable (Function.update
      (fun q : BarnesDoubleGammaIndex => barnesDoubleGammaInvFactor z 1 tau q) p 1) := by
    apply hm.congr
    intro q
    by_cases hq : q = p
    · subst q
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne hq, ite_eq_right hq]
  exact Multipliable.tprod_eq_mul_tprod_ite' p hm'
private lemma invFactor_complement_tprod_neg_ne_zero
    (p : BarnesDoubleGammaIndex) (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (hinj : Function.Injective (barnesDoubleGammaLatticePoint 1 tau)) :
    (∏' q : BarnesDoubleGammaIndex,
      if q = p then 1 else
        barnesDoubleGammaInvFactor (-barnesDoubleGammaLatticePoint 1 tau p) 1 tau q) ≠ 0 := by
  simpa [add_comm] using
    tprod_one_add_ne_zero_of_summable
      (f := fun q : BarnesDoubleGammaIndex =>
        (if q = p then 1 else
          barnesDoubleGammaInvFactor (-barnesDoubleGammaLatticePoint 1 tau p) 1 tau q) - 1)
      (fun q => by
        by_cases hq : q = p
        · simp only [ite_eq_left hq]
          norm_num
        · simp only [ite_eq_right hq]
          intro hzero
          have hzero' : barnesDoubleGammaInvFactor
              (-barnesDoubleGammaLatticePoint 1 tau p) 1 tau q = 0 := by
            simpa [add_comm] using hzero
          have heq := (barnesDoubleGammaInvFactor_eq_zero_iff _ 1 tau q
            (barnesDoubleGammaLatticePoint_one_ne_zero tau htau q)).mp hzero'
          exact hq ((hinj (neg_inj.mp heq)).symm))
      (summable_norm_invFactor_complement_sub_one p
        (-barnesDoubleGammaLatticePoint 1 tau p) tau htau)
lemma deriv_barnesDoubleGammaInvFactor_tprod_neg_ne_zero
    (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (hinj : Function.Injective (barnesDoubleGammaLatticePoint 1 tau))
    (p : BarnesDoubleGammaIndex) :
    deriv (fun z => ∏' q : BarnesDoubleGammaIndex,
      barnesDoubleGammaInvFactor z 1 tau q)
        (-barnesDoubleGammaLatticePoint 1 tau p) ≠ 0 := by
  have hfun : (fun z => ∏' q : BarnesDoubleGammaIndex,
      barnesDoubleGammaInvFactor z 1 tau q) =
      (fun z => barnesDoubleGammaInvFactor z 1 tau p *
        ∏' q : BarnesDoubleGammaIndex,
          if q = p then 1 else barnesDoubleGammaInvFactor z 1 tau q) := by
    funext z
    exact invFactor_tprod_eq_factor_mul_complement p z tau htau
  rw [hfun]
  rw [deriv_fun_mul]
  · rw [(barnesDoubleGammaInvFactor_eq_zero_iff _ 1 tau p
      (barnesDoubleGammaLatticePoint_one_ne_zero tau htau p)).mpr rfl]
    simp only [zero_mul, add_zero]
    exact mul_ne_zero
      (deriv_barnesDoubleGammaInvFactor_neg_ne_zero tau htau p)
      (invFactor_complement_tprod_neg_ne_zero p tau htau hinj)
  · unfold barnesDoubleGammaInvFactor
    fun_prop
  · exact (differentiable_invFactor_complement_tprod p tau htau)
      (-barnesDoubleGammaLatticePoint 1 tau p)
lemma barnesDoubleGammaInvFactor_tprod_ne_zero_iff (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    (∏' p : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor z 1 tau p) ≠ 0 ↔
      ∀ p : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor z 1 tau p ≠ 0 := by
  constructor
  · intro hproduct p hfactor
    exact hproduct (tprod_of_exists_eq_zero ⟨p, hfactor⟩)
  · intro hfactors
    simpa [add_comm] using
      tprod_one_add_ne_zero_of_summable
        (f := fun p : BarnesDoubleGammaIndex => barnesDoubleGammaInvFactor z 1 tau p - 1)
        (fun p => by simpa [add_comm] using hfactors p)
        (summable_norm_barnesDoubleGammaInvFactor_sub_one z tau htau)
lemma barnesDoubleGammaInvFactor_tprod_eq_zero_iff (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    (∏' p : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor z 1 tau p) = 0 ↔
      ∃ p : BarnesDoubleGammaIndex, z = -barnesDoubleGammaLatticePoint 1 tau p := by
  constructor
  · intro hzero
    have hfactor : ¬ ∀ p : BarnesDoubleGammaIndex,
        barnesDoubleGammaInvFactor z 1 tau p ≠ 0 := by
      intro h
      exact
        (barnesDoubleGammaInvFactor_tprod_ne_zero_iff z tau htau).2 h hzero
    push Not at hfactor
    obtain ⟨p, hp⟩ := hfactor
    exact ⟨p, (barnesDoubleGammaInvFactor_eq_zero_iff z 1 tau p
      (barnesDoubleGammaLatticePoint_one_ne_zero tau htau p)).mp hp⟩
  · rintro ⟨p, hp⟩
    exact tprod_of_exists_eq_zero ⟨p,
      (barnesDoubleGammaInvFactor_eq_zero_iff z 1 tau p
        (barnesDoubleGammaLatticePoint_one_ne_zero tau htau p)).mpr hp⟩
noncomputable def barnesDoubleGammaInv (z omega₁ omega₂ : ℂ) : ℂ :=
  z * Complex.exp
      (barnesGamma22 omega₁ omega₂ * z +
        z ^ 2 / 2 * barnesGamma21 omega₁ omega₂) *
    ∏' p : BarnesDoubleGammaIndex, barnesDoubleGammaInvFactor z omega₁ omega₂ p
lemma barnesDoubleGammaInvFactor_rescale (z a b : ℂ) (ha : a ≠ 0)
    (p : BarnesDoubleGammaIndex) :
    barnesDoubleGammaInvFactor z a b p =
      barnesDoubleGammaInvFactor (z / a) 1 (b / a) p := by
  simp only [barnesDoubleGammaInvFactor_eq_genusTwoFactor]
  congr 1
  simp only [barnesDoubleGammaLatticePoint, mul_one]
  rw [show (p.1.1 : ℂ) + p.1.2 * (b / a) =
    ((p.1.1 : ℂ) * a + p.1.2 * b) / a by field_simp]
  exact (div_div_div_cancel_right₀ ha _ _).symm
private lemma barnesDoubleGamma_rescale_exponent (z a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    barnesGamma22 a b * z + z ^ 2 / 2 * barnesGamma21 a b =
      (z ^ 2 / (2 * a * b) * (Complex.log b - Complex.log (b / a)) -
        z * (a⁻¹ + b⁻¹) * Complex.log a / 2) +
      (barnesGamma22 1 (b / a) * (z / a) +
        (z / a) ^ 2 / 2 * barnesGamma21 1 (b / a)) := by
  have h21 := barnesGamma21_rescale a b ha hb
  have h22 := barnesGamma22_rescale a b ha hb
  have h21' : barnesGamma21 a b =
      (barnesGamma21 1 (b / a) + a / b * (Complex.log b - Complex.log (b / a))) / a ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 ha)).2 (by simpa only [mul_comm] using h21)
  have h22' : barnesGamma22 a b =
      (barnesGamma22 1 (b / a) - (1 + a / b) * Complex.log a / 2) / a :=
    (eq_div_iff ha).2 (by simpa only [mul_comm] using h22)
  rw [h21', h22']
  field_simp
  ring
lemma barnesDoubleGammaInv_rescale (z a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    barnesDoubleGammaInv z a b = a *
      Complex.exp (z ^ 2 / (2 * a * b) * (Complex.log b - Complex.log (b / a)) -
        z * (a⁻¹ + b⁻¹) * Complex.log a / 2) *
      barnesDoubleGammaInv (z / a) 1 (b / a) := by
  unfold barnesDoubleGammaInv
  simp_rw [barnesDoubleGammaInvFactor_rescale z a b ha]
  rw [barnesDoubleGamma_rescale_exponent z a b ha hb, Complex.exp_add]
  field_simp
set_option maxHeartbeats 1000000 in
theorem barnesDoubleGammaInv_symm (z : ℂ) (omega₁ : ℝ) (omega₂ : ℂ)
    (h₁ : 0 < omega₁) (h₂ : omega₂ ∈ Complex.slitPlane) :
    barnesDoubleGammaInv z omega₁ omega₂ = barnesDoubleGammaInv z omega₂ omega₁ := by
  unfold barnesDoubleGammaInv
  rw [barnesGamma21_symm omega₁ omega₂ h₁ h₂, barnesGamma22_symm omega₁ omega₂ h₁ h₂]
  apply congrArg (fun w : ℂ => z * Complex.exp
    (barnesGamma22 omega₂ omega₁ * z + z ^ 2 / 2 * barnesGamma21 omega₂ omega₁) * w)
  calc
    _ = ∏' p, barnesDoubleGammaInvFactor z omega₂ omega₁ (barnesDoubleGammaIndexSwap p) := by
      apply tprod_congr
      intro p
      rw [barnesDoubleGammaInvFactor_eq_genusTwoFactor,
        barnesDoubleGammaInvFactor_eq_genusTwoFactor]
      change barnesGenusTwoFactor (z / ((p.1.1 : ℂ) * omega₁ + p.1.2 * omega₂)) =
        barnesGenusTwoFactor (z / ((p.1.2 : ℂ) * omega₂ + p.1.1 * omega₁))
      rw [add_comm]
    _ = _ := barnesDoubleGammaIndexSwap.tprod_eq (barnesDoubleGammaInvFactor z omega₂ omega₁)
theorem differentiable_barnesDoubleGammaInv (τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) :
    Differentiable ℂ (fun z => barnesDoubleGammaInv z 1 τ) := by
  unfold barnesDoubleGammaInv
  apply Differentiable.mul
  · fun_prop
  · exact differentiable_barnesDoubleGammaInvFactor_tprod τ hτ
@[simp]
lemma barnesDoubleGammaInv_zero (omega₁ omega₂ : ℂ) :
    barnesDoubleGammaInv 0 omega₁ omega₂ = 0 := by
  simp [barnesDoubleGammaInv]
lemma deriv_barnesDoubleGammaInv_zero (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    deriv (fun z => barnesDoubleGammaInv z 1 tau) 0 = 1 := by
  unfold barnesDoubleGammaInv
  rw [deriv_fun_mul]
  · simp only [barnesDoubleGammaInvFactor_zero, tprod_one, mul_one, zero_mul, add_zero]
    rw [deriv_fun_mul]
    · simp
    · fun_prop
    · fun_prop
  · fun_prop
  · exact (differentiable_barnesDoubleGammaInvFactor_tprod tau htau) 0
lemma deriv_barnesDoubleGammaInv_neg_ne_zero (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane)
    (hinj : Function.Injective (barnesDoubleGammaLatticePoint 1 tau))
    (p : BarnesDoubleGammaIndex) :
    deriv (fun z => barnesDoubleGammaInv z 1 tau)
        (-barnesDoubleGammaLatticePoint 1 tau p) ≠ 0 := by
  unfold barnesDoubleGammaInv
  rw [deriv_fun_mul]
  · rw [(barnesDoubleGammaInvFactor_tprod_eq_zero_iff _ tau htau).mpr
      ⟨p, rfl⟩]
    simp only [mul_zero, zero_add]
    exact mul_ne_zero
      (mul_ne_zero
        (neg_ne_zero.mpr
          (barnesDoubleGammaLatticePoint_one_ne_zero tau htau p))
        (Complex.exp_ne_zero _))
      (deriv_barnesDoubleGammaInvFactor_tprod_neg_ne_zero tau
        htau hinj p)
  · fun_prop
  · exact (differentiable_barnesDoubleGammaInvFactor_tprod tau htau)
      (-barnesDoubleGammaLatticePoint 1 tau p)
lemma barnesDoubleGammaInv_eq_zero_iff (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) :
    barnesDoubleGammaInv z 1 tau = 0 ↔
      z = 0 ∨ ∃ p : BarnesDoubleGammaIndex,
        z = -barnesDoubleGammaLatticePoint 1 tau p := by
  unfold barnesDoubleGammaInv
  simp only [mul_eq_zero, Complex.exp_ne_zero, or_false,
    barnesDoubleGammaInvFactor_tprod_eq_zero_iff z tau htau]
lemma barnesDoubleGammaInv_eq_zero_of_eq_zero_sub_one (w τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hw : barnesDoubleGammaInv w 1 τ = 0) :
    barnesDoubleGammaInv (w - 1) 1 τ = 0 := by
  rcases (barnesDoubleGammaInv_eq_zero_iff w τ hτ).mp hw with
    rfl | ⟨⟨⟨m, n⟩, hp⟩, rfl⟩
  · exact (barnesDoubleGammaInv_eq_zero_iff _ τ hτ).2
      (Or.inr ⟨⟨(1, 0), by simp⟩, by simp [barnesDoubleGammaLatticePoint]⟩)
  · exact (barnesDoubleGammaInv_eq_zero_iff _ τ hτ).2
      (Or.inr ⟨⟨(m + 1, n), by simp⟩, by simp [barnesDoubleGammaLatticePoint]; ring⟩)
lemma barnesDoubleGammaInv_eq_zero_of_eq_zero_sub_period (w τ : ℂ)
    (hτ : τ ∈ Complex.slitPlane) (hw : barnesDoubleGammaInv w 1 τ = 0) :
    barnesDoubleGammaInv (w - τ) 1 τ = 0 := by
  rcases (barnesDoubleGammaInv_eq_zero_iff w τ hτ).mp hw with
    rfl | ⟨⟨⟨m, n⟩, hp⟩, rfl⟩
  · exact (barnesDoubleGammaInv_eq_zero_iff _ τ hτ).2
      (Or.inr ⟨⟨(0, 1), by simp⟩, by simp [barnesDoubleGammaLatticePoint]⟩)
  · exact (barnesDoubleGammaInv_eq_zero_iff _ τ hτ).2
      (Or.inr ⟨⟨(m, n + 1), by simp⟩, by simp [barnesDoubleGammaLatticePoint]; ring⟩)
lemma barnesDoubleGammaInv_ne_zero_of_re_pos (z tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) (htauRe : 0 ≤ tau.re) (hz : 0 < z.re) :
    barnesDoubleGammaInv z 1 tau ≠ 0 := by
  intro hzero
  rcases (barnesDoubleGammaInv_eq_zero_iff z tau htau).mp hzero with
      hzero | ⟨p, hp⟩
  · rw [hzero] at hz
    exact (lt_irrefl 0) hz
  · have hre : z.re = -((p.1.1 : ℝ) + (p.1.2 : ℝ) * tau.re) := by
      simpa [barnesDoubleGammaLatticePoint] using congrArg Complex.re hp
    have hm : 0 ≤ (p.1.1 : ℝ) := by positivity
    have hn : 0 ≤ (p.1.2 : ℝ) := by positivity
    nlinarith
theorem deriv_barnesDoubleGammaInv_ne_zero_of_irrational (z : ℂ) (τ : ℝ)
    (hτ : 0 < τ) (hirr : Irrational τ) (hz : barnesDoubleGammaInv z 1 τ = 0) :
    deriv (fun w => barnesDoubleGammaInv w 1 τ) z ≠ 0 := by
  have hslit : (τ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hτ
  rcases (barnesDoubleGammaInv_eq_zero_iff z τ hslit).mp hz with
    rfl | ⟨p, rfl⟩
  · rw [deriv_barnesDoubleGammaInv_zero τ hslit]
    exact one_ne_zero
  · exact deriv_barnesDoubleGammaInv_neg_ne_zero τ hslit
      (barnesDoubleGammaLatticePoint_one_ofReal_injective τ hirr) p
theorem meromorphicOrderAt_barnesDoubleGammaInv (z : ℂ) (τ : ℝ)
    (hτ : 0 < τ) (hirr : Irrational τ) :
    meromorphicOrderAt (fun w => barnesDoubleGammaInv w 1 τ) z =
      if barnesDoubleGammaInv z 1 τ = 0 then 1 else 0 := by
  have hslit : (τ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hτ
  have han := (differentiable_barnesDoubleGammaInv τ hslit).analyticAt z
  by_cases hz : barnesDoubleGammaInv z 1 τ = 0
  · rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
        (deriv_barnesDoubleGammaInv_ne_zero_of_irrational z τ hτ hirr hz)]
    simp [hz]
  · rw [han.meromorphicOrderAt_eq, (han.analyticOrderAt_eq_zero).2 hz]
    simp [hz]
end SIC
end
end
