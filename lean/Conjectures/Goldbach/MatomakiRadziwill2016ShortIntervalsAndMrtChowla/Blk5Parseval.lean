import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base

namespace Mr2016
noncomputable section
open Real Finset

open MeasureTheory FourierTransform

private def blk5_tent (v : ℝ) : ℝ := max 0 (1 - |v|)

private lemma blk5_tent_cont : Continuous blk5_tent := by
  unfold blk5_tent; fun_prop

private lemma blk5_tent_zero_of (v : ℝ) (hv : 1 ≤ |v|) : blk5_tent v = 0 := by
  unfold blk5_tent; rw [max_eq_left]; linarith

private lemma blk5_tent_of_mem (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : blk5_tent v = 1 - v := by
  unfold blk5_tent; rw [abs_of_nonneg h0, max_eq_right]; linarith

private lemma blk5_tent_neg (v : ℝ) : blk5_tent (-v) = blk5_tent v := by
  unfold blk5_tent; rw [abs_neg]

private lemma blk5_tent_ft (w : ℝ) (hw : w ≠ 0) :
    𝓕 (fun v : ℝ => (blk5_tent v : ℂ)) w =
      (((1 - Real.cos (2 * π * w)) / (2 * π ^ 2 * w ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set F : ℝ → ℂ := fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I) • (blk5_tent v : ℂ)
    with hF
  have hFc : Continuous F := by
    simp only [hF]
    exact (Continuous.cexp (by fun_prop)).smul (Complex.continuous_ofReal.comp blk5_tent_cont)
  have h1 : ∫ v, F v = ∫ v in (-1:ℝ)..1, F v := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    symm
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have : 1 ≤ |v| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with hv | hv
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hF, blk5_tent_zero_of v this]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
  have h2 : ∫ v in (-1:ℝ)..0, F v = ∫ v in (0:ℝ)..1, F (-v) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  rw [h2, ← intervalIntegral.integral_add
    ((show Continuous (fun v => F (-v)) from hFc.comp continuous_neg).intervalIntegrable _ _)
    (hFc.intervalIntegrable _ _)]
  have h3 : ∫ v in (0:ℝ)..1, (F (-v) + F v) =
      ∫ v in (0:ℝ)..1, ((2 * Real.cos (2 * π * w * v) * (1 - v) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    have ht1 : blk5_tent (-v) = 1 - v := by rw [blk5_tent_neg]; exact blk5_tent_of_mem v hv.1 hv.2
    have ht2 : blk5_tent v = 1 - v := blk5_tent_of_mem v hv.1 hv.2
    simp only [hF, ht1, ht2, smul_eq_mul]
    have e1 : ((-2 * π * -v * w : ℝ) : ℂ) * Complex.I = ((2 * π * w * v : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : ((-2 * π * v * w : ℝ) : ℂ) * Complex.I = -(((2 * π * w * v : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [e1, e2]
    have hc0 : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
        ((2 * Real.cos θ : ℝ) : ℂ) := by
      intro θ
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    have hc := hc0 (2 * π * w * v)
    calc Complex.exp (((2 * π * w * v : ℝ) : ℂ) * Complex.I) * ((1 - v : ℝ) : ℂ) +
          Complex.exp (-(((2 * π * w * v : ℝ) : ℂ) * Complex.I)) * ((1 - v : ℝ) : ℂ)
        = (Complex.exp (((2 * π * w * v : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((2 * π * w * v : ℝ) : ℂ) * Complex.I))) * ((1 - v : ℝ) : ℂ) := by ring
      _ = _ := by rw [hc]; push_cast; ring
  rw [h3, intervalIntegral.integral_ofReal]
  congr 1
  have ha : (2 * π * w) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun v => 2 * ((1 - v) * Real.sin (2 * π * w * v) / (2 * π * w) -
        Real.cos (2 * π * w * v) / (2 * π * w) ^ 2))
        (2 * Real.cos (2 * π * w * x) * (1 - x)) x := by
    intro x _
    have hs : HasDerivAt (fun v => Real.sin (2 * π * w * v)) (Real.cos (2 * π * w * x) * (2 * π * w)) x := by
      have := (hasDerivAt_id x).const_mul (2 * π * w)
      simpa using this.sin
    have hc : HasDerivAt (fun v => Real.cos (2 * π * w * v)) (-Real.sin (2 * π * w * x) * (2 * π * w)) x := by
      have := (hasDerivAt_id x).const_mul (2 * π * w)
      simpa using this.cos
    have h1v : HasDerivAt (fun v : ℝ => 1 - v) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have := (((h1v.mul hs).div_const (2 * π * w)).sub (hc.div_const ((2 * π * w) ^ 2))).const_mul 2
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, sub_self, zero_mul, zero_div]
  field_simp
  ring

private def blk5_phi (w : ℝ) : ℝ := (1 - Real.cos (2 * π * w)) / (2 * π ^ 2 * w ^ 2)

private lemma blk5_phi_nonneg (w : ℝ) : 0 ≤ blk5_phi w := by
  unfold blk5_phi
  apply div_nonneg
  · linarith [Real.cos_le_one (2 * π * w)]
  · positivity

private lemma blk5_phi_le (w : ℝ) : blk5_phi w ≤ 2 / (1 + w ^ 2) := by
  unfold blk5_phi
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw2 : 0 < w ^ 2 := by positivity
  have hpi : 0 < π := Real.pi_pos
  have hden : 0 < 2 * π ^ 2 * w ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hc1 : 1 - Real.cos (2 * π * w) ≤ (2 * π * w) ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * w); linarith
  have hc2 : 1 - Real.cos (2 * π * w) ≤ 2 := by linarith [Real.neg_one_le_cos (2 * π * w)]
  have hpi2 : 1 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have h3 : (1 - Real.cos (2 * π * w)) * w ^ 2 ≤ 2 * w ^ 2 := by nlinarith
  have h4 : 2 * w ^ 2 ≤ 2 * π ^ 2 * w ^ 2 := by nlinarith
  nlinarith

private lemma blk5_phi_meas : Measurable blk5_phi := by
  unfold blk5_phi; fun_prop

private lemma blk5_phi_integrable : Integrable blk5_phi := by
  refine ((integrable_inv_one_add_sq).const_mul 2).mono' blk5_phi_meas.aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (blk5_phi_nonneg w)]
  have := blk5_phi_le w
  rw [div_eq_mul_inv] at this
  exact this

private lemma blk5_phi_integral : ∫ w, blk5_phi w = 1 := by
  set f : ℝ → ℂ := fun v => (blk5_tent v : ℂ) with hf
  have hfc : Continuous f := Complex.continuous_ofReal.comp blk5_tent_cont
  have hfi : Integrable f := by
    have : HasCompactSupport f := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
      intro v hv
      have : 1 ≤ |v| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hv
        rcases hv with hv | hv
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [f, blk5_tent_zero_of v this]
    exact hfc.integrable_of_hasCompactSupport this
  have hne : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ 0 := by
    rw [ae_iff]; simp
  have hae : 𝓕 f =ᵐ[volume] fun w => ((blk5_phi w : ℝ) : ℂ) := by
    filter_upwards [hne] with w hw
    exact blk5_tent_ft w hw
  have hFi : Integrable (𝓕 f) := (blk5_phi_integrable.ofReal).congr hae.symm
  have hinv := hfi.fourierInv_fourier_eq hFi (v := 0) hfc.continuousAt
  rw [fourierInv_eq] at hinv
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at hinv
  rw [integral_congr_ae hae, integral_complex_ofReal] at hinv
  have h0 : f 0 = 1 := by simp [f, blk5_tent]
  rw [h0] at hinv
  exact_mod_cast hinv

private def blk5_psi (y t : ℝ) : ℝ := (1 - Real.cos (y * t)) / t ^ 2

private lemma blk5_psi_eq (y : ℝ) (hy : y ≠ 0) (t : ℝ) :
    blk5_psi y t = y ^ 2 / 2 * blk5_phi (y / (2 * π) * t) := by
  unfold blk5_psi blk5_phi
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have : 2 * π * (y / (2 * π) * t) = y * t := by field_simp
  rw [this]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  field_simp

private lemma blk5_psi_integrable (y : ℝ) : Integrable (blk5_psi y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · have : blk5_psi 0 = fun _ => 0 := by funext t; simp [blk5_psi]
    rw [this]; exact integrable_zero _ _ _
  have hc : y / (2 * π) ≠ 0 := by have := Real.pi_pos; positivity
  have := (blk5_phi_integrable.comp_mul_left' hc).const_mul (y ^ 2 / 2)
  refine this.congr (ae_of_all _ fun t => ?_)
  simp only
  rw [blk5_psi_eq y hy t]

private lemma blk5_psi_integral (y : ℝ) : ∫ t, blk5_psi y t = π * |y| := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [blk5_psi]
  have hpi : 0 < π := Real.pi_pos
  have hc : y / (2 * π) ≠ 0 := by positivity
  have h1 : ∫ t, blk5_psi y t = y ^ 2 / 2 * ∫ t, blk5_phi (y / (2 * π) * t) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => blk5_psi_eq y hy t)
  rw [h1, Measure.integral_comp_mul_left, blk5_phi_integral, smul_eq_mul, mul_one]
  rw [abs_inv, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  have hy' : 0 < |y| := abs_pos.mpr hy
  rw [← sq_abs y]
  field_simp

private lemma blk5_overlap (a b c d : ℝ) :
    (volume (Set.Ioc a b ∩ Set.Ioc c d)).toReal =
      max (min b d - max a c) 0 := by
  rw [Set.Ioc_inter_Ioc, Real.volume_Ioc, ENNReal.toReal_ofReal']

private lemma blk5_overlap_abs (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    max (min b d - max a c) 0 = (|a - d| + |b - c| - |a - c| - |b - d|) / 2 := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b d with h2 | h2
  · rw [max_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith : a - d ≤ 0),
      abs_of_nonpos (by linarith : a - c ≤ 0), abs_of_nonpos (by linarith : b - d ≤ 0)]
    rcases le_total b c with h3 | h3
    · rw [abs_of_nonpos (by linarith : b - c ≤ 0), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ b - c), max_eq_left (by linarith)]; ring
  · rw [max_eq_right h1, min_eq_right h2, abs_of_nonpos (by linarith : a - d ≤ 0),
      abs_of_nonpos (by linarith : a - c ≤ 0), abs_of_nonneg (by linarith : 0 ≤ b - d),
      abs_of_nonneg (by linarith : 0 ≤ b - c), max_eq_left (by linarith)]; ring
  · rw [max_eq_left h1, min_eq_left h2, abs_of_nonpos (by linarith : a - d ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ a - c), abs_of_nonpos (by linarith : b - d ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ b - c), max_eq_left (by linarith)]; ring
  · rw [max_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith : 0 ≤ a - c),
      abs_of_nonneg (by linarith : 0 ≤ b - d), abs_of_nonneg (by linarith : 0 ≤ b - c)]
    rcases le_total a d with h3 | h3
    · rw [abs_of_nonpos (by linarith : a - d ≤ 0), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - d), max_eq_right (by linarith)]; ring

private def blk5_E (α β t : ℝ) : ℂ :=
  Complex.exp (((-(α * t)) : ℝ) * Complex.I) - Complex.exp (((-(β * t)) : ℝ) * Complex.I)

private lemma blk5_E_neg (α β t : ℝ) : blk5_E α β (-t) = (starRingEnd ℂ) (blk5_E α β t) := by
  unfold blk5_E
  rw [map_sub, ← Complex.exp_conj, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1 <;> congr 1 <;> push_cast <;> ring

private lemma blk5_re_E (α β γ δ t : ℝ) :
    (blk5_E α β t * (starRingEnd ℂ) (blk5_E γ δ t)).re =
      Real.cos ((α - γ) * t) - Real.cos ((α - δ) * t) - Real.cos ((β - γ) * t) +
        Real.cos ((β - δ) * t) := by
  simp only [blk5_E, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg, sub_mul, Real.cos_sub]
  ring

private lemma blk5_normsq_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 = ∑ i ∈ s, ∑ k ∈ s, (z i * (starRingEnd ℂ) (z k)).re := by
  have h : ((‖∑ i ∈ s, z i‖ ^ 2 : ℝ) : ℂ) = (∑ i ∈ s, z i) * (starRingEnd ℂ) (∑ i ∈ s, z i) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ‖∑ i ∈ s, z i‖ ^ 2 = ((∑ i ∈ s, z i) * (starRingEnd ℂ) (∑ i ∈ s, z i)).re := by
    rw [← h, Complex.ofReal_re]
  rw [h2, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  simp_rw [Complex.re_sum]

private def blk5_ind (α β v : ℝ) : ℝ := (Set.Ioc α β).indicator (1 : ℝ → ℝ) v

private lemma blk5_inter_integrable (a b c d : ℝ) :
    Integrable ((Set.Ioc a b ∩ Set.Ioc c d).indicator (1 : ℝ → ℝ)) := by
  apply IntegrableOn.integrable_indicator _ (measurableSet_Ioc.inter measurableSet_Ioc)
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a b) := continuous_const.integrableOn_Icc
  exact (h1.mono_set Set.Ioc_subset_Icc_self).mono_set Set.inter_subset_left

private lemma blk5_E_cont (α β : ℝ) : Continuous (blk5_E α β) := by
  unfold blk5_E; fun_prop

private lemma blk5_int4 (a b c d : ℝ) :
    Integrable (fun t => blk5_psi a t + blk5_psi b t - blk5_psi c t - blk5_psi d t) ∧
    ∫ t, (blk5_psi a t + blk5_psi b t - blk5_psi c t - blk5_psi d t) =
      π * (|a| + |b| - |c| - |d|) := by
  have h2 : Integrable (fun t => blk5_psi a t + blk5_psi b t) :=
    (blk5_psi_integrable a).add (blk5_psi_integrable b)
  have h3 : Integrable (fun t => blk5_psi a t + blk5_psi b t - blk5_psi c t) :=
    h2.sub (blk5_psi_integrable c)
  refine ⟨h3.sub (blk5_psi_integrable d), ?_⟩
  rw [integral_sub h3 (blk5_psi_integrable d), integral_sub h2 (blk5_psi_integrable c),
    integral_add (blk5_psi_integrable a) (blk5_psi_integrable b), blk5_psi_integral,
    blk5_psi_integral, blk5_psi_integral, blk5_psi_integral]
  ring

private lemma blk5_step_pt {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α β : ι → ℝ) (v : ℝ) :
    ‖∑ i ∈ s, c i * (blk5_ind (α i) (β i) v : ℂ)‖ ^ 2 =
      ∑ i ∈ s, ∑ k ∈ s, (c i * (starRingEnd ℂ) (c k)).re *
        (Set.Ioc (α i) (β i) ∩ Set.Ioc (α k) (β k)).indicator (1 : ℝ → ℝ) v := by
  rw [blk5_normsq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  have : c i * ↑(blk5_ind (α i) (β i) v) * ((starRingEnd ℂ) (c k) * ↑(blk5_ind (α k) (β k) v))
      = (c i * (starRingEnd ℂ) (c k)) *
        ((blk5_ind (α i) (β i) v * blk5_ind (α k) (β k) v : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.re_mul_ofReal]
  congr 1
  simp only [blk5_ind]
  rw [Set.inter_indicator_one, Pi.mul_apply]

private lemma blk5_step_int {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α β : ι → ℝ) :
    Integrable (fun v : ℝ => ‖∑ i ∈ s, c i * (blk5_ind (α i) (β i) v : ℂ)‖ ^ 2) := by
  have h := integrable_finsetSum s fun i _ => integrable_finsetSum s fun k _ =>
    (blk5_inter_integrable (α i) (β i) (α k) (β k)).const_mul (c i * (starRingEnd ℂ) (c k)).re
  refine h.congr (ae_of_all _ fun v => ?_)
  simp only
  rw [blk5_step_pt]

private lemma blk5_parseval_L {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α β : ι → ℝ) :
    ∫ v : ℝ, ‖∑ i ∈ s, c i * (blk5_ind (α i) (β i) v : ℂ)‖ ^ 2 =
      ∑ i ∈ s, ∑ k ∈ s, (c i * (starRingEnd ℂ) (c k)).re *
        (volume (Set.Ioc (α i) (β i) ∩ Set.Ioc (α k) (β k))).toReal := by
  rw [integral_congr_ae (ae_of_all _ (blk5_step_pt s c α β)), integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc)]
      rfl
    · intro k _
      exact (blk5_inter_integrable _ _ _ _).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun k _ => (blk5_inter_integrable _ _ _ _).const_mul _

private lemma blk5_parseval_pt {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α β : ι → ℝ) (t : ℝ) :
    ‖∑ i ∈ s, c i * blk5_E (α i) (β i) t‖ ^ 2 / t ^ 2 +
      ‖∑ i ∈ s, c i * blk5_E (α i) (β i) (-t)‖ ^ 2 / (-t) ^ 2 =
    ∑ i ∈ s, ∑ k ∈ s, (c i * (starRingEnd ℂ) (c k)).re *
      (2 * (blk5_psi (α i - β k) t + blk5_psi (β i - α k) t - blk5_psi (α i - α k) t -
        blk5_psi (β i - β k) t)) := by
  rw [neg_sq, ← add_div, blk5_normsq_sum, blk5_normsq_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [blk5_E_neg, blk5_E_neg]
  have key : ∀ w P : ℂ, (w * P).re + (w * (starRingEnd ℂ) P).re = w.re * (2 * P.re) := by
    intro w P; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have e1 : c i * blk5_E (α i) (β i) t * (starRingEnd ℂ) (c k * blk5_E (α k) (β k) t) =
      (c i * (starRingEnd ℂ) (c k)) *
        (blk5_E (α i) (β i) t * (starRingEnd ℂ) (blk5_E (α k) (β k) t)) := by
    rw [map_mul]; ring
  have e2 : c i * (starRingEnd ℂ) (blk5_E (α i) (β i) t) *
      (starRingEnd ℂ) (c k * (starRingEnd ℂ) (blk5_E (α k) (β k) t)) =
      (c i * (starRingEnd ℂ) (c k)) *
        (starRingEnd ℂ) (blk5_E (α i) (β i) t * (starRingEnd ℂ) (blk5_E (α k) (β k) t)) := by
    simp only [map_mul]; ring
  rw [e1, e2, key, blk5_re_E]
  simp only [blk5_psi]
  ring

private lemma blk5_parseval_h {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α β : ι → ℝ)
    (hαβ : ∀ i ∈ s, α i ≤ β i) :
    Integrable (fun t => ∑ i ∈ s, ∑ k ∈ s, (c i * (starRingEnd ℂ) (c k)).re *
      (2 * (blk5_psi (α i - β k) t + blk5_psi (β i - α k) t - blk5_psi (α i - α k) t -
        blk5_psi (β i - β k) t))) ∧
    ∫ t, (∑ i ∈ s, ∑ k ∈ s, (c i * (starRingEnd ℂ) (c k)).re *
      (2 * (blk5_psi (α i - β k) t + blk5_psi (β i - α k) t - blk5_psi (α i - α k) t -
        blk5_psi (β i - β k) t))) =
    4 * π * ∑ i ∈ s, ∑ k ∈ s, (c i * (starRingEnd ℂ) (c k)).re *
        (volume (Set.Ioc (α i) (β i) ∩ Set.Ioc (α k) (β k))).toReal := by
  have hint5 : ∀ r a b c d : ℝ, Integrable (fun t =>
      r * (2 * (blk5_psi a t + blk5_psi b t - blk5_psi c t - blk5_psi d t))) :=
    fun r a b c d => (((blk5_int4 a b c d).1).const_mul 2).const_mul r
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint5 _ _ _ _ _, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint5 _ _ _ _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun k _ => hint5 _ _ _ _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, integral_const_mul, (blk5_int4 _ _ _ _).2, blk5_overlap,
    blk5_overlap_abs _ _ _ _ (hαβ i hi) (hαβ k hk), abs_sub_comm (β i) (α k)]
  ring

private theorem blk5_parseval_step {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α β : ι → ℝ)
    (hαβ : ∀ i ∈ s, α i ≤ β i) :
    Integrable (fun t : ℝ => ‖∑ i ∈ s, c i * blk5_E (α i) (β i) t‖ ^ 2 / t ^ 2) ∧
    ∫ t : ℝ, ‖∑ i ∈ s, c i * blk5_E (α i) (β i) t‖ ^ 2 / t ^ 2 =
      2 * π * ∫ v : ℝ, ‖∑ i ∈ s, c i * (blk5_ind (α i) (β i) v : ℂ)‖ ^ 2 := by
  obtain ⟨hhi, hhint⟩ := blk5_parseval_h s c α β hαβ
  have hgc : Continuous (fun t => ‖∑ i ∈ s, c i * blk5_E (α i) (β i) t‖ ^ 2) := by
    have : Continuous (fun t => ∑ i ∈ s, c i * blk5_E (α i) (β i) t) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (blk5_E_cont _ _)
    exact this.norm.pow 2
  have hgm : Measurable (fun t : ℝ => ‖∑ i ∈ s, c i * blk5_E (α i) (β i) t‖ ^ 2 / t ^ 2) :=
    hgc.measurable.div (by fun_prop)
  have hgi : Integrable (fun t : ℝ => ‖∑ i ∈ s, c i * blk5_E (α i) (β i) t‖ ^ 2 / t ^ 2) := by
    refine hhi.mono' hgm.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← blk5_parseval_pt s c α β t]
    have : 0 ≤ ‖∑ i ∈ s, c i * blk5_E (α i) (β i) (-t)‖ ^ 2 / (-t) ^ 2 := by positivity
    linarith
  refine ⟨hgi, ?_⟩
  rw [blk5_parseval_L]
  have hneg := integral_neg_eq_self
    (fun t : ℝ => ‖∑ i ∈ s, c i * blk5_E (α i) (β i) t‖ ^ 2 / t ^ 2) volume
  have hsum := integral_add hgi hgi.comp_neg
  rw [integral_congr_ae (ae_of_all _ (blk5_parseval_pt s c α β)), hhint] at hsum
  rw [hneg] at hsum
  linarith

private def blk5_Psi (u Δ t : ℝ) : ℂ :=
  (Complex.exp (((Real.log (1 + u) * t : ℝ) : ℂ) * Complex.I) - 1) -
    ((u / Δ : ℝ) : ℂ) * (Complex.exp (((Δ * t : ℝ) : ℂ) * Complex.I) - 1)

private lemma blk5_eI_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  rw [mul_comm]
  have := norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rwa [Real.norm_eq_abs] at this

private lemma blk5_eI_le_two (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1:ℂ)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I]; norm_num

private lemma blk5_eI_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  have hn : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt |θ| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := (θ : ℂ) * Complex.I) (by rw [hn]; exact h)
    rw [hn, sq_abs] at this
    nlinarith [sq_nonneg θ]
  · calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ 2 + |θ| := by rw [hn]; linarith [blk5_eI_le_two θ]
      _ ≤ 3 * θ ^ 2 := by rw [← sq_abs]; nlinarith

private lemma blk5_log_bounds (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u ∧ u - Real.log (1 + u) ≤ u ^ 2 := by
  have h1 : 0 < 1 + u := by linarith
  refine ⟨Real.log_nonneg (by linarith), ?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos h1; linarith
  · have := Real.one_sub_inv_le_log_of_pos h1
    have h2 : u - u / (1 + u) ≤ u ^ 2 := by
      rw [div_eq_mul_inv]
      have hi : (1 + u)⁻¹ * (1 + u) = 1 := inv_mul_cancel₀ (ne_of_gt h1)
      nlinarith [inv_pos.mpr h1]
    have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    linarith

private lemma blk5_Psi_eq (u Δ t : ℝ) (hΔ : Δ ≠ 0) :
    blk5_Psi u Δ t =
      ((Real.log (1 + u) - u) * t : ℝ) * Complex.I +
      (Complex.exp (((Real.log (1 + u) * t : ℝ) : ℂ) * Complex.I) - 1 -
        ((Real.log (1 + u) * t : ℝ) : ℂ) * Complex.I) -
      ((u / Δ : ℝ) : ℂ) * (Complex.exp (((Δ * t : ℝ) : ℂ) * Complex.I) - 1 -
        ((Δ * t : ℝ) : ℂ) * Complex.I) := by
  unfold blk5_Psi
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
  push_cast
  field_simp
  ring

/-- Low frequency bound on the multiplier. -/
private lemma blk5_Psi_low (u Δ t : ℝ) (hu : 0 ≤ u) (huΔ : u ≤ Δ) :
    ‖blk5_Psi u Δ t‖ ≤ (u ^ 2 + 6 * u * Δ * |t|) * |t| := by
  obtain ⟨hd0, hdu, hud⟩ := blk5_log_bounds u hu
  have hΔ : 0 ≤ Δ := le_trans hu huΔ
  rcases eq_or_lt_of_le hΔ with h0 | h0
  · have hu0 : u = 0 := by linarith
    subst hu0; rw [← h0]
    simp [blk5_Psi]
  rw [blk5_Psi_eq u Δ t (ne_of_gt h0)]
  have h1 := blk5_eI_sub_le (Real.log (1 + u) * t)
  have h2 := blk5_eI_sub_le (Δ * t)
  have hn0 : ‖(((Real.log (1 + u) - u) * t : ℝ) : ℂ) * Complex.I‖ =
      (u - Real.log (1 + u)) * |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonpos (by linarith : Real.log (1 + u) - u ≤ 0)]
    ring
  have hq : ‖((u / Δ : ℝ) : ℂ)‖ = u / Δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ ‖(((Real.log (1 + u) - u) * t : ℝ) : ℂ) * Complex.I‖ +
        ‖Complex.exp (((Real.log (1 + u) * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((Real.log (1 + u) * t : ℝ) : ℂ) * Complex.I‖ +
        ‖((u / Δ : ℝ) : ℂ)‖ * ‖Complex.exp (((Δ * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((Δ * t : ℝ) : ℂ) * Complex.I‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        exact norm_add_le _ _
    _ ≤ (u - Real.log (1 + u)) * |t| + 3 * (Real.log (1 + u) * t) ^ 2 +
          u / Δ * (3 * (Δ * t) ^ 2) := by
        rw [hn0, hq]
        gcongr
    _ ≤ (u ^ 2 + 6 * u * Δ * |t|) * |t| := by
        have e2 : u / Δ * (3 * (Δ * t) ^ 2) = 3 * u * Δ * |t| ^ 2 := by
          rw [sq_abs]; field_simp
        have e3 : (Real.log (1 + u) * t) ^ 2 = Real.log (1 + u) ^ 2 * |t| ^ 2 := by
          rw [sq_abs]; ring
        rw [e2, e3]
        have hδ2 : Real.log (1 + u) ^ 2 ≤ u * Δ := by nlinarith
        have ht : 0 ≤ |t| := abs_nonneg t
        nlinarith [mul_nonneg ht ht]

/-- High frequency bound on the multiplier. -/
private lemma blk5_Psi_high (u Δ t : ℝ) (hu : 0 ≤ u) (huΔ : u ≤ Δ) :
    ‖blk5_Psi u Δ t‖ ≤ 2 * min 2 (u * |t|) := by
  obtain ⟨hd0, hdu, _⟩ := blk5_log_bounds u hu
  have hΔ : 0 ≤ Δ := le_trans hu huΔ
  unfold blk5_Psi
  have hq : ‖((u / Δ : ℝ) : ℂ)‖ = u / Δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hA : ‖Complex.exp (((Real.log (1 + u) * t : ℝ) : ℂ) * Complex.I) - 1‖ ≤ min 2 (u * |t|) := by
    refine le_min (blk5_eI_le_two _) ((blk5_eI_le _).trans ?_)
    rw [abs_mul, abs_of_nonneg hd0]
    exact mul_le_mul_of_nonneg_right hdu (abs_nonneg t)
  have hB : u / Δ * ‖Complex.exp (((Δ * t : ℝ) : ℂ) * Complex.I) - 1‖ ≤ min 2 (u * |t|) := by
    rcases eq_or_lt_of_le hΔ with h0 | h0
    · have hu0 : u = 0 := by linarith
      simp [hu0]
    have hr : u / Δ ≤ 1 := (div_le_one h0).mpr huΔ
    have hr0 : 0 ≤ u / Δ := by positivity
    refine le_min ?_ ?_
    · nlinarith [blk5_eI_le_two (Δ * t)]
    · have := blk5_eI_le (Δ * t)
      rw [abs_mul, abs_of_nonneg hΔ] at this
      calc u / Δ * ‖Complex.exp (((Δ * t : ℝ) : ℂ) * Complex.I) - 1‖ ≤ u / Δ * (Δ * |t|) :=
            mul_le_mul_of_nonneg_left this hr0
        _ = u * |t| := by field_simp
  calc _ ≤ ‖Complex.exp (((Real.log (1 + u) * t : ℝ) : ℂ) * Complex.I) - 1‖ +
        ‖((u / Δ : ℝ) : ℂ)‖ * ‖Complex.exp (((Δ * t : ℝ) : ℂ) * Complex.I) - 1‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ 2 * min 2 (u * |t|) := by rw [hq]; linarith

private lemma blk5_cont_div_pow (c R T : ℝ) (hR : 0 < R) (k : ℕ) :
    ContinuousOn (fun x : ℝ => c / x ^ k) (Set.Icc R T) :=
  continuousOn_const.div (continuousOn_pow k) (fun _ hx =>
    pow_ne_zero k (ne_of_gt (lt_of_lt_of_le hR hx.1)))

private lemma blk5_deriv_inv_sq (R x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => R ^ 2 / y ^ 2) (-2 * R ^ 2 / x ^ 3) x := by
  have h := (hasDerivAt_const x (R ^ 2)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
  convert h using 1
  field_simp
  ring

private lemma blk5_ftc_aux (R T B κ : ℝ) (hR : 0 < R) (hT : R ≤ T) :
    ∫ x in R..T, (-2 * R ^ 2 / x ^ 3) * (B * (x * κ + 1)) =
      2 * R ^ 2 * B * (κ / T + 1 / (2 * T ^ 2)) - 2 * R ^ 2 * B * (κ / R + 1 / (2 * R ^ 2)) := by
  have hd : ∀ x ∈ Set.uIcc R T, HasDerivAt
      (fun x : ℝ => 2 * R ^ 2 * B * (κ / x + 1 / (2 * x ^ 2)))
      ((-2 * R ^ 2 / x ^ 3) * (B * (x * κ + 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hR hx.1)
    have h1 : HasDerivAt (fun y : ℝ => κ / y) (-κ / x ^ 2) x := by
      have := (hasDerivAt_const x κ).div (hasDerivAt_id' x) hx0
      convert this using 1; ring
    have h2 : HasDerivAt (fun y : ℝ => 1 / (2 * y ^ 2)) (-1 / x ^ 3) x := by
      have := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_pow 2 x).const_mul 2)
        (by positivity)
      convert this using 1; field_simp; ring
    have := (h1.add h2).const_mul (2 * R ^ 2 * B)
    convert this using 1
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hT]
  exact (blk5_cont_div_pow _ R T hR 3).mul (continuousOn_const.mul
    ((continuousOn_id.mul continuousOn_const).add continuousOn_const))

private lemma blk5_ibp (g : ℝ → ℝ) (hg : Continuous g)
    (T₀ R T B κ : ℝ) (hT₀ : 0 < T₀) (hR : T₀ ≤ R) (hT : R ≤ T) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hyp : ∀ T', T₀ ≤ T' → ∫ t in T₀..T', g t ≤ B * (T' * κ + 1)) :
    (∫ t in T₀..R, g t) + ∫ t in R..T, (R ^ 2 / t ^ 2) * g t ≤ B * (2 * R * κ + 1) := by
  have hR0 : 0 < R := lt_of_lt_of_le hT₀ hR
  have hT0 : 0 < T := lt_of_lt_of_le hR0 hT
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have hΦd : ∀ x, HasDerivAt (fun x => ∫ t in T₀..x, g t) (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hgi _ _) (hg.stronglyMeasurableAtFilter _ _)
      hg.continuousAt
  have hΦc : Continuous (fun x => ∫ t in T₀..x, g t) :=
    intervalIntegral.continuous_primitive hgi T₀
  have hud : ∀ x ∈ Set.uIcc R T, HasDerivAt (fun x : ℝ => R ^ 2 / x ^ 2) (-2 * R ^ 2 / x ^ 3) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    exact blk5_deriv_inv_sq R x (ne_of_gt (lt_of_lt_of_le hR0 hx.1))
  have hu'i : IntervalIntegrable (fun x : ℝ => -2 * R ^ 2 / x ^ 3) volume R T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact blk5_cont_div_pow _ R T hR0 3
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud
    (fun x _ => hΦd x) hu'i (hgi R T)
  rw [hibp]
  have hmono : ∫ x in R..T, (-2 * R ^ 2 / x ^ 3) * (B * (x * κ + 1)) ≤
      ∫ x in R..T, (-2 * R ^ 2 / x ^ 3) * (∫ t in T₀..x, g t) := by
    apply intervalIntegral.integral_mono_on hT
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hT]
      exact (blk5_cont_div_pow _ R T hR0 3).mul (continuousOn_const.mul
        ((continuousOn_id.mul continuousOn_const).add continuousOn_const))
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hT]
      exact (blk5_cont_div_pow _ R T hR0 3).mul hΦc.continuousOn
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hR0 hx.1
      have hneg : -2 * R ^ 2 / x ^ 3 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      exact mul_le_mul_of_nonpos_left (hyp x (le_trans hR hx.1)) hneg
  rw [blk5_ftc_aux R T B κ hR0 hT] at hmono
  have hΦT := hyp T (le_trans hR hT)
  have hRR : R ^ 2 / R ^ 2 = 1 := div_self (by positivity)
  rw [hRR, one_mul]
  have hc : 0 ≤ R ^ 2 / T ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hΦT hc
  have hfin2 : R ^ 2 / T ^ 2 * (B * (T * κ + 1)) -
      ((2 * R ^ 2 * B * (κ / T + 1 / (2 * T ^ 2))) -
        (2 * R ^ 2 * B * (κ / R + 1 / (2 * R ^ 2)))) =
      B * (2 * R * κ + 1) - B * (R ^ 2 * κ / T) := by
    field_simp; ring
  have h4 : 0 ≤ B * (R ^ 2 * κ / T) := by positivity
  linarith

private lemma blk5_dpoly_cont (a : ℕ → ℂ) (Z : ℕ) : Continuous (fun t => dpoly a Z t) := by
  unfold dpoly
  refine continuous_finsetSum _ (fun n hn => continuous_const.mul ?_)
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := by simp only [Finset.mem_Ioc] at hn; omega
    exact_mod_cast this.ne'
  exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)

private lemma blk5_dpoly_le (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (t : ℝ) :
    ‖dpoly a Z t‖ ≤ 2 := by
  unfold dpoly
  have hb : ∀ n ∈ Finset.Ioc Z (3 * Z),
      ‖a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ≤ 1 / ((Z : ℝ) + 1) := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := by omega
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn0]
    have hre : (-(1 + (t : ℂ) * Complex.I)).re = -1 := by simp
    rw [hre, Real.rpow_neg_one]
    have h1 : ((Z : ℝ) + 1) ≤ n := by exact_mod_cast hn.1
    have h2 : (n : ℝ)⁻¹ ≤ 1 / ((Z : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) h1
    calc ‖a n‖ * (n : ℝ)⁻¹ ≤ 1 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (ha n) (by positivity)
      _ ≤ 1 / ((Z : ℝ) + 1) := by rw [one_mul]; exact h2
  calc _ ≤ ∑ n ∈ Finset.Ioc Z (3 * Z), ‖a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc Z (3 * Z), 1 / ((Z : ℝ) + 1) := Finset.sum_le_sum hb
    _ = (2 * Z : ℝ) / ((Z : ℝ) + 1) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have : 3 * Z - Z = 2 * Z := by omega
        rw [this]; push_cast; ring
    _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith

private lemma blk5_mellin_eq (a : ℕ → ℂ) (Z : ℕ) (T₀ T : ℝ) :
    mellinSq a Z T₀ T = ∫ t in T₀..T, (‖dpoly a Z t‖ ^ 2 + ‖dpoly a Z (-t)‖ ^ 2) := by
  have hc : Continuous (fun t => ‖dpoly a Z t‖ ^ 2) := (blk5_dpoly_cont a Z).norm.pow 2
  have hc2 : Continuous (fun t => ‖dpoly a Z (-t)‖ ^ 2) := hc.comp continuous_neg
  have h2 : ∫ t in (-T)..(-T₀), ‖dpoly a Z t‖ ^ 2 = ∫ t in T₀..T, ‖dpoly a Z (-t)‖ ^ 2 :=
    (intervalIntegral.integral_comp_neg (fun t => ‖dpoly a Z t‖ ^ 2)).symm
  rw [mellinSq, h2, intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _)]

private lemma blk5_k_low (u Δ t : ℝ) (hu : 0 ≤ u) (huΔ : u ≤ Δ) :
    ‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2 ≤ (u ^ 2 + 6 * u * Δ * |t|) ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp; positivity
  have h := blk5_Psi_low u Δ t hu huΔ
  have ht2 : 0 < t ^ 2 := by positivity
  rw [div_le_iff₀ ht2, ← sq_abs t]
  have : 0 ≤ (u ^ 2 + 6 * u * Δ * |t|) * |t| := by
    have := le_trans hu huΔ; positivity
  calc ‖blk5_Psi u Δ t‖ ^ 2 ≤ ((u ^ 2 + 6 * u * Δ * |t|) * |t|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by ring

private lemma blk5_k_high1 (u Δ t : ℝ) (hu : 0 ≤ u) (huΔ : u ≤ Δ) :
    ‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2 ≤ 4 * u ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp; positivity
  have h := blk5_Psi_high u Δ t hu huΔ
  have ht2 : 0 < t ^ 2 := by positivity
  rw [div_le_iff₀ ht2]
  have h2 : ‖blk5_Psi u Δ t‖ ≤ 2 * (u * |t|) := le_trans h (by gcongr; exact min_le_right _ _)
  calc ‖blk5_Psi u Δ t‖ ^ 2 ≤ (2 * (u * |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = 4 * u ^ 2 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring

private lemma blk5_k_high2 (u Δ t : ℝ) (hu : 0 ≤ u) (huΔ : u ≤ Δ) :
    ‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2 ≤ 16 / t ^ 2 := by
  have h := blk5_Psi_high u Δ t hu huΔ
  have h2 : ‖blk5_Psi u Δ t‖ ≤ 2 * 2 := le_trans h (by gcongr; exact min_le_left _ _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ‖blk5_Psi u Δ t‖ ^ 2 ≤ (2 * 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = 16 := by norm_num

private lemma blk5_tint_T (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (T₀ B κ u Δ T : ℝ)
    (hT₀ : 0 < T₀) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hu : 0 < u) (huΔ : u ≤ Δ) (hRT : T₀ ≤ 2 / u)
    (hT : 2 / u ≤ T)
    (hyp : ∀ T', T₀ ≤ T' → mellinSq a Z T₀ T' ≤ B * (T' * κ + 1))
    (hint : Integrable (fun t => ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2))) :
    ∫ t in (-T)..T, ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2) ≤
      8 * T₀ * (u ^ 2 + 6 * u * Δ * T₀) ^ 2 + 4 * u ^ 2 * (B * (2 * (2 / u) * κ + 1)) := by
  have hR0 : 0 < 2 / u := by positivity
  have hfc : Continuous (fun t => ‖dpoly a Z t‖ ^ 2) := (blk5_dpoly_cont a Z).norm.pow 2
  have hf4 : ∀ t, ‖dpoly a Z t‖ ^ 2 ≤ 4 := fun t => by
    have := blk5_dpoly_le a Z ha t
    nlinarith [norm_nonneg (dpoly a Z t)]
  have hFi : ∀ x y, IntervalIntegrable
      (fun t => ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2)) volume x y :=
    fun x y => hint.intervalIntegrable
  have hT₀T : T₀ ≤ T := le_trans hRT hT
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -T₀) (hFi _ _) (hFi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -T₀) (b := T₀) (hFi _ _) (hFi _ _)]
  have hmid : ∫ t in (-T₀)..T₀, ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2) ≤
      8 * T₀ * (u ^ 2 + 6 * u * Δ * T₀) ^ 2 := by
    have hb : ∀ t ∈ Set.uIoc (-T₀) T₀,
        ‖‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2)‖ ≤
          4 * (u ^ 2 + 6 * u * Δ * T₀) ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hta : |t| ≤ T₀ := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hk := blk5_k_low u Δ t hu.le huΔ
      have huΔ0 : 0 ≤ u * Δ := mul_nonneg hu.le (le_trans hu.le huΔ)
      have hk2 : (u ^ 2 + 6 * u * Δ * |t|) ^ 2 ≤ (u ^ 2 + 6 * u * Δ * T₀) ^ 2 := by
        have h0 : 0 ≤ u ^ 2 + 6 * u * Δ * |t| := by
          have := mul_nonneg huΔ0 (abs_nonneg t); nlinarith [sq_nonneg u]
        apply pow_le_pow_left₀ h0
        nlinarith
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (hf4 t) (hk.trans hk2) (by positivity) (by norm_num)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [show T₀ - -T₀ = 2 * T₀ by ring, abs_of_pos (by linarith)] at this
    have h2 := le_abs_self (∫ t in (-T₀)..T₀, ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2))
    rw [← Real.norm_eq_abs] at h2
    linarith
  have hneg : ∫ t in (-T)..(-T₀), ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2) =
      ∫ t in T₀..T, ‖dpoly a Z (-t)‖ ^ 2 * (‖blk5_Psi u Δ (-t)‖ ^ 2 / (-t) ^ 2) :=
    (intervalIntegral.integral_comp_neg
      (fun t => ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2))).symm
  have hFni : ∀ x y, IntervalIntegrable
      (fun t => ‖dpoly a Z (-t)‖ ^ 2 * (‖blk5_Psi u Δ (-t)‖ ^ 2 / (-t) ^ 2)) volume x y :=
    fun x y => hint.comp_neg.intervalIntegrable
  have hgc : Continuous (fun t => ‖dpoly a Z t‖ ^ 2 + ‖dpoly a Z (-t)‖ ^ 2) :=
    hfc.add (hfc.comp continuous_neg)
  have hhyp : ∀ T', T₀ ≤ T' →
      ∫ t in T₀..T', (‖dpoly a Z t‖ ^ 2 + ‖dpoly a Z (-t)‖ ^ 2) ≤ B * (T' * κ + 1) := by
    intro T' hT'
    rw [← blk5_mellin_eq]; exact hyp T' hT'
  have hibp := blk5_ibp _ hgc T₀ (2 / u) T B κ hT₀ hRT hT hB hκ hhyp
  have hsum : (∫ t in T₀..T, ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2)) +
      (∫ t in T₀..T, ‖dpoly a Z (-t)‖ ^ 2 * (‖blk5_Psi u Δ (-t)‖ ^ 2 / (-t) ^ 2)) ≤
      4 * u ^ 2 * ((∫ t in T₀..2 / u, (‖dpoly a Z t‖ ^ 2 + ‖dpoly a Z (-t)‖ ^ 2)) +
        ∫ t in 2 / u..T, ((2 / u) ^ 2 / t ^ 2) * (‖dpoly a Z t‖ ^ 2 + ‖dpoly a Z (-t)‖ ^ 2)) := by
    rw [← intervalIntegral.integral_add (hFi _ _) (hFni _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 2 / u)
        ((hFi _ _).add (hFni _ _)) ((hFi _ _).add (hFni _ _)), mul_add,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply add_le_add
    · apply intervalIntegral.integral_mono_on hRT ((hFi _ _).add (hFni _ _))
        ((hgc.const_mul _).intervalIntegrable _ _)
      intro t ht
      have h1 := blk5_k_high1 u Δ t hu.le huΔ
      have h2 := blk5_k_high1 u Δ (-t) hu.le huΔ
      have hf1 : 0 ≤ ‖dpoly a Z t‖ ^ 2 := by positivity
      have hf2 : 0 ≤ ‖dpoly a Z (-t)‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hf1, mul_le_mul_of_nonneg_left h2 hf2]
    · apply intervalIntegral.integral_mono_on hT ((hFi _ _).add (hFni _ _))
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hT]
        exact continuousOn_const.mul ((blk5_cont_div_pow _ (2 / u) T hR0 2).mul hgc.continuousOn)
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hR0 ht.1
        have h1 := blk5_k_high2 u Δ t hu.le huΔ
        have h2 := blk5_k_high2 u Δ (-t) hu.le huΔ
        rw [neg_sq] at h2
        rw [neg_sq]
        have he : 16 / t ^ 2 = 4 * u ^ 2 * ((2 / u) ^ 2 / t ^ 2) := by field_simp; ring
        rw [he] at h1 h2
        have hf1 : 0 ≤ ‖dpoly a Z t‖ ^ 2 := by positivity
        have hf2 : 0 ≤ ‖dpoly a Z (-t)‖ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hf1, mul_le_mul_of_nonneg_left h2 hf2]
  rw [hneg]
  have hu2 : 0 ≤ 4 * u ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hibp hu2]

private lemma blk5_tint (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (T₀ B κ u Δ : ℝ)
    (hT₀ : 0 < T₀) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hu : 0 < u) (huΔ : u ≤ Δ) (hRT : T₀ ≤ 2 / u)
    (hyp : ∀ T', T₀ ≤ T' → mellinSq a Z T₀ T' ≤ B * (T' * κ + 1))
    (hint : Integrable (fun t => ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2))) :
    ∫ t, ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2) ≤
      8 * T₀ * (u ^ 2 + 6 * u * Δ * T₀) ^ 2 + 4 * u ^ 2 * (B * (2 * (2 / u) * κ + 1)) := by
  have hlim := intervalIntegral_tendsto_integral hint Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_ge_atTop (2 / u)] with T hT
  exact blk5_tint_T a Z ha T₀ B κ u Δ T hT₀ hB hκ hu huΔ hRT hT hyp hint


/-- Window indicator `[y ≤ n < y + L]`. -/
private def blk5_w (y L : ℝ) (n : ℕ) : ℝ := if y ≤ (n : ℝ) ∧ (n : ℝ) < y + L then 1 else 0

/-- Multiplicative window sum of `a n / n` over `y ≤ n < y (1 + u)`. -/
private def blk5_F (a : ℕ → ℂ) (Z : ℕ) (y u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc Z (3 * Z), a n / (n : ℂ) * (blk5_w y (y * u) n : ℂ)

/-- High-frequency part: short window minus the normalized long window of log-length `Δ`. -/
private def blk5_G (a : ℕ → ℂ) (Z : ℕ) (Δ y u : ℝ) : ℂ :=
  blk5_F a Z y u - ((u / Δ : ℝ) : ℂ) * blk5_F a Z y (Real.exp Δ - 1)

private lemma blk5_w_exp (n : ℕ) (hn : 0 < n) (v u : ℝ) (hu : -1 < u) :
    blk5_w (Real.exp v) (Real.exp v * u) n =
      blk5_ind (Real.log n - Real.log (1 + u)) (Real.log n) v := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1u : 0 < 1 + u := by linarith
  unfold blk5_w blk5_ind
  have e1 : Real.exp v ≤ (n : ℝ) ↔ v ≤ Real.log n := (Real.le_log_iff_exp_le hn').symm
  have e2 : (n : ℝ) < Real.exp v + Real.exp v * u ↔ Real.log n - Real.log (1 + u) < v := by
    rw [show Real.exp v + Real.exp v * u = Real.exp (v + Real.log (1 + u)) by
      rw [Real.exp_add, Real.exp_log h1u]; ring]
    rw [← Real.log_lt_iff_lt_exp hn']
    constructor <;> intro h <;> linarith
  by_cases h : Real.log n - Real.log (1 + u) < v ∧ v ≤ Real.log n
  · have h' : Real.exp v ≤ (n : ℝ) ∧ (n : ℝ) < Real.exp v + Real.exp v * u :=
      ⟨e1.mpr h.2, e2.mpr h.1⟩
    simp only [h', and_self, ↓reduceIte]
    rw [Set.indicator_of_mem (by exact ⟨h.1, h.2⟩)]; rfl
  · have h' : ¬ (Real.exp v ≤ (n : ℝ) ∧ (n : ℝ) < Real.exp v + Real.exp v * u) :=
      fun h' => h ⟨e2.mp h'.2, e1.mp h'.1⟩
    simp only [h', ↓reduceIte]
    rw [Set.indicator_of_notMem (by intro h''; exact h ⟨h''.1, h''.2⟩)]

private lemma blk5_cpow_eq (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
      1 / (n : ℂ) * Complex.exp (((-(Real.log n * t)) : ℝ) * Complex.I) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hn0]
  have hl : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hn'.le, Complex.ofReal_natCast]
  rw [hl]
  have e : ((Real.log n : ℝ) : ℂ) * (-(1 + (t : ℂ) * Complex.I)) =
      ((-(Real.log n) : ℝ) : ℂ) + ((-(Real.log n * t)) : ℝ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hn']
  push_cast; ring

private lemma blk5_E_shift (L d t : ℝ) :
    blk5_E (L - d) L t = Complex.exp (((-(L * t)) : ℝ) * Complex.I) *
      (Complex.exp (((d * t : ℝ) : ℂ) * Complex.I) - 1) := by
  unfold blk5_E
  rw [mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  push_cast; ring

private def blk5_pc (a : ℕ → ℂ) (Δ u : ℝ) (p : ℕ × Bool) : ℂ :=
  if p.2 then a p.1 / (p.1 : ℂ) else -((u / Δ : ℝ) : ℂ) * (a p.1 / (p.1 : ℂ))

private def blk5_pα (Δ u : ℝ) (p : ℕ × Bool) : ℝ :=
  if p.2 then Real.log p.1 - Real.log (1 + u) else Real.log p.1 - Δ

private def blk5_pβ (p : ℕ × Bool) : ℝ := Real.log p.1

private lemma blk5_G_repr (a : ℕ → ℂ) (Z : ℕ) (Δ u v : ℝ) (hu : 0 ≤ u) :
    blk5_G a Z Δ (Real.exp v) u =
      ∑ p ∈ Finset.Ioc Z (3 * Z) ×ˢ (Finset.univ : Finset Bool),
        blk5_pc a Δ u p * (blk5_ind (blk5_pα Δ u p) (blk5_pβ p) v : ℂ) := by
  have hpos : ∀ n ∈ Finset.Ioc Z (3 * Z), 0 < n := by
    intro n hn; simp only [Finset.mem_Ioc] at hn; omega
  rw [Finset.sum_product]
  simp only [Fintype.sum_bool, blk5_pc, blk5_pα, blk5_pβ, ↓reduceIte, Bool.false_eq_true]
  unfold blk5_G blk5_F
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [blk5_w_exp n (hpos n hn) v u (by linarith)]
  have h2 := blk5_w_exp n (hpos n hn) v (Real.exp Δ - 1) (by linarith [Real.exp_pos Δ])
  rw [show (1 : ℝ) + (Real.exp Δ - 1) = Real.exp Δ by ring, Real.log_exp] at h2
  rw [h2]
  ring

private lemma blk5_G_int (a : ℕ → ℂ) (Z : ℕ) (Δ u : ℝ) (hu : 0 ≤ u) :
    Integrable (fun v => ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2) := by
  refine (blk5_step_int (Finset.Ioc Z (3 * Z) ×ˢ (Finset.univ : Finset Bool))
    (blk5_pc a Δ u) (blk5_pα Δ u) blk5_pβ).congr (ae_of_all _ fun v => ?_)
  simp only
  rw [blk5_G_repr a Z Δ u v hu]

private lemma blk5_G_parseval (a : ℕ → ℂ) (Z : ℕ) (Δ u : ℝ) (hΔ : 0 < Δ) (hu : 0 ≤ u) :
    Integrable (fun t => ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2)) ∧
    2 * π * ∫ v, ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2 =
      ∫ t, ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2) := by
  have hαβ : ∀ p ∈ Finset.Ioc Z (3 * Z) ×ˢ (Finset.univ : Finset Bool),
      blk5_pα Δ u p ≤ blk5_pβ p := by
    intro p _
    simp only [blk5_pα, blk5_pβ]
    split_ifs
    · linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + u)]
    · linarith
  obtain ⟨hI, hEq⟩ := blk5_parseval_step (Finset.Ioc Z (3 * Z) ×ˢ (Finset.univ : Finset Bool))
    (blk5_pc a Δ u) (blk5_pα Δ u) blk5_pβ hαβ
  have hpos : ∀ n ∈ Finset.Ioc Z (3 * Z), 0 < n := by
    intro n hn; simp only [Finset.mem_Ioc] at hn; omega
  have hE : ∀ t, ‖∑ p ∈ Finset.Ioc Z (3 * Z) ×ˢ (Finset.univ : Finset Bool),
      blk5_pc a Δ u p * blk5_E (blk5_pα Δ u p) (blk5_pβ p) t‖ ^ 2 / t ^ 2
      = ‖dpoly a Z t‖ ^ 2 * (‖blk5_Psi u Δ t‖ ^ 2 / t ^ 2) := by
    intro t
    have hsum : ∑ p ∈ Finset.Ioc Z (3 * Z) ×ˢ (Finset.univ : Finset Bool),
        blk5_pc a Δ u p * blk5_E (blk5_pα Δ u p) (blk5_pβ p) t =
        dpoly a Z t * blk5_Psi u Δ t := by
      rw [Finset.sum_product]
      simp only [Fintype.sum_bool, blk5_pc, blk5_pα, blk5_pβ, ↓reduceIte, Bool.false_eq_true]
      unfold dpoly blk5_Psi
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [blk5_E_shift, blk5_E_shift, blk5_cpow_eq n (hpos n hn) t]
      ring
    rw [hsum, norm_mul, mul_pow, mul_div_assoc]
  refine ⟨hI.congr (ae_of_all _ hE), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ hE), hEq]
  congr 2
  funext v
  rw [blk5_G_repr a Z Δ u v hu]

private lemma blk5_G_zero (a : ℕ → ℂ) (Z : ℕ) (Δ y : ℝ) : blk5_G a Z Δ y 0 = 0 := by
  unfold blk5_G blk5_F blk5_w
  simp only [mul_zero, add_zero, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
  refine Finset.sum_eq_zero fun n _ => ?_
  have : ¬ (y ≤ (n : ℝ) ∧ (n : ℝ) < y) := fun h => absurd h.2 (not_lt.mpr h.1)
  simp only [this, ↓reduceIte, Complex.ofReal_zero, mul_zero]

private lemma blk5_G_bound (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (T₀ B κ u Δ : ℝ)
    (hT₀ : 0 < T₀) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (huΔ : u ≤ Δ) (hΔ : 0 < Δ)
    (hRT : u * T₀ ≤ 2)
    (hyp : ∀ T', T₀ ≤ T' → mellinSq a Z T₀ T' ≤ B * (T' * κ + 1)) :
    ∫ v, ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2 ≤
      8 * T₀ * (u ^ 2 + 6 * u * Δ * T₀) ^ 2 + B * (16 * u * κ + 4 * u ^ 2) := by
  rcases eq_or_lt_of_le hu with hu0 | hu0
  · rw [← hu0]
    simp only [blk5_G_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    positivity
  obtain ⟨hI, hEq⟩ := blk5_G_parseval a Z Δ u hΔ hu
  have hR : T₀ ≤ 2 / u := by rw [le_div_iff₀ hu0]; linarith
  have hT := blk5_tint a Z ha T₀ B κ u Δ hT₀ hB hκ hu0 huΔ hR hyp hI
  have h4 : 4 * u ^ 2 * (B * (2 * (2 / u) * κ + 1)) = B * (16 * u * κ + 4 * u ^ 2) := by
    field_simp; ring
  rw [h4] at hT
  have hint0 : 0 ≤ ∫ v, ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2 :=
    integral_nonneg (fun v => by positivity)
  have hpi : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  nlinarith

private lemma blk5_w_nonneg (y L : ℝ) (n : ℕ) : 0 ≤ blk5_w y L n := by
  unfold blk5_w; split_ifs <;> norm_num

private lemma blk5_w_le_one (y L : ℝ) (n : ℕ) : blk5_w y L n ≤ 1 := by
  unfold blk5_w; split_ifs <;> norm_num

private lemma blk5_w_meas2 (n : ℕ) : Measurable (fun p : ℝ × ℝ => blk5_w p.1 p.2 n) := by
  have hs : MeasurableSet ({p : ℝ × ℝ | p.1 ≤ (n : ℝ)} ∩ {p | (n : ℝ) < p.1 + p.2}) :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  have : (fun p : ℝ × ℝ => blk5_w p.1 p.2 n) =
      ({p : ℝ × ℝ | p.1 ≤ (n : ℝ)} ∩ {p | (n : ℝ) < p.1 + p.2}).indicator 1 := by
    funext p
    unfold blk5_w
    split_ifs with h
    · rw [Set.indicator_of_mem (by exact h)]; rfl
    · rw [Set.indicator_of_notMem (by exact h)]
  rw [this]
  exact measurable_one.indicator hs

private lemma blk5_absb (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ∑ n ∈ Finset.Ioc Z (3 * Z), ‖a n / (n : ℂ)‖ ≤ 2 := by
  have hb : ∀ n ∈ Finset.Ioc Z (3 * Z), ‖a n / (n : ℂ)‖ ≤ 1 / ((Z : ℝ) + 1) := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have h1 : ((Z : ℝ) + 1) ≤ n := by exact_mod_cast hn.1
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [ha n]
  calc _ ≤ ∑ n ∈ Finset.Ioc Z (3 * Z), 1 / ((Z : ℝ) + 1) := Finset.sum_le_sum hb
    _ = (2 * Z : ℝ) / ((Z : ℝ) + 1) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have : 3 * Z - Z = 2 * Z := by omega
        rw [this]; push_cast; ring
    _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith

private lemma blk5_F_le (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (y u : ℝ) :
    ‖blk5_F a Z y u‖ ≤ 2 := by
  unfold blk5_F
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans (blk5_absb a Z ha))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (blk5_w_nonneg _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (blk5_w_le_one _ _ _)

private lemma blk5_G_le (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (Δ y u : ℝ) (hΔ : 0 < Δ) :
    ‖blk5_G a Z Δ y u‖ ≤ 2 + 2 * (|u| / Δ) := by
  unfold blk5_G
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hΔ]
  have h1 := blk5_F_le a Z ha y u
  have h2 := blk5_F_le a Z ha y (Real.exp Δ - 1)
  have : 0 ≤ |u| / Δ := by positivity
  nlinarith

private lemma blk5_F_meas2 (a : ℕ → ℂ) (Z : ℕ) :
    Measurable (fun p : ℝ × ℝ => blk5_F a Z p.1 p.2) := by
  unfold blk5_F
  refine Finset.measurable_sum _ fun n _ => ?_
  have h1 : Measurable (fun p : ℝ × ℝ => blk5_w p.1 (p.1 * p.2) n) :=
    (blk5_w_meas2 n).comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd))
  have h2 : Measurable (fun p : ℝ × ℝ => ((blk5_w p.1 (p.1 * p.2) n : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp h1
  exact h2.const_mul (a n / (n : ℂ))

private lemma blk5_F_meas_c (a : ℕ → ℂ) (Z : ℕ) (c : ℝ) :
    Measurable (fun p : ℝ × ℝ => blk5_F a Z p.1 c) := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1, c)) := measurable_fst.prodMk measurable_const
  have h := (blk5_F_meas2 a Z).comp hm
  exact h

private lemma blk5_G_meas2 (a : ℕ → ℂ) (Z : ℕ) (Δ : ℝ) :
    Measurable (fun p : ℝ × ℝ => blk5_G a Z Δ p.1 p.2) := by
  have h0 := blk5_F_meas2 a Z
  have h1 : Measurable (fun p : ℝ × ℝ => ((p.2 / Δ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_snd.div_const _)
  have h2 := blk5_F_meas_c a Z (Real.exp Δ - 1)
  have h3 := h0.sub (h1.mul h2)
  exact h3

/-- Additive window sum of `a` over `y ≤ n < y + L`. -/
private def blk5_Sa (a : ℕ → ℂ) (Z : ℕ) (y L : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc Z (3 * Z), a n * (blk5_w y L n : ℂ)

/-- Additive window sum of `a n / n` over `y ≤ n < y + L`. -/
private def blk5_Sb (a : ℕ → ℂ) (Z : ℕ) (y L : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc Z (3 * Z), a n / (n : ℂ) * (blk5_w y L n : ℂ)

/-- Continuous-variable short-minus-long average. -/
private def blk5_D (a : ℕ → ℂ) (Z h₁ h₂ : ℕ) (y : ℝ) : ℂ :=
  blk5_Sa a Z y h₁ / (h₁ : ℂ) - blk5_Sa a Z y h₂ / (h₂ : ℂ)

private lemma blk5_count (S : Finset ℕ) (y L : ℝ) (hy : 0 ≤ y) (hL : 0 ≤ L) :
    ∑ n ∈ S, blk5_w y L n ≤ L + 1 := by
  have h1 : ∑ n ∈ S, blk5_w y L n =
      ((S.filter (fun n : ℕ => y ≤ (n : ℝ) ∧ (n : ℝ) < y + L)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold blk5_w; split_ifs <;> simp
  rw [h1]
  have hsub : S.filter (fun n : ℕ => y ≤ (n : ℝ) ∧ (n : ℝ) < y + L) ⊆
      Finset.Ico ⌈y⌉₊ ⌈y + L⌉₊ := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    simp only [Finset.mem_Ico]
    exact ⟨Nat.ceil_le.mpr hn.2.1, Nat.lt_ceil.mpr hn.2.2⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hmono : ⌈y⌉₊ ≤ ⌈y + L⌉₊ := Nat.ceil_mono (by linarith)
  have h2 : (((⌈y + L⌉₊ - ⌈y⌉₊ : ℕ)) : ℝ) = (⌈y + L⌉₊ : ℝ) - ⌈y⌉₊ := by
    rw [Nat.cast_sub hmono]
  have h3 : (⌈y + L⌉₊ : ℝ) < y + L + 1 := Nat.ceil_lt_add_one (by linarith)
  have h4 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have h5 : ((S.filter (fun n : ℕ => y ≤ (n : ℝ) ∧ (n : ℝ) < y + L)).card : ℝ) ≤
      ((⌈y + L⌉₊ - ⌈y⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
  rw [h2] at h5
  linarith

private lemma blk5_w_disc (x h n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioc (x : ℝ) (x + 1)) :
    blk5_w y h n = if n ∈ Finset.Ioc x (x + h) then 1 else 0 := by
  have e : (y ≤ (n : ℝ) ∧ (n : ℝ) < y + h) ↔ n ∈ Finset.Ioc x (x + h) := by
    rw [Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (x : ℝ) < n := lt_of_lt_of_le hy.1 h1
      have h4 : (n : ℝ) < (x + 1 + h : ℕ) := by push_cast; linarith [hy.2]
      exact ⟨by exact_mod_cast h3, by have := (Nat.cast_lt (α := ℝ)).mp h4; omega⟩
    · rintro ⟨h1, h2⟩
      have h3 : ((x + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
      have h4 : (n : ℝ) ≤ (x + h : ℕ) := by exact_mod_cast h2
      push_cast at h3 h4
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  unfold blk5_w
  by_cases hc : n ∈ Finset.Ioc x (x + h)
  · simp only [e.mpr hc, and_self, ↓reduceIte, hc]
  · have : ¬ (y ≤ (n : ℝ) ∧ (n : ℝ) < y + h) := fun h' => hc (e.mp h')
    simp only [this, ↓reduceIte, hc]

private lemma blk5_Sa_disc (a : ℕ → ℂ) (Z x h : ℕ) (hx1 : Z ≤ x) (hx2 : x + h ≤ 3 * Z)
    (y : ℝ) (hy : y ∈ Set.Ioc (x : ℝ) (x + 1)) :
    blk5_Sa a Z y h = winSum a x h := by
  unfold blk5_Sa winSum
  have hsub : Finset.Ioc x (x + h) ⊆ Finset.Ioc Z (3 * Z) := by
    intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [blk5_w_disc x h n y hy]; simp only [hn, ↓reduceIte, Complex.ofReal_one, mul_one]
  · intro n _ hn
    rw [blk5_w_disc x h n y hy]; simp only [hn, ↓reduceIte, Complex.ofReal_zero, mul_zero]

private lemma blk5_D_disc (a : ℕ → ℂ) (Z h₁ h₂ x : ℕ) (hh : h₁ ≤ h₂) (hh2 : h₂ ≤ Z)
    (hx1 : Z ≤ x) (hx2 : x ≤ 2 * Z) (y : ℝ) (hy : y ∈ Set.Ioc (x : ℝ) (x + 1)) :
    blk5_D a Z h₁ h₂ y = shortLong a x h₁ h₂ := by
  unfold blk5_D shortLong
  rw [blk5_Sa_disc a Z x h₁ hx1 (by omega) y hy, blk5_Sa_disc a Z x h₂ hx1 (by omega) y hy]

private lemma blk5_w_meas_y (L : ℝ) (n : ℕ) : Measurable (fun y : ℝ => blk5_w y L n) := by
  have hm : Measurable (fun y : ℝ => (y, L)) := measurable_id.prodMk measurable_const
  have h := (blk5_w_meas2 n).comp hm
  exact h

private lemma blk5_w_meas_L (y : ℝ) (n : ℕ) : Measurable (fun L : ℝ => blk5_w y L n) := by
  have hm : Measurable (fun L : ℝ => (y, L)) := measurable_const.prodMk measurable_id
  have h := (blk5_w_meas2 n).comp hm
  exact h

private lemma blk5_Sa_meas (a : ℕ → ℂ) (Z : ℕ) (L : ℝ) :
    Measurable (fun y => blk5_Sa a Z y L) := by
  unfold blk5_Sa
  refine Finset.measurable_sum _ fun n _ => ?_
  have h := (Complex.measurable_ofReal.comp (blk5_w_meas_y L n)).const_mul (a n)
  exact h

private lemma blk5_Sb_meas_L (a : ℕ → ℂ) (Z : ℕ) (y : ℝ) :
    Measurable (fun L => blk5_Sb a Z y L) := by
  unfold blk5_Sb
  refine Finset.measurable_sum _ fun n _ => ?_
  have h := (Complex.measurable_ofReal.comp (blk5_w_meas_L y n)).const_mul (a n / (n : ℂ))
  exact h

private lemma blk5_Sa_le (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (y L : ℝ) :
    ‖blk5_Sa a Z y L‖ ≤ 2 * Z := by
  unfold blk5_Sa
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Ioc Z (3 * Z), ‖a n * (blk5_w y L n : ℂ)‖
      ≤ ∑ n ∈ Finset.Ioc Z (3 * Z), (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (blk5_w_nonneg _ _ _)]
        calc ‖a n‖ * blk5_w y L n ≤ 1 * 1 :=
              mul_le_mul (ha n) (blk5_w_le_one _ _ _) (blk5_w_nonneg _ _ _) zero_le_one
          _ = 1 := one_mul 1
    _ = 2 * Z := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        have : 3 * Z - Z = 2 * Z := by omega
        rw [this]; push_cast; ring

private lemma blk5_Sb_le (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (y L : ℝ) :
    ‖blk5_Sb a Z y L‖ ≤ 2 := by
  unfold blk5_Sb
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans (blk5_absb a Z ha))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (blk5_w_nonneg _ _ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (blk5_w_le_one _ _ _)

private lemma blk5_ii_of (f : ℝ → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable (ae_of_all _ hC)

private lemma blk5_iiR_of (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable (ae_of_all _ hC)

private lemma blk5_D_ii (a : ℕ → ℂ) (Z h₁ h₂ : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (c d : ℝ) :
    IntervalIntegrable (fun y => ‖blk5_D a Z h₁ h₂ y‖ ^ 2) volume c d := by
  have hmeas : Measurable (fun y => ‖blk5_D a Z h₁ h₂ y‖ ^ 2) := by
    unfold blk5_D
    have h := ((blk5_Sa_meas a Z h₁).div_const (h₁ : ℂ)).sub
      ((blk5_Sa_meas a Z h₂).div_const (h₂ : ℂ))
    exact h.norm.pow_const 2
  have hbd : ∀ y, ‖‖blk5_D a Z h₁ h₂ y‖ ^ 2‖ ≤ (4 * Z) ^ 2 := by
    intro y
    rw [Real.norm_of_nonneg (by positivity)]
    have hD : ‖blk5_D a Z h₁ h₂ y‖ ≤ 4 * Z := by
      unfold blk5_D
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      have e1 := blk5_Sa_le a Z ha y h₁
      have e2 := blk5_Sa_le a Z ha y h₂
      have d1 : ‖blk5_Sa a Z y h₁‖ / (h₁ : ℝ) ≤ 2 * Z := by
        rcases Nat.eq_zero_or_pos h₁ with h0 | h0
        · rw [h0]; simp
        · rw [div_le_iff₀ (by exact_mod_cast h0)]
          have : (1 : ℝ) ≤ h₁ := by exact_mod_cast h0
          nlinarith [norm_nonneg (blk5_Sa a Z y h₁)]
      have d2 : ‖blk5_Sa a Z y h₂‖ / (h₂ : ℝ) ≤ 2 * Z := by
        rcases Nat.eq_zero_or_pos h₂ with h0 | h0
        · rw [h0]; simp
        · rw [div_le_iff₀ (by exact_mod_cast h0)]
          have : (1 : ℝ) ≤ h₂ := by exact_mod_cast h0
          nlinarith [norm_nonneg (blk5_Sa a Z y h₂)]
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  exact blk5_iiR_of _ hmeas _ hbd c d

private lemma blk5_disc_int (a : ℕ → ℂ) (Z h₁ h₂ : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hh : h₁ ≤ h₂) (hh2 : h₂ ≤ Z) :
    ∑ x ∈ Finset.Icc Z (2 * Z), ‖shortLong a x h₁ h₂‖ ^ 2 =
      ∫ y in (Z : ℝ)..(2 * Z + 1), ‖blk5_D a Z h₁ h₂ y‖ ^ 2 := by
  have hii : ∀ c d : ℝ, IntervalIntegrable (fun y => ‖blk5_D a Z h₁ h₂ y‖ ^ 2) volume c d :=
    fun c d => blk5_D_ii a Z h₁ h₂ ha c d
  have hpiece : ∀ x ∈ Finset.Icc Z (2 * Z),
      ∫ y in (x : ℝ)..((x : ℝ) + 1), ‖blk5_D a Z h₁ h₂ y‖ ^ 2 = ‖shortLong a x h₁ h₂‖ ^ 2 := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_congr_fun (g := fun _ => ‖shortLong a x h₁ h₂‖ ^ 2) measurableSet_Ioc
        (fun y hy => by rw [blk5_D_disc a Z h₁ h₂ x hh hh2 hx.1 hx.2 y hy]),
      setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
    simp
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun y => ‖blk5_D a Z h₁ h₂ y‖ ^ 2) (a := fun k : ℕ => (Z : ℝ) + k) (n := Z + 1)
    (fun k _ => hii _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at hadj
  have e2 : (Z : ℝ) + ((Z : ℝ) + 1) = 2 * Z + 1 := by ring
  rw [e2] at hadj
  rw [← hadj]
  symm
  apply Finset.sum_nbij' (fun k => Z + k) (fun x => x - Z)
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega
  · intro k _; simp
  · intro x hx; simp only [Finset.mem_Icc] at hx; omega
  · intro k hk
    have := hpiece (Z + k) (by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
    push_cast at this
    rw [← this, add_assoc]

private lemma blk5_ab (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z) (y h : ℝ)
    (hy : (Z : ℝ) ≤ y) (hh : 0 ≤ h) :
    ‖blk5_Sa a Z y h - (y : ℂ) * blk5_Sb a Z y h‖ ≤ h / Z * (h + 1) := by
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  unfold blk5_Sa blk5_Sb
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Ioc Z (3 * Z),
      ‖a n * (blk5_w y h n : ℂ) - (y : ℂ) * (a n / (n : ℂ) * (blk5_w y h n : ℂ))‖ ≤
        h / Z * blk5_w y h n := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnZ : (Z : ℝ) < n := by exact_mod_cast hn.1
    unfold blk5_w
    split_ifs with hw
    · have e : a n * ((1 : ℝ) : ℂ) - (y : ℂ) * (a n / (n : ℂ) * ((1 : ℝ) : ℂ)) =
          a n * (((n - y) / n : ℝ) : ℂ) := by
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        push_cast; field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith [hw.1]) hn0.le), mul_one]
      have h1 : (n - y) / n ≤ h / Z := by
        rw [div_le_div_iff₀ hn0 hZ']
        nlinarith [hw.2, hw.1]
      calc ‖a n‖ * ((n - y) / n) ≤ 1 * (h / Z) :=
            mul_le_mul (ha n) h1 (div_nonneg (by linarith [hw.1]) hn0.le) zero_le_one
        _ = h / Z := one_mul _
    · simp
  calc _ ≤ ∑ n ∈ Finset.Ioc Z (3 * Z), h / Z * blk5_w y h n := Finset.sum_le_sum hterm
    _ = h / Z * ∑ n ∈ Finset.Ioc Z (3 * Z), blk5_w y h n := by rw [Finset.mul_sum]
    _ ≤ h / Z * (h + 1) := by
        apply mul_le_mul_of_nonneg_left (blk5_count _ y h (by linarith) hh)
        positivity

private lemma blk5_ii_on (f : ℝ → ℂ) (hf : Measurable f) (C a b : ℝ) (hab : a ≤ b)
    (hC : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun x hx => hC x ?_
  rw [Set.uIoc_of_le hab] at hx
  exact ⟨hx.1.le, hx.2⟩

private lemma blk5_iiR_on (f : ℝ → ℝ) (hf : Measurable f) (C a b : ℝ) (hab : a ≤ b)
    (hC : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun' hf.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun x hx => hC x ?_
  rw [Set.uIoc_of_le hab] at hx
  exact ⟨hx.1.le, hx.2⟩

private lemma blk5_ite_pos {p : Prop} [Decidable p] (h : p) (x z : ℝ) :
    (if p then x else z) = x := by simp [h]

private lemma blk5_ite_neg {p : Prop} [Decidable p] (h : ¬p) (x z : ℝ) :
    (if p then x else z) = z := by simp [h]

private lemma blk5_split (a : ℕ → ℂ) (Z : ℕ) (y h w : ℝ) (hh : 0 ≤ h) (hw : h ≤ w) :
    blk5_Sb a Z y w - blk5_Sb a Z (y + h) (w - h) = blk5_Sb a Z y h := by
  unfold blk5_Sb
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_sub, ← Complex.ofReal_sub]
  congr 2
  unfold blk5_w
  have e : y + h + (w - h) = y + w := by ring
  rw [e]
  by_cases hq : (n : ℝ) < y + h
  · have hB : ¬ (y + h ≤ (n : ℝ) ∧ (n : ℝ) < y + w) := fun h' => absurd h'.1 (not_le.mpr hq)
    by_cases hp : y ≤ (n : ℝ)
    · have hA : y ≤ (n : ℝ) ∧ (n : ℝ) < y + w := ⟨hp, by linarith⟩
      have hC : y ≤ (n : ℝ) ∧ (n : ℝ) < y + h := ⟨hp, hq⟩
      rw [blk5_ite_pos hA, blk5_ite_neg hB, blk5_ite_pos hC]; norm_num
    · have hA : ¬ (y ≤ (n : ℝ) ∧ (n : ℝ) < y + w) := fun h' => hp h'.1
      have hC : ¬ (y ≤ (n : ℝ) ∧ (n : ℝ) < y + h) := fun h' => hp h'.1
      rw [blk5_ite_neg hA, blk5_ite_neg hB, blk5_ite_neg hC]; norm_num
  · have hC : ¬ (y ≤ (n : ℝ) ∧ (n : ℝ) < y + h) := fun h' => hq h'.2
    have hq' : y + h ≤ (n : ℝ) := not_lt.mp hq
    by_cases hr : (n : ℝ) < y + w
    · have hA : y ≤ (n : ℝ) ∧ (n : ℝ) < y + w := ⟨by linarith, hr⟩
      have hB : y + h ≤ (n : ℝ) ∧ (n : ℝ) < y + w := ⟨hq', hr⟩
      rw [blk5_ite_pos hA, blk5_ite_pos hB, blk5_ite_neg hC]; norm_num
    · have hA : ¬ (y ≤ (n : ℝ) ∧ (n : ℝ) < y + w) := fun h' => hr h'.2
      have hB : ¬ (y + h ≤ (n : ℝ) ∧ (n : ℝ) < y + w) := fun h' => hr h'.2
      rw [blk5_ite_neg hA, blk5_ite_neg hB, blk5_ite_neg hC]; norm_num

private lemma blk5_mr (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (y h : ℝ) (hh : 0 < h) :
    ((2 * h : ℝ) : ℂ) * blk5_Sb a Z y h =
      (∫ w in h..3 * h, blk5_Sb a Z y w) - ∫ w in h..3 * h, blk5_Sb a Z (y + h) (w - h) := by
  have hi1 : IntervalIntegrable (fun w => blk5_Sb a Z y w) volume h (3 * h) :=
    blk5_ii_of _ (blk5_Sb_meas_L a Z y) 2 (blk5_Sb_le a Z ha y) _ _
  have hm2 : Measurable (fun w => blk5_Sb a Z (y + h) (w - h)) := by
    have h' := (blk5_Sb_meas_L a Z (y + h)).comp (measurable_id.sub_const h)
    exact h'
  have hi2 : IntervalIntegrable (fun w => blk5_Sb a Z (y + h) (w - h)) volume h (3 * h) :=
    blk5_ii_of _ hm2 2 (fun w => blk5_Sb_le a Z ha _ _) _ _
  rw [← intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_congr (g := fun _ => blk5_Sb a Z y h) (fun w hw => by
      rw [Set.uIcc_of_le (by linarith)] at hw
      exact blk5_split a Z y h w hh.le hw.1),
    intervalIntegral.integral_const]
  rw [Complex.real_smul]
  push_cast; ring

/-- The first long-average integral `∫_h^{3h} G(y, w/y) dw`. -/
private def blk5_H1 (a : ℕ → ℂ) (Z : ℕ) (Δ y h : ℝ) : ℂ :=
  ∫ w in h..3 * h, blk5_G a Z Δ y (w / y)

/-- The second long-average integral `∫_h^{3h} G(y+h, (w-h)/(y+h)) dw`. -/
private def blk5_H2 (a : ℕ → ℂ) (Z : ℕ) (Δ y h : ℝ) : ℂ :=
  ∫ w in h..3 * h, blk5_G a Z Δ (y + h) ((w - h) / (y + h))

private lemma blk5_Sb_G (a : ℕ → ℂ) (Z : ℕ) (Δ y w : ℝ) (hy : y ≠ 0) :
    blk5_Sb a Z y w = blk5_G a Z Δ y (w / y) +
      ((w / y / Δ : ℝ) : ℂ) * blk5_F a Z y (Real.exp Δ - 1) := by
  unfold blk5_G
  have e : y * (w / y) = w := by field_simp
  have : blk5_F a Z y (w / y) = blk5_Sb a Z y w := by
    unfold blk5_F blk5_Sb
    simp only [e]
  rw [this]; ring

private lemma blk5_G_ii (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (Δ : ℝ) (hΔ : 0 < Δ)
    (y c d : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ) (hcd : c ≤ d) (K : ℝ)
    (hK : ∀ w ∈ Set.Icc c d, |φ w| ≤ K) :
    IntervalIntegrable (fun w => blk5_G a Z Δ y (φ w)) volume c d ∧
    IntervalIntegrable (fun w => ‖blk5_G a Z Δ y (φ w)‖ ^ 2) volume c d := by
  have hm : Measurable (fun w => blk5_G a Z Δ y (φ w)) := by
    have hp : Measurable (fun w : ℝ => (y, φ w)) := measurable_const.prodMk hφ
    have h' := (blk5_G_meas2 a Z Δ).comp hp
    exact h'
  have hb : ∀ w ∈ Set.Icc c d, ‖blk5_G a Z Δ y (φ w)‖ ≤ 2 + 2 * (K / Δ) := by
    intro w hw
    refine (blk5_G_le a Z ha Δ y (φ w) hΔ).trans ?_
    have := hK w hw
    have : |φ w| / Δ ≤ K / Δ := div_le_div_of_nonneg_right this hΔ.le
    linarith
  refine ⟨blk5_ii_on _ hm _ c d hcd hb,
    blk5_iiR_on _ (hm.norm.pow_const 2) ((2 + 2 * (K / Δ)) ^ 2) c d hcd ?_⟩
  intro w hw
  rw [Real.norm_of_nonneg (by positivity)]
  have h0 : 0 ≤ ‖blk5_G a Z Δ y (φ w)‖ := norm_nonneg _
  exact pow_le_pow_left₀ h0 (hb w hw) 2

private lemma blk5_int_lin (h c : ℝ) :
    ∫ w in h..3 * h, (((w - c) / 1 : ℝ) : ℂ) = (((3 * h - c) ^ 2 - (h - c) ^ 2) / 2 : ℝ) := by
  rw [intervalIntegral.integral_ofReal]
  congr 1
  simp only [div_one]
  rw [intervalIntegral.integral_comp_sub_right (fun w => w) c, integral_id]

private lemma blk5_int_Sb1 (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (Δ y h : ℝ)
    (hy : 0 < y) (hh : 0 < h) (hΔ : 0 < Δ) :
    ∫ w in h..3 * h, blk5_Sb a Z y w =
      blk5_H1 a Z Δ y h + ((4 * h ^ 2 / (y * Δ) : ℝ) : ℂ) * blk5_F a Z y (Real.exp Δ - 1) := by
  have e : ∀ w, blk5_Sb a Z y w = blk5_G a Z Δ y (w / y) +
      ((w / y / Δ : ℝ) : ℂ) * blk5_F a Z y (Real.exp Δ - 1) :=
    fun w => blk5_Sb_G a Z Δ y w hy.ne'
  simp_rw [e]
  have hG := (blk5_G_ii a Z ha Δ hΔ y h (3 * h) (fun w => w / y) (measurable_id.div_const y)
    (by linarith) (3 * h / y) (fun w hw => by
      rw [abs_of_nonneg (div_nonneg (by linarith [hw.1]) hy.le)]
      exact div_le_div_of_nonneg_right hw.2 hy.le)).1
  have hL : IntervalIntegrable (fun w => ((w / y / Δ : ℝ) : ℂ) *
      blk5_F a Z y (Real.exp Δ - 1)) volume h (3 * h) := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp ((continuous_id.div_const y).div_const Δ)).mul
      continuous_const
  rw [intervalIntegral.integral_add hG hL, intervalIntegral.integral_mul_const]
  unfold blk5_H1
  congr 2
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have : (fun w : ℝ => w / y / Δ) = fun w => w * (1 / (y * Δ)) := by funext w; field_simp
  rw [this, intervalIntegral.integral_mul_const, integral_id]
  field_simp; ring

private lemma blk5_int_Sb2 (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (Δ y h : ℝ)
    (hy : 0 < y) (hh : 0 < h) (hΔ : 0 < Δ) :
    ∫ w in h..3 * h, blk5_Sb a Z (y + h) (w - h) =
      blk5_H2 a Z Δ y h + ((2 * h ^ 2 / ((y + h) * Δ) : ℝ) : ℂ) *
        blk5_F a Z (y + h) (Real.exp Δ - 1) := by
  have hyh : 0 < y + h := by linarith
  have e : ∀ w, blk5_Sb a Z (y + h) (w - h) = blk5_G a Z Δ (y + h) ((w - h) / (y + h)) +
      (((w - h) / (y + h) / Δ : ℝ) : ℂ) * blk5_F a Z (y + h) (Real.exp Δ - 1) :=
    fun w => blk5_Sb_G a Z Δ (y + h) (w - h) hyh.ne'
  simp_rw [e]
  have hG := (blk5_G_ii a Z ha Δ hΔ (y + h) h (3 * h) (fun w => (w - h) / (y + h))
    ((measurable_id.sub_const h).div_const (y + h)) (by linarith) (2 * h / (y + h))
    (fun w hw => by
      rw [abs_of_nonneg (div_nonneg (by linarith [hw.1]) hyh.le)]
      exact div_le_div_of_nonneg_right (by linarith [hw.2]) hyh.le)).1
  have hL : IntervalIntegrable (fun w => (((w - h) / (y + h) / Δ : ℝ) : ℂ) *
      blk5_F a Z (y + h) (Real.exp Δ - 1)) volume h (3 * h) := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp (((continuous_id.sub continuous_const).div_const
      (y + h)).div_const Δ)).mul continuous_const
  rw [intervalIntegral.integral_add hG hL, intervalIntegral.integral_mul_const]
  unfold blk5_H2
  congr 2
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have : (fun w : ℝ => (w - h) / (y + h) / Δ) = fun w => (w - h) * (1 / ((y + h) * Δ)) := by
    funext w; field_simp
  rw [this, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right (fun w => w) h, integral_id]
  field_simp; ring

private lemma blk5_decomp (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (Δ y h₁ h₂ : ℝ)
    (hy : 0 < y) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hΔ : 0 < Δ) :
    (y : ℂ) * (blk5_Sb a Z y h₁ / (h₁ : ℂ) - blk5_Sb a Z y h₂ / (h₂ : ℂ)) =
      ((y / (2 * h₁ ^ 2) : ℝ) : ℂ) * (blk5_H1 a Z Δ y h₁ - blk5_H2 a Z Δ y h₁) -
      ((y / (2 * h₂ ^ 2) : ℝ) : ℂ) * (blk5_H1 a Z Δ y h₂ - blk5_H2 a Z Δ y h₂) +
      ((y / Δ : ℝ) : ℂ) * (blk5_F a Z (y + h₂) (Real.exp Δ - 1) / ((y + h₂ : ℝ) : ℂ) -
        blk5_F a Z (y + h₁) (Real.exp Δ - 1) / ((y + h₁ : ℝ) : ℂ)) := by
  have e1 := blk5_mr a Z ha y h₁ hh₁
  have e2 := blk5_mr a Z ha y h₂ hh₂
  rw [blk5_int_Sb1 a Z ha Δ y h₁ hy hh₁ hΔ, blk5_int_Sb2 a Z ha Δ y h₁ hy hh₁ hΔ] at e1
  rw [blk5_int_Sb1 a Z ha Δ y h₂ hy hh₂ hΔ, blk5_int_Sb2 a Z ha Δ y h₂ hy hh₂ hΔ] at e2
  generalize blk5_Sb a Z y h₁ = S₁ at e1 ⊢
  generalize blk5_Sb a Z y h₂ = S₂ at e2 ⊢
  generalize blk5_H1 a Z Δ y h₁ = A₁ at e1 ⊢
  generalize blk5_H2 a Z Δ y h₁ = B₁ at e1 ⊢
  generalize blk5_H1 a Z Δ y h₂ = A₂ at e2 ⊢
  generalize blk5_H2 a Z Δ y h₂ = B₂ at e2 ⊢
  generalize blk5_F a Z y (Real.exp Δ - 1) = L at e1 e2 ⊢
  generalize blk5_F a Z (y + h₁) (Real.exp Δ - 1) = L₁ at e1 ⊢
  generalize blk5_F a Z (y + h₂) (Real.exp Δ - 1) = L₂ at e2 ⊢
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1' : (h₁ : ℂ) ≠ 0 := by exact_mod_cast hh₁.ne'
  have h2' : (h₂ : ℂ) ≠ 0 := by exact_mod_cast hh₂.ne'
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hyh1 : (y : ℂ) + h₁ ≠ 0 := by exact_mod_cast (by linarith : y + h₁ ≠ 0)
  have hyh2 : (y : ℂ) + h₂ ≠ 0 := by exact_mod_cast (by linarith : y + h₂ ≠ 0)
  push_cast at e1 e2 ⊢
  have hS1 : S₁ = (A₁ + 4 * h₁ ^ 2 / (y * Δ) * L - (B₁ + 2 * h₁ ^ 2 / ((y + h₁) * Δ) * L₁)) /
      (2 * h₁) := by
    rw [eq_div_iff (by simp [h1'])]; rw [← e1]; ring
  have hS2 : S₂ = (A₂ + 4 * h₂ ^ 2 / (y * Δ) * L - (B₂ + 2 * h₂ ^ 2 / ((y + h₂) * Δ) * L₂)) /
      (2 * h₂) := by
    rw [eq_div_iff (by simp [h2'])]; rw [← e2]; ring
  rw [hS1, hS2]
  field_simp
  ring

private lemma blk5_ind_diff (x p₁ p₂ q₁ q₂ : ℝ) (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    |(if p₂ ≤ x ∧ x < q₂ then (1 : ℝ) else 0) - (if p₁ ≤ x ∧ x < q₁ then 1 else 0)| ≤
      (if p₁ ≤ x ∧ x < p₂ then 1 else 0) + (if q₁ ≤ x ∧ x < q₂ then 1 else 0) := by
  have n1 : 0 ≤ (if p₁ ≤ x ∧ x < p₂ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have n2 : 0 ≤ (if q₁ ≤ x ∧ x < q₂ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases h2 : p₂ ≤ x ∧ x < q₂ <;> by_cases h1 : p₁ ≤ x ∧ x < q₁
  · rw [blk5_ite_pos h2, blk5_ite_pos h1, sub_self, abs_zero]; linarith
  · have hq1 : q₁ ≤ x := by
      by_contra hc
      exact h1 ⟨le_trans hp h2.1, lt_of_not_ge hc⟩
    rw [blk5_ite_pos h2, blk5_ite_neg h1, blk5_ite_pos (⟨hq1, h2.2⟩ : q₁ ≤ x ∧ x < q₂),
      sub_zero, abs_one]
    linarith
  · have hp2 : x < p₂ := by
      by_contra hc
      exact h2 ⟨le_of_not_gt hc, lt_of_lt_of_le h1.2 hq⟩
    rw [blk5_ite_neg h2, blk5_ite_pos h1, blk5_ite_pos (⟨h1.1, hp2⟩ : p₁ ≤ x ∧ x < p₂),
      zero_sub, abs_neg, abs_one]
    linarith
  · rw [blk5_ite_neg h2, blk5_ite_neg h1, sub_self, abs_zero]; linarith

private lemma blk5_absb1 (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z) (n : ℕ)
    (hn : n ∈ Finset.Ioc Z (3 * Z)) : ‖a n / (n : ℂ)‖ ≤ 1 / Z := by
  simp only [Finset.mem_Ioc] at hn
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have h1 : (Z : ℝ) ≤ n := by exact_mod_cast hn.1.le
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ (by linarith) hZ']
  nlinarith [ha n]

private lemma blk5_Lam_diff (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z)
    (Δ Y₁ Y₂ : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hY₁ : 0 ≤ Y₁) (hY : Y₁ ≤ Y₂) :
    ‖blk5_F a Z Y₂ (Real.exp Δ - 1) - blk5_F a Z Y₁ (Real.exp Δ - 1)‖ ≤
      (4 * (Y₂ - Y₁) + 2) / Z := by
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have he : Real.exp Δ ≤ 3 := by
    have := Real.abs_exp_sub_one_le (x := Δ) (by rw [abs_of_pos hΔ]; exact hΔ1)
    rw [abs_of_pos hΔ] at this
    have := le_abs_self (Real.exp Δ - 1)
    linarith
  have he1 : 1 ≤ Real.exp Δ := Real.one_le_exp hΔ.le
  unfold blk5_F
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Ioc Z (3 * Z),
      ‖a n / (n : ℂ) * (blk5_w Y₂ (Y₂ * (Real.exp Δ - 1)) n : ℂ) -
        a n / (n : ℂ) * (blk5_w Y₁ (Y₁ * (Real.exp Δ - 1)) n : ℂ)‖ ≤
        (1 / Z) * (blk5_w Y₁ (Y₂ - Y₁) n +
          blk5_w (Y₁ * Real.exp Δ) ((Y₂ - Y₁) * Real.exp Δ) n) := by
    intro n hn
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hb := blk5_absb1 a Z ha hZ n hn
    have hd : |blk5_w Y₂ (Y₂ * (Real.exp Δ - 1)) n - blk5_w Y₁ (Y₁ * (Real.exp Δ - 1)) n| ≤
        blk5_w Y₁ (Y₂ - Y₁) n + blk5_w (Y₁ * Real.exp Δ) ((Y₂ - Y₁) * Real.exp Δ) n := by
      unfold blk5_w
      have e1 : Y₂ + Y₂ * (Real.exp Δ - 1) = Y₂ * Real.exp Δ := by ring
      have e2 : Y₁ + Y₁ * (Real.exp Δ - 1) = Y₁ * Real.exp Δ := by ring
      have e3 : Y₁ + (Y₂ - Y₁) = Y₂ := by ring
      have e4 : Y₁ * Real.exp Δ + (Y₂ - Y₁) * Real.exp Δ = Y₂ * Real.exp Δ := by ring
      rw [e1, e2, e3, e4]
      exact blk5_ind_diff (n : ℝ) Y₁ Y₂ (Y₁ * Real.exp Δ) (Y₂ * Real.exp Δ) hY
        (mul_le_mul_of_nonneg_right hY (by linarith))
    exact mul_le_mul hb hd (abs_nonneg _) (by positivity)
  calc _ ≤ ∑ n ∈ Finset.Ioc Z (3 * Z), (1 / (Z : ℝ)) * (blk5_w Y₁ (Y₂ - Y₁) n +
          blk5_w (Y₁ * Real.exp Δ) ((Y₂ - Y₁) * Real.exp Δ) n) := Finset.sum_le_sum hterm
    _ = (1 / (Z : ℝ)) * (∑ n ∈ Finset.Ioc Z (3 * Z), blk5_w Y₁ (Y₂ - Y₁) n +
          ∑ n ∈ Finset.Ioc Z (3 * Z), blk5_w (Y₁ * Real.exp Δ) ((Y₂ - Y₁) * Real.exp Δ) n) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (1 / (Z : ℝ)) * ((Y₂ - Y₁ + 1) + ((Y₂ - Y₁) * Real.exp Δ + 1)) := by
        gcongr
        · exact blk5_count _ _ _ hY₁ (by linarith)
        · exact blk5_count _ _ _ (by positivity) (by nlinarith)
    _ ≤ (4 * (Y₂ - Y₁) + 2) / Z := by
        rw [div_eq_mul_one_div (4 * (Y₂ - Y₁) + 2), mul_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith

private lemma blk5_low (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z) (Δ y h₁ h₂ : ℝ)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hy : (Z : ℝ) ≤ y) (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂)
    (hh₂ : 1 ≤ h₂) :
    ‖((y / Δ : ℝ) : ℂ) * (blk5_F a Z (y + h₂) (Real.exp Δ - 1) / ((y + h₂ : ℝ) : ℂ) -
        blk5_F a Z (y + h₁) (Real.exp Δ - 1) / ((y + h₁ : ℝ) : ℂ))‖ ≤ 8 * h₂ / (Δ * Z) := by
  have hZ' : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hy0 : 0 < y := by linarith
  have hY₁ : 0 < y + h₁ := by linarith
  have hY₂ : 0 < y + h₂ := by linarith
  have hd := blk5_Lam_diff a Z ha hZ Δ (y + h₁) (y + h₂) hΔ hΔ1 hY₁.le (by linarith)
  have hL₁ := blk5_F_le a Z ha (y + h₁) (Real.exp Δ - 1)
  generalize blk5_F a Z (y + h₁) (Real.exp Δ - 1) = L₁ at hd hL₁ ⊢
  generalize blk5_F a Z (y + h₂) (Real.exp Δ - 1) = L₂ at hd ⊢
  have e : L₂ / ((y + h₂ : ℝ) : ℂ) - L₁ / ((y + h₁ : ℝ) : ℂ) =
      (L₂ - L₁) / ((y + h₂ : ℝ) : ℂ) + L₁ * ((1 / (y + h₂) - 1 / (y + h₁) : ℝ) : ℂ) := by
    have h1 : ((y : ℂ) + h₁) ≠ 0 := by exact_mod_cast hY₁.ne'
    have h2 : ((y : ℂ) + h₂) ≠ 0 := by exact_mod_cast hY₂.ne'
    push_cast
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hab : |1 / (y + h₂) - 1 / (y + h₁)| = (h₂ - h₁) / ((y + h₁) * (y + h₂)) := by
    rw [abs_of_nonpos (by
      rw [sub_nonpos]; exact one_div_le_one_div_of_le hY₁ (by linarith))]
    field_simp; ring
  have hn : ‖(L₂ - L₁) / ((y + h₂ : ℝ) : ℂ) + L₁ * ((1 / (y + h₂) - 1 / (y + h₁) : ℝ) : ℂ)‖ ≤
      ((4 * (y + h₂ - (y + h₁)) + 2) / Z) / (y + h₂) +
        2 * ((h₂ - h₁) / ((y + h₁) * (y + h₂))) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY₂]
      exact div_le_div_of_nonneg_right hd hY₂.le
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hab]
      exact mul_le_mul_of_nonneg_right hL₁ (by
        apply div_nonneg (by linarith) (by positivity))
  have t1 : y / Δ * (((4 * (y + h₂ - (y + h₁)) + 2) / Z) / (y + h₂)) ≤
      (4 * h₂ + 2) / (Δ * Z) := by
    have e2 : y / Δ * (((4 * (y + h₂ - (y + h₁)) + 2) / Z) / (y + h₂)) =
        (y / (y + h₂)) * ((4 * (h₂ - h₁) + 2) / (Δ * Z)) := by field_simp; ring
    rw [e2]
    have hr : y / (y + h₂) ≤ 1 := (div_le_one hY₂).mpr (by linarith)
    have hq : (4 * (h₂ - h₁) + 2) / (Δ * Z) ≤ (4 * h₂ + 2) / (Δ * Z) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h0 : 0 ≤ (4 * (h₂ - h₁) + 2) / (Δ * Z) := div_nonneg (by linarith) (by positivity)
    calc y / (y + h₂) * ((4 * (h₂ - h₁) + 2) / (Δ * Z)) ≤
        1 * ((4 * (h₂ - h₁) + 2) / (Δ * Z)) := mul_le_mul_of_nonneg_right hr h0
      _ ≤ (4 * h₂ + 2) / (Δ * Z) := by rw [one_mul]; exact hq
  have t2 : y / Δ * (2 * ((h₂ - h₁) / ((y + h₁) * (y + h₂)))) ≤ 2 * h₂ / (Δ * Z) := by
    have e2 : y / Δ * (2 * ((h₂ - h₁) / ((y + h₁) * (y + h₂)))) =
        (2 / Δ) * (y * (h₂ - h₁) / ((y + h₁) * (y + h₂))) := by field_simp
    have e3 : 2 * h₂ / (Δ * Z) = (2 / Δ) * (h₂ / Z) := by field_simp
    rw [e2, e3]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : y * Z ≤ (y + h₁) * (y + h₂) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ h₂),
      mul_nonneg (mul_nonneg hy0.le hh₁) (by linarith : (0:ℝ) ≤ Z)]
  have hmul : y / Δ * ‖(L₂ - L₁) / ((y + h₂ : ℝ) : ℂ) +
      L₁ * ((1 / (y + h₂) - 1 / (y + h₁) : ℝ) : ℂ)‖ ≤ y / Δ * (((4 * (y + h₂ - (y + h₁)) + 2) / Z) /
        (y + h₂) + 2 * ((h₂ - h₁) / ((y + h₁) * (y + h₂)))) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hfin : (4 * h₂ + 2) / (Δ * Z) + 2 * h₂ / (Δ * Z) ≤ 8 * h₂ / (Δ * Z) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [mul_add (y / Δ) (((4 * (y + h₂ - (y + h₁)) + 2) / Z) / (y + h₂))
    (2 * ((h₂ - h₁) / ((y + h₁) * (y + h₂))))]

private lemma blk5_cs (f : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) (hfi : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume a b) :
    ‖∫ x in a..b, f x‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖f x‖ ^ 2 := by
  have h1 : ‖∫ x in a..b, f x‖ ≤ ∫ x in a..b, ‖f x‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have hn : IntervalIntegrable (fun x => ‖f x‖) volume a b := hfi.norm
  have hm0 : 0 ≤ ∫ x in a..b, ‖f x‖ := intervalIntegral.integral_nonneg hab (fun x _ => norm_nonneg _)
  have h2 : 0 ≤ ∫ x in a..b, (‖f x‖ * (b - a) - ∫ x in a..b, ‖f x‖) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  generalize hm : (∫ x in a..b, ‖f x‖) = m at h1 hm0 h2
  have h3 : ∫ x in a..b, (‖f x‖ * (b - a) - m) ^ 2 =
      (b - a) ^ 2 * (∫ x in a..b, ‖f x‖ ^ 2) - (b - a) * m ^ 2 := by
    have e : ∀ x, (‖f x‖ * (b - a) - m) ^ 2 =
        (b - a) ^ 2 * ‖f x‖ ^ 2 + ((-(2 * (b - a) * m)) * ‖f x‖ + m ^ 2) := fun x => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (hf2.const_mul _) ((hn.const_mul _).add intervalIntegrable_const),
      intervalIntegral.integral_add (hn.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hm]
    simp only [smul_eq_mul]
    ring
  rw [h3] at h2
  rcases eq_or_lt_of_le hab with hab' | hab'
  · subst hab'; simp
  · have hpos : 0 < b - a := by linarith
    have h4 : m ^ 2 ≤ (b - a) * ∫ x in a..b, ‖f x‖ ^ 2 := by nlinarith
    have h5 : ‖∫ x in a..b, f x‖ ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith

private lemma blk5_H1_bound (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z) (Δ y h : ℝ)
    (hΔ : 0 < Δ) (hy : (Z : ℝ) ≤ y) (hh : 0 < h) :
    ‖((y / (2 * h ^ 2) : ℝ) : ℂ) * blk5_H1 a Z Δ y h‖ ^ 2 ≤
      y ^ 3 / (2 * h ^ 3) * ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ y u‖ ^ 2 := by
  have hZ' : (0:ℝ) < Z := by exact_mod_cast hZ
  have hy0 : 0 < y := by linarith
  obtain ⟨hGi, hGi2⟩ := blk5_G_ii a Z ha Δ hΔ y h (3 * h) (fun w => w / y)
    (measurable_id.div_const y) (by linarith) (3 * h / y) (fun w hw => by
      rw [abs_of_nonneg (div_nonneg (by linarith [hw.1]) hy0.le)]
      exact div_le_div_of_nonneg_right hw.2 hy0.le)
  have hcs := blk5_cs (fun w => blk5_G a Z Δ y (w / y)) h (3 * h) (by linarith) hGi hGi2
  have hsub : ∫ w in h..3 * h, ‖blk5_G a Z Δ y (w / y)‖ ^ 2 =
      y * ∫ u in h / y..3 * h / y, ‖blk5_G a Z Δ y u‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_div (fun u => ‖blk5_G a Z Δ y u‖ ^ 2) hy0.ne', smul_eq_mul]
  have hU := blk5_G_ii a Z ha Δ hΔ y 0 (3 * h / Z) id measurable_id (by positivity) (3 * h / Z)
    (fun u hu => by simp only [id]; rw [abs_of_nonneg hu.1]; exact hu.2)
  have hmono : ∫ u in h / y..3 * h / y, ‖blk5_G a Z Δ y u‖ ^ 2 ≤
      ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ y u‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hy0.le)
      (div_le_div_of_nonneg_left (by linarith) hZ' hy)
      (ae_of_all _ fun u => by simp only [Pi.zero_apply]; positivity) hU.2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold blk5_H1
  rw [hsub] at hcs
  have hJ0 : 0 ≤ ∫ u in h / y..3 * h / y, ‖blk5_G a Z Δ y u‖ ^ 2 :=
    intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right (by linarith) hy0.le)
      (fun u _ => by positivity)
  calc (y / (2 * h ^ 2)) ^ 2 * ‖∫ w in h..3 * h, blk5_G a Z Δ y (w / y)‖ ^ 2
      ≤ (y / (2 * h ^ 2)) ^ 2 * ((3 * h - h) * (y * ∫ u in h / y..3 * h / y,
          ‖blk5_G a Z Δ y u‖ ^ 2)) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = y ^ 3 / (2 * h ^ 3) * ∫ u in h / y..3 * h / y, ‖blk5_G a Z Δ y u‖ ^ 2 := by
        field_simp; ring
    _ ≤ y ^ 3 / (2 * h ^ 3) * ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ y u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

private lemma blk5_H2_bound (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z) (Δ y h : ℝ)
    (hΔ : 0 < Δ) (hy : (Z : ℝ) ≤ y) (hh : 0 < h) :
    ‖((y / (2 * h ^ 2) : ℝ) : ℂ) * blk5_H2 a Z Δ y h‖ ^ 2 ≤
      (y + h) ^ 3 / (2 * h ^ 3) * ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + h) u‖ ^ 2 := by
  have hZ' : (0:ℝ) < Z := by exact_mod_cast hZ
  have hy0 : 0 < y := by linarith
  have hyh : 0 < y + h := by linarith
  obtain ⟨hGi, hGi2⟩ := blk5_G_ii a Z ha Δ hΔ (y + h) h (3 * h) (fun w => (w - h) / (y + h))
    ((measurable_id.sub_const h).div_const (y + h)) (by linarith) (2 * h / (y + h))
    (fun w hw => by
      rw [abs_of_nonneg (div_nonneg (by linarith [hw.1]) hyh.le)]
      exact div_le_div_of_nonneg_right (by linarith [hw.2]) hyh.le)
  have hcs := blk5_cs (fun w => blk5_G a Z Δ (y + h) ((w - h) / (y + h))) h (3 * h)
    (by linarith) hGi hGi2
  have hsub : ∫ w in h..3 * h, ‖blk5_G a Z Δ (y + h) ((w - h) / (y + h))‖ ^ 2 =
      (y + h) * ∫ u in (0:ℝ)..2 * h / (y + h), ‖blk5_G a Z Δ (y + h) u‖ ^ 2 := by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun x => ‖blk5_G a Z Δ (y + h) (x / (y + h))‖ ^ 2) (a := h) (b := 3 * h) h
    rw [h1, show h - h = (0:ℝ) by ring, show 3 * h - h = 2 * h by ring,
      intervalIntegral.integral_comp_div (fun u => ‖blk5_G a Z Δ (y + h) u‖ ^ 2) hyh.ne',
      smul_eq_mul, zero_div]
  have hU := blk5_G_ii a Z ha Δ hΔ (y + h) 0 (3 * h / Z) id measurable_id (by positivity)
    (3 * h / Z) (fun u hu => by simp only [id]; rw [abs_of_nonneg hu.1]; exact hu.2)
  have hle : 2 * h / (y + h) ≤ 3 * h / Z := by
    rw [div_le_div_iff₀ hyh hZ']; nlinarith
  have hmono : ∫ u in (0:ℝ)..2 * h / (y + h), ‖blk5_G a Z Δ (y + h) u‖ ^ 2 ≤
      ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + h) u‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl (by positivity) hle
      (ae_of_all _ fun u => by simp only [Pi.zero_apply]; positivity) hU.2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold blk5_H2
  rw [hsub] at hcs
  have hJ0 : 0 ≤ ∫ u in (0:ℝ)..2 * h / (y + h), ‖blk5_G a Z Δ (y + h) u‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun u _ => by positivity)
  calc (y / (2 * h ^ 2)) ^ 2 * ‖∫ w in h..3 * h, blk5_G a Z Δ (y + h) ((w - h) / (y + h))‖ ^ 2
      ≤ (y / (2 * h ^ 2)) ^ 2 * ((3 * h - h) * ((y + h) * ∫ u in (0:ℝ)..2 * h / (y + h),
          ‖blk5_G a Z Δ (y + h) u‖ ^ 2)) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = y ^ 2 * (y + h) / (2 * h ^ 3) * ∫ u in (0:ℝ)..2 * h / (y + h),
          ‖blk5_G a Z Δ (y + h) u‖ ^ 2 := by field_simp; ring
    _ ≤ (y + h) ^ 3 / (2 * h ^ 3) * ∫ u in (0:ℝ)..2 * h / (y + h),
          ‖blk5_G a Z Δ (y + h) u‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hJ0
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : y ^ 2 ≤ (y + h) ^ 2 := pow_le_pow_left₀ hy0.le (by linarith) 2
        calc y ^ 2 * (y + h) ≤ (y + h) ^ 2 * (y + h) := mul_le_mul_of_nonneg_right h1 hyh.le
          _ = (y + h) ^ 3 := by ring
    _ ≤ (y + h) ^ 3 / (2 * h ^ 3) * ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + h) u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

private lemma blk5_ylog (g : ℝ → ℝ) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun v => g (Real.exp v))) (Y₁ Y₂ : ℝ) (hY₁ : 0 < Y₁) (hY : Y₁ ≤ Y₂) :
    ∫ y in Y₁..Y₂, y ^ 3 * g y ≤ Y₂ ^ 4 * ∫ v, g (Real.exp v) := by
  have hIoi : IntegrableOn (fun y : ℝ => y⁻¹ * g y) (Set.Ioi 0) := by
    have h := (integrableOn_comp_log_Ioi_zero (fun v => g (Real.exp v))).mpr hgi
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, Real.exp_log (show (0:ℝ) < y from hy)]
  have heq : ∫ y in Set.Ioi 0, y⁻¹ * g y = ∫ v, g (Real.exp v) := by
    rw [← integral_comp_log_Ioi_zero (fun v => g (Real.exp v))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    simp only [smul_eq_mul, Real.exp_log (show (0:ℝ) < y from hy)]
  have hsub : Set.Ioc Y₁ Y₂ ⊆ Set.Ioi 0 := fun y hy => lt_trans hY₁ hy.1
  rw [intervalIntegral.integral_of_le hY]
  calc ∫ y in Set.Ioc Y₁ Y₂, y ^ 3 * g y ≤ ∫ y in Set.Ioc Y₁ Y₂, Y₂ ^ 4 * (y⁻¹ * g y) := by
        apply integral_mono_of_nonneg
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have : 0 < y := lt_trans hY₁ hy.1
          simp only [Pi.zero_apply]; exact mul_nonneg (by positivity) (hg0 y)
        · exact (hIoi.mono_set hsub).const_mul _
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hy0 : 0 < y := lt_trans hY₁ hy.1
          have h4 : y ^ 4 ≤ Y₂ ^ 4 := pow_le_pow_left₀ hy0.le hy.2 4
          have e : y ^ 3 * g y = y ^ 4 * (y⁻¹ * g y) := by field_simp
          rw [e]
          exact mul_le_mul_of_nonneg_right h4 (mul_nonneg (inv_nonneg.mpr hy0.le) (hg0 y))
    _ = Y₂ ^ 4 * ∫ y in Set.Ioc Y₁ Y₂, y⁻¹ * g y := integral_const_mul _ _
    _ ≤ Y₂ ^ 4 * ∫ y in Set.Ioi 0, y⁻¹ * g y := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply setIntegral_mono_set hIoi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          simp only [Pi.zero_apply]
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hy)) (hg0 y)
        · exact ae_of_all _ (fun x hx => hsub hx)
    _ = Y₂ ^ 4 * ∫ v, g (Real.exp v) := by rw [heq]

private lemma blk5_fub (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (Δ : ℝ) (hΔ : 0 < Δ)
    (s Y₁ Y₂ U M : ℝ) (hY₁ : 0 < Y₁) (hY : Y₁ ≤ Y₂) (hs : 0 ≤ s) (hU : 0 ≤ U)
    (hM : ∀ u ∈ Set.Icc 0 U, ∫ v, ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2 ≤ M) :
    IntervalIntegrable (fun y => (y + s) ^ 3 * ∫ u in (0:ℝ)..U, ‖blk5_G a Z Δ (y + s) u‖ ^ 2)
      volume Y₁ Y₂ ∧
    ∫ y in Y₁..Y₂, (y + s) ^ 3 * ∫ u in (0:ℝ)..U, ‖blk5_G a Z Δ (y + s) u‖ ^ 2 ≤
      (Y₂ + s) ^ 4 * (U * M) := by
  have hφm : Measurable (fun p : ℝ × ℝ => (p.1 + s) ^ 3 * ‖blk5_G a Z Δ (p.1 + s) p.2‖ ^ 2) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (p.1 + s, p.2)) :=
      (measurable_fst.add_const s).prodMk measurable_snd
    have h2 := (blk5_G_meas2 a Z Δ).comp h1
    have h3 : Measurable (fun p : ℝ × ℝ => (p.1 + s) ^ 3) :=
      (measurable_fst.add_const s).pow_const 3
    have h4 := h3.mul (h2.norm.pow_const 2)
    exact h4
  have hφb : ∀ p ∈ Set.Ioc Y₁ Y₂ ×ˢ Set.Ioc 0 U,
      ‖(p.1 + s) ^ 3 * ‖blk5_G a Z Δ (p.1 + s) p.2‖ ^ 2‖ ≤
        (Y₂ + s) ^ 3 * (2 + 2 * (U / Δ)) ^ 2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    have hp0 : 0 < p.1 + s := by linarith [h1.1]
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul (pow_le_pow_left₀ hp0.le (by linarith [h1.2]) 3) _ (by positivity)
      (pow_nonneg (by linarith [h1.1, h1.2]) 3)
    have hG := blk5_G_le a Z ha Δ (p.1 + s) p.2 hΔ
    have hu : |p.2| / Δ ≤ U / Δ := by
      rw [abs_of_pos h2.1]; exact div_le_div_of_nonneg_right h2.2 hΔ.le
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 + s) ^ 3 * ‖blk5_G a Z Δ (p.1 + s) p.2‖ ^ 2)
      ((volume.restrict (Set.Ioc Y₁ Y₂)).prod (volume.restrict (Set.Ioc 0 U))) := by
    apply Integrable.of_bound hφm.aestronglyMeasurable ((Y₂ + s) ^ 3 * (2 + 2 * (U / Δ)) ^ 2)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hφb p hp
  have hslice : ∀ y, (y + s) ^ 3 * ∫ u in (0:ℝ)..U, ‖blk5_G a Z Δ (y + s) u‖ ^ 2 =
      ∫ u in Set.Ioc 0 U, (y + s) ^ 3 * ‖blk5_G a Z Δ (y + s) u‖ ^ 2 := by
    intro y
    rw [intervalIntegral.integral_of_le hU, integral_const_mul]
  have hL := hint.integral_prod_left
  simp only at hL
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hY]
    refine hL.congr (ae_of_all _ fun y => ?_)
    simp only
    rw [hslice y]
  · rw [intervalIntegral.integral_of_le hY]
    simp_rw [hslice]
    rw [integral_integral_swap hint]
    have hb : ∀ u ∈ Set.Ioc 0 U,
        ‖∫ y in Set.Ioc Y₁ Y₂, (y + s) ^ 3 * ‖blk5_G a Z Δ (y + s) u‖ ^ 2‖ ≤ (Y₂ + s) ^ 4 * M := by
      intro u hu
      have hnn : 0 ≤ ∫ y in Set.Ioc Y₁ Y₂, (y + s) ^ 3 * ‖blk5_G a Z Δ (y + s) u‖ ^ 2 := by
        apply setIntegral_nonneg measurableSet_Ioc
        intro y hy
        have : 0 < y + s := by linarith [hy.1]
        positivity
      rw [Real.norm_of_nonneg hnn, ← intervalIntegral.integral_of_le hY]
      have ht := intervalIntegral.integral_comp_add_right
        (fun y => y ^ 3 * ‖blk5_G a Z Δ y u‖ ^ 2) (a := Y₁) (b := Y₂) s
      rw [ht]
      have hyl := blk5_ylog (fun y => ‖blk5_G a Z Δ y u‖ ^ 2) (fun y => by positivity)
        (blk5_G_int a Z Δ u hu.1.le) (Y₁ + s) (Y₂ + s) (by linarith) (by linarith)
      have hMu := hM u ⟨hu.1.le, hu.2⟩
      calc _ ≤ (Y₂ + s) ^ 4 * ∫ v, ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2 := hyl
        _ ≤ (Y₂ + s) ^ 4 * M := mul_le_mul_of_nonneg_left hMu (by positivity)
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 U)
      (measure_Ioc_lt_top) hb
    rw [Real.volume_real_Ioc_of_le hU, sub_zero] at this
    have h2 := le_abs_self (∫ u in Set.Ioc 0 U, ∫ y in Set.Ioc Y₁ Y₂,
      (y + s) ^ 3 * ‖blk5_G a Z Δ (y + s) u‖ ^ 2)
    rw [← Real.norm_eq_abs] at h2
    nlinarith

private lemma blk5_six (e p₁ p₂ p₃ p₄ l : ℂ) :
    ‖e + p₁ - p₂ - p₃ + p₄ + l‖ ^ 2 ≤
      6 * (‖e‖ ^ 2 + ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 + ‖p₃‖ ^ 2 + ‖p₄‖ ^ 2 + ‖l‖ ^ 2) := by
  have h : ‖e + p₁ - p₂ - p₃ + p₄ + l‖ ≤ ‖e‖ + ‖p₁‖ + ‖p₂‖ + ‖p₃‖ + ‖p₄‖ + ‖l‖ := by
    calc _ ≤ ‖e + p₁ - p₂ - p₃ + p₄‖ + ‖l‖ := norm_add_le _ _
      _ ≤ ‖e + p₁ - p₂ - p₃‖ + ‖p₄‖ + ‖l‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖e + p₁ - p₂‖ + ‖p₃‖ + ‖p₄‖ + ‖l‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖e + p₁‖ + ‖p₂‖ + ‖p₃‖ + ‖p₄‖ + ‖l‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have h0 : 0 ≤ ‖e + p₁ - p₂ - p₃ + p₄ + l‖ := norm_nonneg _
  calc _ ≤ (‖e‖ + ‖p₁‖ + ‖p₂‖ + ‖p₃‖ + ‖p₄‖ + ‖l‖) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ ≤ _ := by
      nlinarith [sq_nonneg (‖e‖ - ‖p₁‖), sq_nonneg (‖e‖ - ‖p₂‖), sq_nonneg (‖e‖ - ‖p₃‖),
        sq_nonneg (‖e‖ - ‖p₄‖), sq_nonneg (‖e‖ - ‖l‖), sq_nonneg (‖p₁‖ - ‖p₂‖),
        sq_nonneg (‖p₁‖ - ‖p₃‖), sq_nonneg (‖p₁‖ - ‖p₄‖), sq_nonneg (‖p₁‖ - ‖l‖),
        sq_nonneg (‖p₂‖ - ‖p₃‖), sq_nonneg (‖p₂‖ - ‖p₄‖), sq_nonneg (‖p₂‖ - ‖l‖),
        sq_nonneg (‖p₃‖ - ‖p₄‖), sq_nonneg (‖p₃‖ - ‖l‖), sq_nonneg (‖p₄‖ - ‖l‖)]

private lemma blk5_pt (a : ℕ → ℂ) (Z h₁ h₂ : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z)
    (hh1 : 1 ≤ h₁) (hh12 : h₁ ≤ h₂) (Δ : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (y : ℝ)
    (hy : (Z : ℝ) ≤ y) :
    ‖blk5_D a Z h₁ h₂ y‖ ^ 2 ≤ 6 * ((4 * (h₂ : ℝ) / Z) ^ 2 +
      (y ^ 3 / (2 * (h₁ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₁ : ℝ) / Z), ‖blk5_G a Z Δ y u‖ ^ 2) +
      ((y + h₁) ^ 3 / (2 * (h₁ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₁ : ℝ) / Z), ‖blk5_G a Z Δ (y + h₁) u‖ ^ 2) +
      (y ^ 3 / (2 * (h₂ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₂ : ℝ) / Z), ‖blk5_G a Z Δ y u‖ ^ 2) +
      ((y + h₂) ^ 3 / (2 * (h₂ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₂ : ℝ) / Z), ‖blk5_G a Z Δ (y + h₂) u‖ ^ 2) +
      (8 * (h₂ : ℝ) / (Δ * Z)) ^ 2) := by
  have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hy0 : 0 < y := by linarith
  have h1r : (1 : ℝ) ≤ h₁ := by exact_mod_cast hh1
  have h12r : (h₁ : ℝ) ≤ h₂ := by exact_mod_cast hh12
  have hE : ‖blk5_D a Z h₁ h₂ y - (y : ℂ) * (blk5_Sb a Z y h₁ / ((h₁ : ℝ) : ℂ) -
      blk5_Sb a Z y h₂ / ((h₂ : ℝ) : ℂ))‖ ≤ 4 * h₂ / Z := by
    have e : blk5_D a Z h₁ h₂ y - (y : ℂ) * (blk5_Sb a Z y h₁ / ((h₁ : ℝ) : ℂ) -
        blk5_Sb a Z y h₂ / ((h₂ : ℝ) : ℂ)) =
        (blk5_Sa a Z y h₁ - (y : ℂ) * blk5_Sb a Z y h₁) / (h₁ : ℂ) -
        (blk5_Sa a Z y h₂ - (y : ℂ) * blk5_Sb a Z y h₂) / (h₂ : ℂ) := by
      unfold blk5_D; push_cast; ring
    rw [e]
    have a1 := blk5_ab a Z ha hZ y h₁ hy (by positivity)
    have a2 := blk5_ab a Z ha hZ y h₂ hy (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have b1 : ‖blk5_Sa a Z y h₁ - (y : ℂ) * blk5_Sb a Z y h₁‖ / h₁ ≤ (h₁ + 1) / Z := by
      rw [div_le_div_iff₀ (by linarith) hZ']
      have := mul_le_mul_of_nonneg_right a1 (by positivity : (0:ℝ) ≤ Z)
      have e2 : (h₁ : ℝ) / Z * (h₁ + 1) * Z = (h₁ + 1) * h₁ := by field_simp
      linarith
    have b2 : ‖blk5_Sa a Z y h₂ - (y : ℂ) * blk5_Sb a Z y h₂‖ / h₂ ≤ (h₂ + 1) / Z := by
      rw [div_le_div_iff₀ (by linarith) hZ']
      have := mul_le_mul_of_nonneg_right a2 (by positivity : (0:ℝ) ≤ Z)
      have e2 : (h₂ : ℝ) / Z * (h₂ + 1) * Z = (h₂ + 1) * h₂ := by field_simp
      linarith
    have b3 : ((h₁ : ℝ) + 1) / Z + (h₂ + 1) / Z ≤ 4 * h₂ / Z := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hZ'.le
    linarith
  have hdec := blk5_decomp a Z ha Δ y h₁ h₂ hy0 (by linarith) (by linarith) hΔ
  have hlow := blk5_low a Z ha hZ Δ y h₁ h₂ hΔ hΔ1 hy (by positivity) h12r (by linarith)
  have hA1 := blk5_H1_bound a Z ha hZ Δ y h₁ hΔ hy (by linarith)
  have hA2 := blk5_H2_bound a Z ha hZ Δ y h₁ hΔ hy (by linarith)
  have hA3 := blk5_H1_bound a Z ha hZ Δ y h₂ hΔ hy (by linarith)
  have hA4 := blk5_H2_bound a Z ha hZ Δ y h₂ hΔ hy (by linarith)
  have hD : blk5_D a Z h₁ h₂ y =
      (blk5_D a Z h₁ h₂ y - (y : ℂ) * (blk5_Sb a Z y h₁ / ((h₁ : ℝ) : ℂ) -
        blk5_Sb a Z y h₂ / ((h₂ : ℝ) : ℂ))) +
      ((y / (2 * (h₁ : ℝ) ^ 2) : ℝ) : ℂ) * blk5_H1 a Z Δ y h₁ -
      ((y / (2 * (h₁ : ℝ) ^ 2) : ℝ) : ℂ) * blk5_H2 a Z Δ y h₁ -
      ((y / (2 * (h₂ : ℝ) ^ 2) : ℝ) : ℂ) * blk5_H1 a Z Δ y h₂ +
      ((y / (2 * (h₂ : ℝ) ^ 2) : ℝ) : ℂ) * blk5_H2 a Z Δ y h₂ +
      ((y / Δ : ℝ) : ℂ) * (blk5_F a Z (y + h₂) (Real.exp Δ - 1) / ((y + h₂ : ℝ) : ℂ) -
        blk5_F a Z (y + h₁) (Real.exp Δ - 1) / ((y + h₁ : ℝ) : ℂ)) := by
    rw [hdec]; ring
  rw [hD]
  refine (blk5_six _ _ _ _ _ _).trans ?_
  have hE2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
  have hL2 := pow_le_pow_left₀ (norm_nonneg _) hlow 2
  linarith

private lemma blk5_Mbd (T₀ B κ r : ℝ) (hT₀ : 4 ≤ T₀) (hB : 0 ≤ B) (hκ0 : 0 ≤ κ) (hκ : κ ≤ r)
    (hr0 : 0 ≤ r) (hr : r * T₀ ^ 3 ≤ 1) :
    8 * T₀ * ((3 * r) ^ 2 + 6 * (3 * r) * (1 / T₀ ^ 2) * T₀) ^ 2 +
      B * (16 * (3 * r) * κ + 4 * (3 * r) ^ 2) ≤ r ^ 2 * (6480 / T₀ + 84 * B) := by
  have hT0 : 0 < T₀ := by linarith
  have e1 : 6 * (3 * r) * (1 / T₀ ^ 2) * T₀ = 18 * r / T₀ := by field_simp; ring
  rw [e1]
  have h1 : ((3 * r) ^ 2 + 18 * r / T₀) ^ 2 ≤ 2 * ((9 * r ^ 2) ^ 2 + (18 * r / T₀) ^ 2) := by
    nlinarith [sq_nonneg ((3 * r) ^ 2 - 18 * r / T₀)]
  have hrT : r * T₀ ≤ 1 := by
    have : r * T₀ ≤ r * T₀ ^ 3 := by
      have : T₀ ≤ T₀ ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hr0
    linarith
  have h2 : 8 * T₀ * (2 * ((9 * r ^ 2) ^ 2 + (18 * r / T₀) ^ 2)) =
      1296 * T₀ * r ^ 4 + 5184 * r ^ 2 / T₀ := by field_simp; ring
  have h3 : 1296 * T₀ * r ^ 4 ≤ 1296 * r ^ 2 / T₀ := by
    rw [le_div_iff₀ hT0]
    have h5 : (r * T₀) ^ 2 ≤ 1 := by nlinarith
    have : 1296 * T₀ * r ^ 4 * T₀ = 1296 * r ^ 2 * (r * T₀) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg r]
  have h4 : B * (16 * (3 * r) * κ + 4 * (3 * r) ^ 2) ≤ 84 * B * r ^ 2 := by
    have : 16 * (3 * r) * κ + 4 * (3 * r) ^ 2 ≤ 84 * r ^ 2 := by nlinarith
    nlinarith
  have h6 : 8 * T₀ * ((3 * r) ^ 2 + 18 * r / T₀) ^ 2 ≤
      8 * T₀ * (2 * ((9 * r ^ 2) ^ 2 + (18 * r / T₀) ^ 2)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : r ^ 2 * (6480 / T₀ + 84 * B) = 1296 * r ^ 2 / T₀ + 5184 * r ^ 2 / T₀ +
      84 * B * r ^ 2 := by field_simp; ring
  rw [h7]
  linarith

private lemma blk5_hterm (a : ℕ → ℂ) (Z : ℕ) (ha : ∀ n, ‖a n‖ ≤ 1) (hZ : 1 ≤ Z) (Δ : ℝ)
    (hΔ : 0 < Δ) (h s X : ℝ) (hh : 0 < h) (hs : 0 ≤ s) (hsZ : s ≤ Z) (hX : 0 ≤ X)
    (hM : ∀ u ∈ Set.Icc 0 (3 * h / Z),
      ∫ v, ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2 ≤ (h / Z) ^ 2 * X) :
    IntervalIntegrable (fun y => (y + s) ^ 3 / (2 * h ^ 3) *
      ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + s) u‖ ^ 2) volume Z (2 * Z + 1) ∧
    ∫ y in (Z : ℝ)..(2 * Z + 1), (y + s) ^ 3 / (2 * h ^ 3) *
      ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + s) u‖ ^ 2 ≤ 384 * Z * X := by
  have hZ' : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  obtain ⟨hi, hb⟩ := blk5_fub a Z ha Δ hΔ s Z (2 * Z + 1) (3 * h / Z) ((h / Z) ^ 2 * X)
    (by linarith) (by linarith) hs (by positivity) hM
  have e : (fun y => (y + s) ^ 3 / (2 * h ^ 3) *
      ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + s) u‖ ^ 2) = fun y => (1 / (2 * h ^ 3)) *
      ((y + s) ^ 3 * ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + s) u‖ ^ 2) := by
    funext y; ring
  rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  have h4 : (2 * Z + 1 + s) ^ 4 ≤ (4 * (Z : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hc : 0 ≤ 3 * h / Z * ((h / Z) ^ 2 * X) := by positivity
  calc 1 / (2 * h ^ 3) * ∫ y in (Z : ℝ)..(2 * Z + 1),
        (y + s) ^ 3 * ∫ u in (0:ℝ)..(3 * h / Z), ‖blk5_G a Z Δ (y + s) u‖ ^ 2
      ≤ 1 / (2 * h ^ 3) * ((2 * Z + 1 + s) ^ 4 * (3 * h / Z * ((h / Z) ^ 2 * X))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 1 / (2 * h ^ 3) * ((4 * (Z : ℝ)) ^ 4 * (3 * h / Z * ((h / Z) ^ 2 * X))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h4 hc
    _ = 384 * Z * X := by field_simp; ring

private lemma blk5_sl_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (x h₁ h₂ : ℕ) (hh1 : 1 ≤ h₁)
    (hh2 : 1 ≤ h₂) : ‖shortLong a x h₁ h₂‖ ≤ 2 := by
  have hw : ∀ h : ℕ, 1 ≤ h → ‖winSum a x h / (h : ℂ)‖ ≤ 1 := by
    intro h hh
    have hr : (0 : ℝ) < h := by exact_mod_cast hh
    rw [norm_div, Complex.norm_natCast, div_le_one hr]
    unfold winSum
    calc ‖∑ n ∈ Finset.Ioc x (x + h), a n‖ ≤ ∑ n ∈ Finset.Ioc x (x + h), ‖a n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc x (x + h), (1 : ℝ) := Finset.sum_le_sum (fun n _ => ha n)
      _ = h := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          congr 1; omega
  unfold shortLong
  calc _ ≤ ‖winSum a x h₁ / (h₁ : ℂ)‖ + ‖winSum a x h₂ / (h₂ : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith [hw h₁ hh1, hw h₂ hh2]

private lemma blk5_c0 (Z T₀ H : ℝ) (hZ : 1 ≤ Z) (hT : 4 ≤ T₀) (hH : 0 ≤ H)
    (hr : H / Z * T₀ ^ 3 ≤ 1) : (Z + 1) * (4 * H / Z) ^ 2 ≤ Z * (32 / T₀) := by
  have hT0 : 0 < T₀ := by linarith
  have hZ0 : 0 < Z := by linarith
  obtain ⟨r, hrd⟩ : ∃ r, r = H / Z := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; positivity
  rw [← hrd] at hr
  have e : (4 * H / Z) ^ 2 = 16 * r ^ 2 := by rw [hrd]; ring
  rw [e]
  have hT1 : 1 ≤ T₀ ^ 2 := by nlinarith
  have hT3 : T₀ ≤ T₀ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hT1 hT0.le
    calc T₀ = T₀ * 1 := (mul_one T₀).symm
      _ ≤ T₀ * T₀ ^ 2 := this
      _ = T₀ ^ 3 := by ring
  have hr1 : r * T₀ ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hT3 hr0) hr
  have hr1' : r ≤ 1 / T₀ := by rw [le_div_iff₀ hT0]; exact hr1
  have hrle : r ≤ 1 := le_trans hr1' (by rw [div_le_one hT0]; linarith)
  have h2 : r ^ 2 ≤ 1 / T₀ := by nlinarith
  have hZ2 : Z + 1 ≤ 2 * Z := by linarith
  calc (Z + 1) * (16 * r ^ 2) ≤ (2 * Z) * (16 * (1 / T₀)) := by gcongr
    _ = Z * (32 / T₀) := by ring

private lemma blk5_c5 (Z T₀ H Δ : ℝ) (hZ : 1 ≤ Z) (hT : 4 ≤ T₀) (hH : 0 ≤ H)
    (hr : H / Z * T₀ ^ 3 ≤ 1) (hΔ : Δ = 1 / T₀ ^ 2) :
    (Z + 1) * (8 * H / (Δ * Z)) ^ 2 ≤ Z * (128 / T₀) := by
  have hT0 : 0 < T₀ := by linarith
  have hZ0 : 0 < Z := by linarith
  obtain ⟨r, hrd⟩ : ∃ r, r = H / Z := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; positivity
  rw [← hrd] at hr
  have e : (8 * H / (Δ * Z)) ^ 2 = 64 * (r * T₀ ^ 2) ^ 2 := by
    rw [hrd, hΔ]; field_simp; ring
  rw [e]
  have h1 : r * T₀ ^ 2 ≤ 1 / T₀ := by
    rw [le_div_iff₀ hT0]; nlinarith
  have h0 : 0 ≤ r * T₀ ^ 2 := by positivity
  have h3 : (1 / T₀) ^ 2 ≤ 1 / T₀ := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (by rw [div_le_one hT0]; linarith)
  have h2 : (r * T₀ ^ 2) ^ 2 ≤ 1 / T₀ :=
    le_trans (pow_le_pow_left₀ h0 h1 2) h3
  have hZ2 : Z + 1 ≤ 2 * Z := by linarith
  calc (Z + 1) * (64 * (r * T₀ ^ 2) ^ 2) ≤ (2 * Z) * (64 * (1 / T₀)) := by gcongr
    _ = Z * (128 / T₀) := by ring

private lemma blk5_fin (Z T₀ B X I₀ c₀ c₅ I1 I2 I3 I4 : ℝ) (hZ : 1 ≤ Z) (hT : 4 ≤ T₀)
    (hB : 0 ≤ B) (hX : X = 6480 / T₀ + 84 * B)
    (hI : I₀ ≤ 6 * (c₀ + I1 + I2 + I3 + I4 + c₅)) (hc0 : c₀ ≤ Z * (32 / T₀))
    (hc5 : c₅ ≤ Z * (128 / T₀)) (h1 : I1 ≤ 384 * Z * X) (h2 : I2 ≤ 384 * Z * X)
    (h3 : I3 ≤ 384 * Z * X) (h4 : I4 ≤ 384 * Z * X) :
    (1 / Z) * I₀ ≤ 10 ^ 8 * (B + 1 / T₀) := by
  have hT0 : 0 < T₀ := by linarith
  have hZ0 : 0 < Z := by linarith
  have hfin : I₀ ≤ Z * (6 * (32 / T₀ + 4 * (384 * X) + 128 / T₀)) := by linarith
  have hfin2 : 6 * (32 / T₀ + 4 * (384 * X) + 128 / T₀) ≤ 10 ^ 8 * (B + 1 / T₀) := by
    rw [hX]
    have : 0 ≤ 1 / T₀ := by positivity
    have e : 6480 / T₀ = 6480 * (1 / T₀) := by ring
    have e2 : 32 / T₀ = 32 * (1 / T₀) := by ring
    have e3 : 128 / T₀ = 128 * (1 / T₀) := by ring
    rw [e, e2, e3]
    nlinarith
  calc (1 / Z) * I₀ ≤ (1 / Z) * (Z * (6 * (32 / T₀ + 4 * (384 * X) + 128 / T₀))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 6 * (32 / T₀ + 4 * (384 * X) + 128 / T₀) := by field_simp
    _ ≤ 10 ^ 8 * (B + 1 / T₀) := hfin2

private lemma blk5_Mh_cond (Z T₀ h H : ℝ) (hZ : 0 < Z) (hT : 4 ≤ T₀) (hh0 : 0 < h)
    (hhH : h ≤ H) (hr : H / Z * T₀ ^ 3 ≤ 1) :
    3 * h / Z ≤ 1 / T₀ ^ 2 ∧ 3 * h / Z * T₀ ≤ 2 ∧ h / Z * T₀ ^ 3 ≤ 1 := by
  have hT0 : 0 < T₀ := by linarith
  have hrr : h / Z ≤ H / Z := div_le_div_of_nonneg_right hhH hZ.le
  have hr' : h / Z * T₀ ^ 3 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hrr (by positivity)) hr
  have hr0 : 0 ≤ h / Z := by positivity
  refine ⟨?_, ?_, hr'⟩
  · rw [mul_div_assoc, le_div_iff₀ (by positivity)]
    have : h / Z * T₀ ^ 2 * T₀ ≤ 1 := by nlinarith
    have : h / Z * T₀ ^ 2 ≤ 1 / 4 := by
      by_contra hc; push Not at hc
      nlinarith
    linarith
  · rw [mul_div_assoc]
    have : h / Z * T₀ ≤ 1 / 16 := by
      by_contra hc; push Not at hc
      have : h / Z * T₀ * T₀ ^ 2 > 1 / 16 * 16 := by
        have hT2 : (16 : ℝ) ≤ T₀ ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith

private lemma blk5_int6 (f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℝ) (a b : ℝ)
    (i₁ : IntervalIntegrable f₁ volume a b) (i₂ : IntervalIntegrable f₂ volume a b)
    (i₃ : IntervalIntegrable f₃ volume a b) (i₄ : IntervalIntegrable f₄ volume a b)
    (i₅ : IntervalIntegrable f₅ volume a b) (i₆ : IntervalIntegrable f₆ volume a b) :
    IntervalIntegrable (fun x => 6 * (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x)) volume a b ∧
    ∫ x in a..b, 6 * (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x) =
      6 * ((∫ x in a..b, f₁ x) + (∫ x in a..b, f₂ x) + (∫ x in a..b, f₃ x) +
        (∫ x in a..b, f₄ x) + (∫ x in a..b, f₅ x) + (∫ x in a..b, f₆ x)) := by
  refine ⟨(((((i₁.add i₂).add i₃).add i₄).add i₅).add i₆).const_mul 6, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((((i₁.add i₂).add i₃).add i₄).add i₅) i₆, intervalIntegral.integral_add
    (((i₁.add i₂).add i₃).add i₄) i₅, intervalIntegral.integral_add ((i₁.add i₂).add i₃) i₄,
    intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂]

/-- MR Lemma 14 (discrete form): short-minus-long averages are controlled by the mean square of
the Dirichlet polynomial on `T₀ ≤ |t|`. -/
theorem parseval_shortLong :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z h₁ h₂ : ℕ) (T₀ B : ℝ) (a : ℕ → ℂ),
      1 ≤ h₁ → h₁ ≤ h₂ → h₂ ≤ Z → 1 ≤ T₀ → (h₂ : ℝ) * T₀ ^ 3 ≤ Z → 0 ≤ B →
      (∀ n, ‖a n‖ ≤ 1) → (∀ n, n ≤ Z ∨ 3 * Z < n → a n = 0) →
      (∀ T : ℝ, T₀ ≤ T → mellinSq a Z T₀ T ≤ B * (T * h₁ / Z + 1)) →
      (1 / (Z : ℝ)) * ∑ x ∈ Finset.Icc Z (2 * Z), ‖shortLong a x h₁ h₂‖ ^ 2 ≤
        C * (B + 1 / T₀) := by
  refine ⟨10 ^ 8, by norm_num, ?_⟩
  intro Z h₁ h₂ T₀ B a hh1 hh12 hh2Z hT₀ hhT hB ha _ hyp
  have hZ : 1 ≤ Z := le_trans hh1 (le_trans hh12 hh2Z)
  have hZr : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hT0 : 0 < T₀ := by linarith
  have h1r : (1 : ℝ) ≤ h₁ := by exact_mod_cast hh1
  have h12r : (h₁ : ℝ) ≤ h₂ := by exact_mod_cast hh12
  have h2Zr : (h₂ : ℝ) ≤ Z := by exact_mod_cast hh2Z
  have hBT : 0 ≤ B + 1 / T₀ := by positivity
  rcases lt_or_ge T₀ 4 with hT4 | hT4
  · have hsum : ∑ x ∈ Finset.Icc Z (2 * Z), ‖shortLong a x h₁ h₂‖ ^ 2 ≤ 4 * ((Z : ℝ) + 1) := by
      calc _ ≤ ∑ x ∈ Finset.Icc Z (2 * Z), (4 : ℝ) := Finset.sum_le_sum (fun x _ => by
            have := blk5_sl_le a ha x h₁ h₂ hh1 (le_trans hh1 hh12)
            nlinarith [norm_nonneg (shortLong a x h₁ h₂)])
        _ = 4 * ((Z : ℝ) + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : 2 * Z + 1 - Z = Z + 1 := by omega
            rw [this]; push_cast; ring
    have h1 : (1 / (Z : ℝ)) * ∑ x ∈ Finset.Icc Z (2 * Z), ‖shortLong a x h₁ h₂‖ ^ 2 ≤ 8 := by
      calc _ ≤ (1 / (Z : ℝ)) * (4 * ((Z : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 8 := by rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hZ0]; linarith
    have h2 : (8 : ℝ) ≤ 10 ^ 8 * (B + 1 / T₀) := by
      have : 1 / 4 ≤ 1 / T₀ := one_div_le_one_div_of_le hT0 hT4.le
      nlinarith
    linarith
  · have hT4' : (4 : ℝ) ≤ T₀ := hT4
    obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = 1 / T₀ ^ 2 := ⟨_, rfl⟩
    have hΔ : 0 < Δ := by rw [hΔdef]; positivity
    have hΔ1 : Δ ≤ 1 := by rw [hΔdef, div_le_one (by positivity)]; nlinarith
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (h₁ : ℝ) / Z := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
    have hyp' : ∀ T', T₀ ≤ T' → mellinSq a Z T₀ T' ≤ B * (T' * κ + 1) := by
      intro T' hT'
      have := hyp T' hT'
      rw [hκdef, ← mul_div_assoc]; exact this
    have hr2 : (h₂ : ℝ) / Z * T₀ ^ 3 ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hZ0]; exact hhT
    obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 6480 / T₀ + 84 * B := ⟨_, rfl⟩
    have hX : 0 ≤ X := by rw [hXdef]; positivity
    have hMh : ∀ h : ℝ, (h₁ : ℝ) ≤ h → h ≤ h₂ → ∀ u ∈ Set.Icc 0 (3 * h / Z),
        ∫ v, ‖blk5_G a Z Δ (Real.exp v) u‖ ^ 2 ≤ (h / Z) ^ 2 * X := by
      intro h hh1' hh2' u hu
      have hh0 : 0 < h := by linarith
      obtain ⟨hU, hUT', hr⟩ := blk5_Mh_cond Z T₀ h h₂ hZ0 hT4' hh0 hh2' hr2
      rw [← hΔdef] at hU
      have hUT : u * T₀ ≤ 2 := le_trans (mul_le_mul_of_nonneg_right hu.2 hT0.le) hUT'
      have hb := blk5_G_bound a Z ha T₀ B κ u Δ hT0 hB hκ0 hu.1 (le_trans hu.2 hU) hΔ hUT hyp'
      have hu2 : u ≤ 3 * (h / Z) := by rw [← mul_div_assoc]; exact hu.2
      have hmono : 8 * T₀ * (u ^ 2 + 6 * u * Δ * T₀) ^ 2 + B * (16 * u * κ + 4 * u ^ 2) ≤
          8 * T₀ * ((3 * (h / Z)) ^ 2 + 6 * (3 * (h / Z)) * (1 / T₀ ^ 2) * T₀) ^ 2 +
          B * (16 * (3 * (h / Z)) * κ + 4 * (3 * (h / Z)) ^ 2) := by
        rw [← hΔdef]
        have hu0 := hu.1
        gcongr
      have hκr : κ ≤ h / Z := by rw [hκdef]; exact div_le_div_of_nonneg_right hh1' hZ0.le
      have hM := blk5_Mbd T₀ B κ (h / Z) hT4' hB hκ0 hκr (by positivity) hr
      rw [hXdef]
      linarith
    rw [blk5_disc_int a Z h₁ h₂ ha hh12 hh2Z]
    obtain ⟨i1, b1⟩ := blk5_hterm a Z ha hZ Δ hΔ h₁ 0 X (by linarith) le_rfl hZ0.le hX
      (hMh h₁ le_rfl h12r)
    obtain ⟨i2, b2⟩ := blk5_hterm a Z ha hZ Δ hΔ h₁ h₁ X (by linarith) (by linarith)
      (by linarith) hX (hMh h₁ le_rfl h12r)
    obtain ⟨i3, b3⟩ := blk5_hterm a Z ha hZ Δ hΔ h₂ 0 X (by linarith) le_rfl hZ0.le hX
      (hMh h₂ h12r le_rfl)
    obtain ⟨i4, b4⟩ := blk5_hterm a Z ha hZ Δ hΔ h₂ h₂ X (by linarith) (by linarith) h2Zr hX
      (hMh h₂ h12r le_rfl)
    simp only [add_zero] at i1 b1 i3 b3
    obtain ⟨hQi, hQe⟩ := blk5_int6 (fun _ => (4 * (h₂ : ℝ) / Z) ^ 2)
      (fun y => y ^ 3 / (2 * (h₁ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₁ : ℝ) / Z), ‖blk5_G a Z Δ y u‖ ^ 2)
      (fun y => (y + h₁) ^ 3 / (2 * (h₁ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₁ : ℝ) / Z), ‖blk5_G a Z Δ (y + h₁) u‖ ^ 2)
      (fun y => y ^ 3 / (2 * (h₂ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₂ : ℝ) / Z), ‖blk5_G a Z Δ y u‖ ^ 2)
      (fun y => (y + h₂) ^ 3 / (2 * (h₂ : ℝ) ^ 3) *
        ∫ u in (0:ℝ)..(3 * (h₂ : ℝ) / Z), ‖blk5_G a Z Δ (y + h₂) u‖ ^ 2)
      (fun _ => (8 * (h₂ : ℝ) / (Δ * Z)) ^ 2) Z (2 * Z + 1)
      intervalIntegrable_const i1 i2 i3 i4 intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by linarith : (Z : ℝ) ≤ 2 * Z + 1)
      (blk5_D_ii a Z h₁ h₂ ha _ _) hQi
      (fun y hy => blk5_pt a Z h₁ h₂ ha hZ hh1 hh12 Δ hΔ hΔ1 y hy.1)
    rw [hQe, intervalIntegral.integral_const, intervalIntegral.integral_const] at hmono
    simp only [smul_eq_mul] at hmono
    have e1 : (2 * (Z : ℝ) + 1 - Z) = Z + 1 := by ring
    rw [e1] at hmono
    exact blk5_fin Z T₀ B X _ _ _ _ _ _ _ hZr hT4' hB hXdef hmono
      (blk5_c0 Z T₀ h₂ hZr hT4' (by positivity) hr2)
      (blk5_c5 Z T₀ h₂ Δ hZr hT4' (by positivity) hr2 hΔdef) b1 b2 b3 b4
end
end Mr2016
