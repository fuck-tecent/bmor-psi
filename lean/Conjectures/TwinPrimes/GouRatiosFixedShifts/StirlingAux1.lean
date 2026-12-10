import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Zeta.AnalyticToolsGammaStirling

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.StirlingAux1 in Goldbach-Proofs, revision a072e191a. -/

/-!
Auxiliary facts on the functional-equation factor `chi`: derivative, conjugation symmetry,
and Stirling asymptotics of its logarithmic derivative and of its modulus on vertical lines.
-/

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

namespace StirlingAux

/-- The logarithmic derivative of `chi`. -/
def lamC (s : ℂ) : ℂ :=
  (Real.log Real.pi : ℂ) - GLRAnt.AnalyticTools.Gamma.digamma ((1 - s) / 2) / 2 -
    GLRAnt.AnalyticTools.Gamma.digamma (s / 2) / 2

theorem ne_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -(m : ℂ) := by
  intro m h
  have h2 := congrArg Complex.re h
  simp at h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem hasDerivAt_Gamma_half {s : ℂ} (h0 : 0 < s.re) :
    HasDerivAt (fun s : ℂ => Complex.Gamma (s / 2))
      (GLRAnt.AnalyticTools.Gamma.digamma (s / 2) * Complex.Gamma (s / 2) * (1 / 2)) s := by
  have hw2 : 0 < (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp
    rw [this]; linarith
  have hG2 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw2
  have hin : HasDerivAt (fun s : ℂ => s / 2) (1 / 2) s := (hasDerivAt_id' s).div_const (2 : ℂ)
  have hG : HasDerivAt Complex.Gamma (deriv Complex.Gamma (s / 2)) ((fun s : ℂ => s / 2) s) :=
    (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hw2)).hasDerivAt
  have hdg2 : deriv Complex.Gamma (s / 2) =
      GLRAnt.AnalyticTools.Gamma.digamma (s / 2) * Complex.Gamma (s / 2) := by
    rw [GLRAnt.AnalyticTools.Gamma.digamma_def, div_mul_cancel₀ _ hG2]
  rw [← hdg2]
  exact HasDerivAt.comp (h₂ := Complex.Gamma) (h := fun s : ℂ => s / 2) s hG hin

theorem hasDerivAt_Gamma_one_sub_half {s : ℂ} (h1 : s.re < 1) :
    HasDerivAt (fun s : ℂ => Complex.Gamma ((1 - s) / 2))
      (GLRAnt.AnalyticTools.Gamma.digamma ((1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
        (-1 / 2)) s := by
  have hw1 : 0 < ((1 - s) / 2).re := by
    have : ((1 - s) / 2).re = (1 - s.re) / 2 := by simp
    rw [this]; linarith
  have hG1 : Complex.Gamma ((1 - s) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw1
  have hin : HasDerivAt (fun s : ℂ => (1 - s) / 2) (-1 / 2) s :=
    ((hasDerivAt_id' s).const_sub (1 : ℂ)).div_const (2 : ℂ)
  have hG : HasDerivAt Complex.Gamma (deriv Complex.Gamma ((1 - s) / 2))
      ((fun s : ℂ => (1 - s) / 2) s) :=
    (Complex.differentiableAt_Gamma _ (ne_neg_nat_of_re_pos hw1)).hasDerivAt
  have hdg1 : deriv Complex.Gamma ((1 - s) / 2) =
      GLRAnt.AnalyticTools.Gamma.digamma ((1 - s) / 2) * Complex.Gamma ((1 - s) / 2) := by
    rw [GLRAnt.AnalyticTools.Gamma.digamma_def, div_mul_cancel₀ _ hG1]
  rw [← hdg1]
  exact HasDerivAt.comp (h₂ := Complex.Gamma) (h := fun s : ℂ => (1 - s) / 2) s hG hin

theorem hasDerivAt_pi_cpow (s : ℂ) :
    HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (s - 1 / 2))
      ((Real.pi : ℂ) ^ (s - 1 / 2) * (Real.log Real.pi : ℂ)) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlog : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have h := ((hasDerivAt_id' s).sub_const (1 / 2 : ℂ)).const_cpow (c := (Real.pi : ℂ))
    (Or.inl hpi)
  rw [hlog, mul_one] at h
  exact h

theorem chi_hasDerivAt {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasDerivAt chi (chi s * lamC s) s := by
  have hw2 : 0 < (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp
    rw [this]; linarith
  have hG2 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw2
  have hall := ((hasDerivAt_pi_cpow s).mul (hasDerivAt_Gamma_one_sub_half h1)).div
    (hasDerivAt_Gamma_half h0) hG2
  have key : HasDerivAt
      (fun s : ℂ => (Real.pi : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((1 - s) / 2) /
        Complex.Gamma (s / 2))
      ((Real.pi : ℂ) ^ (s - 1 / 2) * Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2) *
        lamC s) s := by
    refine hall.congr_deriv ?_
    simp only [Pi.mul_apply]
    unfold lamC
    field_simp
    ring
  exact key

theorem chi_continuousAt {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : ContinuousAt chi s :=
  (chi_hasDerivAt h0 h1).continuousAt

theorem chi_conj (s : ℂ) : chi ((starRingEnd ℂ) s) = (starRingEnd ℂ) (chi s) := by
  unfold chi
  have h1 : (Real.pi : ℂ) ^ ((starRingEnd ℂ) s - 1 / 2) =
      (starRingEnd ℂ) ((Real.pi : ℂ) ^ (s - 1 / 2)) := by
    have h := Complex.cpow_conj (Real.pi : ℂ) (s - 1 / 2)
      (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm)
    rw [Complex.conj_ofReal] at h
    rw [← h]
    congr 1
    simp [map_sub, Complex.conj_ofNat]
  have h2 : Complex.Gamma ((1 - (starRingEnd ℂ) s) / 2) =
      (starRingEnd ℂ) (Complex.Gamma ((1 - s) / 2)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [map_sub, Complex.conj_ofNat]
  have h3 : Complex.Gamma ((starRingEnd ℂ) s / 2) = (starRingEnd ℂ) (Complex.Gamma (s / 2)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [Complex.conj_ofNat]
  rw [h1, h2, h3, map_div₀, map_mul]

theorem chi_line_hasDerivAt {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (y : ℝ) :
    HasDerivAt (fun y : ℝ => chi ((d : ℂ) + (y : ℂ) * I))
      (chi ((d : ℂ) + (y : ℂ) * I) * lamC ((d : ℂ) + (y : ℂ) * I) * I) y := by
  have hre : ((d : ℂ) + (y : ℂ) * I).re = d := by simp
  have h := chi_hasDerivAt (s := (d : ℂ) + (y : ℂ) * I) (by rw [hre]; exact hd)
    (by rw [hre]; exact hd1)
  have hin : HasDerivAt (fun w : ℂ => (d : ℂ) + w * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (d : ℂ)
  have hc : HasDerivAt (fun w : ℂ => chi ((d : ℂ) + w * I))
      (chi ((d : ℂ) + (y : ℂ) * I) * lamC ((d : ℂ) + (y : ℂ) * I) * I) (y : ℂ) :=
    HasDerivAt.comp (h₂ := chi) (h := fun w : ℂ => (d : ℂ) + w * I) (y : ℂ) h hin
  exact hc.comp_ofReal

theorem chi_line_conj (d r x : ℝ) :
    chi ((d : ℂ) + (r : ℂ) * I - (x : ℂ) * I) =
      (starRingEnd ℂ) (chi ((d : ℂ) + ((x - r : ℝ) : ℂ) * I)) := by
  rw [← chi_conj]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem chi_line_continuous_aux {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    Continuous fun x : ℝ => chi ((d : ℂ) + (x : ℂ) * I) :=
  continuous_iff_continuousAt.2 fun x => (chi_line_hasDerivAt hd hd1 x).continuousAt

theorem chi_pair_continuous_aux {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (r : ℝ) :
    Continuous fun x : ℝ =>
      chi ((d : ℂ) + (x : ℂ) * I) * chi ((d : ℂ) + (r : ℂ) * I - (x : ℂ) * I) := by
  refine (chi_line_continuous_aux hd hd1).mul ?_
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hre : ((d : ℂ) + (r : ℂ) * I - (x : ℂ) * I).re = d := by simp
  have hc : ContinuousAt chi ((d : ℂ) + (r : ℂ) * I - (x : ℂ) * I) :=
    chi_continuousAt (by rw [hre]; exact hd) (by rw [hre]; exact hd1)
  have hin : ContinuousAt (fun x : ℝ => (d : ℂ) + (r : ℂ) * I - (x : ℂ) * I) x := by
    fun_prop
  exact ContinuousAt.comp (g := chi) (f := fun x : ℝ => (d : ℂ) + (r : ℂ) * I - (x : ℂ) * I)
    hc hin

theorem abs_arctan_sub_self_le (y : ℝ) : |Real.arctan y - y| ≤ |y| ^ 3 := by
  let f : ℝ → ℝ := fun u => Real.arctan u - u
  have hdiff : ∀ u ∈ Metric.closedBall (0 : ℝ) |y|,
      HasDerivWithinAt f ((1 + u ^ 2)⁻¹ - 1) (Metric.closedBall (0 : ℝ) |y|) u := fun u _ =>
    ((Real.hasDerivAt_arctan' u).sub (hasDerivAt_id u)).hasDerivWithinAt
  have hbd : ∀ u ∈ Metric.closedBall (0 : ℝ) |y|, ‖(1 + u ^ 2)⁻¹ - 1‖ ≤ |y| ^ 2 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    have heq : (1 + u ^ 2)⁻¹ - 1 = -(u ^ 2) / (1 + u ^ 2) := by
      field_simp [h1]
      ring
    rw [Real.norm_eq_abs, heq, abs_div, abs_neg, abs_of_nonneg (sq_nonneg u),
      abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
    have hden : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
    have husq : u ^ 2 ≤ |y| ^ 2 := by
      rw [← sq_abs u]
      gcongr
    exact (div_le_self (sq_nonneg u) hden).trans husq
  have hmvt := (convex_closedBall (0 : ℝ) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbd (Metric.mem_closedBall_self (abs_nonneg y))
    (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
  simpa [f, Real.arctan_zero, sub_zero, dist_zero_right, pow_succ] using hmvt

theorem log_norm_line_bound (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    |Real.log ‖(σ : ℂ) + (t : ℂ) * I‖ - Real.log (|t|)| ≤ σ ^ 2 / (2 * t ^ 2) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hu : 0 ≤ σ ^ 2 / t ^ 2 := by positivity
  have h1 : σ ^ 2 + t ^ 2 = t ^ 2 * (1 + σ ^ 2 / t ^ 2) := by
    field_simp
    ring
  have hpos : 0 < 1 + σ ^ 2 / t ^ 2 := by positivity
  have h2 : 0 ≤ Real.log (1 + σ ^ 2 / t ^ 2) := Real.log_nonneg (by linarith)
  have h3 : Real.log (1 + σ ^ 2 / t ^ 2) ≤ σ ^ 2 / t ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h4 : Real.log ‖(σ : ℂ) + (t : ℂ) * I‖ =
      Real.log t + Real.log (1 + σ ^ 2 / t ^ 2) / 2 := by
    rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity), h1,
      Real.log_mul ht2.ne' hpos.ne', Real.log_pow]
    push_cast
    ring
  have h5 : σ ^ 2 / (2 * t ^ 2) = σ ^ 2 / t ^ 2 / 2 := by field_simp
  rw [h4, Real.log_abs, h5, abs_le]
  constructor <;> linarith

theorem norm_deriv_stirlingRemainder_line {σ t : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ht : 1 ≤ |t|) :
    ‖deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      25 / (12 * t ^ 2) := by
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, abs_zero] at ht
    linarith
  have hs := GLRAnt.AnalyticTools.Gamma.add_mul_I_mem_slitPlane σ ht0
  have hb := GLRAnt.AnalyticTools.Gamma.norm_deriv_stirlingRemainder_le hs
  have hcos := GLRAnt.AnalyticTools.Gamma.cos_half_arg_sq_strip_ge (σ₁ := 0) (σ₂ := 1) (σ := σ)
    (t := t) ⟨hσ0, hσ1⟩ ht
  have hcpos := GLRAnt.AnalyticTools.Gamma.cos_half_arg_pos_of_mem_slitPlane hs
  have hmax : max |(0 : ℝ)| |(1 : ℝ)| = 1 := by
    rw [abs_zero, abs_one]
    exact max_eq_right zero_le_one
  rw [hmax] at hcos
  set c := Real.cos (((σ : ℂ) + (t : ℂ) * I).arg / 2) with hc
  have hc8 : 1 / 8 ≤ c ^ 2 := by
    have h8 : (1 : ℝ) / (4 * (1 ^ 2 + 1)) = 1 / 8 := by norm_num
    rw [h8] at hcos
    exact hcos
  have hinvpos : 0 < c⁻¹ := inv_pos.mpr hcpos
  have hmul : c⁻¹ * c = 1 := inv_mul_cancel₀ hcpos.ne'
  have hinv2 : c⁻¹ ^ 2 ≤ 8 := by
    have h1 : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, hmul, one_pow]
    have h2 : 0 ≤ c⁻¹ ^ 2 := by positivity
    nlinarith
  have hinv1 : c⁻¹ ≤ 3 := by nlinarith
  have hinv3 : c⁻¹ ^ 3 ≤ 24 := by
    have h3 : c⁻¹ ^ 3 = c⁻¹ ^ 2 * c⁻¹ := by ring
    rw [h3]
    nlinarith [sq_nonneg c⁻¹]
  have hnorm : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
    have h := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
    simpa using h
  have htpos : 0 < |t| := by linarith
  have hsq : |t| ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    exact pow_le_pow_left₀ htpos.le hnorm 2
  refine hb.trans ?_
  rw [← sq_abs t]
  exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith)

/-- Stirling asymptotics for the logarithmic derivative of `chi` on a vertical line. -/
theorem lamC_line_asymp {d : ℝ} (hd : 0 < d) (hd1 : d < 1) {y : ℝ} (hy : 2 ≤ y) :
    ‖lamC ((d : ℂ) + (y : ℂ) * I) -
        (-((Real.log (y / (2 * Real.pi)) : ℝ) : ℂ) - (((1 - 2 * d) / (2 * y) : ℝ) : ℂ) * I)‖ ≤
      10 / y ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hy2 : 0 < y ^ 2 := by positivity
  set w2 : ℂ := ((d / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I with hw2
  set w1 : ℂ := (((1 - d) / 2 : ℝ) : ℂ) + ((-(y / 2) : ℝ) : ℂ) * I with hw1
  have e2 : ((d : ℂ) + (y : ℂ) * I) / 2 = w2 := by
    rw [hw2]; push_cast; ring
  have e1 : (1 - ((d : ℂ) + (y : ℂ) * I)) / 2 = w1 := by
    rw [hw1]; push_cast; ring
  have hsum : w1 + w2 = 1 / 2 := by
    rw [hw1, hw2]; push_cast; ring
  have ht1 : (-(y / 2) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < y / 2 := by positivity
    linarith
  have ht2 : (y / 2 : ℝ) ≠ 0 := by positivity
  have habs1 : |(-(y / 2) : ℝ)| = y / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have habs2 : |(y / 2 : ℝ)| = y / 2 := abs_of_pos (by positivity)
  have hs1 : w1 ∈ Complex.slitPlane := GLRAnt.AnalyticTools.Gamma.add_mul_I_mem_slitPlane _ ht1
  have hs2 : w2 ∈ Complex.slitPlane := GLRAnt.AnalyticTools.Gamma.add_mul_I_mem_slitPlane _ ht2
  have hdg1 := GLRAnt.AnalyticTools.Gamma.digamma_eq_stirling hs1
  have hdg2 := GLRAnt.AnalyticTools.Gamma.digamma_eq_stirling hs2
  -- remainder bounds
  have hR1 : ‖deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w1‖ ≤ 25 / (3 * y ^ 2) := by
    have h := norm_deriv_stirlingRemainder_line (σ := (1 - d) / 2) (t := -(y / 2))
      (by linarith) (by linarith) (by rw [habs1]; linarith)
    have e : (25 : ℝ) / (12 * (-(y / 2)) ^ 2) = 25 / (3 * y ^ 2) := by
      field_simp; ring
    rw [e] at h
    exact h
  have hR2 : ‖deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w2‖ ≤ 25 / (3 * y ^ 2) := by
    have h := norm_deriv_stirlingRemainder_line (σ := d / 2) (t := y / 2)
      (by linarith) (by linarith) (by rw [habs2]; linarith)
    have e : (25 : ℝ) / (12 * (y / 2) ^ 2) = 25 / (3 * y ^ 2) := by
      field_simp; ring
    rw [e] at h
    exact h
  -- norms of w1, w2
  have hn1 : y / 2 ≤ ‖w1‖ := by
    have h := Complex.abs_im_le_norm w1
    have him : w1.im = -(y / 2) := by rw [hw1]; simp
    rw [him, habs1] at h
    exact h
  have hn2 : y / 2 ≤ ‖w2‖ := by
    have h := Complex.abs_im_le_norm w2
    have him : w2.im = y / 2 := by rw [hw2]; simp
    rw [him, habs2] at h
    exact h
  have hw1ne : w1 ≠ 0 := Complex.slitPlane_ne_zero hs1
  have hw2ne : w2 ≠ 0 := Complex.slitPlane_ne_zero hs2
  have hinv : 1 / (2 * w1) + 1 / (2 * w2) = 1 / (4 * w1 * w2) := by
    have h : 1 / (2 * w1) + 1 / (2 * w2) = (w1 + w2) / (2 * w1 * w2) := by
      field_simp
      ring
    rw [h, hsum]
    field_simp
    ring
  have hinvn : ‖1 / (4 * w1 * w2)‖ ≤ 1 / y ^ 2 := by
    rw [norm_div, norm_one, norm_mul, norm_mul]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have hprod : y ^ 2 ≤ 4 * ‖w1‖ * ‖w2‖ := by
      have hy2' : (0 : ℝ) ≤ y / 2 := by positivity
      nlinarith [mul_le_mul hn1 hn2 hy2' (hy2'.trans hn1)]
    exact one_div_le_one_div_of_le hy2 hprod
  -- the logarithms
  set A : ℂ := Complex.log w1 + Complex.log w2 - ((2 * Real.log (y / 2) : ℝ) : ℂ) -
    (((1 - 2 * d) / y : ℝ) : ℂ) * I with hA
  have hAre : A.re = Real.log ‖w1‖ + Real.log ‖w2‖ - 2 * Real.log (y / 2) := by
    rw [hA]
    simp [Complex.log_re]
  have hAim : A.im = w1.arg + w2.arg - (1 - 2 * d) / y := by
    rw [hA]
    simp [Complex.log_im]
  have hre_bound : |A.re| ≤ 1 / (2 * y ^ 2) := by
    have b1 := log_norm_line_bound ((1 - d) / 2) ht1
    have b2 := log_norm_line_bound (d / 2) ht2
    rw [habs1] at b1
    rw [habs2] at b2
    have e1' : ((1 - d) / 2) ^ 2 / (2 * (-(y / 2)) ^ 2) = (1 - d) ^ 2 / (2 * y ^ 2) := by
      field_simp
    have e2' : (d / 2) ^ 2 / (2 * (y / 2) ^ 2) = d ^ 2 / (2 * y ^ 2) := by
      field_simp
    rw [e1'] at b1
    rw [e2'] at b2
    have hsplit : A.re = (Real.log ‖w1‖ - Real.log (y / 2)) + (Real.log ‖w2‖ - Real.log (y / 2)) := by
      rw [hAre]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hdd : (1 - d) ^ 2 / (2 * y ^ 2) + d ^ 2 / (2 * y ^ 2) ≤ 1 / (2 * y ^ 2) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  have him_bound : |A.im| ≤ 1 / y ^ 2 := by
    have a1 : w1.arg = -(Real.pi / 2) - Real.arctan ((1 - d) / 2 / (-(y / 2))) :=
      GLRAnt.AnalyticTools.Gamma.arg_add_mul_I_of_neg (by linarith [habs1, abs_pos.mpr ht1])
    have a2 : w2.arg = Real.pi / 2 - Real.arctan (d / 2 / (y / 2)) :=
      GLRAnt.AnalyticTools.Gamma.arg_add_mul_I_of_pos (by positivity)
    have q1 : (1 - d) / 2 / (-(y / 2)) = -((1 - d) / y) := by
      field_simp
    have q2 : d / 2 / (y / 2) = d / y := by
      field_simp
    rw [q1, Real.arctan_neg] at a1
    rw [q2] at a2
    have c1 := abs_arctan_sub_self_le ((1 - d) / y)
    have c2 := abs_arctan_sub_self_le (d / y)
    have hsplit : A.im = (Real.arctan ((1 - d) / y) - (1 - d) / y) -
        (Real.arctan (d / y) - d / y) := by
      rw [hAim, a1, a2]
      field_simp
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    have g1 : |(1 - d) / y| ^ 3 ≤ 1 / y ^ 3 := by
      rw [abs_of_nonneg (by apply div_nonneg <;> linarith), div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (1 - d) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    have g2 : |d / y| ^ 3 ≤ 1 / y ^ 3 := by
      rw [abs_of_nonneg (by apply div_nonneg <;> linarith), div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : d ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hd.le hd1.le 3
      linarith
    have g3 : 1 / y ^ 3 + 1 / y ^ 3 ≤ 1 / y ^ 2 := by
      have e3 : 1 / y ^ 3 + 1 / y ^ 3 = (2 / y) * (1 / y ^ 2) := by
        field_simp
        norm_num
      rw [e3]
      have h2y : 2 / y ≤ 1 := by
        rw [div_le_one hy0]
        exact hy
      have : 0 ≤ 1 / y ^ 2 := by positivity
      nlinarith
    linarith
  have hAn : ‖A‖ ≤ 3 / (2 * y ^ 2) := by
    refine (Complex.norm_le_abs_re_add_abs_im A).trans ?_
    have e : (3 : ℝ) / (2 * y ^ 2) = 1 / (2 * y ^ 2) + 1 / y ^ 2 := by
      field_simp
      ring
    rw [e]
    linarith
  -- assemble
  have hlog : Real.log (y / (2 * Real.pi)) = Real.log (y / 2) - Real.log Real.pi := by
    have e : y / (2 * Real.pi) = y / 2 / Real.pi := by
      field_simp
    rw [e, Real.log_div (by positivity) Real.pi_ne_zero]
  have hE : lamC ((d : ℂ) + (y : ℂ) * I) -
        (-((Real.log (y / (2 * Real.pi)) : ℝ) : ℂ) - (((1 - 2 * d) / (2 * y) : ℝ) : ℂ) * I) =
      -A / 2 + (1 / (2 * w1) + 1 / (2 * w2)) / 2 -
        (deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w1 +
          deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w2) / 2 := by
    unfold lamC
    rw [e1, e2, hdg1, hdg2, hA, hlog]
    push_cast
    ring
  rw [hE, hinv]
  have t1 : ‖-A / 2‖ ≤ 3 / (4 * y ^ 2) := by
    rw [norm_div, norm_neg]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have e : (3 : ℝ) / (4 * y ^ 2) = 3 / (2 * y ^ 2) / 2 := by
      field_simp
      ring
    rw [e]
    linarith
  have t2 : ‖1 / (4 * w1 * w2) / 2‖ ≤ 1 / (2 * y ^ 2) := by
    rw [norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have e : (1 : ℝ) / (2 * y ^ 2) = 1 / y ^ 2 / 2 := by
      field_simp
    rw [e]
    linarith
  have t3 : ‖(deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w1 +
          deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w2) / 2‖ ≤ 25 / (3 * y ^ 2) := by
    rw [norm_div]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have := norm_add_le (deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w1)
      (deriv GLRAnt.AnalyticTools.Gamma.stirlingRemainder w2)
    linarith
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have efin : (10 : ℝ) / y ^ 2 = 3 / (4 * y ^ 2) + 1 / (2 * y ^ 2) + 25 / (3 * y ^ 2) +
      5 / (12 * y ^ 2) := by
    field_simp
    ring
  have hpos5 : (0 : ℝ) ≤ 5 / (12 * y ^ 2) := by positivity
  rw [efin]
  linarith

/-- Stirling asymptotics for the modulus of `chi` on a vertical line. -/
theorem norm_chi_line {d : ℝ} (hd : 0 < d) (hd1 : d < 1) {y : ℝ} (hy : 2 ≤ y) :
    ∃ ρ : ℝ, ‖chi ((d : ℂ) + (y : ℂ) * I)‖ =
        Real.exp ((1 / 2 - d) * Real.log (y / (2 * Real.pi)) + ρ) ∧ |ρ| ≤ 10 / y := by
  have hy0 : 0 < y := by linarith
  have habs1 : |(-(y / 2) : ℝ)| = y / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have habs2 : |(y / 2 : ℝ)| = y / 2 := abs_of_pos (by positivity)
  have hy2 : (0 : ℝ) < y / 2 := by positivity
  obtain ⟨r1, hg1, hr1⟩ := GLRAnt.AnalyticTools.Gamma.norm_complex_gamma_strip_log_error_le
    (σ₁ := 0) (σ₂ := 1) (σ := (1 - d) / 2) (t := -(y / 2))
    ⟨by linarith, by linarith⟩ (by rw [habs1]; linarith)
  obtain ⟨r2, hg2, hr2⟩ := GLRAnt.AnalyticTools.Gamma.norm_complex_gamma_strip_log_error_le
    (σ₁ := 0) (σ₂ := 1) (σ := d / 2) (t := y / 2)
    ⟨by linarith, by linarith⟩ (by rw [habs2]; linarith)
  have hconst : GLRAnt.AnalyticTools.Gamma.stirlingStripErrorConst 0 1 = 5 / 2 := by
    have hmax : max |(0 : ℝ)| |(1 : ℝ)| = 1 := by
      rw [abs_zero, abs_one]
      exact max_eq_right zero_le_one
    simp only [GLRAnt.AnalyticTools.Gamma.stirlingStripErrorConst, hmax]
    norm_num
  rw [hconst, habs1] at hr1
  rw [hconst, habs2] at hr2
  rw [habs1] at hg1
  rw [habs2] at hg2
  have e2 : ((d : ℂ) + (y : ℂ) * I) / 2 = ((d / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have e1 : (1 - ((d : ℂ) + (y : ℂ) * I)) / 2 =
      (((1 - d) / 2 : ℝ) : ℂ) + ((-(y / 2) : ℝ) : ℂ) * I := by
    push_cast; ring
  refine ⟨r1 - r2, ?_, ?_⟩
  · have hpi : ‖(Real.pi : ℂ) ^ ((d : ℂ) + (y : ℂ) * I - 1 / 2)‖ =
        Real.exp (Real.log Real.pi * (d - 1 / 2)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos]
      congr 2
      simp
    have hlog : Real.log (y / (2 * Real.pi)) = Real.log (y / 2) - Real.log Real.pi := by
      have e : y / (2 * Real.pi) = y / 2 / Real.pi := by
        field_simp
      rw [e, Real.log_div (by positivity) Real.pi_ne_zero]
    have key : Real.exp ((1 / 2 - d) * Real.log (y / (2 * Real.pi)) + (r1 - r2)) =
        Real.exp (Real.log Real.pi * (d - 1 / 2)) *
          (Real.exp (Real.log (y / 2) * ((1 - d) / 2 - 1 / 2)) * Real.exp r1) /
          (Real.exp (Real.log (y / 2) * (d / 2 - 1 / 2)) * Real.exp r2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, hlog]
      congr 1
      ring
    unfold chi
    rw [norm_div, norm_mul, e1, e2, hg1, hg2, hpi, key,
      Real.rpow_def_of_pos hy2, Real.rpow_def_of_pos hy2]
    have hS : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hE : 0 < Real.exp (-(Real.pi / 2) * (y / 2)) := Real.exp_pos _
    have hx2 : 0 < Real.exp (Real.log (y / 2) * (d / 2 - 1 / 2)) := Real.exp_pos _
    have hx3 : 0 < Real.exp r2 := Real.exp_pos _
    field_simp
  · have h := abs_sub r1 r2
    have e : (10 : ℝ) / y = 5 / 2 / (y / 2) + 5 / 2 / (y / 2) := by
      field_simp
      ring
    rw [e]
    linarith

end StirlingAux

end

end GouLegendre
