import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.SymmetricAFE
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaStirling

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Gamma

noncomputable section
/-! ### 4. Stirling approximation of `G4 t w` on `Re w = 1/4` -/

private lemma norm_log_one_add_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hmem : ∀ u ∈ Set.uIcc (0 : ℝ) 1, (1 : ℂ) + (u : ℂ) * z ∈ Complex.slitPlane := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have hre : -‖(u : ℂ) * z‖ ≤ ((u : ℂ) * z).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have hnorm : ‖(u : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      nlinarith [norm_nonneg z, hu.2]
    simp only [add_re, one_re]; linarith
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.log (1 + (x : ℂ) * z) - (x : ℂ) * z)
        (-((u : ℂ) * z ^ 2) / (1 + (u : ℂ) * z)) u := by
    intro u hu
    have hC : HasDerivAt (fun w : ℂ => Complex.log ((1 : ℂ) + w * z) - w * z)
        (-((u : ℂ) * z ^ 2) / ((1 : ℂ) + (u : ℂ) * z)) (u : ℂ) := by
      have hlinC : HasDerivAt (fun w : ℂ => w * z) z (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).mul_const z
      have h1C : HasDerivAt (fun w : ℂ => (1 : ℂ) + w * z) z (u : ℂ) := hlinC.const_add (1 : ℂ)
      have hlogC0 := HasDerivAt.comp (u : ℂ) (Complex.hasDerivAt_log (hmem u hu)) h1C
      have hlogC : HasDerivAt (fun w : ℂ => Complex.log ((1 : ℂ) + w * z))
          (((1 : ℂ) + (u : ℂ) * z)⁻¹ * z) (u : ℂ) := hlogC0
      refine (hlogC.sub hlinC).congr_deriv ?_
      have hne : (1 : ℂ) + (u : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero (hmem u hu)
      rw [eq_div_iff hne, sub_mul, mul_right_comm, inv_mul_cancel₀ hne]; ring
    exact hC.comp_ofReal
  have hcont : ContinuousOn (fun u : ℝ => -((u : ℂ) * z ^ 2) / (1 + (u : ℂ) * z)) (Set.uIcc 0 1) := by
    intro u hu
    have hne : (1 : ℂ) + (u : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero (hmem u hu)
    have h1 : Continuous (fun x : ℝ => -((x : ℂ) * z ^ 2)) :=
      (Complex.continuous_ofReal.mul continuous_const).neg
    have h2 : Continuous (fun x : ℝ => (1 : ℂ) + (x : ℂ) * z) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (h1.continuousAt.div h2.continuousAt hne).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.log_one,
    sub_zero] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => -((u : ℂ) * z ^ 2) / (1 + (u : ℂ) * z)) (C := 2 * ‖z‖ ^ 2) (fun u hu => by
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1.le]
      have hden : 1 / 2 ≤ ‖(1 : ℂ) + (u : ℂ) * z‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-((u : ℂ) * z))
        rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hu.1.le] at h
        nlinarith [norm_nonneg z, hu.2]
      calc u * ‖z‖ ^ 2 / ‖(1 : ℂ) + (u : ℂ) * z‖
          ≤ (1 * ‖z‖ ^ 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hu.2 (sq_nonneg _))
              (by norm_num) hden
        _ = 2 * ‖z‖ ^ 2 := by ring)
  simpa using hle

private lemma norm_exp_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 3 * ‖z‖ := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z)) (z * Complex.exp ((u : ℂ) * z)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const z
    simpa [mul_comm] using h1.cexp
  have hcont : Continuous (fun u : ℝ => z * Complex.exp ((u : ℂ) * z)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.continuousOn.intervalIntegrable
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => z * Complex.exp ((u : ℂ) * z)) (C := 3 * ‖z‖) (fun u hu => by
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_exp]
      have hre : ((u : ℂ) * z).re ≤ 1 := by
        have h1 := le_trans (le_abs_self _) (Complex.abs_re_le_norm ((u : ℂ) * z))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1.le] at h1
        nlinarith [norm_nonneg z, hu.2]
      have hexp : Real.exp ((u : ℂ) * z).re ≤ 3 :=
        (Real.exp_le_exp.mpr hre).trans (by linarith [Real.exp_one_lt_d9])
      exact (mul_le_mul_of_nonneg_left hexp (norm_nonneg z)).trans_eq (mul_comm _ _))
  simpa using hle

private lemma log_add_log_conj_half (t : ℝ) (_ht : 2 ≤ t) :
    Complex.log ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) +
      Complex.log ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      ((Real.log (t ^ 2 + 1 / 4) : ℝ) : ℂ) := by
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hconj : (1 / 2 : ℂ) - (t : ℂ) * Complex.I = starRingEnd ℂ z := by
    apply Complex.ext <;> simp [z]
  change Complex.log z + Complex.log ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) = _
  rw [hconj, Complex.log_conj]
  · have hre : (Complex.log z + starRingEnd ℂ (Complex.log z)) = ((2 * (Complex.log z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [hre, Complex.log_re]
    congr 1
    have hnorm_sq : ‖z‖ ^ 2 = t ^ 2 + 1 / 4 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [z, Complex.normSq_apply]; ring
    have h2eq : (2 : ℝ) * Real.log ‖z‖ = ((2 : ℕ) : ℝ) * Real.log ‖z‖ := by norm_num
    rw [h2eq, ← Real.log_pow, hnorm_sq]
  · have harg : |z.arg| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]; left; simp [z]
    intro h
    have := abs_lt.mp harg
    linarith [Real.pi_pos]

set_option maxHeartbeats 1200000 in
lemma norm_G4_sub_asymptotic_quarter :
    ∃ K : ℝ, 0 < K ∧ ∀ {t v : ℝ}, 2 ≤ t →
      ‖(G4 t ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) -
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I)))) *
        Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ ≤
        K * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4) := by
  obtain ⟨K0, hK0, hG4_bd⟩ := norm_G4_exp_strip_le (a := 1 / 4) (b := 1 / 4) (by norm_num) le_rfl
  -- Polynomial times Gaussian bound: `(1 + |v|)^3 * exp(-v^2/4) ≤ 256`
  have hpoly_gauss : ∀ v : ℝ, (1 + |v|) ^ 3 * Real.exp (-v ^ 2 / 4) ≤ 256 := by
    intro v
    have h1 : Real.exp (v ^ 2 / 4) ≥ 1 + v ^ 2 / 4 + (v ^ 2 / 4) ^ 2 / 2 := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ v ^ 2 / 4 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, div_one, zero_add, pow_one] at this
      norm_num at this ⊢; linarith
    have hinv : Real.exp (-v ^ 2 / 4) * Real.exp (v ^ 2 / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hle : (1 + |v|) ^ 3 ≤ 256 * (1 + v ^ 2 / 4 + (v ^ 2 / 4) ^ 2 / 2) := by
      have hab : |v| ^ 2 = v ^ 2 := sq_abs v
      have h3 : (1 + |v|) ^ 3 = 1 + 3 * |v| + 3 * v ^ 2 + |v| * v ^ 2 := by
        rw [show (1 + |v|) ^ 3 = 1 + 3 * |v| + 3 * |v| ^ 2 + |v| * |v| ^ 2 by ring, hab]
      rw [h3]
      nlinarith [sq_nonneg (|v| - 1), sq_nonneg (v ^ 2 - 4), abs_nonneg v]
    have hpos := Real.exp_pos (-v ^ 2 / 4)
    have h2 : (1 + |v|) ^ 3 * Real.exp (-v ^ 2 / 4) ≤ 256 * (Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2 / 4)) := by
      nlinarith
    linarith [mul_comm (Real.exp (v ^ 2 / 4)) (Real.exp (-v ^ 2 / 4))]
  -- Trivial fallback bound whenever `C_triv * (1 + |v|)^3 ≥ t`
  have htriv : ∀ {t v : ℝ} {M : ℝ}, 2 ≤ t → 0 < M → t ≤ M * (1 + |v|) ^ 3 →
      ‖(G4 t ((1 / 4 : ℂ) + (v : ℂ) * Complex.I) -
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((1 / 4 : ℂ) + (v : ℂ) * Complex.I)))) *
        Complex.exp (((1 / 4 : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ ≤
        (K0 + 2) * 256 * M * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4) := by
    intro t v M ht hM hle
    have ht0 : 0 < t := by linarith
    let w : ℂ := (1 / 4 : ℂ) + (v : ℂ) * Complex.I
    have hG := hG4_bd (t := t) (x := 1 / 4) (v := v) ht ⟨le_rfl, le_rfl⟩
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hG
    have hasym : ‖(((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2)‖ ≤
        2 * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_exp]
      have hre2w : (2 * w).re = 1 / 2 := by simp [w]; norm_num
      have hrew2 : (w ^ 2).re = 1 / 16 - v ^ 2 := by simp [w, pow_two]; norm_num
      rw [hre2w, hrew2]
      have hpi : t / (2 * Real.pi) ≤ t := div_le_self ht0.le (by linarith [Real.two_le_pi])
      have hp : (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hpi (by norm_num)
      have he : Real.exp (1 / 16 - v ^ 2) ≤ 2 * Real.exp (-v ^ 2 / 2) := by
        rw [show (1 / 16 : ℝ) - v ^ 2 = (1 / 16 - v ^ 2 / 2) + (-v ^ 2 / 2) by ring, Real.exp_add]
        have h16' : Real.exp (1 / 16 - v ^ 2 / 2) ≤ 2 := by
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])).trans hlt
        exact mul_le_mul_of_nonneg_right h16' (Real.exp_pos _).le
      have hm := mul_le_mul hp he (Real.exp_pos _).le (by positivity)
      linarith
    have hcomb : ‖(G4 t w - (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w))) * Complex.exp (w ^ 2)‖ ≤
        (K0 + 2) * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2) := by
      rw [sub_mul]
      have h21 : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      rw [h21] at hG
      exact (norm_sub_le _ _).trans (by linarith)
    have hsplit_exp : Real.exp (-v ^ 2 / 2) = Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have ht_inv : t ^ (1 / 2 : ℝ) ≤ M * (1 + |v|) ^ 3 * t ^ (-(1 / 2 : ℝ)) := by
      have h1 : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' ht0.le (by norm_num)]; norm_num
      calc t ^ (1 / 2 : ℝ) = t * t ^ (-(1 / 2 : ℝ)) := h1.symm
        _ ≤ (M * (1 + |v|) ^ 3) * t ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
    calc ‖(G4 t w - (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w))) * Complex.exp (w ^ 2)‖
        ≤ (K0 + 2) * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2) := hcomb
      _ ≤ (K0 + 2) * (M * (1 + |v|) ^ 3 * t ^ (-(1 / 2 : ℝ))) *
            (Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4)) := by
          rw [hsplit_exp]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_inv (by positivity))
            (by positivity)
      _ = (K0 + 2) * M * ((1 + |v|) ^ 3 * Real.exp (-v ^ 2 / 4)) * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-v ^ 2 / 4) := by ring
      _ ≤ (K0 + 2) * M * 256 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4) := by
          gcongr; exact hpoly_gauss v
      _ = (K0 + 2) * 256 * M * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4) := by ring
  -- Main Stirling constant
  let C_st : ℝ := 400
  refine ⟨max ((K0 + 2) * 256 * C_st) (6 * 256 * C_st), by positivity, ?_⟩
  intro t v ht
  have ht0 : 0 < t := by linarith
  by_cases hbig : t ≤ C_st * (1 + |v|) ^ 3
  · exact (htriv ht (by dsimp [C_st]; positivity) hbig).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le)
  · push Not at hbig
    -- Now `400 * (1 + |v|)^3 < t`, so `|v| ≤ t / 8` and `t ≥ 400`!
    have ht_large : 400 ≤ t := by
      have : (1 : ℝ) ≤ (1 + |v|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg v])
      dsimp [C_st] at hbig; nlinarith
    have hv_small : 1 + |v| ≤ t / 400 := by
      have : (1 + |v|) ≤ (1 + |v|) ^ 3 := by
        have h1 : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
        nlinarith [sq_nonneg (1 + |v|)]
      dsimp [C_st] at hbig; linarith
    let w : ℂ := (1 / 4 : ℂ) + (v : ℂ) * Complex.I
    have hw_norm : ‖w‖ ≤ 1 + |v| := by
      have h := norm_add_le (1 / 4 : ℂ) ((v : ℂ) * Complex.I)
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
      have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      linarith
    let z₁ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    let z₂ : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
    have hz₁_ge : t ≤ ‖z₁‖ := by simpa [z₁, abs_of_pos ht0] using Complex.abs_im_le_norm z₁
    have hz₂_ge : t ≤ ‖z₂‖ := by simpa [z₂, abs_neg, abs_of_pos ht0] using Complex.abs_im_le_norm z₂
    have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hz₂_ne : z₂ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hz₁1_ge : t ≤ ‖z₁ - 1‖ := by simpa [z₁, abs_of_pos ht0] using Complex.abs_im_le_norm (z₁ - 1)
    have hz₂1_ge : t ≤ ‖z₂ - 1‖ := by simpa [z₂, abs_neg, abs_of_pos ht0] using Complex.abs_im_le_norm (z₂ - 1)
    have hz₁1_ne : z₁ - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hz₂1_ne : z₂ - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    -- Helper: Stirling ratio for a single sign `z` (`z = z₁` or `z = z₂`)
    have hsingle : ∀ (z : ℂ), z.re = 1 / 2 → |z.im| = t →
        ∃ E : ℂ, ‖E‖ ≤ 50 * (1 + |v|) ^ 3 / t ∧
          xiFac (z + w) / xiFac z =
            Complex.exp ((w / 2) * (Complex.log z - Complex.log ((2 * Real.pi : ℝ) : ℂ)) + E) := by
      intro z hzre hzim
      have hz_ge : t ≤ ‖z‖ := by
        have := Complex.abs_im_le_norm z; rwa [hzim] at this
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hz1_ge : t ≤ ‖z - 1‖ := by
        have := Complex.abs_im_le_norm (z - 1); simp [hzim] at this; exact this
      have hz1_ne : z - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hz_slit : z / 2 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hzre]))
      have hzw_slit : (z + w) / 2 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hzre, w]; norm_num))
      have hz_slit1 : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
      have hzw_slit1 : z + w ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hzre, w]; norm_num))
      -- Norms of small ratios `w / z` and `w / (z - 1)`
      have hwz_le : ‖w / z‖ ≤ (1 + |v|) / t := by
        rw [norm_div]; exact div_le_div₀ (by positivity) hw_norm ht0 hz_ge
      have hwz_half : ‖w / z‖ ≤ 1 / 2 := hwz_le.trans (by rw [div_le_iff₀ ht0]; linarith)
      have hwz1_le : ‖w / (z - 1)‖ ≤ (1 + |v|) / t := by
        rw [norm_div]; exact div_le_div₀ (by positivity) hw_norm ht0 hz1_ge
      have hwz1_half : ‖w / (z - 1)‖ ≤ 1 / 2 := hwz1_le.trans (by rw [div_le_iff₀ ht0]; linarith)
      have h1wz_eq : 1 + w / z = (z + w) / z := by field_simp [hz_ne]
      have h1wz1_eq : 1 + w / (z - 1) = (z + w - 1) / (z - 1) := by field_simp [hz1_ne]; ring
      have hlog_div : Complex.log ((z + w) / 2) - Complex.log (z / 2) = Complex.log (1 + w / z) := by
        have hprod : (z + w) / 2 = (z / 2) * (1 + w / z) := by field_simp [hz_ne]
        have hre_pos : 0 < (1 + w / z).re := by
          have := Complex.abs_re_le_norm (w / z)
          have h2 := (abs_le.mp (this.trans hwz_half)).1
          simp; linarith
        have harg_z : |(z / 2).arg| < Real.pi / 2 := by
          rw [Complex.abs_arg_lt_pi_div_two_iff]; left; simp [hzre]
        have harg_1 : |(1 + w / z).arg| < Real.pi / 2 := by
          rw [Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl hre_pos
        have harg_sum : (z / 2).arg + (1 + w / z).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
          constructor <;> linarith [abs_lt.mp harg_z, abs_lt.mp harg_1]
        rw [hprod, Complex.log_mul (div_ne_zero hz_ne two_ne_zero)
          (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))) harg_sum]
        ring
      have hlog_z2 : Complex.log (z / 2) = Complex.log z - Complex.log 2 := by
        have hprod : z = (z / 2) * 2 := by ring
        have harg_z : |(z / 2).arg| < Real.pi / 2 := by
          rw [Complex.abs_arg_lt_pi_div_two_iff]; left; simp [hzre]
        have harg_2 : (2 : ℂ).arg = 0 := by simp
        have harg_sum : (z / 2).arg + (2 : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
          rw [harg_2, add_zero]; constructor <;> linarith only [abs_lt.mp harg_z, Real.pi_pos]
        have h2 : Complex.log z = Complex.log (z / 2) + Complex.log 2 := by
          nth_rw 1 [hprod]
          rw [Complex.log_mul (div_ne_zero hz_ne two_ne_zero) two_ne_zero harg_sum]
        linear_combination -h2
      have hlog_2pi : Complex.log ((2 * Real.pi : ℝ) : ℂ) = Complex.log 2 + Complex.log (Real.pi : ℂ) := by
        rw [← Complex.ofReal_log (by positivity), Real.log_mul (by norm_num) Real.pi_ne_zero,
          Complex.ofReal_add, Complex.ofReal_log (by norm_num), Complex.ofReal_log Real.pi_pos.le]
        simp
      -- Stirling remainder bounds for `z / 2` and `(z + w) / 2`
      have hst1 : ‖stirlingRemainder (z / 2)‖ ≤ 3 / t := by
        have hre' : (z / 2).re = 1 / 4 := by simp [hzre]; norm_num
        have him' : (z / 2).im = z.im / 2 := by simp
        have hrep : z / 2 = ((1 / 4 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre', him']
        rw [hrep]
        have hbd := norm_stirlingRemainder_strip_le (σ₁ := 0) (σ₂ := 1) (σ := 1 / 4) (t := z.im / 2)
          ⟨by norm_num, by norm_num⟩ (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hzim]; linarith)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hzim] at hbd
        have hle1 : (4 * (max |(0 : ℝ)| |(1 : ℝ)|) ^ 2 + 5) / (12 * (t / 2)) ≤ 3 / t := by
          norm_num
          rw [div_le_div_iff₀ (by positivity) ht0]; linarith
        exact hbd.trans hle1
      have hst2 : ‖stirlingRemainder ((z + w) / 2)‖ ≤ 3 / t := by
        have hre' : ((z + w) / 2).re = 3 / 8 := by simp [hzre, w]; norm_num
        have him' : ((z + w) / 2).im = (z.im + v) / 2 := by simp [w]
        have hrep : (z + w) / 2 = ((3 / 8 : ℝ) : ℂ) + (((z.im + v) / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre', him']
        rw [hrep]
        have him_ge : t / 2 ≤ |z.im + v| := by
          have := abs_sub_abs_le_abs_sub z.im (-v)
          rw [sub_neg_eq_add, abs_neg, hzim] at this
          linarith only [this, hv_small, ht_large]
        have hbd := norm_stirlingRemainder_strip_le (σ₁ := 0) (σ₂ := 1) (σ := 3 / 8) (t := (z.im + v) / 2)
          ⟨by norm_num, by norm_num⟩ (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [him_ge, ht_large])
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
        have h9 : (4 * (max |(0 : ℝ)| |(1 : ℝ)|) ^ 2 + 5) / (12 * (|z.im + v| / 2)) ≤ 3 / t := by
          norm_num
          rw [div_le_div_iff₀ (by linarith only [him_ge, ht0]) ht0]; linarith only [him_ge]
        exact hbd.trans h9
      -- Assemble `xiFac (z + w) / xiFac z = exp(...)`
      let E : ℂ := Complex.log (1 + w / z) + Complex.log (1 + w / (z - 1)) +
        (((z + w) / 2 - 1 / 2) * Complex.log (1 + w / z) - w / 2) +
        stirlingRemainder ((z + w) / 2) - stirlingRemainder (z / 2)
      refine ⟨E, ?_, ?_⟩
      · -- Norm bound on `E`
        have hl1 := norm_log_one_add_sub_le hwz_half
        have hl2 := norm_log_one_add_sub_le hwz1_half
        have hlog1_bd : ‖Complex.log (1 + w / z)‖ ≤ 2 * (1 + |v|) / t := by
          have h := (norm_sub_le (Complex.log (1 + w / z) - w / z) (-(w / z)))
          rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
          have hsq : ‖w / z‖ ^ 2 ≤ ‖w / z‖ / 2 := by nlinarith only [hwz_half, norm_nonneg (w / z)]
          have h2eq : 2 * ((1 + |v|) / t) = 2 * (1 + |v|) / t := by ring
          linarith only [h, hl1, hsq, hwz_le, h2eq]
        have hlog2_bd : ‖Complex.log (1 + w / (z - 1))‖ ≤ 2 * (1 + |v|) / t := by
          have h := (norm_sub_le (Complex.log (1 + w / (z - 1)) - w / (z - 1)) (-(w / (z - 1))))
          rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
          have hsq : ‖w / (z - 1)‖ ^ 2 ≤ ‖w / (z - 1)‖ / 2 := by nlinarith only [hwz1_half, norm_nonneg (w / (z - 1))]
          have h2eq : 2 * ((1 + |v|) / t) = 2 * (1 + |v|) / t := by ring
          linarith only [h, hl2, hsq, hwz1_le, h2eq]
        have hmid_eq : ((z + w) / 2 - 1 / 2) * Complex.log (1 + w / z) - w / 2 =
            ((z + w) / 2 - 1 / 2) * (Complex.log (1 + w / z) - w / z) +
              ((w - 1) / 2) * (w / z) := by
          field_simp [hz_ne]; ring
        have hmid_bd : ‖((z + w) / 2 - 1 / 2) * Complex.log (1 + w / z) - w / 2‖ ≤
            10 * (1 + |v|) ^ 3 / t := by
          rw [hmid_eq]
          have hzm : ‖(z + w) / 2 - 1 / 2‖ ≤ 2 * t := by
            have hz_le : ‖z‖ ≤ t + 1 := by
              have h1 := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
              rw [Complex.re_add_im z] at h1
              simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                hzre, hzim] at h1
              norm_num at h1; linarith only [h1]
            calc ‖(z + w) / 2 - 1 / 2‖ ≤ ‖(z + w) / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
              _ ≤ (‖z‖ + ‖w‖) / 2 + 1 / 2 := by
                  rw [norm_div, Complex.norm_ofNat]
                  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
                  linarith only [norm_add_le z w, hhalf]
              _ ≤ 2 * t := by linarith only [hz_le, hw_norm, hv_small, ht_large]
          have h1 : ‖((z + w) / 2 - 1 / 2) * (Complex.log (1 + w / z) - w / z)‖ ≤
              4 * (1 + |v|) ^ 2 / t := by
            rw [norm_mul]
            have hsq : ‖w / z‖ ^ 2 ≤ ((1 + |v|) / t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwz_le 2
            have hl1' : ‖Complex.log (1 + w / z) - w / z‖ ≤ 2 * ((1 + |v|) / t) ^ 2 :=
              hl1.trans (by linarith only [hsq])
            calc ‖(z + w) / 2 - 1 / 2‖ * ‖Complex.log (1 + w / z) - w / z‖
                ≤ (2 * t) * (2 * ((1 + |v|) / t) ^ 2) :=
                  mul_le_mul hzm hl1' (norm_nonneg _) (by positivity)
              _ = 4 * (1 + |v|) ^ 2 / t := by field_simp [ht0.ne']; ring
          have h2 : ‖((w - 1) / 2) * (w / z)‖ ≤ (1 + |v|) ^ 2 / t := by
            rw [norm_mul, norm_div, Complex.norm_ofNat]
            have hw1 : ‖w - 1‖ ≤ 2 * (1 + |v|) := by
              calc ‖w - 1‖ ≤ ‖w‖ + 1 := by simpa using norm_sub_le w 1
                _ ≤ 2 * (1 + |v|) := by linarith only [hw_norm, abs_nonneg v]
            calc ‖w - 1‖ / 2 * ‖w / z‖ ≤ (2 * (1 + |v|) / 2) * ((1 + |v|) / t) :=
                  mul_le_mul (by linarith only [hw1]) hwz_le (norm_nonneg _) (by positivity)
              _ = (1 + |v|) ^ 2 / t := by ring
          have h1v : (1 : ℝ) ≤ 1 + |v| := by linarith only [abs_nonneg v]
          have h23 : (1 + |v|) ^ 2 ≤ (1 + |v|) ^ 3 := by nlinarith only [h1v]
          have hdiv : 5 * (1 + |v|) ^ 2 / t ≤ 10 * (1 + |v|) ^ 3 / t :=
            div_le_div_of_nonneg_right (by nlinarith only [h1v, h23]) ht0.le
          have htri := norm_add_le (((z + w) / 2 - 1 / 2) * (Complex.log (1 + w / z) - w / z))
            (((w - 1) / 2) * (w / z))
          have h41 : 4 * (1 + |v|) ^ 2 / t + (1 + |v|) ^ 2 / t = 5 * (1 + |v|) ^ 2 / t := by ring
          linarith only [htri, h1, h2, h41, hdiv]
        have h1v : (1 : ℝ) ≤ 1 + |v| := by linarith [abs_nonneg v]
        have h13 : (1 + |v|) ≤ (1 + |v|) ^ 3 := by nlinarith [sq_nonneg (1 + |v|)]
        have h03 : (1 : ℝ) ≤ (1 + |v|) ^ 3 := one_le_pow₀ h1v
        dsimp only [E]
        have t1 := norm_sub_le (Complex.log (1 + w / z) + Complex.log (1 + w / (z - 1)) +
            (((z + w) / 2 - 1 / 2) * Complex.log (1 + w / z) - w / 2) +
            stirlingRemainder ((z + w) / 2)) (stirlingRemainder (z / 2))
        have t2 := norm_add_le (Complex.log (1 + w / z) + Complex.log (1 + w / (z - 1)) +
            (((z + w) / 2 - 1 / 2) * Complex.log (1 + w / z) - w / 2)) (stirlingRemainder ((z + w) / 2))
        have t3 := norm_add_le (Complex.log (1 + w / z) + Complex.log (1 + w / (z - 1)))
            (((z + w) / 2 - 1 / 2) * Complex.log (1 + w / z) - w / 2)
        have t4 := norm_add_le (Complex.log (1 + w / z)) (Complex.log (1 + w / (z - 1)))
        have hsum_le : 2 * (1 + |v|) / t + 2 * (1 + |v|) / t + 10 * (1 + |v|) ^ 3 / t + 3 / t + 3 / t ≤
            50 * (1 + |v|) ^ 3 / t := by
          rw [← add_div, ← add_div, ← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) ht0.le
        linarith
      · -- Exact exponential identity for `xiFac (z + w) / xiFac z`
        unfold xiFac Complex.Gammaℝ
        rw [complex_gamma_eq_stirling hzw_slit, complex_gamma_eq_stirling hz_slit]
        have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have h1wz_ne : 1 + w / z ≠ 0 := by
          intro h; have := Complex.abs_re_le_norm (w / z)
          have h1 : (1 + w / z).re = 0 := by rw [h]; simp
          simp at h1; linarith [(abs_le.mp (this.trans hwz_half)).1]
        have h1wz1_ne : 1 + w / (z - 1) ≠ 0 := by
          intro h; have := Complex.abs_re_le_norm (w / (z - 1))
          have h1 : (1 + w / (z - 1)).re = 0 := by rw [h]; simp
          simp at h1; linarith [(abs_le.mp (this.trans hwz1_half)).1]
        have hzw_div : (z + w) / z = Complex.exp (Complex.log (1 + w / z)) := by
          rw [← h1wz_eq, Complex.exp_log h1wz_ne]
        have hzw1_div : (z + w - 1) / (z - 1) = Complex.exp (Complex.log (1 + w / (z - 1))) := by
          rw [← h1wz1_eq, Complex.exp_log h1wz1_ne]
        have hpi_pow : (Real.pi : ℂ) ^ (-(z + w) / 2) / (Real.pi : ℂ) ^ (-z / 2) =
            Complex.exp (-(w / 2) * Complex.log (Real.pi : ℂ)) := by
          rw [← Complex.cpow_sub _ _ hpi_ne, Complex.cpow_def_of_ne_zero hpi_ne]
          congr 1; ring
        have hgam_pow : ((z + w) / 2) ^ ((z + w) / 2 - 1 / 2) / (z / 2) ^ (z / 2 - 1 / 2) =
            Complex.exp ((w / 2) * Complex.log (z / 2) +
              ((z + w) / 2 - 1 / 2) * Complex.log (1 + w / z)) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hzw_slit),
            Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz_slit),
            ← Complex.exp_sub]
          congr 1
          have hlog_eq : Complex.log ((z + w) / 2) = Complex.log (z / 2) + Complex.log (1 + w / z) := by
            linear_combination hlog_div
          rw [hlog_eq]; ring
        have hexp_ratio : Complex.exp (-((z + w) / 2) + stirlingRemainder ((z + w) / 2)) /
            Complex.exp (-(z / 2) + stirlingRemainder (z / 2)) =
            Complex.exp (-w / 2 + stirlingRemainder ((z + w) / 2) - stirlingRemainder (z / 2)) := by
          rw [← Complex.exp_sub]; congr 1; ring
        have hsplit :
            ((1 / 2 : ℂ) * (z + w) * (z + w - 1) *
              ((Real.pi : ℂ) ^ (-(z + w) / 2) * ((Real.sqrt (2 * Real.pi) : ℂ) *
                ((z + w) / 2) ^ ((z + w) / 2 - 1 / 2) *
                Complex.exp (-((z + w) / 2) + stirlingRemainder ((z + w) / 2))))) /
            ((1 / 2 : ℂ) * z * (z - 1) *
              ((Real.pi : ℂ) ^ (-z / 2) * ((Real.sqrt (2 * Real.pi) : ℂ) *
                (z / 2) ^ (z / 2 - 1 / 2) *
                Complex.exp (-(z / 2) + stirlingRemainder (z / 2))))) =
            ((z + w) / z) * ((z + w - 1) / (z - 1)) *
              ((Real.pi : ℂ) ^ (-(z + w) / 2) / (Real.pi : ℂ) ^ (-z / 2)) *
              (((z + w) / 2) ^ ((z + w) / 2 - 1 / 2) / (z / 2) ^ (z / 2 - 1 / 2)) *
              (Complex.exp (-((z + w) / 2) + stirlingRemainder ((z + w) / 2)) /
                Complex.exp (-(z / 2) + stirlingRemainder (z / 2))) := by
          have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
          have hpi_p_ne : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)
          have hgam_p_ne : (z / 2) ^ (z / 2 - 1 / 2) ≠ 0 :=
            Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hz_slit))
          have hexp_ne : Complex.exp (-(z / 2) + stirlingRemainder (z / 2)) ≠ 0 := Complex.exp_ne_zero _
          field_simp [hhalf_ne, hz_ne, hz1_ne, hsqrt_ne, hpi_p_ne, hgam_p_ne, hexp_ne]
        rw [hsplit, hzw_div, hzw1_div, hpi_pow, hgam_pow, hexp_ratio,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [hlog_z2, hlog_2pi]
        dsimp only [E]
        ring
    obtain ⟨E₁, hE₁_bd, hE₁_eq⟩ := hsingle z₁ (by simp [z₁]) (by simp [z₁, abs_of_pos ht0])
    obtain ⟨E₂, hE₂_bd, hE₂_eq⟩ := hsingle z₂ (by simp [z₂]) (by simp [z₂, abs_neg, abs_of_pos ht0])
    -- Combine `G4 t w = (xiFac(z₁+w)/xiFac(z₁))^2 * (xiFac(z₂+w)/xiFac(z₂))^2`
    have hG4_fac : G4 t w = (xiFac (z₁ + w) / xiFac z₁) ^ 2 * (xiFac (z₂ + w) / xiFac z₂) ^ 2 := by
      unfold G4
      change (xiFac (z₁ + w) ^ 2 * xiFac (z₂ + w) ^ 2) / (xiFac z₁ ^ 2 * xiFac z₂ ^ 2) = _
      ring
    let E_tot : ℂ := w * ((Real.log (1 + 1 / (4 * t ^ 2)) : ℝ) : ℂ) + 2 * E₁ + 2 * E₂
    have hG4_exp : G4 t w =
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp E_tot := by
      rw [hG4_fac, hE₁_eq, hE₂_eq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        ← Complex.exp_add]
      congr 1
      have hlog_sum := log_add_log_conj_half t ht
      have hlog_t2 : ((Real.log (t ^ 2 + 1 / 4) : ℝ) : ℂ) =
          2 * Complex.log (t : ℂ) + ((Real.log (1 + 1 / (4 * t ^ 2)) : ℝ) : ℂ) := by
        have hpos2 : 0 < 1 + 1 / (4 * t ^ 2) := by positivity
        have hfac : t ^ 2 + 1 / 4 = t ^ 2 * (1 + 1 / (4 * t ^ 2)) := by
          field_simp [ht0.ne']
        rw [hfac, Real.log_mul (sq_pos_of_pos ht0).ne' hpos2.ne', Real.log_pow,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_log ht0.le]
        norm_num
      have hlog_div : Complex.log (((t / (2 * Real.pi) : ℝ) : ℂ)) =
          Complex.log (t : ℂ) - Complex.log ((2 * Real.pi : ℝ) : ℂ) := by
        rw [← Complex.ofReal_log (by positivity), Real.log_div ht0.ne' (by positivity),
          Complex.ofReal_sub, Complex.ofReal_log ht0.le, Complex.ofReal_log (by positivity)]
      have hcalc : (2 : ℕ) * ((w / 2) * (Complex.log z₁ - Complex.log ((2 * Real.pi : ℝ) : ℂ)) + E₁) +
          (2 : ℕ) * ((w / 2) * (Complex.log z₂ - Complex.log ((2 * Real.pi : ℝ) : ℂ)) + E₂) =
          w * (Complex.log z₁ + Complex.log z₂ - 2 * Complex.log ((2 * Real.pi : ℝ) : ℂ)) + 2 * E₁ + 2 * E₂ := by
        push_cast; ring
      rw [hcalc, hlog_sum, hlog_t2, hlog_div]
      dsimp only [E_tot]; ring
    have hE_tot_bd : ‖E_tot‖ ≤ 202 * (1 + |v|) ^ 3 / t := by
      have hlog_bd : |Real.log (1 + 1 / (4 * t ^ 2))| ≤ 1 / (4 * t ^ 2) := by
        have hge1 : (1 : ℝ) ≤ 1 + 1 / (4 * t ^ 2) := by
          have : (0 : ℝ) ≤ 1 / (4 * t ^ 2) := by positivity
          linarith
        have hnn : 0 ≤ Real.log (1 + 1 / (4 * t ^ 2)) := Real.log_nonneg hge1
        rw [abs_of_nonneg hnn]
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (4 * t ^ 2) by positivity)
        linarith
      have hterm1 : ‖w * ((Real.log (1 + 1 / (4 * t ^ 2)) : ℝ) : ℂ)‖ ≤ (1 + |v|) / t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖w‖ * |Real.log (1 + 1 / (4 * t ^ 2))|
            ≤ (1 + |v|) * (1 / (4 * t ^ 2)) := mul_le_mul hw_norm hlog_bd (abs_nonneg _) (by positivity)
          _ ≤ (1 + |v|) * (1 / t) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
          _ = (1 + |v|) / t := by ring
      have h13 : (1 + |v|) ≤ (1 + |v|) ^ 3 := by
        have h1 : 1 ≤ 1 + |v| := by linarith only [abs_nonneg v]
        simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
      dsimp only [E_tot]
      have t1 := norm_add_le (w * ((Real.log (1 + 1 / (4 * t ^ 2)) : ℝ) : ℂ) + 2 * E₁) (2 * E₂)
      have t2 := norm_add_le (w * ((Real.log (1 + 1 / (4 * t ^ 2)) : ℝ) : ℂ)) (2 * E₁)
      have hm1 : ‖2 * E₁‖ = 2 * ‖E₁‖ := by simp
      have hm2 : ‖2 * E₂‖ = 2 * ‖E₂‖ := by simp
      rw [hm2] at t1; rw [hm1] at t2
      have h13d : (1 + |v|) / t ≤ (1 + |v|) ^ 3 / t := div_le_div_of_nonneg_right h13 ht0.le
      have hcomb : (1 + |v|) ^ 3 / t + 2 * (50 * (1 + |v|) ^ 3 / t) + 2 * (50 * (1 + |v|) ^ 3 / t) =
          201 * (1 + |v|) ^ 3 / t := by ring
      have h201 : 201 * (1 + |v|) ^ 3 / t ≤ 202 * (1 + |v|) ^ 3 / t :=
        div_le_div_of_nonneg_right (by nlinarith only [abs_nonneg v, h13]) ht0.le
      linarith only [t1, t2, hterm1, hE₁_bd, hE₂_bd, h13d, hcomb, h201]
    have hE_le1 : ‖E_tot‖ ≤ 1 := by
      have : 202 * (1 + |v|) ^ 3 / t ≤ 1 := by
        rw [div_le_one ht0]; dsimp [C_st] at hbig; linarith
      exact hE_tot_bd.trans this
    have hexp_diff := norm_exp_sub_one_le hE_le1
    have hmain_norm : ‖(((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2)‖ ≤
        2 * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_exp]
      have hre2w : (2 * w).re = 1 / 2 := by simp [w]; norm_num
      have hrew2 : (w ^ 2).re = 1 / 16 - v ^ 2 := by simp [w, pow_two]; norm_num
      rw [hre2w, hrew2]
      have hpi : t / (2 * Real.pi) ≤ t := div_le_self ht0.le (by linarith [Real.two_le_pi])
      have hp : (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hpi (by norm_num)
      have he : Real.exp (1 / 16 - v ^ 2) ≤ 2 * Real.exp (-v ^ 2 / 2) := by
        rw [show (1 / 16 : ℝ) - v ^ 2 = (1 / 16 - v ^ 2 / 2) + (-v ^ 2 / 2) by ring, Real.exp_add]
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        have h16 : Real.exp (1 / 16 - v ^ 2 / 2) ≤ 2 :=
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])).trans hlt
        exact mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
      have hm := mul_le_mul hp he (Real.exp_pos _).le (by positivity)
      linarith
    have hsplit_exp : Real.exp (-v ^ 2 / 2) = Real.exp (-v ^ 2 / 4) * Real.exp (-v ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have ht_pow : t ^ (1 / 2 : ℝ) / t = t ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    change ‖(G4 t w - (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w))) * Complex.exp (w ^ 2)‖ ≤ _
    rw [hG4_exp]
    have hrearr : ((((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp E_tot -
        (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w))) * Complex.exp (w ^ 2) =
        ((((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2)) * (Complex.exp E_tot - 1) := by
      ring
    rw [hrearr, norm_mul]
    calc ‖(((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * w)) * Complex.exp (w ^ 2)‖ * ‖Complex.exp E_tot - 1‖
        ≤ (2 * t ^ (1 / 2 : ℝ) * Real.exp (-v ^ 2 / 2)) * (3 * (202 * (1 + |v|) ^ 3 / t)) :=
          mul_le_mul hmain_norm (hexp_diff.trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = 6 * 202 * ((1 + |v|) ^ 3 * Real.exp (-v ^ 2 / 4)) * (t ^ (1 / 2 : ℝ) / t) *
            Real.exp (-v ^ 2 / 4) := by rw [hsplit_exp]; ring
      _ ≤ 6 * C_st * 256 * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4) := by
          rw [ht_pow]
          have h1 := hpoly_gauss v
          have h2 : (202 : ℝ) ≤ C_st := by dsimp [C_st]; norm_num
          have h3 : 6 * 202 * ((1 + |v|) ^ 3 * Real.exp (-v ^ 2 / 4)) ≤ 6 * C_st * 256 := by
            nlinarith [Real.exp_pos (-v ^ 2 / 4), abs_nonneg v]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
            (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le
      _ ≤ max ((K0 + 2) * 256 * C_st) (6 * 256 * C_st) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / 4) := by
          have hle_max : 6 * C_st * 256 ≤ max ((K0 + 2) * 256 * C_st) (6 * 256 * C_st) := by
            simp [mul_assoc, mul_comm, mul_left_comm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_max
            (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le


end

end HeathBrown1979
