import Mathlib
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Window
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Mellin
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Model
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Limit
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Spectrum
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Sieve

open MeasureTheory Real Filter Set Topology
open FixedEvenDirectSpectrumBudgetCentralCount.Window
open FixedEvenDirectSpectrumBudgetCentralCount.Mellin
open FixedEvenDirectSpectrumBudgetCentralCount.Limit
open FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic

namespace FixedEvenDirectSpectrumBudgetCentralCountAux

private lemma cpow_nat_shift (m : ℕ) (hm : 0 < m) (u t : ℝ) :
    ((m : ℕ) : ℂ) ^ (-(((101 / 100 : ℝ) : ℂ) + ((u + t : ℝ) : ℂ) * Complex.I)) =
      ((m : ℕ) : ℂ) ^ (-(((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
        ((m : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) := by
  have hm_ne : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Complex.cpow_add _ _ hm_ne]
  congr 1; push_cast; ring

private lemma two_cpow_factor (u t : ℝ) :
    (2 : ℂ) ^ (-(((101 / 100 : ℝ) : ℂ) + ((u + t : ℝ) : ℂ) * Complex.I)) =
      (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) *
        ((2 : ℂ) ^ (-Complex.I * (u : ℂ))) * (2 : ℂ) ^ (-Complex.I * (t : ℂ)) := by
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hreal : (((2 : ℝ) ^ (-(101 / 100 : ℝ)) : ℝ) : ℂ) = (2 : ℂ) ^ ((-(101 / 100 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hreal, ← Complex.cpow_add _ _ h2ne, ← Complex.cpow_add _ _ h2ne]
  congr 1; push_cast; ring

private lemma norm_two_cpow_neg_I (u : ℝ) :
    ‖(2 : ℂ) ^ (-Complex.I * (u : ℂ))‖ = 1 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hre : (-Complex.I * (u : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.rpow_zero]

private lemma tendsto_log_one_add_div_id :
    Tendsto (fun B : ℝ => Real.log (1 + B) / B) atTop (𝓝 0) := by
  have h : ∀ᶠ B : ℝ in atTop, 0 ≤ Real.log (1 + B) / B ∧ Real.log (1 + B) / B ≤ 4 * B ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    have hB0 : 0 < B := by linarith
    refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hB0.le, ?_⟩
    have h1 : Real.log (1 + B) ≤ Real.log (2 * B) := Real.log_le_log (by linarith) (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 2 * B) (1 / 2 : ℝ))
    rw [Real.log_rpow (by linarith : 0 < 2 * B)] at h2
    have h3 : (2 * B) ^ (1 / 2 : ℝ) ≤ 2 * B ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hB0.le]
      have h2r : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa using this
      nlinarith [Real.rpow_nonneg hB0.le (1 / 2 : ℝ)]
    have hlog_le : Real.log (1 + B) ≤ 4 * B ^ (1 / 2 : ℝ) := by linarith
    calc Real.log (1 + B) / B ≤ 4 * B ^ (1 / 2 : ℝ) / B := div_le_div_of_nonneg_right hlog_le hB0.le
      _ = 4 * B ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hB0.ne']; norm_num
  have htend0 : Tendsto (fun B : ℝ => 4 * B ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4
  exact squeeze_zero' (h.mono fun _ h => h.1) (h.mono fun _ h => h.2) htend0

private lemma tendsto_B_logN_cube_div_sqrt :
    Tendsto (fun N : ℕ =>
      Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
  have hlog_bd : ∀ N : ℕ, 16 ≤ N →
      0 ≤ Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ∧
      Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ) ≤
        (10 : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (N : ℝ))
      simpa [Real.log_exp] using this
    have hB_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlog1
    have hB_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlog_rpow : Real.log (N : ℝ) ≤ 10 * (N : ℝ) ^ (1 / 10 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 10 : ℝ))
      rw [Real.log_rpow hNpos] at h; linarith
    refine ⟨by positivity, ?_⟩
    rw [Real.sqrt_eq_rpow]
    have hpow4 : Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 ≤
        (10 * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 4 := by
      have h1 : Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 4 := by
        have : (Real.log (N : ℝ)) ^ 4 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hB_le (by positivity)
      exact h1.trans (pow_le_pow_left₀ (by linarith) hlog_rpow 4)
    calc Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (1 / 2 : ℝ)
        ≤ (10 * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_right hpow4 (by positivity)
      _ = (10 : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 10 : ℝ)) 4, ← Real.rpow_mul hNpos.le,
            mul_div_assoc, ← Real.rpow_sub hNpos]
          norm_num
  have htend0 : Tendsto (fun N : ℕ => (10 : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul ((10 : ℝ) ^ 4)
  exact squeeze_zero' (eventually_atTop.mpr ⟨16, fun N hN => (hlog_bd N hN).1⟩)
    (eventually_atTop.mpr ⟨16, fun N hN => (hlog_bd N hN).2⟩) htend0

private lemma tendsto_B_logN_sq_rpow_neg :
    Tendsto (fun N : ℕ =>
      Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ)))
      atTop (𝓝 0) := by
  have hlog_bd : ∀ N : ℕ, 16 ≤ N →
      0 ≤ Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ)) ≤
        (2000 : ℝ) ^ 3 * (N : ℝ) ^ (-(1 / 1000 : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (N : ℝ))
      simpa [Real.log_exp] using this
    have hB_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlog1
    have hB_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlog_rpow : Real.log (N : ℝ) ≤ 2000 * (N : ℝ) ^ (1 / 2000 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 2000 : ℝ))
      rw [Real.log_rpow hNpos] at h; linarith
    refine ⟨by positivity, ?_⟩
    have hpow3 : Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
        (2000 * (N : ℝ) ^ (1 / 2000 : ℝ)) ^ 3 := by
      have h1 : Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 3 := by
        have : (Real.log (N : ℝ)) ^ 3 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hB_le (by positivity)
      exact h1.trans (pow_le_pow_left₀ (by linarith) hlog_rpow 3)
    calc Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ))
        ≤ (2000 * (N : ℝ) ^ (1 / 2000 : ℝ)) ^ 3 * (N : ℝ) ^ (-(1 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow3 (by positivity)
      _ = (2000 : ℝ) ^ 3 * (N : ℝ) ^ (-(1 / 1000 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2000 : ℝ)) 3, ← Real.rpow_mul hNpos.le,
            mul_assoc, ← Real.rpow_add hNpos]
          norm_num
  have htend0 : Tendsto (fun N : ℕ => (2000 : ℝ) ^ 3 * (N : ℝ) ^ (-(1 / 1000 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul ((2000 : ℝ) ^ 3)
  exact squeeze_zero' (eventually_atTop.mpr ⟨16, fun N hN => (hlog_bd N hN).1⟩)
    (eventually_atTop.mpr ⟨16, fun N hN => (hlog_bd N hN).2⟩) htend0

private lemma dirFn_sub_f_bound {N : ℕ} {B u t C_frz C_hi : ℝ}
    (hN1 : 1 ≤ N) (hB2 : 2 ≤ B) (hCf : 0 ≤ C_frz) (_ht : |t| ≤ 1)
    (hf_dir : let z : ℂ := ((101 / 100 : ℝ) : ℂ) + ((u + t : ℝ) : ℂ) * Complex.I
      2 * (Real.pi : ℂ) * f N B (u + t) =
        (1 - (2 : ℂ) ^ (-z)) * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-z) * cCoeff N (k + 1) B (u + t))
    (hsum_u : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖))
    (hsum_ut : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B (u + t)‖))
    (htail_u : (∑' k : ℕ, if N ≤ k then
        ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) ≤
      C_hi * B * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ)))
    (htail_ut : (∑' k : ℕ, if N ≤ k then
        ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B (u + t)‖ else 0) ≤
      C_hi * B * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ)))
    (hfrz_all : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ‖cCoeff N k B (u + t) - cCoeff N k B u‖ ≤
        C_frz * (k : ℝ) ^ (1 / 200 : ℝ) *
          (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ))) :
    let d : ℕ → ℂ := fun k =>
      ((k + 1 : ℕ) : ℂ) ^ (-(((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) * cCoeff N (k + 1) B u
    let ω : ℂ := (2 : ℂ) ^ (-Complex.I * (u : ℂ))
    let Z201 : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ))
    ‖dirFn d ω (t : ℂ) - 2 * (Real.pi : ℂ) * f N B (u + t)‖ ≤
      2 * (C_frz * Z201 * (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) +
        2 * C_hi * B * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ))) := by
  intro d ω Z201
  set zt : ℂ := ((101 / 100 : ℝ) : ℂ) + ((u + t : ℝ) : ℂ) * Complex.I
  have hsum_201 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ))) :=
    summable_nat_add_one_rpow (201 / 200) (by norm_num)
  have hsum1 : Summable (fun k : ℕ => d k * ((k + 1 : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ))) := by
    refine Summable.of_norm_bounded hsum_u fun k => ?_
    dsimp only [d]
    rw [norm_mul, norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hre1 : (-(((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re = -(101 / 100 : ℝ) := by simp
    have hre2 : (-Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre1, hre2, Real.rpow_zero, mul_one]
  have hsum2 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-zt) * cCoeff N (k + 1) B (u + t)) := by
    refine Summable.of_norm_bounded hsum_ut fun k => ?_
    rw [norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hre : (-zt).re = -(101 / 100 : ℝ) := by unfold zt; simp
    rw [hre]
  have hdir_sub : dirFn d ω (t : ℂ) - 2 * (Real.pi : ℂ) * f N B (u + t) =
      (1 - (2 : ℂ) ^ (-zt)) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-zt) * (cCoeff N (k + 1) B u - cCoeff N (k + 1) B (u + t)) := by
    rw [hf_dir]
    unfold dirFn
    rw [← two_cpow_factor u t, ← mul_sub, ← hsum1.tsum_sub hsum2]
    refine congrArg ((1 - (2 : ℂ) ^ (-zt)) * ·) (tsum_congr fun k => ?_)
    dsimp only [d]
    rw [cpow_nat_shift (k + 1) (Nat.succ_pos k) u t]
    ring
  have hfac2 : ‖1 - (2 : ℂ) ^ (-zt)‖ ≤ 2 := by
    refine (norm_sub_le 1 _).trans ?_
    rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hre : (-zt).re = -(101 / 100 : ℝ) := by unfold zt; simp
    rw [hre]
    have hle1 : (2 : ℝ) ^ (-(101 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    linarith
  have hsum_diff_norm : Summable (fun k : ℕ =>
      ‖((k + 1 : ℕ) : ℂ) ^ (-zt) * (cCoeff N (k + 1) B u - cCoeff N (k + 1) B (u + t))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hsum_u.add hsum_ut)
    rw [norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hre : (-zt).re = -(101 / 100 : ℝ) := by unfold zt; simp
    rw [hre]
    have htri := norm_sub_le (cCoeff N (k + 1) B u) (cCoeff N (k + 1) B (u + t))
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)))
    linarith
  set frz_fac := C_frz * (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ))
  have hterm_split : ∀ k : ℕ,
      ‖((k + 1 : ℕ) : ℂ) ^ (-zt) * (cCoeff N (k + 1) B u - cCoeff N (k + 1) B (u + t))‖ ≤
      frz_fac * ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) +
      (if N ≤ k then ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) +
      (if N ≤ k then ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B (u + t)‖ else 0) := by
    intro k
    rw [norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hre : (-zt).re = -(101 / 100 : ℝ) := by unfold zt; simp
    rw [hre]
    by_cases hkN : N ≤ k
    · rw [ite_eq_left hkN, ite_eq_left hkN]
      have htri := norm_sub_le (cCoeff N (k + 1) B u) (cCoeff N (k + 1) B (u + t))
      have h1 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)))
      have hnn : 0 ≤ frz_fac * ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by
        have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
        have hB_nn : 0 ≤ Real.log (1 + B) / B := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
        unfold frz_fac; positivity
      linarith
    · rw [ite_eq_right hkN, ite_eq_right hkN, add_zero, add_zero]
      have hfrz := hfrz_all (k + 1) (Nat.succ_pos k) (by omega)
      rw [norm_sub_rev]
      have h1 := mul_le_mul_of_nonneg_left hfrz (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)))
      refine h1.trans_eq ?_
      have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) =
          ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]; norm_num
      unfold frz_fac
      calc ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) *
              (C_frz * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) *
                (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)))
          = C_frz * (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) *
              (((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ)) := by ring
        _ = _ := by rw [hrpow]
  have hsum_ite1 : Summable (fun k : ℕ => if N ≤ k then
      ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by
        by_cases h : N ≤ k
        · rw [ite_eq_left h]; positivity
        · rw [ite_eq_right h])
      (fun k => by
        by_cases h : N ≤ k
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; positivity) hsum_u
  have hsum_ite2 : Summable (fun k : ℕ => if N ≤ k then
      ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B (u + t)‖ else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by
        by_cases h : N ≤ k
        · rw [ite_eq_left h]; positivity
        · rw [ite_eq_right h])
      (fun k => by
        by_cases h : N ≤ k
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; positivity) hsum_ut
  have hsum_rhs := ((hsum_201.mul_left frz_fac).add hsum_ite1).add hsum_ite2
  have htsum_bd : ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-zt) *
      (cCoeff N (k + 1) B u - cCoeff N (k + 1) B (u + t))‖ ≤
      C_frz * Z201 * (Real.log (1 + B) / B + (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) +
      2 * C_hi * B * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ)) := by
    refine (norm_tsum_le_tsum_norm hsum_diff_norm).trans ?_
    have hle := hsum_diff_norm.tsum_le_tsum hterm_split hsum_rhs
    rw [((hsum_201.mul_left frz_fac).add hsum_ite1).tsum_add hsum_ite2,
      (hsum_201.mul_left frz_fac).tsum_add hsum_ite1, tsum_mul_left] at hle
    have hfrz_eq : frz_fac * Z201 = C_frz * Z201 * (Real.log (1 + B) / B +
        (Real.log (N : ℝ)) ^ 3 / Real.sqrt (N : ℝ)) := by unfold frz_fac; ring
    linarith only [hle, htail_u, htail_ut, hfrz_eq]
  rw [hdir_sub, norm_mul]
  exact mul_le_mul hfac2 htsum_bd (norm_nonneg _) (by norm_num)

private lemma main_proof (ε θ : ℝ) (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let B := Real.log (Real.log (N : ℝ))
        let b := ∫ u : ℝ, max 0 (Real.log ((1 + u ^ 2) * ‖f N B u‖ / B ^ θ))
        b ≤ (8 - 4 * θ - ε) * B * Real.log B →
        ∀ k : ℕ, 1 ≤ k → k ≤ K →
          let X := k * N
          c * (X : ℝ) ^ 2 / ((X.totient : ℝ) * B * (Real.log (X : ℝ)) ^ 2) ≤
            (((Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
              |(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / B)).card : ℝ) := by
  obtain ⟨η, γ, δ₂, B₀, hη_pos, hη_half, hγ_pos, hδ₂_pos, hB₀_2, hpig⟩ :=
    budget_pigeonhole hε hθ0 hθ2
  obtain ⟨C_unif, C_frz, C_tail, C_cnt, C_pp, C_hi, N_arith,
    hCu_pos, hCf_pos, hCt_pos, hCc_pos, hCpp_pos, hChi_pos, hNa_16, harith⟩ :=
    arithmetic_master_bounds
  have hC₀_pos : 0 < C₀ := C₀_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set L_mod : ℝ := (η / 2) ^ 2
  have hL_pos : 0 < L_mod := by positivity
  set C : ℝ := max 2 (8 * C_tail * (K : ℝ) / (C₀ * L_mod))
  set c : ℝ := C₀ * L_mod / (8 * C_cnt * (K : ℝ))
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hc_pos : 0 < c := by positivity
  have hC_tail_bd : C_tail * (K : ℝ) / C ≤ (1 / 8 : ℝ) * C₀ * L_mod := by
    have hCge : 8 * C_tail * (K : ℝ) / (C₀ * L_mod) ≤ C := le_max_right _ _
    have hmul := (div_le_iff₀ (mul_pos hC₀_pos hL_pos)).mp hCge
    rw [div_le_iff₀ hC_pos]; linarith
  have hc_cnt_bd : C_cnt * (K : ℝ) * c = (1 / 8 : ℝ) * C₀ * L_mod := by
    unfold c; field_simp [hCc_pos.ne', hK_pos.ne']
  refine ⟨c, C, hc_pos, hC_pos, ?_⟩
  by_contra! hfail
  -- Choose M₀ so large that N ≥ M₀ implies N ≥ N_arith, N ≥ K, and log(log N) ≥ B₀
  have htend_B_nat : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N_B0, hNB0⟩ := eventually_atTop.mp (htend_B_nat.eventually (eventually_ge_atTop B₀))
  set M₀ : ℕ := max 16 (max N_arith (max K N_B0))
  have hM₀_16 : 16 ≤ M₀ := le_max_left _ _
  -- Extract counterexample sequence N₁ n ≥ M₀ + n
  have hex_ce : ∀ n : ℕ, ∃ N : ℕ, M₀ + n ≤ N ∧ Even N ∧
      (∫ u : ℝ, max 0 (Real.log ((1 + u ^ 2) * ‖f N (Real.log (Real.log (N : ℝ))) u‖ /
        (Real.log (Real.log (N : ℝ))) ^ θ))) ≤
        (8 - 4 * θ - ε) * Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ))) ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
        (((Finset.Ico 1 (k * N)).filter (fun m => m.Prime ∧ (k * N - m).Prime ∧
          |(m : ℝ) - ((k * N : ℕ) : ℝ) / 2| ≤
            C * ((k * N : ℕ) : ℝ) / Real.log (Real.log (N : ℝ)))).card : ℝ) <
          c * ((k * N : ℕ) : ℝ) ^ 2 /
            (((k * N).totient : ℝ) * Real.log (Real.log (N : ℝ)) *
              (Real.log ((k * N : ℕ) : ℝ)) ^ 2) := by
    intro n
    have hge16 : 16 ≤ M₀ + n := by omega
    have h := hfail (M₀ + n) hge16
    dsimp only at h
    push Not at h
    exact h
  choose N₁ hN₁_ge hN₁_even hN₁_bud k₁ hk₁_1 hk₁_K hk₁_lt using hex_ce
  -- Pass to a subsequence where k₁ is constant (= k_val ∈ [1, K])
  have hk_mem : ∀ n : ℕ, k₁ n ∈ (Finset.Icc 1 K : Set ℕ) := fun n => by
    simp only [Finset.coe_Icc, mem_Icc]; exact ⟨hk₁_1 n, hk₁_K n⟩
  obtain ⟨k_val, hk_val_mem, ψ₁, hψ₁_mono, hk_tend⟩ :=
    (Finset.Icc 1 K).finite_toSet.isCompact.tendsto_subseq hk_mem
  have hk_ev : ∀ᶠ n in atTop, k₁ (ψ₁ n) = k_val := by
    exact tendsto_nhds.mp hk_tend {k_val} (isOpen_discrete _) rfl
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hk_ev
  let N₂ : ℕ → ℕ := fun n => N₁ (ψ₁ (n + n₁))
  have hN₂_ge : ∀ n, M₀ + ψ₁ (n + n₁) ≤ N₂ n := fun n => hN₁_ge (ψ₁ (n + n₁))
  have hN₂_even : ∀ n, Even (N₂ n) := fun n => hN₁_even (ψ₁ (n + n₁))
  have hN₂_bud : ∀ n,
      (∫ u : ℝ, max 0 (Real.log ((1 + u ^ 2) * ‖f (N₂ n) (Real.log (Real.log (N₂ n : ℝ))) u‖ /
        (Real.log (Real.log (N₂ n : ℝ))) ^ θ))) ≤
        (8 - 4 * θ - ε) * Real.log (Real.log (N₂ n : ℝ)) *
          Real.log (Real.log (Real.log (N₂ n : ℝ))) := fun n => hN₁_bud (ψ₁ (n + n₁))
  have hk_val_1 : 1 ≤ k_val := (Finset.mem_Icc.mp hk_val_mem).1
  have hk_val_K : k_val ≤ K := (Finset.mem_Icc.mp hk_val_mem).2
  have hN₂_card : ∀ n,
      (((Finset.Ico 1 (k_val * N₂ n)).filter (fun m => m.Prime ∧ (k_val * N₂ n - m).Prime ∧
        |(m : ℝ) - ((k_val * N₂ n : ℕ) : ℝ) / 2| ≤
          C * ((k_val * N₂ n : ℕ) : ℝ) / Real.log (Real.log (N₂ n : ℝ)))).card : ℝ) <
        c * ((k_val * N₂ n : ℕ) : ℝ) ^ 2 /
          (((k_val * N₂ n).totient : ℝ) * Real.log (Real.log (N₂ n : ℝ)) *
            (Real.log ((k_val * N₂ n : ℕ) : ℝ)) ^ 2) := by
    intro n
    have hkeq : k₁ (ψ₁ (n + n₁)) = k_val := hn₁ (n + n₁) (Nat.le_add_left n₁ n)
    simpa only [hkeq] using hk₁_lt (ψ₁ (n + n₁))
  -- For each n, apply budget_pigeonhole to extract u₂ n
  have hex_u : ∀ n : ℕ, ∃ u : ℝ,
      let B := Real.log (Real.log (N₂ n : ℝ))
      η * B ≤ |u| ∧ |u| ≤ (2 - η) * B ∧
      ENNReal.ofReal δ₂ ≤ volume {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ‖f (N₂ n) B (u + t)‖ < B ^ (-γ)} := by
    intro n
    have hN_Na : N_arith ≤ N₂ n :=
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) (le_trans (Nat.le_add_right _ _) (hN₂_ge n))
    have hN_NB0 : N_B0 ≤ N₂ n :=
      le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (le_trans (Nat.le_add_right _ _) (hN₂_ge n))
    have hB_ge : B₀ ≤ Real.log (Real.log (N₂ n : ℝ)) := hNB0 (N₂ n) hN_NB0
    have hinfo := harith (N₂ n) hN_Na (hN₂_even n)
    exact hpig (Real.log (Real.log (N₂ n : ℝ))) (f (N₂ n) (Real.log (Real.log (N₂ n : ℝ))))
      hB_ge hinfo.2.1.norm.measurable (hinfo.2.2.1 θ) (hN₂_bud n)
  choose u₂ hu₂_lo hu₂_hi hu₂_vol using hex_u
  -- Compactness on u₂ n / B₂ n ∈ [-(2-η), 2-η]
  let B₂ : ℕ → ℝ := fun n => Real.log (Real.log (N₂ n : ℝ))
  have hB₂_pos : ∀ n, 0 < B₂ n := fun n => by
    have hN_NB0 : N_B0 ≤ N₂ n :=
      le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (le_trans (Nat.le_add_right _ _) (hN₂_ge n))
    linarith [hNB0 (N₂ n) hN_NB0]
  have hratio_mem : ∀ n, u₂ n / B₂ n ∈ Icc (-(2 - η)) (2 - η) := by
    intro n
    have hB0 : 0 < B₂ n := hB₂_pos n
    have habs : |u₂ n / B₂ n| ≤ 2 - η := by
      rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
      exact hu₂_hi n
    exact abs_le.mp habs
  obtain ⟨α, hα_mem, ψ₂, hψ₂_mono, hα_tend⟩ := isCompact_Icc.tendsto_subseq hratio_mem
  have hα_abs_lo : η ≤ |α| := by
    have hlim_abs : Tendsto (fun n => |u₂ (ψ₂ n) / B₂ (ψ₂ n)|) atTop (𝓝 |α|) :=
      hα_tend.abs
    refine ge_of_tendsto hlim_abs (Eventually.of_forall fun n => ?_)
    have hB0 : 0 < B₂ (ψ₂ n) := hB₂_pos (ψ₂ n)
    rw [abs_div, abs_of_pos hB0, le_div_iff₀ hB0]
    exact hu₂_lo (ψ₂ n)
  have hα_abs_hi : |α| ≤ 2 - η := abs_le.mpr hα_mem
  have hL_le_lim : L_mod ≤ (max (1 - |α| / 2) 0) ^ 2 := by
    have h1 : η / 2 ≤ 1 - |α| / 2 := by linarith
    have h2 : η / 2 ≤ max (1 - |α| / 2) 0 := h1.trans (le_max_left _ _)
    unfold L_mod
    exact pow_le_pow_left₀ (by linarith) h2 2
  -- Define final subsequence N₃, B₃, u₃
  let N₃ : ℕ → ℕ := fun n => N₂ (ψ₂ n)
  let B₃ : ℕ → ℝ := fun n => B₂ (ψ₂ n)
  let u₃ : ℕ → ℝ := fun n => u₂ (ψ₂ n)
  have hN₃_tend : Tendsto N₃ atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M => ⟨M, fun n hn => ?_⟩
    have h1 : n ≤ ψ₂ n := hψ₂_mono.id_le n
    have h2 : ψ₂ n + n₁ ≤ ψ₁ (ψ₂ n + n₁) := hψ₁_mono.id_le _
    have h3 := hN₂_ge (ψ₂ n)
    change M₀ + ψ₁ (ψ₂ n + n₁) ≤ N₃ n at h3
    omega
  have hB₃_tend : Tendsto B₃ atTop atTop := htend_B_nat.comp hN₃_tend
  have hMod_tend : Tendsto (fun n => ‖ModC (B₃ n) (u₃ n)‖) atTop (𝓝 ((max (1 - |α| / 2) 0) ^ 2)) := by
    have h := (tendsto_ModC hB₃_tend hα_tend).norm
    simpa only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using h
  -- Eventually ‖ModC‖ ≥ 3/4 * L_mod and C_pp * B * (log N)^3 / √N ≤ 1/4 * C₀ * L_mod
  have hev_mod : ∀ᶠ n in atTop, (3 / 4 : ℝ) * L_mod ≤ ‖ModC (B₃ n) (u₃ n)‖ :=
    hMod_tend.eventually (le_mem_nhds (lt_of_lt_of_le (by linarith : (3 / 4 : ℝ) * L_mod < L_mod) hL_le_lim))
  have hev_pp : ∀ᶠ n in atTop,
      C_pp * (B₃ n * (Real.log (N₃ n : ℝ)) ^ 3 / Real.sqrt (N₃ n : ℝ)) ≤ (1 / 4 : ℝ) * C₀ * L_mod := by
    have ht : Tendsto (fun n => C_pp * (B₃ n * (Real.log (N₃ n : ℝ)) ^ 3 / Real.sqrt (N₃ n : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_B_logN_cube_div_sqrt.comp hN₃_tend).const_mul C_pp
    exact ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * C₀ * L_mod))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hev_mod.and hev_pp)
  -- Shift by n₂ so every n satisfies the lower bound on ‖cCoeff‖
  let Nseq : ℕ → ℕ := fun n => N₃ (n + n₂)
  let Bseq : ℕ → ℝ := fun n => B₃ (n + n₂)
  let useq : ℕ → ℝ := fun n => u₃ (n + n₂)
  have hNseq_tend : Tendsto Nseq atTop atTop := hN₃_tend.comp (tendsto_add_atTop_nat n₂)
  have hBseq_tend : Tendsto Bseq atTop atTop := hB₃_tend.comp (tendsto_add_atTop_nat n₂)
  have hNseq_info : ∀ n,
      N_arith ≤ Nseq n ∧ K ≤ Nseq n ∧ Even (Nseq n) ∧ B₀ ≤ Bseq n := by
    intro n
    have hge := hN₂_ge (ψ₂ (n + n₂))
    have hNa : N_arith ≤ Nseq n :=
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) (le_trans (Nat.le_add_right _ _) hge)
    have hK' : K ≤ Nseq n :=
      le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (le_trans (Nat.le_add_right _ _) hge)
    have hNB : N_B0 ≤ Nseq n :=
      le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (le_trans (Nat.le_add_right _ _) hge)
    exact ⟨hNa, hK', hN₂_even (ψ₂ (n + n₂)), hNB0 (Nseq n) hNB⟩
  -- Lower bound on ‖cCoeff (Nseq n) k_val (Bseq n) (useq n)‖ ≥ (1/4) * C₀ * L_mod
  have hcCoeff_lb : ∀ n : ℕ, (1 / 4 : ℝ) * C₀ * L_mod ≤ ‖cCoeff (Nseq n) k_val (Bseq n) (useq n)‖ := by
    intro n
    obtain ⟨hNa, hK', he, hBge⟩ := hNseq_info n
    have hinfo := harith (Nseq n) hNa he
    have hk_le_N : k_val ≤ Nseq n := hk_val_K.trans hK'
    have hact := hinfo.2.2.2.2.2.2.2.2 k_val hk_val_1 hk_le_N C hC2 (useq n)
    have hcard := hN₂_card (ψ₂ (n + n₂))
    set X := k_val * Nseq n
    have hX2 : 2 ≤ X := by have := Nat.mul_le_mul hk_val_1 (hNa_16.trans hNa); omega
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have htotX_pos : (0 : ℝ) < (X.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < X)
    have hBpos : 0 < Bseq n := by linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hcnt_cancel : C_cnt * (k_val : ℝ) * Bseq n * ((X.totient : ℝ) / (X : ℝ) ^ 2) *
        (Real.log (X : ℝ)) ^ 2 *
        (((Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X - m).Prime ∧
          |(m : ℝ) - (X : ℝ) / 2| ≤ C * (X : ℝ) / Bseq n)).card : ℝ) ≤
        (1 / 8 : ℝ) * C₀ * L_mod := by
      have hmul := mul_le_mul_of_nonneg_left hcard.le
        (by positivity : 0 ≤ C_cnt * (k_val : ℝ) * Bseq n * ((X.totient : ℝ) / (X : ℝ) ^ 2) *
          (Real.log (X : ℝ)) ^ 2)
      have hsimp : C_cnt * (k_val : ℝ) * Bseq n * ((X.totient : ℝ) / (X : ℝ) ^ 2) *
          (Real.log (X : ℝ)) ^ 2 *
          (c * (X : ℝ) ^ 2 / ((X.totient : ℝ) * Bseq n * (Real.log (X : ℝ)) ^ 2)) =
          C_cnt * (k_val : ℝ) * c := by
        field_simp [hXpos.ne', htotX_pos.ne', hBpos.ne', hlogX_pos.ne']
      have hk_le_K_R : (k_val : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_val_K
      have h2 : C_cnt * (k_val : ℝ) * c ≤ C_cnt * (K : ℝ) * c := by gcongr
      linarith [hmul, hsimp, h2, hc_cnt_bd]
    have htail_k : C_tail * (k_val : ℝ) ^ (1 / 200 : ℝ) / C ≤ (1 / 8 : ℝ) * C₀ * L_mod := by
      have hk_rpow_le : (k_val : ℝ) ^ (1 / 200 : ℝ) ≤ (K : ℝ) := by
        have h1 : (k_val : ℝ) ^ (1 / 200 : ℝ) ≤ (k_val : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk_val_1 : (1 : ℝ) ≤ (k_val : ℝ))
            (by norm_num : (1 / 200 : ℝ) ≤ 1)
          simpa using this
        exact h1.trans (by exact_mod_cast hk_val_K)
      have h1 : C_tail * (k_val : ℝ) ^ (1 / 200 : ℝ) / C ≤ C_tail * (K : ℝ) / C := by gcongr
      exact h1.trans hC_tail_bd
    obtain ⟨hmod_n, hpp_n⟩ := hn₂ (n + n₂) (Nat.le_add_left n₂ n)
    have hpp_eq : C_pp * Bseq n * (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ) =
        C_pp * (Bseq n * (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ)) := by ring
    have hact_ub : ‖actualC (Nseq n) k_val (Bseq n) (useq n)‖ ≤ (1 / 2 : ℝ) * C₀ * L_mod := by
      linarith
    have hlb := cCoeff_lower_bound (by omega : 2 ≤ Nseq n) he hk_val_1 (B := Bseq n) (u := useq n)
    nlinarith
  -- Now apply dirichlet_limit_contradiction!
  let w : ℕ → ℝ := fun k => C_unif * ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ))
  have hw_sum : Summable w := (summable_nat_add_one_rpow (201 / 200) (by norm_num)).mul_left C_unif
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by positivity
  let d : ℕ → ℕ → ℂ := fun n k =>
    ((k + 1 : ℕ) : ℂ) ^ (-(((101 / 100 : ℝ) : ℂ) + (useq n : ℂ) * Complex.I)) *
      cCoeff (Nseq n) (k + 1) (Bseq n) (useq n)
  let ω : ℕ → ℂ := fun n => (2 : ℂ) ^ (-Complex.I * (useq n : ℂ))
  let E : ℕ → Set ℝ := fun n =>
    {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ‖f (Nseq n) (Bseq n) (useq n + t)‖ < (Bseq n) ^ (-γ)}
  set k₀ : ℕ := k_val - 1
  have hk₀_eq : k₀ + 1 = k_val := by omega
  set m₀ : ℝ := (k_val : ℝ) ^ (-(101 / 100 : ℝ)) * ((1 / 4 : ℝ) * C₀ * L_mod)
  have hm₀_pos : 0 < m₀ := by
    have : (0 : ℝ) < (k_val : ℝ) := by exact_mod_cast hk_val_1
    positivity
  have hnorm_d : ∀ n k, ‖d n k‖ =
      ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff (Nseq n) (k + 1) (Bseq n) (useq n)‖ := by
    intro n k
    dsimp only [d]
    rw [norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hre : (-(((101 / 100 : ℝ) : ℂ) + (useq n : ℂ) * Complex.I)).re = -(101 / 100 : ℝ) := by simp
    rw [hre]
  have hd_le : ∀ n k, k < Nseq n → ‖d n k‖ ≤ w k := by
    intro n k hk
    obtain ⟨hNa, _, he, _⟩ := hNseq_info n
    have hinfo := harith (Nseq n) hNa he
    have hcu := hinfo.2.2.2.2.2.2.1 (k + 1) (Nat.succ_pos k) (by omega : k + 1 ≤ Nseq n) (useq n)
    rw [hnorm_d n k]
    have h1 := mul_le_mul_of_nonneg_left hcu
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (-(101 / 100 : ℝ)))
    refine h1.trans_eq ?_
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]; norm_num
    calc ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * (C_unif * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ))
        = C_unif * (((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ)) := by ring
      _ = w k := by rw [hrpow]
  have hd_sum : ∀ n, Summable (fun k : ℕ => ‖d n k‖) := by
    intro n
    obtain ⟨hNa, _, he, _⟩ := hNseq_info n
    have hinfo := harith (Nseq n) hNa he
    exact (hinfo.2.2.2.2.1 (useq n)).congr fun k => (hnorm_d n k).symm
  have hd_tail : Tendsto (fun n => ∑' k : ℕ, if Nseq n ≤ k then ‖d n k‖ else 0) atTop (𝓝 0) := by
    have hdom_tend : Tendsto (fun n => C_hi * (Bseq n * (Real.log (Nseq n : ℝ)) ^ 2 *
        (Nseq n : ℝ) ^ (-(1 / 400 : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_B_logN_sq_rpow_neg.comp hNseq_tend).const_mul C_hi
    refine squeeze_zero (fun n => tsum_nonneg fun k => by
      by_cases h : Nseq n ≤ k
      · rw [ite_eq_left h]; exact norm_nonneg _
      · rw [ite_eq_right h]) ?_ hdom_tend
    intro n
    obtain ⟨hNa, _, he, _⟩ := hNseq_info n
    have hinfo := harith (Nseq n) hNa he
    have htail := hinfo.2.2.2.2.2.1 (useq n)
    have heq : (∑' k : ℕ, if Nseq n ≤ k then ‖d n k‖ else 0) =
        ∑' k : ℕ, if Nseq n ≤ k then
          ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff (Nseq n) (k + 1) (Bseq n) (useq n)‖ else 0 :=
      tsum_congr fun k => by by_cases h : Nseq n ≤ k <;> simp [h, hnorm_d]
    rw [heq]
    exact htail.trans_eq (by ring)
  have hd_k₀ : ∀ n, m₀ ≤ ‖d n k₀‖ := by
    intro n
    rw [hnorm_d n k₀, hk₀_eq]
    exact mul_le_mul_of_nonneg_left (hcCoeff_lb n) (by positivity)
  have hsmall : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n in atTop, ∀ t ∈ E n, ‖dirFn (d n) (ω n) (t : ℂ)‖ < ε' := by
    intro ε' hε'
    set Z201 := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ))
    have hsum_201 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ))) :=
      summable_nat_add_one_rpow (201 / 200) (by norm_num)
    -- Bound ‖dirFn (d n) (ω n) t‖ ≤ 2π B^(-γ) + freezing + 2 * tail
    let err : ℕ → ℝ := fun n =>
      2 * Real.pi * (Bseq n) ^ (-γ) +
      2 * (C_frz * Z201 * (Real.log (1 + Bseq n) / Bseq n +
            (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ)) +
          2 * C_hi * Bseq n * (Real.log (Nseq n : ℝ)) ^ 2 * (Nseq n : ℝ) ^ (-(1 / 400 : ℝ)))
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 2 * Real.pi * (Bseq n) ^ (-γ)) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hγ_pos).comp hBseq_tend).const_mul (2 * Real.pi)
      have h2 : Tendsto (fun n => Real.log (1 + Bseq n) / Bseq n) atTop (𝓝 0) :=
        tendsto_log_one_add_div_id.comp hBseq_tend
      have h3 : Tendsto (fun n => (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ)) atTop (𝓝 0) := by
        have hle : ∀ n, 0 ≤ (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ) ∧
            (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ) ≤
              Bseq n * (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ) := by
          intro n
          obtain ⟨hNa, _, _, hBge⟩ := hNseq_info n
          have hlog_nn : 0 ≤ Real.log (Nseq n : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nseq n by omega))
          have hB1 : 1 ≤ Bseq n := by linarith
          refine ⟨by positivity, ?_⟩
          have h1' : (Real.log (Nseq n : ℝ)) ^ 3 ≤ Bseq n * (Real.log (Nseq n : ℝ)) ^ 3 := by
            nlinarith [pow_nonneg hlog_nn 3]
          exact div_le_div_of_nonneg_right h1' (Real.sqrt_nonneg _)
        exact squeeze_zero (fun n => (hle n).1) (fun n => (hle n).2)
          (tendsto_B_logN_cube_div_sqrt.comp hNseq_tend)
      have h4 : Tendsto (fun n => 2 * C_hi * Bseq n * (Real.log (Nseq n : ℝ)) ^ 2 *
          (Nseq n : ℝ) ^ (-(1 / 400 : ℝ))) atTop (𝓝 0) := by
        have h4' : Tendsto (fun n => 2 * C_hi * (Bseq n * (Real.log (Nseq n : ℝ)) ^ 2 *
            (Nseq n : ℝ) ^ (-(1 / 400 : ℝ)))) atTop (𝓝 0) := by
          simpa using (tendsto_B_logN_sq_rpow_neg.comp hNseq_tend).const_mul (2 * C_hi)
        exact h4'.congr fun n => by ring
      have h23 : Tendsto (fun n => C_frz * Z201 * (Real.log (1 + Bseq n) / Bseq n +
          (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ))) atTop (𝓝 0) := by
        simpa using (h2.add h3).const_mul (C_frz * Z201)
      have h234 : Tendsto (fun n => 2 * (C_frz * Z201 * (Real.log (1 + Bseq n) / Bseq n +
          (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ)) +
          2 * C_hi * Bseq n * (Real.log (Nseq n : ℝ)) ^ 2 * (Nseq n : ℝ) ^ (-(1 / 400 : ℝ))))
          atTop (𝓝 0) := by
        simpa using (h23.add h4).const_mul 2
      simpa [err] using h1.add h234
    filter_upwards [herr_tend.eventually (gt_mem_nhds hε')] with n hn t ht
    obtain ⟨hNa, _, he, _⟩ := hNseq_info n
    have hinfo := harith (Nseq n) hNa he
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1.1], ht.1.2⟩
    have hdiff_bd : ‖dirFn (d n) (ω n) (t : ℂ) - 2 * (Real.pi : ℂ) * f (Nseq n) (Bseq n) (useq n + t)‖ ≤
        2 * (C_frz * Z201 * (Real.log (1 + Bseq n) / Bseq n +
          (Real.log (Nseq n : ℝ)) ^ 3 / Real.sqrt (Nseq n : ℝ)) +
        2 * C_hi * Bseq n * (Real.log (Nseq n : ℝ)) ^ 2 * (Nseq n : ℝ) ^ (-(1 / 400 : ℝ))) :=
      dirFn_sub_f_bound (by omega) hinfo.1 hCf_pos.le ht_abs
        (hinfo.2.2.2.1 (useq n + t)) (hinfo.2.2.2.2.1 (useq n)) (hinfo.2.2.2.2.1 (useq n + t))
        (hinfo.2.2.2.2.2.1 (useq n)) (hinfo.2.2.2.2.2.1 (useq n + t))
        (fun k hk1 hkN => hinfo.2.2.2.2.2.2.2.1 k hk1 hkN (useq n) t ht_abs)
    have hf_small : ‖2 * (Real.pi : ℂ) * f (Nseq n) (Bseq n) (useq n + t)‖ <
        2 * Real.pi * (Bseq n) ^ (-γ) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_lt_mul_of_pos_left ht.2 (by positivity)
    have htri : ‖dirFn (d n) (ω n) (t : ℂ)‖ ≤
        ‖dirFn (d n) (ω n) (t : ℂ) - 2 * (Real.pi : ℂ) * f (Nseq n) (Bseq n) (useq n + t)‖ +
        ‖2 * (Real.pi : ℂ) * f (Nseq n) (Bseq n) (useq n + t)‖ := by
      have := norm_add_le (dirFn (d n) (ω n) (t : ℂ) - 2 * (Real.pi : ℂ) * f (Nseq n) (Bseq n) (useq n + t))
        (2 * (Real.pi : ℂ) * f (Nseq n) (Bseq n) (useq n + t))
      simpa using this
    unfold err at hn
    linarith
  exact dirichlet_limit_contradiction (E := E) hw_sum hw_nn hm₀_pos hδ₂_pos hNseq_tend
    (fun n => (norm_two_cpow_neg_I (useq n)).le) hd_le hd_tail hd_sum hd_k₀
    (fun n _ ht => ht.1) (fun n => hu₂_vol (ψ₂ (n + n₂))) hsmall

end FixedEvenDirectSpectrumBudgetCentralCountAux

theorem Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount : (by
  classical
  exact let g := fun (B y : ℝ) =>
      ((∫ t : ℝ, (Real.exp (-Real.exp (-B)*Real.cosh (2*t)) : ℂ) *
        Complex.exp (-((t*y : ℝ) : ℂ)*Complex.I)).re)/(2*Real.pi)
    let M := fun (B c : ℝ) => ∫ y : ℝ, Real.exp (c*y)*(g B y)^2
    let W := fun (B a x : ℝ) => if 0 < x then
      (x/a)^(-(1/2) : ℝ) * (g B (Real.log (x/a)))^2 / (a*M B (1/2)) else 0
    let C₀ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let S := fun X : ℕ => 2*C₀*(∏ p ∈ X.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2))
    let A := fun (N k : ℕ) (B v : ℝ) =>
      let X := k*N
      let P := fun r : ℝ => W B (1/2) (v*r) * W B (1/2) (v*(1-r))
      v*((N.totient : ℝ)/((k : ℝ)*(N : ℝ)^2) *
        (∑ m ∈ (Finset.Ico 1 X).filter (fun m => (m*(X-m)).Coprime N),
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X-m) *
            P ((m : ℝ)/X))
        - (N.totient : ℝ)/(N : ℝ)*S X*(∫ r in Set.Icc (0 : ℝ) 1, P r))
    let f := fun (N : ℕ) (B u : ℝ) =>
      (∫ τ : ℝ, (((Real.exp ((101/100 : ℝ)*τ) *
        (∑' k : ℕ, (A N (k+1) B (((k+1 : ℕ) : ℝ)*Real.exp τ) -
          A N (k+1) B (2*((k+1 : ℕ) : ℝ)*Real.exp τ)))) : ℝ) : ℂ) *
        Complex.exp (((u*τ : ℝ) : ℂ)*Complex.I))/(2*(Real.pi : ℂ))
    ∀ ε θ : ℝ, 0 < ε → 0 ≤ θ → θ < 2 →
      ∀ K : ℕ, 1 ≤ K →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N → Even N →
            let B := Real.log (Real.log (N : ℝ))
            let b := ∫ u : ℝ, max 0 (Real.log ((1+u^2)*‖f N B u‖/B^θ))
            b ≤ (8-4*θ-ε)*B*Real.log B →
            ∀ k : ℕ, 1 ≤ k → k ≤ K →
              let X := k*N
              c * (X : ℝ)^2 / ((X.totient : ℝ)*B*(Real.log (X : ℝ))^2) ≤
                (((Finset.Ico 1 X).filter (fun m => m.Prime ∧ (X-m).Prime ∧
                  |(m : ℝ)-(X : ℝ)/2| ≤ C*(X : ℝ)/B)).card : ℝ)) := by
  classical
  exact FixedEvenDirectSpectrumBudgetCentralCountAux.main_proof
