import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.SF4V2.Decomp

namespace Conjectures.TriangleLogSaving.SF4V2

open Finset Real MeasureTheory

noncomputable section

/-- Helper: weighted finite Cauchy-Schwarz for `c_d`. -/
private lemma sf4_fin_weighted_cs (a : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) (hS1 : ∀ d ∈ S, 1 ≤ d) :
    ‖∑ d ∈ S, (sf4C a d : ℂ) * f d‖ ^ 2 ≤
      (∑ d ∈ S, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) *
      ∑ d ∈ S, (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖f d‖ ^ 2) := by
  have htri : ‖∑ d ∈ S, (sf4C a d : ℂ) * f d‖ ≤ ∑ d ∈ S, |sf4C a d| * ‖f d‖ := by
    calc _ ≤ ∑ d ∈ S, ‖(sf4C a d : ℂ) * f d‖ := norm_sum_le _ _
      _ = ∑ d ∈ S, |sf4C a d| * ‖f d‖ :=
          Finset.sum_congr rfl (fun d _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun d => Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)))
    (fun d => Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * (d : ℝ) ^ (1 / 8 : ℝ) * ‖f d‖)
  have hprod : (∑ d ∈ S, Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) *
      (Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * (d : ℝ) ^ (1 / 8 : ℝ) * ‖f d‖)) =
      ∑ d ∈ S, |sf4C a d| * ‖f d‖ := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hS1 d hd
    have hsqw := Real.mul_self_sqrt (show 0 ≤ |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ) by positivity)
    calc _ = (Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ))) *
            (d : ℝ) ^ (1 / 8 : ℝ) * ‖f d‖ := by ring
      _ = (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * (d : ℝ) ^ (1 / 8 : ℝ) * ‖f d‖ := by rw [hsqw]
      _ = |sf4C a d| * ‖f d‖ := by field_simp [(Real.rpow_pos_of_pos hd0 _).ne']
  have h1 : (∑ d ∈ S, (Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ))) ^ 2) =
      ∑ d ∈ S, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ) :=
    Finset.sum_congr rfl (fun d _ => Real.sq_sqrt (by positivity))
  have h2 : (∑ d ∈ S, (Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * (d : ℝ) ^ (1 / 8 : ℝ) * ‖f d‖) ^ 2) =
      ∑ d ∈ S, (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖f d‖ ^ 2) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hS1 d hd
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((d : ℝ) ^ (1 / 8 : ℝ)) 2,
      ← Real.rpow_mul hd0.le]
    norm_num; ring
  rw [hprod, h1, h2] at hcs
  exact hsq.trans hcs

/-- Helper: `‖z1 + z2 + z3 + z4 + z5‖^2 ≤ 5 * (‖z1‖^2 + ... + ‖z5‖^2)`. -/
private lemma sf4_norm_sum5_sq_le (z₁ z₂ z₃ z₄ z₅ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅‖ ^ 2 ≤ 5 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2) := by
  have htri : ‖z₁ + z₂ + z₃ + z₄ + z₅‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ := by
    calc _ ≤ ‖z₁ + z₂ + z₃ + z₄‖ + ‖z₅‖ := norm_add_le _ _
      _ ≤ ‖z₁ + z₂ + z₃‖ + ‖z₄‖ + ‖z₅‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖z₁ + z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith only [hsq,
    sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖), sq_nonneg (‖z₁‖ - ‖z₅‖),
    sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₂‖ - ‖z₅‖),
    sq_nonneg (‖z₃‖ - ‖z₄‖), sq_nonneg (‖z₃‖ - ‖z₅‖), sq_nonneg (‖z₄‖ - ‖z₅‖)]

/-- Helper: `L²` bound on `Z5` (`TinyTail`, nonpositive `q ≤ 0` sum). -/
private lemma sf4_Z5_L2_bound {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsuppΦ : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {Cnp : ℝ} (hCnp : 0 < Cnp)
    (hnp : ∀ (x H : ℝ) (M : ℕ), 0 < H → 1 ≤ M → 2 * H ≤ x →
      Summable (fun n : ℕ => ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖) ∧
      (∑' n : ℕ, ‖sf4F Φ ((x + (M : ℝ) * (n : ℝ)) / H)‖) ≤ Cnp * (1 + H / (M : ℝ)) * (H / x) ^ 12)
    {a D : ℕ} (ha : 1 ≤ a) {ε_num h Y : ℝ} (hεnum : 0 < ε_num)
    (hh100 : 100 ≤ h) (hY_lo : h ^ (5 / 2 : ℝ) ≤ Y)
    (hh_tiny : 4 * (5 * ((|sf4M a| + ((∑ d ∈ Finset.Icc 1 D, |sf4C a d|) + 1)) * Cnp * (2 * (a : ℝ)) * (3 / 2 : ℝ) ^ 12) ^ 2) / ε_num ≤ h) :
    let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
    let Z5 : ℝ → ℂ := fun y => (sf4M a : ℂ) * (∑' m : ℕ, sf4K Φ a h Y y (-(m : ℝ))) -
      ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
        ∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))
    IntegrableOn (fun y => ‖Z5 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
    (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z5 y‖ ^ 2) ≤ (ε_num / 20) * Real.sqrt h := by
  intro R_cut Z5
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hh1 : 1 ≤ h := by linarith only [hh100]
  have hh0 : 0 < h := by linarith only [hh100]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  set S_head_c : ℝ := (∑ d ∈ Finset.Icc 1 D, |sf4C a d|) + 1 with hShc_def
  have hShc_pos : 0 < S_head_c := by
    have : 0 ≤ ∑ d ∈ Finset.Icc 1 D, |sf4C a d| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith only [this, hShc_def]
  set K_tiny : ℝ := 5 * ((|sf4M a| + S_head_c) * Cnp * (2 * (a : ℝ)) * (3 / 2 : ℝ) ^ 12) ^ 2 with hKt_def
  have hKtiny_nn : 0 ≤ K_tiny := by rw [hKt_def]; positivity
  have hZ5_meas : Measurable (fun y => ‖Z5 y‖ ^ 2) := by
    unfold Z5
    refine (Measurable.norm ((measurable_const.mul (Measurable.tsum (fun m => sf4K_measurable hΦ hsuppΦ a h Y _))).sub
      (Finset.measurable_sum _ (fun d _ => Finset.measurable_sum _ (fun r _ => measurable_const.mul
        (Measurable.tsum (fun m => sf4K_measurable hΦ hsuppΦ a h Y _))))))).pow_const 2
  have hpt5 : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      ‖Z5 y‖ ≤ ((|sf4M a| + S_head_c) * Cnp * (2 * (a : ℝ)) * (3 / 2 : ℝ) ^ 12) / Real.sqrt h := by
    intro y hy
    have hy0 : 0 < y := by linarith only [hy.1]
    have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
    have hHy_le : sf4H a h y ≤ (a : ℝ) * h := by
      unfold sf4H
      have hy2 : 1 ≤ y ^ 2 := by nlinarith only [hy.1]
      exact div_le_self (by positivity) hy2
    have hx_ge : (2 / 3 : ℝ) * (a : ℝ) * Y ≤ (a : ℝ) * Y / y := by
      rw [le_div_iff₀ hy0]
      have haY : 0 ≤ (a : ℝ) * Y := by positivity
      nlinarith only [hy.2, haY]
    have h2Hx : 2 * sf4H a h y ≤ (a : ℝ) * Y / y := by
      have h3hY : 3 * h ≤ Y := by
        have h1 : h ^ (1 : ℝ) * h ^ (1 : ℝ) ≤ h ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_add hh0]; exact Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
        rw [Real.rpow_one] at h1
        have h2 : 3 * h ≤ h * h := by nlinarith only [hh100]
        linarith only [h1, h2, hY_lo]
      have h3 : 2 * ((a : ℝ) * h) ≤ (2 / 3 : ℝ) * (a : ℝ) * Y := by nlinarith only [ha0, h3hY]
      linarith only [hHy_le, hx_ge, h3]
    have hHx_le : sf4H a h y / ((a : ℝ) * Y / y) ≤ (3 / 2 : ℝ) / h ^ (3 / 2 : ℝ) := by
      calc sf4H a h y / ((a : ℝ) * Y / y)
          ≤ ((a : ℝ) * h) / ((2 / 3 : ℝ) * (a : ℝ) * Y) := div_le_div₀ (by positivity) hHy_le (by positivity) hx_ge
        _ = (3 / 2 : ℝ) * (h / Y) := by field_simp [ha0.ne', hY0.ne']
        _ ≤ (3 / 2 : ℝ) * (h / h ^ (5 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hh0.le (by positivity) hY_lo) (by norm_num)
        _ = (3 / 2 : ℝ) / h ^ (3 / 2 : ℝ) := by
            rw [show h / h ^ (5 / 2 : ℝ) = h ^ (1 : ℝ) / h ^ (5 / 2 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hh0, show (1 : ℝ) - 5 / 2 = -(3 / 2) by norm_num,
              Real.rpow_neg hh0.le, ← div_eq_mul_inv]
    have hnp_M : ∀ M : ℕ, 1 ≤ M →
        ‖∑' m : ℕ, sf4K Φ a h Y y (-((M * m : ℕ) : ℝ))‖ ≤
          Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ)) := by
      intro M hM
      obtain ⟨hsum_m, hle_m⟩ := hnp ((a : ℝ) * Y / y) (sf4H a h y) M hHy0 hM h2Hx
      have hrew : (fun m : ℕ => sf4K Φ a h Y y (-((M * m : ℕ) : ℝ))) =
          fun m : ℕ => sf4F Φ (((a : ℝ) * Y / y + (M : ℝ) * (m : ℝ)) / sf4H a h y) := by
        ext m; unfold sf4K; push_cast; ring_nf
      rw [hrew]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have h1H : 1 + sf4H a h y / (M : ℝ) ≤ 2 * (a : ℝ) * h := by
        have h1 : sf4H a h y / (M : ℝ) ≤ (a : ℝ) * h := (div_le_self hHy0.le hM1).trans hHy_le
        have h2 : 1 ≤ (a : ℝ) * h := by nlinarith only [ha1, hh1]
        linarith only [h1, h2]
      have hp12 : (sf4H a h y / ((a : ℝ) * Y / y)) ^ 12 ≤ (3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ) := by
        calc (sf4H a h y / ((a : ℝ) * Y / y)) ^ 12
            ≤ ((3 / 2 : ℝ) / h ^ (3 / 2 : ℝ)) ^ 12 := pow_le_pow_left₀ (by positivity) hHx_le 12
          _ = (3 / 2 : ℝ) ^ 12 / (h ^ (3 / 2 : ℝ)) ^ (12 : ℕ) := div_pow _ _ 12
          _ = (3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ) := by
              rw [← Real.rpow_natCast (h ^ (3 / 2 : ℝ)) 12, ← Real.rpow_mul hh0.le, ← Real.rpow_natCast h 18]; norm_num
      calc ‖∑' m : ℕ, sf4F Φ (((a : ℝ) * Y / y + (M : ℝ) * (m : ℝ)) / sf4H a h y)‖
          ≤ ∑' m : ℕ, ‖sf4F Φ (((a : ℝ) * Y / y + (M : ℝ) * (m : ℝ)) / sf4H a h y)‖ := norm_tsum_le_tsum_norm hsum_m
        _ ≤ Cnp * (1 + sf4H a h y / (M : ℝ)) * (sf4H a h y / ((a : ℝ) * Y / y)) ^ 12 := hle_m
        _ ≤ Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1H hCnp.le) hp12 (by positivity) (by positivity)
    have hterm1 : ‖(sf4M a : ℂ) * ∑' m : ℕ, sf4K Φ a h Y y (-(m : ℝ))‖ ≤
        |sf4M a| * (Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hnp_M 1 le_rfl
      simp only [one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hterm2 : ‖∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
        ∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))‖ ≤
        S_head_c * (R_cut : ℝ) * (Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ))) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R_cut,
            |sf4C a d * sf4Mu r| * ‖∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum (fun r _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))))
        _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ _r ∈ Finset.Icc 1 R_cut,
            |sf4C a d| * (Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ))) := by
            refine Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun r hr => ?_))
            have hM1 : 1 ≤ d * r ^ 2 := Nat.mul_pos (Finset.mem_Icc.mp hd).1 (pow_pos (Finset.mem_Icc.mp hr).1 2)
            have hcoef : |sf4C a d * sf4Mu r| ≤ |sf4C a d| := by
              rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (sf4Mu_abs_le_one r) (abs_nonneg _)).trans_eq (mul_one _)
            exact mul_le_mul hcoef (hnp_M (d * r ^ 2) hM1) (norm_nonneg _) (abs_nonneg _)
        _ = (∑ d ∈ Finset.Icc 1 D, |sf4C a d|) * (R_cut : ℝ) *
              (Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ))) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : R_cut + 1 - 1 = R_cut := by omega
            rw [hcard, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
        _ ≤ S_head_c * (R_cut : ℝ) * (Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ))) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (by positivity)
            linarith only [hShc_def]
    have hRcut_le : (R_cut : ℝ) ≤ h := by
      unfold R_cut
      exact (Nat.floor_le (by positivity)).trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (51 / 100 : ℝ) ≤ 1))
    have hpow_h : h * h * Real.sqrt h ≤ h ^ (18 : ℕ) := by
      have hsh : Real.sqrt h ≤ h := by
        rw [Real.sqrt_eq_rpow]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      calc h * h * Real.sqrt h ≤ h * h * h := mul_le_mul_of_nonneg_left hsh (by positivity)
        _ = h ^ (3 : ℕ) := by ring
        _ ≤ h ^ (18 : ℕ) := pow_le_pow_right₀ hh1 (by norm_num)
    have hfactor : h * h / h ^ (18 : ℕ) ≤ 1 / Real.sqrt h := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hh0), one_mul]
      exact hpow_h
    unfold Z5
    calc ‖(sf4M a : ℂ) * _ - _‖ ≤ ‖(sf4M a : ℂ) * _‖ + ‖∑ d ∈ Finset.Icc 1 D, _‖ := norm_sub_le _ _
      _ ≤ (|sf4M a| + S_head_c * (R_cut : ℝ)) * (Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ))) := by
          linarith only [hterm1, hterm2]
      _ ≤ ((|sf4M a| + S_head_c) * h) * (Cnp * (2 * (a : ℝ) * h) * ((3 / 2 : ℝ) ^ 12 / h ^ (18 : ℕ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith only [abs_nonneg (sf4M a), hShc_pos, hRcut_le, hh1]
      _ = ((|sf4M a| + S_head_c) * Cnp * (2 * (a : ℝ)) * (3 / 2 : ℝ) ^ 12) * (h * h / h ^ (18 : ℕ)) := by ring
      _ ≤ ((|sf4M a| + S_head_c) * Cnp * (2 * (a : ℝ)) * (3 / 2 : ℝ) ^ 12) * (1 / Real.sqrt h) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = ((|sf4M a| + S_head_c) * Cnp * (2 * (a : ℝ)) * (3 / 2 : ℝ) ^ 12) / Real.sqrt h := by ring
  have hpt5_sq : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2), ‖Z5 y‖ ^ 2 ≤ K_tiny / (5 * h) := fun y hy => by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpt5 y hy) 2
    rw [div_pow, Real.sq_sqrt hh0.le] at hsq
    refine hsq.trans_eq ?_
    rw [hKt_def]; field_simp [hh0.ne']
  have hZ5_int : IntegrableOn (fun y => ‖Z5 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) := by
    refine (integrableOn_const (C := K_tiny / (5 * h)) (hs := measure_Icc_lt_top.ne)).mono' hZ5_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt5_sq y hy
  refine ⟨hZ5_int, ?_⟩
  have hvol : (MeasureTheory.volume (Set.Icc (1 : ℝ) (3 / 2))).toReal = 1 / 2 := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hh_tiny' : 4 * K_tiny / ε_num ≤ h := hh_tiny
  calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z5 y‖ ^ 2)
      ≤ ∫ _y in Set.Icc (1 : ℝ) (3 / 2), K_tiny / (5 * h) :=
        MeasureTheory.setIntegral_mono_on hZ5_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc hpt5_sq
    _ = (1 / 2 : ℝ) * (K_tiny / (5 * h)) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
    _ ≤ K_tiny / (4 * h) := by
        have hnn : 0 ≤ K_tiny / h := by positivity
        linarith only [hnn, show (1 / 2 : ℝ) * (K_tiny / (5 * h)) = (1 / 10 : ℝ) * (K_tiny / h) by ring,
          show K_tiny / (4 * h) = (1 / 4 : ℝ) * (K_tiny / h) by ring]
    _ ≤ ε_num / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (div_le_iff₀ hεnum).mp hh_tiny'
        linarith only [h1]
    _ ≤ (ε_num / 20) * Real.sqrt h := by
        have hsh10 : 10 ≤ Real.sqrt h := by
          calc (10 : ℝ) = Real.sqrt 100 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt h := Real.sqrt_le_sqrt hh100
        nlinarith only [hεnum, hsh10]

/-- Main `SF4V2` quantitative assembly: for fixed `a ≥ 1`, `ε > 0`, chooses `D₀` and then `h₀(D)`
    so that `Integrable err` and `h^(3/2) * ∫ err ≤ ε` uniformly in `Y ∈ [h^(5/2), h^(9/2)]`. -/
lemma sf4_main_assemble {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hsuppΦ : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hsuppW : ∀ x : ℝ, (x ∉ Set.Ioo (1 : ℝ) (3 / 2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1)
    {a : ℕ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
        ∀ Y : ℝ, h ^ (5 / 2 : ℝ) ≤ Y → Y ≤ h ^ (9 / 2 : ℝ) →
          let err : ℝ → ℝ := fun y => W y * ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2
          MeasureTheory.Integrable err ∧ h ^ (3 / 2 : ℝ) * (∫ y : ℝ, err y) ≤ ε := by
  obtain ⟨C1, hC1, hR1_all⟩ := sf4_tail_range1_L2 hΦ hsuppΦ
  obtain ⟨hR1_0, hhR1_2, hR1⟩ := hR1_all a ha
  obtain ⟨C2, hC2, hR2⟩ := sf4_tail_range2_L2 hΦ hsuppΦ
  obtain ⟨C3, hC3, hR3⟩ := sf4_tail3_L2_bound hΦ hsuppΦ
  obtain ⟨Cnp, hCnp, hnp⟩ := sf4F_nonpos_tail_bound hΦ hsuppΦ
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  -- Target bound on `∫_1^{3/2} ‖sf4NumU - sf4NumT‖^2`: need `≤ ε_num * √h`, where `ε_num = (16 / 81) * a^4 * ε`!
  let ε_num : ℝ := (16 / 81 : ℝ) * (a : ℝ) ^ 4 * ε
  have hεnum : 0 < ε_num := by unfold ε_num; positivity
  -- Combined tail constant `C_tail` for `Tail1 + Tail2 + Tail3`:
  let C_tail : ℝ := 5 * (C1 * Real.sqrt (a : ℝ) + C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) + C3 * (a : ℝ) ^ (1 / 4 : ℝ))
  have hCtail : 0 < C_tail := by unfold C_tail; positivity
  -- Pick `D₀ ≥ 1` so that `S_tail(D₀)` satisfies `C_tail * S_tail(D₀)^2 ≤ (1/2) * ε_num`!
  have hw_sum_all : Summable (fun d : ℕ => |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) :=
    sf4C_div_rpow_one_eighth_summable ha
  have htail_tend : Filter.Tendsto (fun D : ℕ => ∑' d : ℕ, |sf4C a (d + D)| / ((d + D : ℕ) : ℝ) ^ (1 / 8 : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := hw_sum_all.hasSum.tendsto_sum_nat
    have hsub : Filter.Tendsto (fun D : ℕ => (∑' d : ℕ, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) -
        ∑ d ∈ Finset.range D, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' d : ℕ, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ))).sub h1
    refine hsub.congr (fun D => ?_)
    have h2 := hw_sum_all.sum_add_tsum_nat_add D
    linarith only [h2]
  let δ_tail : ℝ := Real.sqrt (ε_num / (2 * C_tail))
  have hδtail : 0 < δ_tail := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨D_raw, hD_raw⟩ := (Metric.tendsto_atTop.mp htail_tend) δ_tail hδtail
  let D₀ : ℕ := max 1 D_raw
  refine ⟨D₀, le_max_left _ _, ?_⟩
  intro D hD_ge
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD_ge
  have hS_tail_le : (∑' d : ℕ, if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) ≤ δ_tail := by
    have h1 := hD_raw (D + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => by positivity))] at h1
    have heq : (∑' d : ℕ, if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) =
        ∑' d : ℕ, |sf4C a (d + (D + 1))| / ((d + (D + 1) : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
      have hs : Summable (fun d : ℕ => if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) :=
        Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
          (fun d => by split_ifs <;> [positivity; exact le_rfl]) hw_sum_all
      rw [← hs.sum_add_tsum_nat_add (D + 1)]
      have hfin0 : (∑ d ∈ Finset.range (D + 1), if d ≤ D then (0 : ℝ) else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun d hd => by
          have : d ≤ D := by have := Finset.mem_range.mp hd; omega
          exact ite_eq_left this)
      rw [hfin0, zero_add]
      refine tsum_congr (fun d => ?_)
      have hgt : ¬ (d + (D + 1) ≤ D) := by omega
      exact ite_eq_right hgt
    rw [heq]; exact h1.le
  -- Now for this fixed `D ≥ D₀`, pick `h₀` large enough for `HeadSum` (`Icc 1 D`) AND `TinyTail`!
  let S_head_c : ℝ := (∑ d ∈ Finset.Icc 1 D, |sf4C a d|) + 1
  have hShc_pos : 0 < S_head_c := by
    have : 0 ≤ ∑ d ∈ Finset.Icc 1 D, |sf4C a d| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    unfold S_head_c; linarith only [this]
  let ε_head : ℝ := ε_num / (20 * S_head_c ^ 2)
  have hεhead : 0 < ε_head := by unfold ε_head; positivity
  -- Collect `h₀(d)` for each `d ∈ Icc 1 D` via `sf4_head_residual_L2`!
  have hHead_all : ∃ h_head : ℝ, 2 ≤ h_head ∧ ∀ d ∈ Finset.Icc 1 D,
      ∀ h Y : ℝ, h_head ≤ h → h ^ (5 / 2 : ℝ) ≤ Y → Y ≤ h ^ (9 / 2 : ℝ) →
        let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
        let b_h : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
        IntegrableOn (fun y : ℝ => ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2)
          (Set.Icc (1 : ℝ) (3 / 2)) ∧
        (∫ y in Set.Icc (1 : ℝ) (3 / 2),
          ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) ≤ ε_head * Real.sqrt h := by
    have hex : ∀ d : ℕ, ∃ h_d : ℝ, 2 ≤ h_d ∧ (1 ≤ d →
        ∀ h Y : ℝ, h_d ≤ h → h ^ (5 / 2 : ℝ) ≤ Y → Y ≤ h ^ (9 / 2 : ℝ) →
          let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
          let b_h : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
          IntegrableOn (fun y : ℝ => ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2)
            (Set.Icc (1 : ℝ) (3 / 2)) ∧
          (∫ y in Set.Icc (1 : ℝ) (3 / 2),
            ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) ≤ ε_head * Real.sqrt h) := by
      intro d
      by_cases hd : 1 ≤ d
      · obtain ⟨h_d, hh_d, hbd⟩ := sf4_head_residual_L2 hΦ hsuppΦ ha hd hεhead
        exact ⟨h_d, hh_d, fun _ => hbd⟩
      · exact ⟨2, le_rfl, fun h1 => absurd h1 hd⟩
    choose hfn hhfn2 hfn_bd using hex
    let h_max : ℝ := Finset.sup' (Finset.Icc 1 D) (Finset.nonempty_Icc.mpr hD1) hfn
    refine ⟨h_max, ?_, ?_⟩
    · have hmem : 1 ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩
      exact (hhfn2 1).trans (Finset.le_sup' hfn hmem)
    · intro d hd h Y hh hY_lo hY_hi
      exact hfn_bd d (Finset.mem_Icc.mp hd).1 h Y ((Finset.le_sup' hfn hd).trans hh) hY_lo hY_hi
  obtain ⟨h_head, hh_head2, hHead_bd⟩ := hHead_all
  -- Abstracted `h₀` so `whnf`/`linarith` never expand `K_tiny`!
  let K_tiny : ℝ := 5 * ((|sf4M a| + S_head_c) * Cnp * (2 * (a : ℝ)) * (3 / 2 : ℝ) ^ 12) ^ 2
  obtain ⟨h₀, hh₀_ge_head, hh₀_ge_R1, hh₀_ge_100, hh₀_ge_tiny⟩ :
      ∃ h₀ : ℝ, h_head ≤ h₀ ∧ hR1_0 ≤ h₀ ∧ 100 ≤ h₀ ∧ 4 * K_tiny / ε_num ≤ h₀ := by
    refine ⟨max (max h_head hR1_0) (max 100 (4 * K_tiny / ε_num)),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨h₀, hh_head2.trans hh₀_ge_head, ?_⟩
  intro h hh Y hY_lo hY_hi err
  have hh_head : h_head ≤ h := hh₀_ge_head.trans hh
  have hh_R1 : hR1_0 ≤ h := hh₀_ge_R1.trans hh
  have hh100 : 100 ≤ h := hh₀_ge_100.trans hh
  have hh_tiny : 4 * K_tiny / ε_num ≤ h := hh₀_ge_tiny.trans hh
  have hh0 : 0 < h := by linarith only [hh100]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY_lo
  -- Conjunct 1: `Integrable err`!
  have herr_int : MeasureTheory.Integrable err :=
    sf4_integrable_err hΦ hW hsuppΦ hsuppW ha (by linarith only [hh100]) hY0
  refine ⟨herr_int, ?_⟩
  -- Conjunct 2: bound `∫ y, err y` using the 5-term decomposition!
  let R_cut : ℕ := ⌊h ^ (51 / 100 : ℝ)⌋₊
  let b_h : ℕ → ℝ := fun n => (sf4Mu n) ^ 2 - ∑ r ∈ Finset.Icc 1 R_cut, if r ^ 2 ∣ n then sf4Mu r else 0
  let D₁ : ℕ := max D ⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊
  let D₂ : ℕ := max D₁ ⌊2 * (a : ℝ) * h⌋₊
  let Z1 : ℝ → ℂ := fun y => ∑ d ∈ Finset.Icc 1 D, (sf4C a d : ℂ) *
    ∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)
  let Z2 : ℝ → ℂ := fun y => ∑ d ∈ Finset.Ioc D D₁, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d
  let Z3 : ℝ → ℂ := fun y => ∑ d ∈ Finset.Ioc D₁ D₂, (sf4C a d : ℂ) * sf4Sd Φ a h Y y d
  let Z4 : ℝ → ℂ := fun y => ∑' d : ℕ, (sf4C a (D₂ + 1 + d) : ℂ) * sf4Sd Φ a h Y y (D₂ + 1 + d)
  let Z5 : ℝ → ℂ := fun y => (sf4M a : ℂ) * (∑' m : ℕ, sf4K Φ a h Y y (-(m : ℝ))) -
    ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R_cut, ((sf4C a d * sf4Mu r : ℝ) : ℂ) *
      ∑' m : ℕ, sf4K Φ a h Y y (-(((d * r ^ 2) * m : ℕ) : ℝ))
  let S_tail : ℝ := ∑' d : ℕ, if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)
  have hStail_sum : Summable (fun d : ℕ => if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs <;> [positivity; exact le_rfl]) hw_sum_all
  have hStail_nn : 0 ≤ S_tail := tsum_nonneg (fun d => by split_ifs <;> positivity)
  have hsum_gtD_le : ∀ S : Finset ℕ, (∀ d ∈ S, D < d) →
      (∑ d ∈ S, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) ≤ S_tail := by
    intro S hS
    have heq : (∑ d ∈ S, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) =
        ∑ d ∈ S, (if d ≤ D then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) :=
      Finset.sum_congr rfl (fun d hd => (ite_eq_right (not_le.mpr (hS d hd))).symm)
    rw [heq]
    exact hStail_sum.sum_le_tsum S (fun d _ => by split_ifs <;> positivity)
  -- (1) `Z1` (`HeadSum`):
  have hZ1 : IntegrableOn (fun y => ‖Z1 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z1 y‖ ^ 2) ≤ (ε_num / 20) * Real.sqrt h := by
    have hpt1 : ∀ y : ℝ, ‖Z1 y‖ ^ 2 ≤ S_head_c * ∑ d ∈ Finset.Icc 1 D, |sf4C a d| *
        ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2 := by
      intro y
      have htri : ‖Z1 y‖ ≤ ∑ d ∈ Finset.Icc 1 D, |sf4C a d| *
          ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ := by
        unfold Z1
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 D)
        (fun d => Real.sqrt |sf4C a d|)
        (fun d => Real.sqrt |sf4C a d| * ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖)
      have hp : (∑ d ∈ Finset.Icc 1 D, Real.sqrt |sf4C a d| *
          (Real.sqrt |sf4C a d| * ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖)) =
          ∑ d ∈ Finset.Icc 1 D, |sf4C a d| * ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ :=
        Finset.sum_congr rfl (fun d _ => by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)])
      have h1 : (∑ d ∈ Finset.Icc 1 D, (Real.sqrt |sf4C a d|) ^ 2) ≤ S_head_c := by
        have hsq_eq : (∑ d ∈ Finset.Icc 1 D, (Real.sqrt |sf4C a d|) ^ 2) = ∑ d ∈ Finset.Icc 1 D, |sf4C a d| :=
          Finset.sum_congr rfl (fun d _ => Real.sq_sqrt (abs_nonneg _))
        unfold S_head_c; linarith only [hsq_eq]
      have h2 : (∑ d ∈ Finset.Icc 1 D, (Real.sqrt |sf4C a d| *
          ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖) ^ 2) =
          ∑ d ∈ Finset.Icc 1 D, |sf4C a d| * ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2 :=
        Finset.sum_congr rfl (fun d _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)])
      rw [hp, h2] at hcs
      exact hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun _ _ => by positivity))))
    have hZ1_meas : Measurable (fun y => ‖Z1 y‖ ^ 2) := by
      unfold Z1
      refine (Measurable.norm (Finset.measurable_sum _ (fun d _ => measurable_const.mul
        (Measurable.tsum (fun n => measurable_const.mul (sf4K_measurable hΦ hsuppΦ a h Y _)))))).pow_const 2
    have hdom_int : IntegrableOn (fun y => S_head_c * ∑ d ∈ Finset.Icc 1 D, |sf4C a d| *
        ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
      (MeasureTheory.integrable_finsetSum (Finset.Icc 1 D)
        (fun d hd => (hHead_bd d hd h Y hh_head hY_lo hY_hi).1.const_mul _)).const_mul _
    have hZ1_int : IntegrableOn (fun y => ‖Z1 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
      hdom_int.mono' hZ1_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt1 y))
    refine ⟨hZ1_int, ?_⟩
    calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z1 y‖ ^ 2)
        ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), S_head_c * ∑ d ∈ Finset.Icc 1 D, |sf4C a d| *
            ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_on hZ1_int hdom_int measurableSet_Icc (fun y _ => hpt1 y)
      _ = S_head_c * ∑ d ∈ Finset.Icc 1 D, |sf4C a d| *
            ∫ y in Set.Icc (1 : ℝ) (3 / 2),
              ‖∑' n : ℕ, (b_h (n + 1) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ)‖ ^ 2 := by
          rw [integral_const_mul, MeasureTheory.integral_finsetSum (Finset.Icc 1 D)
            (fun d hd => (hHead_bd d hd h Y hh_head hY_lo hY_hi).1.const_mul _)]
          refine congrArg (S_head_c * ·) (Finset.sum_congr rfl (fun d _ => integral_const_mul _ _))
      _ ≤ S_head_c * ∑ d ∈ Finset.Icc 1 D, |sf4C a d| * (ε_head * Real.sqrt h) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd =>
            mul_le_mul_of_nonneg_left (hHead_bd d hd h Y hh_head hY_lo hY_hi).2 (abs_nonneg _))) hShc_pos.le
      _ ≤ S_head_c * (S_head_c * (ε_head * Real.sqrt h)) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by unfold S_head_c; linarith) (show 0 ≤ ε_head * Real.sqrt h by positivity))
            hShc_pos.le
      _ = (ε_num / 20) * Real.sqrt h := by unfold ε_head; field_simp [hShc_pos.ne']
  -- (2) `Z2` (`Tail1Sum`, `D < d ≤ D₁`):
  have hZ2 : IntegrableOn (fun y => ‖Z2 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z2 y‖ ^ 2) ≤ C1 * Real.sqrt (a : ℝ) * S_tail ^ 2 * Real.sqrt h := by
    have hZ2_meas : Measurable (fun y => ‖Z2 y‖ ^ 2) := by
      unfold Z2 sf4Sd
      refine (Measurable.norm (Finset.measurable_sum _ (fun d _ => measurable_const.mul
        (Measurable.tsum (fun n => measurable_const.mul (sf4K_measurable hΦ hsuppΦ a h Y _)))))).pow_const 2
    have hd_Ioc1 : ∀ d ∈ Finset.Ioc D D₁, 1 ≤ d ∧ (d : ℝ) ≤ (a : ℝ) * h ^ (7 / 8 : ℝ) := by
      intro d hd
      rcases Finset.mem_Ioc.mp hd with ⟨hgt, hle⟩
      have hd1 : 1 ≤ d := by omega
      have hD1_eq : d ≤ ⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊ := by
        unfold D₁ at hle
        rcases max_cases D ⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · omega
      exact ⟨hd1, (Nat.cast_le.mpr hD1_eq).trans (Nat.floor_le (by positivity))⟩
    have hpt2 : ∀ y : ℝ, ‖Z2 y‖ ^ 2 ≤ S_tail * ∑ d ∈ Finset.Ioc D D₁,
        (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2) := fun y =>
      (sf4_fin_weighted_cs a (Finset.Ioc D D₁) (sf4Sd Φ a h Y y) (fun d hd => (hd_Ioc1 d hd).1)).trans
        (mul_le_mul_of_nonneg_right (hsum_gtD_le _ (fun d hd => (Finset.mem_Ioc.mp hd).1))
          (Finset.sum_nonneg (fun _ _ => by positivity)))
    have hint_d2 : ∀ d ∈ Finset.Ioc D D₁,
        IntegrableOn (fun y => (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2))
          (Set.Icc (1 : ℝ) (3 / 2)) := fun d hd =>
      ((hR1 h Y hh_R1 hY_lo hY_hi d (hd_Ioc1 d hd).1 (hd_Ioc1 d hd).2).1.const_mul _).const_mul _
    have hdom_int : IntegrableOn (fun y => S_tail * ∑ d ∈ Finset.Ioc D D₁,
        (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2))
        (Set.Icc (1 : ℝ) (3 / 2)) :=
      (MeasureTheory.integrable_finsetSum (Finset.Ioc D D₁) hint_d2).const_mul S_tail
    have hZ2_int : IntegrableOn (fun y => ‖Z2 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
      hdom_int.mono' hZ2_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 y))
    refine ⟨hZ2_int, ?_⟩
    calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z2 y‖ ^ 2)
        ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), S_tail * ∑ d ∈ Finset.Ioc D D₁,
            (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hZ2_int hdom_int measurableSet_Icc (fun y _ => hpt2 y)
      _ = S_tail * ∑ d ∈ Finset.Ioc D D₁, (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) *
            ((d : ℝ) ^ (1 / 4 : ℝ) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf4Sd Φ a h Y y d‖ ^ 2) := by
          rw [integral_const_mul, MeasureTheory.integral_finsetSum (Finset.Ioc D D₁) hint_d2]
          refine congrArg (S_tail * ·) (Finset.sum_congr rfl (fun d _ => by rw [integral_const_mul, integral_const_mul]))
      _ ≤ S_tail * ∑ d ∈ Finset.Ioc D D₁, (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) *
            (C1 * Real.sqrt (a : ℝ) * Real.sqrt h) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity))) hStail_nn
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hd_Ioc1 d hd).1
          have hbd := (hR1 h Y hh_R1 hY_lo hY_hi d (hd_Ioc1 d hd).1 (hd_Ioc1 d hd).2).2
          have hd_pow : (d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ((a : ℝ) * h / (d : ℝ)) ≤ Real.sqrt (a : ℝ) * Real.sqrt h := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul ha0.le h, Real.sqrt_eq_rpow (d : ℝ)]
            have hle : (d : ℝ) ^ (1 / 4 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
            have hdiv : (d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := div_le_one_of_le₀ hle (by positivity)
            calc (d : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (a : ℝ) * Real.sqrt h / (d : ℝ) ^ (1 / 2 : ℝ))
                = ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ)) * (Real.sqrt (a : ℝ) * Real.sqrt h) := by ring
              _ ≤ 1 * (Real.sqrt (a : ℝ) * Real.sqrt h) := mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = Real.sqrt (a : ℝ) * Real.sqrt h := one_mul _
          calc (d : ℝ) ^ (1 / 4 : ℝ) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf4Sd Φ a h Y y d‖ ^ 2
              ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (C1 * Real.sqrt ((a : ℝ) * h / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hbd (by positivity)
            _ = C1 * ((d : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ((a : ℝ) * h / (d : ℝ))) := by ring
            _ ≤ C1 * (Real.sqrt (a : ℝ) * Real.sqrt h) := mul_le_mul_of_nonneg_left hd_pow hC1.le
            _ = C1 * Real.sqrt (a : ℝ) * Real.sqrt h := by ring
      _ ≤ C1 * Real.sqrt (a : ℝ) * S_tail ^ 2 * Real.sqrt h := by
          rw [← Finset.sum_mul]
          have hsum_le := hsum_gtD_le (Finset.Ioc D D₁) (fun d hd => (Finset.mem_Ioc.mp hd).1)
          have h1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsum_le (show 0 ≤ C1 * Real.sqrt (a : ℝ) * Real.sqrt h by positivity))
            hStail_nn
          linarith only [h1, show S_tail * (S_tail * (C1 * Real.sqrt (a : ℝ) * Real.sqrt h)) =
            C1 * Real.sqrt (a : ℝ) * S_tail ^ 2 * Real.sqrt h by ring]
  -- (3) `Z3` (`Tail2Sum`, `D₁ < d ≤ D₂`):
  have hZ3 : IntegrableOn (fun y => ‖Z3 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) ∧
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z3 y‖ ^ 2) ≤ C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * S_tail ^ 2 * Real.sqrt h := by
    have hZ3_meas : Measurable (fun y => ‖Z3 y‖ ^ 2) := by
      unfold Z3 sf4Sd
      refine (Measurable.norm (Finset.measurable_sum _ (fun d _ => measurable_const.mul
        (Measurable.tsum (fun n => measurable_const.mul (sf4K_measurable hΦ hsuppΦ a h Y _)))))).pow_const 2
    have hd_Ioc2 : ∀ d ∈ Finset.Ioc D₁ D₂,
        1 ≤ d ∧ D < d ∧ (a : ℝ) * h ^ (7 / 8 : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (a : ℝ) * h := by
      intro d hd
      rcases Finset.mem_Ioc.mp hd with ⟨hgt, hle⟩
      have hD_le_D₁ : D ≤ D₁ := le_max_left _ _
      have hfl1 : ⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊ ≤ D₁ := le_max_right _ _
      have hgt1 : (a : ℝ) * h ^ (7 / 8 : ℝ) < (d : ℝ) := by
        have h1 : (⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show ⌊(a : ℝ) * h ^ (7 / 8 : ℝ)⌋₊ + 1 ≤ d by omega)
        linarith only [h1, Nat.lt_floor_add_one ((a : ℝ) * h ^ (7 / 8 : ℝ))]
      have hle2 : d ≤ ⌊2 * (a : ℝ) * h⌋₊ := by
        unfold D₂ at hle
        rcases max_cases D₁ ⌊2 * (a : ℝ) * h⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · omega
      exact ⟨by omega, by omega, hgt1, (Nat.cast_le.mpr hle2).trans (Nat.floor_le (by positivity))⟩
    have hpt3 : ∀ y : ℝ, ‖Z3 y‖ ^ 2 ≤ S_tail * ∑ d ∈ Finset.Ioc D₁ D₂,
        (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2) := fun y =>
      (sf4_fin_weighted_cs a (Finset.Ioc D₁ D₂) (sf4Sd Φ a h Y y) (fun d hd => (hd_Ioc2 d hd).1)).trans
        (mul_le_mul_of_nonneg_right (hsum_gtD_le _ (fun d hd => (hd_Ioc2 d hd).2.1))
          (Finset.sum_nonneg (fun _ _ => by positivity)))
    have hint_d3 : ∀ d ∈ Finset.Ioc D₁ D₂,
        IntegrableOn (fun y => (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2))
          (Set.Icc (1 : ℝ) (3 / 2)) := fun d hd =>
      ((hR2 a ha h Y (by linarith only [hh100]) hY_lo d (hd_Ioc2 d hd).2.2.1 (hd_Ioc2 d hd).2.2.2).1.const_mul _).const_mul _
    have hdom_int : IntegrableOn (fun y => S_tail * ∑ d ∈ Finset.Ioc D₁ D₂,
        (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2))
        (Set.Icc (1 : ℝ) (3 / 2)) :=
      (MeasureTheory.integrable_finsetSum (Finset.Ioc D₁ D₂) hint_d3).const_mul S_tail
    have hZ3_int : IntegrableOn (fun y => ‖Z3 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
      hdom_int.mono' hZ3_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt3 y))
    refine ⟨hZ3_int, ?_⟩
    calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z3 y‖ ^ 2)
        ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), S_tail * ∑ d ∈ Finset.Ioc D₁ D₂,
            (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) * ‖sf4Sd Φ a h Y y d‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hZ3_int hdom_int measurableSet_Icc (fun y _ => hpt3 y)
      _ = S_tail * ∑ d ∈ Finset.Ioc D₁ D₂, (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) *
            ((d : ℝ) ^ (1 / 4 : ℝ) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf4Sd Φ a h Y y d‖ ^ 2) := by
          rw [integral_const_mul, MeasureTheory.integral_finsetSum (Finset.Ioc D₁ D₂) hint_d3]
          refine congrArg (S_tail * ·) (Finset.sum_congr rfl (fun d _ => by rw [integral_const_mul, integral_const_mul]))
      _ ≤ S_tail * ∑ d ∈ Finset.Ioc D₁ D₂, (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) *
            (C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt h) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity))) hStail_nn
          have hbd := (hR2 a ha h Y (by linarith only [hh100]) hY_lo d (hd_Ioc2 d hd).2.2.1 (hd_Ioc2 d hd).2.2.2).2
          have hd14 : (d : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := by
            calc (d : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (a : ℝ) * h) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) (hd_Ioc2 d hd).2.2.2 (by norm_num)
              _ = (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := Real.mul_rpow (by positivity) hh0.le
          have hhh : h ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) = Real.sqrt h := by
            rw [← Real.rpow_add hh0, Real.sqrt_eq_rpow]; norm_num
          calc (d : ℝ) ^ (1 / 4 : ℝ) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf4Sd Φ a h Y y d‖ ^ 2
              ≤ ((2 * (a : ℝ)) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ)) * (C2 * h ^ (1 / 4 : ℝ)) :=
                mul_le_mul hd14 hbd (setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)) (by positivity)
            _ = C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * (h ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ)) := by ring
            _ = C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt h := by rw [hhh]
      _ ≤ C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * S_tail ^ 2 * Real.sqrt h := by
          rw [← Finset.sum_mul]
          have hsum_le := hsum_gtD_le (Finset.Ioc D₁ D₂) (fun d hd => (hd_Ioc2 d hd).2.1)
          have h1 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsum_le (show 0 ≤ C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt h by positivity))
            hStail_nn
          linarith only [h1, show S_tail * (S_tail * (C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt h)) =
            C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * S_tail ^ 2 * Real.sqrt h by ring]
  -- (4) `Z4` (`Tail3Sum`, `d > D₂`): directly from `sf4_tail3_L2_bound`!
  have hZ4 := hR3 a D h Y ha hD1 (by linarith only [hh100]) hY_lo
  -- (5) `Z5` (`TinyTail`): directly from `sf4_Z5_L2_bound`!
  have hZ5 := sf4_Z5_L2_bound hΦ hsuppΦ hCnp hnp ha hεnum hh100 hY_lo hh_tiny
  -- Bound `∫ y : ℝ, err y` by restricting to `[1, 3/2]` and applying `sf4_norm_sum5_sq_le`!
  have herr_eq_Icc : (∫ y : ℝ, err y) = ∫ y in Set.Icc (1 : ℝ) (3 / 2), err y := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    by_cases hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hnot : y ∉ Set.Ioo (1 : ℝ) (3 / 2) := fun h => hy ⟨h.1.le, h.2.le⟩
      dsimp only [err]
      rw [(hsuppW y).1 hnot, zero_mul]
  have herr_pt : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      err y ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) *
        (5 * (‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2 + ‖Z4 y‖ ^ 2 + ‖Z5 y‖ ^ 2)) := by
    intro y hy
    have hW1 : W y ≤ 1 := (hsuppW y).2.2
    have hdec := sf4_num_diff_decomp hΦ hsuppΦ ha hD1 (by linarith only [hh100]) hY_lo hy
    have hden_ge : (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h ≤ ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ := by
      have hy0 : 0 < y := by linarith only [hy.1]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold sf4H; positivity)]
      unfold sf4H
      have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith only [hy.1, hy.2]
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hy0)]
      have hmul := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h by positivity)
      linarith only [hmul, show (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h * (9 / 4) = (a : ℝ) * ((a : ℝ) * h) by ring]
    have hdiff_sq : ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2 ≤
        (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ ^ 2 := by
      unfold sf4U sf4T
      rw [← sub_div, norm_div, div_pow]
      have hden_sq : (16 / 81 : ℝ) * (a : ℝ) ^ 4 * h ^ 2 ≤ ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hden_ge 2
        linarith only [hsq, show ((4 / 9 : ℝ) * (a : ℝ) ^ 2 * h) ^ 2 = (16 / 81 : ℝ) * (a : ℝ) ^ 4 * h ^ 2 by ring]
      calc ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ ^ 2 / ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ ^ 2
          ≤ ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ ^ 2 / ((16 / 81 : ℝ) * (a : ℝ) ^ 4 * h ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_sq
        _ = (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ ^ 2 := by ring
    have hnum_sq : ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ ^ 2 ≤
        5 * (‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2 + ‖Z4 y‖ ^ 2 + ‖Z5 y‖ ^ 2) := by
      rw [hdec]; exact sf4_norm_sum5_sq_le (Z1 y) (Z2 y) (Z3 y) (Z4 y) (Z5 y)
    dsimp only [err]
    calc W y * ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2
        ≤ 1 * ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2 := mul_le_mul_of_nonneg_right hW1 (sq_nonneg _)
      _ = ‖sf4U Φ a h Y y - sf4T Φ a D h Y y‖ ^ 2 := one_mul _
      _ ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf4NumU Φ a h Y y - sf4NumT Φ a D h Y y‖ ^ 2 := hdiff_sq
      _ ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) *
            (5 * (‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2 + ‖Z4 y‖ ^ 2 + ‖Z5 y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnum_sq (by positivity)
  have hZ12_int : IntegrableOn (fun y => ‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
    hZ1.1.add hZ2.1
  have hZ123_int : IntegrableOn (fun y => ‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
    hZ12_int.add hZ3.1
  have hZ1234_int : IntegrableOn (fun y => ‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2 + ‖Z4 y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) :=
    hZ123_int.add hZ4.1
  have hZ12345_int : IntegrableOn (fun y => ‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2 + ‖Z4 y‖ ^ 2 + ‖Z5 y‖ ^ 2)
      (Set.Icc (1 : ℝ) (3 / 2)) :=
    hZ1234_int.add hZ5.1
  have hsum5_int : IntegrableOn (fun y => 5 * (‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2 + ‖Z4 y‖ ^ 2 + ‖Z5 y‖ ^ 2))
      (Set.Icc (1 : ℝ) (3 / 2)) :=
    hZ12345_int.const_mul 5
  have h5_bd : 5 * ((∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z1 y‖ ^ 2) +
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z2 y‖ ^ 2) +
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z3 y‖ ^ 2) +
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z4 y‖ ^ 2) +
      (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z5 y‖ ^ 2)) ≤ ε_num * Real.sqrt h := by
    have hStail_sq : S_tail ^ 2 ≤ ε_num / (2 * C_tail) := by
      have hsq := pow_le_pow_left₀ hStail_nn hS_tail_le 2
      unfold δ_tail at hsq
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have htail_sum : 5 * (C1 * Real.sqrt (a : ℝ) * S_tail ^ 2 * Real.sqrt h +
        C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * S_tail ^ 2 * Real.sqrt h +
        C3 * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h) ≤ (ε_num / 2) * Real.sqrt h := by
      have heq : 5 * (C1 * Real.sqrt (a : ℝ) * S_tail ^ 2 * Real.sqrt h +
          C2 * (2 * (a : ℝ)) ^ (1 / 4 : ℝ) * S_tail ^ 2 * Real.sqrt h +
          C3 * S_tail ^ 2 * (a : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt h) =
          (C_tail * S_tail ^ 2) * Real.sqrt h := by unfold C_tail; ring
      rw [heq]
      have hcoef : C_tail * S_tail ^ 2 ≤ ε_num / 2 := by
        calc C_tail * S_tail ^ 2 ≤ C_tail * (ε_num / (2 * C_tail)) := mul_le_mul_of_nonneg_left hStail_sq hCtail.le
          _ = ε_num / 2 := by field_simp [hCtail.ne']
      exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg h)
    linarith only [hZ1.2, hZ2.2, hZ3.2, hZ4.2, hZ5.2, htail_sum]
  have hint_err_le : (∫ y : ℝ, err y) ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * (ε_num * Real.sqrt h) := by
    rw [herr_eq_Icc]
    calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), err y)
        ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) *
            (5 * (‖Z1 y‖ ^ 2 + ‖Z2 y‖ ^ 2 + ‖Z3 y‖ ^ 2 + ‖Z4 y‖ ^ 2 + ‖Z5 y‖ ^ 2)) :=
          MeasureTheory.setIntegral_mono_on herr_int.integrableOn (hsum5_int.const_mul _) measurableSet_Icc herr_pt
      _ = (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) *
            (5 * ((∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z1 y‖ ^ 2) +
                  (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z2 y‖ ^ 2) +
                  (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z3 y‖ ^ 2) +
                  (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z4 y‖ ^ 2) +
                  (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖Z5 y‖ ^ 2))) := by
          rw [integral_const_mul, integral_const_mul,
            MeasureTheory.integral_add hZ1234_int hZ5.1,
            MeasureTheory.integral_add hZ123_int hZ4.1,
            MeasureTheory.integral_add hZ12_int hZ3.1,
            MeasureTheory.integral_add hZ1.1 hZ2.1]
      _ ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * (ε_num * Real.sqrt h) :=
          mul_le_mul_of_nonneg_left h5_bd (by positivity)
  have hpow_cancel : h ^ (3 / 2 : ℝ) * Real.sqrt h = h ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh0, ← Real.rpow_natCast h 2]; norm_num
  calc h ^ (3 / 2 : ℝ) * (∫ y : ℝ, err y)
      ≤ h ^ (3 / 2 : ℝ) * ((81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * (ε_num * Real.sqrt h)) :=
        mul_le_mul_of_nonneg_left hint_err_le (by positivity)
    _ = (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ε_num * (h ^ (3 / 2 : ℝ) * Real.sqrt h) := by ring
    _ = ε := by
        rw [hpow_cancel]; unfold ε_num
        field_simp [ha0.ne', hh0.ne']

end
end Conjectures.TriangleLogSaving.SF4V2
