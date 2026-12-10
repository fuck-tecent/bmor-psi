import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.TypeIKappa

/-!
# Section 10 Type I two-multiplier moment (Lemma 10.2(ii))

Proves `lemma_10_2_ii` using `TypeIKappa`, Brun's truncation, CRT (`ResSet`),
GRH prime sums in progressions (`weighted_primeAP_Ioc_grh`), and `Bp_close_EzM`.
-/

namespace KcShiftSec10

open scoped BigOperators
open Finset Filter KcShiftP71 KcShiftP71.TypeI

private lemma brun_truncation_gcd {g n : ℕ} (hg : Squarefree g) (hn : n ≠ 0) (R₀ : ℕ) :
    |(if Nat.gcd n g = 1 then (1 : ℝ) else 0) -
      ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R₀),
        (ArithmeticFunction.moebius e : ℝ) * (if e ∣ n then 1 else 0)| ≤
      ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card = R₀ + 1),
        if e ∣ n then (1 : ℝ) else 0 := by
  set d := Nat.gcd n g
  have hd_sq : Squarefree d := hg.squarefree_of_dvd (Nat.gcd_dvd_right n g)
  have hbt := KcShiftP71.TypeI.brun_truncation hd_sq R₀
  rw [abs_sub_comm] at hbt
  have hd0 : d ≠ 0 := (Nat.gcd_pos_of_pos_left g (Nat.pos_of_ne_zero hn)).ne'
  have hg0 : g ≠ 0 := hg.ne_zero
  have hd_div_iff : ∀ e : ℕ, e ∈ d.divisors ↔ e ∈ g.divisors ∧ e ∣ n := by
    intro e
    simp only [Nat.mem_divisors, d, Nat.dvd_gcd_iff, hd0, hg0, ne_eq, not_false_eq_true, and_true]
    tauto
  have hlow : ∑ e ∈ d.divisors.filter (fun e => e.primeFactors.card ≤ R₀),
        (ArithmeticFunction.moebius e : ℝ) =
      ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R₀),
        (ArithmeticFunction.moebius e : ℝ) * (if e ∣ n then 1 else 0) := by
    have hsub : d.divisors.filter (fun e => e.primeFactors.card ≤ R₀) =
        (g.divisors.filter (fun e => e.primeFactors.card ≤ R₀)).filter (fun e => e ∣ n) := by
      ext e; simp only [Finset.mem_filter, hd_div_iff]; tauto
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hhigh : ((d.divisors.filter (fun e => e.primeFactors.card = R₀ + 1)).card : ℝ) =
      ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card = R₀ + 1),
        if e ∣ n then (1 : ℝ) else 0 := by
    have hsub : d.divisors.filter (fun e => e.primeFactors.card = R₀ + 1) =
        (g.divisors.filter (fun e => e.primeFactors.card = R₀ + 1)).filter (fun e => e ∣ n) := by
      ext e; simp only [Finset.mem_filter, hd_div_iff]; tauto
    rw [hsub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hlow, ← hhigh]
  exact hbt

set_option maxHeartbeats 800000 in
private lemma ev_aux_typeI {k : ℕ} (hk : 7 ≤ k) {D γ B : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) (hB : B1Dyadic k D γ ≤ B)
    {N : ℤ} (hN : N ≠ 0) {A Cm xb : ℝ} (hA : 0 < A) :
    let ζ := zetaPar k D γ
    let K_R : ℝ := A + 20
    ∀ᶠ Q : ℝ in atTop,
      (max xb 10000 ≤ xQ k B Q ∧
       4 * Real.log (xQ k B Q) + 4 ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ) ∧
       Real.exp ((Real.log (xQ k B Q)) ^ ζ) < Q ∧
       (xQ k B Q) ^ (2 / 5 : ℝ) * (2 * Real.exp ((Real.log (xQ k B Q)) ^ ζ)) ^
           (Nat.ceil (K_R * Real.log (Real.log (xQ k B Q))) + 1) *
           (Real.log (xQ k B Q)) ^ 10 ≤ Q ^ (9 / 20 : ℝ) ∧
       Real.exp (8 * Cm) * (Real.log (xQ k B Q)) ^ 15 *
           (1 / 4 : ℝ) ^ (Nat.ceil (K_R * Real.log (Real.log (xQ k B Q))) + 1) ≤
           (Real.log (xQ k B Q)) ^ (-A) ∧
       (Real.log (xQ k B Q)) ^ (A + 10) ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ)) ∧
      Q ^ (9 / 20 : ℝ) * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 * (Real.log (xQ k B Q)) ^ 3 ≤
        Q * (Real.log (xQ k B Q)) ^ (-A - 2) := by
  intro ζ K_R
  have hB2 : 2 ≤ B := by linarith [B1Dyadic_ge_36 k D γ, hB]
  have hP := paramHypS_dyadic hk hD hγ hγk
  have hζ0 : 0 < ζ := lt_trans hP.1 hP.2.2.1
  have hζ1 : ζ < 1 := hP.2.2.2.1
  have hKR : 20 < K_R := by dsimp only [K_R]; linarith
  have ev_setup := eventually_largeQProps hk hD hγ hγk hB hN
  have ht_x : Tendsto (fun Q : ℝ => xQ k B Q) atTop atTop :=
    tendsto_atTop_mono' atTop (ev_setup.mono fun Q hL => by
      dsimp only [id]
      unfold xQ
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have ha0 : 1 ≤ a0 k B Q := by
        unfold a0
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
          Real.one_le_rpow (by linarith [hL.logQ_ge]) (by
            have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
        nlinarith only [h1, h2]
      have h2ka0 : 1 ≤ 3 * (2 : ℝ) ^ k * a0 k B Q := by nlinarith only [h2k, ha0]
      nlinarith only [h2ka0, hL.Q_ge]) tendsto_id
  have ev_aux : ∀ᶠ Q : ℝ in atTop,
      max xb 10000 ≤ xQ k B Q ∧
      4 * Real.log (xQ k B Q) + 4 ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ) ∧
      Real.exp ((Real.log (xQ k B Q)) ^ ζ) < Q ∧
      (xQ k B Q) ^ (2 / 5 : ℝ) * (2 * Real.exp ((Real.log (xQ k B Q)) ^ ζ)) ^
          (Nat.ceil (K_R * Real.log (Real.log (xQ k B Q))) + 1) *
          (Real.log (xQ k B Q)) ^ 10 ≤ Q ^ (9 / 20 : ℝ) ∧
      Real.exp (8 * Cm) * (Real.log (xQ k B Q)) ^ 15 *
          (1 / 4 : ℝ) ^ (Nat.ceil (K_R * Real.log (Real.log (xQ k B Q))) + 1) ≤
          (Real.log (xQ k B Q)) ^ (-A) ∧
      (Real.log (xQ k B Q)) ^ (A + 10) ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ) := by
    have e1 : ∀ᶠ Q : ℝ in atTop, max xb 10000 ≤ xQ k B Q := ht_x.eventually (eventually_ge_atTop _)
    have e2 : ∀ᶠ Q : ℝ in atTop,
        4 * Real.log (xQ k B Q) + 4 ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ) ∧
        (Real.log (xQ k B Q)) ^ (A + 10) ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ) := by
      have ho := (isLittleO_log_rpow_rpow_atTop 1 hζ0).bound
        (show (0 : ℝ) < 1 / (A + 12) by positivity)
      filter_upwards [(Real.tendsto_log_atTop.comp ht_x).eventually ho, e1] with Q hQ h1
      have hx1 : 10000 ≤ xQ k B Q := le_trans (le_max_right _ _) h1
      have hL1 : 4 ≤ Real.log (xQ k B Q) := by
        have : Real.exp 4 ≤ 10000 := by
          have h1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
          have h2le : Real.exp 2 ≤ 8 := by rw [h2]; nlinarith [Real.exp_pos 1]
          rw [h4]; nlinarith [Real.exp_pos 2]
        exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
      simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (xQ k B Q))),
        abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (xQ k B Q)) ζ)] at hQ
      have hpos : 0 < A + 12 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hQ hpos.le
      have hA12 : (A + 12) * Real.log (Real.log (xQ k B Q)) ≤ (Real.log (xQ k B Q)) ^ ζ := by
        calc _ ≤ (A + 12) * (1 / (A + 12) * (Real.log (xQ k B Q)) ^ ζ) := hmul
          _ = (Real.log (xQ k B Q)) ^ ζ := by field_simp [hpos.ne']
      have hpowA : (Real.log (xQ k B Q)) ^ (A + 10) ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]
        apply Real.exp_le_exp.mpr
        have : 0 ≤ Real.log (Real.log (xQ k B Q)) := Real.log_nonneg (by linarith)
        nlinarith
      have h4L : 4 * Real.log (xQ k B Q) + 4 ≤ (Real.log (xQ k B Q)) ^ (A + 10) := by
        have h3 : (Real.log (xQ k B Q)) ^ (3 : ℝ) ≤ (Real.log (xQ k B Q)) ^ (A + 10) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h3
        have hsq : 16 ≤ (Real.log (xQ k B Q)) ^ 2 := by nlinarith
        nlinarith
      exact ⟨le_trans h4L hpowA, hpowA⟩
    have e3 : ∀ᶠ Q : ℝ in atTop,
        Real.exp ((Real.log (xQ k B Q)) ^ ζ) < Q ∧
        (xQ k B Q) ^ (2 / 5 : ℝ) * (2 * Real.exp ((Real.log (xQ k B Q)) ^ ζ)) ^
            (Nat.ceil (K_R * Real.log (Real.log (xQ k B Q))) + 1) *
            (Real.log (xQ k B Q)) ^ 10 ≤ Q ^ (9 / 20 : ℝ) := by
      have hζ_gap : 0 < (1 - ζ) / 2 := by linarith
      have ho1 := (isLittleO_log_rpow_rpow_atTop 1 hζ_gap).bound
        (show (0 : ℝ) < 1 / (100 * (K_R + 10)) by positivity)
      have ho2 := (isLittleO_log_rpow_rpow_atTop 0 (show 0 < 1 - (ζ + (1 - ζ) / 2) by linarith)).bound
        (show (0 : ℝ) < 1 / 100 by norm_num)
      have ho3 := (isLittleO_log_rpow_rpow_atTop 1 one_pos).bound
        (show (0 : ℝ) < 1 / (100 * ((7 : ℝ) ^ k * B + 4 * (k : ℝ) + 4)) by positivity)
      filter_upwards [ev_setup, e1, (Real.tendsto_log_atTop.comp ht_x).eventually ho1,
        (Real.tendsto_log_atTop.comp ht_x).eventually ho2, Real.tendsto_log_atTop.eventually ho3]
        with Q hL h1 h_o1 h_o2 h_o3
      set x := xQ k B Q
      set L := Real.log x
      set z := Real.exp (L ^ ζ)
      have hQ0 : 0 < Q := by linarith [hL.Q_ge]
      have hx0 : 0 < x := by linarith [hL.x_ge]
      have hL1 : 4 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
      have hL0 : 0 < L := by linarith
      have hLQ0 : 0 < Real.log Q := by linarith [hL.logQ_ge]
      change ‖Real.log L ^ (1 : ℝ)‖ ≤ 1 / (100 * (K_R + 10)) * ‖L ^ ((1 - ζ) / 2)‖ at h_o1
      change ‖Real.log L ^ (0 : ℝ)‖ ≤ (1 / 100 : ℝ) * ‖L ^ (1 - (ζ + (1 - ζ) / 2))‖ at h_o2
      simp only [Real.norm_eq_abs, Real.rpow_one, Real.rpow_zero, abs_one,
        abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ L)),
        abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at h_o1 h_o2
      have h_o2' : L ^ (ζ + (1 - ζ) / 2) ≤ (1 / 100 : ℝ) * L := by
        have hmul := mul_le_mul_of_nonneg_left h_o2 (Real.rpow_nonneg hL0.le (ζ + (1 - ζ) / 2))
        have hsplit : L ^ (ζ + (1 - ζ) / 2) * L ^ (1 - (ζ + (1 - ζ) / 2)) = L := by
          rw [← Real.rpow_add hL0, add_sub_cancel, Real.rpow_one]
        linarith
      simp only [Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg (Real.log_nonneg (by linarith [hL.logQ_ge] : 1 ≤ Real.log Q)),
        abs_of_nonneg hLQ0.le] at h_o3
      have hlogL_le : (K_R + 10) * Real.log L ≤ (1 / 100 : ℝ) * L ^ ((1 - ζ) / 2) := by
        have hpos : 0 < K_R + 10 := by linarith
        have hmul := mul_le_mul_of_nonneg_left h_o1 hpos.le
        calc _ ≤ (K_R + 10) * (1 / (100 * (K_R + 10)) * L ^ ((1 - ζ) / 2)) := hmul
          _ = (1 / 100 : ℝ) * L ^ ((1 - ζ) / 2) := by field_simp [hpos.ne']
      have hLdiff : L - Real.log Q ≤ (1 / 100 : ℝ) * Real.log Q := by
        set Mc := (7 : ℝ) ^ k * B + 4 * (k : ℝ) + 4
        have hpos : 0 < Mc := by positivity
        have hmul := mul_le_mul_of_nonneg_left h_o3 hpos.le
        calc L - Real.log Q ≤ Mc * Real.log (Real.log Q) := hL.L_diff
          _ ≤ Mc * (1 / (100 * Mc) * Real.log Q) := hmul
          _ = (1 / 100 : ℝ) * Real.log Q := by field_simp [hpos.ne']
      have hR_le : ((Nat.ceil (K_R * Real.log L) + 1 : ℕ) : ℝ) ≤ (K_R + 4) * Real.log L := by
        have h1 : (Nat.ceil (K_R * Real.log L) : ℝ) ≤ K_R * Real.log L + 1 :=
          (Nat.ceil_lt_add_one (by have := Real.log_nonneg (by linarith : 1 ≤ L); positivity)).le
        have hlogL1 : (1 / 2 : ℝ) ≤ Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
        push_cast; linarith
      have hz_log : Real.log (2 * z) ≤ 2 * L ^ ζ := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hLz1 : 1 ≤ L ^ ζ := Real.one_le_rpow (by linarith) hζ0.le
        linarith
      have hprod_R : ((Nat.ceil (K_R * Real.log L) + 1 : ℕ) : ℝ) * Real.log (2 * z) ≤
          (2 / 100 : ℝ) * L ^ (ζ + (1 - ζ) / 2) := by
        have h1 : (K_R + 4) * Real.log L ≤ (1 / 100 : ℝ) * L ^ ((1 - ζ) / 2) := by
          have : 0 ≤ Real.log L := Real.log_nonneg (by linarith); linarith
        have hlog2z0 : 0 ≤ Real.log (2 * z) := Real.log_nonneg (by
          have : 1 ≤ z := Real.one_le_exp (Real.rpow_nonneg hL0.le ζ); linarith)
        calc ((Nat.ceil (K_R * Real.log L) + 1 : ℕ) : ℝ) * Real.log (2 * z)
            ≤ ((1 / 100 : ℝ) * L ^ ((1 - ζ) / 2)) * (2 * L ^ ζ) :=
              mul_le_mul (le_trans hR_le h1) hz_log hlog2z0 (by positivity)
          _ = (2 / 100 : ℝ) * (L ^ ζ * L ^ ((1 - ζ) / 2)) := by ring
          _ = (2 / 100 : ℝ) * L ^ (ζ + (1 - ζ) / 2) := by rw [← Real.rpow_add hL0]
      have hLz_small : L ^ ζ ≤ (1 / 100 : ℝ) * L := by
        have h1 : L ^ ζ ≤ L ^ (ζ + (1 - ζ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        linarith
      have h10logL : 10 * Real.log L ≤ (1 / 100 : ℝ) * L := by
        have h1 : 10 * Real.log L ≤ (1 / 100 : ℝ) * L ^ ((1 - ζ) / 2) := by
          have : 0 ≤ Real.log L := Real.log_nonneg (by linarith); nlinarith
        have h2 : L ^ ((1 - ζ) / 2) ≤ L := by
          calc L ^ ((1 - ζ) / 2) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = L := Real.rpow_one L
        linarith
      constructor
      · rw [← Real.exp_log hQ0]
        apply Real.exp_lt_exp.mpr
        linarith
      · rw [← Real.exp_log (show 0 < x ^ (2 / 5 : ℝ) * (2 * z) ^ (Nat.ceil (K_R * Real.log L) + 1) * L ^ 10 by positivity),
          Real.rpow_def_of_pos hQ0]
        apply Real.exp_le_exp.mpr
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hx0, Real.log_pow, Real.log_pow]
        have hL_le_101 : L ≤ (101 / 100 : ℝ) * Real.log Q := by linarith
        linarith [h_o2']
    have e4 : ∀ᶠ Q : ℝ in atTop,
        Real.exp (8 * Cm) * (Real.log (xQ k B Q)) ^ 15 *
          (1 / 4 : ℝ) ^ (Nat.ceil (K_R * Real.log (Real.log (xQ k B Q))) + 1) ≤
          (Real.log (xQ k B Q)) ^ (-A) := by
      have ho := (isLittleO_log_rpow_rpow_atTop 0 (by norm_num : (0 : ℝ) < 4)).bound
        (show (0 : ℝ) < 1 / Real.exp (8 * Cm) by positivity)
      filter_upwards [ev_setup, (Real.tendsto_log_atTop.comp ht_x).eventually ho] with Q hL hho
      set L := Real.log (xQ k B Q)
      have hL1 : 4 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
      have hL0 : 0 < L := by linarith
      change ‖Real.log L ^ (0 : ℝ)‖ ≤ 1 / Real.exp (8 * Cm) * ‖L ^ (4 : ℝ)‖ at hho
      simp only [Real.rpow_zero, norm_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hL0.le (4 : ℝ))] at hho
      have he4 : Real.exp (8 * Cm) ≤ L ^ (4 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hho (Real.exp_pos (8 * Cm)).le
        have : Real.exp (8 * Cm) * (1 / Real.exp (8 * Cm) * L ^ (4 : ℝ)) = L ^ (4 : ℝ) := by
          field_simp [(Real.exp_pos (8 * Cm)).ne']
        linarith
      have h14_le : (1 / 4 : ℝ) ^ (Nat.ceil (K_R * Real.log L) + 1) ≤ L ^ (-K_R) := by
        have hlog4 : 1 ≤ Real.log 4 := by
          have : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
          exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
        have hR : K_R * Real.log L ≤ ((Nat.ceil (K_R * Real.log L) + 1 : ℕ) : ℝ) := by
          have := Nat.le_ceil (K_R * Real.log L); push_cast; linarith
        rw [← Real.exp_log (show (0 : ℝ) < (1 / 4 : ℝ) ^ (Nat.ceil (K_R * Real.log L) + 1) by positivity),
          Real.log_pow, one_div, Real.log_inv, Real.rpow_def_of_pos hL0]
        apply Real.exp_le_exp.mpr
        have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
        have : K_R * Real.log L ≤ ((Nat.ceil (K_R * Real.log L) + 1 : ℕ) : ℝ) * Real.log 4 := by
          calc K_R * Real.log L ≤ ((Nat.ceil (K_R * Real.log L) + 1 : ℕ) : ℝ) * 1 := by linarith
            _ ≤ ((Nat.ceil (K_R * Real.log L) + 1 : ℕ) : ℝ) * Real.log 4 :=
              mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg _)
        linarith
      calc Real.exp (8 * Cm) * L ^ 15 * (1 / 4 : ℝ) ^ (Nat.ceil (K_R * Real.log L) + 1)
          ≤ L ^ (4 : ℝ) * L ^ 15 * L ^ (-K_R) := by
            have h1 := mul_le_mul_of_nonneg_right he4 (by positivity : 0 ≤ L ^ 15)
            exact mul_le_mul h1 h14_le (by positivity) (by positivity)
        _ = L ^ (19 - K_R) := by
            rw [show L ^ 15 = L ^ (15 : ℝ) by norm_cast, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
            congr 1; ring
        _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [K_R]; linarith)
    filter_upwards [e1, e2, e3, e4] with Q h1 h2 h3 h4
    exact ⟨h1, h2.1, h3.1, h3.2, h4, h2.2⟩
  have ev_grh_kill : ∀ᶠ Q : ℝ in atTop,
      Q ^ (9 / 20 : ℝ) * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 * (Real.log (xQ k B Q)) ^ 3 ≤
        Q * (Real.log (xQ k B Q)) ^ (-A - 2) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 7) (by norm_num : (0 : ℝ) < 1 / 20)).bound
      (show (0 : ℝ) < 1 / (512 * (2 : ℝ) ^ (A + 2)) by positivity)
    filter_upwards [ev_setup, ho] with Q hL hho
    have hQ0 : 0 < Q := by linarith [hL.Q_ge]
    have hLQ0 : 0 < Real.log Q := by linarith [hL.logQ_ge]
    have hL0 : 0 < Real.log (xQ k B Q) := by linarith [hL.L_ge, hL.logQ_ge]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLQ0.le _),
      abs_of_nonneg (Real.rpow_nonneg hQ0.le _)] at hho
    have hlog8 : Real.log (8 * Q ^ 2) ≤ 4 * Real.log Q := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hl8 : Real.log 8 ≤ 8 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
      push_cast; linarith [hL.logQ_ge]
    have hL2Q : Real.log (xQ k B Q) ≤ 2 * Real.log Q := hL.L_le
    have hsq2 : Real.sqrt (2 * Q) ≤ 2 * Q ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow Q]
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg hQ0.le (1 / 2 : ℝ)]
    have hQexp : Q ^ (9 / 20 : ℝ) * Q ^ (1 / 2 : ℝ) * Q ^ (1 / 20 : ℝ) = Q := by
      rw [← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num
    have hLA : (Real.log (xQ k B Q)) ^ (A + 2) ≤ (2 * Real.log Q) ^ (A + 2) :=
      Real.rpow_le_rpow hL0.le hL2Q (by linarith)
    have hinv : (Real.log (xQ k B Q)) ^ (-A - 2) = ((Real.log (xQ k B Q)) ^ (A + 2))⁻¹ := by
      rw [← Real.rpow_neg hL0.le]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    have hlogQ_pow : (Real.log Q) ^ 2 * (Real.log (xQ k B Q)) ^ 3 * (Real.log (xQ k B Q)) ^ (A + 2) ≤
        8 * (2 : ℝ) ^ (A + 2) * (Real.log Q) ^ (A + 7) := by
      have h1 : (Real.log (xQ k B Q)) ^ 3 ≤ 8 * (Real.log Q) ^ 3 := by
        have := pow_le_pow_left₀ hL0.le hL2Q 3; linarith [show (2 * Real.log Q) ^ 3 = 8 * (Real.log Q) ^ 3 by ring]
      have h2 : (Real.log (xQ k B Q)) ^ (A + 2) ≤ (2 : ℝ) ^ (A + 2) * (Real.log Q) ^ (A + 2) := by
        rw [← Real.mul_rpow (by norm_num) hLQ0.le]; exact hLA
      have h3 : (Real.log Q) ^ 2 * (Real.log Q) ^ 3 * (Real.log Q) ^ (A + 2) = (Real.log Q) ^ (A + 7) := by
        rw [show (Real.log Q) ^ 2 = (Real.log Q) ^ (2 : ℝ) by norm_cast,
          show (Real.log Q) ^ 3 = (Real.log Q) ^ (3 : ℝ) by norm_cast,
          ← Real.rpow_add hLQ0, ← Real.rpow_add hLQ0]; congr 1; ring
      calc (Real.log Q) ^ 2 * (Real.log (xQ k B Q)) ^ 3 * (Real.log (xQ k B Q)) ^ (A + 2)
          ≤ (Real.log Q) ^ 2 * (8 * (Real.log Q) ^ 3) * ((2 : ℝ) ^ (A + 2) * (Real.log Q) ^ (A + 2)) := by
            gcongr
        _ = 8 * (2 : ℝ) ^ (A + 2) * ((Real.log Q) ^ 2 * (Real.log Q) ^ 3 * (Real.log Q) ^ (A + 2)) := by ring
        _ = 8 * (2 : ℝ) ^ (A + 2) * (Real.log Q) ^ (A + 7) := by rw [h3]
    have hlog8sq : (Real.log (8 * Q ^ 2)) ^ 2 ≤ 16 * (Real.log Q) ^ 2 := by
      have hnn : 0 ≤ Real.log (8 * Q ^ 2) := Real.log_nonneg (by nlinarith [hL.Q_ge])
      have := pow_le_pow_left₀ hnn hlog8 2
      linarith [show (4 * Real.log Q) ^ 2 = 16 * (Real.log Q) ^ 2 by ring]
    have hcoeff : 256 * (2 : ℝ) ^ (A + 2) * (Real.log Q) ^ (A + 7) ≤ Q ^ (1 / 20 : ℝ) := by
      have hpos : 0 < 256 * (2 : ℝ) ^ (A + 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hho hpos.le
      have hsimp : 256 * (2 : ℝ) ^ (A + 2) * (1 / (512 * (2 : ℝ) ^ (A + 2)) * Q ^ (1 / 20 : ℝ)) =
          (1 / 2 : ℝ) * Q ^ (1 / 20 : ℝ) := by field_simp [hpos.ne']; ring
      linarith [Real.rpow_nonneg hQ0.le (1 / 20 : ℝ)]
    calc Q ^ (9 / 20 : ℝ) * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 *
          (Real.log (xQ k B Q)) ^ 3 * (Real.log (xQ k B Q)) ^ (A + 2)
        ≤ Q ^ (9 / 20 : ℝ) * (2 * Q ^ (1 / 2 : ℝ)) * (16 * (Real.log Q) ^ 2) *
          (Real.log (xQ k B Q)) ^ 3 * (Real.log (xQ k B Q)) ^ (A + 2) := by gcongr
      _ = 32 * (Q ^ (9 / 20 : ℝ) * Q ^ (1 / 2 : ℝ)) *
          ((Real.log Q) ^ 2 * (Real.log (xQ k B Q)) ^ 3 * (Real.log (xQ k B Q)) ^ (A + 2)) := by ring
      _ ≤ 32 * (Q ^ (9 / 20 : ℝ) * Q ^ (1 / 2 : ℝ)) *
          (8 * (2 : ℝ) ^ (A + 2) * (Real.log Q) ^ (A + 7)) := by gcongr
      _ = (Q ^ (9 / 20 : ℝ) * Q ^ (1 / 2 : ℝ)) *
          (256 * (2 : ℝ) ^ (A + 2) * (Real.log Q) ^ (A + 7)) := by ring
      _ ≤ (Q ^ (9 / 20 : ℝ) * Q ^ (1 / 2 : ℝ)) * Q ^ (1 / 20 : ℝ) := by gcongr
      _ = Q := hQexp
  exact ev_aux.and ev_grh_kill

set_option maxHeartbeats 800000 in
private lemma typeI_peu_grh_bound
    {Q x z U Cgrh : ℝ} {N : ℤ} {a b t t' e u : ℕ}
    (hQ0 : 0 < Q) (hQge : 100 ≤ Q) (hx0 : 0 < x) (hx3 : 3 ≤ x) (hL4 : 4 ≤ Real.log x)
    (hL_le : Real.log x ≤ 2 * Real.log Q) (hlogQ_ge : 2 ≤ Real.log Q)
    (hU1 : 1 ≤ U) (hU2x : U ^ 2 ≤ x) (hCgrh : 0 < Cgrh)
    (ht : t ∈ Tset z U) (ht' : t' ∈ Tset z U) (ht1 : 1 ≤ t) (ht'1 : 1 ≤ t') (he1 : 1 ≤ e)
    (hm_le_Q : ((t * t' * e : ℕ) : ℝ) ≤ Q) (hcop_u : Nat.Coprime u (t * t' * e))
    (hIoc_a : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊,
      1 ≤ Int.toNat ((a : ℤ) * (q : ℤ) + N) ∧
      ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℝ) ≤ x ∧
      ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N)
    (hIoc_b : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊,
      1 ≤ Int.toNat ((b : ℤ) * (q : ℤ) + N) ∧
      ((Int.toNat ((b : ℤ) * (q : ℤ) + N) : ℕ) : ℝ) ≤ x ∧
      ((Int.toNat ((b : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (b : ℤ) * (q : ℤ) + N)
    (hAP : ∀ (q_mod a_mod M₁ M₂ : ℕ), 0 < q_mod → a_mod.Coprime q_mod → 4 ≤ M₁ → M₁ ≤ M₂ →
      ∀ (w : ℕ → ℝ) (M V : ℝ), 0 ≤ M → 0 ≤ V →
        (∀ k ∈ Finset.Ioc M₁ M₂, |w k| ≤ M) →
        ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |w (k + 1) - w k| ≤ V →
        |∑ p ∈ (Finset.Ioc M₁ M₂).filter (fun p => Nat.Prime p ∧ p % q_mod = a_mod % q_mod), w p -
          (1 / (q_mod.totient : ℝ)) * ∑ p ∈ (Finset.Ioc M₁ M₂).filter Nat.Prime, w p| ≤
          Cgrh * (M + V) * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (q_mod : ℝ) * (M₂ : ℝ))) ^ 2 / Real.log (M₁ : ℝ)) :
    let L := Real.log x
    let na : ℕ → ℕ := fun q => Int.toNat ((a : ℤ) * (q : ℤ) + N)
    let nb : ℕ → ℕ := fun q => Int.toNat ((b : ℤ) * (q : ℤ) + N)
    |(∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q =>
          Nat.Prime q ∧ q % (t * t' * e) = u % (t * t' * e)),
        kappa z U t (na q) * kappa z U t' (nb q)) -
      (1 / ((t * t' * e).totient : ℝ)) *
        ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime,
          kappa z U t (na q) * kappa z U t' (nb q)| ≤
    32 * Cgrh * L * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 := by
  intro L na nb
  have hL0 : 0 < L := by linarith
  set m := t * t' * e
  have hm0 : 0 < m := Nat.mul_pos (Nat.mul_pos ht1 ht'1) he1
  have hM1_4 : 4 ≤ ⌊Q⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hM12 : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_mono (by linarith)
  let w : ℕ → ℝ := fun q => kappa z U t (na q) * kappa z U t' (nb q)
  have hwM : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊, |w q| ≤ 4 * L ^ 2 := by
    intro q hq
    have ⟨hna1, hna_le, _⟩ := hIoc_a q hq
    have ⟨hnb1, hnb_le, _⟩ := hIoc_b q hq
    dsimp only [w]; rw [abs_mul]
    have h1 := abs_kappa_le z U x hU1 (by linarith) hU2x t (na q) ht hna1 hna_le
    have h2 := abs_kappa_le z U x hU1 (by linarith) hU2x t' (nb q) ht' hnb1 hnb_le
    calc |kappa z U t (na q)| * |kappa z U t' (nb q)|
        ≤ (2 * L) * (2 * L) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 4 * L ^ 2 := by ring
  have hwV : ∑ q ∈ Finset.Ico (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊, |w (q + 1) - w q| ≤ 4 * L ^ 2 := by
    have hstep : ∀ q ∈ Finset.Ico (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊,
        |w (q + 1) - w q| ≤
          2 * L * ((Real.log ((na (q + 1) : ℕ) : ℝ) - Real.log ((na q : ℕ) : ℝ)) +
                   (Real.log ((nb (q + 1) : ℕ) : ℝ) - Real.log ((nb q : ℕ) : ℝ))) := by
      intro q hq
      have hqI := Finset.mem_Ico.mp hq
      have hq_in : q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hq1_in : q + 1 ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have ⟨hna1, hna_le, hna_eq⟩ := hIoc_a q hq_in
      have ⟨hna1', hna_le', hna_eq'⟩ := hIoc_a (q + 1) hq1_in
      have ⟨hnb1, hnb_le, hnb_eq⟩ := hIoc_b q hq_in
      have ⟨hnb1', hnb_le', hnb_eq'⟩ := hIoc_b (q + 1) hq1_in
      have hna_mono : na q ≤ na (q + 1) := by
        have : ((na q : ℕ) : ℤ) ≤ ((na (q + 1) : ℕ) : ℤ) := by
          rw [hna_eq, hna_eq']; push_cast; linarith [Int.natCast_nonneg a]
        exact_mod_cast this
      have hnb_mono : nb q ≤ nb (q + 1) := by
        have : ((nb q : ℕ) : ℤ) ≤ ((nb (q + 1) : ℕ) : ℤ) := by
          rw [hnb_eq, hnb_eq']; push_cast; linarith [Int.natCast_nonneg b]
        exact_mod_cast this
      have hrew : w (q + 1) - w q =
          (kappa z U t (na (q + 1)) - kappa z U t (na q)) * kappa z U t' (nb (q + 1)) +
          kappa z U t (na q) * (kappa z U t' (nb (q + 1)) - kappa z U t' (nb q)) := by
        dsimp only [w]; ring
      rw [hrew]
      have h1 := abs_kappa_sub_le z U t (na q) (na (q + 1)) hna1 hna_mono
      have h2 := abs_kappa_sub_le z U t' (nb q) (nb (q + 1)) hnb1 hnb_mono
      have hb1 := abs_kappa_le z U x hU1 (by linarith) hU2x t (na q) ht hna1 hna_le
      have hb2 := abs_kappa_le z U x hU1 (by linarith) hU2x t' (nb (q + 1)) ht' hnb1' hnb_le'
      have ht1_bd : |(kappa z U t (na (q + 1)) - kappa z U t (na q)) * kappa z U t' (nb (q + 1))| ≤
          (Real.log ((na (q + 1) : ℕ) : ℝ) - Real.log ((na q : ℕ) : ℝ)) * (2 * L) := by
        rw [abs_mul]; exact mul_le_mul h1 hb2 (abs_nonneg _) (by
          have hlog_m : Real.log ((na q : ℕ) : ℝ) ≤ Real.log ((na (q + 1) : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (show 0 < na q from hna1)) (Nat.cast_le.mpr hna_mono)
          linarith)
      have ht2_bd : |kappa z U t (na q) * (kappa z U t' (nb (q + 1)) - kappa z U t' (nb q))| ≤
          (2 * L) * (Real.log ((nb (q + 1) : ℕ) : ℝ) - Real.log ((nb q : ℕ) : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul hb1 h2 (abs_nonneg _) (by positivity)
      have htri := abs_add_le
        ((kappa z U t (na (q + 1)) - kappa z U t (na q)) * kappa z U t' (nb (q + 1)))
        (kappa z U t (na q) * (kappa z U t' (nb (q + 1)) - kappa z U t' (nb q)))
      linarith
    have hfl_lt : ⌊Q⌋₊ + 1 ≤ ⌊2 * Q⌋₊ := by
      have h1 : ⌊Q⌋₊ + 1 ≤ ⌊Q + 1⌋₊ := by rw [Nat.floor_add_one hQ0.le]
      exact le_trans h1 (Nat.floor_mono (by linarith))
    have htel : ∀ f : ℕ → ℝ,
        ∑ q ∈ Finset.Ico (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊, (f (q + 1) - f q) = f ⌊2 * Q⌋₊ - f (⌊Q⌋₊ + 1) := by
      intro f
      have aux : ∀ A B, A ≤ B → ∑ q ∈ Finset.Ico A B, (f (q + 1) - f q) = f B - f A := by
        intro A B hAB
        induction B, hAB using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]; ring
      exact aux (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊ hfl_lt
    have ⟨hna1_lo, _, _⟩ := hIoc_a (⌊Q⌋₊ + 1) (Finset.mem_Ioc.mpr ⟨by omega, hfl_lt⟩)
    have ⟨hna1_hi, hna_hi, _⟩ := hIoc_a ⌊2 * Q⌋₊ (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    have ⟨hnb1_lo, _, _⟩ := hIoc_b (⌊Q⌋₊ + 1) (Finset.mem_Ioc.mpr ⟨by omega, hfl_lt⟩)
    have ⟨hnb1_hi, hnb_hi, _⟩ := hIoc_b ⌊2 * Q⌋₊ (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    have hl1 : Real.log ((na ⌊2 * Q⌋₊ : ℕ) : ℝ) - Real.log ((na (⌊Q⌋₊ + 1) : ℕ) : ℝ) ≤ L := by
      have h1 : Real.log ((na ⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (show 0 < na ⌊2 * Q⌋₊ from hna1_hi)) hna_hi
      have h2 : 0 ≤ Real.log ((na (⌊Q⌋₊ + 1) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ na (⌊Q⌋₊ + 1) from hna1_lo))
      linarith
    have hl2 : Real.log ((nb ⌊2 * Q⌋₊ : ℕ) : ℝ) - Real.log ((nb (⌊Q⌋₊ + 1) : ℕ) : ℝ) ≤ L := by
      have h1 : Real.log ((nb ⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (show 0 < nb ⌊2 * Q⌋₊ from hnb1_hi)) hnb_hi
      have h2 : 0 ≤ Real.log ((nb (⌊Q⌋₊ + 1) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ nb (⌊Q⌋₊ + 1) from hnb1_lo))
      linarith
    calc ∑ q ∈ Finset.Ico (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊, |w (q + 1) - w q|
        ≤ ∑ q ∈ Finset.Ico (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊,
            2 * L * ((Real.log ((na (q + 1) : ℕ) : ℝ) - Real.log ((na q : ℕ) : ℝ)) +
                     (Real.log ((nb (q + 1) : ℕ) : ℝ) - Real.log ((nb q : ℕ) : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = 2 * L * ((∑ q ∈ Finset.Ico (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊,
              (Real.log ((na (q + 1) : ℕ) : ℝ) - Real.log ((na q : ℕ) : ℝ))) +
            (∑ q ∈ Finset.Ico (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊,
              (Real.log ((nb (q + 1) : ℕ) : ℝ) - Real.log ((nb q : ℕ) : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * L * ((Real.log ((na ⌊2 * Q⌋₊ : ℕ) : ℝ) - Real.log ((na (⌊Q⌋₊ + 1) : ℕ) : ℝ)) +
            (Real.log ((nb ⌊2 * Q⌋₊ : ℕ) : ℝ) - Real.log ((nb (⌊Q⌋₊ + 1) : ℕ) : ℝ))) := by
          rw [htel (fun q => Real.log ((na q : ℕ) : ℝ)), htel (fun q => Real.log ((nb q : ℕ) : ℝ))]
      _ ≤ 2 * L * (L + L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * L ^ 2 := by ring
  have hap := hAP m u ⌊Q⌋₊ ⌊2 * Q⌋₊ hm0 hcop_u hM1_4 hM12 w (4 * L ^ 2) (4 * L ^ 2)
    (by positivity) (by positivity) hwM hwV
  have hsq_le : Real.sqrt (⌊2 * Q⌋₊ : ℝ) ≤ Real.sqrt (2 * Q) :=
    Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
  have hlog_le : Real.log (2 * (m : ℝ) * (⌊2 * Q⌋₊ : ℝ)) ≤ Real.log (8 * Q ^ 2) := by
    apply Real.log_le_log (by
      have : (4 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast le_trans hM1_4 hM12
      positivity)
    have hfl2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    nlinarith [show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm0]
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) * (⌊2 * Q⌋₊ : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have h2 : (4 : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast le_trans hM1_4 hM12
    nlinarith
  have hlogM1_ge : L / 4 ≤ Real.log (⌊Q⌋₊ : ℝ) := by
    have hQ2 : Q / 2 ≤ (⌊Q⌋₊ : ℝ) := by have := Nat.lt_floor_add_one Q; linarith
    have h1 : Real.log (Q / 2) ≤ Real.log (⌊Q⌋₊ : ℝ) := Real.log_le_log (by linarith) hQ2
    rw [Real.log_div hQ0.ne' (by norm_num)] at h1
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hnum : Cgrh * (4 * L ^ 2 + 4 * L ^ 2) * Real.sqrt (⌊2 * Q⌋₊ : ℝ) *
        (Real.log (2 * (m : ℝ) * (⌊2 * Q⌋₊ : ℝ))) ^ 2 ≤
      Cgrh * (8 * L ^ 2) * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 := by
    have h8 : 4 * L ^ 2 + 4 * L ^ 2 = 8 * L ^ 2 := by ring
    rw [h8]
    have hsq_log : (Real.log (2 * (m : ℝ) * (⌊2 * Q⌋₊ : ℝ))) ^ 2 ≤ (Real.log (8 * Q ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    gcongr
  calc |(∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q => Nat.Prime q ∧ q % m = u % m), w q) -
          (1 / (m.totient : ℝ)) * ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime, w q|
      ≤ Cgrh * (4 * L ^ 2 + 4 * L ^ 2) * Real.sqrt (⌊2 * Q⌋₊ : ℝ) *
          (Real.log (2 * (m : ℝ) * (⌊2 * Q⌋₊ : ℝ))) ^ 2 / Real.log (⌊Q⌋₊ : ℝ) := hap
    _ ≤ Cgrh * (8 * L ^ 2) * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 / (L / 4) :=
        div_le_div₀ (by positivity) hnum (by positivity) hlogM1_ge
    _ = 32 * Cgrh * L * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 := by
        field_simp [hL0.ne']; ring

set_option maxHeartbeats 2400000 in
-- Lemma 10.2(ii): two-multiplier Type I correlation for a, b ∈ D_Q, a ≠ b.
theorem lemma_10_2_ii {k : ℕ} (hk : 7 ≤ k) {D γ B : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) (hB : B1Dyadic k D γ ≤ B)
    {N : ℤ} (hN : N ≠ 0) (hNe : Even N) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 100 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      let x := xQ k B Q
      let L := Real.log x
      let z := Real.exp (L ^ zetaPar k D γ)
      let U := x ^ (1 / 10 : ℝ)
      ∀ a ∈ dset k B Q, ∀ b ∈ dset k B Q, a ≠ b →
        |∑ q ∈ Qset Q,
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
            Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N)) -
          ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b| ≤
          C * ((Qset Q).card : ℝ) * L ^ (-A) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hB36 : 36 ≤ B := le_trans (B1Dyadic_ge_36 k D γ) hB
  have hB2 : 2 ≤ B := by linarith
  have hP := paramHypS_dyadic hk hD hγ hγk
  set ζ := zetaPar k D γ
  have hζ0 : 0 < ζ := lt_trans hP.1 hP.2.2.1
  have hζ1 : ζ < 1 := hP.2.2.2.1
  obtain ⟨Cgrh, hCgrh, hAP⟩ := weighted_primeAP_Ioc_grh
  obtain ⟨Cm, hCm0, hMert⟩ := KcShiftP71.TypeI.sum_prime_inv_pred_le
  obtain ⟨Cb, hCb, xb, hxb, hBp⟩ := Bp_close_EzM ζ hζ0 hζ1 (A + 10) (by linarith) N hN hNe
  have ev_setup := eventually_largeQProps hk hD hγ hγk hB hN
  set K_R : ℝ := A + 20
  have hKR : 20 < K_R := by dsimp only [K_R]; linarith
  have ev_pair := ev_aux_typeI hk hD hγ hγk hB hN (Cm := Cm) (xb := xb) hA
  obtain ⟨Q1, hQ1⟩ := eventually_atTop.mp (ev_setup.and ev_pair)
  set Ctot : ℝ := 32 + 32 * Cgrh + 2 * (4 * Cb ^ 2 + 128) + (128 + 3 * Cb ^ 2) + 1
  refine ⟨Ctot, by positivity, max 100 Q1, le_max_left _ _, fun Q hQ => ?_⟩
  have ⟨hL, ⟨hx_big, h4Lz, hzQ, hQ920, hBrunKill, hLAz⟩, hGrhKill⟩ :=
    hQ1 Q (le_trans (le_max_right _ _) hQ)
  intro x L z U a ha b hb hab
  set R₀ : ℕ := Nat.ceil (K_R * Real.log L)
  set g : ℕ := Piab z N a b
  have hQ0 : 0 < Q := by linarith [hL.Q_ge]
  have hLQ0 : 0 < Real.log Q := by linarith [hL.logQ_ge]
  have hx10000 : 10000 ≤ x := le_trans (le_max_right xb 10000) hx_big
  have hxb_le : xb ≤ x := le_trans (le_max_left xb 10000) hx_big
  have hx0 : 0 < x := by linarith
  have hL4 : 4 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
  have hL0 : 0 < L := by linarith
  have hz2 : 2 ≤ z := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by norm_num)
  have hU2_eq : U ^ 2 = x ^ (1 / 5 : ℝ) := by
    dsimp only [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hU2x : U ^ 2 ≤ x := by
    rw [hU2_eq]; calc x ^ (1 / 5 : ℝ) ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have hU4_eq : U ^ 2 * U ^ 2 = x ^ (2 / 5 : ℝ) := by
    rw [hU2_eq, ← Real.rpow_add hx0]; norm_num
  have hQcard : Q ≤ 2 * ((Qset Q).card : ℝ) * L := by
    have h1 := hL.Qset_lo
    rw [div_le_iff₀ hLQ0] at h1
    have h2 : ((Qset Q).card : ℝ) * Real.log Q ≤ ((Qset Q).card : ℝ) * L :=
      mul_le_mul_of_nonneg_left hL.L_ge (Nat.cast_nonneg _)
    linarith
  have hcop_a : Nat.Coprime a N.natAbs := hL.cop_N a ha
  have hcop_b : Nat.Coprime b N.natAbs := hL.cop_N b hb
  have hcop_ab : Nat.Coprime (a * b) N.natAbs := hcop_a.mul_left hcop_b
  have ha_bds := dq_bounds hk1 (by linarith [hL.Q_ge]) ((mem_dset_iff hk1 (by linarith [hL.Q_ge])).mp ha)
  have hb_bds := dq_bounds hk1 (by linarith [hL.Q_ge]) ((mem_dset_iff hk1 (by linarith [hL.Q_ge])).mp hb)
  have hdiff_lt_z : ((((b : ℤ) - (a : ℤ)) * N).natAbs : ℝ) < z := by
    have h1 : (((b : ℤ) - (a : ℤ)).natAbs : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q := by
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hcast : (((b : ℤ) - (a : ℤ)).natAbs : ℝ) = |(b : ℝ) - (a : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_natCast, Int.cast_natCast]
      rw [hcast, abs_le]; constructor <;> linarith [ha_bds.2, hb_bds.2]
    rw [Int.natAbs_mul, Nat.cast_mul]
    have hmul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg N.natAbs)
    exact lt_of_le_of_lt hmul hL.abN_lt_z
  -- Define shifted integer functions on all q ∈ Ioc ⌊Q⌋₊ ⌊2*Q⌋₊
  let na : ℕ → ℕ := fun q => Int.toNat ((a : ℤ) * (q : ℤ) + N)
  let nb : ℕ → ℕ := fun q => Int.toNat ((b : ℤ) * (q : ℤ) + N)
  have hIoc_props : ∀ c ∈ dset k B Q, ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊,
      1 ≤ Int.toNat ((c : ℤ) * (q : ℤ) + N) ∧
      ((Int.toNat ((c : ℤ) * (q : ℤ) + N) : ℕ) : ℝ) ≤ x ∧
      ((Int.toNat ((c : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (c : ℤ) * (q : ℤ) + N := by
    intro c hc q hq
    have hc_bds := dq_bounds hk1 (by linarith [hL.Q_ge]) ((mem_dset_iff hk1 (by linarith [hL.Q_ge])).mp hc)
    have hq_lo : Q < (q : ℝ) := (Nat.floor_lt hQ0.le).mp (Finset.mem_Ioc.mp hq).1
    have hq_hi : (q : ℝ) ≤ 2 * Q := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hq).2) (Nat.floor_le (by linarith))
    have hN_ge : -((N.natAbs : ℝ)) ≤ (N : ℝ) := by
      have := neg_abs_le (N : ℝ); simpa [Int.cast_abs] using this
    have hN_le : (N : ℝ) ≤ (N.natAbs : ℝ) := by
      have := le_abs_self (N : ℝ); simpa [Int.cast_abs] using this
    have ha0_1 : 1 ≤ a0 k B Q := by
      unfold a0
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hpow : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
        Real.one_le_rpow (by linarith [hL.logQ_ge]) (by
          have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
      nlinarith
    have hposR : (1 : ℝ) ≤ (c : ℝ) * (q : ℝ) + (N : ℝ) := by
      have hcq : a0 k B Q * Q < (c : ℝ) * (q : ℝ) := mul_lt_mul'' hc_bds.1 hq_lo (by linarith) hQ0.le
      have hN_le_Q : (N.natAbs : ℝ) ≤ Q / 2 := by linarith [hL.Q_ge, hL.N_le]
      nlinarith
    have hposZ : (1 : ℤ) ≤ (c : ℤ) * (q : ℤ) + N := by exact_mod_cast hposR
    have heqZ : ((Int.toNat ((c : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (c : ℤ) * (q : ℤ) + N :=
      Int.toNat_of_nonneg (by omega)
    have hhiR : (c : ℝ) * (q : ℝ) + (N : ℝ) ≤ x := by
      have hmul : (c : ℝ) * (q : ℝ) ≤ 2 * (2 : ℝ) ^ k * a0 k B Q * Q := by
        have := mul_le_mul hc_bds.2 hq_hi (Nat.cast_nonneg q) (by positivity); linarith
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hNx : (N.natAbs : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q * Q := by nlinarith [hL.Q_ge, hL.N_le]
      dsimp only [x]; unfold xQ; linarith
    refine ⟨by omega, ?_, heqZ⟩
    have : ((Int.toNat ((c : ℤ) * (q : ℤ) + N) : ℕ) : ℝ) = (c : ℝ) * (q : ℝ) + (N : ℝ) := by
      exact_mod_cast heqZ
    linarith
  -- Coprimality and size helpers for t, t' ∈ Tset z U and e ∣ g with ω(e) ≤ R₀ + 1
  have ht_cop_small : ∀ t ∈ Tset z U, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ z → Nat.Coprime m t := by
    intro t ht m hm1 hmz
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpt : p ∣ t := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_le : (p : ℝ) ≤ z := le_trans (by exact_mod_cast Nat.le_of_dvd (by omega) hpm) hmz
    have hr := (Finset.mem_filter.mp ht).2
    unfold Rz at hr; split_ifs at hr with h
    · rcases h with rfl | hgt
      · exact hp.one_lt.ne' (Nat.dvd_one.mp hpt)
      · have hmf : t.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpt
        linarith [show (t.minFac : ℝ) ≤ (p : ℝ) by exact_mod_cast hmf]
    · norm_num at hr
  have ht_cop_e : ∀ t ∈ Tset z U, ∀ e ∈ g.divisors, Nat.Coprime t e := by
    intro t ht e he
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpt : p ∣ t := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpe : p ∣ e := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpg : p ∣ g := hpe.trans (Nat.dvd_of_mem_divisors he)
    have hp_le : (p : ℝ) ≤ z := ((prime_dvd_Piab_iff z (by linarith) N a b p hp).mp hpg).1
    have hr := (Finset.mem_filter.mp ht).2
    unfold Rz at hr; split_ifs at hr with h
    · rcases h with rfl | hgt
      · exact hp.one_lt.ne' (Nat.dvd_one.mp hpt)
      · have hmf : t.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpt
        linarith [show (t.minFac : ℝ) ≤ (p : ℝ) by exact_mod_cast hmf]
    · norm_num at hr
  have he_le_zpow : ∀ e ∈ g.divisors, ∀ m : ℕ, e.primeFactors.card ≤ m → (e : ℝ) ≤ z ^ m := by
    intro e he m hm
    have hg_sq : Squarefree g := squarefree_Piab z N a b
    have he_sq : Squarefree e := hg_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    have he_prod : e = ∏ p ∈ e.primeFactors, p := (Nat.prod_primeFactors_of_squarefree he_sq).symm
    have h1 : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      conv_lhs => rw [he_prod]; rw [Nat.cast_prod]
    rw [h1]
    have h2 : ∏ p ∈ e.primeFactors, (p : ℝ) ≤ ∏ _p ∈ e.primeFactors, z :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpg : p ∣ g := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors he)
        exact ((prime_dvd_Piab_iff z (by linarith) N a b p hpr).mp hpg).1
    rw [Finset.prod_const] at h2
    exact le_trans h2 (pow_le_pow_right₀ (by linarith) hm)
  have hmod_le_Q920 : ∀ t ∈ Tset z U, ∀ t' ∈ Tset z U, ∀ e ∈ g.divisors,
      e.primeFactors.card ≤ R₀ + 1 →
      ((t * t' * e : ℕ) : ℝ) ≤ Q ^ (9 / 20 : ℝ) := by
    intro t ht t' ht' e he hω
    have ht_le : (t : ℝ) ≤ U ^ 2 :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2) (Nat.floor_le (by positivity))
    have ht'_le : (t' : ℝ) ≤ U ^ 2 :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht').1).2) (Nat.floor_le (by positivity))
    have he_le : (e : ℝ) ≤ (2 * z) ^ (R₀ + 1) :=
      le_trans (he_le_zpow e he (R₀ + 1) hω) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    have hL10 : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ (by linarith)
    push_cast
    calc (t : ℝ) * (t' : ℝ) * (e : ℝ)
        ≤ (U ^ 2 * U ^ 2) * (2 * z) ^ (R₀ + 1) := by
          exact mul_le_mul (mul_le_mul ht_le ht'_le (Nat.cast_nonneg _) (by positivity)) he_le (Nat.cast_nonneg _) (by positivity)
      _ = x ^ (2 / 5 : ℝ) * (2 * z) ^ (R₀ + 1) := by rw [hU4_eq]
      _ ≤ x ^ (2 / 5 : ℝ) * (2 * z) ^ (R₀ + 1) * L ^ 10 := le_mul_of_one_le_right (by positivity) hL10
      _ ≤ Q ^ (9 / 20 : ℝ) := hQ920
  have hQ920_lt_Q : Q ^ (9 / 20 : ℝ) < Q := by
    calc Q ^ (9 / 20 : ℝ) < Q ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith [hL.Q_ge]) (by norm_num)
      _ = Q := Real.rpow_one Q
  have hcop_q_mod : ∀ q ∈ Qset Q, ∀ t ∈ Tset z U, ∀ t' ∈ Tset z U, ∀ e ∈ g.divisors,
      e.primeFactors.card ≤ R₀ + 1 → Nat.Coprime q (t * t' * e) := by
    intro q hq t ht t' ht' e he hω
    have ⟨hpr, hq1, _⟩ := (mem_Qset_iff hQ0.le).mp hq
    have hm_pos : 0 < t * t' * e := by
      have ht1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have ht'1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht').1).1
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
      positivity
    have hm_lt : t * t' * e < q := by
      have := lt_trans (lt_of_le_of_lt (hmod_le_Q920 t ht t' ht' e he hω) hQ920_lt_Q) hq1
      exact_mod_cast this
    exact (hpr.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt)
  have hcard_Res : ∀ t ∈ Tset z U, ∀ t' ∈ Tset z U, Nat.Coprime t t' → ∀ e ∈ g.divisors,
      (ResSet N a b t t' e).card = nuabMul N a b e := by
    intro t ht t' ht' htt' e he
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
    have ht'1 : 1 ≤ t' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht').1).1
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hsqe : Squarefree e := (squarefree_Piab z N a b).squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    have ha1 : 1 ≤ a := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) ha).2.2.1
    have hb1 : 1 ≤ b := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) hb).2.2.1
    have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
    have ha_le_z : (a : ℝ) ≤ z := by
      have h1 : (a : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q := ha_bds.2
      have h2 : (1 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hN1
      nlinarith [hL.abN_lt_z]
    have hb_le_z : (b : ℝ) ≤ z := by
      have h1 : (b : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q := hb_bds.2
      have h2 : (1 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hN1
      nlinarith [hL.abN_lt_z]
    have hN_le_z : (N.natAbs : ℝ) ≤ z := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have ha01 : (1 : ℝ) ≤ a0 k B Q := by
        unfold a0
        have hpow : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
          Real.one_le_rpow (by linarith [hL.logQ_ge]) (by
            have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
        nlinarith
      nlinarith [hL.abN_lt_z]
    exact card_ResSet_eq ht1 ht'1 he1 hsqe htt' (ht_cop_e t ht e he) (ht_cop_e t' ht' e he)
      (ht_cop_small t ht a ha1 ha_le_z) (ht_cop_small t ht N.natAbs hN1 hN_le_z)
      (ht_cop_small t' ht' b hb1 hb_le_z) (ht_cop_small t' ht' N.natAbs hN1 hN_le_z)
  -- Step A: Rewrite each summand using Phi_eq_Rz_mul_sum_kappa + rz_mul_eq_gcd_Piab + coprime_of_dvd_shifted
  set Tpairs := (Tset z U ×ˢ Tset z U).filter (fun p => Nat.Coprime p.1 p.2)
  set Elow := g.divisors.filter (fun e => e.primeFactors.card ≤ R₀)
  set Ehigh := g.divisors.filter (fun e => e.primeFactors.card = R₀ + 1)
  have hPhi_prod : ∀ q ∈ Qset Q,
      Phi z U U (na q) * Phi z U U (nb q) =
        (if Nat.gcd (na q * nb q) g = 1 then 1 else 0) *
          ∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0 := by
    intro q hq
    have hq_Ioc : q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := (Finset.mem_filter.mp hq).1
    have ⟨hpr, hq1, _⟩ := (mem_Qset_iff hQ0.le).mp hq
    have ⟨hna1, _, hna_eq⟩ := hIoc_props a ha q hq_Ioc
    have ⟨hnb1, _, hnb_eq⟩ := hIoc_props b hb q hq_Ioc
    rw [Phi_eq_Rz_mul_sum_kappa z U hU1 (na q) hna1, Phi_eq_Rz_mul_sum_kappa z U hU1 (nb q) hnb1]
    have hmul_re : (Rz z (na q) * ∑ t ∈ Tset z U, if t ∣ na q then kappa z U t (na q) else 0) *
        (Rz z (nb q) * ∑ t' ∈ Tset z U, if t' ∣ nb q then kappa z U t' (nb q) else 0) =
        (Rz z (na q) * Rz z (nb q)) *
          ((∑ t ∈ Tset z U, if t ∣ na q then kappa z U t (na q) else 0) *
           (∑ t' ∈ Tset z U, if t' ∣ nb q then kappa z U t' (nb q) else 0)) := by ring
    rw [hmul_re, rz_mul_eq_gcd_Piab hz2 hpr (lt_trans hzQ hq1) hna1 hnb1 hna_eq hnb_eq]
    congr 1
    rw [Finset.sum_mul_sum, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun t' ht' => ?_
    have hr1 : Rz z t = 1 := (Finset.mem_filter.mp ht).2
    by_cases hd : t ∣ na q ∧ t' ∣ nb q
    · have hcop : Nat.Coprime t t' := coprime_of_dvd_shifted hN hab hdiff_lt_z hr1
        (hna_eq ▸ Int.ofNat_dvd.mpr hd.1) (hnb_eq ▸ Int.ofNat_dvd.mpr hd.2)
      rw [if_pos hd.1, if_pos hd.2, if_pos hcop, if_pos hd]
    · by_cases hcop : Nat.Coprime t t'
      · rw [if_pos hcop, if_neg hd]
        by_cases h1 : t ∣ na q
        · have h2 : ¬ t' ∣ nb q := fun h2 => hd ⟨h1, h2⟩
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · rw [if_neg hcop]
        by_cases h1 : t ∣ na q
        · have h2 : ¬ t' ∣ nb q := fun h2 => hd ⟨h1, h2⟩
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
  -- Step B: Brun truncation
  let S_actual : ℝ := ∑ q ∈ Qset Q, Phi z U U (na q) * Phi z U U (nb q)
  let S_trunc : ℝ := ∑ q ∈ Qset Q,
    (∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) * (if e ∣ na q * nb q then 1 else 0)) *
      ∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0
  have hBrun_err : |S_actual - S_trunc| ≤ 32 * ((Qset Q).card : ℝ) * L ^ (-A) := by
    have hsub_eq : S_actual - S_trunc = ∑ q ∈ Qset Q,
        ((if Nat.gcd (na q * nb q) g = 1 then (1 : ℝ) else 0) -
          ∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) * (if e ∣ na q * nb q then 1 else 0)) *
        (∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0) := by
      dsimp only [S_actual, S_trunc]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hPhi_prod q hq]; ring
    rw [hsub_eq]
    have hpt : ∀ q ∈ Qset Q,
        |((if Nat.gcd (na q * nb q) g = 1 then (1 : ℝ) else 0) -
          ∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) * (if e ∣ na q * nb q then 1 else 0)) *
        (∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0)| ≤
        4 * L ^ 2 * ∑ p ∈ Tpairs, ∑ e ∈ Ehigh,
          if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0 := by
      intro q hq
      have hq_Ioc : q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := (Finset.mem_filter.mp hq).1
      have ⟨hna1, hna_le, _⟩ := hIoc_props a ha q hq_Ioc
      have ⟨hnb1, hnb_le, _⟩ := hIoc_props b hb q hq_Ioc
      rw [abs_mul]
      have hbt := brun_truncation_gcd (squarefree_Piab z N a b) (by positivity : na q * nb q ≠ 0) R₀
      have hK_bd : |∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then
            kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0| ≤
          4 * L ^ 2 * ∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        split_ifs
        · rw [abs_mul, mul_one]
          have h1 := abs_kappa_le z U x hU1 (by linarith) hU2x p.1 (na q) hp1 hna1 hna_le
          have h2 := abs_kappa_le z U x hU1 (by linarith) hU2x p.2 (nb q) hp2 hnb1 hnb_le
          calc |kappa z U p.1 (na q)| * |kappa z U p.2 (nb q)|
              ≤ (2 * L) * (2 * L) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = 4 * L ^ 2 := by ring
        · rw [abs_zero, mul_zero]
      have hmul_sum : (∑ e ∈ Ehigh, if e ∣ na q * nb q then (1 : ℝ) else 0) *
          (4 * L ^ 2 * ∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then (1 : ℝ) else 0) =
          4 * L ^ 2 * ∑ p ∈ Tpairs, ∑ e ∈ Ehigh,
            if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0 := by
        rw [show (∑ e ∈ Ehigh, if e ∣ na q * nb q then (1 : ℝ) else 0) *
            (4 * L ^ 2 * ∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then (1 : ℝ) else 0) =
            4 * L ^ 2 * ((∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then (1 : ℝ) else 0) *
              (∑ e ∈ Ehigh, if e ∣ na q * nb q then (1 : ℝ) else 0)) by ring]
        congr 1
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases h12 : p.1 ∣ na q ∧ p.2 ∣ nb q
        · by_cases he_div : e ∣ na q * nb q
          · rw [if_pos h12, if_pos he_div, if_pos ⟨h12.1, h12.2, he_div⟩, mul_one]
          · rw [if_pos h12, if_neg he_div, if_neg (fun h => he_div h.2.2), mul_zero]
        · rw [if_neg h12, zero_mul, if_neg (fun h => h12 ⟨h.1, h.2.1⟩)]
      calc _ ≤ (∑ e ∈ Ehigh, if e ∣ na q * nb q then (1 : ℝ) else 0) *
            (4 * L ^ 2 * ∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then (1 : ℝ) else 0) :=
            mul_le_mul hbt hK_bd (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        _ = _ := hmul_sum
    have hsum1 : |∑ q ∈ Qset Q,
          ((if Nat.gcd (na q * nb q) g = 1 then (1 : ℝ) else 0) -
            ∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) * (if e ∣ na q * nb q then 1 else 0)) *
          (∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0)| ≤
        4 * L ^ 2 * ∑ p ∈ Tpairs, ∑ e ∈ Ehigh,
          ∑ q ∈ Qset Q, if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0 := by
      have hswap : ∑ q ∈ Qset Q, ∑ p ∈ Tpairs, ∑ e ∈ Ehigh,
            (if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0) =
          ∑ p ∈ Tpairs, ∑ e ∈ Ehigh, ∑ q ∈ Qset Q,
            (if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [← hswap, Finset.mul_sum]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt)
    -- Bound each inner count over q ∈ Qset Q by 4 * Q * nuabMul e / (p.1 * p.2 * e)
    have hinner : ∀ p ∈ Tpairs, ∀ e ∈ Ehigh,
        (∑ q ∈ Qset Q, if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0) ≤
          4 * Q * ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) *
            ((nuabMul N a b e : ℝ) / (e.totient : ℝ)) := by
      intro p hp e he
      have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hcop_p := (Finset.mem_filter.mp hp).2
      have he_d := (Finset.mem_filter.mp he).1
      have he_ω := (Finset.mem_filter.mp he).2
      have ht1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
      have ht'1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he_d
      set m := p.1 * p.2 * e
      have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos ht1 ht'1) he1
      have hm_le_Q : (m : ℝ) ≤ Q :=
        le_trans (hmod_le_Q920 p.1 hp1 p.2 hp2 e he_d (by omega)) hQ920_lt_Q.le
      have hcnt_le : (∑ q ∈ Qset Q, if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0) ≤
          ∑ u ∈ ResSet N a b p.1 p.2 e,
            (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q => q % m = u % m)).card : ℝ) := by
        have hstep : ∀ q ∈ Qset Q,
            (if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then (1 : ℝ) else 0) ≤
            ∑ u ∈ ResSet N a b p.1 p.2 e, if q % m = u % m then (1 : ℝ) else 0 := by
          intro q hq
          by_cases hd : p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q
          · rw [if_pos hd]
            have hq_Ioc : q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := (Finset.mem_filter.mp hq).1
            have ⟨_, _, hna_eq⟩ := hIoc_props a ha q hq_Ioc
            have ⟨_, _, hnb_eq⟩ := hIoc_props b hb q hq_Ioc
            have hcop_qm : Nat.Coprime q m := hcop_q_mod q hq p.1 hp1 p.2 hp2 e he_d (by omega)
            have hmem : q % m ∈ ResSet N a b p.1 p.2 e := by
              rw [mem_ResSet_iff ht1 ht'1 he1 hcop_qm]
              exact ⟨hna_eq ▸ Int.ofNat_dvd.mpr hd.1, hnb_eq ▸ Int.ofNat_dvd.mpr hd.2.1,
                by rw [← hna_eq, ← hnb_eq]; exact_mod_cast hd.2.2⟩
            calc (1 : ℝ) = if q % m = (q % m) % m then (1 : ℝ) else 0 := by
                  rw [Nat.mod_mod, if_pos rfl]
              _ ≤ ∑ u ∈ ResSet N a b p.1 p.2 e, if q % m = u % m then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun u => if q % m = u % m then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hmem
          · rw [if_neg hd]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        calc _ ≤ ∑ q ∈ Qset Q, ∑ u ∈ ResSet N a b p.1 p.2 e, if q % m = u % m then (1 : ℝ) else 0 :=
              Finset.sum_le_sum hstep
          _ = ∑ u ∈ ResSet N a b p.1 p.2 e, ∑ q ∈ Qset Q, if q % m = u % m then (1 : ℝ) else 0 :=
              Finset.sum_comm
          _ ≤ ∑ u ∈ ResSet N a b p.1 p.2 e,
                ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊, if q % m = u % m then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun u _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by split_ifs <;> norm_num
          _ = _ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hIoc_bd : ∀ u ∈ ResSet N a b p.1 p.2 e,
          (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q => q % m = u % m)).card : ℝ) ≤ 4 * Q / (m : ℝ) := by
        intro u _
        have h1 := card_Ioc_mod_le (A := ⌊Q⌋₊) (B := ⌊2 * Q⌋₊) (m := m) (u := u) hm1
        have hsub : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := by
          have : ⌊2 * Q⌋₊ - ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.sub_le _ _
          exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith))
        have h2 : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) / (m : ℝ) ≤ 2 * Q / (m : ℝ) :=
          div_le_div_of_nonneg_right hsub (by positivity)
        have h3 : (1 : ℝ) ≤ 2 * Q / (m : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]; linarith
        calc _ ≤ ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) / (m : ℝ) + 1 := h1
          _ ≤ 2 * Q / (m : ℝ) + 2 * Q / (m : ℝ) := add_le_add h2 h3
          _ = 4 * Q / (m : ℝ) := by ring
      have hcard_eq := hcard_Res p.1 hp1 p.2 hp2 hcop_p e he_d
      have htot_le : (e.totient : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.totient_le e
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
      have hetot_pos : (0 : ℝ) < (e.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      calc _ ≤ ∑ _u ∈ ResSet N a b p.1 p.2 e, (4 * Q / (m : ℝ)) :=
            le_trans hcnt_le (Finset.sum_le_sum hIoc_bd)
        _ = ((ResSet N a b p.1 p.2 e).card : ℝ) * (4 * Q / (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 4 * Q * ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) * ((nuabMul N a b e : ℝ) / (e : ℝ)) := by
            rw [hcard_eq]; dsimp only [m]; push_cast; ring
        _ ≤ 4 * Q * ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) * ((nuabMul N a b e : ℝ) / (e.totient : ℝ)) := by
            gcongr
    have hM1 : 1 ≤ ⌊U ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith [hU1])
    have hT_inv : ∑ t ∈ Tset z U, (1 : ℝ) / (t : ℝ) ≤ L := by
      have hsub : Tset z U ⊆ Finset.Icc 1 ⌊U ^ 2⌋₊ := Finset.filter_subset _ _
      calc ∑ t ∈ Tset z U, (1 : ℝ) / (t : ℝ)
          ≤ ∑ t ∈ Finset.Icc 1 ⌊U ^ 2⌋₊, (1 : ℝ) / (t : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ Real.log (⌊U ^ 2⌋₊ : ℝ) + 1 := sum_inv_Icc_le ⌊U ^ 2⌋₊ hM1
        _ ≤ Real.log (x ^ (1 / 5 : ℝ)) + 1 := by
            have hle : (⌊U ^ 2⌋₊ : ℝ) ≤ x ^ (1 / 5 : ℝ) := by rw [← hU2_eq]; exact Nat.floor_le (by positivity)
            linarith [Real.log_le_log (by exact_mod_cast (show 0 < ⌊U ^ 2⌋₊ by omega)) hle]
        _ = (1 / 5 : ℝ) * L + 1 := by rw [Real.log_rpow hx0]
        _ ≤ L := by linarith
    have hTpairs_inv : ∑ p ∈ Tpairs, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) ≤ L ^ 2 := by
      have hsub : Tpairs ⊆ Tset z U ×ˢ Tset z U := Finset.filter_subset _ _
      calc ∑ p ∈ Tpairs, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))
          ≤ ∑ p ∈ Tset z U ×ˢ Tset z U, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (∑ t ∈ Tset z U, (1 : ℝ) / (t : ℝ)) * (∑ t' ∈ Tset z U, (1 : ℝ) / (t' : ℝ)) := by
            rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
        _ ≤ L * L := mul_le_mul hT_inv hT_inv (Finset.sum_nonneg fun _ _ => by positivity) hL0.le
        _ = L ^ 2 := by ring
    have hbt_nu := (brun_tail_nuab hz2 hNe hcop_ab Cm (hMert z hz2) R₀).1
    have hexp_le : Real.exp (8 * Real.log (Real.log z) + 8 * Cm) ≤ Real.exp (8 * Cm) * L ^ 8 := by
      rw [Real.exp_add, show 8 * Real.log (Real.log z) = Real.log ((Real.log z) ^ 8) by
        rw [Real.log_pow]; ring, Real.exp_log (by
        have : Real.log z = L ^ ζ := Real.log_exp _
        rw [this]; positivity)]
      have hlogz : Real.log z ≤ L := by
        rw [Real.log_exp]; calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hζ1.le
          _ = L := Real.rpow_one L
      have hlogz0 : 0 ≤ Real.log z := by rw [Real.log_exp]; positivity
      have hpow8 := pow_le_pow_left₀ hlogz0 hlogz 8
      nlinarith [Real.exp_pos (8 * Cm)]
    have hEhigh_bd : ∑ e ∈ Ehigh, (nuabMul N a b e : ℝ) / (e.totient : ℝ) ≤
        Real.exp (8 * Cm) * L ^ 8 * (1 / 4 : ℝ) ^ (R₀ + 1) :=
      le_trans hbt_nu (mul_le_mul_of_nonneg_right hexp_le (by positivity))
    have hL13_15 : L ^ 13 ≤ L ^ 15 := by
      have : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [pow_nonneg hL0.le 13]
    calc |∑ q ∈ Qset Q,
            ((if Nat.gcd (na q * nb q) g = 1 then (1 : ℝ) else 0) -
              ∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) * (if e ∣ na q * nb q then 1 else 0)) *
            (∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0)|
        ≤ 4 * L ^ 2 * ∑ p ∈ Tpairs, ∑ e ∈ Ehigh,
            (4 * Q * ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) *
              ((nuabMul N a b e : ℝ) / (e.totient : ℝ))) :=
          le_trans hsum1 (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun e he => hinner p hp e he) (by positivity))
      _ = 16 * L ^ 2 * Q * (∑ p ∈ Tpairs, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))) *
            (∑ e ∈ Ehigh, (nuabMul N a b e : ℝ) / (e.totient : ℝ)) := by
          have : ∀ p : ℕ × ℕ, ∑ e ∈ Ehigh,
              4 * Q * ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) *
                ((nuabMul N a b e : ℝ) / (e.totient : ℝ)) =
              (4 * Q * ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))) *
                ∑ e ∈ Ehigh, (nuabMul N a b e : ℝ) / (e.totient : ℝ) := fun p => (Finset.mul_sum ..).symm
          simp_rw [this, ← Finset.sum_mul]
          have h2 : ∑ p ∈ Tpairs, 4 * Q * ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) =
              4 * Q * ∑ p ∈ Tpairs, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [h2]; ring
      _ ≤ 16 * L ^ 2 * (2 * ((Qset Q).card : ℝ) * L) * L ^ 2 *
            (Real.exp (8 * Cm) * L ^ 8 * (1 / 4 : ℝ) ^ (R₀ + 1)) := by
          have h1 : 16 * L ^ 2 * Q ≤ 16 * L ^ 2 * (2 * ((Qset Q).card : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hQcard (by positivity)
          have h2 := mul_le_mul h1 hTpairs_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul h2 hEhigh_bd (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 32 * ((Qset Q).card : ℝ) * (Real.exp (8 * Cm) * L ^ 13 * (1 / 4 : ℝ) ^ (R₀ + 1)) := by ring
      _ ≤ 32 * ((Qset Q).card : ℝ) * (Real.exp (8 * Cm) * L ^ 15 * (1 / 4 : ℝ) ^ (R₀ + 1)) := by gcongr
      _ ≤ 32 * ((Qset Q).card : ℝ) * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hBrunKill (by positivity)
  -- Step C: Swap sum + CRT + GRH primeAP
  let Vtrunc : ℝ := ∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) * ((nuabMul N a b e : ℝ) / (e.totient : ℝ))
  let Ksum : ℕ → ℝ := fun q =>
    ∑ p ∈ Tpairs, kappa z U p.1 (na q) * kappa z U p.2 (nb q) / ((p.1.totient : ℝ) * (p.2.totient : ℝ))
  let S_main : ℝ := Vtrunc * ∑ q ∈ Qset Q, Ksum q
  have hGRH_err : |S_trunc - S_main| ≤ 32 * Cgrh * ((Qset Q).card : ℝ) * L ^ (-A) := by
    have hTrunc_swap : S_trunc = ∑ p ∈ Tpairs, ∑ e ∈ Elow,
        (ArithmeticFunction.moebius e : ℝ) *
        ∑ u ∈ ResSet N a b p.1 p.2 e,
          ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q =>
              Nat.Prime q ∧ q % (p.1 * p.2 * e) = u % (p.1 * p.2 * e)),
            kappa z U p.1 (na q) * kappa z U p.2 (nb q) := by
      dsimp only [S_trunc]
      have h1 : ∀ q ∈ Qset Q,
          (∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) * (if e ∣ na q * nb q then 1 else 0)) *
            (∑ p ∈ Tpairs, if p.1 ∣ na q ∧ p.2 ∣ nb q then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0) =
          ∑ p ∈ Tpairs, ∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) *
            ∑ u ∈ ResSet N a b p.1 p.2 e,
              if q % (p.1 * p.2 * e) = u % (p.1 * p.2 * e) then
                kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0 := by
        intro q hq
        rw [mul_comm, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun e he => ?_
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have he_d := (Finset.mem_filter.mp he).1
        have he_ω := (Finset.mem_filter.mp he).2
        have ht1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
        have ht'1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he_d
        set m := p.1 * p.2 * e
        have hq_Ioc : q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := (Finset.mem_filter.mp hq).1
        have ⟨_, _, hna_eq⟩ := hIoc_props a ha q hq_Ioc
        have ⟨_, _, hnb_eq⟩ := hIoc_props b hb q hq_Ioc
        have hcop_qm : Nat.Coprime q m := hcop_q_mod q hq p.1 hp1 p.2 hp2 e he_d (by omega)
        have hsum_u : ∑ u ∈ ResSet N a b p.1 p.2 e,
            (if q % m = u % m then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0) =
            if p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q then
              kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0 := by
          have hrew : ∀ u ∈ ResSet N a b p.1 p.2 e,
              (if q % m = u % m then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0) =
              if u = q % m then kappa z U p.1 (na q) * kappa z U p.2 (nb q) else 0 := by
            intro u hu
            have hult : u < m := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
            simp only [Nat.mod_eq_of_lt hult, eq_comm]
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq']
          have hmem_iff : q % m ∈ ResSet N a b p.1 p.2 e ↔
              p.1 ∣ na q ∧ p.2 ∣ nb q ∧ e ∣ na q * nb q := by
            rw [mem_ResSet_iff ht1 ht'1 he1 hcop_qm, ← hna_eq, ← hnb_eq]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨Int.ofNat_dvd.mp h1, Int.ofNat_dvd.mp h2, by exact_mod_cast h3⟩,
              fun ⟨h1, h2, h3⟩ => ⟨Int.ofNat_dvd.mpr h1, Int.ofNat_dvd.mpr h2, by exact_mod_cast h3⟩⟩
          by_cases h1 : q % m ∈ ResSet N a b p.1 p.2 e
          · rw [if_pos h1, if_pos (hmem_iff.mp h1)]
          · rw [if_neg h1, if_neg (fun h2 => h1 (hmem_iff.mpr h2))]
        rw [hsum_u]
        by_cases h12 : p.1 ∣ na q ∧ p.2 ∣ nb q
        · by_cases he_div : e ∣ na q * nb q
          · rw [if_pos h12, if_pos he_div, if_pos ⟨h12.1, h12.2, he_div⟩]; ring
          · rw [if_pos h12, if_neg he_div, if_neg (fun h => he_div h.2.2)]; ring
        · rw [if_neg h12, zero_mul, if_neg (fun h => h12 ⟨h.1, h.2.1⟩), mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold Qset
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpr : Nat.Prime q
      · by_cases hmod : q % (p.1 * p.2 * e) = u % (p.1 * p.2 * e)
        · rw [if_pos hpr, if_pos hmod, if_pos ⟨hpr, hmod⟩]
        · rw [if_pos hpr, if_neg hmod, if_neg (fun h => hmod h.2)]
      · rw [if_neg hpr, if_neg (fun h => hpr h.1)]
    have hMain_swap : S_main = ∑ p ∈ Tpairs, ∑ e ∈ Elow,
        (ArithmeticFunction.moebius e : ℝ) *
        ∑ _u ∈ ResSet N a b p.1 p.2 e,
          (1 / ((p.1 * p.2 * e).totient : ℝ)) *
            ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime,
              kappa z U p.1 (na q) * kappa z U p.2 (nb q) := by
      dsimp only [S_main, Vtrunc, Ksum]
      have hK_swap : ∑ q ∈ Qset Q, ∑ p ∈ Tpairs,
            kappa z U p.1 (na q) * kappa z U p.2 (nb q) / ((p.1.totient : ℝ) * (p.2.totient : ℝ)) =
          ∑ p ∈ Tpairs, (1 / ((p.1.totient : ℝ) * (p.2.totient : ℝ))) *
            ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime,
              kappa z U p.1 (na q) * kappa z U p.2 (nb q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold Qset
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hK_swap, mul_comm, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun e he => ?_
      have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hcop_p := (Finset.mem_filter.mp hp).2
      have he_d := (Finset.mem_filter.mp he).1
      have hcop_12e : Nat.Coprime (p.1 * p.2) e := (ht_cop_e p.1 hp1 e he_d).mul_left (ht_cop_e p.2 hp2 e he_d)
      have htot : ((p.1 * p.2 * e).totient : ℝ) = (p.1.totient : ℝ) * (p.2.totient : ℝ) * (e.totient : ℝ) := by
        rw [Nat.totient_mul hcop_12e, Nat.totient_mul hcop_p]; push_cast; rfl
      rw [Finset.sum_const, nsmul_eq_mul, hcard_Res p.1 hp1 p.2 hp2 hcop_p e he_d, htot]
      ring
    rw [hTrunc_swap, hMain_swap, ← Finset.sum_sub_distrib]
    have hpeu_bd : ∀ p ∈ Tpairs, ∀ e ∈ Elow, ∀ u ∈ ResSet N a b p.1 p.2 e,
        |(∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q =>
              Nat.Prime q ∧ q % (p.1 * p.2 * e) = u % (p.1 * p.2 * e)),
            kappa z U p.1 (na q) * kappa z U p.2 (nb q)) -
          (1 / ((p.1 * p.2 * e).totient : ℝ)) *
            ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime,
              kappa z U p.1 (na q) * kappa z U p.2 (nb q)| ≤
        32 * Cgrh * L * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 := by
      intro p hp e he u hu
      have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have he_d := (Finset.mem_filter.mp he).1
      have he_ω := (Finset.mem_filter.mp he).2
      have ht1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
      have ht'1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he_d
      have hcop_u : Nat.Coprime u (p.1 * p.2 * e) := (Finset.mem_filter.mp hu).2.1
      have hm_le_Q : ((p.1 * p.2 * e : ℕ) : ℝ) ≤ Q :=
        le_trans (hmod_le_Q920 p.1 hp1 p.2 hp2 e he_d (by omega)) hQ920_lt_Q.le
      exact typeI_peu_grh_bound hQ0 hL.Q_ge hx0 (by linarith) hL4 hL.L_le (by linarith [hL.logQ_ge]) hU1 hU2x hCgrh
        hp1 hp2 ht1 ht'1 he1 hm_le_Q hcop_u (hIoc_props a ha) (hIoc_props b hb) hAP
    -- Count of (p, e, u) tuples is ≤ Q^(9/20)
    have hcount_le : (∑ p ∈ Tpairs, ∑ e ∈ Elow, ((ResSet N a b p.1 p.2 e).card : ℝ)) ≤ Q ^ (9 / 20 : ℝ) := by
      have hTcard : (Tpairs.card : ℝ) ≤ x ^ (2 / 5 : ℝ) := by
        have hsub : Tpairs ⊆ Finset.Icc 1 ⌊U ^ 2⌋₊ ×ˢ Finset.Icc 1 ⌊U ^ 2⌋₊ := by
          intro p hp
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
          exact Finset.mem_product.mpr ⟨h1, h2⟩
        have hc : Tpairs.card ≤ ⌊U ^ 2⌋₊ * ⌊U ^ 2⌋₊ := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_product, Nat.card_Icc] at h1
          simpa only [Nat.add_sub_cancel] using h1
        have hfl : (⌊U ^ 2⌋₊ : ℝ) ≤ U ^ 2 := Nat.floor_le (by positivity)
        calc (Tpairs.card : ℝ) ≤ (⌊U ^ 2⌋₊ : ℝ) * (⌊U ^ 2⌋₊ : ℝ) := by exact_mod_cast hc
          _ ≤ U ^ 2 * U ^ 2 := mul_le_mul hfl hfl (Nat.cast_nonneg _) (by positivity)
          _ = x ^ (2 / 5 : ℝ) := hU4_eq
      have hElow_card : (Elow.card : ℝ) ≤ z ^ R₀ := by
        have hsub : Elow ⊆ Finset.Icc 1 ⌊z ^ R₀⌋₊ := by
          intro e he
          have he_d := (Finset.mem_filter.mp he).1
          have he_ω := (Finset.mem_filter.mp he).2
          have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he_d
          exact Finset.mem_Icc.mpr ⟨he1, Nat.le_floor (he_le_zpow e he_d R₀ he_ω)⟩
        have hc : Elow.card ≤ ⌊z ^ R₀⌋₊ := by
          have h1 := Finset.card_le_card hsub
          rw [Nat.card_Icc] at h1; simpa only [Nat.add_sub_cancel] using h1
        exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by positivity))
      have hnu_bd : ∀ p ∈ Tpairs, ∀ e ∈ Elow, ((ResSet N a b p.1 p.2 e).card : ℝ) ≤ (2 : ℝ) ^ R₀ := by
        intro p hp e he
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hcop_p := (Finset.mem_filter.mp hp).2
        have he_d := (Finset.mem_filter.mp he).1
        have he_ω := (Finset.mem_filter.mp he).2
        rw [hcard_Res p.1 hp1 p.2 hp2 hcop_p e he_d]
        have h1 : nuabMul N a b e ≤ 2 ^ e.primeFactors.card := nuabMul_le_two_pow hcop_ab
        have h2 : 2 ^ e.primeFactors.card ≤ 2 ^ R₀ := Nat.pow_le_pow_right (by norm_num) he_ω
        exact_mod_cast le_trans h1 h2
      have h2z : (2 * z) ^ R₀ ≤ (2 * z) ^ (R₀ + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ R₀)
      have hL10 : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ (by linarith)
      calc ∑ p ∈ Tpairs, ∑ e ∈ Elow, ((ResSet N a b p.1 p.2 e).card : ℝ)
          ≤ ∑ _p ∈ Tpairs, ∑ _e ∈ Elow, (2 : ℝ) ^ R₀ :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun e he => hnu_bd p hp e he
        _ = (Tpairs.card : ℝ) * ((Elow.card : ℝ) * (2 : ℝ) ^ R₀) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x ^ (2 / 5 : ℝ) * (z ^ R₀ * (2 : ℝ) ^ R₀) :=
            mul_le_mul hTcard
              (mul_le_mul_of_nonneg_right hElow_card (pow_nonneg (by norm_num) R₀))
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) R₀))
              (Real.rpow_nonneg hx0.le _)
        _ = x ^ (2 / 5 : ℝ) * (2 * z) ^ R₀ := by rw [mul_pow]; ring
        _ ≤ x ^ (2 / 5 : ℝ) * (2 * z) ^ (R₀ + 1) * L ^ 10 := by
            have h1 : x ^ (2 / 5 : ℝ) * (2 * z) ^ R₀ ≤ x ^ (2 / 5 : ℝ) * (2 * z) ^ (R₀ + 1) :=
              mul_le_mul_of_nonneg_left h2z (Real.rpow_nonneg hx0.le _)
            have h2 : x ^ (2 / 5 : ℝ) * (2 * z) ^ (R₀ + 1) ≤ x ^ (2 / 5 : ℝ) * (2 * z) ^ (R₀ + 1) * L ^ 10 :=
              le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hx0.le _) (pow_nonneg (by linarith) _)) hL10
            exact le_trans h1 h2
        _ ≤ Q ^ (9 / 20 : ℝ) := hQ920
    set Berr : ℝ := 32 * Cgrh * L * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2
    have hBerr0 : 0 ≤ Berr := by positivity
    have hsum_err : |∑ p ∈ Tpairs, ((∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) *
            ∑ u ∈ ResSet N a b p.1 p.2 e,
              ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q =>
                  Nat.Prime q ∧ q % (p.1 * p.2 * e) = u % (p.1 * p.2 * e)),
                kappa z U p.1 (na q) * kappa z U p.2 (nb q)) -
          (∑ e ∈ Elow, (ArithmeticFunction.moebius e : ℝ) *
            ∑ _u ∈ ResSet N a b p.1 p.2 e,
              (1 / ((p.1 * p.2 * e).totient : ℝ)) *
                ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime,
                  kappa z U p.1 (na q) * kappa z U p.2 (nb q)))| ≤
        (∑ p ∈ Tpairs, ∑ e ∈ Elow, ((ResSet N a b p.1 p.2 e).card : ℝ)) * Berr := by
      rw [Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e he => ?_)
      rw [← mul_sub, abs_mul]
      have hmu : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
        exact_mod_cast abs_moebius_int_le_one e
      rw [← Finset.sum_sub_distrib]
      have hu_sum : |∑ u ∈ ResSet N a b p.1 p.2 e,
            ((∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q =>
                  Nat.Prime q ∧ q % (p.1 * p.2 * e) = u % (p.1 * p.2 * e)),
                kappa z U p.1 (na q) * kappa z U p.2 (nb q)) -
             (1 / ((p.1 * p.2 * e).totient : ℝ)) *
               ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime,
                 kappa z U p.1 (na q) * kappa z U p.2 (nb q))| ≤
          ((ResSet N a b p.1 p.2 e).card : ℝ) * Berr := by
        calc _ ≤ ∑ u ∈ ResSet N a b p.1 p.2 e,
              |(∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q =>
                    Nat.Prime q ∧ q % (p.1 * p.2 * e) = u % (p.1 * p.2 * e)),
                  kappa z U p.1 (na q) * kappa z U p.2 (nb q)) -
               (1 / ((p.1 * p.2 * e).totient : ℝ)) *
                 ∑ q ∈ (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter Nat.Prime,
                   kappa z U p.1 (na q) * kappa z U p.2 (nb q)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ ResSet N a b p.1 p.2 e, Berr := Finset.sum_le_sum fun u hu => hpeu_bd p hp e he u hu
          _ = ((ResSet N a b p.1 p.2 e).card : ℝ) * Berr := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ 1 * (((ResSet N a b p.1 p.2 e).card : ℝ) * Berr) :=
            mul_le_mul hmu hu_sum (abs_nonneg _) zero_le_one
        _ = ((ResSet N a b p.1 p.2 e).card : ℝ) * Berr := one_mul _
    have hL1_3 : L ≤ L ^ 3 := by
      have hsq : 16 ≤ L ^ 2 := by nlinarith only [hL4]
      nlinarith only [hL4, hsq]
    have hLexp : L * L ^ (-A - 2) = L ^ (-A) / L := by
      rw [mul_comm, ← Real.rpow_add_one hL0.ne', div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL0]
      congr 1; ring
    have hdiv4 : L ^ (-A) / L ≤ L ^ (-A) / 4 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) (by norm_num) hL4
    calc _ ≤ (∑ p ∈ Tpairs, ∑ e ∈ Elow, ((ResSet N a b p.1 p.2 e).card : ℝ)) * Berr := hsum_err
      _ ≤ Q ^ (9 / 20 : ℝ) * Berr := mul_le_mul_of_nonneg_right hcount_le hBerr0
      _ = 32 * Cgrh * (Q ^ (9 / 20 : ℝ) * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 * L) := by
          dsimp only [Berr]; ring
      _ ≤ 32 * Cgrh * (Q ^ (9 / 20 : ℝ) * Real.sqrt (2 * Q) * (Real.log (8 * Q ^ 2)) ^ 2 * L ^ 3) := by gcongr
      _ ≤ 32 * Cgrh * (Q * L ^ (-A - 2)) := mul_le_mul_of_nonneg_left hGrhKill (by positivity)
      _ ≤ 32 * Cgrh * ((2 * ((Qset Q).card : ℝ) * L) * L ^ (-A - 2)) := by gcongr
      _ = 64 * Cgrh * ((Qset Q).card : ℝ) * (L * L ^ (-A - 2)) := by ring
      _ = 64 * Cgrh * ((Qset Q).card : ℝ) * (L ^ (-A) / L) := by rw [hLexp]
      _ ≤ 64 * Cgrh * ((Qset Q).card : ℝ) * (L ^ (-A) / 4) := by gcongr
      _ = 16 * Cgrh * ((Qset Q).card : ℝ) * L ^ (-A) := by ring
      _ ≤ 32 * Cgrh * ((Qset Q).card : ℝ) * L ^ (-A) := by
          have : 0 ≤ Cgrh * ((Qset Q).card : ℝ) * L ^ (-A) := by positivity
          linarith
  -- Step D: Replace Vtrunc by Vab, drop Coprime, replace Bp by EzM
  have ⟨hEz_nn, hEz_le, hBp_err⟩ := hBp x hxb_le
  have hKsum_close : ∀ q ∈ Qset Q,
      |Ksum q - (EzM z N.natAbs) ^ 2| ≤ (128 + 3 * Cb ^ 2) * L ^ (-A) := by
    intro q hq
    have hq_Ioc : q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ := (Finset.mem_filter.mp hq).1
    have ⟨hna1, hna_le, _⟩ := hIoc_props a ha q hq_Ioc
    have ⟨hnb1, hnb_le, _⟩ := hIoc_props b hb q hq_Ioc
    have hdrop : |Ksum q - Bp z U (na q) * Bp z U (nb q)| ≤ 128 * L ^ (-A) := by
      have hKeq : Ksum q = ∑ t ∈ Tset z U, ∑ t' ∈ Tset z U,
          if Nat.Coprime t t' then
            kappa z U t (na q) * kappa z U t' (nb q) / ((t.totient : ℝ) * (t'.totient : ℝ))
          else 0 := by
        dsimp only [Ksum]; rw [Finset.sum_filter, Finset.sum_product]
      rw [hKeq]
      have h1 := drop_coprime_kappa_sum hU1 (by linarith) hU2x h4Lz hna1 hna_le hnb1 hnb_le
      have h2 : L ^ 4 / z ≤ L ^ (-A) := by
        rw [div_le_iff₀ (by linarith)]
        have hmul : L ^ (-A) * L ^ (A + 10) = L ^ (10 : ℝ) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        have h4_10 : L ^ 4 ≤ L ^ (10 : ℝ) := by
          rw [show L ^ 4 = L ^ (4 : ℝ) by norm_cast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h3 : L ^ (-A) * L ^ (A + 10) ≤ L ^ (-A) * z :=
          mul_le_mul_of_nonneg_left hLAz (by positivity)
        linarith
      calc _ ≤ 128 * L ^ 4 / z := h1
        _ = 128 * (L ^ 4 / z) := by ring
        _ ≤ 128 * L ^ (-A) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hba := hBp_err (na q) hna1 hna_le
    have hbb := hBp_err (nb q) hnb1 hnb_le
    have hL10_le1 : L ^ (-(A + 10)) ≤ 1 := by
      calc L ^ (-(A + 10)) ≤ L ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero L
    have hL3_10 : L ^ 3 * L ^ (-(A + 10)) ≤ L ^ (-A) := by
      rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hL10_A : L ^ (-(A + 10)) ≤ L ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hbb_abs : |Bp z U (nb q)| ≤ Cb * L ^ 3 + Cb := by
      have h1 : |Bp z U (nb q)| - |EzM z N.natAbs| ≤ |Bp z U (nb q) - EzM z N.natAbs| := abs_sub_abs_le_abs_sub _ _
      rw [abs_of_nonneg hEz_nn] at h1
      have h2 : Cb * L ^ (-(A + 10)) ≤ Cb := by
        calc Cb * L ^ (-(A + 10)) ≤ Cb * 1 := mul_le_mul_of_nonneg_left hL10_le1 hCb.le
          _ = Cb := mul_one Cb
      linarith
    have hprod_err : |Bp z U (na q) * Bp z U (nb q) - (EzM z N.natAbs) ^ 2| ≤ 3 * Cb ^ 2 * L ^ (-A) := by
      have hrew : Bp z U (na q) * Bp z U (nb q) - (EzM z N.natAbs) ^ 2 =
          (Bp z U (na q) - EzM z N.natAbs) * Bp z U (nb q) +
          EzM z N.natAbs * (Bp z U (nb q) - EzM z N.natAbs) := by ring
      rw [hrew]
      have ht1 : |(Bp z U (na q) - EzM z N.natAbs) * Bp z U (nb q)| ≤ 2 * Cb ^ 2 * L ^ (-A) := by
        rw [abs_mul]
        calc _ ≤ (Cb * L ^ (-(A + 10))) * (Cb * L ^ 3 + Cb) :=
              mul_le_mul hba hbb_abs (abs_nonneg _) (by positivity)
          _ = Cb ^ 2 * (L ^ 3 * L ^ (-(A + 10))) + Cb ^ 2 * L ^ (-(A + 10)) := by ring
          _ ≤ Cb ^ 2 * L ^ (-A) + Cb ^ 2 * L ^ (-A) := add_le_add (mul_le_mul_of_nonneg_left hL3_10 (by positivity))
                (mul_le_mul_of_nonneg_left hL10_A (by positivity))
          _ = 2 * Cb ^ 2 * L ^ (-A) := by ring
      have ht2 : |EzM z N.natAbs * (Bp z U (nb q) - EzM z N.natAbs)| ≤ Cb ^ 2 * L ^ (-A) := by
        rw [abs_mul, abs_of_nonneg hEz_nn]
        calc _ ≤ (Cb * L ^ 3) * (Cb * L ^ (-(A + 10))) :=
              mul_le_mul hEz_le hbb (abs_nonneg _) (by positivity)
          _ = Cb ^ 2 * (L ^ 3 * L ^ (-(A + 10))) := by ring
          _ ≤ Cb ^ 2 * L ^ (-A) := mul_le_mul_of_nonneg_left hL3_10 (by positivity)
      exact le_trans (abs_add_le _ _) (by linarith)
    calc |Ksum q - (EzM z N.natAbs) ^ 2|
        = |(Ksum q - Bp z U (na q) * Bp z U (nb q)) +
            (Bp z U (na q) * Bp z U (nb q) - (EzM z N.natAbs) ^ 2)| := by ring_nf
      _ ≤ |Ksum q - Bp z U (na q) * Bp z U (nb q)| +
            |Bp z U (na q) * Bp z U (nb q) - (EzM z N.natAbs) ^ 2| := abs_add_le _ _
      _ ≤ 128 * L ^ (-A) + 3 * Cb ^ 2 * L ^ (-A) := by linarith
      _ = (128 + 3 * Cb ^ 2) * L ^ (-A) := by ring
  have hKsum_abs : ∀ q ∈ Qset Q, |Ksum q| ≤ (4 * Cb ^ 2 + 128) * L ^ 6 := by
    intro q hq
    have h1 := hKsum_close q hq
    have hLA1 : L ^ (-A) ≤ 1 := by
      calc L ^ (-A) ≤ L ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero L
    have hL6 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ (by linarith)
    have hEz2 : (EzM z N.natAbs) ^ 2 ≤ Cb ^ 2 * L ^ 6 := by
      have := pow_le_pow_left₀ hEz_nn hEz_le 2
      linarith [show (Cb * L ^ 3) ^ 2 = Cb ^ 2 * L ^ 6 by ring]
    have htri : |Ksum q| - |(EzM z N.natAbs) ^ 2| ≤ |Ksum q - (EzM z N.natAbs) ^ 2| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_of_nonneg (sq_nonneg (EzM z N.natAbs))] at htri
    have h2 : (128 + 3 * Cb ^ 2) * L ^ (-A) ≤ (128 + 3 * Cb ^ 2) * L ^ 6 :=
      mul_le_mul_of_nonneg_left (le_trans hLA1 hL6) (by positivity)
    linarith
  have hVab_abs : |Vab z N a b| ≤ 1 := by
    unfold Vab
    rw [Finset.abs_prod]
    calc ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, |1 - (nuab N a b p : ℝ) / ((p : ℝ) - 1)|
        ≤ ∏ _p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hle := nuab_le_pred hcop_ab hNe hpr
          have hden : 0 < (p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
            linarith
          have hq0 : 0 ≤ (nuab N a b p : ℝ) / ((p : ℝ) - 1) := by positivity
          have hq1 : (nuab N a b p : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
            rw [div_le_one hden]
            have : (nuab N a b p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hle
            rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one] at this; exact this
          rw [abs_of_nonneg (by linarith)]; linarith
      _ = 1 := by simp
  have hVtrunc_err : |Vtrunc - Vab z N a b| * |∑ q ∈ Qset Q, Ksum q| ≤
      2 * (4 * Cb ^ 2 + 128) * ((Qset Q).card : ℝ) * L ^ (-A) := by
    have hbt2 := (brun_tail_nuab hz2 hNe hcop_ab Cm (hMert z hz2) R₀).2
    rw [abs_sub_comm] at hbt2
    have hexp_le : Real.exp (8 * Real.log (Real.log z) + 8 * Cm) ≤ Real.exp (8 * Cm) * L ^ 8 := by
      rw [Real.exp_add, show 8 * Real.log (Real.log z) = Real.log ((Real.log z) ^ 8) by
        rw [Real.log_pow]; ring, Real.exp_log (by rw [Real.log_exp]; positivity)]
      have hlogz : Real.log z ≤ L := by
        rw [Real.log_exp]; calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hζ1.le
          _ = L := Real.rpow_one L
      have hlogz0 : 0 ≤ Real.log z := by rw [Real.log_exp]; positivity
      nlinarith [pow_le_pow_left₀ hlogz0 hlogz 8, Real.exp_pos (8 * Cm)]
    have hVerr : |Vtrunc - Vab z N a b| ≤ 2 * Real.exp (8 * Cm) * L ^ 8 * (1 / 4 : ℝ) ^ (R₀ + 1) := by
      have h1 : 2 * Real.exp (8 * Real.log (Real.log z) + 8 * Cm) * (1 / 4 : ℝ) ^ (R₀ + 1) ≤
          2 * (Real.exp (8 * Cm) * L ^ 8) * (1 / 4 : ℝ) ^ (R₀ + 1) := by gcongr
      calc |Vtrunc - Vab z N a b| ≤ _ := hbt2
        _ ≤ _ := h1
        _ = 2 * Real.exp (8 * Cm) * L ^ 8 * (1 / 4 : ℝ) ^ (R₀ + 1) := by ring
    have hSK : |∑ q ∈ Qset Q, Ksum q| ≤ ((Qset Q).card : ℝ) * ((4 * Cb ^ 2 + 128) * L ^ 6) := by
      calc |∑ q ∈ Qset Q, Ksum q|
          ≤ ∑ q ∈ Qset Q, |Ksum q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ Qset Q, ((4 * Cb ^ 2 + 128) * L ^ 6) := Finset.sum_le_sum hKsum_abs
        _ = ((Qset Q).card : ℝ) * ((4 * Cb ^ 2 + 128) * L ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hL14_15 : L ^ 14 ≤ L ^ 15 := by nlinarith [pow_nonneg hL0.le 14]
    calc |Vtrunc - Vab z N a b| * |∑ q ∈ Qset Q, Ksum q|
        ≤ (2 * Real.exp (8 * Cm) * L ^ 8 * (1 / 4 : ℝ) ^ (R₀ + 1)) *
            (((Qset Q).card : ℝ) * ((4 * Cb ^ 2 + 128) * L ^ 6)) :=
          mul_le_mul hVerr hSK (abs_nonneg _) (by positivity)
      _ = 2 * (4 * Cb ^ 2 + 128) * ((Qset Q).card : ℝ) *
            (Real.exp (8 * Cm) * L ^ 14 * (1 / 4 : ℝ) ^ (R₀ + 1)) := by ring
      _ ≤ 2 * (4 * Cb ^ 2 + 128) * ((Qset Q).card : ℝ) *
            (Real.exp (8 * Cm) * L ^ 15 * (1 / 4 : ℝ) ^ (R₀ + 1)) := by gcongr
      _ ≤ 2 * (4 * Cb ^ 2 + 128) * ((Qset Q).card : ℝ) * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hBrunKill (by positivity)
  have hStepD_err : |S_main - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b| ≤
      (2 * (4 * Cb ^ 2 + 128) + (128 + 3 * Cb ^ 2)) * ((Qset Q).card : ℝ) * L ^ (-A) := by
    have hrew : S_main - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b =
        (Vtrunc - Vab z N a b) * (∑ q ∈ Qset Q, Ksum q) +
        Vab z N a b * (∑ q ∈ Qset Q, (Ksum q - (EzM z N.natAbs) ^ 2)) := by
      dsimp only [S_main]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hrew]
    have ht2 : |Vab z N a b * (∑ q ∈ Qset Q, (Ksum q - (EzM z N.natAbs) ^ 2))| ≤
        (128 + 3 * Cb ^ 2) * ((Qset Q).card : ℝ) * L ^ (-A) := by
      rw [abs_mul]
      have hsum_bd : |∑ q ∈ Qset Q, (Ksum q - (EzM z N.natAbs) ^ 2)| ≤
          ((Qset Q).card : ℝ) * ((128 + 3 * Cb ^ 2) * L ^ (-A)) := by
        calc _ ≤ ∑ q ∈ Qset Q, |Ksum q - (EzM z N.natAbs) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ Qset Q, ((128 + 3 * Cb ^ 2) * L ^ (-A)) := Finset.sum_le_sum hKsum_close
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc |Vab z N a b| * |∑ q ∈ Qset Q, (Ksum q - (EzM z N.natAbs) ^ 2)|
          ≤ 1 * (((Qset Q).card : ℝ) * ((128 + 3 * Cb ^ 2) * L ^ (-A))) :=
            mul_le_mul hVab_abs hsum_bd (abs_nonneg _) zero_le_one
        _ = (128 + 3 * Cb ^ 2) * ((Qset Q).card : ℝ) * L ^ (-A) := by ring
    calc _ ≤ |(Vtrunc - Vab z N a b) * (∑ q ∈ Qset Q, Ksum q)| +
            |Vab z N a b * (∑ q ∈ Qset Q, (Ksum q - (EzM z N.natAbs) ^ 2))| := abs_add_le _ _
      _ = |Vtrunc - Vab z N a b| * |∑ q ∈ Qset Q, Ksum q| +
            |Vab z N a b * (∑ q ∈ Qset Q, (Ksum q - (EzM z N.natAbs) ^ 2))| := by rw [abs_mul]
      _ ≤ 2 * (4 * Cb ^ 2 + 128) * ((Qset Q).card : ℝ) * L ^ (-A) +
            (128 + 3 * Cb ^ 2) * ((Qset Q).card : ℝ) * L ^ (-A) := add_le_add hVtrunc_err ht2
      _ = (2 * (4 * Cb ^ 2 + 128) + (128 + 3 * Cb ^ 2)) * ((Qset Q).card : ℝ) * L ^ (-A) := by ring
  -- Combine Steps B, C, D
  change |S_actual - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b| ≤
    Ctot * ((Qset Q).card : ℝ) * L ^ (-A)
  have hsplit : S_actual - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b =
      (S_actual - S_trunc) + (S_trunc - S_main) +
      (S_main - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b) := by ring
  rw [hsplit]
  have htri : |(S_actual - S_trunc) + (S_trunc - S_main) +
        (S_main - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b)| ≤
      |S_actual - S_trunc| + |S_trunc - S_main| +
      |S_main - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b| := by
    calc _ ≤ |(S_actual - S_trunc) + (S_trunc - S_main)| +
            |S_main - ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_add_le (S_actual - S_trunc) (S_trunc - S_main)]
  have hnn : 0 ≤ ((Qset Q).card : ℝ) * L ^ (-A) := by positivity
  dsimp only [Ctot]
  linarith

end KcShiftSec10