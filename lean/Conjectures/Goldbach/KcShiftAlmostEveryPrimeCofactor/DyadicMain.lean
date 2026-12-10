import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.TypeII
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.TypeI
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.AvgConst

/-!
# Dyadic cofactor prime count (Theorem 1.9 Consequently)

Assembles Lemmas 10.1 (`lemma_10_1`), 10.2 (`lemma_10_2_i`, `lemma_10_2_ii`, `lemma_10_2_iii`),
and 10.3 (`lemma_10_3`) following Section 10.6 of Karalis–Cleveland v4.
-/

open scoped BigOperators
open Finset Filter KcShiftP71 KcShiftP71.TypeI KcShiftSec10

set_option maxHeartbeats 1200000 in
theorem KcShiftSec10.kcShiftCofactorCountDyadic_thm : (let dq := fun (k : ℕ) (B : ℝ) (Q : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, 2 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ 4 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let dset := fun (k : ℕ) (B : ℝ) (Q : ℝ) => @Finset.filter ℕ (dq k B Q) (Classical.decPred (dq k B Q)) (Finset.range (Nat.ceil (4 ^ k * (Real.log Q) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 6)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let cntq := fun (k : ℕ) (B : ℝ) (Q : ℝ) (N : ℤ) (q : ℕ) => @Finset.filter ℕ (fun a : ℕ => ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = (a : ℤ) * (q : ℤ) + N) (Classical.decPred _) (dset k B Q); ∀ k : ℕ, 7 ≤ k → ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ N : ℤ, N ≠ 0 → Even N → ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 3 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∃ E : Finset ℕ, (∀ q ∈ E, Nat.Prime q ∧ Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q) ∧ ((E.card : ℝ) ≤ C * (((Finset.range (Nat.floor Q + 1)).filter Nat.Prime).card : ℝ) * (Real.log (Real.log Q)) ^ (-A)) ∧ ∀ q : ℕ, Nat.Prime q → Q < (q : ℝ) → (q : ℝ) ≤ 2 * Q → q ∉ E → |(((cntq k B Q N q).card : ℝ)) - S N * ((dset k B Q).card : ℝ) / Real.log Q| ≤ C * (Real.log (Real.log Q)) ^ (-A) * ((dset k B Q).card : ℝ) / Real.log Q) := by
  classical
  dsimp only
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hγk : (1 / 8 : ℝ) < ((k : ℝ) - 6) / 4 - 0 := by
    have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine ⟨B1Dyadic k 0 (1 / 8 : ℝ), by linarith [B1Dyadic_ge_36 k 0 (1 / 8 : ℝ)],
    fun B hB N hN hNe A hA => ?_⟩
  have hB36 : 36 ≤ B := le_trans (B1Dyadic_ge_36 k 0 (1 / 8 : ℝ)) hB
  have hB2 : 2 ≤ B := by linarith
  have hS_pos : 0 < Ser N := Ser_pos N
  obtain ⟨C1, hC1, Q1, _, h10_1⟩ := lemma_10_1 hk hB hN
  obtain ⟨C2i, hC2i, Q2i, _, h10_2i⟩ :=
    lemma_10_2_i hk le_rfl (by norm_num : (0 : ℝ) < 1 / 8) hγk hB hN hNe (A := 1) one_pos
  obtain ⟨C2ii, hC2ii, Q2ii, _, h10_2ii⟩ :=
    lemma_10_2_ii hk le_rfl (by norm_num : (0 : ℝ) < 1 / 8) hγk hB hN hNe (A := 1) one_pos
  obtain ⟨C2iii, hC2iii, Q2iii, _, h10_2iii⟩ :=
    lemma_10_2_iii hk le_rfl (by norm_num : (0 : ℝ) < 1 / 8) hγk hB hN
  obtain ⟨C3, hC3, Q3, _, h10_3⟩ :=
    lemma_10_3 hk le_rfl (by norm_num : (0 : ℝ) < 1 / 8) hγk hB hN hNe
  have ev_setup := eventually_largeQProps hk le_rfl (by norm_num : (0 : ℝ) < 1 / 8) hγk hB hN
  set Mc : ℝ := (7 : ℝ) ^ k * B + 4 * (k : ℝ) + 4
  set Cstar : ℝ := 6 * (2 : ℝ) ^ k * (4 * (7 : ℝ) ^ k * B) ^ k * C1
  set Cvar : ℝ := 1 + C2ii + C3 + 2 * Ser N * (C2i + C3)
  have hCstar0 : 0 < Cstar := by positivity
  have hCvar0 : 0 < Cvar := by positivity
  -- Eventual dominance inequalities for large Q
  have ev_dom : ∀ᶠ Q : ℝ in atTop,
      max (max (max Q1 Q2i) (max Q2ii Q2iii)) (max Q3 100) ≤ Q ∧
      C2iii * (Real.log (xQ k B Q)) ^ 6 / ((KcShiftSec10.dset k B Q).card : ℝ) ≤
        (Real.log (xQ k B Q)) ^ (-1 / 3 : ℝ) ∧
      Cstar * (Real.log (xQ k B Q)) ^ (-1 / 8 : ℝ) * (Real.log (Real.log (xQ k B Q))) ^ k +
        Real.sqrt Cvar * (Real.log (xQ k B Q)) ^ (-1 / 6 : ℝ) ≤
        (Real.log (Real.log Q)) ^ (-2 * A) ∧
      Mc * Real.log (Real.log Q) ≤ (1 / 2 : ℝ) * Real.log Q ∧
      2 * (Ser N + 1) * Mc * (Real.log (Real.log Q) / Real.log Q) ≤
        (Real.log (Real.log Q)) ^ (-A) := by
    have ht_L : Tendsto (fun Q : ℝ => Real.log (xQ k B Q)) atTop atTop :=
      tendsto_atTop_mono' atTop (ev_setup.mono fun Q hL => hL.L_ge) Real.tendsto_log_atTop
    have e1 : ∀ᶠ Q : ℝ in atTop,
        max (max (max Q1 Q2i) (max Q2ii Q2iii)) (max Q3 100) ≤ Q := eventually_ge_atTop _
    have e2 : ∀ᶠ Q : ℝ in atTop,
        C2iii * (Real.log (xQ k B Q)) ^ 6 / ((KcShiftSec10.dset k B Q).card : ℝ) ≤
          (Real.log (xQ k B Q)) ^ (-1 / 3 : ℝ) := by
      -- |dset| ≥ (1/(4*7^k*B)^k) * a0 / (log L)^k, and a0 ≥ (log Q)^36 ≥ (L/2)^36
      have ho := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
        (show (0 : ℝ) < 1 / (C2iii * (4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36 + 1) by positivity)
      filter_upwards [ev_setup, ht_L.eventually ho] with Q hL hho
      set L := Real.log (xQ k B Q)
      have hL4 : 4 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
      have hL0 : 0 < L := by linarith
      have hLQ0 : 0 < Real.log Q := by linarith [hL.logQ_ge]
      have hll0 : 0 < Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
      have ha0_ge : (L / 2) ^ (36 : ℝ) ≤ a0 k B Q := by
        unfold a0
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h7k : (36 : ℝ) ≤ ((7 : ℝ) ^ k - 1) * B / 6 := by
          have : (7 : ℝ) ^ 7 ≤ (7 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
          have h77 : (7 : ℝ) ^ 7 = 823543 := by norm_num
          nlinarith only [this, h77, hB36]
        have hLQ_ge : L / 2 ≤ Real.log Q := by linarith [hL.L_le]
        have h1 : (L / 2) ^ (36 : ℝ) ≤ (Real.log Q) ^ (36 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hLQ_ge (by norm_num)
        have h2 : (Real.log Q) ^ (36 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hL.logQ_ge]) h7k
        nlinarith only [h1, h2, h2k, show 0 < (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) by positivity]
      have hD_lo : (1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) * L ^ (36 : ℝ) / (Real.log L) ^ k ≤
          ((KcShiftSec10.dset k B Q).card : ℝ) := by
        have h1 := hL.dset_lo
        have hdiv : (L / 2) ^ (36 : ℝ) = L ^ (36 : ℝ) / (2 : ℝ) ^ 36 := by
          rw [Real.div_rpow hL0.le (by norm_num)]; norm_cast
        have h2 : (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * (L ^ (36 : ℝ) / (2 : ℝ) ^ 36) / (Real.log L) ^ k ≤
            (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log L) ^ k := by
          rw [← hdiv]; gcongr
        have heq : (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * (L ^ (36 : ℝ) / (2 : ℝ) ^ 36) / (Real.log L) ^ k =
            (1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) * L ^ (36 : ℝ) / (Real.log L) ^ k := by ring
        linarith
      have hD_pos : 0 < ((KcShiftSec10.dset k B Q).card : ℝ) := by
        have : 0 < (1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) * L ^ (36 : ℝ) / (Real.log L) ^ k := by positivity
        linarith
      change ‖(Real.log L) ^ (k : ℝ)‖ ≤
        (1 / (C2iii * (4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36 + 1)) * ‖L ^ (1 : ℝ)‖ at hho
      simp only [Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_one,
        abs_of_nonneg (pow_nonneg hll0.le k), abs_of_nonneg hL0.le] at hho
      have hKpos : 0 < C2iii * (4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36 + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hho hKpos.le
      have hsimp : (C2iii * (4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36 + 1) *
          (1 / (C2iii * (4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36 + 1) * L) = L := by
        field_simp [hKpos.ne']
      have hCll : C2iii * (4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36 * (Real.log L) ^ k ≤ L := by
        have h0 : 0 ≤ (Real.log L) ^ k := by positivity
        nlinarith only [hmul, hsimp, h0]
      rw [div_le_iff₀ hD_pos]
      have hLexp : L ^ (-1 / 3 : ℝ) * L ^ (36 : ℝ) = L ^ (35 + 2 / 3 : ℝ) := by
        rw [← Real.rpow_add hL0]; congr 1; norm_num
      have hL7 : L ^ 6 * L ≤ L ^ (35 + 2 / 3 : ℝ) := by
        rw [show L ^ 6 * L = L ^ (7 : ℝ) by rw [show L ^ 6 = L ^ (6 : ℝ) by norm_cast, ← Real.rpow_add_one hL0.ne']; norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc C2iii * L ^ 6
          = (C2iii * (4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36 * (Real.log L) ^ k) * L ^ 6 *
              (1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) / (Real.log L) ^ k := by
            have hne1 : ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36) ≠ 0 := by positivity
            have hne2 : (Real.log L) ^ k ≠ 0 := by positivity
            field_simp [hne1, hne2]
        _ ≤ L * L ^ 6 * (1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) / (Real.log L) ^ k := by gcongr
        _ = (L ^ 6 * L) * (1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) / (Real.log L) ^ k := by ring
        _ ≤ L ^ (35 + 2 / 3 : ℝ) * (1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) / (Real.log L) ^ k := by gcongr
        _ = L ^ (-1 / 3 : ℝ) * ((1 / ((4 * (7 : ℝ) ^ k * B) ^ k * (2 : ℝ) ^ 36)) * L ^ (36 : ℝ) / (Real.log L) ^ k) := by
            rw [← hLexp]; ring
        _ ≤ L ^ (-1 / 3 : ℝ) * ((KcShiftSec10.dset k B Q).card : ℝ) :=
            mul_le_mul_of_nonneg_left hD_lo (by positivity)
    have e3 : ∀ᶠ Q : ℝ in atTop,
        Cstar * (Real.log (xQ k B Q)) ^ (-1 / 8 : ℝ) * (Real.log (Real.log (xQ k B Q))) ^ k +
          Real.sqrt Cvar * (Real.log (xQ k B Q)) ^ (-1 / 6 : ℝ) ≤
          (Real.log (Real.log Q)) ^ (-2 * A) := by
      have ho := (isLittleO_log_rpow_rpow_atTop ((k : ℝ) + 2 * A) (by norm_num : (0 : ℝ) < 1 / 8)).bound
        (show (0 : ℝ) < 1 / (Cstar + Real.sqrt Cvar + 1) by positivity)
      filter_upwards [ev_setup, ht_L.eventually ho,
        (Real.tendsto_log_atTop.comp ht_L).eventually (eventually_ge_atTop (1 : ℝ))] with Q hL hho hll1
      dsimp only [Function.comp_apply] at hll1
      set L := Real.log (xQ k B Q)
      have hL4 : 4 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
      have hL0 : 0 < L := by linarith
      have hll0 : 0 < Real.log L := by linarith
      have hllQ0 : 0 < Real.log (Real.log Q) := by linarith [hL.loglogQ_ge]
      have hll_ge : Real.log (Real.log Q) ≤ Real.log L := Real.log_le_log (by linarith [hL.logQ_ge]) hL.L_ge
      change ‖(Real.log L) ^ ((k : ℝ) + 2 * A)‖ ≤
        (1 / (Cstar + Real.sqrt Cvar + 1)) * ‖L ^ (1 / 8 : ℝ)‖ at hho
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hll0.le _),
        abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hho
      have hKpos : 0 < Cstar + Real.sqrt Cvar + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hho hKpos.le
      have hsimp : (Cstar + Real.sqrt Cvar + 1) * (1 / (Cstar + Real.sqrt Cvar + 1) * L ^ (1 / 8 : ℝ)) =
          L ^ (1 / 8 : ℝ) := by field_simp [hKpos.ne']
      have hbd : (Cstar + Real.sqrt Cvar) * (Real.log L) ^ ((k : ℝ) + 2 * A) ≤ L ^ (1 / 8 : ℝ) := by
        have h0 : 0 ≤ (Real.log L) ^ ((k : ℝ) + 2 * A) := by positivity
        nlinarith only [hmul, hsimp, h0]
      have hL16 : L ^ (-1 / 6 : ℝ) ≤ L ^ (-1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hllk : (1 : ℝ) ≤ (Real.log L) ^ k := one_le_pow₀ hll1
      have hsum_le : Cstar * L ^ (-1 / 8 : ℝ) * (Real.log L) ^ k + Real.sqrt Cvar * L ^ (-1 / 6 : ℝ) ≤
          (Cstar + Real.sqrt Cvar) * (Real.log L) ^ k * L ^ (-1 / 8 : ℝ) := by
        have h2 : Real.sqrt Cvar * L ^ (-1 / 6 : ℝ) ≤ Real.sqrt Cvar * (Real.log L) ^ k * L ^ (-1 / 8 : ℝ) := by
          calc Real.sqrt Cvar * L ^ (-1 / 6 : ℝ)
              ≤ Real.sqrt Cvar * L ^ (-1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hL16 (Real.sqrt_nonneg _)
            _ ≤ Real.sqrt Cvar * L ^ (-1 / 8 : ℝ) * (Real.log L) ^ k :=
                le_mul_of_one_le_right (by positivity) hllk
            _ = Real.sqrt Cvar * (Real.log L) ^ k * L ^ (-1 / 8 : ℝ) := by ring
        linarith
      have hll_split : (Real.log L) ^ k * (Real.log L) ^ (2 * A) = (Real.log L) ^ ((k : ℝ) + 2 * A) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hll0]
      have h1 : (Cstar + Real.sqrt Cvar) * (Real.log L) ^ k * L ^ (-1 / 8 : ℝ) ≤ (Real.log L) ^ (-2 * A) := by
        rw [show (-2 * A : ℝ) = -(2 * A) by ring, Real.rpow_neg hll0.le, ← one_div,
          show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.rpow_neg hL0.le, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hll0 _), one_mul]
        rw [mul_assoc, hll_split]; exact hbd
      have h2 : (Real.log L) ^ (-2 * A) ≤ (Real.log (Real.log Q)) ^ (-2 * A) :=
        Real.rpow_le_rpow_of_nonpos hllQ0 hll_ge (by linarith)
      exact le_trans hsum_le (le_trans h1 h2)
    have e4 : ∀ᶠ Q : ℝ in atTop,
        Mc * Real.log (Real.log Q) ≤ (1 / 2 : ℝ) * Real.log Q ∧
        2 * (Ser N + 1) * Mc * (Real.log (Real.log Q) / Real.log Q) ≤
          (Real.log (Real.log Q)) ^ (-A) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 1) one_pos).bound
        (show (0 : ℝ) < 1 / (2 * (Ser N + 1) * Mc + 2 * Mc + 1) by positivity)
      filter_upwards [ev_setup, Real.tendsto_log_atTop.eventually ho] with Q hL hho
      have hLQ0 : 0 < Real.log Q := by linarith [hL.logQ_ge]
      have hllQ0 : 0 < Real.log (Real.log Q) := by linarith [hL.loglogQ_ge]
      have hllQ1 : 1 ≤ Real.log (Real.log Q) := by linarith [hL.loglogQ_ge]
      simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (Real.rpow_nonneg hllQ0.le _),
        abs_of_nonneg hLQ0.le] at hho
      have hKpos : 0 < 2 * (Ser N + 1) * Mc + 2 * Mc + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hho hKpos.le
      have hsimp : (2 * (Ser N + 1) * Mc + 2 * Mc + 1) *
          (1 / (2 * (Ser N + 1) * Mc + 2 * Mc + 1) * Real.log Q) = Real.log Q := by
        rw [← mul_assoc, mul_one_div_cancel hKpos.ne', one_mul]
      have hbd : (2 * (Ser N + 1) * Mc + 2 * Mc) * (Real.log (Real.log Q)) ^ (A + 1) ≤ Real.log Q := by
        have h0 : 0 ≤ (Real.log (Real.log Q)) ^ (A + 1) := by positivity
        nlinarith only [hmul, hsimp, h0]
      constructor
      · have h1 : Real.log (Real.log Q) ≤ (Real.log (Real.log Q)) ^ (A + 1) := by
          calc Real.log (Real.log Q) = (Real.log (Real.log Q)) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hllQ1 (by linarith)
        have h0 : 0 ≤ 2 * (Ser N + 1) * Mc * (Real.log (Real.log Q)) ^ (A + 1) := by positivity
        nlinarith only [hbd, h1, h0, show 0 < Mc by positivity]
      · rw [Real.rpow_neg hllQ0.le, ← one_div, mul_div_assoc', div_le_div_iff₀ hLQ0 (Real.rpow_pos_of_pos hllQ0 _)]
        have hpow : Real.log (Real.log Q) * (Real.log (Real.log Q)) ^ A = (Real.log (Real.log Q)) ^ (A + 1) := by
          rw [mul_comm, ← Real.rpow_add_one hllQ0.ne']
        have h0 : 0 ≤ 2 * Mc * (Real.log (Real.log Q)) ^ (A + 1) := by positivity
        calc 2 * (Ser N + 1) * Mc * Real.log (Real.log Q) * (Real.log (Real.log Q)) ^ A
            = 2 * (Ser N + 1) * Mc * (Real.log (Real.log Q) * (Real.log (Real.log Q)) ^ A) := by ring
          _ = 2 * (Ser N + 1) * Mc * (Real.log (Real.log Q)) ^ (A + 1) := by rw [hpow]
          _ ≤ Real.log Q := by linarith
          _ = 1 * Real.log Q := (one_mul _).symm
    filter_upwards [e1, e2, e3, e4] with Q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1, h4.2⟩
  obtain ⟨Q_fin, hQ_fin⟩ := eventually_atTop.mp (ev_setup.and ev_dom)
  refine ⟨4, by norm_num, max 100 Q_fin, by linarith [le_max_left (100 : ℝ) Q_fin], fun Q hQ => ?_⟩
  have ⟨hL, ⟨hQ_all, hdiag_bd, hL1_kill, hMc_half, hMc_kill⟩⟩ :=
    hQ_fin Q (le_trans (le_max_right _ _) hQ)
  have hQ1 : Q1 ≤ Q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hQ_all
  have hQ2i : Q2i ≤ Q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hQ_all
  have hQ2ii : Q2ii ≤ Q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hQ_all
  have hQ2iii : Q2iii ≤ Q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hQ_all
  have hQ3 : Q3 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ_all
  set x := xQ k B Q
  set L := Real.log x
  set z := Real.exp (L ^ zetaPar k 0 (1 / 8 : ℝ))
  set U := x ^ (1 / 10 : ℝ)
  set D := KcShiftSec10.dset k B Q
  have hQ0 : 0 < Q := by linarith [hL.Q_ge]
  have hLQ0 : 0 < Real.log Q := by linarith [hL.logQ_ge]
  have hL4 : 4 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
  have hL0 : 0 < L := by linarith
  have hllQ0 : 0 < Real.log (Real.log Q) := by linarith [hL.loglogQ_ge]
  have hQset_pos : 0 < ((Qset Q).card : ℝ) := by
    have : 0 < (1 / 2 : ℝ) * Q / Real.log Q := by positivity
    linarith [hL.Qset_lo]
  have hD_pos : 0 < (D.card : ℝ) := by
    have ha0_pos : 0 < a0 k B Q := by unfold a0; positivity
    have hll_pos : 0 < Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
    have : 0 < (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log L) ^ k := by positivity
    linarith [hL.dset_lo]
  let Kstar : ℕ → ℝ := fun q => (1 / (D.card : ℝ)) * ∑ a ∈ D, varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N))
  let Kphi : ℕ → ℝ := fun q => (1 / (D.card : ℝ)) * ∑ a ∈ D, Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))
  -- Step 1: L^1 bound on |Kstar - Kphi| from lemma_10_1
  have hL1_II : (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kstar q - Kphi q| ≤
      Cstar * L ^ (-1 / 8 : ℝ) * (Real.log L) ^ k := by
    have h1 := h10_1 Q hQ1
    have hrewrite : (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kstar q - Kphi q| =
        (1 / (((Qset Q).card : ℝ) * (D.card : ℝ))) *
          ∑ q ∈ Qset Q, |∑ a ∈ D, (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| := by
      have hterm : ∀ q, |Kstar q - Kphi q| =
          (1 / (D.card : ℝ)) * |∑ a ∈ D, (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
            Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))| := fun q => by
        dsimp only [Kstar, Kphi]
        rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hrewrite]
    have hQset_loL : (1 / 2 : ℝ) * Q / L ≤ ((Qset Q).card : ℝ) :=
      le_trans (div_le_div_of_nonneg_left (by positivity) hLQ0 hL.L_ge) hL.Qset_lo
    have hdenom_lo : (1 / (2 * (4 * (7 : ℝ) ^ k * B) ^ k)) * (a0 k B Q * Q) / (L * (Real.log L) ^ k) ≤
        ((Qset Q).card : ℝ) * (D.card : ℝ) := by
      have hmul := mul_le_mul hQset_loL hL.dset_lo (by
        have ha0_pos : 0 < a0 k B Q := by unfold a0; positivity
        have hll_pos : 0 < Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
        positivity) hQset_pos.le
      calc (1 / (2 * (4 * (7 : ℝ) ^ k * B) ^ k)) * (a0 k B Q * Q) / (L * (Real.log L) ^ k)
          = ((1 / 2 : ℝ) * Q / L) * ((1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log L) ^ k) := by ring
        _ ≤ ((Qset Q).card : ℝ) * (D.card : ℝ) := hmul
    have hfrac_le : x / (((Qset Q).card : ℝ) * (D.card : ℝ)) ≤
        6 * (2 : ℝ) ^ k * (4 * (7 : ℝ) ^ k * B) ^ k * L * (Real.log L) ^ k := by
      rw [div_le_iff₀ (by positivity)]
      have hll_pos : 0 < Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
      calc x = 3 * (2 : ℝ) ^ k * a0 k B Q * Q := rfl
        _ = (6 * (2 : ℝ) ^ k * (4 * (7 : ℝ) ^ k * B) ^ k * L * (Real.log L) ^ k) *
              ((1 / (2 * (4 * (7 : ℝ) ^ k * B) ^ k)) * (a0 k B Q * Q) / (L * (Real.log L) ^ k)) := by
            have hne1 : (4 * (7 : ℝ) ^ k * B) ^ k ≠ 0 := by positivity
            have hne2 : (Real.log L) ^ k ≠ 0 := by positivity
            field_simp [hne1, hne2, hL0.ne']; ring
        _ ≤ (6 * (2 : ℝ) ^ k * (4 * (7 : ℝ) ^ k * B) ^ k * L * (Real.log L) ^ k) *
              (((Qset Q).card : ℝ) * (D.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hdenom_lo (by positivity)
    have hLexp : L * L ^ (-(1 : ℝ) - 1 / 8) = L ^ (-1 / 8 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hL0.ne']; congr 1; ring
    calc (1 / (((Qset Q).card : ℝ) * (D.card : ℝ))) *
            ∑ q ∈ Qset Q, |∑ a ∈ D, (varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) -
              Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)))|
        ≤ (1 / (((Qset Q).card : ℝ) * (D.card : ℝ))) * (C1 * x * L ^ (-(1 : ℝ) - 1 / 8)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C1 * (x / (((Qset Q).card : ℝ) * (D.card : ℝ))) * L ^ (-(1 : ℝ) - 1 / 8) := by ring
      _ ≤ C1 * (6 * (2 : ℝ) ^ k * (4 * (7 : ℝ) ^ k * B) ^ k * L * (Real.log L) ^ k) *
            L ^ (-(1 : ℝ) - 1 / 8) := by gcongr
      _ = Cstar * (L * L ^ (-(1 : ℝ) - 1 / 8)) * (Real.log L) ^ k := by dsimp only [Cstar]; ring
      _ = Cstar * L ^ (-1 / 8 : ℝ) * (Real.log L) ^ k := by rw [hLexp]
  -- Step 2: L^2 variance of Kphi around Ser N from lemmas 10.2(i),(ii),(iii) and 10.3
  have hL2_var : (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, (Kphi q - Ser N) ^ 2 ≤
      Cvar * L ^ (-1 / 3 : ℝ) := by
    have h2i := h10_2i Q hQ2i
    have h2ii := h10_2ii Q hQ2ii
    have h2iii := h10_2iii Q hQ2iii
    have ⟨h3_1, h3_2⟩ := h10_3 Q hQ3
    have hL1_13 : L ^ (-(1 : ℝ)) ≤ L ^ (-1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    -- Mean of Kphi
    have hmean_err : |(1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) - Ser N| ≤
        (C2i + C3) * L ^ (-1 / 3 : ℝ) := by
      have hswap : (1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) -
          (1 / (D.card : ℝ)) * (∑ a ∈ D, Sa N a) =
          (1 / (D.card : ℝ)) * ∑ a ∈ D, (1 / ((Qset Q).card : ℝ)) *
            ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a) := by
        dsimp only [Kphi]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h1 : ∀ a ∈ D, (1 / ((Qset Q).card : ℝ)) *
            ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a) =
            (1 / ((Qset Q).card : ℝ)) *
              (∑ q ∈ Qset Q, Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) - Sa N a := fun a _ => by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
          field_simp [hQset_pos.ne']
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, mul_sub]
        congr 1; simp_rw [← Finset.mul_sum]; ring
      have hpart1 : |(1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) -
          (1 / (D.card : ℝ)) * (∑ a ∈ D, Sa N a)| ≤ C2i * L ^ (-1 / 3 : ℝ) := by
        rw [hswap, abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ (1 / (D.card : ℝ)) * ∑ a ∈ D, |(1 / ((Qset Q).card : ℝ)) *
                ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (D.card : ℝ)) * ∑ _a ∈ D, (C2i * L ^ (-(1 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine Finset.sum_le_sum fun a ha => ?_
              rw [abs_mul, abs_of_pos (by positivity)]
              have h1 := h2i a ha
              calc (1 / ((Qset Q).card : ℝ)) * |∑ q ∈ Qset Q, _|
                  ≤ (1 / ((Qset Q).card : ℝ)) * (C2i * ((Qset Q).card : ℝ) * L ^ (-(1 : ℝ))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = C2i * L ^ (-(1 : ℝ)) := by field_simp [hQset_pos.ne']
          _ = C2i * L ^ (-(1 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hD_pos.ne']
          _ ≤ C2i * L ^ (-1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hL1_13 hC2i.le
      calc |(1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) - Ser N|
          = |((1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) -
              (1 / (D.card : ℝ)) * (∑ a ∈ D, Sa N a)) +
              ((1 / (D.card : ℝ)) * (∑ a ∈ D, Sa N a) - Ser N)| := by ring_nf
        _ ≤ |(1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) -
              (1 / (D.card : ℝ)) * (∑ a ∈ D, Sa N a)| +
            |(1 / (D.card : ℝ)) * (∑ a ∈ D, Sa N a) - Ser N| := abs_add_le _ _
        _ ≤ C2i * L ^ (-1 / 3 : ℝ) + C3 * L ^ (-1 / 3 : ℝ) := by linarith
        _ = (C2i + C3) * L ^ (-1 / 3 : ℝ) := by ring
    -- Second moment of Kphi
    have hsq_err : (1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, (Kphi q) ^ 2) - (Ser N) ^ 2 ≤
        (1 + C2ii + C3) * L ^ (-1 / 3 : ℝ) := by
      have hsplit : (1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, (Kphi q) ^ 2) =
          (1 / (D.card : ℝ) ^ 2) * ∑ a ∈ D,
            ((1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2) +
          (1 / (D.card : ℝ) ^ 2) * ∑ a ∈ D, ∑ b ∈ D,
            if a ≠ b then
              (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q,
                Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N))
            else 0 := by
        have hq_sq : ∀ q, (Kphi q) ^ 2 =
            (1 / (D.card : ℝ) ^ 2) *
              ((∑ a ∈ D, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2) +
               ∑ a ∈ D, ∑ b ∈ D,
                if a ≠ b then
                  Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                  Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N))
                else 0) := fun q => by
          dsimp only [Kphi]
          rw [mul_pow, one_div_pow, sq (∑ a ∈ D, _), Finset.sum_mul_sum]
          congr 1
          have hdiag : ∀ a ∈ D, ∑ b ∈ D,
              Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
              Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N)) =
              (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2 +
              ∑ b ∈ D, if a ≠ b then
                Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N))
              else 0 := fun a ha => by
            rw [← Finset.add_sum_erase D _ ha]
            congr 1
            · ring
            · rw [← Finset.sum_filter, show D.filter (fun b => a ≠ b) = D.erase a by
                ext b; simp only [Finset.mem_filter, Finset.mem_erase]; tauto]
          rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
        simp_rw [hq_sq, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
        congr 1
        · rw [Finset.sum_comm]
          ring
        · rw [Finset.sum_comm]
          have hsw : ∀ a ∈ D, ∑ q ∈ Qset Q, ∑ b ∈ D,
              (if a ≠ b then Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N)) else 0) =
              ∑ b ∈ D, if a ≠ b then ∑ q ∈ Qset Q,
                Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N)) else 0 := fun a _ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
          rw [Finset.sum_congr rfl hsw]
          have hmul : ∀ a ∈ D, ∑ b ∈ D,
              (if a ≠ b then (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q,
                Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N)) else 0) =
              (1 / ((Qset Q).card : ℝ)) * ∑ b ∈ D, if a ≠ b then ∑ q ∈ Qset Q,
                Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N)) else 0 := fun a _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]; ring
      have hdiag : (1 / (D.card : ℝ) ^ 2) * ∑ a ∈ D,
            ((1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2) ≤
          L ^ (-1 / 3 : ℝ) := by
        calc _ ≤ (1 / (D.card : ℝ) ^ 2) * ∑ _a ∈ D, (C2iii * L ^ 6) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine Finset.sum_le_sum fun a ha => ?_
              calc (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, _
                  ≤ (1 / ((Qset Q).card : ℝ)) * (C2iii * ((Qset Q).card : ℝ) * L ^ 6) :=
                    mul_le_mul_of_nonneg_left (h2iii a ha) (by positivity)
                _ = C2iii * L ^ 6 := by field_simp [hQset_pos.ne']
          _ = C2iii * L ^ 6 / (D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hD_pos.ne']
          _ ≤ L ^ (-1 / 3 : ℝ) := hdiag_bd
      have hoff : |(1 / (D.card : ℝ) ^ 2) * (∑ a ∈ D, ∑ b ∈ D,
            if a ≠ b then
              (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q,
                Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N))
            else 0) -
          (1 / (D.card : ℝ) ^ 2) * (∑ a ∈ D, ∑ b ∈ D,
            if a ≠ b then (EzM z N.natAbs) ^ 2 * Vab z N a b else 0)| ≤
          C2ii * L ^ (-1 / 3 : ℝ) := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← Finset.sum_sub_distrib]
        calc _ ≤ (1 / (D.card : ℝ) ^ 2) * ∑ a ∈ D, ∑ b ∈ D,
              |(if a ≠ b then
                  (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q,
                    Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                    Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N))
                else 0) -
               (if a ≠ b then (EzM z N.natAbs) ^ 2 * Vab z N a b else 0)| := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
              rw [← Finset.sum_sub_distrib]
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (1 / (D.card : ℝ) ^ 2) * ∑ _a ∈ D, ∑ _b ∈ D, (C2ii * L ^ (-(1 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
              by_cases hab : a ≠ b
              · rw [if_pos hab, if_pos hab]
                have hrew : (1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q,
                      Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                      Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N))) -
                    (EzM z N.natAbs) ^ 2 * Vab z N a b =
                    (1 / ((Qset Q).card : ℝ)) * ((∑ q ∈ Qset Q,
                      Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) *
                      Phi z U U (Int.toNat ((b : ℤ) * (q : ℤ) + N))) -
                    ((Qset Q).card : ℝ) * (EzM z N.natAbs) ^ 2 * Vab z N a b) := by
                  field_simp [hQset_pos.ne']
                rw [hrew, abs_mul, abs_of_pos (by positivity)]
                calc _ ≤ (1 / ((Qset Q).card : ℝ)) * (C2ii * ((Qset Q).card : ℝ) * L ^ (-(1 : ℝ))) :=
                      mul_le_mul_of_nonneg_left (h2ii a ha b hb hab) (by positivity)
                  _ = C2ii * L ^ (-(1 : ℝ)) := by field_simp [hQset_pos.ne']
              · rw [if_neg hab, if_neg hab, sub_self, abs_zero]; positivity
          _ = C2ii * L ^ (-(1 : ℝ)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hD_pos.ne']
          _ ≤ C2ii * L ^ (-1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hL1_13 hC2ii.le
      rw [hsplit]
      have h1 := (abs_le.mp hoff).2
      have h2 := (abs_le.mp h3_2).2
      linarith
    have hvar_id : (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, (Kphi q - Ser N) ^ 2 =
        ((1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, (Kphi q) ^ 2) - (Ser N) ^ 2) -
        2 * Ser N * ((1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) - Ser N) := by
      have h1 : ∀ q, (Kphi q - Ser N) ^ 2 = (Kphi q) ^ 2 - 2 * Ser N * Kphi q + (Ser N) ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      field_simp [hQset_pos.ne']; ring
    rw [hvar_id]
    have hmean_lo := (abs_le.mp hmean_err).1
    have hcross : -(2 * Ser N * ((1 / ((Qset Q).card : ℝ)) * (∑ q ∈ Qset Q, Kphi q) - Ser N)) ≤
        2 * Ser N * ((C2i + C3) * L ^ (-1 / 3 : ℝ)) := by
      nlinarith only [hmean_lo, hS_pos]
    dsimp only [Cvar]
    linarith
  -- Step 3: Cauchy-Schwarz -> L^1 bound on |Kphi - Ser N|, combine with L^1 bound on |Kstar - Kphi|
  have hL1_phi : (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kphi q - Ser N| ≤
      Real.sqrt Cvar * L ^ (-1 / 6 : ℝ) := by
    have hcs : (∑ q ∈ Qset Q, |Kphi q - Ser N|) ^ 2 ≤
        ((Qset Q).card : ℝ) * ∑ q ∈ Qset Q, |Kphi q - Ser N| ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Qset Q) (fun _ => (1 : ℝ)) (fun q => |Kphi q - Ser N|)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h1
    have hsq_eq : ∑ q ∈ Qset Q, |Kphi q - Ser N| ^ 2 = ∑ q ∈ Qset Q, (Kphi q - Ser N) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => sq_abs _
    rw [hsq_eq] at hcs
    have hsq_le : ((1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kphi q - Ser N|) ^ 2 ≤
        (Real.sqrt Cvar * L ^ (-1 / 6 : ℝ)) ^ 2 := by
      have hrhs : (Real.sqrt Cvar * L ^ (-1 / 6 : ℝ)) ^ 2 = Cvar * L ^ (-1 / 3 : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hCvar0.le, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        norm_num
      rw [hrhs, mul_pow, one_div_pow]
      calc (1 / ((Qset Q).card : ℝ) ^ 2) * (∑ q ∈ Qset Q, |Kphi q - Ser N|) ^ 2
          ≤ (1 / ((Qset Q).card : ℝ) ^ 2) * (((Qset Q).card : ℝ) * ∑ q ∈ Qset Q, (Kphi q - Ser N) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, (Kphi q - Ser N) ^ 2 := by
            field_simp [hQset_pos.ne']
        _ ≤ Cvar * L ^ (-1 / 3 : ℝ) := hL2_var
    have hnn1 : 0 ≤ (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kphi q - Ser N| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hnn2 : 0 ≤ Real.sqrt Cvar * L ^ (-1 / 6 : ℝ) := by positivity
    nlinarith only [hsq_le, hnn1, hnn2]
  have hL1_tot : (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kstar q - Ser N| ≤
      (Real.log (Real.log Q)) ^ (-2 * A) := by
    have htri : ∑ q ∈ Qset Q, |Kstar q - Ser N| ≤
        (∑ q ∈ Qset Q, |Kstar q - Kphi q|) + (∑ q ∈ Qset Q, |Kphi q - Ser N|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      calc |Kstar q - Ser N| = |(Kstar q - Kphi q) + (Kphi q - Ser N)| := by ring_nf
        _ ≤ |Kstar q - Kphi q| + |Kphi q - Ser N| := abs_add_le _ _
    calc (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kstar q - Ser N|
        ≤ (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kstar q - Kphi q| +
          (1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kphi q - Ser N| := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ Cstar * L ^ (-1 / 8 : ℝ) * (Real.log L) ^ k + Real.sqrt Cvar * L ^ (-1 / 6 : ℝ) := by linarith
      _ ≤ (Real.log (Real.log Q)) ^ (-2 * A) := hL1_kill
  -- Step 4: Exceptional set E by Markov's inequality
  set E := (Qset Q).filter (fun q => (Real.log (Real.log Q)) ^ (-A) < |Kstar q - Ser N|)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro q hq
    exact (mem_Qset_iff hQ0.le).mp (Finset.mem_filter.mp hq).1
  · -- |E| ≤ 4 * π(Q) * (log log Q)^(-A)
    have hmarkov : (E.card : ℝ) * (Real.log (Real.log Q)) ^ (-A) ≤
        ((Qset Q).card : ℝ) * (Real.log (Real.log Q)) ^ (-2 * A) := by
      have h1 : (E.card : ℝ) * (Real.log (Real.log Q)) ^ (-A) ≤ ∑ q ∈ E, |Kstar q - Ser N| := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
      have h2 : ∑ q ∈ E, |Kstar q - Ser N| ≤ ∑ q ∈ Qset Q, |Kstar q - Ser N| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
      have h3 : ∑ q ∈ Qset Q, |Kstar q - Ser N| ≤ ((Qset Q).card : ℝ) * (Real.log (Real.log Q)) ^ (-2 * A) := by
        have hmul := mul_le_mul_of_nonneg_left hL1_tot hQset_pos.le
        have hsimp : ((Qset Q).card : ℝ) * ((1 / ((Qset Q).card : ℝ)) * ∑ q ∈ Qset Q, |Kstar q - Ser N|) =
            ∑ q ∈ Qset Q, |Kstar q - Ser N| := by field_simp [hQset_pos.ne']
        linarith
      exact le_trans h1 (le_trans h2 h3)
    have hE_le_Qset : (E.card : ℝ) ≤ ((Qset Q).card : ℝ) * (Real.log (Real.log Q)) ^ (-A) := by
      have hpos : 0 < (Real.log (Real.log Q)) ^ (-A) := Real.rpow_pos_of_pos hllQ0 _
      have hsplit : (Real.log (Real.log Q)) ^ (-2 * A) =
          (Real.log (Real.log Q)) ^ (-A) * (Real.log (Real.log Q)) ^ (-A) := by
        rw [← Real.rpow_add hllQ0]; congr 1; ring
      rw [hsplit] at hmarkov
      have : (E.card : ℝ) * (Real.log (Real.log Q)) ^ (-A) ≤
          (((Qset Q).card : ℝ) * (Real.log (Real.log Q)) ^ (-A)) * (Real.log (Real.log Q)) ^ (-A) := by
        linarith
      exact le_of_mul_le_mul_right this hpos
    have hQset_le_pi : ((Qset Q).card : ℝ) ≤ 4 * (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ) := by
      have h1 : 2 * Q / Real.log Q = 4 * ((1 / 2 : ℝ) * Q / Real.log Q) := by ring
      linarith [hL.Qset_hi, hL.piQ_lo, h1]
    calc (E.card : ℝ) ≤ ((Qset Q).card : ℝ) * (Real.log (Real.log Q)) ^ (-A) := hE_le_Qset
      _ ≤ (4 * (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ)) *
            (Real.log (Real.log Q)) ^ (-A) :=
          mul_le_mul_of_nonneg_right hQset_le_pi (by positivity)
      _ = 4 * (((Finset.range (⌊Q⌋₊ + 1)).filter Nat.Prime).card : ℝ) *
            (Real.log (Real.log Q)) ^ (-A) := by ring
  · -- Good q ∈ Qset Q \ E: convert weighted prime sum Kstar q to unweighted cntq count
    intro q hpr hq1 hq2 hqE
    have hq_mem : q ∈ Qset Q := (mem_Qset_iff hQ0.le).mpr ⟨hpr, hq1, hq2⟩
    have hK_good : |Kstar q - Ser N| ≤ (Real.log (Real.log Q)) ^ (-A) := by
      by_contra hlt
      exact hqE (Finset.mem_filter.mpr ⟨hq_mem, lt_of_not_ge hlt⟩)
    set cnt := @Finset.filter ℕ (fun a : ℕ => ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = (a : ℤ) * (q : ℤ) + N)
      (Classical.decPred _) D
    -- Identify ∑_{a ∈ D} varpi(toNat(a*q+N)) = ∑_{a ∈ cnt} log(a*q+N)
    have hKstar_eq : (D.card : ℝ) * Kstar q =
        ∑ a ∈ cnt, Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)) := by
      have h1 : (D.card : ℝ) * Kstar q = ∑ a ∈ D, varpi (Int.toNat ((a : ℤ) * (q : ℤ) + N)) := by
        dsimp only [Kstar]; field_simp [hD_pos.ne']
      rw [h1]; dsimp only [cnt]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hlo := hL.aqN_lo a ha q hq_mem
      have hposR : (1 : ℝ) ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have hx1 : (1 : ℝ) ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith [hL.x_ge]) (by norm_num)
        linarith
      have hposZ : (1 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by exact_mod_cast hposR
      have htoNat : ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N :=
        Int.toNat_of_nonneg (by omega)
      have hcast : ((Int.toNat ((a : ℤ) * (q : ℤ) + N) : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        exact_mod_cast htoNat
      have hiff : Nat.Prime (Int.toNat ((a : ℤ) * (q : ℤ) + N)) ↔
          ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) = (a : ℤ) * (q : ℤ) + N := by
        constructor
        · intro hp; exact ⟨Int.toNat ((a : ℤ) * (q : ℤ) + N), hp, htoNat⟩
        · rintro ⟨p, hp, hpeq⟩
          have : Int.toNat ((a : ℤ) * (q : ℤ) + N) = p := by omega
          rwa [this]
      unfold varpi
      by_cases hp : Nat.Prime (Int.toNat ((a : ℤ) * (q : ℤ) + N))
      · rw [if_pos hp, if_pos (hiff.mp hp), hcast]
      · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
    -- Bootstrap bound on |cnt|
    have hcnt_le : (cnt.card : ℝ) ≤ 2 * (Ser N + 1) * (D.card : ℝ) / Real.log Q := by
      have hlog_ge : ∀ a ∈ cnt, (1 / 2 : ℝ) * Real.log Q ≤ Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)) := by
        intro a ha
        have hcl := (abs_le.mp (hL.log_aqN_close a (Finset.mem_filter.mp ha).1 q hq_mem)).1
        linarith
      have hsum_lo : (cnt.card : ℝ) * ((1 / 2 : ℝ) * Real.log Q) ≤ (D.card : ℝ) * Kstar q := by
        rw [hKstar_eq, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hlog_ge
      have hK_le : Kstar q ≤ Ser N + 1 := by
        have h1 := (abs_le.mp hK_good).2
        have hll1 : (Real.log (Real.log Q)) ^ (-A) ≤ 1 := by
          calc _ ≤ (Real.log (Real.log Q)) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hL.loglogQ_ge]) (by linarith)
            _ = 1 := Real.rpow_zero _
        linarith
      rw [le_div_iff₀ hLQ0]
      nlinarith only [hsum_lo, hK_le, hD_pos, hLQ0]
    -- Compare |cnt| * log Q with (D.card) * Kstar q
    have hdiff_log : |(cnt.card : ℝ) * Real.log Q - (D.card : ℝ) * Kstar q| ≤
        (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) := by
      rw [hKstar_eq, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      calc |∑ a ∈ cnt, (Real.log Q - Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ)))|
          ≤ ∑ a ∈ cnt, |Real.log Q - Real.log ((a : ℝ) * (q : ℝ) + (N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ cnt, (Mc * Real.log (Real.log Q)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [abs_sub_comm]
            exact hL.log_aqN_close a (Finset.mem_filter.mp ha).1 q hq_mem
        _ = (cnt.card : ℝ) * (Mc * Real.log (Real.log Q)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (Ser N + 1) * (D.card : ℝ) / Real.log Q) * (Mc * Real.log (Real.log Q)) :=
            mul_le_mul_of_nonneg_right hcnt_le (by positivity)
        _ = (2 * (Ser N + 1) * Mc * (Real.log (Real.log Q) / Real.log Q)) * (D.card : ℝ) := by ring
        _ ≤ (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) :=
            mul_le_mul_of_nonneg_right hMc_kill hD_pos.le
    -- Divide by log Q and combine with |Kstar q - Ser N| ≤ (log log Q)^(-A)
    have hpart1 : |(cnt.card : ℝ) - Kstar q * (D.card : ℝ) / Real.log Q| ≤
        (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q := by
      have hrew : (cnt.card : ℝ) - Kstar q * (D.card : ℝ) / Real.log Q =
          ((cnt.card : ℝ) * Real.log Q - (D.card : ℝ) * Kstar q) / Real.log Q := by
        field_simp [hLQ0.ne']
      rw [hrew, abs_div, abs_of_pos hLQ0]
      exact div_le_div_of_nonneg_right hdiff_log hLQ0.le
    have hpart2 : |Kstar q * (D.card : ℝ) / Real.log Q - Ser N * (D.card : ℝ) / Real.log Q| ≤
        (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q := by
      have hrew : Kstar q * (D.card : ℝ) / Real.log Q - Ser N * (D.card : ℝ) / Real.log Q =
          (Kstar q - Ser N) * ((D.card : ℝ) / Real.log Q) := by ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < (D.card : ℝ) / Real.log Q)]
      calc |Kstar q - Ser N| * ((D.card : ℝ) / Real.log Q)
          ≤ (Real.log (Real.log Q)) ^ (-A) * ((D.card : ℝ) / Real.log Q) :=
            mul_le_mul_of_nonneg_right hK_good (by positivity)
        _ = (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q := by ring
    change |(cnt.card : ℝ) - Ser N * (D.card : ℝ) / Real.log Q| ≤
      4 * (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q
    have hnn : 0 ≤ (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q := by positivity
    calc |(cnt.card : ℝ) - Ser N * (D.card : ℝ) / Real.log Q|
        = |((cnt.card : ℝ) - Kstar q * (D.card : ℝ) / Real.log Q) +
            (Kstar q * (D.card : ℝ) / Real.log Q - Ser N * (D.card : ℝ) / Real.log Q)| := by ring_nf
      _ ≤ |(cnt.card : ℝ) - Kstar q * (D.card : ℝ) / Real.log Q| +
          |Kstar q * (D.card : ℝ) / Real.log Q - Ser N * (D.card : ℝ) / Real.log Q| := abs_add_le _ _
      _ ≤ (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q +
          (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q := add_le_add hpart1 hpart2
      _ = 2 * ((Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q) := by ring
      _ ≤ 4 * ((Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q) := by linarith
      _ = 4 * (Real.log (Real.log Q)) ^ (-A) * (D.card : ℝ) / Real.log Q := by ring
