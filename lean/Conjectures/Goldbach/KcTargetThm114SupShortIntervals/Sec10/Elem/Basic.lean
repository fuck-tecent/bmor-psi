import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Block (d), KTd: elementary facts about the singular series `S(N)` and `S_a(N)`.

The positivity of the twin-prime constant is adapted from `twinConstant_pos` in
Conjectures.Goldbach.BlueRoughFifthExplicitMass (goldbach-proofs, Apache-2.0). -/

namespace KcThm114

open Finset

/-- The factor of the twin-prime constant. -/
noncomputable def twinFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The twin-prime constant `C₂`, as it occurs in `Sing`. -/
noncomputable def twinConst : ℝ := ∏' p : ℕ, twinFactor p

lemma twinFactor_pos (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
    have hp4 : 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hp4
    linarith
  · norm_num

lemma twinFactor_log_summable : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
  let a : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hs : Summable (fun p : ℕ => 4 / (p : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
  have ha : Summable a := by
    refine Summable.of_norm_bounded hs fun p => ?_
    dsimp [a]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
      rw [abs_of_nonneg (by positivity)]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpp : (0 : ℝ) < p := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith)
        (show 0 ≤ 3 * (p : ℝ) - 2 by linarith)]
    · simpa using (show 0 ≤ 4 / (p : ℝ) ^ 2 by positivity)
  refine (Real.summable_log_one_add_of_summable ha.neg).congr (fun p => ?_)
  simp only [twinFactor, a]
  split_ifs <;> simp [sub_eq_add_neg]

lemma twinConst_pos : 0 < twinConst := by
  rw [twinConst, ← Real.rexp_tsum_eq_tprod twinFactor_pos twinFactor_log_summable]
  exact Real.exp_pos _

lemma prodFactor_one_le (s : Finset ℕ) :
    1 ≤ ∏ p ∈ s, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  apply Finset.one_le_prod₀
  intro p _
  split_ifs with hp
  · have h2 : (2 : ℝ) < p := by exact_mod_cast hp
    rw [le_div_iff₀ (by linarith)]
    linarith
  · exact le_rfl

/-- `S(N) ≥ 2 C₂ > 0`. -/
lemma two_twinConst_le_Sing (N : ℕ) : 2 * twinConst ≤ Sing N := by
  have h := prodFactor_one_le N.primeFactors
  have hc := twinConst_pos
  have : Sing N = 2 * twinConst *
      ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    simp only [Sing, twinConst, twinFactor]
  rw [this]
  nlinarith

lemma Sing_pos (N : ℕ) : 0 < Sing N :=
  lt_of_lt_of_le (by linarith [twinConst_pos]) (two_twinConst_le_Sing N)

/-- `∏_{p ∣ a} (p-1)/(p-2) ≥ 1` when all prime factors of `a` exceed `2`. -/
lemma prod_a_one_le (a : ℕ) (ha : ∀ p ∈ a.primeFactors, 2 < p) :
    1 ≤ ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  apply Finset.one_le_prod₀
  intro p hp
  have h2 : (2 : ℝ) < p := by exact_mod_cast ha p hp
  rw [le_div_iff₀ (by linarith)]
  linarith

end KcThm114
