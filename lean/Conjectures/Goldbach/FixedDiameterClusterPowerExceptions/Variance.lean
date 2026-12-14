import Mathlib

/-! Finite variance transfer and removal of weights for exceptional sets. -/
namespace FixedCluster

open Finset

/-- Bound the second moment of the centered sum by separating equal indices.
The diagonal is allowed an extra factor equal to the size of the index set. -/
theorem centered_second_moment (S E : Finset ℕ) (ν : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hν : |(∑ n ∈ S, ν n) - S.card| ≤ ε * S.card)
    (hF : ∀ N ∈ E, |(∑ n ∈ S, ν n * F N n) - S.card| ≤ ε * S.card)
    (hFF : ∀ N ∈ E, ∀ M ∈ E, N ≠ M →
      |(∑ n ∈ S, ν n * F N n * F M n) - S.card| ≤ ε * S.card)
    (hdiag : ∀ N ∈ E, (∑ n ∈ S, ν n * (F N n)^2) ≤ ε * E.card * S.card) :
    (∑ n ∈ S, ν n * (∑ N ∈ E, (F N n - 1))^2) ≤
      5 * ε * (E.card : ℝ)^2 * S.card := by
  have hpair (N : ℕ) (hN : N ∈ E) (M : ℕ) (hM : M ∈ E) :
      (∑ n ∈ S, ν n * (F N n - 1) * (F M n - 1)) ≤
        4 * ε * S.card + if N = M then ε * E.card * S.card else 0 := by
    have hraw : (∑ n ∈ S, ν n * F N n * F M n) ≤
        S.card + ε * S.card + if N = M then ε * E.card * S.card else 0 := by
      by_cases e : N = M
      · rw [ite_eq_left e, ← e]
        simp_rw [mul_assoc (ν _), ← sq]
        exact (hdiag N hN).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right e]
        linarith only [(abs_le.mp (hFF N hN M hM e)).2]
    calc
      _ = (∑ n ∈ S, ν n * F N n * F M n) - (∑ n ∈ S, ν n * F N n) -
          (∑ n ∈ S, ν n * F M n) + ∑ n ∈ S, ν n := by
            rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        linarith only [hraw, (abs_le.mp hν).2, (abs_le.mp (hF N hN)).1,
          (abs_le.mp (hF M hM)).1]
  calc
    _ = ∑ n ∈ S, ∑ N ∈ E, ∑ M ∈ E, ν n * (F N n - 1) * (F M n - 1) := by
      refine sum_congr rfl fun n _ => ?_
      rw [sq, sum_mul_sum, mul_sum]
      simp_rw [mul_sum, mul_assoc]
    _ = ∑ N ∈ E, ∑ M ∈ E, ∑ n ∈ S, ν n * (F N n - 1) * (F M n - 1) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ N ∈ E, ∑ M ∈ E,
          (4 * ε * S.card + if N = M then ε * E.card * S.card else 0) :=
      sum_le_sum fun N hN => sum_le_sum (hpair N hN)
    _ = _ := by
      have hrow (N : ℕ) (hN : N ∈ E) :
          (∑ M ∈ E, (4 * ε * S.card + if N = M then ε * E.card * S.card else 0)) =
            5 * ε * E.card * S.card := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ite_eq_left hN]
        ring
      rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
      ring

/-- First and second moment estimates persist against an arbitrary smaller
nonnegative weight. No regularity or independence is required of that weight. -/
theorem weighted_variance (S E : Finset ℕ) (ν g : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (he : ε ≤ δ^2/1000)
    (hg : ∀ n ∈ S, 0 ≤ g n ∧ g n ≤ ν n)
    (hν : |(∑ n ∈ S, ν n) - S.card| ≤ ε * S.card)
    (hF : ∀ N ∈ E, |(∑ n ∈ S, ν n * F N n) - S.card| ≤ ε * S.card)
    (hFF : ∀ N ∈ E, ∀ M ∈ E, N ≠ M →
      |(∑ n ∈ S, ν n * F N n * F M n) - S.card| ≤ ε * S.card)
    (hdiag : ∀ N ∈ E, (∑ n ∈ S, ν n * (F N n)^2) ≤ ε * E.card * S.card) :
    |(∑ N ∈ E, ∑ n ∈ S, g n * F N n) - E.card * (∑ n ∈ S, g n)| ≤ δ * E.card * S.card := by
  let Y (n : ℕ) := ∑ N ∈ E, (F N n - 1)
  have hν0 : ∀ n ∈ S, 0 ≤ ν n := fun n hn => (hg n hn).1.trans (hg n hn).2
  have hν2 : (∑ n ∈ S, ν n) ≤ 2 * S.card := by
    have hε1 : ε ≤ 1 := by
      have hδ2 : δ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hδ.le hδ1 2
      linarith only [he, hδ2]
    linarith only [(abs_le.mp hν).2, mul_le_mul_of_nonneg_right hε1
      (Nat.cast_nonneg (α := ℝ) S.card)]
  have hvar : (∑ n ∈ S, ν n * (Y n)^2) ≤ 5 * ε * (E.card : ℝ)^2 * S.card :=
    centered_second_moment S E ν F hε hν hF hFF hdiag
  have hsum : (∑ N ∈ E, ∑ n ∈ S, g n * F N n) - E.card * (∑ n ∈ S, g n) =
      ∑ n ∈ S, g n * Y n := by
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [Y, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    ring
  rw [hsum, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  calc
    _ ≤ (∑ n ∈ S, ν n) * ∑ n ∈ S, ν n * (Y n)^2 := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul S hν0
        (fun n hn => mul_nonneg (hν0 n hn) (sq_nonneg _)) ?_
      intro n hn
      rw [mul_pow, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hg n hn).1 (hg n hn).2 2) (sq_nonneg _)
    _ ≤ 2 * S.card * (5 * ε * (E.card : ℝ)^2 * S.card) :=
      mul_le_mul hν2 hvar (sum_nonneg fun n hn => mul_nonneg (hν0 n hn) (sq_nonneg _))
        (by positivity)
    _ = 10 * ε * ((E.card : ℝ) * S.card)^2 := by ring
    _ ≤ δ^2 * ((E.card : ℝ) * S.card)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [he, sq_nonneg δ]) (sq_nonneg _)
    _ = _ := by ring

/-- Convert weighted mass on the selected pairs into a lower bound on their
number, using a second moment over all pairs. -/
theorem deweight_count (S E : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (w : ℕ → ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hmass : A ≤ ∑ N ∈ E, ∑ n ∈ S.filter (P N), w N n)
    (hsq : (∑ N ∈ E, ∑ n ∈ S, (w N n)^2) ≤ B) :
    A^2 ≤ ((∑ N ∈ E, (S.filter (P N)).card : ℕ) : ℝ) * B := by
  have hrow (N : ℕ) :
      (∑ n ∈ S.filter (P N), w N n)^2 ≤
        ((S.filter (P N)).card : ℝ) * ∑ n ∈ S, (w N n)^2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg _) (by positivity)
  calc
    _ ≤ (∑ N ∈ E, ∑ n ∈ S.filter (P N), w N n)^2 := pow_le_pow_left₀ hA hmass 2
    _ ≤ (∑ N ∈ E, ((S.filter (P N)).card : ℝ)) * ∑ N ∈ E, ∑ n ∈ S, (w N n)^2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun N _ => Nat.cast_nonneg _)
        (fun N _ => sum_nonneg fun n _ => sq_nonneg _) (fun N _ => hrow N)
    _ ≤ _ := by
      rw [Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left hsq (sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Natural-number normalization of the preceding counting estimate. -/
theorem deweight_count_nat (S E : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (w : ℕ → ℕ → ℝ) {c : ℝ} {M : ℕ} (hc : 0 < c)
    (hmass : c * E.card * S.card ≤ ∑ N ∈ E, ∑ n ∈ S.filter (P N), w N n)
    (hsq : ∀ N ∈ E, (∑ n ∈ S, (w N n)^2) ≤ c^2 * M * S.card) :
    E.card * S.card ≤ (∑ N ∈ E, (S.filter (P N)).card) * M := by
  by_cases h : E.card * S.card = 0
  · rw [h]
    exact Nat.zero_le _
  have hsq' : (∑ N ∈ E, ∑ n ∈ S, (w N n)^2) ≤
      (E.card : ℝ) * (c^2 * M * S.card) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hsq
  have hp : 0 < (E.card : ℝ) * S.card := by exact_mod_cast Nat.pos_of_ne_zero h
  have hmul : 0 < c^2 * ((E.card : ℝ) * S.card) := mul_pos (by positivity) hp
  suffices (E.card : ℝ) * S.card ≤
      ((∑ N ∈ E, (S.filter (P N)).card : ℕ) : ℝ) * M by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hmul
  calc
    _ = (c * E.card * S.card)^2 := by ring
    _ ≤ _ := deweight_count S E P w (by positivity) hmass hsq'
    _ = _ := by ring

end FixedCluster
