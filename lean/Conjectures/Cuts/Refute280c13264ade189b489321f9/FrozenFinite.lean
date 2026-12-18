import Mathlib
import Conjectures.Cuts.Refute280c13264ade189b489321f9.FirstMoment

/-
The stable-marriage counterexample follows Tohid Atashbar, 2026.
https://hexagonmath.org/abs/2611.01507v1
The imported proof is adapted from Mira Leung's Apache-2.0 formalization.
This file identifies the uniform law with the frozen finite sum.
-/

namespace StableMarketCounterexample

open Filter MeasureTheory StableMarriage.Unbalanced
open scoped Topology

abbrev RankPairs (n m : ℕ) :=
  (Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n))

def fromRanks (n m : ℕ) : RankPairs n m ≃ Profile n m where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.firmRank, p.workerRank)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def stableCount {n m : ℕ} (p : RankPairs n m) : ℝ :=
  (Nat.card {f : Fin n ↪ Fin m // ∀ i j,
    ¬ (f i ≠ j ∧ p.1 i j < p.1 i (f i) ∧ ∀ k, f k = j → p.2 j i < p.2 j k)} : ℝ)

theorem count_eq {n m : ℕ} (p : RankPairs n m) :
    (numStableMatchings (fromRanks n m p) : ℝ) = stableCount p := by
  classical
  unfold stableCount numStableMatchings
  exact_mod_cast
    (Nat.card_eq_fintype_card (α := {μ : Matching n m // IsStable (fromRanks n m p) μ})).symm

theorem moments {n m : ℕ} :
    (expectedNumStableMatchings n m =
      (∑ p : RankPairs n m, stableCount p) / (Fintype.card (RankPairs n m) : ℝ)) ∧
    (secondMomentNumStableMatchings n m =
      (∑ p : RankPairs n m, (stableCount p) ^ 2) / (Fintype.card (RankPairs n m) : ℝ)) := by
  classical
  have hcard := Fintype.card_congr (fromRanks n m)
  unfold expectedNumStableMatchings secondMomentNumStableMatchings
  rw [integral_uniformProfile, integral_uniformProfile, ← hcard]
  constructor
  · rw [← Equiv.sum_comp (fromRanks n m)]
    simp_rw [count_eq]
  · rw [← Equiv.sum_comp (fromRanks n m)]
    simp_rw [count_eq]

theorem finite_bound {n m : ℕ} {C : ℝ}
    (h : (Fintype.card (RankPairs n m) : ℝ) * (∑ p : RankPairs n m, (stableCount p) ^ 2) ≤
      C * (∑ p : RankPairs n m, stableCount p) ^ 2) :
    secondMomentNumStableMatchings n m ≤ C * (expectedNumStableMatchings n m) ^ 2 := by
  rw [moments.1, moments.2]
  have : Nonempty (RankPairs n m) := ⟨(fun _ => 1, fun _ => 1)⟩
  have hpos : (0 : ℝ) < Fintype.card (RankPairs n m) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hpos (pow_pos hpos 2)]
  calc
    _ = (Fintype.card (RankPairs n m) : ℝ) *
        ((Fintype.card (RankPairs n m) : ℝ) * (∑ p : RankPairs n m, (stableCount p) ^ 2)) := by ring
    _ ≤ (Fintype.card (RankPairs n m) : ℝ) *
        (C * (∑ p : RankPairs n m, stableCount p) ^ 2) :=
      mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    _ = _ := by ring

end StableMarketCounterexample

