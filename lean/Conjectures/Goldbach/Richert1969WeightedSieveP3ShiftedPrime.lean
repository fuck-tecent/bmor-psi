import Mathlib.Data.Nat.Factors
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2

theorem Conjectures.Goldbach.Richert1969WeightedSieveP3ShiftedPrime : (letI := Classical.propDecidable;
∃ (c : ℝ) (X₀ : ℕ), 0 < c ∧ 10 ≤ X₀ ∧
  ∀ (X : ℕ), X₀ ≤ X →
    c * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2) ≤
      (((Finset.Icc 2 X).filter (fun p : ℕ =>
          Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 3)).card : ℝ)) := by
  classical
  obtain ⟨c_tw, hc_tw, hchen⟩ := Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2
  obtain ⟨X₀_real, hX₀_ge, hX₀_bound⟩ := hchen 1 le_rfl
  refine ⟨c_tw, max 10 ⌈X₀_real⌉₊, hc_tw, le_max_left _ _, ?_⟩
  intro X hX
  have hX_real : X₀_real ≤ (X : ℝ) := by
    have h1 : ⌈X₀_real⌉₊ ≤ X := le_trans (le_max_right 10 ⌈X₀_real⌉₊) hX
    exact le_trans (Nat.le_ceil X₀_real) (Nat.cast_le.mpr h1)
  have hbd := hX₀_bound (X : ℝ) hX_real
  have hempty : Finset.Icc 3 (2 * 1) = ∅ := by decide
  rw [hempty, Finset.filter_empty, Finset.prod_empty, mul_one, Nat.floor_natCast] at hbd
  refine le_trans hbd (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  rcases hp with ⟨hmem, hp_prime, hcase⟩
  refine ⟨hmem, hp_prime, ?_⟩
  rcases hcase with hpr | ⟨q₁, q₂, hq₁, hq₂, hmul⟩
  · have hlen : (p + 2).primeFactorsList.length = 1 := by
      rw [Nat.primeFactorsList_prime hpr]
      rfl
    omega
  · have hmul2 : p + 2 = q₁ * q₂ := by omega
    rw [hmul2]
    have hperm := Nat.perm_primeFactorsList_mul hq₁.ne_zero hq₂.ne_zero
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hq₁,
      Nat.primeFactorsList_prime hq₂]
    norm_num
