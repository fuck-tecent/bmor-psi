import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith

/- Independent implementation. Mathematical source
   https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean -/

theorem Conjectures.Goldbach.PortCorradiAllDivisorsReciprocalBound : (by
  classical
  exact
    ∀ H : ℕ, 16 ≤ H →
      (∑ g ∈ H.divisors, (1 : ℝ) / (g : ℝ)) ≤ 64 * Real.log (H : ℝ)) := by
  intro H hH
  have sub : H.divisors ⊆ Finset.Icc 1 H := by
    intro g hg
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg,
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hg)⟩
  have s := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at s
  have large : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
  have l := Real.log_le_log (by norm_num : (0:ℝ)<2) large
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  simp only [one_div]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub ?_).trans (s.trans ?_)
  · intro i _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · norm_num at h
    linarith
