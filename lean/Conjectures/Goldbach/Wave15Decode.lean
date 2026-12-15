import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Wave15Decode : (by
  classical
  exact
    let L := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let C := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, L n
    let clean := fun n : ℕ => ¬ ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ n = a^k
    ∀ (n : ℕ) (a : ℝ), 2 ≤ n → |a - L n| ≤ 1/8 → (Nat.Prime n ↔ clean n ∧ 1/3 < a)) := by
  dsimp only
  intro n a hn ha
  obtain ⟨hlo, hhi⟩ := abs_le.mp ha
  constructor
  · intro hp
    constructor
    · rintro ⟨b, k, _, hk, h⟩
      exact Nat.Prime.not_prime_pow hk (h ▸ hp)
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hlo
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ n by exact_mod_cast hn)
      linarith only [hlo, hlog, Real.log_two_gt_d9]
  · rintro ⟨hc, ha'⟩
    have hpos : 0 < ArithmeticFunction.vonMangoldt n := by
      linarith only [hhi, ha']
    obtain ⟨p, k, hp, hk, he⟩ :=
      (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_pos_iff.mp hpos)
    by_cases h : 2 ≤ k
    · exact (hc ⟨p, k, hp.two_le, h, he.symm⟩).elim
    · have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at he
      exact he ▸ hp
