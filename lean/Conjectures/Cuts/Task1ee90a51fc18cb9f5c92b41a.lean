import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

-- Apply the verified rational ABC bound at exponent 15/8 to 1 + n.

theorem Conjectures.Cuts.Task1ee90a51fc18cb9f5c92b41a : (∃ (x1 : ℝ), ∀ (x2 : ℕ), (0 : ℕ) < x2 → (∃ (x4 : ℕ), x4 ^ (2 : ℕ) ∣ (1 : ℕ) + x2 ∧ ((1 : ℕ) + x2) ^ (7 : ℕ) < x4 ^ (30 : ℕ)) → (∃ (x5 : ℕ), x5 ^ (2 : ℕ) ∣ Max.max (1 : ℕ) x2 ∧ Max.max (1 : ℕ) x2 ^ (7 : ℕ) < x5 ^ (30 : ℕ)) → Real.log ((1 : ℝ) + ↑x2) ≤ (15 / 8 : ℝ) * Real.log ↑(((1 : ℕ) * x2 * ((1 : ℕ) + x2)).primeFactors.prod id) + x1) := by
  obtain ⟨K, hK⟩ := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul (7 / 8) (by norm_num)
  refine ⟨Real.log K, ?_⟩
  intro n hn _ _
  have hp : ({1, n, 1 + n} : Set ℕ).Pairwise Nat.Coprime := by
    have h : n.Coprime (1 + n) := by simp
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | exact h | exact h.symm | simp
  have hl := hK 1 n (1 + n) (by decide) hn (by omega) hp rfl
  let R := (1 * n * (1 + n)).primeFactors.prod id
  have hr : 0 < (R : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p h => Nat.pos_of_mem_primeFactors h)
  change (↑(1 + n : ℕ) : ℝ) < K * (R : ℝ) ^ (1 + 7 / 8 : ℝ) at hl
  push_cast at hl
  have hc : 0 < (1 : ℝ) + n := by positivity
  have hk : 0 < K :=
    pos_of_mul_pos_left (hc.trans hl) (Real.rpow_pos_of_pos hr _).le
  have hlog := Real.log_le_log hc hl.le
  rw [Real.log_mul hk.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr] at hlog
  change Real.log (1 + (n : ℝ)) ≤ 15 / 8 * Real.log (R : ℝ) + Real.log K
  linarith
