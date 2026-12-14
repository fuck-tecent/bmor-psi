import Mathlib

theorem Conjectures.Goldbach.AgfHighdegZcbrtThreeOddNormWeightOneParity : (by
  classical
  exact ∀ a b c : ℤ,
    Odd (a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 - 9 * a * b * c) ↔
      ((Odd a ∧ Even b ∧ Even c) ∨ (Even a ∧ Odd b ∧ Even c) ∨ (Even a ∧ Even b ∧ Odd c))) := by
  intro a b c
  simp only [Int.odd_iff, Int.even_iff]
  have m (x : ℤ) : x ≡ x % 2 [ZMOD 2] := by
    show x % 2 = x % 2 % 2
    simp
  have e := (((m a).pow 3).add ((m 3).mul ((m b).pow 3))).add ((m 9).mul ((m c).pow 3))
  have f := e.sub ((((m 9).mul (m a)).mul (m b)).mul (m c))
  unfold Int.ModEq at f
  rw [f]
  have h (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h a with ha|ha <;> rcases h b with hb|hb <;> rcases h c with hc|hc <;>
    norm_num [ha,hb,hc]
