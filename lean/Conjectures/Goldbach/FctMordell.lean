import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.FctMordell : (by
  classical
  exact
    ∀ (u v w : ℤ) (k : ℕ), 7 ≤ k → w ≠ 0 → u^2 + v^3 = w^k →
    let t := (w : ℚ)^(k/6)
    let X := -(v : ℚ)/t^2
    let Y := (u : ℚ)/t^3
    t ≠ 0 ∧ Y^2 = X^3 + (w : ℚ)^(k % 6)) := by
  intro u v w k _ hw he t X Y
  have ht : t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hw)
  have he' : (u:ℚ)^2 + (v:ℚ)^3 = (w:ℚ)^k := by exact_mod_cast he
  have h : (w:ℚ)^(k % 6) * t^6 = (w:ℚ)^k := by
    rw [show t = (w:ℚ)^(k/6) from rfl,← pow_mul,← pow_add,show k % 6+(k/6)*6=k by omega]
  refine ⟨ht,?_⟩
  dsimp only [X,Y]
  field_simp
  linear_combination he' - h
