import Mathlib

theorem Conjectures.Goldbach.AlpogeWangPoissonCompleteBilinearSum : (by
  classical
  exact
    ∀ (q : ℕ) [NeZero q] (A : (ZMod q)ˣ) (B C : ZMod q),
      (∑ x : ZMod q, ∑ y : ZMod q, ZMod.stdAddChar ((A : ZMod q)*x*y+B*x+C*y)) =
        (q : ℂ)*ZMod.stdAddChar (-B*C*(↑(A⁻¹) : ZMod q))) := by
  classical
  intro q _ A B C
  let r : ZMod q := ↑(A⁻¹) * (-C)
  have eqr (x : ZMod q) : (A : ZMod q)*x+C = 0 ↔ x = r := by
    constructor
    · intro hx
      have h := congrArg ((↑(A⁻¹) : ZMod q) * ·) (eq_neg_of_add_eq_zero_left hx)
      simpa [r, ← mul_assoc] using h
    · rintro rfl
      simp [r, ← mul_assoc]
  have row (x : ZMod q) :
      (∑ y : ZMod q, ZMod.stdAddChar ((A : ZMod q)*x*y+B*x+C*y)) =
        if x = r then (q : ℂ)*ZMod.stdAddChar (B*x) else 0 := by
    simp_rw [show ∀ y : ZMod q, (A : ZMod q)*x*y+B*x+C*y = y*((A : ZMod q)*x+C)+B*x
      from fun y => by ring, AddChar.map_add_eq_mul]
    rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp only [eqr x, ZMod.card]
    split_ifs <;> simp
  simp_rw [row]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 2
  dsimp [r]
  ring
