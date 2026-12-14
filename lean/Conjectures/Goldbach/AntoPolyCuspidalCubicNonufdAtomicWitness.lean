import Mathlib

theorem Conjectures.Goldbach.AntoPolyCuspidalCubicNonufdAtomicWitness : (by
  classical
  exact
    let inCusp : Polynomial ℤ → Prop := fun f => f.coeff 1 = 0
    let isUnitCusp : Polynomial ℤ → Prop := fun u => u = 1 ∨ u = -1
    let isIrredCusp : Polynomial ℤ → Prop := fun g =>
      inCusp g ∧ ¬ isUnitCusp g ∧
      ∀ a b : Polynomial ℤ, inCusp a → inCusp b → g = a * b → (isUnitCusp a ∨ isUnitCusp b)
    isIrredCusp (Polynomial.X ^ 2) ∧
    isIrredCusp (Polynomial.X ^ 3) ∧
    ((Polynomial.X : Polynomial ℤ) ^ 2) ^ 3 = ((Polynomial.X : Polynomial ℤ) ^ 3) ^ 2) := by
  intro cusp unit atom
  have const (a : Polynomial ℤ) (ha : a.natDegree = 0) (hu : IsUnit a.leadingCoeff) :
      unit a := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha, Polynomial.leadingCoeff_C] at hu
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    unfold unit
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  have nod (a : Polynomial ℤ) (ha : cusp a) (hne : a ≠ 0) : a.natDegree ≠ 1 := by
    intro he
    apply Polynomial.leadingCoeff_ne_zero.mpr hne
    change a.coeff a.natDegree = 0
    rw [he]
    exact ha
  have main (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 3) : atom (Polynomial.X ^ n) := by
    have hd : ((Polynomial.X : Polynomial ℤ)^n).natDegree = n := Polynomial.natDegree_X_pow n
    refine ⟨?_, ?_, ?_⟩
    · unfold cusp
      simp [Polynomial.coeff_X_pow, show 1 ≠ n by omega]
    · rintro (h|h) <;> rw [h] at hd <;> simp at hd <;> omega
    intro a b ha hb he
    have hab : a * b ≠ 0 := by rw [← he]; exact pow_ne_zero _ Polynomial.X_ne_zero
    have ha' := left_ne_zero_of_mul hab
    have hb' := right_ne_zero_of_mul hab
    have h := nod a ha ha'
    have h' := nod b hb hb'
    rw [he, Polynomial.natDegree_mul ha' hb'] at hd
    have hc : IsUnit (a.leadingCoeff * b.leadingCoeff) := by
      rw [← Polynomial.leadingCoeff_mul, ← he, Polynomial.leadingCoeff_X_pow]
      exact isUnit_one
    rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with e|e
    · exact Or.inl (const a e (isUnit_of_mul_isUnit_left hc))
    · exact Or.inr (const b e (isUnit_of_mul_isUnit_right hc))
  exact ⟨main 2 le_rfl (by decide), main 3 (by decide) le_rfl, by rw [← pow_mul, ← pow_mul]⟩
