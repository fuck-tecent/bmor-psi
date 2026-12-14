import Mathlib

open Polynomial in
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.AgfSemidomainFrobeniusThreeFiveSevenClosureSyzygy : (by
  classical
  exact
    let inFrob : Polynomial ℕ → Prop := fun f =>
      f.coeff 1 = 0 ∧ f.coeff 2 = 0 ∧ f.coeff 4 = 0
    let isFrobAtom : Polynomial ℕ → Prop := fun f =>
      inFrob f ∧ f ≠ 0 ∧ f ≠ 1 ∧
      ∀ u v : Polynomial ℕ, inFrob u → inFrob v → u * v = f → u = 1 ∨ v = 1
    (∀ u v : Polynomial ℕ, inFrob u → inFrob v → inFrob (u + v) ∧ inFrob (u * v)) ∧
    isFrobAtom (Polynomial.X ^ 3) ∧
    isFrobAtom (Polynomial.X ^ 5) ∧
    isFrobAtom (Polynomial.X ^ 7) ∧
    (Polynomial.X ^ 3 : Polynomial ℕ) * Polynomial.X ^ 7 = (Polynomial.X ^ 5 : Polynomial ℕ) ^ 2) := by
  intro S atom
  have gap (u : Polynomial ℕ) (hu : S u) (i : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 4) :
      u.coeff i = 0 := by
    rcases hi with rfl | rfl | rfl
    · exact hu.1
    · exact hu.2.1
    · exact hu.2.2
  have mono (u : Polynomial ℕ) (hu : S u) (h : u.leadingCoeff = 1) :
      u = 1 ∨ (u.natDegree ≠ 0 ∧ u.natDegree ≠ 1 ∧ u.natDegree ≠ 2 ∧ u.natDegree ≠ 4) := by
    have ht := coeff_natDegree (p := u)
    rw [h] at ht
    by_cases hz : u.natDegree = 0
    · rw [hz] at ht
      exact Or.inl ((eq_C_of_natDegree_eq_zero hz).trans (by rw [ht, map_one]))
    right
    by_contra! he
    have hzero := gap u hu u.natDegree (by omega)
    omega
  have hat (n : ℕ) (hn : n = 3 ∨ n = 5 ∨ n = 7) : atom (X ^ n) := by
    have hne : (X:Polynomial ℕ)^n ≠ 0 := pow_ne_zero _ X_ne_zero
    refine ⟨?_,hne,?_,?_⟩
    · rcases hn with rfl | rfl | rfl <;> norm_num [S, coeff_X_pow]
    · intro e
      have h := congrArg natDegree e
      rw [natDegree_X_pow, natDegree_one] at h
      omega
    intro u v hu hv h
    have huv : u*v ≠ 0 := h ▸ hne
    have hd := congrArg natDegree h
    rw [natDegree_mul (left_ne_zero_of_mul huv) (right_ne_zero_of_mul huv), natDegree_X_pow] at hd
    have hl := congrArg leadingCoeff h
    rw [leadingCoeff_mul, leadingCoeff_X_pow] at hl
    rcases mono u hu (Nat.eq_one_of_mul_eq_one_right hl) with e | e
    · exact Or.inl e
    rcases mono v hv (Nat.eq_one_of_mul_eq_one_left hl) with f | f
    · exact Or.inr f
    omega
  refine ⟨?_,hat 3 (by decide), hat 5 (by decide), hat 7 (by decide), ?_⟩
  · intro u v hu hv
    have H (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4) : (u*v).coeff n = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases e : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 4
      · rw [gap u hu _ e, zero_mul]
      · rw [gap v hv x.2 (by omega), mul_zero]
    exact ⟨by simp [S,hu.1,hu.2.1,hu.2.2,hv.1,hv.2.1,hv.2.2],
      H 1 (by decide), H 2 (by decide), H 4 (by decide)⟩
  · ring
