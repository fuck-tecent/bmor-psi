import Mathlib

theorem Conjectures.Goldbach.C2portSwap : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let B := fun (n : ℕ) (h : Polynomial K) (J : Polynomial K → Prop) (f g : Polynomial K → ℝ) => ∑ᶠ P : Polynomial K, if M n P ∧ J P then f P * g (P+h) else 0
    ∀ (n : ℕ) (h : Polynomial K), h.degree < n → ∀ (J : Polynomial K → Prop) (f g : Polynomial K → ℝ), (∀ P, Iff (J (P+h)) (J P)) → B n h J f g = B n h J g f) := by
  intro K _ _ _ q M B n h hdeg J f g hJ
  have hhh : ∀ P : Polynomial K, P + h + h = P := by
    intro P
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have fwd : ∀ P : Polynomial K, (P.Monic ∧ P.natDegree = n) → ((P+h).Monic ∧ (P+h).natDegree = n) := by
    intro P hP
    have hd : P.degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hP.1.ne_zero, hP.2]
    have hlt : h.degree < P.degree := by rw [hd]; exact hdeg
    exact ⟨hP.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hP.2]⟩
  have key : ∀ P : Polynomial K, ((P+h).Monic ∧ (P+h).natDegree = n) ↔ (P.Monic ∧ P.natDegree = n) := by
    intro P
    constructor
    · intro H
      have := fwd (P+h) H
      rw [hhh] at this
      exact this
    · exact fwd P
  classical
  have main : ∀ (F G : Polynomial K → ℝ), (∑ᶠ P : Polynomial K, if (P.Monic ∧ P.natDegree = n) ∧ J P then F P * G (P+h) else 0) = ∑ᶠ P : Polynomial K, if (P.Monic ∧ P.natDegree = n) ∧ J P then G P * F (P+h) else 0 := by
    intro F G
    conv_lhs => rw [← finsum_comp_equiv (Equiv.addRight h)]
    apply finsum_congr
    intro P
    simp only [Equiv.coe_addRight, hhh]
    have k1 := key P
    have k2 := hJ P
    by_cases c : (P.Monic ∧ P.natDegree = n) ∧ J P
    · have c' : ((P+h).Monic ∧ (P+h).natDegree = n) ∧ J (P+h) := ⟨k1.mpr c.1, k2.mpr c.2⟩
      simp only [c, c', if_true, mul_comm]
    · have c' : ¬ (((P+h).Monic ∧ (P+h).natDegree = n) ∧ J (P+h)) := fun hc => c ⟨k1.mp hc.1, k2.mp hc.2⟩
      simp only [c, c', if_false]
  exact main f g
