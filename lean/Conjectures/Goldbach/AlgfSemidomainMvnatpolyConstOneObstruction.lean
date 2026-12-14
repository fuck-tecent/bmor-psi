import Mathlib

open MvPolynomial

theorem Conjectures.Goldbach.AlgfSemidomainMvnatpolyConstOneObstruction : (by
  classical
  exact ∀ (k : ℕ),
    let x₀ : MvPolynomial (Fin (k + 1)) ℕ := MvPolynomial.X (0 : Fin (k + 1))
    let f : MvPolynomial (Fin (k + 1)) ℕ := (1 + x₀ ^ 2) ^ 2
    MvPolynomial.constantCoeff f = 1 ∧
      ¬ Irreducible f ∧
      ¬ ∃ u v : MvPolynomial (Fin (k + 1)) ℕ, Irreducible u ∧ Irreducible v ∧ u + v = f) := by
  classical
  intro k
  let i := (0 : Fin (k+1))
  let x : MvPolynomial (Fin (k+1)) ℕ := X i
  let f := (1+x^2)^2
  have hc : constantCoeff f = 1 := by simp [f,x]
  have hnu : ¬ IsUnit x := by
    intro h
    have he := h.map (constantCoeff : MvPolynomial (Fin (k+1)) ℕ →+* ℕ)
    simp [x] at he
  refine ⟨hc,?_,?_⟩
  · intro hir
    have hu := hir.squarefree (1+x^2) (by rw [pow_two (1+x^2)])
    have := hu.map (eval (fun _ : Fin (k+1) => (1 : ℕ)))
    norm_num [x,Nat.isUnit_iff] at this
  · rintro ⟨a,b,ha,hb,hab⟩
    change a+b=f at hab
    have aux (v w : MvPolynomial (Fin (k+1)) ℕ)
        (hv : Irreducible v) (h : v+w=f) (hz : constantCoeff v = 0) : False := by
      let d := Finsupp.single i (2:ℕ)
      let e := Finsupp.single i (4:ℕ)
      have de : d ≠ e := by
        intro eq
        have he := congrArg (fun (r : Fin (k+1) →₀ ℕ) => r i) eq
        simp [d,e] at he
      have hf : f = 1+x^2+x^2+x^4 := by unfold f; ring
      have hvv : v = C (v.coeff d)*x^2 + C (v.coeff e)*x^4 := by
        ext r
        rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
        simp only [x, C_mul_X_pow_eq_monomial, coeff_monomial]
        change v.coeff r = (if d = r then v.coeff d else 0) + (if e = r then v.coeff e else 0)
        by_cases rd : d = r
        · subst r; simp [de.symm]
        by_cases re : e = r
        · subst r; simp [de]
        rw [ite_eq_right rd,ite_eq_right re,zero_add]
        by_cases rz : 0 = r
        · subst r; exact (constantCoeff_eq v).symm.trans hz
        have eq := congrArg (fun a : MvPolynomial (Fin (k+1)) ℕ => a.coeff r) (h.trans hf)
        simp only [x, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one, coeff_X_pow, ite_eq_right rz,
          ite_eq_right (show Finsupp.single i 2 ≠ r from rd),ite_eq_right (show Finsupp.single i 4 ≠ r from re),
          zero_add] at eq
        omega
      apply hnu
      apply hv.squarefree
      refine ⟨C (v.coeff d)+C (v.coeff e)*x^2,?_⟩
      exact hvv.trans (by ring)
    have eq := congrArg (constantCoeff : MvPolynomial (Fin (k+1)) ℕ →+* ℕ) hab
    rw [map_add,hc] at eq
    rcases (show constantCoeff a = 0 ∨ constantCoeff b = 0 by omega) with h | h
    · exact aux a b ha hab h
    · exact aux b a hb ((add_comm _ _).trans hab) h
