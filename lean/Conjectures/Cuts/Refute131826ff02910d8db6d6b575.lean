import Mathlib

theorem Conjectures.Cuts.Refute131826ff02910d8db6d6b575 : ¬ (by
  classical
  exact ∀ a b c : ℤ,
    2 ≤ a → 2 ≤ b → 6 ≤ c → 6 ≤ a + b → Even c → Even (a + b) →
    ∃ g h : Polynomial ℤ,
      g.natDegree = 2 ∧ h.natDegree = 2 ∧
      (∀ k : ℕ, k ≤ 2 → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
      Irreducible g ∧ Irreducible h ∧
      (Polynomial.eval 0 g).natAbs.Prime ∧ (Polynomial.eval 0 h).natAbs.Prime ∧
      (Polynomial.eval 1 g).natAbs.Prime ∧ (Polynomial.eval 1 h).natAbs.Prime ∧
      g + h = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  intro hyp
  obtain ⟨g,h,dg,dh,pos,_,_,pg,ph,qg,qh,e⟩ :=
    hyp 2 4 26 (by decide) (by decide) (by decide) (by decide)
      ⟨13, by decide⟩ ⟨3, by decide⟩
  have s := congrArg (Polynomial.eval (0 : ℤ)) e
  have t := congrArg (Polynomial.eval (1 : ℤ)) e
  norm_num [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow] at s t
  have step (p : Polynomial ℤ) (d : p.natDegree = 2)
      (m : 1 ≤ p.coeff 1) (n : 1 ≤ p.coeff 2) :
      p.eval 0 + 2 ≤ p.eval 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_eq_sum_range, d]
    simp [Finset.sum_range_succ]
    omega
  have u := step g dg (pos 1 (by decide)).1 (pos 2 (by decide)).1
  have v := step h dh (pos 1 (by decide)).2 (pos 2 (by decide)).2
  have w := pos 0 (by decide)
  simp only [← Polynomial.coeff_zero_eq_eval_zero] at u v pg ph s
  have pair26 : ∀ i : Fin 27, i.val.Prime → (26 - i.val).Prime →
      i.val = 3 ∨ i.val = 7 ∨ i.val = 13 ∨ i.val = 19 ∨ i.val = 23 := by decide +kernel
  have pair32 : ∀ i : Fin 33, i.val.Prime → (32 - i.val).Prime →
      i.val = 3 ∨ i.val = 13 ∨ i.val = 19 ∨ i.val = 29 := by decide +kernel
  have r := pair26 ⟨(g.coeff 0).natAbs, by omega⟩ pg (by
    change Nat.Prime (26 - (g.coeff 0).natAbs)
    rw [show 26 - (g.coeff 0).natAbs = (h.coeff 0).natAbs by omega]
    exact ph)
  have z := pair32 ⟨(g.eval 1).natAbs, by omega⟩ qg (by
    change Nat.Prime (32 - (g.eval 1).natAbs)
    rw [show 32 - (g.eval 1).natAbs = (h.eval 1).natAbs by omega]
    exact qh)
  simp only at r z
  omega
