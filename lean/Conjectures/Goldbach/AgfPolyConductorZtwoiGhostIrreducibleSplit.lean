import Mathlib

theorem Conjectures.Goldbach.AgfPolyConductorZtwoiGhostIrreducibleSplit : (by
  classical
  exact
    let w : Zsqrtd (-4) := ⟨0, 1⟩
    let g : Polynomial (Zsqrtd (-4)) := Polynomial.X ^ 2 + Polynomial.C w
    let h : Polynomial (Zsqrtd (-4)) := Polynomial.X ^ 2 - Polynomial.C w
    let G : Polynomial GaussianInt := Polynomial.X ^ 2 + Polynomial.C ⟨0, 2⟩
    let H : Polynomial GaussianInt := Polynomial.X ^ 2 - Polynomial.C ⟨0, 2⟩
    Irreducible g ∧ Irreducible h ∧
    g + h = Polynomial.C 2 * Polynomial.X ^ 2 ∧
    ¬ Irreducible G ∧ ¬ Irreducible H) := by
  dsimp only
  have hnzd : NoZeroDivisors (Zsqrtd (-4)) := by
    refine ⟨fun {a b} hab => ?_⟩
    have hn := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at hn
    have hns : ∀ n : ℤ, (-4 : ℤ) ≠ n * n := fun n hn => by nlinarith [sq_nonneg n]
    rcases mul_eq_zero.mp hn with h1 | h1
    · exact Or.inl ((Zsqrtd.norm_eq_zero hns a).mp h1)
    · exact Or.inr ((Zsqrtd.norm_eq_zero hns b).mp h1)
  haveI : IsDomain (Zsqrtd (-4)) := NoZeroDivisors.to_isDomain _
  have key : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      Irreducible (Polynomial.X ^ 2 + Polynomial.C (⟨0, s⟩ : Zsqrtd (-4))) := by
    intro s hs
    have hm : (Polynomial.X ^ 2 + Polynomial.C (⟨0, s⟩ : Zsqrtd (-4))).Monic :=
      Polynomial.monic_X_pow_add_C _ (by norm_num)
    have hd : (Polynomial.X ^ 2 + Polynomial.C (⟨0, s⟩ : Zsqrtd (-4))).natDegree = 2 :=
      Polynomial.natDegree_X_pow_add_C
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem (fun x hx => ?_)
    rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
    have him := congrArg Zsqrtd.im hx
    simp [pow_two] at him
    have h2 : (x.re * x.im) * 2 + s = 0 := by linarith
    generalize x.re * x.im = t at h2
    rcases hs with rfl | rfl <;> omega
  refine ⟨key 1 (Or.inl rfl), ?_, ?_, ?_, ?_⟩
  · have e : (Polynomial.X ^ 2 - Polynomial.C (⟨0, 1⟩ : Zsqrtd (-4)))
        = Polynomial.X ^ 2 + Polynomial.C (⟨0, -1⟩ : Zsqrtd (-4)) := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg]
      congr 2
    rw [e]
    exact key (-1) (Or.inr rfl)
  · rw [show (Polynomial.C (2 : Zsqrtd (-4))) = (2 : Polynomial (Zsqrtd (-4))) from map_ofNat Polynomial.C 2]
    ring
  · intro hG
    have hc : (⟨0, 2⟩ : GaussianInt) = -((⟨1, -1⟩ : GaussianInt) * ⟨1, -1⟩) := by
      ext <;> simp
    have hfac : (Polynomial.X ^ 2 + Polynomial.C (⟨0, 2⟩ : GaussianInt))
        = (Polynomial.X - Polynomial.C ⟨1, -1⟩) * (Polynomial.X - Polynomial.C (-⟨1, -1⟩)) := by
      rw [hc, Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_mul]
      ring
    rw [hfac] at hG
    rcases hG.isUnit_or_isUnit rfl with h1 | h1
    · exact Polynomial.not_isUnit_X_sub_C _ h1
    · exact Polynomial.not_isUnit_X_sub_C _ h1
  · intro hG
    have hc : (⟨0, 2⟩ : GaussianInt) = ((⟨1, 1⟩ : GaussianInt) * ⟨1, 1⟩) := by
      ext <;> simp
    have hfac : (Polynomial.X ^ 2 - Polynomial.C (⟨0, 2⟩ : GaussianInt))
        = (Polynomial.X - Polynomial.C ⟨1, 1⟩) * (Polynomial.X - Polynomial.C (-⟨1, 1⟩)) := by
      rw [hc, Polynomial.C_neg, Polynomial.C_mul]
      ring
    rw [hfac] at hG
    rcases hG.isUnit_or_isUnit rfl with h1 | h1
    · exact Polynomial.not_isUnit_X_sub_C _ h1
    · exact Polynomial.not_isUnit_X_sub_C _ h1
