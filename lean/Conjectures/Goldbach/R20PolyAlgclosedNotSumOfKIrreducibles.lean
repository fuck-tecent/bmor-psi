import Mathlib

theorem Conjectures.Goldbach.R20PolyAlgclosedNotSumOfKIrreducibles : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K] (f : Polynomial K),
      2 ≤ f.natDegree →
      ∀ (k : ℕ), ¬ ∃ (g : Fin k → Polynomial K),
        (∀ i, Irreducible (g i)) ∧ f = ∑ i, g i) := by
  intro K _ _ f hf k
  rintro ⟨g, hg, hgs⟩
  have h1 : ∀ i, (g i).natDegree = 1 := by
    intro i
    exact Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible K (hg i))
  have h2 : ∀ (k : ℕ) (g : Fin k → Polynomial K),
      (∀ i, (g i).natDegree = 1) → (∑ i, g i).natDegree ≤ 1 := by
    intro k
    induction k with
    | zero =>
        intro g _
        simp
    | succ k ih =>
        intro g hg
        rw [Fin.sum_univ_succ]
        have h0 : (g 0).natDegree = 1 := hg 0
        have hrest : (∑ i : Fin k, g i.succ).natDegree ≤ 1 :=
          ih (fun i => g i.succ) (fun i => hg i.succ)
        calc (g 0 + ∑ i : Fin k, g i.succ).natDegree
            ≤ max (g 0).natDegree (∑ i : Fin k, g i.succ).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by
              rw [h0]
              exact max_le le_rfl hrest
  have hle : (∑ i, g i).natDegree ≤ 1 := h2 k g h1
  rw [hgs] at hf
  omega
