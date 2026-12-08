import Mathlib

theorem Conjectures.Goldbach.R20PolyAlgclosedSumTwoDegreeBound : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K] (f : Polynomial K),
      2 ≤ f.natDegree →
        ¬ ∃ g h : Polynomial K, Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  intro K _ _ f hf hex
  rcases hex with ⟨g, h, hg, hh, hfg⟩
  have hgn : g.natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible K hg)
  have hhn : h.natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible K hh)
  have hle : (g + h).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (Nat.le_of_eq hgn) (Nat.le_of_eq hhn)
  rw [hfg] at hf
  omega
