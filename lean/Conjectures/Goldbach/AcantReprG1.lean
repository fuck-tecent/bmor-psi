import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

private lemma acant_repr_g1_arith (a b : ℕ) : (a + b) + a = 2 * (a + b) - b := by omega

theorem Conjectures.Goldbach.AcantReprG1 : (by
  classical
  exact ∀ (A : Finset ℤ) (n : ℤ), ((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card = 2*((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≤ x.2 ∧ x.1+x.2=n)).card - (A.filter (fun a => 2*a=n)).card) := by
  classical
  intro A n
  let S := (A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 + x.2 = n)
  let S_le := (A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≤ x.2 ∧ x.1 + x.2 = n)
  let S_lt := (A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 < x.2 ∧ x.1 + x.2 = n)
  let S_eq := (A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 = x.2 ∧ x.1 + x.2 = n)
  let S_gt := (A ×ˢ A).filter (fun x : ℤ × ℤ => x.2 < x.1 ∧ x.1 + x.2 = n)
  let D := A.filter (fun a => 2 * a = n)
  have hSle : S_le = S_lt ∪ S_eq := by
    ext x
    simp only [S_le, S_lt, S_eq, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hle, hsum⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hx, hlt, hsum⟩
      · exact Or.inr ⟨hx, heq, hsum⟩
    · rintro (⟨hx, hlt, hsum⟩ | ⟨hx, heq, hsum⟩)
      · exact ⟨hx, le_of_lt hlt, hsum⟩
      · exact ⟨hx, le_of_eq heq, hsum⟩
  have hdisj1 : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (ne_of_lt (Finset.mem_filter.mp h1).2.1) (Finset.mem_filter.mp h2).2.1
  have hS : S = S_le ∪ S_gt := by
    ext x
    simp only [S, S_le, S_gt, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hsum⟩
      rcases le_or_gt x.1 x.2 with hle | hgt
      · exact Or.inl ⟨hx, hle, hsum⟩
      · exact Or.inr ⟨hx, hgt, hsum⟩
    · rintro (⟨hx, _, hsum⟩ | ⟨hx, _, hsum⟩)
      · exact ⟨hx, hsum⟩
      · exact ⟨hx, hsum⟩
  have hdisj2 : Disjoint S_le S_gt := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (not_lt_of_ge (Finset.mem_filter.mp h1).2.1) (Finset.mem_filter.mp h2).2.1
  have hswap : S_gt.card = S_lt.card := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1, add_comm x.2 x.1 ▸ hx.2.2⟩
    · intro x₁ _ x₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro y hy
      simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_product] at hy ⊢
      exact ⟨(y.2, y.1), ⟨⟨hy.1.2, hy.1.1⟩, hy.2.1, add_comm y.2 y.1 ▸ hy.2.2⟩, rfl⟩
  have hdiag : S_eq.card = D.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [S_eq, D, Finset.mem_filter, Finset.mem_product] at hx ⊢
      refine ⟨hx.1.1, ?_⟩
      calc 2 * x.1 = x.1 + x.1 := by ring
        _ = x.1 + x.2 := by rw [hx.2.1]
        _ = n := hx.2.2
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [S_eq, Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext h (hx₁.2.1.symm.trans (h.trans hx₂.2.1))
    · intro a ha
      simp only [S_eq, D, Finset.mem_filter, Finset.mem_product] at ha ⊢
      refine ⟨(a, a), ⟨⟨ha.1, ha.1⟩, rfl, ?_⟩, rfl⟩
      calc a + a = 2 * a := by ring
        _ = n := ha.2
  have hc1 : S_le.card = S_lt.card + D.card := by
    rw [hSle, Finset.card_union_of_disjoint hdisj1, hdiag]
  have hc2 : S.card = S_le.card + S_lt.card := by
    rw [hS, Finset.card_union_of_disjoint hdisj2, hswap]
  change S.card = 2 * S_le.card - D.card
  rw [hc2, hc1]
  exact acant_repr_g1_arith S_lt.card D.card
