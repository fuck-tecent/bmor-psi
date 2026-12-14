import Mathlib

theorem Conjectures.Goldbach.AcantEnergyS06 : (by
  classical
  exact ∀ A : Finset ℤ, ((Fintype.piFinset (fun _ : Fin 4 => (A))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card % 2 = A.card % 2) := by
  intro A
  classical
  let S : Finset (Fin 4 → ℤ) :=
    (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0 + f 1 = f 2 + f 3)
  let σ : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun f k =>
    match k with
    | 0 => f 2
    | 1 => f 3
    | 2 => f 0
    | 3 => f 1
  let Seq : Finset (Fin 4 → ℤ) := S.filter (fun f => f 0 = f 2 ∧ f 1 = f 3)
  let Slt : Finset (Fin 4 → ℤ) := S.filter (fun f => f 0 < f 2 ∨ (f 0 = f 2 ∧ f 1 < f 3))
  let Sgt : Finset (Fin 4 → ℤ) := S.filter (fun f => f 2 < f 0 ∨ (f 2 = f 0 ∧ f 3 < f 1))
  have hpart : S = Seq ∪ (Slt ∪ Sgt) := by
    ext f
    simp only [Finset.mem_union, Seq, Slt, Sgt, Finset.mem_filter]
    constructor
    · intro hf
      rcases lt_trichotomy (f 0) (f 2) with h0 | h0 | h0
      · exact Or.inr (Or.inl ⟨hf, Or.inl h0⟩)
      · rcases lt_trichotomy (f 1) (f 3) with h1 | h1 | h1
        · exact Or.inr (Or.inl ⟨hf, Or.inr ⟨h0, h1⟩⟩)
        · exact Or.inl ⟨hf, h0, h1⟩
        · exact Or.inr (Or.inr ⟨hf, Or.inr ⟨h0.symm, h1⟩⟩)
      · exact Or.inr (Or.inr ⟨hf, Or.inl h0⟩)
    · rintro (h | h | h) <;> exact h.1
  have hdisj1 : Disjoint Seq (Slt ∪ Sgt) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [Seq, Slt, Sgt, Finset.mem_union, Finset.mem_filter] at hf1 hf2
    rcases hf2 with h | h <;> omega
  have hdisj2 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [Slt, Sgt, Finset.mem_filter] at hf1 hf2
    omega
  have heq : Seq.card = (A ×ˢ A).card := by
    refine Finset.card_bij (fun f _ => (f 0, f 1)) ?_ ?_ ?_
    · intro f hf
      simp only [Seq, S, Finset.mem_filter, Fintype.mem_piFinset] at hf
      exact Finset.mem_product.mpr ⟨hf.1.1 0, hf.1.1 1⟩
    · intro f₁ hf₁ f₂ hf₂ h
      simp only [Seq, Finset.mem_filter] at hf₁ hf₂
      simp only [Prod.mk.injEq] at h
      ext k
      fin_cases k <;> dsimp
      · exact h.1
      · exact h.2
      · rw [← hf₁.2.1, ← hf₂.2.1, h.1]
      · rw [← hf₁.2.2, ← hf₂.2.2, h.2]
    · rintro ⟨a, b⟩ hab
      rw [Finset.mem_product] at hab
      refine ⟨fun k : Fin 4 => match k with | 0 => a | 1 => b | 2 => a | 3 => b, ?_, rfl⟩
      simp only [Seq, S, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨⟨fun k => ?_, trivial⟩, trivial, trivial⟩
      fin_cases k <;> simp [hab.1, hab.2]
  have hswap : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun f _ => σ f) ?_ ?_ ?_
    · intro f hf
      simp only [Sgt, Slt, S, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
      refine ⟨⟨fun k => ?_, ?_⟩, hf.2⟩
      · fin_cases k <;> dsimp [σ]
        · exact hf.1.1 2
        · exact hf.1.1 3
        · exact hf.1.1 0
        · exact hf.1.1 1
      · dsimp [σ]; omega
    · intro f₁ _ f₂ _ h
      ext k
      fin_cases k <;> dsimp
      · exact congrFun h 2
      · exact congrFun h 3
      · exact congrFun h 0
      · exact congrFun h 1
    · intro g hg
      refine ⟨σ g, ?_, ?_⟩
      · simp only [Slt, Sgt, S, Finset.mem_filter, Fintype.mem_piFinset] at hg ⊢
        refine ⟨⟨fun k => ?_, ?_⟩, hg.2⟩
        · fin_cases k <;> dsimp [σ]
          · exact hg.1.1 2
          · exact hg.1.1 3
          · exact hg.1.1 0
          · exact hg.1.1 1
        · dsimp [σ]; omega
      · ext k; fin_cases k <;> rfl
  have hS : S.card = A.card * A.card + 2 * Slt.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      heq, Finset.card_product, hswap]
    omega
  have hmod : A.card * A.card % 2 = A.card % 2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one A.card with h | h <;> simp [h]
  change S.card % 2 = A.card % 2
  omega
