import Mathlib

theorem Conjectures.Goldbach.AcantSidonS10 : by
  classical
  exact ∀ A : Finset ℤ, (((Fintype.piFinset (fun _ : Fin 4 => (A))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = 2*A.card^2-A.card) ↔ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) := by
  classical
  intro A
  let U : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ : Fin 4 => A)
  let E : Finset (Fin 4 → ℤ) := U.filter (fun f : Fin 4 → ℤ => f 0 + f 1 = f 2 + f 3)
  let S1 : Finset (Fin 4 → ℤ) := U.filter (fun f : Fin 4 → ℤ => f 0 = f 2 ∧ f 1 = f 3)
  let S2 : Finset (Fin 4 → ℤ) := U.filter (fun f : Fin 4 → ℤ => f 0 = f 3 ∧ f 1 = f 2)
  have hS1_card : S1.card = A.card ^ 2 := by
    have hbij : S1.card = (A ×ˢ A).card := by
      refine Finset.card_bij (fun f _ => (f 0, f 1)) ?_ ?_ ?_
      · intro f hf
        simp only [S1, U, Finset.mem_filter, Fintype.mem_piFinset] at hf
        exact Finset.mem_product.mpr ⟨hf.1 0, hf.1 1⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [S1, U, Finset.mem_filter, Fintype.mem_piFinset] at hf₁ hf₂
        rcases hf₁ with ⟨_, h1a, h1b⟩
        rcases hf₂ with ⟨_, h2a, h2b⟩
        have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst heq
        have h1 : f₁ 1 = f₂ 1 := congrArg Prod.snd heq
        funext j
        fin_cases j
        · exact h0
        · exact h1
        · change f₁ 2 = f₂ 2
          omega
        · change f₁ 3 = f₂ 3
          omega
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        let f : Fin 4 → ℤ := fun j =>
          match j.1 with
          | 0 => p.1
          | 1 => p.2
          | 2 => p.1
          | _ => p.2
        refine ⟨f, ?_, Prod.ext rfl rfl⟩
        simp only [S1, U, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ⟨rfl, rfl⟩⟩
        intro j
        fin_cases j
        · exact hp1
        · exact hp2
        · exact hp1
        · exact hp2
    rw [hbij, Finset.card_product, sq]
  have hS2_card : S2.card = A.card ^ 2 := by
    have hbij : S2.card = (A ×ˢ A).card := by
      refine Finset.card_bij (fun f _ => (f 0, f 1)) ?_ ?_ ?_
      · intro f hf
        simp only [S2, U, Finset.mem_filter, Fintype.mem_piFinset] at hf
        exact Finset.mem_product.mpr ⟨hf.1 0, hf.1 1⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [S2, U, Finset.mem_filter, Fintype.mem_piFinset] at hf₁ hf₂
        rcases hf₁ with ⟨_, h1a, h1b⟩
        rcases hf₂ with ⟨_, h2a, h2b⟩
        have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst heq
        have h1 : f₁ 1 = f₂ 1 := congrArg Prod.snd heq
        funext j
        fin_cases j
        · exact h0
        · exact h1
        · change f₁ 2 = f₂ 2
          omega
        · change f₁ 3 = f₂ 3
          omega
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        let f : Fin 4 → ℤ := fun j =>
          match j.1 with
          | 0 => p.1
          | 1 => p.2
          | 2 => p.2
          | _ => p.1
        refine ⟨f, ?_, Prod.ext rfl rfl⟩
        simp only [S2, U, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ⟨rfl, rfl⟩⟩
        intro j
        fin_cases j
        · exact hp1
        · exact hp2
        · exact hp2
        · exact hp1
    rw [hbij, Finset.card_product, sq]
  have hinter_card : (S1 ∩ S2).card = A.card := by
    refine Finset.card_bij (fun f _ => f 0) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_inter, S1, S2, U, Finset.mem_filter, Fintype.mem_piFinset] at hf
      exact hf.1.1 0
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_inter, S1, S2, U, Finset.mem_filter, Fintype.mem_piFinset] at hf₁ hf₂
      rcases hf₁ with ⟨⟨_, h1a, h1b⟩, ⟨_, h1c, h1d⟩⟩
      rcases hf₂ with ⟨⟨_, h2a, h2b⟩, ⟨_, h2c, h2d⟩⟩
      funext j
      fin_cases j
      · exact heq
      · change f₁ 1 = f₂ 1
        omega
      · change f₁ 2 = f₂ 2
        omega
      · change f₁ 3 = f₂ 3
        omega
    · intro a ha
      refine ⟨fun _ => a, ?_, rfl⟩
      simp [Finset.mem_inter, S1, S2, U, Fintype.mem_piFinset, ha]
  have hunion_card : (S1 ∪ S2).card = 2 * A.card ^ 2 - A.card := by
    have hadd := Finset.card_union_add_card_inter S1 S2
    rw [hS1_card, hS2_card, hinter_card] at hadd
    have htwo : A.card ^ 2 + A.card ^ 2 = 2 * A.card ^ 2 := (two_mul (A.card ^ 2)).symm
    rw [htwo] at hadd
    omega
  have hsub : S1 ∪ S2 ⊆ E := by
    intro f hf
    rw [Finset.mem_union] at hf
    rcases hf with hf1 | hf2
    · simp only [S1, E, U, Finset.mem_filter, Fintype.mem_piFinset] at hf1 ⊢
      rcases hf1 with ⟨hfA, h02, h13⟩
      exact ⟨hfA, by omega⟩
    · simp only [S2, E, U, Finset.mem_filter, Fintype.mem_piFinset] at hf2 ⊢
      rcases hf2 with ⟨hfA, h03, h12⟩
      exact ⟨hfA, by omega⟩
  change E.card = 2 * A.card ^ 2 - A.card ↔ _
  constructor
  · intro hE a ha b hb c hc d hd hsum
    have hEq : S1 ∪ S2 = E :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hE, hunion_card])
    let f : Fin 4 → ℤ := fun j =>
      match j.1 with
      | 0 => a
      | 1 => b
      | 2 => c
      | _ => d
    have hfE : f ∈ E := by
      simp only [E, U, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨?_, hsum⟩
      intro j
      fin_cases j
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    rw [← hEq, Finset.mem_union] at hfE
    rcases hfE with hf1 | hf2
    · simp only [S1, U, Finset.mem_filter, Fintype.mem_piFinset] at hf1
      have hac : a = c := hf1.2.1
      have hbd : b = d := hf1.2.2
      rw [hac, hbd]
    · simp only [S2, U, Finset.mem_filter, Fintype.mem_piFinset] at hf2
      have had : a = d := hf2.2.1
      have hbc : b = c := hf2.2.2
      rw [had, hbc]
      exact Multiset.cons_swap d c 0
  · intro hSidon
    have hE_sub : E ⊆ S1 ∪ S2 := by
      intro f hf
      simp only [E, U, Finset.mem_filter, Fintype.mem_piFinset] at hf
      rcases hf with ⟨hfA, hsum⟩
      have hm := hSidon (f 0) (hfA 0) (f 1) (hfA 1) (f 2) (hfA 2) (f 3) (hfA 3) hsum
      have hmem : f 0 ∈ Multiset.ofList [f 2, f 3] := by
        rw [← hm, Multiset.mem_coe]
        exact List.mem_cons.mpr (Or.inl rfl)
      rw [Multiset.mem_coe] at hmem
      rw [Finset.mem_union]
      rcases List.mem_cons.mp hmem with h02 | hmem2
      · left
        simp only [S1, U, Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨hfA, h02, by omega⟩
      · rcases List.mem_cons.mp hmem2 with h03 | hnil
        · right
          simp only [S2, U, Finset.mem_filter, Fintype.mem_piFinset]
          exact ⟨hfA, h03, by omega⟩
        · cases hnil
    have hEq : E = S1 ∪ S2 := Finset.Subset.antisymm hE_sub hsub
    rw [hEq, hunion_card]
