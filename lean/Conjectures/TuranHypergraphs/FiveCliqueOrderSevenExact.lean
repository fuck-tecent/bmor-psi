import Mathlib

private theorem FiveSeven_tri (a b c : Finset (Fin 7)) (ha : a.card = 3) (hb : b.card = 3)
    (hc : c.card = 3) (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c) : False := by
  have h1 : (a ∪ b ∪ c).card = 9 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
      Finset.card_union_of_disjoint hab]; omega
  have h2 := Finset.card_le_univ (a ∪ b ∪ c)
  simp only [Fintype.card_fin] at h2; omega

private theorem FiveSeven_star (a b c d : Finset (Fin 7)) (ha : a.card = 3) (hb : b.card = 3)
    (hc : c.card = 3) (hd : d.card = 3) (hab : Disjoint a b) (hac : Disjoint a c)
    (had : Disjoint a d) :
    ∃ x y : Fin 7, (x ∈ a ∨ y ∈ a) ∧ (x ∈ b ∨ y ∈ b) ∧ (x ∈ c ∨ y ∈ c) ∧ (x ∈ d ∨ y ∈ d) := by
  obtain ⟨y, hy⟩ : a.Nonempty := Finset.card_pos.mp (by omega)
  have hac4 : aᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, ha]
  have key : ∀ e : Finset (Fin 7), e.card = 3 → Disjoint a e → (aᶜ \ e).card = 1 := by
    intro e he hae
    have hsub : e ⊆ aᶜ := by
      intro x hx; simp only [Finset.mem_compl]; exact fun h => Finset.disjoint_left.mp hae h hx
    rw [Finset.card_sdiff_of_subset hsub, hac4, he]
  have hlt : ((aᶜ \ b) ∪ (aᶜ \ c) ∪ (aᶜ \ d)).card < aᶜ.card := by
    have h1 := Finset.card_union_le ((aᶜ \ b) ∪ (aᶜ \ c)) (aᶜ \ d)
    have h2 := Finset.card_union_le (aᶜ \ b) (aᶜ \ c)
    rw [key b hb hab, key c hc hac] at h2
    rw [key d hd had] at h1
    omega
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hx'
  exact ⟨x, y, Or.inr hy, Or.inl (hx'.1.1 hx), Or.inl (hx'.1.2 hx), Or.inl (hx'.2 hx)⟩

private theorem FiveSeven_four (e1 e2 e3 e4 : Finset (Fin 7)) (h1 : e1.card = 3)
    (h2 : e2.card = 3) (h3 : e3.card = 3) (h4 : e4.card = 3) :
    ∃ x y : Fin 7, (x ∈ e1 ∨ y ∈ e1) ∧ (x ∈ e2 ∨ y ∈ e2) ∧ (x ∈ e3 ∨ y ∈ e3) ∧
      (x ∈ e4 ∨ y ∈ e4) := by
  by_cases p1 : ¬Disjoint e1 e2 ∧ ¬Disjoint e3 e4
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp p1.1
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp p1.2
    exact ⟨x, y, Or.inl hx1, Or.inl hx2, Or.inr hy1, Or.inr hy2⟩
  by_cases p2 : ¬Disjoint e1 e3 ∧ ¬Disjoint e2 e4
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp p2.1
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp p2.2
    exact ⟨x, y, Or.inl hx1, Or.inr hy1, Or.inl hx2, Or.inr hy2⟩
  by_cases p3 : ¬Disjoint e1 e4 ∧ ¬Disjoint e2 e3
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp p3.1
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp p3.2
    exact ⟨x, y, Or.inl hx1, Or.inr hy1, Or.inr hy2, Or.inl hx2⟩
  rcases (by tauto : Disjoint e1 e2 ∨ Disjoint e3 e4) with d12 | d34 <;>
  rcases (by tauto : Disjoint e1 e3 ∨ Disjoint e2 e4) with d13 | d24 <;>
  rcases (by tauto : Disjoint e1 e4 ∨ Disjoint e2 e3) with d14 | d23
  · exact FiveSeven_star e1 e2 e3 e4 h1 h2 h3 h4 d12 d13 d14
  · exact (FiveSeven_tri e1 e2 e3 h1 h2 h3 d12 d13 d23).elim
  · exact (FiveSeven_tri e1 e2 e4 h1 h2 h4 d12 d14 d24).elim
  · obtain ⟨x, y, a2, a1, a3, a4⟩ := FiveSeven_star e2 e1 e3 e4 h2 h1 h3 h4 d12.symm d23 d24
    exact ⟨x, y, a1, a2, a3, a4⟩
  · exact (FiveSeven_tri e1 e3 e4 h1 h3 h4 d13 d14 d34).elim
  · obtain ⟨x, y, a3, a1, a2, a4⟩ :=
      FiveSeven_star e3 e1 e2 e4 h3 h1 h2 h4 d13.symm d23.symm d34
    exact ⟨x, y, a1, a2, a3, a4⟩
  · obtain ⟨x, y, a4, a1, a2, a3⟩ :=
      FiveSeven_star e4 e1 e2 e3 h4 h1 h2 h3 d14.symm d24.symm d34.symm
    exact ⟨x, y, a1, a2, a3, a4⟩
  · exact (FiveSeven_tri e2 e3 e4 h2 h3 h4 d23 d24 d34).elim

private theorem FiveSeven_hit (C : Finset (Finset (Fin 7)))
    (hC : C ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 3) (hcard : C.card ≤ 4) :
    ∃ x y : Fin 7, ∀ e ∈ C, x ∈ e ∨ y ∈ e := by
  obtain ⟨U, hCU, hUT, hU⟩ := Finset.exists_subsuperset_card_eq hC hcard
    (by rw [Finset.card_powersetCard]; simp; decide)
  obtain ⟨e1, he1⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  have h3 : (U.erase e1).card = 3 := by rw [Finset.card_erase_of_mem he1, hU]
  obtain ⟨e2, e3, e4, -, -, -, hE⟩ := Finset.card_eq_three.mp h3
  have hmem : ∀ e ∈ U, e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by
    intro e he
    by_cases h : e = e1
    · exact Or.inl h
    · have : e ∈ U.erase e1 := Finset.mem_erase.mpr ⟨h, he⟩
      rw [hE] at this
      simpa using Or.inr this
  have hc : ∀ e ∈ U, e.card = 3 := fun e he => (Finset.mem_powersetCard.mp (hUT he)).2
  have m2 : e2 ∈ U := Finset.mem_of_mem_erase (by rw [hE]; simp)
  have m3 : e3 ∈ U := Finset.mem_of_mem_erase (by rw [hE]; simp)
  have m4 : e4 ∈ U := Finset.mem_of_mem_erase (by rw [hE]; simp)
  obtain ⟨x, y, a1, a2, a3, a4⟩ :=
    FiveSeven_four e1 e2 e3 e4 (hc _ he1) (hc _ m2) (hc _ m3) (hc _ m4)
  refine ⟨x, y, fun e he => ?_⟩
  rcases hmem e (hCU he) with rfl | rfl | rfl | rfl <;> assumption

theorem Conjectures.TuranHypergraphs.FiveCliqueOrderSevenExact : (by
  classical
  exact
    (∀ C : Finset (Finset (Fin 5)),
      C ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      1 ≤ C.card) ∧
    (∀ C : Finset (Finset (Fin 6)),
      C ⊆ (Finset.univ : Finset (Fin 6)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      2 ≤ C.card ∧ (C.card = 2 → ∀ e1 ∈ C, ∀ e2 ∈ C, e1 ≠ e2 → Disjoint e1 e2)) ∧
    (∀ C : Finset (Finset (Fin 7)),
      C ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 7)).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      5 ≤ C.card)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro C _ hcov
    obtain ⟨e, he, -⟩ := hcov Finset.univ (Finset.mem_powersetCard.mpr ⟨subset_rfl, by simp⟩)
    exact Finset.card_pos.mpr ⟨e, he⟩
  · intro C hC hcov
    have key : ∀ v : Fin 6, ∃ e ∈ C, v ∉ e := by
      intro v
      obtain ⟨e, he, hsub⟩ := hcov (Finset.univ.erase v)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
      exact ⟨e, he, fun h => Finset.notMem_erase v _ (hsub h)⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h1 : C.card ≤ 1 := by omega
      rw [Finset.card_le_one] at h1
      obtain ⟨e0, he0, -⟩ := key 0
      obtain ⟨v, hv⟩ : e0.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (hC he0)).2]; omega)
      obtain ⟨e, he, hve⟩ := key v
      exact hve (h1 e he e0 he0 ▸ hv)
    · intro h2 e1 he1 e2 he2 hne
      by_contra hnd
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨e, he, hve⟩ := key v
      have n1 : e1 ≠ e := fun h => hve (h ▸ hv1)
      have n2 : e2 ≠ e := fun h => hve (h ▸ hv2)
      have h3 : ({e1, e2, e} : Finset (Finset (Fin 6))).card = 3 :=
        Finset.card_eq_three.mpr ⟨e1, e2, e, hne, n1, n2, rfl⟩
      have hsub : ({e1, e2, e} : Finset (Finset (Fin 6))) ⊆ C := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      omega
  · intro C hC hcov
    by_contra hlt
    obtain ⟨x, y, hxy⟩ := FiveSeven_hit C hC (by omega)
    have hT : 5 ≤ (Finset.univ \ ({x, y} : Finset (Fin 7))).card := by
      have h1 : ({x, y} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({x, y} : Finset (Fin 7)))
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hT
    obtain ⟨e, he, heS⟩ := hcov S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩)
    rcases hxy e he with h | h
    · have := hS (heS h); simp at this
    · have := hS (heS h); simp at this
