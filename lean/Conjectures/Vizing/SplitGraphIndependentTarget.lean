import Mathlib

theorem Conjectures.Vizing.SplitGraphIndependentTarget : (by
  classical
  exact (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let covers : SimpleGraph V → Finset V → Finset V → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minCover : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset V, S.card = k ∧ covers F S T} g
    ∀ (C I : Finset V) (g : ℕ),
      Nonempty V → Disjoint C I → C ∪ I = Finset.univ →
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) →
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      minCover G Finset.univ g →
      ∃ U : Finset V, (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) ∧ minCover G U g) ∧
    (∀ (m : ℕ), 1 ≤ m →
      let A := Fin (2 * m)
      let B := {s : Finset A // s.card = m + 1}
      let V := A ⊕ B
    let covers : SimpleGraph V → Finset V → Finset V → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minCover : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset V, S.card = k ∧ covers F S T} g
    let pack : SimpleGraph V → Finset V → Prop :=
      fun F P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ x, (x = u ∨ F.Adj x u) ∧ (x = v ∨ F.Adj x v)
    let maxPack : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T q => IsGreatest
        {k : ℕ | ∃ S : Finset V, S ⊆ T ∧ S.card = k ∧ pack F S} q
    ∀ G : SimpleGraph V,
      (∀ u v : A, u ≠ v → G.Adj (Sum.inl u) (Sum.inl v)) →
      (∀ u v : B, ¬ G.Adj (Sum.inr u) (Sum.inr v)) →
      (∀ (a : A) (s : B), (G.Adj (Sum.inl a) (Sum.inr s) ↔ a ∈ s.val)) →
      minCover G Finset.univ m ∧ maxPack G Finset.univ 1)) := by
  classical
  constructor
  · intro V _ G covers minCover C I g hneV hdisj hunion hC hI hmin
    have hmem_or : ∀ v : V, v ∈ C ∨ v ∈ I := by
      intro v
      have : v ∈ C ∪ I := by rw [hunion]; exact Finset.mem_univ v
      exact Finset.mem_union.mp this
    let I₁ : Finset V := I.filter (fun v => ∃ u ∈ C, G.Adj u v)
    by_cases hI₁ : I₁.Nonempty
    · refine ⟨I, hI, ?_, ?_⟩
      · rcases hmin.1 with ⟨S, hScard, hScov⟩
        exact ⟨S, hScard, fun v _ => hScov v (Finset.mem_univ v)⟩
      · rintro k ⟨S, rfl, hScov⟩
        let f : V → V := fun v =>
          if hv : v ∈ I₁ then ((Finset.mem_filter.mp hv).2).choose else v
        let S' : Finset V := S.image f
        have hS'_le : S'.card ≤ S.card := Finset.card_image_le
        have hC_hit : ∃ c ∈ S', c ∈ C := by
          rcases hI₁ with ⟨v₀, hv₀⟩
          have hv₀I : v₀ ∈ I := (Finset.mem_filter.mp hv₀).1
          obtain ⟨x, hxS, hxv⟩ := hScov v₀ hv₀I
          rcases hmem_or x with hxC | hxI
          · have hxnotI₁ : x ∉ I₁ := fun h =>
              Finset.disjoint_left.mp hdisj hxC (Finset.mem_filter.mp h).1
            refine ⟨x, ?_, hxC⟩
            have hfx : f x = x := by simp [f, hxnotI₁]
            rw [← hfx]
            exact Finset.mem_image_of_mem f hxS
          · have hxeq : x = v₀ := by
              rcases hxv with h | h
              · exact h
              · exact False.elim (hI x hxI v₀ hv₀I h)
            subst hxeq
            refine ⟨f x, Finset.mem_image_of_mem f hxS, ?_⟩
            simp only [f, hv₀, dif_pos]
            exact ((Finset.mem_filter.mp hv₀).2).choose_spec.1
        have hS'_cov : covers G S' Finset.univ := by
          intro w _
          rcases hmem_or w with hwC | hwI
          · rcases hC_hit with ⟨c, hcS', hcC⟩
            by_cases hcw : c = w
            · exact ⟨c, hcS', Or.inl hcw⟩
            · exact ⟨c, hcS', Or.inr (hC c hcC w hwC hcw)⟩
          · obtain ⟨x, hxS, hxw⟩ := hScov w hwI
            rcases hmem_or x with hxC | hxI
            · have hxnotI₁ : x ∉ I₁ := fun h =>
                Finset.disjoint_left.mp hdisj hxC (Finset.mem_filter.mp h).1
              have hfx : f x = x := by simp [f, hxnotI₁]
              exact ⟨x, hfx ▸ Finset.mem_image_of_mem f hxS, hxw⟩
            · have hxeq : x = w := by
                rcases hxw with h | h
                · exact h
                · exact False.elim (hI x hxI w hwI h)
              subst hxeq
              by_cases hxI₁ : x ∈ I₁
              · refine ⟨f x, Finset.mem_image_of_mem f hxS, Or.inr ?_⟩
                simp only [f, hxI₁, dif_pos]
                exact ((Finset.mem_filter.mp hxI₁).2).choose_spec.2
              · have hfx : f x = x := by simp [f, hxI₁]
                exact ⟨x, hfx ▸ Finset.mem_image_of_mem f hxS, Or.inl rfl⟩
        have hgle : g ≤ S'.card := hmin.2 ⟨S', rfl, hS'_cov⟩
        omega
    · have hno_edge : ∀ v ∈ I, ∀ u ∈ C, ¬ G.Adj u v := by
        intro v hvI u huC huv
        exact hI₁ ⟨v, Finset.mem_filter.mpr ⟨hvI, u, huC, huv⟩⟩
      by_cases hCne : C.Nonempty
      · rcases hCne with ⟨c₀, hc₀C⟩
        let U : Finset V := insert c₀ I
        refine ⟨U, ?_, ?_, ?_⟩
        · intro u huU v hvU
          rcases Finset.mem_insert.mp huU with rfl | huI
          · rcases Finset.mem_insert.mp hvU with rfl | hvI
            · exact G.loopless.irrefl _
            · exact hno_edge v hvI u hc₀C
          · rcases Finset.mem_insert.mp hvU with rfl | hvI
            · intro h; exact hno_edge u huI v hc₀C h.symm
            · exact hI u huI v hvI
        · rcases hmin.1 with ⟨S, hScard, hScov⟩
          exact ⟨S, hScard, fun v _ => hScov v (Finset.mem_univ v)⟩
        · rintro k ⟨S, rfl, hScov⟩
          obtain ⟨x₀, hx₀S, hx₀c⟩ := hScov c₀ (Finset.mem_insert_self c₀ I)
          have hx₀C : x₀ ∈ C := by
            rcases hmem_or x₀ with h | hx₀I
            · exact h
            · rcases hx₀c with rfl | hadj
              · exact False.elim (Finset.disjoint_left.mp hdisj hc₀C hx₀I)
              · exact False.elim (hno_edge x₀ hx₀I c₀ hc₀C hadj.symm)
          have hSall : covers G S Finset.univ := by
            intro w _
            rcases hmem_or w with hwC | hwI
            · by_cases hxw : x₀ = w
              · exact ⟨x₀, hx₀S, Or.inl hxw⟩
              · exact ⟨x₀, hx₀S, Or.inr (hC x₀ hx₀C w hwC hxw)⟩
            · exact hScov w (Finset.mem_insert_of_mem hwI)
          exact hmin.2 ⟨S, rfl, hSall⟩
      · have hCemp : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
        have hIuniv : I = Finset.univ := by simpa [hCemp] using hunion
        refine ⟨I, hI, ?_⟩
        rw [hIuniv]
        exact hmin
  · intro m hm A B V covers minCover pack maxPack G hA hB hAB
    constructor
    · refine ⟨?_, ?_⟩
      · let F : Finset A := Finset.univ.filter (fun a : A => a.val < m)
        have hFcard : F.card = m := by
          rw [← Finset.card_fin m]
          refine Finset.card_bij (fun (a : A) ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i _
            exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
        let S : Finset V := F.image Sum.inl
        have hScard : S.card = m := by
          rw [Finset.card_image_of_injective F Sum.inl_injective, hFcard]
        refine ⟨S, hScard, ?_⟩
        intro z _
        cases z with
        | inl a =>
          let a₀ : A := ⟨0, by omega⟩
          have ha₀F : a₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a₀]; omega⟩
          by_cases h0 : a₀ = a
          · exact ⟨Sum.inl a₀, Finset.mem_image_of_mem Sum.inl ha₀F, Or.inl (by rw [h0])⟩
          · exact ⟨Sum.inl a₀, Finset.mem_image_of_mem Sum.inl ha₀F, Or.inr (hA a₀ a h0)⟩
        | inr s =>
          have hinter : (s.val ∩ F).Nonempty := by
            by_contra hemp
            have hdisj : Disjoint s.val F := Finset.disjoint_iff_inter_eq_empty.mpr
              (Finset.not_nonempty_iff_eq_empty.mp hemp)
            have hle : (s.val ∪ F).card ≤ Fintype.card A := Finset.card_le_univ _
            rw [Finset.card_union_of_disjoint hdisj, s.property, hFcard, Fintype.card_fin] at hle
            omega
          rcases hinter with ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          exact ⟨Sum.inl a, Finset.mem_image_of_mem Sum.inl ha.2, Or.inr ((hAB a s).mpr ha.1)⟩
      · rintro k ⟨S, rfl, hScov⟩
        by_contra hlt
        push_neg at hlt
        let SA : Finset A := Finset.univ.filter (fun a : A => Sum.inl a ∈ S)
        let SB : Finset B := Finset.univ.filter (fun s : B => Sum.inr s ∈ S)
        have hsum_card : SA.card + SB.card = S.card := by
          have hdisj : Disjoint (SA.image Sum.inl) (SB.image Sum.inr) := by
            rw [Finset.disjoint_left]
            intro x hxA hxB
            rcases Finset.mem_image.mp hxA with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hxB with ⟨_, _, h⟩
            cases h
          have hunion : SA.image Sum.inl ∪ SB.image Sum.inr = S := by
            ext x
            cases x with
            | inl a => simp [SA]
            | inr s => simp [SB]
          rw [← hunion, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective]
        let K : Finset A := Finset.univ \ SA
        have hKcard : K.card + SA.card = 2 * m := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ SA)
          simpa [K, A, Fintype.card_fin] using this
        let T : Finset (Finset A) := K.powersetCard (m + 1)
        have hTcard : T.card = K.card.choose (m + 1) := Finset.card_powersetCard (m + 1) K
        have hTsub : T ⊆ SB.image Subtype.val := by
          intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨hsK, hscard⟩
          refine Finset.mem_image.mpr ⟨⟨s, hscard⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨u, huS, huadj⟩ := hScov (Sum.inr ⟨s, hscard⟩) (Finset.mem_univ _)
          cases u with
          | inl a =>
            rcases huadj with h | hadj
            · cases h
            · have ha_s : a ∈ s := (hAB a ⟨s, hscard⟩).mp hadj
              have ha_K : a ∈ K := hsK ha_s
              have ha_nSA : a ∉ SA := (Finset.mem_sdiff.mp ha_K).2
              exact False.elim (ha_nSA (Finset.mem_filter.mpr ⟨Finset.mem_univ a, huS⟩))
          | inr s' =>
            rcases huadj with h | hadj
            · cases h; exact huS
            · exact False.elim (hB s' ⟨s, hscard⟩ hadj)
        have hTleSB : T.card ≤ SB.card := (Finset.card_le_card hTsub).trans Finset.card_image_le
        have hch : m - SA.card ≤ K.card.choose (m + 1) := by
          by_cases hSA : SA.card = m - 1
          · have hKe : K.card = m + 1 := by omega
            rw [hKe, Nat.choose_self]
            omega
          · have hKge : m + 2 ≤ K.card := by omega
            have h1 : (m + 2).choose (m + 1) ≤ K.card.choose (m + 1) :=
              Nat.choose_le_choose (m + 1) hKge
            have h2 : (m + 2).choose (m + 1) = m + 2 := by
              rw [show m + 2 = (m + 1) + 1 by omega, Nat.choose_succ_self_right]
            omega
        omega
    · refine ⟨?_, ?_⟩
      · refine ⟨{Sum.inl ⟨0, by omega⟩}, Finset.subset_univ _, Finset.card_singleton _, ?_⟩
        intro u hu v hv huv
        rw [Finset.mem_singleton] at hu hv
        exact absurd (hu.trans hv.symm) huv
      · rintro k ⟨P, _, rfl, hPpack⟩
        refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
        by_contra hxy
        apply hPpack x hx y hy hxy
        cases x with
        | inl a₁ =>
          cases y with
          | inl a₂ =>
            have ha : a₁ ≠ a₂ := fun h => hxy (by rw [h])
            exact ⟨Sum.inl a₁, Or.inl rfl, Or.inr (hA a₁ a₂ ha)⟩
          | inr s =>
            have hs_ne : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; omega)
            rcases hs_ne with ⟨a', ha'⟩
            by_cases ha : a' = a₁
            · exact ⟨Sum.inl a', Or.inl (by rw [ha]), Or.inr ((hAB a' s).mpr ha')⟩
            · exact ⟨Sum.inl a', Or.inr (hA a' a₁ ha), Or.inr ((hAB a' s).mpr ha')⟩
        | inr s₁ =>
          cases y with
          | inl a₂ =>
            have hs_ne : s₁.val.Nonempty := Finset.card_pos.mp (by rw [s₁.property]; omega)
            rcases hs_ne with ⟨a', ha'⟩
            by_cases ha : a' = a₂
            · exact ⟨Sum.inl a', Or.inr ((hAB a' s₁).mpr ha'), Or.inl (by rw [ha])⟩
            · exact ⟨Sum.inl a', Or.inr ((hAB a' s₁).mpr ha'), Or.inr (hA a' a₂ ha)⟩
          | inr s₂ =>
            have hinter : (s₁.val ∩ s₂.val).Nonempty := by
              by_contra hemp
              have hdisj : Disjoint s₁.val s₂.val := Finset.disjoint_iff_inter_eq_empty.mpr
                (Finset.not_nonempty_iff_eq_empty.mp hemp)
              have hle : (s₁.val ∪ s₂.val).card ≤ Fintype.card A := Finset.card_le_univ _
              rw [Finset.card_union_of_disjoint hdisj, s₁.property, s₂.property, Fintype.card_fin] at hle
              omega
            rcases hinter with ⟨a', ha'⟩
            rw [Finset.mem_inter] at ha'
            exact ⟨Sum.inl a', Or.inr ((hAB a' s₁).mpr ha'.1), Or.inr ((hAB a' s₂).mpr ha'.2)⟩
