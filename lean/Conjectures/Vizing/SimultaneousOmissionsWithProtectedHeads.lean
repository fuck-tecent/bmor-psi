import Mathlib

theorem Conjectures.Vizing.SimultaneousOmissionsWithProtectedHeads : (by
  classical
  exact
    ∀ (V Λ : Type) [Fintype V] [Fintype Λ] (J : SimpleGraph V)
        (R O A : V → Finset Λ) (E : V → Finset (Λ × Λ)),
    let agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
    (∀ v, (O v).Nonempty ∧ O v ⊆ R v) →
    (∀ v w, J.Adj v w → agrees (R v) (O v) (R w) (O w)) →
    (∀ v, (∃ w, J.Adj v w) ∨ ∃ i ∈ O v, i ∈ A v) →
    (∀ v, ∃ rank : Λ → ℕ, ∀ e ∈ E v,
      e.1 ∈ O v ∧ e.1 ∈ A v ∧ e.2 ∈ R v ∧ rank e.1 < rank e.2) →
    ∃ o : V → Λ, ∀ v, o v ∈ O v ∧ (∀ e ∈ E v, o v ≠ e.2) ∧
      (o v ∈ A v ∨ ∃ w, J.Adj v w ∧ o v ∈ R w ∧ o v ≠ o w)) := by
  classical
  intro V Λ _ _ J R O A E agrees hO hAdj hCov hRank
  let good (S : Finset V) (o : V → Λ) : Prop :=
    ∀ v ∈ S, o v ∈ O v ∧ (∀ e ∈ E v, o v ≠ e.2) ∧
      (o v ∈ A v ∨ ∃ w ∈ S, J.Adj v w ∧ o v ∈ R w ∧ o v ≠ o w)
  let S₀ : Finset V := Finset.univ.filter (fun v => ∃ i ∈ O v, i ∈ A v)
  have hS₀_choose : ∀ v : V, ∃ x : Λ,
      (v ∈ S₀ → x ∈ O v ∧ x ∈ A v ∧ ∀ e ∈ E v, x ≠ e.2) := by
    intro v
    by_cases hv : v ∈ S₀
    · have hex : ∃ i ∈ O v, i ∈ A v := (Finset.mem_filter.mp hv).2
      have hH_ne : (O v ∩ A v).Nonempty := by
        rcases hex with ⟨i, hiO, hiA⟩
        exact ⟨i, Finset.mem_inter.mpr ⟨hiO, hiA⟩⟩
      rcases hRank v with ⟨rank, hrank⟩
      obtain ⟨x, hxH, hxmin⟩ := Finset.exists_min_image (O v ∩ A v) rank hH_ne
      have hxO : x ∈ O v := (Finset.mem_inter.mp hxH).1
      have hxA : x ∈ A v := (Finset.mem_inter.mp hxH).2
      refine ⟨x, fun _ => ⟨hxO, hxA, fun e he hxe => ?_⟩⟩
      have he_prop := hrank e he
      have he1H : e.1 ∈ O v ∩ A v := Finset.mem_inter.mpr ⟨he_prop.1, he_prop.2.1⟩
      have hle : rank x ≤ rank e.1 := hxmin e.1 he1H
      have hlt : rank e.1 < rank x := by simpa [hxe] using he_prop.2.2.2
      exact absurd hlt (not_lt_of_ge hle)
    · exact ⟨(hO v).1.choose, fun h => absurd h hv⟩
  let o₀ : V → Λ := fun v => (hS₀_choose v).choose
  have hgood₀ : good S₀ o₀ := by
    intro v hv
    have hspec := (hS₀_choose v).choose_spec hv
    exact ⟨hspec.1, hspec.2.2, Or.inl hspec.2.1⟩
  have hE_empty_of_not_mem : ∀ v : V, v ∉ S₀ → ∀ e ∈ E v, False := by
    intro v hv e he
    rcases hRank v with ⟨_, hrank⟩
    have he_prop := hrank e he
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e.1, he_prop.1, he_prop.2.1⟩)
  have hind : ∀ (k : ℕ) (S : Finset V) (o : V → Λ),
      (Finset.univ \ S).card = k → S₀ ⊆ S → good S o →
      ∃ o' : V → Λ, good Finset.univ o' := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S o hk hS0 hgood
      by_cases hk0 : k = 0
      · subst hk0
        have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hk
        have hSuniv : S = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          by_contra hv
          have : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          rw [hemp] at this
          simp at this
        rw [hSuniv] at hgood
        exact ⟨o, hgood⟩
      · have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨u, hu_sdiff⟩
        have hu : u ∉ S := (Finset.mem_sdiff.mp hu_sdiff).2
        have hu0 : u ∉ S₀ := fun h => hu (hS0 h)
        have hEu : ∀ e ∈ E u, False := hE_empty_of_not_mem u hu0
        by_cases hnbr : ∃ w ∈ S, J.Adj u w
        · rcases hnbr with ⟨w, hwS, huw⟩
          have hwO : o w ∈ O w := (hgood w hwS).1
          have hwu_ne : w ≠ u := fun h => hu (h ▸ hwS)
          obtain ⟨i, hiO, hiRw, hine⟩ := (hAdj u w huw).2.1 (o w) hwO
          let S₁ : Finset V := insert u S
          let o₁ : V → Λ := Function.update o u i
          have hS0₁ : S₀ ⊆ S₁ := hS0.trans (Finset.subset_insert u S)
          have hgood₁ : good S₁ o₁ := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hvS
            · refine ⟨?_, fun e he => False.elim (hEu e he), Or.inr ?_⟩
              · simpa [o₁] using hiO
              · refine ⟨w, Finset.mem_insert_of_mem hwS, huw, ?_, ?_⟩
                · simpa [o₁] using hiRw
                · simp [o₁, hwu_ne, hine]
            · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
              have hv_old := hgood v hvS
              refine ⟨by simpa [o₁, hvu] using hv_old.1,
                by simpa [o₁, hvu] using hv_old.2.1, ?_⟩
              rcases hv_old.2.2 with hvA | ⟨w', hw'S, hvw', hvoR, hvone⟩
              · exact Or.inl (by simpa [o₁, hvu] using hvA)
              · have hw'u : w' ≠ u := fun h => hu (h ▸ hw'S)
                exact Or.inr ⟨w', Finset.mem_insert_of_mem hw'S, hvw',
                  by simpa [o₁, hvu] using hvoR,
                  by simpa [o₁, hvu, hw'u] using hvone⟩
          have hlt : (Finset.univ \ S₁).card < k := by
            rw [← hk]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert u S), ?_⟩
            intro heq
            have hu1 : u ∈ Finset.univ \ S₁ := heq ▸ hu_sdiff
            exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_insert_self u S)
          exact ih (Finset.univ \ S₁).card hlt S₁ o₁ rfl hS0₁ hgood₁
        · push_neg at hnbr
          have hu_adj : ∃ w, J.Adj u w := by
            rcases hCov u with h | h
            · exact h
            · exact False.elim (hu0 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
          rcases hu_adj with ⟨w, huw⟩
          have hw : w ∉ S := fun hwS => hnbr w hwS huw
          have hw0 : w ∉ S₀ := fun h => hw (hS0 h)
          have hEw : ∀ e ∈ E w, False := hE_empty_of_not_mem w hw0
          have huw_ne : u ≠ w := J.ne_of_adj huw
          have hwu_ne : w ≠ u := huw_ne.symm
          obtain ⟨i, hiO, hiRw, j, hjO, hjRu, hij⟩ := (hAdj u w huw).1
          let S₁ : Finset V := insert w (insert u S)
          let o₁ : V → Λ := Function.update (Function.update o u i) w j
          have hS0₁ : S₀ ⊆ S₁ := hS0.trans ((Finset.subset_insert u S).trans (Finset.subset_insert w _))
          have hgood₁ : good S₁ o₁ := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · refine ⟨by simpa [o₁] using hjO, fun e he => False.elim (hEw e he), Or.inr ?_⟩
              refine ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self u S), huw.symm,
                by simpa [o₁] using hjRu, ?_⟩
              simp [o₁, huw_ne, hij.symm]
            · rcases Finset.mem_insert.mp hv' with rfl | hvS
              · refine ⟨by simpa [o₁, huw_ne] using hiO, fun e he => False.elim (hEu e he), Or.inr ?_⟩
                refine ⟨w, Finset.mem_insert_self w _, huw,
                  by simpa [o₁, huw_ne] using hiRw, ?_⟩
                simp [o₁, huw_ne, hij]
              · have hvu : v ≠ u := fun h => hu (h ▸ hvS)
                have hvw : v ≠ w := fun h => hw (h ▸ hvS)
                have hv_old := hgood v hvS
                refine ⟨by simpa [o₁, hvw, hvu] using hv_old.1,
                  by simpa [o₁, hvw, hvu] using hv_old.2.1, ?_⟩
                rcases hv_old.2.2 with hvA | ⟨w', hw'S, hvw', hvoR, hvone⟩
                · exact Or.inl (by simpa [o₁, hvw, hvu] using hvA)
                · have hw'u : w' ≠ u := fun h => hu (h ▸ hw'S)
                  have hw'w : w' ≠ w := fun h => hw (h ▸ hw'S)
                  exact Or.inr ⟨w', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw'S), hvw',
                    by simpa [o₁, hvw, hvu] using hvoR,
                    by simpa [o₁, hvw, hvu, hw'w, hw'u] using hvone⟩
          have hlt : (Finset.univ \ S₁).card < k := by
            rw [← hk]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl
              ((Finset.subset_insert u S).trans (Finset.subset_insert w _)), ?_⟩
            intro heq
            have hu1 : u ∈ Finset.univ \ S₁ := heq ▸ hu_sdiff
            exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self u S))
          exact ih (Finset.univ \ S₁).card hlt S₁ o₁ rfl hS0₁ hgood₁
  obtain ⟨o_final, ho_final⟩ := hind (Finset.univ \ S₀).card S₀ o₀ rfl Finset.Subset.rfl hgood₀
  refine ⟨o_final, fun v => ?_⟩
  have hv := ho_final v (Finset.mem_univ v)
  refine ⟨hv.1, hv.2.1, ?_⟩
  rcases hv.2.2 with hA | ⟨w, _, hvw, hR, hne⟩
  · exact Or.inl hA
  · exact Or.inr ⟨w, hvw, hR, hne⟩
