import Mathlib

theorem Conjectures.Vizing.MinimumDominationBlockReplacement : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let covers : SimpleGraph V → Finset V → Finset V → Prop :=
      fun F S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ F.Adj u v
    let minCover : SimpleGraph V → Finset V → ℕ → Prop :=
      fun F T g => IsLeast {k : ℕ | ∃ S : Finset V, S.card = k ∧ covers F S T} g
    let blocks : SimpleGraph V → Finset V → Finset V →
        (V → Finset V) → Prop :=
      fun F T Q π =>
        Q.biUnion π = T ∧
        (∀ u ∈ Q, covers F ({u} : Finset V) (π u)) ∧
        (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Disjoint (π u) (π v))
    ∀ (T Q : Finset V), covers G Q T → minCover G T Q.card →
      (∃ π : V → Finset V, blocks G T Q π) ∧
      ∀ π : V → Finset V, blocks G T Q π →
        (∀ J : Finset V, J ⊆ Q → minCover G (J.biUnion π) J.card) ∧
        ∀ X : Finset V, (Q.filter (fun u => covers G X (π u))).card ≤ X.card) := by
  classical
  intro V _ G covers minCover blocks T Q hcov hmin
  constructor
  · let owner : V → Option V := fun v =>
      if hv : v ∈ T then some (hcov v hv).choose else none
    let π : V → Finset V := fun u => T.filter (fun v => owner v = some u)
    refine ⟨π, ?_, ?_, ?_⟩
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, π]
      constructor
      · rintro ⟨_, _, hvT, _⟩
        exact hvT
      · intro hvT
        refine ⟨(hcov v hvT).choose, (hcov v hvT).choose_spec.1, hvT, ?_⟩
        simp [owner, hvT]
    · intro u _ v hv
      simp only [Finset.mem_filter, π] at hv
      rcases hv with ⟨hvT, hown⟩
      have heq : (hcov v hvT).choose = u := by
        simp [owner, hvT] at hown
        exact hown
      refine ⟨u, Finset.mem_singleton_self u, ?_⟩
      simpa [heq] using (hcov v hvT).choose_spec.2
    · intro u _ v _ huv
      rw [Finset.disjoint_left]
      intro x hxu hxv
      simp only [Finset.mem_filter, π] at hxu hxv
      have : some u = some v := hxu.2.symm.trans hxv.2
      exact huv (Option.some.inj this)
  · intro π hπ
    rcases hπ with ⟨hbi, hcovπ, _⟩
    have hminJ : ∀ J : Finset V, J ⊆ Q → minCover G (J.biUnion π) J.card := by
      intro J hJQ
      refine ⟨⟨J, rfl, ?_⟩, ?_⟩
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨u, huJ, hvu⟩
        obtain ⟨u', hu's, hu'adj⟩ := hcovπ u (hJQ huJ) v hvu
        rw [Finset.mem_singleton] at hu's
        subst hu's
        exact ⟨u', huJ, hu'adj⟩
      · rintro k ⟨S, rfl, hS⟩
        let S' : Finset V := S ∪ (Q \ J)
        have hS' : covers G S' T := by
          intro v hvT
          rw [← hbi] at hvT
          rcases Finset.mem_biUnion.mp hvT with ⟨u, huQ, hvu⟩
          by_cases huJ : u ∈ J
          · obtain ⟨w, hwS, hwv⟩ := hS v (Finset.mem_biUnion.mpr ⟨u, huJ, hvu⟩)
            exact ⟨w, Finset.mem_union_left _ hwS, hwv⟩
          · obtain ⟨u', hu's, hu'adj⟩ := hcovπ u huQ v hvu
            rw [Finset.mem_singleton] at hu's
            subst hu's
            exact ⟨u', Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huQ, huJ⟩), hu'adj⟩
        have hQle : Q.card ≤ S'.card := hmin.2 ⟨S', rfl, hS'⟩
        have hS'le : S'.card ≤ S.card + (Q \ J).card := Finset.card_union_le S (Q \ J)
        have hsdiff : (Q \ J).card + J.card = Q.card := Finset.card_sdiff_add_card_eq_card hJQ
        omega
    refine ⟨hminJ, ?_⟩
    intro X
    let J : Finset V := Q.filter (fun u => covers G X (π u))
    have hJQ : J ⊆ Q := Finset.filter_subset _ Q
    have hXcov : covers G X (J.biUnion π) := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨u, huJ, hvu⟩
      exact (Finset.mem_filter.mp huJ).2 v hvu
    exact (hminJ J hJQ).2 ⟨X, rfl, hXcov⟩
