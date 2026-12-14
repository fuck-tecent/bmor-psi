import Mathlib

theorem Conjectures.Tfc.SingleFibreContinuation : (by
    classical
    exact
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (T : Type) [TopologicalSpace T] [T2Space T] [ConnectedSpace T]
      (π : X → T) (a : T),
    Continuous π → IsOpenMap π →
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn π U) →
    (∃! x, π x = a) → ∀ t : T, ∃! x, π x = t) := by
  classical
  intro X _ _ _ T _ _ _ π a hcont hopen hloc ha
  let S : Set T := {t : T | ∃! x : X, π x = t}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    rcases ht with ⟨x₀, hx₀, huniq⟩
    rcases hloc x₀ with ⟨U, hU_open, hx₀U, hU_inj⟩
    have hK_closed : IsClosed Uᶜ := hU_open.isClosed_compl
    have hK_compact : IsCompact Uᶜ := hK_closed.isCompact
    have hπK_closed : IsClosed (π '' Uᶜ) := (hK_compact.image hcont).isClosed
    have hπU_open : IsOpen (π '' U) := hopen U hU_open
    let V : Set T := π '' U \ π '' Uᶜ
    have hV_open : IsOpen V := hπU_open.sdiff hπK_closed
    have htV : t ∈ V := by
      refine ⟨⟨x₀, hx₀U, hx₀⟩, ?_⟩
      rintro ⟨y, hyUc, hy⟩
      exact hyUc (huniq y hy ▸ hx₀U)
    have hVS : V ⊆ S := by
      rintro s ⟨⟨x, hxU, hxs⟩, hsK⟩
      refine ⟨x, hxs, ?_⟩
      intro y hys
      have hyU : y ∈ U := by
        by_contra hyUc
        exact hsK ⟨y, hyUc, hys⟩
      exact hU_inj hyU hxU (hys.trans hxs.symm)
    exact Filter.mem_of_superset (hV_open.mem_nhds htV) hVS
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    by_cases hrange : t ∈ Set.range π
    · rcases hrange with ⟨x₁, hx₁⟩
      have hex₂ : ∃ x₂ : X, π x₂ = t ∧ x₂ ≠ x₁ := by
        by_contra hnone
        push Not at hnone
        exact ht ⟨x₁, hx₁, hnone⟩
      rcases hex₂ with ⟨x₂, hx₂, hne⟩
      rcases t2_separation hne with ⟨U₂, U₁, hU₂_open, hU₁_open, hx₂U₂, hx₁U₁, hdisj⟩
      let V : Set T := π '' U₁ ∩ π '' U₂
      have hV_open : IsOpen V := (hopen U₁ hU₁_open).inter (hopen U₂ hU₂_open)
      have htV : t ∈ V := ⟨⟨x₁, hx₁U₁, hx₁⟩, ⟨x₂, hx₂U₂, hx₂⟩⟩
      have hVSc : V ⊆ Sᶜ := by
        rintro s ⟨⟨y₁, hy₁U₁, hy₁s⟩, ⟨y₂, hy₂U₂, hy₂s⟩⟩ hs
        rcases hs with ⟨z, _, hz⟩
        have heq : y₁ = y₂ := (hz y₁ hy₁s).trans (hz y₂ hy₂s).symm
        exact Set.disjoint_left.mp hdisj hy₂U₂ (heq ▸ hy₁U₁)
      exact Filter.mem_of_superset (hV_open.mem_nhds htV) hVSc
    · have hr_closed : IsClosed (Set.range π) := by
        rw [← Set.image_univ]
        exact (isCompact_univ.image hcont).isClosed
      have hV_open : IsOpen (Set.range π)ᶜ := hr_closed.isOpen_compl
      have hVSc : (Set.range π)ᶜ ⊆ Sᶜ := by
        rintro s hs ⟨x, hx, _⟩
        exact hs ⟨x, hx⟩
      exact Filter.mem_of_superset (hV_open.mem_nhds hrange) hVSc
  have hS_univ : S = Set.univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left (Set.Nonempty.ne_empty ⟨a, ha⟩)
  intro t
  have : t ∈ S := hS_univ ▸ Set.mem_univ t
  exact this
