import Mathlib

theorem Conjectures.ListEdgeColouring.ParallelCorrectedDegree : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let Par : SetE → E → SetE := fun S e => S.filter (fun f => ends f = ends e)
    (Loop → ∀ (S : SetE) e, e ∈ S → ∀ u v, ends e = s(u,v) → (Link S e).card + (Par S e).card + 1 = (Star S u).card + (Star S v).card)) := by
  classical
  intro V E _ ends SetE Loop Adj Link Star Par hl S e he u v hv
  have h1 : u ∈ ends e := by rw [hv]; exact Sym2.mem_mk_left _ _
  have h2 : v ∈ ends e := by rw [hv]; exact Sym2.mem_mk_right _ _
  have hne : u ≠ v := fun h => hl e (hv.symm ▸ (Sym2.mk_isDiag_iff.mpr h))
  have hcap : Star S u ∩ Star S v = Par S e := by
    ext f
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hf, hu⟩, _, hv'⟩
      exact ⟨hf, Sym2.eq_of_ne_mem hne hu hv' h1 h2⟩
    · rintro ⟨hf, eq⟩
      rw [eq]
      exact ⟨⟨hf, h1⟩, hf, h2⟩
  have hcup : Star S u ∪ Star S v = insert e (Link S e) := by
    ext f
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro h
      by_cases heq : f = e
      · exact Or.inl heq
      right
      rcases h with ⟨hf, hu⟩ | ⟨hf, hv'⟩
      · exact ⟨hf, Ne.symm heq, u, h1, hu⟩
      · exact ⟨hf, Ne.symm heq, v, h2, hv'⟩
    · rintro (rfl | ⟨hf, _, x, hx, hxf⟩)
      · exact Or.inl ⟨he, h1⟩
      · rw [hv] at hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Or.inl ⟨hf, hxf⟩
        · exact Or.inr ⟨hf, hxf⟩
  have hn : e ∉ Link S e := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have h := Finset.card_union_add_card_inter (Star S u) (Star S v)
  rw [hcap, hcup, Finset.card_insert_of_notMem hn] at h
  omega
