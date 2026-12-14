import Mathlib

theorem Conjectures.Goldbach.OaiDec12C16MinimumMono : (by
  classical
  exact
    ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S : Set V} {h : V → ℝ},
    let spanAt := fun (f : V → ℝ) (t : ℝ) => Submodule.span K {x ∈ S | f x ≤ t}
    let minima := fun (f : V → ℝ) (j : ℕ) => sInf {t | j < Module.finrank K (spanAt f t)}
    let disc := fun f : V → ℝ => Submodule.span K S = ⊤ ∧ ∀ t : ℝ, (f '' {x ∈ S | f x ≤ t}).Finite
    disc h →
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < Module.finrank K V), minima h i ≤ minima h j) := by
  intro K V _ _ _ _ S h spanAt minima disc hd i j hij hj
  obtain ⟨b, hb, _, hsp, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
  obtain ⟨t, ht⟩ := (b.finite_toSet.image h).bddAbove
  have heq : spanAt h t = ⊤ := by
    apply top_unique
    rw [← hd.1, ← hsp]
    exact Submodule.span_mono (fun x hx => ⟨hb hx, ht ⟨x, hx, rfl⟩⟩)
  apply le_csInf
  · refine ⟨t, ?_⟩
    change j < Module.finrank K (spanAt h t)
    rw [heq, finrank_top]
    exact hj
  intro x hx
  change j < Module.finrank K (spanAt h x) at hx
  apply csInf_le
  · obtain ⟨m, hm⟩ := (hd.2 t).bddBelow
    refine ⟨min m t, ?_⟩
    intro u hu
    change i < Module.finrank K (spanAt h u) at hu
    by_contra! hlt
    have hem : {x ∈ S | h x ≤ u} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,hu'⟩
      have mt := lt_min_iff.mp hlt
      exact (not_le.mpr mt.1) ((hm (show h x ∈ h '' {x ∈ S | h x ≤ t} from
        ⟨x, ⟨hx, hu'.trans mt.2.le⟩, rfl⟩)).trans hu')
    have hz : spanAt h u = ⊥ := by
      change Submodule.span K {x ∈ S | h x ≤ u} = ⊥
      rw [hem, Submodule.span_empty]
    rw [hz] at hu
    simp at hu
  · exact lt_of_le_of_lt hij hx
