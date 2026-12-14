import Mathlib

theorem Conjectures.Goldbach.OaiDec12C17MinimumLeOfLi : (by
  classical
  exact
    ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S : Set V} {h : V → ℝ},
    let spanAt := fun (f : V → ℝ) (t : ℝ) => Submodule.span K {x ∈ S | f x ≤ t}
    let minima := fun (f : V → ℝ) (j : ℕ) => sInf {t | j < Module.finrank K (spanAt f t)}
    let disc := fun f : V → ℝ => Submodule.span K S = ⊤ ∧ ∀ t : ℝ, (f '' {x ∈ S | f x ≤ t}).Finite
    disc h →
    ∀ {i : ℕ} {t : ℝ}
        {ι : Type*} [Fintype ι] {b : ι → V}
        (hi : i < Fintype.card ι) (hli : LinearIndependent K b)
        (hb : ∀ j, b j ∈ S) (ht : ∀ j, h (b j) ≤ t), minima h i ≤ t) := by
  intro K V _ _ _ _ S h spanAt minima disc hd i t ι _ b hi hli hb ht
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
  · change i < Module.finrank K (spanAt h t)
    have hs : Submodule.span K (Set.range b) ≤ spanAt h t := by
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨hb j, ht j⟩
    exact lt_of_lt_of_le (by simpa [finrank_span_eq_card hli] using hi) (Submodule.finrank_mono hs)
