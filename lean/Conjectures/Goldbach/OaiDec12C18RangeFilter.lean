import Mathlib

theorem Conjectures.Goldbach.OaiDec12C18RangeFilter : (by
  classical
  exact
    ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S : Set V} {h : V → ℝ},
    let spanAt := fun (f : V → ℝ) (t : ℝ) => Submodule.span K {x ∈ S | f x ≤ t}
    let minima := fun (f : V → ℝ) (j : ℕ) => sInf {t | j < Module.finrank K (spanAt f t)}
    let disc := fun f : V → ℝ => Submodule.span K S = ⊤ ∧ ∀ t : ℝ, (f '' {x ∈ S | f x ≤ t}).Finite
    disc h →
    ∀ (t : ℝ), (Finset.range (Module.finrank K V)).filter (fun i => minima h i ≤ t) =
          Finset.range (Module.finrank K (spanAt h t))) := by
  intro K V _ _ _ _ S h spanAt minima disc hd t
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi,hmin⟩
    by_contra! hr
    let M := insert (t+1) ((h '' {x ∈ S | h x ≤ t+1}) ∩ Set.Ioi t)
    have hfin : M.Finite := ((hd.2 (t+1)).inter_of_left _).insert _
    obtain ⟨u, hu, hleast⟩ := hfin.isCompact.exists_isLeast ⟨t+1, Set.mem_insert _ _⟩
    have htu : t < u := by
      rcases Set.mem_insert_iff.mp hu with rfl | hh
      · linarith
      · exact hh.2
    have hu1 : u ≤ t+1 := hleast (Set.mem_insert _ _)
    apply (not_lt_of_ge hmin) (lt_of_lt_of_le htu ?_)
    obtain ⟨b, hb, _, hsp, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
    obtain ⟨T, ht⟩ := (b.finite_toSet.image h).bddAbove
    have heq : spanAt h T = ⊤ := by
      apply top_unique
      rw [← hd.1, ← hsp]
      exact Submodule.span_mono (fun x hx => ⟨hb hx, ht ⟨x, hx, rfl⟩⟩)
    apply le_csInf
    · refine ⟨T, ?_⟩
      change i < Module.finrank K (spanAt h T)
      rw [heq, finrank_top]
      exact hi
    intro y hy
    change i < Module.finrank K (spanAt h y) at hy
    by_contra! hyu
    have hs : spanAt h y ≤ spanAt h t := by
      apply Submodule.span_mono
      rintro x ⟨hx, hxy⟩
      refine ⟨hx, ?_⟩
      by_contra! htx
      have hmem : h x ∈ M := Set.mem_insert_of_mem _ ⟨⟨x, ⟨hx, hxy.trans (hyu.le.trans hu1)⟩, rfl⟩, htx⟩
      exact (not_le.mpr hyu) ((hleast hmem).trans hxy)
    exact (not_lt_of_ge hr) (hy.trans_le (Submodule.finrank_mono hs))
  · intro hi
    refine ⟨hi.trans_le (Submodule.finrank_le _), ?_⟩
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
    · exact hi
