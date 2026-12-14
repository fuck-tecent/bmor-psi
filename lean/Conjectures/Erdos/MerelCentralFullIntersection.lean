import Mathlib.Algebra.Module.Lattice.Full

theorem Conjectures.Erdos.MerelCentralFullIntersection : (∀ (R K V : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] (B : Submodule R V) [Submodule.IsFullLattice K B] (W : Submodule K V), Submodule.IsFullLattice K (B.comap (W.subtype.restrictScalars R))) := by
  classical
  intro R K V _ _ _ _ _ _ _ _ _ _ B _ W
  let L : Submodule R W := B.comap (W.subtype.restrictScalars R)
  have hfg_map : (L.map (W.subtype.restrictScalars R)).FG :=
    (Submodule.IsLattice.fg K B).of_le (Submodule.map_comap_le (W.subtype.restrictScalars R) B)
  have hfg : L.FG := by
    have heq : (L.map (W.subtype.restrictScalars R)).comap (W.subtype.restrictScalars R) = L :=
      Submodule.comap_map_eq_of_injective Subtype.val_injective L
    rw [← heq]
    obtain ⟨s, hs⟩ := hfg_map
    let t : Finset W := s.preimage Subtype.val (fun x _ y _ hxy => Subtype.val_injective hxy)
    refine ⟨t, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      have hxs : (x : V) ∈ s := Finset.mem_preimage.mp (Finset.mem_coe.mp hx)
      change (x : V) ∈ L.map (W.subtype.restrictScalars R)
      rw [← hs]
      exact Submodule.subset_span hxs
    · intro x hx
      have hxm : (x : V) ∈ Submodule.span R (s : Set V) := by
        rw [hs]
        exact hx
      have hs_mem : ∀ v ∈ s, v ∈ W := by
        intro v hv
        have hvL : v ∈ L.map (W.subtype.restrictScalars R) := by
          rw [← hs]
          exact Submodule.subset_span hv
        rcases hvL with ⟨y, _, rfl⟩
        exact y.property
      have hmap_pre : t.image Subtype.val = s := by
        ext v
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact Finset.mem_preimage.mp hy
        · intro hv
          exact ⟨⟨v, hs_mem v hv⟩, Finset.mem_preimage.mpr hv, rfl⟩
      have hspan_map :
          (Submodule.span R (t : Set W)).map (W.subtype.restrictScalars R) =
            Submodule.span R (s : Set V) := by
        rw [Submodule.map_span]
        congr 1
        change Subtype.val '' (t : Set W) = (s : Set V)
        rw [← Finset.coe_image, hmap_pre]
      have hx' : (x : V) ∈ (Submodule.span R (t : Set W)).map (W.subtype.restrictScalars R) := by
        rw [hspan_map]
        exact hxm
      rcases hx' with ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.val_injective hyx
      rwa [← hxy]
  have : Submodule.IsLattice K L := Submodule.IsLattice.of_fg K hfg
  refine { toIsLattice := this, span_eq_top := ?_ }
  rw [eq_top_iff]
  intro w _
  have hclear : ∀ v : V, ∃ r : R, r ≠ 0 ∧ r • v ∈ B := by
    intro v
    have hv : v ∈ Submodule.span K (B : Set V) := by
      rw [Submodule.IsFullLattice.span_eq_top]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro x hx
      exact ⟨1, one_ne_zero, by simpa using hx⟩
    · exact ⟨1, one_ne_zero, by simp⟩
    · intro x y _ _ hx hy
      rcases hx with ⟨r₁, hr₁, hrx⟩
      rcases hy with ⟨r₂, hr₂, hry⟩
      refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
      have h1 : r₂ • (r₁ • x) ∈ B := B.smul_mem r₂ hrx
      have h2 : r₁ • (r₂ • y) ∈ B := B.smul_mem r₁ hry
      have hsum : (r₁ * r₂) • (x + y) = r₂ • (r₁ • x) + r₁ • (r₂ • y) := by
        rw [smul_add, smul_smul, smul_smul, mul_comm r₂ r₁]
      rw [hsum]
      exact B.add_mem h1 h2
    · intro c x _ hx
      rcases hx with ⟨r, hr, hrx⟩
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      refine ⟨b * r, mul_ne_zero hb0 hr, ?_⟩
      have hbK : algebraMap R K b ≠ 0 := by
        intro h0
        exact hb0 (IsFractionRing.injective R K (by simpa using h0))
      have hmul : (b * r) • ((algebraMap R K a / algebraMap R K b) • x) = a • (r • x) := by
        rw [← algebraMap_smul K (b * r), map_mul, smul_smul, ← algebraMap_smul K a,
          ← algebraMap_smul K r, smul_smul]
        congr 1
        rw [mul_assoc, mul_comm (algebraMap R K r), ← mul_assoc, mul_div_cancel₀ _ hbK]
      rw [hmul]
      exact B.smul_mem a hrx
  obtain ⟨r, hr, hrw⟩ := hclear (w : V)
  have hrwL : r • w ∈ L := hrw
  have hrK : algebraMap R K r ≠ 0 := by
    intro h0
    exact hr (IsFractionRing.injective R K (by simpa using h0))
  have hw_eq : w = (algebraMap R K r)⁻¹ • (r • w) := by
    rw [← algebraMap_smul K r w, inv_smul_smul₀ hrK]
  rw [hw_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hrwL)
