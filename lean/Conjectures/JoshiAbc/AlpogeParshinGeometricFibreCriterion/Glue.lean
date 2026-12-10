import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.Spec

/-! Glue lemmas shared by the blocks. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ParshinFibre

/-- Proper over a noetherian ring gives local finite presentation. -/
theorem lfp_of_proper {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [IsProper f] : LocallyOfFinitePresentation f :=
  inferInstance

/-- Every point of `X` lies under a geometric point (alg. closure of its residue field). -/
theorem exists_geometric_point {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (y : X) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (o : Spec (.of k) ⟶ Spec (.of A))
      (y' : ↥(pullback f o)), pullback.fst f o y' = y := by
  let k := AlgebraicClosure (X.residueField y)
  let g : Spec (.of k) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField y) k)) ≫ X.fromSpecResidueField y
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g ≫ f) y s
    (by
      change f y = f (X.fromSpecResidueField y _)
      rw [Scheme.fromSpecResidueField_apply])
  exact ⟨k, inferInstance, inferInstance, g ≫ f, z, hz⟩

end ParshinFibre

namespace ParshinFibre

/-- Flatness gives going-down: every point of `X` is a specialization of a point of the
generic fibre. -/
theorem exists_generic_generization {E A : Type} [Field E] [CommRing A] [IsDomain A]
    [Algebra A E] [IsFractionRing A E] {C X : Scheme.{0}} (t : C ⟶ Spec (.of E))
    (f : X ⟶ Spec (.of A)) (i : C ⟶ X) (hc : Cart t f i) [Flat f] (y : X) :
    ∃ c : C, i c ⤳ y := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have : Flat (hV.fromSpec ≫ f) := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV.fromSpec ≫ f)
  have hfl : φ.hom.Flat := by
    rw [← HasRingHomProperty.Spec_iff (P := @Flat), hφ]; infer_instance
  obtain ⟨q, rfl⟩ : y ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hyV
  have h1 : f (hV.fromSpec q) = Spec.map φ q := by rw [← Scheme.Hom.comp_apply, hφ]
  let g0 : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hsp : g0 ⤳ PrimeSpectrum.comap φ.hom q :=
    (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨q0, hq', hq'eq⟩ := RingHom.Flat.generalizingMap_comap hfl hsp
  let q' : ↥(Spec Γ(X, V)) := q0
  have hη : f (hV.fromSpec q') = g0 := by
    have h2 : f (hV.fromSpec q') = Spec.map φ q' := by rw [← Scheme.Hom.comp_apply, hφ]
    rw [h2]; exact hq'eq
  let g := Spec.map (CommRingCat.ofHom (algebraMap A E))
  have hg : ∀ s, g s = g0 := by
    intro s
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap A E) s.asIdeal = ⊥
    have := s.isPrime
    rw [Ideal.eq_bot_of_prime s.asIdeal]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective A E)
  have hmem : hV.fromSpec q' ∈ Set.range (pullback.fst f g) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨IsLocalRing.closedPoint E, (hg _).trans hη.symm⟩
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨c, hcz⟩ : ∃ c, hc.isoPullback.hom c = z :=
    ⟨hc.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
  refine ⟨c, ?_⟩
  have : i c = pullback.fst f g z := by
    rw [← hcz, ← Scheme.Hom.comp_apply, hc.isoPullback_hom_fst]
  rw [this, hz]
  exact (show q' ⤳ q from hq').map hV.fromSpec.continuous

end ParshinFibre
