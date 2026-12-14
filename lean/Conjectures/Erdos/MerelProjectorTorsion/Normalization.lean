import Mathlib

namespace MerelProjNorm

open CategoryTheory AlgebraicGeometry

private lemma single_of_finiteImage {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    [ConnectedSpace X] {T : Type} [TopologicalSpace T] [T1Space T] (p : X → T)
    (hp : Continuous p) (hd : DenseRange p) : Subsingleton T := by
  have hf : (genericPoints X).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hu : (Set.univ : Set T) ⊆ p '' genericPoints X := by
    rw [← hd.closure_range]
    refine (hf.image p).isClosed.closure_subset_iff.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure (genericPoints X) := by
      rw [genericPoints.closure]
      exact Set.mem_univ x
    have hc : IsClosed (p ⁻¹' (p '' genericPoints X)) := (hf.image p).isClosed.preimage hp
    exact closure_minimal (show genericPoints X ⊆ p ⁻¹' (p '' genericPoints X) from
      fun _ hy => Set.mem_image_of_mem p hy) hc hx
  have : Finite T := Set.finite_univ_iff.mp ((hf.image p).subset hu)
  have : DiscreteTopology T := .of_finite_of_isClosed_singleton fun _ => isClosed_singleton
  have : PreconnectedSpace T := hd.preconnectedSpace hp
  exact subsingleton_of_preconnected_totallyDisconnected

lemma split_norm {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    [ConnectedSpace X] (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (u : Spec (CommRingCat.of k) ⟶ X) (hu : u ≫ f = 𝟙 _) : IsIso f.fromNormalization := by
  have : AlgebraicGeometry.IsNoetherian X :=
    @AlgebraicGeometry.IsNoetherian.mk X (LocallyOfFiniteType.isLocallyNoetherian f)
      (QuasiCompact.compactSpace_of_compactSpace f)
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  let A := Γ(f.normalization, ⊤)
  let e := Scheme.isoSpec f.normalization
  obtain ⟨a, ha⟩ := Spec.map_surjective (e.inv ≫ f.fromNormalization)
  have hai : a.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, ha]
    infer_instance
  have htop : T1Space (PrimeSpectrum A) := by
    constructor
    intro x
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap a.hom hai x.asIdeal
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (PrimeSpectrum.comap a.hom x)).mp
        (show IsClosed ({PrimeSpectrum.comap a.hom x} : Set (PrimeSpectrum k)) from isClosed_singleton))
  let p := f.toNormalization ≫ e.hom
  have : Subsingleton (PrimeSpectrum A) :=
    @single_of_finiteImage X inferInstance inferInstance (PrimeSpectrum A) _ htop
      (fun x : X => p x) p.continuous p.denseRange
  have : Subsingleton f.normalization := by
    constructor
    intro x y
    exact e.hom.homeomorph.injective (@Subsingleton.elim (PrimeSpectrum A) inferInstance _ _)
  let s := u ≫ f.toNormalization
  have hs : s ≫ f.fromNormalization = 𝟙 _ := by
    rw [show s = u ≫ f.toNormalization from rfl, Category.assoc,
      Scheme.Hom.toNormalization_fromNormalization, hu]
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id f.fromNormalization s hs
  have : Surjective s := ⟨fun x => ⟨f.fromNormalization x, Subsingleton.elim _ x⟩⟩
  have : IsIso s := isIso_of_isClosedImmersion_of_surjective s
  rw [← isIso_comp_left_iff s, hs]
  infer_instance

end MerelProjNorm
