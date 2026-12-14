import Mathlib

namespace MerelProjNorm

open CategoryTheory
open AlgebraicGeometry hiding IsReduced

private lemma finite_of_dense_map {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    {T : Type} [TopologicalSpace T] [T1Space T] (p : X → T)
    (hp : Continuous p) (hd : DenseRange p) : Finite T := by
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
  exact Set.finite_univ_iff.mp ((hf.image p).subset hu)

private lemma finite_of_probes (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [IsReduced A] [Finite (PrimeSpectrum A)]
    (h : ∀ p : PrimeSpectrum A, ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
        (_ : Module.Finite k L) (u : A →ₐ[k] L), ∀ z, u z = 0 → z ∈ p.asIdeal) :
    Module.Finite k A := by
  classical
  choose L f a b u hu using h
  let i : A →ₗ[k] ((p : PrimeSpectrum A) → L p) :=
    LinearMap.pi (fun p => (u p).toLinearMap)
  apply Module.Finite.of_injective i
  intro x y hxy
  have hn : x - y ∈ nilradical A := by
    rw [PrimeSpectrum.nilradical_eq_iInf, Submodule.mem_iInf]
    intro p
    apply hu p
    rw [map_sub, sub_eq_zero]
    exact congrFun hxy p
  exact sub_eq_zero.mp (mem_nilradical.mp hn).eq_zero

private lemma etale_of_reduced_finite (k A : Type) [Field k] [CharZero k]
    [CommRing A] [Algebra k A] [IsReduced A] [Module.Finite k A] :
    Algebra.Etale k A := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let _ (p : MaximalSpectrum A) : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  apply (Algebra.Etale.iff_exists_algEquiv_prod k A).mpr
  refine ⟨MaximalSpectrum A, inferInstance, fun p => A ⧸ p.asIdeal,
    fun _ => inferInstance, fun _ => inferInstance,
    (IsArtinianRing.equivPi A).restrictScalars k, ?_⟩
  intro p
  have : Module.Finite k (A ⧸ p.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k p.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k p.asIdeal)
  exact ⟨this, inferInstance⟩

private lemma finite_on_affine {k : Type} [Field k] {X : Scheme.{0}}
    [AlgebraicGeometry.IsNoetherian X] {A : CommRingCat.{0}} [IsReduced A]
    (a : CommRingCat.of k ⟶ A) (ha : a.hom.IsIntegral)
    (p : X ⟶ Spec A) [IsDominant p] [LocallyOfFiniteType (p ≫ Spec.map a)] :
    a.hom.Finite := by
  have hT : T1Space (PrimeSpectrum A) := by
    constructor
    intro x
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap a.hom ha x.asIdeal
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (PrimeSpectrum.comap a.hom x)).mp
        (show IsClosed ({PrimeSpectrum.comap a.hom x} : Set (PrimeSpectrum k))
          from isClosed_singleton))
  have hFin : Finite (PrimeSpectrum A) := finite_of_dense_map (X := X) (T := PrimeSpectrum A)
    (fun x : X => (p x : PrimeSpectrum A)) p.continuous p.denseRange
  let _ : Algebra k A := a.hom.toAlgebra
  change Module.Finite k A
  apply finite_of_probes
  intro q
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (p ≫ Spec.map a)
  have hR : Set.Finite (Set.range (fun x : X => (p x : PrimeSpectrum A))) :=
    (show Set.Finite (Set.univ : Set (PrimeSpectrum A)) from Set.finite_univ).subset
      (Set.subset_univ _)
  have _ : T1Space (Spec A) := hT
  have hr : Set.range (fun x : X => (p x : PrimeSpectrum A)) = Set.univ :=
    hR.isClosed.closure_eq.symm.trans p.denseRange.closure_range
  obtain ⟨x₀, hx₀⟩ := Set.eq_univ_iff_forall.mp hr q
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints
    (Z := p ⁻¹' {q}) ⟨x₀, hx₀⟩
    ((show IsClosed ({q} : Set (PrimeSpectrum A)) from isClosed_singleton).preimage
      p.continuous).isLocallyClosed
  change p x = q at hx
  change IsClosed {x} at hxc
  rw [isClosed_singleton_iff_isClosedImmersion] at hxc
  obtain ⟨u, hu⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ p)
  let _ : Algebra k (X.residueField x) := (a ≫ u).hom.toAlgebra
  have hu' : (a ≫ u).hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_comp, hu, Category.assoc,
      isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let g : A →ₐ[k] (X.residueField x) := ⟨u.hom, fun _ => rfl⟩
  refine ⟨X.residueField x, inferInstance, inferInstance, hu', g, ?_⟩
  let z₀ : PrimeSpectrum (X.residueField x) := ⟨⊥, inferInstance⟩
  have hc : PrimeSpectrum.comap u.hom z₀ = q := by
    change (Spec.map u) z₀ = q
    rw [hu]
    change p (X.fromSpecResidueField x z₀) = q
    exact (congrArg (fun w : X => (p w : PrimeSpectrum A))
      (X.fromSpecResidueField_apply x z₀)).trans hx
  intro z hz
  rw [← hc]
  exact (show u.hom z = 0 from hz)

lemma finite_components {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [AlgebraicGeometry.IsReduced X] (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] :
    IsFinite f.fromNormalization ∧ Etale f.fromNormalization := by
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
  let p := f.toNormalization ≫ e.hom
  have : LocallyOfFiniteType (p ≫ Spec.map a) := by
    rw [ha, show p = f.toNormalization ≫ e.hom from rfl, Category.assoc,
      e.hom_inv_id_assoc, Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  have hf : a.hom.Finite := finite_on_affine a hai p
  let _ : Algebra k A := a.hom.toAlgebra
  have : Module.Finite k A := hf
  have he : a.hom.Etale := etale_of_reduced_finite k A
  have : IsFinite (Spec.map a) := by
    rw [IsFinite.SpecMap_iff]
    exact hf
  have : Etale (Spec.map a) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact he
  have hcomp : f.fromNormalization = e.hom ≫ Spec.map a := by
    rw [ha, e.hom_inv_id_assoc]
  rw [hcomp]
  exact ⟨inferInstance, inferInstance⟩

end MerelProjNorm
