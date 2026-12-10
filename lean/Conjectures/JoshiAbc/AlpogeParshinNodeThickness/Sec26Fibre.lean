import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Sec26FiniteChart
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Sec26CriticalLocus

open CategoryTheory AlgebraicGeometry

namespace ParshinThickness

local instance {R S k : Type} [CommRing R] [CommRing S] [Field k] [Algebra R S] [Algebra R k]
    (g : S →ₐ[R] k) : (RingHom.ker g.toRingHom).IsPrime := RingHom.ker_isPrime _

private theorem factors_on {k : Type} [Field k] {X : Scheme.{0}} (p : Spec (.of k) ⟶ X)
    {U : X.Opens} (hU : IsAffineOpen U) (hp : p (IsLocalRing.closedPoint k) ∈ U) :
    ∃ g : Γ(X,U) →+* k, Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec = p := by
  have h : Set.range p ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact Subsingleton.elim x (IsLocalRing.closedPoint k) ▸ hp
  let v := IsOpenImmersion.lift hU.fromSpec p h
  obtain ⟨φ,e⟩ := Spec.map_surjective v
  exact ⟨φ.hom, e ▸ IsOpenImmersion.lift_fac hU.fromSpec p h⟩

theorem finite_critical_on_chart {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (o : Spec (.of k) ⟶ Y) (V : Y.Opens) (hV : IsAffineOpen V)
    (U : X.Opens) (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V) (n : ℕ)
    (P : letI := (f.appLE V U hUV).hom.toAlgebra; Algebra.Presentation Γ(Y,V) Γ(X,U) (Fin (n+1)) (Fin n))
    (hu : letI := (f.appLE V U hUV).hom.toAlgebra;
      Algebra.FormallyUnramified Γ(Y,V) (Γ(X,U) ⧸ Ideal.span (Set.range (ParshinJacobian.descended P)))) :
    {p : Spec (.of k) ⟶ X | p ≫ f = o ∧ p (IsLocalRing.closedPoint k) ∈ U ∧
      ¬ (f.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.Finite := by
  classical
  letI := (f.appLE V U hUV).hom.toAlgebra
  by_cases hb : o (IsLocalRing.closedPoint k) ∈ V
  · obtain ⟨β,eβ⟩ := factors_on o hV hb
    letI := β.toAlgebra
    letI := P.finitePresentation_of_isFinite
    have := finite_geometric_points_annihilating_derivation (R := Γ(Y,V)) (k := k)
      (ParshinJacobian.descended P)
    let img := fun g : {g : Γ(X,U) →ₐ[Γ(Y,V)] k // ∀ x, g (ParshinJacobian.descended P x) = 0} =>
      Spec.map (CommRingCat.ofHom g.val.toRingHom) ≫ hU.fromSpec
    apply (Set.finite_range img).subset
    rintro p ⟨h,pU,hs⟩
    obtain ⟨g,eg⟩ := factors_on p hU pU
    have eq : β = g.comp (f.appLE V U hUV).hom := by
      apply congrArg CommRingCat.Hom.hom
        (Spec.map_injective (show Spec.map (CommRingCat.ofHom β) =
          Spec.map (f.appLE V U hUV ≫ CommRingCat.ofHom g) from ?_))
      apply (cancel_mono hV.fromSpec).mp
      rw [Spec.map_comp, Category.assoc, hV.SpecMap_appLE_fromSpec f hU hUV, ← Category.assoc, eg, h, eβ]
    let a : Γ(X,U) →ₐ[Γ(Y,V)] k := ⟨g,fun x => (DFunLike.congr_fun eq x).symm⟩
    have pe : hU.primeIdealOf ⟨p (IsLocalRing.closedPoint k), pU⟩ =
        (Spec.map (CommRingCat.ofHom g)) (IsLocalRing.closedPoint k) := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf]
      exact (congrArg (fun j : Spec (.of k) ⟶ X => j (IsLocalRing.closedPoint k)) eg).symm
    haveI : (RingHom.ker a.toRingHom).IsPrime := RingHom.ker_isPrime _
    have hn : ¬ Algebra.IsSmoothAt Γ(Y,V) (RingHom.ker a.toRingHom) := by
      intro he
      apply hs ((formallySmooth_stalkMap_iff V hV U hU hUV pU).mpr ?_)
      rw [pe]
      change Algebra.IsSmoothAt Γ(Y,V) (Ideal.comap g (IsLocalRing.maximalIdeal k))
      simpa only [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot] using he
    exact ⟨⟨a, derivation_vanishes_at_critical_point P a hn⟩,eg⟩
  · refine Set.finite_empty.subset ?_
    rintro p ⟨h,pU,_⟩
    apply hb
    rw [← h]
    exact hUV pU

theorem finite_nonsmooth_geometric_points {k : Type} [Field k] {X Y : Scheme.{0}} [CompactSpace X]
    (f : X ⟶ Y) (o : Spec (.of k) ⟶ Y)
    (H : ∀ y : X, ∃ (U : X.Opens) (δ : Γ(X,U) → Γ(X,U)), y ∈ U ∧
      ∃ (V : Y.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧
      letI := (f.appLE V U h).hom.toAlgebra
      ∃ d : Derivation Γ(Y,V) Γ(X,U) Γ(X,U), (∀ a, d a = δ a) ∧
        (∃ (n : ℕ) (P : Algebra.Presentation Γ(Y,V) Γ(X,U) (Fin (n+1)) (Fin n)),
          ∀ p, d (MvPolynomial.aeval P.val p) =
            MvPolynomial.aeval P.val (ParshinJacobian.determinant P.relation p)) ∧
        Algebra.FormallyUnramified Γ(Y,V) (Γ(X,U) ⧸ Ideal.span (Set.range d))) :
    {p : Spec (.of k) ⟶ X | p ≫ f = o ∧
      ¬ (f.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.Finite := by
  classical
  choose U δ mem V uv aff aff' charts using H
  have loc (y : X) : {p : Spec (.of k) ⟶ X | p ≫ f = o ∧ p (IsLocalRing.closedPoint k) ∈ U y ∧
      ¬ (f.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.Finite := by
    letI := (f.appLE (V y) (U y) (uv y)).hom.toAlgebra
    obtain ⟨d, _, ⟨n, P, deriv⟩, unram⟩ := charts y
    have he : ParshinJacobian.descended P = d := by
      ext x
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective x
      exact (ParshinJacobian.descended_aeval P p).trans (deriv p).symm
    apply finite_critical_on_chart f o (V y) (aff' y) (U y) (aff y) (uv y) n P
    rwa [he]
  have cover : (Set.univ : Set X) ⊆ ⋃ y : X, (U y : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set X))
    (fun y => (U y).isOpen) cover
  refine (s.finite_toSet.biUnion (fun y _ => loc y)).subset ?_
  rintro p ⟨hf,hn⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ (p (IsLocalRing.closedPoint k))))
  obtain ⟨hys,hpU⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hys,hf,hpU,hn⟩⟩

end ParshinThickness
