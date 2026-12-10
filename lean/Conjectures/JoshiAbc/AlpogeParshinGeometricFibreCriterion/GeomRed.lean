import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.Spec

/-!
# Reverse direction, part 1: geometric reducedness from the geometric fibres

Smooth points and split nodes of the geometric fibres have reduced local rings; reducedness
descends along flat maps (faithfully flat local stalk maps are injective), so every
`X ×_A k` with `k` algebraically closed is reduced, and then every `X ×_A K` is reduced
by descending along `X ×_A K̄ → X ×_A K`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ParshinFibre

namespace GeomRedAux

private abbrev RingReduced (R : Type*) [CommRing R] : Prop := IsReduced R

/-- Reducedness of a stalk descends along a flat morphism from a reduced scheme. -/
theorem stalk_reduced_of_flat {W X : Scheme.{0}} (g : W ⟶ X) [Flat g] [IsReduced W] (w : W) :
    RingReduced (X.presheaf.stalk (g w)) := by
  have hfl : (g.stalkMap w).hom.Flat := Flat.stalkMap g w
  let : Algebra (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := (g.stalkMap w).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := hfl
  have : IsLocalHom (algebraMap (X.presheaf.stalk (g w)) (W.presheaf.stalk w)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap w).hom)
  have : Module.FaithfullyFlat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isReduced_of_injective (g.stalkMap w).hom
    (FaithfulSMul.algebraMap_injective (X.presheaf.stalk (g w)) (W.presheaf.stalk w))

theorem reducedOfStandardSmooth {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    {f : A →+* B} (hf : f.IsStandardSmooth) : RingReduced B := by
  obtain ⟨n, g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let R := MvPolynomial (Fin n) A
  let K := FractionRing R
  let : Algebra R B := g.toAlgebra
  have he : Algebra.Etale R B := hg
  have hred : RingReduced (TensorProduct R K B) :=
    Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := B))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

theorem reducedOfSmoothOverField {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures AlgebraicGeometry.isReduced_of_isReduced_stalk
  intro x
  obtain ⟨V, hV, U, hU, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  let : Nonempty V := ⟨⟨f x, e hx⟩⟩
  have : RingReduced (X.presheaf.obj (Opposite.op U)) := reducedOfStandardSmooth hs
  let : Algebra (X.presheaf.obj (Opposite.op U)) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact isReduced_localizationPreserves (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _
    inferInstance

theorem geometricallyReducedOfSmooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  constructor
  intro K _ y W fst snd sq
  have : Smooth snd := MorphismProperty.of_isPullback sq (inferInstance : Smooth f)
  exact reducedOfSmoothOverField snd

theorem xy_isRadical (k : Type) [Field k] :
    IsRadical (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) := by
  intro n p hp
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∣ p :=
    (MvPolynomial.prime_X).dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) hp)
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∣ p :=
    (MvPolynomial.prime_X).dvd_of_dvd_pow (dvd_trans (dvd_mul_left _ _) hp)
  obtain ⟨a, rfl⟩ := h0
  have : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∣ a := by
    rcases (MvPolynomial.prime_X).dvd_or_dvd h1 with h | h
    · exfalso
      obtain ⟨c, hc⟩ := h
      have := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : k) else 0)) hc
      simp at this
    · exact h
  obtain ⟨b, rfl⟩ := this
  exact ⟨b, by ring⟩

instance nodeRing_reduced (k : Type) [Field k] : IsReduced (NodeRing (0 : k)) := by
  have : (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (0 : k)} :
      Ideal (MvPolynomial (Fin 2) k)).IsRadical := by
    rw [map_zero, sub_zero]
    exact isRadical_iff_span_singleton.mp (xy_isRadical k)
  exact (Ideal.isRadical_iff_quotient_reduced _).mp this

theorem isReduced_fibre {A : Type} [CommRing A] {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    [LocallyOfFinitePresentation f] (hf : GeomFibres f)
    (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) :
    IsReduced (pullback f o) := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro y
  rcases hf k o y with h | ⟨Y, u, v, z, hu, hv, -, rfl, -⟩
  · let g := pullback.snd f o
    let U := g.smoothLocus
    have hy : y ∈ U := h
    have : Smooth (U.ι ≫ g) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      exact Scheme.Opens.ι_preimage_self U
    have : IsReduced U := reducedOfSmoothOverField (U.ι ≫ g)
    exact stalk_reduced_of_flat U.ι ⟨y, hy⟩
  · have : GeometricallyReduced v := geometricallyReducedOfSmooth v
    have : IsReduced Y := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian v
    exact stalk_reduced_of_flat u z

theorem geometricallyReduced_of_fibres {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [LocallyOfFinitePresentation f] (hf : GeomFibres f) :
    GeometricallyReduced f := by
  constructor
  intro K _ o' W fst snd sq
  let ιm : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have sq2 : IsPullback (pullback.fst snd ιm ≫ fst) (pullback.snd snd ιm) f (ιm ≫ o') :=
    (IsPullback.of_hasPullback snd ιm).paste_horiz sq
  have : IsReduced (pullback f (ιm ≫ o')) := isReduced_fibre f hf _ _
  have : IsReduced (pullback snd ιm) := isReduced_of_isOpenImmersion sq2.isoPullback.hom
  have : Flat ιm := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Surjective ιm := by
    constructor
    intro x
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    exact Subsingleton.elim _ _
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro w
  obtain ⟨p, rfl⟩ := (pullback.fst snd ιm).surjective w
  exact stalk_reduced_of_flat (pullback.fst snd ιm) p

end GeomRedAux

theorem geomRed : GeomRedStmt := by
  intro E A _ _ _ _ _ _ C t _ _ _ X f i _ _ _ hg
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact GeomRedAux.geometricallyReduced_of_fibres f hg

end ParshinFibre
