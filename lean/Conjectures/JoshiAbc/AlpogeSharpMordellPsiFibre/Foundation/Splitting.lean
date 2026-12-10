import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/- Adapted from Conjectures.JoshiAbc.AlpogeSharpMordellSplitting at 47fa4090b. -/

section
namespace PsiFibreMarkedCurveSplitting

/-- A single finite extension of `E` contains every conjugate of every field in a
finite family of finite separable extensions of `F`. -/
theorem commonField {F E : Type} [Field F] [Field E] [Algebra F E]
    {ι : Type} [Finite ι] (L : ι → Type) [∀ i, Field (L i)]
    [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)]
    [∀ i, Algebra.IsSeparable F (L i)] :
    ∃ K : IntermediateField E (AlgebraicClosure E), FiniteDimensional E K ∧
      ∀ i (σ : L i →ₐ[F] AlgebraicClosure E) (x : L i), σ x ∈ K := by
  classical
  choose a ha using fun i => Field.exists_primitive_element F (L i)
  let images : (Σ i, L i →ₐ[F] AlgebraicClosure E) → AlgebraicClosure E :=
    fun p => p.2 (a p.1)
  let K := IntermediateField.adjoin E (Set.range images)
  let : Finite (Set.range images) := (Set.finite_range images).to_subtype
  refine ⟨K, inferInstance, ?_⟩
  intro i σ x
  let pre := (K.restrictScalars F).comap σ
  have hgen : a i ∈ pre := IntermediateField.subset_adjoin E _ ⟨⟨i, σ⟩, rfl⟩
  have htop : (⊤ : IntermediateField F (L i)) ≤ pre :=
    ha i ▸ IntermediateField.adjoin_simple_le_iff.mpr hgen
  exact htop (Set.mem_univ x)

/-- When all embeddings land in `K`, passing to the algebraic closure introduces
no additional geometric markings. -/
def embeddingEquiv {F E L Ω : Type} [Field F] [Field E] [Field L] [Field Ω]
    [Algebra F E] [Algebra F L] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω]
    (K : IntermediateField E Ω) (h : ∀ (σ : L →ₐ[F] Ω) (x : L), σ x ∈ K) :
    (L →ₐ[F] K) ≃ (L →ₐ[F] Ω) where
  toFun τ := (K.val.restrictScalars F).comp τ
  invFun σ := σ.codRestrict (K.restrictScalars F).toSubalgebra (h σ)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl


end PsiFibreMarkedCurveSplitting
end

section
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace PsiFibreMarkedCurveSplitting

universe u

private theorem fieldBaseMap {F : Type u} [Field F] (q : Spec (.of F)) :
    Spec.map (Scheme.Spec.residueFieldIsoOfField q).inv =
      (Spec (.of F)).fromSpecResidueField q := by
  have := q.isPrime
  rw [Scheme.Spec.residueFieldIsoOfField_eq, Iso.trans_inv, Spec.map_comp]
  apply Eq.trans _ (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of F) q)
  congr 2

/-- The algebra used by `Scheme.Hom.residueDegree_eq_finrank` is exactly the one
whose spectrum map is the structural morphism of the residue point over `F`. -/
theorem residuePoint_baseMap {F : Type u} [Field F] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of F)) (x : X) :
    letI := Algebra.compHom (X.residueField x)
      ((X.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop).hom)
    Spec.map (CommRingCat.ofHom (algebraMap F (X.residueField x))) = X.fromSpecResidueField x ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop ≫ X.Γevaluation x) = _
  rw [← f.residueFieldIsoOfField_inv_residueFieldMap x, Spec.map_comp, fieldBaseMap]
  exact f.SpecMap_residueFieldMap_fromSpecResidueField x

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of F)) (x : X) [Algebra F (X.residueField x)]

/-- A point over `L` arising from a residue-field embedding over `F`. -/
noncomputable def pointOfEmbedding
    (hx : Spec.map (CommRingCat.ofHom (algebraMap F (X.residueField x))) =
      X.fromSpecResidueField x ≫ f) (g : X.residueField x →ₐ[F] L) :
    {v : Spec (.of L) ⟶ X // v (closedPoint L) = x ∧
      v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L))} := by
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ X.fromSpecResidueField x, ?_, ?_⟩
  · exact X.fromSpecResidueField_apply x ((Spec.map (CommRingCat.ofHom g.toRingHom)) (closedPoint L))
  · rw [Category.assoc, ← hx, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact g.commutes a

/-- All points over `L` supported on `x` are obtained uniquely from `F`-embeddings. -/
theorem pointOfEmbedding_bijective
    (hx : Spec.map (CommRingCat.ofHom (algebraMap F (X.residueField x))) =
      X.fromSpecResidueField x ≫ f) :
    Function.Bijective (pointOfEmbedding (L := L) f x hx) := by
  constructor
  · intro g h eq
    have he := congrArg Subtype.val eq
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ X.fromSpecResidueField x =
      Spec.map (CommRingCat.ofHom h.toRingHom) ≫ X.fromSpecResidueField x at he
    have hm := Spec.map_injective ((cancel_mono (X.fromSpecResidueField x)).mp he)
    ext a
    exact congrArg (fun q : X.residueField x ⟶ CommRingCat.of L => q.hom a) hm
  · rintro ⟨v, hxv, hv⟩
    obtain ⟨⟨y, g⟩, rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective v
    change (Spec.map g ≫ X.fromSpecResidueField y) _ = x at hxv
    have hxy : y = x := (X.fromSpecResidueField_apply y ((Spec.map g) (closedPoint L))).symm.trans hxv
    subst y
    change (Spec.map g ≫ X.fromSpecResidueField x) ≫ f = _ at hv
    rw [Category.assoc, ← hx, ← Spec.map_comp] at hv
    have hg := Spec.map_injective hv
    let e : X.residueField x →ₐ[F] L :=
      { g.hom with commutes' := fun a => congrArg (fun q : CommRingCat.of F ⟶ CommRingCat.of L => q.hom a) hg }
    exact ⟨e, Subtype.ext rfl⟩


end PsiFibreMarkedCurveSplitting
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Lift21

theorem closed_of_image_closed {Y X : Scheme} (p : Y ⟶ X) [IsFinite p]
    (y : Y) (hc : IsClosed {p y}) : IsClosed {y} := by
  let : IsClosedImmersion (X.fromSpecResidueField (p y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  have hι : IsClosedImmersion (p.fiberι (p y)) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst p (X.fromSpecResidueField (p y))))
  have h := (p.fiberι (p y)).isClosedMap _ (p.quasiFiniteAt y).isClopen_singleton_asFiber.1
  simpa using h

theorem lift_closed {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    {Y : Scheme.{0}} (hy : Y ⟶ Spec (.of E))
    [LocallyOfFiniteType hy] (y : Y) (hc : IsClosed {y}) :
    ∃ a : Spec (.of Ω) ⟶ Y,
      a ≫ hy = Spec.map (CommRingCat.ofHom (algebraMap E Ω)) ∧
      a (IsLocalRing.closedPoint Ω) = y := by
  let : IsClosedImmersion (Y.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  let g := Y.fromSpecResidueField y ≫ hy
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  have hg : IsFinite g := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (inferInstanceAs (LocallyOfFiniteType (Y.fromSpecResidueField y ≫ hy)))
  have hfin := (IsFinite.SpecMap_iff φ).mp (hφ.symm ▸ hg)
  let := φ.hom.toAlgebra
  let : Module.Finite E (Y.residueField y) := hfin
  let j : Y.residueField y →ₐ[E] Ω := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom j.toRingHom) ≫ Y.fromSpecResidueField y, ?_, ?_⟩
  · rw [Category.assoc, ← show Spec.map φ = Y.fromSpecResidueField y ≫ hy from hφ,
      ← Spec.map_comp]
    apply congrArg Spec.map
    ext e
    exact j.commutes e
  · exact Y.fromSpecResidueField_apply y _

theorem lift_over_base_change {F E Ω : Type} [Field F] [Field E] [Algebra F E]
    [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
    [FiniteDimensional F E] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of F)}
    {p : Y ⟶ X} {hy : Y ⟶ Spec (.of E)} [LocallyOfFiniteType hy]
    (sq : IsPullback p hy f (Spec.map (CommRingCat.ofHom (algebraMap F E))))
    (y : Y) (hc : IsClosed {p y}) :
    ∃ a : Spec (.of Ω) ⟶ Y,
      a ≫ hy = Spec.map (CommRingCat.ofHom (algebraMap E Ω)) ∧
      a (IsLocalRing.closedPoint Ω) = y := by
  have h : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap F E))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let : IsFinite p := MorphismProperty.of_isPullback sq.flip h
  exact lift_closed hy y (closed_of_image_closed p y hc)

theorem finite_residue_of_compatible {E : Type} [Field E] {Y : Scheme.{0}}
    (hy : Y ⟶ Spec (.of E)) [LocallyOfFiniteType hy] (y : Y) (hc : IsClosed {y})
    [Algebra E (Y.residueField y)]
    (hcpt : Spec.map (CommRingCat.ofHom (algebraMap E (Y.residueField y))) =
      Y.fromSpecResidueField y ≫ hy) : FiniteDimensional E (Y.residueField y) := by
  let : IsClosedImmersion (Y.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  have hg : IsFinite (Y.fromSpecResidueField y ≫ hy) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← hcpt, IsFinite.SpecMap_iff] at hg
  exact RingHom.finite_algebraMap.mp hg

end Lift21
end

section
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace PsiFibreMarkedCurve

universe u

/-- A geometric point supported on the image of a rational section is uniquely
the scalar extension of that section. -/
theorem geometric_point_over_section {E L : Type u} [Field E] [Field L]
    {Y : Scheme.{u}} (hy : Y ⟶ Spec (.of E)) (s : Spec (.of E) ⟶ Y)
    (hs : s ≫ hy = 𝟙 _) (v : Spec (.of L) ⟶ Y)
    (hvs : v (closedPoint L) = s (closedPoint E)) : v = (v ≫ hy) ≫ s := by
  obtain ⟨⟨x, f⟩, rfl⟩ := (Scheme.SpecToEquivOfField E Y).symm.surjective s
  obtain ⟨⟨z, g⟩, rfl⟩ := (Scheme.SpecToEquivOfField L Y).symm.surjective v
  change (Spec.map g ≫ Y.fromSpecResidueField z) _ =
    (Spec.map f ≫ Y.fromSpecResidueField x) _ at hvs
  change Y.fromSpecResidueField z (Spec.map g (closedPoint L)) =
    Y.fromSpecResidueField x (Spec.map f (closedPoint E)) at hvs
  rw [Scheme.fromSpecResidueField_apply, Scheme.fromSpecResidueField_apply] at hvs
  subst z
  let t := Spec.preimage (Y.fromSpecResidueField x ≫ hy)
  have ht : Spec.map t = Y.fromSpecResidueField x ≫ hy := Spec.map_preimage _
  change (Spec.map f ≫ Y.fromSpecResidueField x) ≫ hy = 𝟙 _ at hs
  have htf : t ≫ f = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ht, Spec.map_id]
    simpa only [Category.assoc] using hs
  have hft : f ≫ t = 𝟙 _ := by
    ext a
    apply f.hom.injective
    exact congrArg (fun q => (q : CommRingCat.of E ⟶ CommRingCat.of E).hom (f.hom a)) htf
  change Spec.map g ≫ Y.fromSpecResidueField x =
    ((Spec.map g ≫ Y.fromSpecResidueField x) ≫ hy) ≫ Spec.map f ≫ Y.fromSpecResidueField x
  simp only [Category.assoc]
  rw [← Category.assoc (Y.fromSpecResidueField x) hy, ← ht,
    ← Category.assoc (Spec.map t) (Spec.map f), ← Spec.map_comp, hft, Spec.map_id,
    Category.id_comp]

end PsiFibreMarkedCurve
end

section
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace PsiFibreMarkedCurve

universe u

/-- Field-valued points over a marked locus commute with a cartesian base change. -/
noncomputable def baseChangeMarkedPoints {X Y S T : Scheme.{u}} {L : Type u} [Field L]
    {p : Y ⟶ X} {q : Y ⟶ T} {h : X ⟶ S} {b : T ⟶ S}
    (sq : IsPullback p q h b) (d : Spec (.of L) ⟶ T) (D : Set X) :
    {v : Spec (.of L) ⟶ Y // v ≫ q = d ∧ p (v (closedPoint L)) ∈ D} ≃
    {v : Spec (.of L) ⟶ X // v ≫ h = d ≫ b ∧ v (closedPoint L) ∈ D} where
  toFun v := ⟨v.val ≫ p, by rw [Category.assoc, sq.w, ← Category.assoc, v.property.1], v.property.2⟩
  invFun v := ⟨sq.lift v.val d v.property.1, sq.lift_snd .., by
    change ((sq.lift v.val d v.property.1 ≫ p) (closedPoint L)) ∈ D
    rw [sq.lift_fst]
    exact v.property.2⟩
  left_inv v := Subtype.ext (sq.hom_ext (sq.lift_fst ..) ((sq.lift_snd ..).trans v.property.1.symm))
  right_inv v := Subtype.ext (sq.lift_fst ..)

end PsiFibreMarkedCurve
end

section
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace PsiFibreMarkedCurveSplitting

universe u

/-- If the given rational sections cover the marked locus, their extensions are
exactly all geometric points of that locus over any extension of the base. -/
noncomputable def sectionsEquivGeometricPoints {E L : Type u} [Field E] [Field L] [Algebra E L]
    {X Y : Scheme.{u}} (p : Y ⟶ X) (hy : Y ⟶ Spec (.of E)) (Δ : Finset X)
    {n : ℕ} (ys : Fin n → {s : Spec (.of E) ⟶ Y // s ≫ hy = 𝟙 _})
    (hinj : Function.Injective ys)
    (cover : p ⁻¹' (Δ : Set X) = Set.range (fun j => (ys j).1 (closedPoint E))) :
    Fin n ≃ {v : Spec (.of L) ⟶ Y // v ≫ hy = Spec.map (CommRingCat.ofHom (algebraMap E L)) ∧
      p (v (closedPoint L)) ∈ Δ} := by
  let base := Spec.map (CommRingCat.ofHom (algebraMap E L))
  have hbase : base (closedPoint L) = closedPoint E := Subsingleton.elim _ _
  let g (j : Fin n) : {v : Spec (.of L) ⟶ Y // v ≫ hy = base ∧ p (v (closedPoint L)) ∈ Δ} := by
    refine ⟨base ≫ (ys j).1, ?_, ?_⟩
    · rw [Category.assoc, (ys j).2, Category.comp_id]
    · change p ((ys j).1 (base (closedPoint L))) ∈ Δ
      rw [hbase]
      apply (show (ys j).1 (closedPoint E) ∈ p ⁻¹' (Δ : Set X) from ?_)
      rw [cover]
      exact ⟨j, rfl⟩
  apply Equiv.ofBijective g
  constructor
  · intro j k h
    have hsup := congrArg (fun v => (Subtype.val v : Spec (.of L) ⟶ Y) (closedPoint L)) h
    change (ys j).1 (base (closedPoint L)) = (ys k).1 (base (closedPoint L)) at hsup
    rw [hbase] at hsup
    apply hinj
    apply Subtype.ext
    simpa only [(ys j).2, Category.id_comp] using
      (PsiFibreMarkedCurve.geometric_point_over_section hy (ys k).1 (ys k).2 (ys j).1 hsup)
  · rintro ⟨v, hv, hvΔ⟩
    have hmem : v (closedPoint L) ∈ p ⁻¹' (Δ : Set X) := hvΔ
    rw [cover] at hmem
    obtain ⟨j, heq⟩ := hmem
    refine ⟨j, Subtype.ext ?_⟩
    change base ≫ (ys j).1 = v
    simpa only [hv] using (PsiFibreMarkedCurve.geometric_point_over_section hy (ys j).1 (ys j).2 v heq.symm).symm


/-- Passing through the cartesian square identifies the number of marked
rational sections with the number of marked geometric points of `X`. -/
theorem sectionCount_of_markedCard {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of F)} {p : Y ⟶ X} {hy : Y ⟶ Spec (.of E)}
    (sq : IsPullback p hy f (Spec.map (CommRingCat.ofHom (algebraMap F E)))) (Δ : Finset X)
    {n N : ℕ} (ys : Fin n → {s : Spec (.of E) ⟶ Y // s ≫ hy = 𝟙 _})
    (hinj : Function.Injective ys)
    (cover : p ⁻¹' (Δ : Set X) = Set.range (fun j => (ys j).1 (closedPoint E)))
    (hc : Nat.card {v : Spec (.of L) ⟶ X // v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L)) ∧
      v (closedPoint L) ∈ Δ} = N) : n = N := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap E L))
  have hcomp : b ≫ Spec.map (CommRingCat.ofHom (algebraMap F E)) =
      Spec.map (CommRingCat.ofHom (algebraMap F L)) := by
    dsimp [b]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact (IsScalarTower.algebraMap_apply F E L a).symm
  have hcount := Nat.card_congr ((sectionsEquivGeometricPoints (L := L) p hy Δ ys hinj cover).trans
    (PsiFibreMarkedCurve.baseChangeMarkedPoints sq b (Δ : Set X)))
  rw [Nat.card_fin, hcomp] at hcount
  exact hcount.trans hc


end PsiFibreMarkedCurveSplitting
end

section
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace PsiFibreMarkedCurveSplitting

noncomputable section

abbrev sitePoints {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    (D : Finset X) (L : Type) [Field L] [Algebra F L] :=
  {v : Spec (.of L) ⟶ X // v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L)) ∧
    v (closedPoint L) ∈ D}

private abbrev pointFiber {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    (x : X) (L : Type) [Field L] [Algebra F L] :=
  {v : Spec (.of L) ⟶ X // v (closedPoint L) = x ∧
    v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L))}

private def toFibers {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    (D : Finset X) (L : Type) [Field L] [Algebra F L] :
    sitePoints f D L ≃ Σ y : D, pointFiber f y.val L where
  toFun p := ⟨⟨_, p.2.2⟩, ⟨_, rfl, p.2.1⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2, by rw [p.2.2.1]; exact p.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨v, h, hs⟩⟩
    change v (closedPoint L) = y at h
    subst y
    rfl

private abbrev resAlg {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (y : X) :=
  Algebra.compHom (X.residueField y)
    ((X.Γevaluation y).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop).hom)

private theorem closedFinite {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    [LocallyOfFiniteType f] (y : X) (hc : IsClosed {y}) :
    letI := resAlg f y; FiniteDimensional F (X.residueField y) := by
  let := resAlg f y
  let : IsClosedImmersion (X.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  have h : IsFinite (X.fromSpecResidueField y ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← residuePoint_baseMap f y] at h
  exact (IsFinite.SpecMap_iff _).mp h

theorem marked_card {F Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] (D : Finset X)
    (hc : ∀ y ∈ D, IsClosed {y}) :
    Finite (sitePoints f D Ω) ∧ Nat.card (sitePoints f D Ω) = ∑ y ∈ D, f.residueDegree y := by
  classical
  let : ∀ y : D, Algebra F (X.residueField y.val) := fun y => resAlg f y.val
  let : ∀ y : D, FiniteDimensional F (X.residueField y.val) := fun y => closedFinite f y.val (hc _ y.property)
  let e (y : D) := Equiv.ofBijective _ (pointOfEmbedding_bijective (L := Ω) f y.val (residuePoint_baseMap f y.val))
  let d := (toFibers f D Ω).trans (Equiv.sigmaCongrRight fun y => (e y).symm)
  refine ⟨Finite.of_equiv _ d.symm, ?_⟩
  rw [Nat.card_congr d, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [AlgHom.card]
  exact (Finset.sum_congr rfl fun y _ => (f.residueDegree_eq_finrank y.val).symm).trans
    (Finset.sum_coe_sort D f.residueDegree)

theorem marked_descend {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] (D : Finset X)
    (hc : ∀ y ∈ D, IsClosed {y}) :
    ∃ K : IntermediateField E (AlgebraicClosure E), FiniteDimensional E K ∧
      ∀ v : sitePoints f D (AlgebraicClosure E), ∃ u : sitePoints f D K,
        v.val = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure E))) ≫ u.val := by
  classical
  let : ∀ y : D, Algebra F (X.residueField y.val) := fun y => resAlg f y.val
  let : ∀ y : D, FiniteDimensional F (X.residueField y.val) := fun y => closedFinite f y.val (hc _ y.property)
  obtain ⟨K, hfin, hK⟩ := commonField (F := F) (E := E) (fun y : D => X.residueField y.val)
  refine ⟨K, hfin, ?_⟩
  intro v
  let y : D := ⟨v.val (closedPoint (AlgebraicClosure E)), v.property.2⟩
  let hbase := residuePoint_baseMap f y.val
  let fib : pointFiber f y.val (AlgebraicClosure E) := ⟨v.val, rfl, v.property.1⟩
  obtain ⟨σ, hσ⟩ := (pointOfEmbedding_bijective (L := AlgebraicClosure E) f y.val hbase).surjective fib
  let τ := (embeddingEquiv K (hK y)).symm σ
  let p := pointOfEmbedding f y.val hbase τ
  refine ⟨⟨p.val, p.property.2, by rw [p.property.1]; exact y.property⟩, ?_⟩
  have heq := congrArg Subtype.val hσ
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ X.fromSpecResidueField y.val = v.val at heq
  rw [← heq]
  change _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ X.fromSpecResidueField y.val
  rw [← Category.assoc, ← Spec.map_comp]
  rfl


end
end PsiFibreMarkedCurveSplitting
end

section
open CategoryTheory AlgebraicGeometry IsLocalRing

namespace PsiFibreMarkedCurve

theorem buildMarkedSections {F K Ω : Type} [Field F] [Field K] [Field Ω]
    [Algebra F K] [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω]
    [FiniteDimensional F K] [IsAlgClosed Ω]
    {X Y : Scheme.{0}} {f : X ⟶ Spec (.of F)} {hy : Y ⟶ Spec (.of K)} {p : Y ⟶ X}
    [LocallyOfFiniteType hy] (sq : IsPullback p hy f (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (Δ : Finset X) (hcl : ∀ x ∈ Δ, IsClosed {x}) (N : ℕ)
    (G := {v : Spec (.of Ω) ⟶ X // v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ∧ v (closedPoint Ω) ∈ Δ})
    (hG : G = {v : Spec (.of Ω) ⟶ X // v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ∧ v (closedPoint Ω) ∈ Δ})
    (hgfin : Finite G) (hgcard : Nat.card G = N)
    (hdesc : ∀ v : {v : Spec (.of Ω) ⟶ X // v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ∧ v (closedPoint Ω) ∈ Δ},
      ∃ u : {u : Spec (.of K) ⟶ X // u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F K)) ∧ u (closedPoint K) ∈ Δ},
        v.1 = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ u.1) :
    ∃ ys : Fin N → {v : Spec (.of K) ⟶ Y // v ≫ hy = 𝟙 _}, Function.Injective ys ∧
      p ⁻¹' (Δ : Set X) = Set.range (fun j => (ys j).1 (closedPoint K)) := by
  classical
  subst G
  let base (A B : Type) [Field A] [Field B] [Algebra A B] :=
    Spec.map (CommRingCat.ofHom (algebraMap A B))
  let Pts (L : Type) [Field L] [Algebra F L] :=
    {v : Spec (.of L) ⟶ X // v ≫ f = base F L ∧ v (closedPoint L) ∈ Δ}
  let : Fintype (Pts Ω) := Fintype.ofFinite _
  let e : Fin N ≃ Pts Ω := (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hgcard)).symm
  have hd (j : Fin N) : ∃ u : Pts K, (e j).1 = base K Ω ≫ u.1 := hdesc (e j)
  choose u hu using hd
  have compat (j) : (u j).1 ≫ f = 𝟙 _ ≫ base F K := by simpa using (u j).property.1
  let ys (j : Fin N) : {v : Spec (.of K) ⟶ Y // v ≫ hy = 𝟙 _} :=
    ⟨sq.lift (u j).1 (𝟙 _) (compat j), sq.lift_snd ..⟩
  have hfst (j) : (ys j).1 ≫ p = (u j).1 := sq.lift_fst ..
  have hbase : base K Ω ≫ base F K = base F Ω := by
    dsimp [base]; rw [← Spec.map_comp]; apply congrArg Spec.map; ext a
    exact (IsScalarTower.algebraMap_apply F K Ω a).symm
  refine ⟨ys, ?_, Set.ext fun y => ⟨?_, ?_⟩⟩
  · intro j k h
    apply e.injective; apply Subtype.ext
    rw [hu j, hu k, ← hfst j, ← hfst k, h]
  · intro h
    obtain ⟨a, ha, hay⟩ := Lift21.lift_over_base_change (Ω := Ω) sq y (hcl _ h)
    let v : Pts Ω := ⟨a ≫ p, by rw [Category.assoc, sq.w, ← Category.assoc, ha]; exact hbase, by
      change p (a (closedPoint Ω)) ∈ Δ; rwa [hay]⟩
    let j := e.symm v
    have hv : a ≫ p = base K Ω ≫ (u j).1 := by
      have hv' := hu j; simpa only [j, Equiv.apply_symm_apply] using hv'
    have heq : a = base K Ω ≫ (ys j).1 := sq.hom_ext
      (by rw [Category.assoc, hfst]; exact hv) (by rw [Category.assoc, (ys j).property, Category.comp_id]; exact ha)
    refine ⟨j, ?_⟩
    rw [← hay, heq]
    exact congrArg (fun t => (ys j).1 t) (Subsingleton.elim _ _)
  · rintro ⟨j, rfl⟩
    change ((ys j).1 ≫ p) (closedPoint K) ∈ Δ
    rw [hfst]; exact (u j).property.2

end PsiFibreMarkedCurve
end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing PsiFibreMarkedCurve PsiFibreMarkedCurveSplitting
theorem PsiFibreInput.splitting : (let Sch := (AlgebraicGeometry.Scheme.{0});
let Pt := (fun (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) => {x : AlgebraicGeometry.Spec (CommRingCat.of F) ⟶ X // CategoryTheory.CategoryStruct.comp x hom = CategoryTheory.CategoryStruct.id _});
let Pw := (fun (F : Type) [Field F] [NumberField F] (Q : (X : Sch) → (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) → (AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) → (AlgebraicGeometry.IsProper hom) → (AlgebraicGeometry.GeometricallyIntegral hom) → (x : Pt F X hom) → (Δ : Finset X) → (∀ y ∈ Δ, IsClosed {y}) → (x.1 (IsLocalRing.closedPoint F) ∉ Δ) → Prop) => ∀ (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom) (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X) (hcl : ∀ y ∈ Δ, IsClosed {y}) (hoff : x.1 (IsLocalRing.closedPoint F) ∉ Δ), Q X hom hs hp hi x Δ hcl hoff);
let Sp := (fun (F E : Type) [Field F] [Field E] [Algebra F E]
    (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (x : Pt F X hom) (Δ : Finset X) (n : ℕ) =>
  ∃ (Y : Sch) (hy : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of E))
    (_ : AlgebraicGeometry.SmoothOfRelativeDimension 1 hy) (_ : AlgebraicGeometry.IsProper hy)
    (_ : AlgebraicGeometry.GeometricallyIntegral hy)
    (p : Y ⟶ X) (xy : Pt E Y hy) (ys : Fin n → Pt E Y hy),
    CategoryTheory.IsPullback p hy hom (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F E))) ∧
    p (xy.1 (IsLocalRing.closedPoint E)) = x.1 (IsLocalRing.closedPoint F) ∧
    Function.Injective ys ∧ p ⁻¹' Δ = Set.range (fun j => (ys j).1 (IsLocalRing.closedPoint E)));
∀ (F : Type) [Field F] [NumberField F],
  Pw F (fun X hom _ _ _ x Δ _ _ => ∀ (E : Type) [Field E] [NumberField E] [Algebra F E],
    (∀ n, Sp F E X hom x Δ n → n = ∑ y ∈ Δ, hom.residueDegree y) ∧
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra F E') (_ : Algebra E E')
      (_ : IsScalarTower F E E'), Sp F E' X hom x Δ (∑ y ∈ Δ, hom.residueDegree y))) := by
  classical
  intro Sch Pt Pw Sp F _ _ X f hs hp hi x Δ hcl _ E _ _ _
  let : SmoothOfRelativeDimension 1 f := hs
  let : IsProper f := hp
  let : GeometricallyIntegral f := hi
  let Ω := AlgebraicClosure E
  obtain ⟨hfinite, hcard⟩ := PsiFibreMarkedCurveSplitting.marked_card (Ω := Ω) f Δ hcl
  constructor
  · rintro n ⟨Y, hy, _, _, _, p, _, ys, sq, _, hinj, cover⟩
    exact PsiFibreMarkedCurveSplitting.sectionCount_of_markedCard (L := Ω) sq Δ ys hinj cover hcard
  · obtain ⟨K, hK, hd⟩ := PsiFibreMarkedCurveSplitting.marked_descend (E := E) f Δ hcl
    let : FiniteDimensional E K := hK
    let : NumberField K := NumberField.of_module_finite E K
    let : FiniteDimensional F K := FiniteDimensional.right ℚ F K
    let : IsScalarTower F K Ω :=
      IsScalarTower.of_algebraMap_eq fun a => ((K.val.restrictScalars F).commutes a).symm
    let b' := Spec.map (CommRingCat.ofHom (algebraMap F K))
    let Y := pullback f b'
    let p : Y ⟶ X := pullback.fst f b'
    let hy : Y ⟶ Spec (.of K) := pullback.snd f b'
    let sq : IsPullback p hy f b' := .of_hasPullback f b'
    let hs' : SmoothOfRelativeDimension 1 hy :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f b'))
    let hp' : IsProper hy := inferInstanceAs (IsProper (pullback.snd f b'))
    let hi' : GeometricallyIntegral hy := inferInstanceAs (GeometricallyIntegral (pullback.snd f b'))
    have hx : (b' ≫ x.1) ≫ f = 𝟙 _ ≫ b' := by rw [Category.assoc, x.2, Category.comp_id, Category.id_comp]
    let xy := sq.lift (b' ≫ x.1) (𝟙 _) hx
    have hxy : xy ≫ hy = 𝟙 _ := sq.lift_snd ..
    have hxp : p (xy (IsLocalRing.closedPoint K)) = x.1 (IsLocalRing.closedPoint F) := by
      change (xy ≫ p) (IsLocalRing.closedPoint K) = _
      rw [show xy ≫ p = b' ≫ x.1 from sq.lift_fst ..]
      exact congrArg x.1 (Subsingleton.elim _ _)
    obtain ⟨ys, hinj, cover⟩ := PsiFibreMarkedCurve.buildMarkedSections (Ω := Ω) sq Δ hcl
      _ (PsiFibreMarkedCurveSplitting.sitePoints f Δ Ω) rfl hfinite hcard hd
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Y, hy, hs', hp', hi', p, ⟨xy, hxy⟩, ys, sq, hxp, hinj, cover⟩
