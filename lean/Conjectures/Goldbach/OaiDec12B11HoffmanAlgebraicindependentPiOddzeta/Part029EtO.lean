import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Unramified.LocalStructure
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.Et.Site
section

/-!
# The small étale site, pointed

This is an `OverSite`: charts are étale schemes as in Mathlib's `X.Etale`
(repackaged lightly to avoid semireducible type equalities); points are
geometric points with values in algebraically closed fields.

Use `EtSite X` to construct the site. A lift `t : (EtSite X).ptOver U x` is
also written `t : x.Lift U.hom`, giving a geometric point `t.up` of
`U.left` with the very same field as `x`.
-/

section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- A point value field for the étale site. -/
structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]

instance fieldb132p0 : OAI.projectionType (@EtField.field) := @EtField.field
instance fieldb132p1 : OAI.projectionType (@EtField.closed) := @EtField.closed

abbrev EtField.sp (k : EtField) := Sp k.carrier

abbrev EtSite (X : Scheme.{0}) := OverSite (@Etale) EtField.sp X

end OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X

abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩

abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X

instance (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory

abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}

instance (U : X.EtChart) : Etale U.hom := U.prop

instance {U V : X.EtChart} (f : OverChart.Hom U V) : Etale f.left := by
  have : Etale (f.left ≫ V.hom) := f.w.symm ▸ (inferInstance : Etale U.hom)
  exact Etale.of_comp f.left V.hom

namespace OverPoint

variable (x : X.GeomPt)

abbrev Ω := x.idx.carrier

abbrev pt : X.pt x.Ω := ⟨x.hom⟩

/-- Underlying point of the scheme. -/
def center : X := x.hom default

@[simp] lemma center_push (f : X ⟶ Y) : (x.push f).center = f x.center := rfl

@[simp] lemma hom_apply (t : Sp x.Ω) : x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)

def ofPoint (x : X) : X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x⟩

@[simp] lemma center_ofPoint (x : X) : (ofPoint x).center = x := by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)

lemma center_surjective : Function.Surjective (center (X := X)) :=
  fun x => ⟨_, center_ofPoint x⟩

@[simp] lemma Lift.apply_center_up {x : X.GeomPt} {f : Y ⟶ X} (t : x.Lift f) :
    f t.up.center = x.center := congrArg center t.push_up

section
variable (f : Y ⟶ X) [Etale f]

lemma exists_lift_of_center (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨l, h₁, h₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l, h₁⟩, h₂⟩

lemma nonempty_lift_iff : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_, t.apply_center_up⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, _⟩ := x.exists_lift_of_center f y hy
    exact ⟨t⟩

end

/-- Relative analogue of `isPullback_equalizer_prod`. -/
theorem isPullback_equalizer_diagonal {C : Type*} [Category* C] {X Y Z : C}
    {f g : X ⟶ Y} {p : Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h : f ≫ p = g ≫ p) :
    IsPullback (equalizer.ι f g) (equalizer.ι f g ≫ f)
      (pullback.lift f g h) (pullback.diagonal p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext <;> simp [equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e : a ≫ f = b := by simpa using congr($w ≫ pullback.fst p p)
    have e' : a ≫ g = b := by simpa using congr($w ≫ pullback.snd p p)
    exact ⟨equalizer.lift a (e.trans e'.symm), by simp, by simp [e]⟩

lemma isOpenImmersion_equalizer {f g : X ⟶ Y} (p : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h : f ≫ p = g ≫ p) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance

lemma nonempty_lift_equalizer (x : X.GeomPt) (f g : X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g := by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac, Category.assoc, Category.assoc, equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h, equalizer.lift_ι _ h⟩⟩

lemma hom_ext {f g : X ⟶ Y} (p : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w : f ≫ p = g ≫ p) (h : ∀ x : X.GeomPt, x.push f = x.push g) : f = g := by
  have := isOpenImmersion_equalizer p w
  have he : IsIso (equalizer.ι f g) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)

end OverPoint

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Et.Map
section

/-!
# Induced morphism of small étale sites

We write `EtSite.map f` for the geometric morphism
`etSites.map f`, induced by a scheme morphism `f`.
See `OverMap` for API.
-/

section
open CategoryTheory AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}

abbrev etSites : Sites Scheme.{0} where
  obj := EtSite
  map := OverSite.map _ _
  map_id _ := OverSite.map_id ..
  map_comp := OverSite.map_comp _ _

namespace EtSite

abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f

@[simp] 
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  etSites.map_id X

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) :=
  etSites.map_comp f g

@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl

end EtSite

lemma etSites_map (f : X ⟶ Y) : etSites.map f = EtSite.map f := rfl

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Et.Hensel
section

/-!
# Lifting over henselian local rings

We work with Mathlib's `HenselianLocalRing`.
Via local presentations by standard étale algebras, we show smooth algebras
lift residue-field-valued points. In particular multivariate Hensel's lemma
(square system with unit Jacobian).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open IsLocalRing

/-- Strictly henselian local ring. -/
class StrictHenselian (R : Type*) [CommRing R] : Prop extends HenselianLocalRing R where
  sepClosed : IsSepClosed (ResidueField R)

instance fieldb140p0 : OAI.projectionType (@StrictHenselian.sepClosed) := @StrictHenselian.sepClosed

lemma isSepClosed_transfer {K L : Type*} [Field K] [Field L] [IsSepClosed L]
    (e : K ≃+* L) : IsSepClosed K := by
  refine IsSepClosed.of_exists_root K fun p _ hp hs => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero e.toRingHom p hp.degree_pos.ne' hs
  obtain ⟨y, rfl⟩ := (show Function.Surjective e.toRingHom from e.surjective) x
  rw [Polynomial.eval₂_at_apply, map_eq_zero] at hx
  exact ⟨y, hx⟩

instance (priority := 100) (K : Type*) [Field K] [IsSepClosed K] : StrictHenselian K where
  sepClosed := isSepClosed_transfer
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩).symm

namespace Hensel

open Polynomial

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

section

variable [Algebra A R]

private theorem stdEtale_pair_lift (P : StandardEtalePair A)
    (f : P.Ring →ₐ[A] ResidueField R) :
    ∃ g : P.Ring →ₐ[A] R, (IsScalarTower.toAlgHom A R (ResidueField R)).comp g = f := by
  have h := P.hasMap_X.map f
  obtain ⟨a, ha, ha'⟩ := ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mp (show HenselianLocalRing R from ‹_›)
    (P.f.map (algebraMap A R)) (P.monic_f.map _) (f P.X)
    (by rw [aeval_map_algebraMap]; exact h.1)
    (by rw [derivative_map, aeval_map_algebraMap]; exact h.isUnit_derivative_f.ne_zero)
  have ha'' : algebraMap R (ResidueField R) a = f P.X := ha'
  have hmap : P.HasMap a := by
    rw [Polynomial.IsRoot, eval_map_algebraMap] at ha
    refine ⟨ha, IsUnit.of_map (residue R) _ ?_⟩
    rw [← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply, ha'']
    exact h.2
  refine ⟨P.lift a hmap, P.hom_ext ?_⟩
  rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
  exact ha''

private theorem stdEtale_lift [Algebra.IsStandardEtale A S]
    (f : S →ₐ[A] ResidueField R) : ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation A S) := inferInstance
  obtain ⟨g, hg⟩ := stdEtale_pair_lift P.P (f.comp P.equivRing.symm.toAlgHom)
  refine ⟨g.comp P.equivRing.toAlgHom, fun s => ?_⟩
  simpa using DFunLike.congr_fun hg (P.equivRing s)

private theorem changeBase {B : Type*} [CommRing B] [Algebra A B] [Algebra B S]
    [IsScalarTower A B S] [Algebra.IsStandardEtale B S]
    (f : S →ₐ[A] ResidueField R) (g : B →ₐ[A] R)
    (hw : ∀ b, residue R (g b) = f (algebraMap B S b)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  let := g.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq fun a => (g.commutes a).symm
  let F : S →ₐ[B] ResidueField R :=
    { f with
      commutes' := by
        intro b
        rw [IsScalarTower.algebraMap_apply B R (ResidueField R)]
        exact (hw b).symm }
  obtain ⟨g', hg'⟩ := stdEtale_lift F
  exact ⟨g'.restrictScalars A, hg'⟩

private theorem mv_surjective {ι : Type*} (f : MvPolynomial ι A →ₐ[A] ResidueField R) :
    ∃ g : MvPolynomial ι A →ₐ[A] R, ∀ p, residue R (g p) = f p := by
  choose r hr using fun i => residue_surjective (f (MvPolynomial.X i))
  have h : (IsScalarTower.toAlgHom A R (ResidueField R)).comp (MvPolynomial.aeval r) = f := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hr i
  exact ⟨MvPolynomial.aeval r, DFunLike.congr_fun h⟩

/-- Smooth algebras lift points valued in the residue field of a henselian local ring. -/
theorem smooth_lift [Algebra.Smooth A S] (f : S →ₐ[A] ResidueField R) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := RingHom.ker_isPrime f.toRingHom
  obtain ⟨x, hx, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := RingHom.ker f.toRingHom)
  have hx : IsUnit (f x) := isUnit_iff_ne_zero.mpr hx
  let f' : Localization.Away x →ₐ[A] ResidueField R := IsLocalization.Away.liftAlgHom x hx
  obtain ⟨g, hg⟩ := mv_surjective
    (f'.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) _))
  obtain ⟨g', hg'⟩ := changeBase f' g hg
  refine ⟨g'.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg']
  simp [f']

end

variable {ι σ : Type*}

/-- Invert a presentation Jacobian to get a standard smooth algebra.
Compare Mathlib `RingTheory.Polynomial.UniversalFactorizationRing`
(Andrew Yang, étale instance there). -/
lemma standardSmooth_away_jacobian [Finite ι] [Finite σ]
    (P : Algebra.PreSubmersivePresentation A S ι σ) :
    Algebra.IsStandardSmooth A (Localization.Away P.jacobian) := by
  let Q := Algebra.PreSubmersivePresentation.localizationAway
    (Localization.Away P.jacobian) P.jacobian
  refine Algebra.SubmersivePresentation.isStandardSmooth
    ⟨Q.comp P, ?_⟩
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def, IsUnit.mul_iff]
  have : IsUnit (algebraMap S (Localization.Away P.jacobian) P.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit _
  dsimp only [Q]
  rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
  exact ⟨this, this⟩

lemma jacobian_lift [Finite ι] [Finite σ] [Algebra A R]
    (P : Algebra.PreSubmersivePresentation A S ι σ)
    (f : S →ₐ[A] ResidueField R) (h : IsUnit (f P.jacobian)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := standardSmooth_away_jacobian P
  obtain ⟨g, hg⟩ := smooth_lift
    (IsLocalization.Away.liftAlgHom (S := Localization.Away P.jacobian) _ h)
  refine ⟨g.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg]
  simp

/-- Multivariate Hensel lemma over a henselian local ring. -/
lemma exists_mv_root [Fintype ι] [DecidableEq ι]
    (P : ι → MvPolynomial ι R) (b : ι → R)
    (hb : ∀ i, (P i).eval b ∈ maximalIdeal R)
    (hj : IsUnit (Matrix.of fun i j => (MvPolynomial.pderiv j (P i)).eval b).det) :
    ∃ a : ι → R, (∀ i, (P i).eval a = 0) ∧ ∀ i, a i - b i ∈ maximalIdeal R := by
  let I := Ideal.span (Set.range P)
  let Q : Algebra.PreSubmersivePresentation R (MvPolynomial ι R ⧸ I) ι ι :=
    ⟨Algebra.Presentation.naive, id, Function.injective_id⟩
  let f₀ : MvPolynomial ι R →ₐ[R] ResidueField R :=
    (Algebra.ofId _ _).comp (MvPolynomial.aeval b)
  have hI : I ≤ RingHom.ker f₀ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change residue R (MvPolynomial.aeval b (P i)) = 0
    rw [MvPolynomial.aeval_eq_eval, residue_eq_zero_iff]
    exact hb i
  let f := Ideal.Quotient.liftₐ I f₀ (fun _ h => hI h)
  have hu : IsUnit (f Q.jacobian) := by
    rw [Q.jacobian_eq_jacobiMatrix_det]
    change IsUnit (residue R (MvPolynomial.aeval b Q.jacobiMatrix.det))
    apply IsUnit.map
    rw [MvPolynomial.aeval_eq_eval, RingHom.map_det, ← Matrix.det_transpose]
    convert hj using 3
    ext i j
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Q]
  obtain ⟨g, hg⟩ := jacobian_lift Q f hu
  let a := fun i => g (Q.val i)
  have he : MvPolynomial.aeval a = g.comp (MvPolynomial.aeval Q.val) := by
    ext; simp [a]
  refine ⟨a, fun i => ?_, fun i => ?_⟩
  · change MvPolynomial.eval a (Q.relation i) = 0
    rw [← MvPolynomial.aeval_eq_eval, he, AlgHom.comp_apply, Q.aeval_val_relation, map_zero]
  · dsimp only [a]
    rw [← residue_eq_zero_iff, map_sub, hg, sub_eq_zero]
    change residue R (MvPolynomial.aeval b (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]

end Hensel

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Et.Strict
section

/-!
# Strict local schemes

Use `IsStrictCenter a` if X is strictly local with closed point a;
if x is geometric we usually write `IsStrictCenter x.center`.

We also give the ring criterion for `StrictHenselian` used to
construct strict henselizations.
-/

section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}} {R : Type} [CommRing R]

lemma spMap_inj {S : Type} [CommRing S] : Function.Injective (Sp.map (A := R) (B := S)) :=
  Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map

/-- Section of an unramified morphism is an open immersion. -/
lemma isOpenImmersion_of_section (f : Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s : X ⟶ Y) (hs : s ≫ f = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W' := P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)

lemma section_rigidity (f : Y ⟶ X) (s : X ⟶ Y) [IsOpenImmersion s]
    (hs : s ≫ f = 𝟙 _) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) :
    (g ≫ f) ≫ s = g := by
  rw [← IsOpenImmersion.lift_fac s g h, Category.assoc _ _ f, hs, Category.comp_id]

/-- X is strictly local with closed point a. -/
structure IsStrictCenter (a : X) : Prop where
  section_through : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y), f y = a →
    ∃ s : X ⟶ Y, s ≫ f = 𝟙 _ ∧ s a = y

namespace IsStrictCenter

variable {a : X} (ha : IsStrictCenter a)
include ha

lemma isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : a ∈ Set.range f) : IsIso f := by
  obtain ⟨y, h⟩ := h
  obtain ⟨s, hs, -⟩ := ha.section_through f y h
  exact ⟨s, (cancel_mono f).mp (by simp [hs]), hs⟩

lemma eq_top (U : X.Opens) (h : a ∈ U) : U = ⊤ := by
  have := ha.isIso U.ι ⟨⟨a, h⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := U.ι.surjective x
  exact t.property

lemma specializes (x : X) : x ⤳ a := by
  rw [specializes_iff_forall_open]
  intro s hs h
  change x ∈ (⟨s, hs⟩ : X.Opens)
  rw [ha.eq_top ⟨s, hs⟩ h]
  trivial

lemma isClosed : IsClosed ({a} : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx
  exact ((ha.specializes x).antisymm (specializes_iff_mem_closure.mpr hx)).eq

lemma hom_ext {u v : X ⟶ Y} (f : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal f)]
    (h : u ≫ f = v ≫ f) {T : Scheme.{0}} (p : T ⟶ X)
    (hp : a ∈ Set.range p) (h' : p ≫ u = p ≫ v) :
    u = v := by
  obtain ⟨t, ht⟩ := hp
  have := OverPoint.isOpenImmersion_equalizer f h
  have := ha.isIso (equalizer.ι u v)
    ⟨equalizer.lift p h' t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, ht]⟩
  exact (cancel_epi _).mp (equalizer.condition u v)

lemma eq_of_center {u v : X ⟶ Y} (f : Y ⟶ X) [IsOpenImmersion (pullback.diagonal f)]
    (hu : u ≫ f = 𝟙 _) (hv : v ≫ f = 𝟙 _) (h : u a = v a) :
    u = v := by
  have := isOpenImmersion_of_section f v hv
  have H := ha.eq_top (u ⁻¹ᵁ v.opensRange) ⟨a, h.symm⟩
  have w : Set.range u ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    change x ∈ u ⁻¹ᵁ v.opensRange
    rw [H]
    trivial
  simpa [hu] using (section_rigidity f v hv u w).symm

variable {K : Type} [Field K]

lemma section_with (f : Y ⟶ X) [Etale f] (p : Sp K ⟶ Y) (hp : f (p default) = a) :
    ∃ s : X ⟶ Y, s ≫ f = 𝟙 _ ∧ (p ≫ f) ≫ s = p := by
  obtain ⟨s, h₁, h₂⟩ := ha.section_through f _ hp
  have := isOpenImmersion_of_section f s h₁
  refine ⟨s, h₁, section_rigidity f s h₁ p ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t default]
  exact ⟨a, h₂⟩

lemma exists_lift (f : Y ⟶ Z) [Etale f] (g : X ⟶ Z)
    (p : Sp K ⟶ Y) (q : Sp K ⟶ X) (hq : q default = a)
    (h : p ≫ f = q ≫ g) :
    ∃ l : X ⟶ Y, l ≫ f = g ∧ q ≫ l = p := by
  let t := pullback.lift p q h
  have ht : t ≫ pullback.snd f g = q := pullback.lift_snd ..
  obtain ⟨s, h₁, h₂⟩ := ha.section_with (pullback.snd f g) t
    (by rw [← Scheme.Hom.comp_apply, ht, hq])
  refine ⟨s ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp]
  · rw [← Category.assoc, ← ht, h₂]
    exact pullback.lift_fst ..

lemma of_iso (e : X ⟶ Y) [IsIso e] : IsStrictCenter (e a) := by
  constructor
  intro Z f _ z hz
  obtain ⟨s, h₁, h₂⟩ := ha.section_through (f ≫ inv e) z
    (by rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  refine ⟨inv e ≫ s, ?_, ?_⟩
  · apply (cancel_mono (inv e)).mp
    simp [h₁]
  · rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, h₂]

end IsStrictCenter

namespace Hensel

variable [HenselianLocalRing R]

open IsLocalRing

/-- Lift the residual point through an affine smooth map. -/
lemma affine_smooth_section {A : Type} [CommRing A]
    (f : Sp A ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ Sp A) (h : p ≫ f = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ Sp A, s ≫ f = 𝟙 _ ∧ Sp.map (residue R) ≫ s = p := by
  obtain ⟨f, rfl⟩ : ∃ f', Sp.map f' = f := ⟨_, Sp.map_pre _⟩
  obtain ⟨p, rfl⟩ : ∃ p', Sp.map p' = p := ⟨_, Sp.map_pre _⟩
  let := f.toAlgebra
  have : Algebra.Smooth R A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (Sp.map f) from inferInstance)
  rw [← Sp.map_comp] at h
  obtain ⟨g, hg⟩ := smooth_lift (R := R) (A := R)
    { p with commutes' := DFunLike.congr_fun (spMap_inj h) }
  refine ⟨Sp.map g.toRingHom, ?_, ?_⟩
  · rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg _ (RingHom.ext g.commutes)
  · rw [← Sp.map_comp]
    exact congrArg _ (RingHom.ext hg)

lemma smooth_section (f : X ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ X) (h : p ≫ f = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ X, s ≫ f = 𝟙 _ ∧ Sp.map (residue R) ≫ s = p := by
  obtain ⟨A, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := p default) (U := ⊤) trivial
  have w : Set.range p ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t default]
  obtain ⟨s, hs₁, hs₂⟩ := affine_smooth_section (j ≫ f) (IsOpenImmersion.lift j p w)
    (by rw [IsOpenImmersion.lift_fac_assoc, h])
  exact ⟨s ≫ j, by rw [Category.assoc, hs₁], by
    rw [← Category.assoc, hs₂, IsOpenImmersion.lift_fac]⟩

/-- Hensel lifting for smooth morphisms. -/
lemma exists_lift (f : X ⟶ Y) [Smooth f] (g : Sp R ⟶ Y)
    (p : Sp (ResidueField R) ⟶ X)
    (h : p ≫ f = Sp.map (residue R) ≫ g) :
    ∃ l : Sp R ⟶ X, l ≫ f = g ∧ Sp.map (residue R) ≫ l = p := by
  obtain ⟨s, h₁, h₂⟩ := smooth_section (pullback.snd f g) (pullback.lift _ _ h)
    (pullback.lift_snd ..)
  exact ⟨s ≫ pullback.fst _ _, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp], by
    rw [← Category.assoc, h₂, pullback.lift_fst]⟩

end Hensel

lemma spMap_field_closed [IsLocalRing R] {K : Type} [Field K] (f : R →+* K)
    [IsLocalHom f] (x : Sp K) :
    Sp.map f x = closedPoint R := by
  rw [Subsingleton.elim x (closedPoint K)]
  exact comap_closedPoint f

lemma isStrictCenter_closedPoint (R : Type) [CommRing R] [StrictHenselian R] :
    IsStrictCenter (X := Sp R) (closedPoint R) where
  section_through f _ y hy := by
    obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (Sp.map (residue R)) y
      (hy.trans (spMap_field_closed ..).symm)
    obtain ⟨s, h₁, h₂⟩ := Hensel.smooth_section f p hp₁
    exact ⟨s, h₁, by rw [← h₂, Scheme.Hom.comp_apply, spMap_field_closed] at hp₂; exact hp₂⟩

lemma isStrictCenter_field {K : Type} [Field K] [IsSepClosed K] (a : Sp K) :
    IsStrictCenter a := by
  rw [Subsingleton.elim a (closedPoint K)]
  exact isStrictCenter_closedPoint _

open Polynomial hiding map_ne_zero
open scoped Polynomial

namespace StrictHenselian

lemma of_lift_simple [IsLocalRing R] {K : Type*} [Field K] [IsSepClosed K]
    (v : R →+* K) [IsLocalHom v]
    (h : ∀ p : R[X], p.Monic → ∀ a : K, p.eval₂ v a = 0 →
      p.derivative.eval₂ v a ≠ 0 → ∃ r : R, p.IsRoot r ∧ v r = a) :
    StrictHenselian R := by
  let f := ResidueField.lift v
  have he : f.comp (residue R) = v := by ext; simp [f]
  have he₁ (p : R[X]) (a : ResidueField R) : p.eval₂ v (f a) = f (aeval a p) := by
    rw [← he, aeval_def, ResidueField.algebraMap_eq]
    rw [← eval₂_map, eval₂_at_apply, eval_map]
  have : HenselianLocalRing R := by
    apply ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mpr
    intro p hp a ha ha'
    obtain ⟨r, hr, hr'⟩ := h p hp (f a) (by rw [he₁, ha, map_zero])
      (by rw [he₁, map_ne_zero]; exact ha')
    exact ⟨r, hr, f.injective ((DFunLike.congr_fun he r).trans hr')⟩
  refine ⟨IsSepClosed.of_exists_root _ fun p hm hi hs => ?_⟩
  obtain ⟨a, ha⟩ := IsSepClosed.exists_eval₂_eq_zero f p hi.degree_pos.ne' hs
  have ha' : p.derivative.eval₂ f a ≠ 0 := by
    have := IsCoprime.map hs (eval₂RingHom f a)
    change IsCoprime (p.eval₂ f a) (p.derivative.eval₂ f a) at this
    intro h0; simp [ha, h0] at this
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue R) (p.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)) hm
  rw [derivative_map] at ha'
  rw [eval₂_map, he] at ha ha'
  obtain ⟨r, hr, -⟩ := h q hq a ha ha'
  exact ⟨residue R r, by rw [eval_map, eval₂_at_apply, hr, map_zero]⟩

end StrictHenselian

namespace Hensel

variable {A : Type} [CommRing A] {K : Type} [Field K]

/-- A map from A to R has the étale lifting property (relative to v). -/
def EtaleLifting (i : A →+* R) (v : R →+* K) : Prop :=
  ∀ {B : Type} [CommRing B] (f : A →+* B), RingHom.Etale f →
    ∀ g : B →+* K, g.comp f = v.comp i →
      ∃ u : B →+* R, u.comp f = i ∧ v.comp u = g

namespace EtaleLifting

variable {i : A →+* R} {v : R →+* K} (h : EtaleLifting i v)

lemma of_scheme
    (h : ∀ {Y : Scheme.{0}} (f : Y ⟶ Sp A) [Etale f]
      (g : Sp K ⟶ Y), g ≫ f = Sp.map v ≫ Sp.map i →
        ∃ u : Sp R ⟶ Y, u ≫ f = Sp.map i ∧ Sp.map v ≫ u = g) :
    EtaleLifting i v := by
  intro B _ f hf g he
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr hf
  obtain ⟨u, h₁, h₂⟩ := h (Sp.map f) (Sp.map g)
    (by rw [← Sp.map_comp, he, Sp.map_comp])
  exact ⟨Sp.pre u, spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₁]),
    spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₂])⟩

include h

lemma isUnit (a : A) (ha : IsUnit (v (i a))) : IsUnit (i a) := by
  obtain ⟨u, hu, -⟩ := h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g := v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u

lemma lift_simple (p : A[X]) (hp : p.Monic) (a : K)
    (ha : p.eval₂ (v.comp i) a = 0)
    (ha' : p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r : R, (p.map i).IsRoot r ∧ v r = a := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let := (v.comp i).toAlgebra
  let g := P.lift a ⟨ha, isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u, h₁, h₂⟩ := h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X, ?_, (DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let := i.toAlgebra
  let f : P.Ring →ₐ[A] R := { u with commutes' := DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot, eval_map]
  exact (P.hasMap_X.map f).1

end EtaleLifting
end Hensel

lemma isLocalRing_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : IsLocalRing R := by
  have := f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f, ← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)

lemma StrictHenselian.of_approx {K : Type} [Field K] [IsSepClosed K]
    (v : R →+* K)
    (h : ∀ s : Set R, s.Finite →
      ∃ (A : Type) (_ : CommRing A) (i : A →+* R),
        Hensel.EtaleLifting i v ∧ s ⊆ Set.range i) :
    IsLocalHom v ∧ StrictHenselian R := by
  have : IsLocalHom v := by
    constructor
    intro x
    obtain ⟨A, _, i, hi, hx⟩ := h _ (Set.finite_singleton x)
    obtain ⟨a, rfl⟩ := hx (Set.mem_singleton x)
    exact hi.isUnit a
  have := isLocalRing_of_local v
  refine ⟨inferInstance, of_lift_simple v ?_⟩
  intro p hp a ha ha'
  obtain ⟨A, _, i, hi, hr⟩ := h _ (p.support.finite_toSet.image p.coeff)
  have hl : p ∈ lifts i := by
    apply p.lifts_iff_coeff_lifts.mpr
    intro n
    by_cases hn : p.coeff n = 0
    · exact ⟨0, (map_zero i).trans hn.symm⟩
    · exact hr ⟨n, mem_support_iff.mpr hn, rfl⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  rw [derivative_map] at ha'
  rw [eval₂_map] at ha ha'
  exact hi.lift_simple q hq a ha ha'

lemma strict_of_center {a : Sp R} (ha : IsStrictCenter a) :
    StrictHenselian R := by
  obtain ⟨x, rfl⟩ := OverPoint.center_surjective a
  apply (StrictHenselian.of_approx (Sp.pre x.hom) ?_).2
  intro s _
  refine ⟨R, inferInstance, RingHom.id _, Hensel.EtaleLifting.of_scheme ?_, fun r _ => ⟨r, rfl⟩⟩
  intro Y f _ g hg
  exact ha.exists_lift _ _ _ _ (by rw [Sp.map_pre]; rfl) hg

lemma IsStrictCenter.unique {a b : X} (ha : IsStrictCenter a) (hb : IsStrictCenter b) :
    a = b :=
  ((hb.specializes a).antisymm (ha.specializes b)).eq

theorem isStrictCenter_iff (a : X) :
    IsStrictCenter a ↔ ∃ (R : Type) (_ : CommRing R) (_ : StrictHenselian R)
      (e : Sp R ≅ X), e.hom (closedPoint R) = a := by
  constructor
  · intro ha
    obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := a) (U := ⊤) trivial
    have := ha.isIso j hj
    have := strict_of_center (ha.of_iso (inv j))
    exact ⟨R, _, this, asIso j,
      ((isStrictCenter_closedPoint R).of_iso j).unique ha⟩
  · rintro ⟨R, _, _, e, rfl⟩
    exact (isStrictCenter_closedPoint R).of_iso e.hom

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Et.Basis
section

/-!
# Affine étale neighborhood towers
-/

section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y : Scheme.{0}}

/-- A directed tower of pointed affine étale neighborhoods,
cofinal for taking stalks.

The key property `dominates` says that any pointed étale map into
a stage is dominated by some transition map into that stage.
-/
structure AffineBasis (x : X.GeomPt) where
  Idx : Type
  [order : Preorder Idx]
  [directed : IsDirectedOrder Idx]
  [nonempty : Nonempty Idx]
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  pt (i : Idx) : x.Lift (map i)
  trans {i j : Idx} (h : i ≤ j) : Sp (ring j) ⟶ Sp (ring i)
  trans_id (i : Idx) : trans (le_refl i) = 𝟙 _
  trans_comp {i j k : Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    trans h₂ ≫ trans h₁ = trans (h₁.trans h₂)
  trans_map {i j : Idx} (h : i ≤ j) : trans h ≫ map i = map j
  pt_trans {i j : Idx} (h : i ≤ j) : (pt j).hom ≫ trans h = (pt i).hom
  dominates (i : Idx) {Y : Scheme.{0}} (f : Y ⟶ Sp (ring i)) [Etale f]
    (t : (pt i).up.Lift f) :
    ∃ j, ∃ h : i ≤ j, ∃ g : Sp (ring j) ⟶ Y, g ≫ f = trans h ∧ (pt j).hom ≫ g = t.hom

namespace AffineBasis
instance fieldb142p0 : OAI.projectionType (@order) := @order
instance fieldb142p1 : OAI.projectionType (@directed) := @directed
instance fieldb142p2 : OAI.projectionType (@nonempty) := @nonempty
instance fieldb142p3 : OAI.projectionType (@cr) := @cr
instance fieldb142p4 : OAI.projectionType (@et) := @et
@[simp] alias projb142p5 := trans_id
@[simp] alias projb142p6 := trans_comp
@[simp] alias projb142p7 := trans_map
@[simp] alias projb142p8 := pt_trans

variable {x : X.GeomPt} (B : x.AffineBasis)

lemma exists_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ i, ∃ g : Sp (B.ring i) ⟶ Y, g ≫ f = B.map i ∧ (B.pt i).hom ≫ g = t.hom := by
  obtain ⟨i⟩ := B.nonempty
  let p := pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j, h, g, hg₁, hg₂⟩ := B.dominates i (pullback.fst (B.map i) f)
    ⟨p, pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j, g ≫ pullback.snd _ _, ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, trans_map]
  · rw [← Category.assoc, hg₂]; exact pullback.lift_snd ..

end AffineBasis

/-- A small family of affine étale neighborhoods providing Zariski covers
of all étale charts. -/
structure SmallAtlas (X : Scheme.{0}) where
  Idx : Type
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  covers {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y) :
    ∃ i, ∃ g : Sp (ring i) ⟶ Y, IsOpenImmersion g ∧ g ≫ f = map i ∧ y ∈ Set.range g

instance fieldb142p9 : OAI.projectionType (@SmallAtlas.cr) := @SmallAtlas.cr
instance fieldb142p10 : OAI.projectionType (@SmallAtlas.et) := @SmallAtlas.et

instance : Nonempty (SmallAtlas X) := by
  let e := equivSmallModel.{0} X.AffineEtale
  let R (i) := (e.inverse.obj i).left.unop
  refine ⟨{
    Idx := SmallModel.{0} X.AffineEtale
    ring := fun i => R i
    map := fun i => (e.inverse.obj i).hom
    et := fun i => (e.inverse.obj i).prop
    covers := ?_
  }⟩
  intro Y f _ y
  obtain ⟨A, g, hg, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
  let U := Scheme.AffineEtale.mk (g ≫ f)
  let i := e.functor.obj U
  let h := (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l : Sp (R i) ⟶ Spec A := h.hom.left
  have : IsIso l := inferInstanceAs (IsIso h.hom.left)
  refine ⟨i, l ≫ g, inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b, hb⟩ := l.surjective a
    exact ⟨b, show g (l b) = _ by rw [hb, ha]⟩

namespace SmallAtlas

variable (A : SmallAtlas X) (x : X.GeomPt)

/-- Category of pointed neighborhoods in a small atlas. -/
structure Nbhd where
  i : A.Idx
  pt : x.Lift (A.map i)

namespace Nbhd
variable {A x}

abbrev sp (N : A.Nbhd x) := Sp (A.ring N.i)
abbrev map (N : A.Nbhd x) : N.sp ⟶ X := A.map N.i

structure Hom (M N : A.Nbhd x) where
  left : M.sp ⟶ N.sp
  w : left ≫ N.map = M.map
  fac : M.pt.hom ≫ left = N.pt.hom

lemma Hom.ext {M N : A.Nbhd x} {u v : Hom M N} (h0 : @u.left = @v.left) : u = v := by
  cases u; cases v; cases h0; rfl

@[simp] alias projb142p11 := Hom.w
@[simp] alias projb142p12 := Hom.fac
@[simp] lemma Hom.fac_assoc {M N : A.Nbhd x} (p : Hom M N) {Y : Scheme} (g : N.sp ⟶ Y) :
    M.pt.hom ≫ p.left ≫ g = N.pt.hom ≫ g := by rw [← Category.assoc, p.fac]

instance : SmallCategory (A.Nbhd x) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨f.left ≫ g.left, by simp, by simp⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

variable (A)

private lemma factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ N : A.Nbhd x, ∃ g : N.sp ⟶ Y, g ≫ f = N.map ∧ N.pt.hom ≫ g = t.hom := by
  obtain ⟨i, g, hg, h, ht⟩ := A.covers f t.up.center
  obtain ⟨s⟩ := (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i, s.hom, by rw [← h, s.fac_assoc]; exact t.fac⟩, g, h, s.fac⟩

variable {A}

private lemma factor' (N : A.Nbhd x) {f : Y ⟶ N.sp} [Etale f] (t : N.pt.up.Lift f) :
    ∃ M : A.Nbhd x, ∃ u : M ⟶ N, ∃ g : M.sp ⟶ Y,
      g ≫ f = u.left ∧ M.pt.hom ≫ g = t.hom := by
  obtain ⟨M, g, h₁, h₂⟩ := factor A (x := x) (f := f ≫ N.map)
    ⟨t.hom, by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M, ⟨g ≫ f, by rwa [Category.assoc], ?_⟩, g, rfl, h₂⟩
  rw [← Category.assoc, h₂]; exact t.fac

instance : IsCofiltered (A.Nbhd x) where
  nonempty := by
    obtain ⟨N, -⟩ := factor A (x := x) (f := 𝟙 X) ⟨x.hom, Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N := by
    let p := pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T, u, g, h₁, h₂⟩ := factor' M (f := pullback.fst M.map N.map)
      ⟨p, pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T, u, ⟨g ≫ pullback.snd _ _, ?_, ?_⟩, trivial⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁, u.w]
    · rw [← Category.assoc, h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v := by
    have := isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩ := (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T, a, g, h, -⟩ := factor' M t
    refine ⟨T, a, Hom.ext ?_⟩
    change a.left ≫ u.left = a.left ≫ v.left
    rw [← h, Category.assoc, Category.assoc, equalizer.condition]

private lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, v ≫ f = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F (F.map p ≫ g ≫ f) (F.map q)
  exact ⟨k, t ≫ q, F.map t ≫ F.map p ≫ g, by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩

open Opposite

variable (A x) in
include A in
private theorem basis_exists : Nonempty (AffineBasis x) := by
  obtain ⟨I, _, _, _, G, _⟩ := IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F := G.leftOp
  have : F.Initial := by unfold F; infer_instance
  refine ⟨{
    Idx := I
    ring := fun i => A.ring (F.obj (op i)).i
    map := fun i => (F.obj (op i)).map
    pt := fun i => (F.obj (op i)).pt
    trans := fun h => (F.map (homOfLE h).op).left
    trans_id := fun i => congrArg Hom.left (F.map_id _)
    trans_comp := ?_
    trans_map := fun _ => Hom.w _
    pt_trans := fun _ => Hom.fac _
    dominates := ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M, u, g, h₁, h₂⟩ := factor' (F.obj (op i)) t
    obtain ⟨k, p, q, h⟩ := factors_initial F u
    refine ⟨k.unop, leOfHom p.unop, q.left ≫ g, ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc, h₂]

end Nbhd
end SmallAtlas

instance (x : X.GeomPt) : Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty : SmallAtlas X) x

def basis (x : X.GeomPt) : AffineBasis x := Classical.ofNonempty

end OAI.NumberTheory.Transcendence.OverPoint

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
section

/-! # Global sections and functor of points

Thin API to compute on global sections via unbundled points of schemes.
* `Sp.adj`: adjunction for affine schemes.
* `x.evalΓ`: evaluation of global sections at a point.
* `f.unitMap`: pullback of global units.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]

lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    (f ≫ g).appTop z = f.appTop (g.appTop z) := rfl

lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl

namespace Sp

@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r

@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x

/-- Γ-Sp adjunction with unbundled rings. -/
def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))

lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl

lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = X.toSpecΓ ≫ map f := rfl

@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl

@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]

@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]

lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj (f ≫ g) r = f.appTop (adj g r) := rfl

@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj (f ≫ map g) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]

@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm

lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]

end Sp

namespace Scheme.pt

/-- Evaluation on global sections at a point. -/
def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom

lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl

lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _

@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)

lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl

@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl

@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]

@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]

variable [IsLocalRing A]

@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)

lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']

lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _

lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]

lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _

end Scheme.pt

lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]

lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]

lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]

namespace Scheme.Hom

/-- Pullback of global units. -/
def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom

@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl

@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl

@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    (f ≫ g).unitMap u = f.unitMap (g.unitMap u) := rfl

end Scheme.Hom

namespace Scheme.pt

/-- Evaluation of global units at a point. -/
def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom

@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl

@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)

lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl

end Scheme.pt

end AlgebraicGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Et.Loc
section

/-!
# Strict localization at a geometric point

For `x : X.GeomPt`:

* `x.O` is a strictly henselian ring, with local map
  `x.val : x.O →+* x.Ω`.
* `x.locMap : x.loc ⟶ X` is the structure morphism, where
  `x.loc` is an abbreviation for `Sp x.O`.
* `x.locPt : x.loc.GeomPt` is the canonical lift of x
  (see also `x.locLift`).
* `x.mapLoc f : x.loc ⟶ (x.push f).loc` for scheme maps f;
  an isomorphism if f is étale.
* `t.span : x.loc ⟶ Y` extends any lift t of x along an
  étale morphism `Y ⟶ X`.

See `factor_loc` and `loc_ext` for the universal property
of the strict localization; see also `cone_exists` and
`proj_ext` (limit of the neighborhood tower).
-/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y Z : Scheme.{0}} (x : X.GeomPt)

section

abbrev Idx := x.basis.Idx
abbrev stage (i : x.Idx) : X.EtChart := .of (x.basis.map i)

def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)

@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _

lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)

lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])

end

private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)

def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)

section

def O : Type := x.locRing

instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)

abbrev loc := Sp x.O

end

def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i

section

@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm

lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩

lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩

lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩

def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)

@[simp] 
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    x.proj j ≫ x.basis.trans h = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))

lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), p j ≫ x.basis.trans e = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, f ≫ x.proj i = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]

lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, f ≫ x.proj i = g ≫ x.proj i) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]

def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  x.proj i ≫ x.basis.map i

@[simp] 
lemma proj_map (i : x.Idx) :
    x.proj i ≫ x.basis.map i = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = x.proj j ≫ x.basis.map j
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]

lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, Sp.map v ≫ x.proj i = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩

def val : x.O →+* x.Ω := x.val_exists.choose

lemma val_proj (i : x.Idx) : Sp.map x.val ≫ x.proj i = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i

lemma val_locMap : Sp.map x.val ≫ x.locMap = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]

def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩

abbrev locPt : x.loc.GeomPt := x.locLift.up

lemma locPt_hom : x.locPt.hom = Sp.map x.val := rfl

@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up

@[simp] 
lemma locPt_locMap : x.locPt.hom ≫ x.locMap = x.hom := x.val_locMap

@[simp] 
lemma locPt_proj (i : x.Idx) : x.locPt.hom ≫ x.proj i = (x.basis.pt i).hom := x.val_proj i

lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = Sp.map x.val ≫ x.proj i at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨x.proj j ≫ g, by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩

private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩

instance : StrictHenselian x.O := x.strict_aux.2
instance : IsLocalHom x.val := x.strict_aux.1

@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _

lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _

end
end OAI.NumberTheory.Transcendence.OverPoint

section
namespace OAI.NumberTheory.Transcendence

variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]

/-- A lifting property enjoyed by étale maps and strict localizations:
unique lifting with respect to any field-valued closed point
of a strictly local scheme. -/
class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v

namespace StrictUniqueLift

lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : a ≫ f = p ≫ g) :
    ∃ l : T ⟶ X, l ≫ f = g ∧ p ≫ l = a := existsLift p h g a w

lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : u ≫ f = v ≫ f) (e : p ≫ u = p ≫ v) : u = v := homExt p h w e

instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e

instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift (f ≫ g) where
  existsLift p h k a w := by
    obtain ⟨b, hb, h'⟩ := exists_lift g p h k (a ≫ f) (by rwa [Category.assoc])
    obtain ⟨l, hl, h''⟩ := exists_lift f p h b a h'.symm
    exact ⟨l, by rw [← Category.assoc, hl, hb], h''⟩
  homExt p h u v w e := by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc, ← Category.assoc, e]

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift (f ≫ g)] : StrictUniqueLift f where
  existsLift p h k a w := by
    obtain ⟨l, hl, e⟩ := exists_lift (f ≫ g) p h (k ≫ g) a
      (by rw [← Category.assoc, w, Category.assoc])
    exact ⟨l, ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc, e, w]), e⟩
  homExt p h _ _ w e := ext (f ≫ g) p h
    (by rw [← Category.assoc, ← Category.assoc, w]) e

lemma base_change {S : Scheme.{0}} {i : X ⟶ Y} {j : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (H : IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w := by
    obtain ⟨b, hb, e⟩ := exists_lift f p h (k ≫ g) (a ≫ i)
      (by rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    obtain ⟨l, h₁, h₂⟩ := H.exists_lift b k hb
    exact ⟨l, h₂, H.hom_ext (by rw [Category.assoc, h₁, e])
      (by rw [Category.assoc, h₂, w])⟩
  homExt p h _ _ w e := H.hom_ext (ext f p h
    (by rw [Category.assoc, Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    (by rw [← Category.assoc, ← Category.assoc, e])) w

end StrictUniqueLift

namespace OverPoint

variable (x : X.GeomPt)

instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g (a ≫ x.proj i) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])

/-- Universal property of the strict localization (existence). -/
lemma factor_loc (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    (g : T ⟶ X) (m : Sp K ⟶ Sp x.Ω) (w : m ≫ x.hom = p ≫ g) :
    ∃ l : T ⟶ x.loc, l ≫ x.locMap = g ∧ p ≫ l = m ≫ x.locPt.hom :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])

lemma loc_ext (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    {u v : T ⟶ x.loc} (w : u ≫ x.locMap = v ≫ x.locMap) (e : p ≫ u = p ≫ v) :
    u = v := StrictUniqueLift.ext _ p h w e

lemma locMap_isIso (h : IsStrictCenter x.center) : IsIso x.locMap := by
  obtain ⟨s, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s, x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_, h₁⟩
  rw [← Category.assoc, x.locPt_locMap, h₂, Category.comp_id]

lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : u ≫ f = v ≫ f) (e : x.locPt.hom ≫ u = x.locPt.hom ≫ v) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e

namespace Lift

variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)

lemma span_exists : ∃ l : x.loc ⟶ Y, l ≫ f = x.locMap ∧ x.locPt.hom ≫ l = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)

def span : x.loc ⟶ Y := t.span_exists.choose

@[simp] lemma span_fac : t.span ≫ f = x.locMap :=
  t.span_exists.choose_spec.1

@[simp] lemma locPt_span : x.locPt.hom ≫ t.span = t.hom :=
  t.span_exists.choose_spec.2

lemma eq_span (u : x.loc ⟶ Y) (w : u ≫ f = x.locMap)
    (e : x.locPt.hom ≫ u = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])

lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : g ≫ f' = f) :
    (t.post g w).span = t.span ≫ g := by
  symm
  exact eq_span _ _ (by simp [w]) (by rw [← Category.assoc, locPt_span]; rfl)

lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩

instance : StrictUniqueLift t.span := by
  have : StrictUniqueLift (t.span ≫ f) := by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f

end Lift

@[simp] 
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = t.span ≫ i.left := t.span_post i.left i.w

@[simp] lemma span_proj (i : x.Idx) : (x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm

@[simp] lemma span_locLift : x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm

variable (f : X ⟶ Y)

lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    l ≫ (x.push f).locMap = x.locMap ≫ f ∧
    x.locPt.hom ≫ l = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)

/-- Functoriality of strict localization. -/
def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose

@[simp] 
lemma mapLoc_locMap :
    x.mapLoc f ≫ (x.push f).locMap = x.locMap ≫ f :=
  (x.mapLoc_exists f).choose_spec.1

@[simp] 
lemma locPt_mapLoc :
    x.locPt.hom ≫ x.mapLoc f = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2

@[simp] lemma locPt_mapLoc_assoc {W : Scheme.{0}} (g : (x.push f).loc ⟶ W) :
    x.locPt.hom ≫ x.mapLoc f ≫ g = (x.push f).locPt.hom ≫ g := by
  rw [← Category.assoc, locPt_mapLoc]

@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)

/-- `mapLoc` with explicit target point. -/
def mapLocTo (y : Y.GeomPt) (h : x.push f = y) : x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f

@[simp] 
lemma mapLocTo_locMap (y : Y.GeomPt) (h : x.push f = y) :
    x.mapLocTo f y h ≫ y.locMap = x.locMap ≫ f := by
  subst y; exact mapLoc_locMap ..

@[simp] lemma push_mapLocTo (y : Y.GeomPt) (h : x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt := by
  subst y; exact push_mapLoc ..

lemma mapLocTo_rfl : x.mapLocTo f _ rfl = x.mapLoc f := rfl

@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))

lemma mapLocTo_comp (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) :
    x.mapLocTo f y h ≫ y.mapLocTo g z k =
      x.mapLocTo (f ≫ g) z (by rw [push_comp, h, k]) :=
  x.ext_loc z.locMap (by simp; rw [← Category.assoc, mapLocTo_locMap, Category.assoc])
    ((push_eq_iff ..).mp (by rw [push_comp, push_mapLocTo, push_mapLocTo, push_mapLocTo]))

/-- Definitional boundary variant (only at default transparency);
`mapLocTo_comp` can be easier for rewrites. -/
lemma mapLoc_comp (g : Y ⟶ Z) :
    x.mapLoc (f ≫ g) = x.mapLoc f ≫ (x.push f).mapLoc g :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm

lemma mapLoc_id : x.mapLoc (𝟙 _) = 𝟙 x.loc := x.mapLocTo_id

lemma span_map {i : Z ⟶ T} {u : Z ⟶ X} {v : T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w : CommSq i u v f) (t : x.Lift u) :
    x.mapLoc f ≫ (t.map w).span = t.span ≫ i := by
  apply x.ext_loc v
  · rw [Category.assoc, Lift.span_fac, mapLoc_locMap, Category.assoc, w.w,
      ← Category.assoc, Lift.span_fac]
  · rw [← Category.assoc, locPt_mapLoc, Lift.locPt_span, ← Category.assoc, Lift.locPt_span, Lift.hom_map]

section
variable [StrictUniqueLift f]

@[simp] 
lemma locLift_mapLoc :
    x.locLift.hom ≫ x.mapLoc f = (x.push f).locLift.hom := x.locPt_mapLoc f

@[simp] lemma locLift_span : (x.push f).locLift.hom ≫ (x.taut f).span = x.hom :=
  (x.taut f).locPt_span

@[simp] lemma mapLoc_span : x.mapLoc f ≫ (x.taut f).span = x.locMap :=
  x.ext_loc f (by simp) (by rw [← Category.assoc, locPt_mapLoc, Lift.locPt_span, locPt_locMap])

instance : IsIso (x.mapLoc f) := by
  obtain ⟨g, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by simp)
  exact ⟨g,
    x.ext_loc x.locMap (by simp [h₁]) (by rw [← Category.assoc, locPt_mapLoc, h₂, Category.comp_id]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc, mapLoc_locMap, ← Category.assoc, h₁, Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc, h₂]; simp)⟩

instance (y : Y.GeomPt) (h : x.push f = y) : IsIso (x.mapLocTo f y h) := by
  subst y
  rw [mapLocTo_rfl]
  infer_instance

end

variable {x f}

namespace Lift

variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)

/-- Strict localization upstairs to downstairs. -/
abbrev down : t.up.loc ⟶ x.loc := t.up.mapLocTo f x t.push_up

@[simp] 
lemma down_span : t.down ≫ t.span = t.up.locMap := by
  induction x, t using Lift.induction with
  | taut y => exact y.mapLoc_span f

omit [StrictUniqueLift f] in
@[simp] 
lemma locPt_down : t.up.locPt.hom ≫ t.down = x.locPt.hom := by
  induction x, t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f

end Lift

variable (x f)

def mapO : (x.push f).O →+* x.O := Sp.pre (x.mapLoc f)

@[simp] lemma spMap_mapO : Sp.map (x.mapO f) = x.mapLoc f := Sp.map_pre _

@[simp] lemma val_mapO (a : (x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp, spMap_mapO]; exact x.locPt_mapLoc f)) a

instance : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)

lemma mapO_id : x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))

lemma mapO_comp (g : Y ⟶ Z) :
    x.mapO (f ≫ g) = (x.mapO f).comp ((x.push f).mapO g) := by
  have h : Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      x.mapLoc f ≫ (x.push f).mapLoc g := by
    rw [Sp.map_comp, spMap_mapO, spMap_mapO]
  exact spMap_inj ((x.spMap_mapO (f ≫ g)).trans ((x.mapLoc_comp f g).trans h.symm))

lemma bijective_pre {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A)
    [IsIso g] : Function.Bijective (Sp.pre g) := by
  have l : (Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r : (Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g := Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_, DFunLike.congr_fun r b⟩⟩

lemma bijective_mapO [StrictUniqueLift f] : Function.Bijective (x.mapO f) :=
  bijective_pre _

/-- Canonical point with values in the strict localization. -/
def locPoint : X.pt x.O := ⟨x.locMap⟩

@[simp] 
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt

lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.mapLoc_locMap f)

/-- Map from the local ring. -/
def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint

instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance

lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..

lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl) := by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map, ptOs_ofOs, locPoint_mapO]
  rw [← x.ptOs_ofOs, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map]
  rfl

/-- Germ of a global section. -/
def germ : Γ(X, ⊤) →+* x.O := x.locPoint.evalΓ

lemma germ_def (s : Γ(X, ⊤)) : x.germ s = Sp.global.symm (x.locMap.appTop s) := rfl

lemma ofOs_germOs_top (s : Γ(X, ⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..

lemma germ_naturality (s : Γ(Y, ⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, locPoint_mapO]
  rfl

lemma val_locPoint : x.locPoint.map x.val = x.pt := Scheme.pt.ext x.val_locMap

lemma val_germ (s : Γ(X, ⊤)) : x.val (x.germ s) = x.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, val_locPoint]

lemma germ_isUnit (s : Γ(X, ⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s := by
  rw [← x.support_locPoint, Scheme.pt.support_basicOpen_iff_evalΓ, germ]

end OverPoint
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Et.LocFlat
section

/-!
# Flatness of strict localization

Via equational criterion and the direct limit presentation.
-/

section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y : Scheme.{0}} (x : X.GeomPt)

instance {i j : x.Idx} (h : i ≤ j) : Etale (x.basis.trans h) := by
  have : Etale (x.basis.trans h ≫ x.basis.map i) := by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)

lemma flat_stageMap {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).Flat := by
  have : Flat (Sp.map (x.stageMap i j h)) := by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this

private lemma spread_rel (i : x.Idx) {ι : Type} [Fintype ι]
    (f : ι → x.basis.ring i) (v : ι → x.O)
    (h : ∑ n, x.ofStage i (f n) * v n = 0) :
    ∃ k, ∃ e : i ≤ k, ∃ w : ι → x.basis.ring k,
      (∀ n, x.ofStage k (w n) = v n) ∧
      ∑ n, x.stageMap i k e (f n) * w n = 0 := by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j, hj⟩ := ((Set.finite_range l).insert i).bddAbove
  have e : i ≤ j := hj (Set.mem_insert _ _)
  have e' (n) : l n ≤ j := hj (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  let b (n) := x.stageMap _ _ (e' n) (a n)
  have hv (n) : x.ofStage j (b n) = v n := by simpa [b] using ha n
  have h' : x.ofStage j (∑ n, x.stageMap _ _ e (f n) * b n) = x.ofStage j 0 := by
    simpa [hv]
  obtain ⟨k, d, hk⟩ := x.ofStage_eq h'
  refine ⟨k, e.trans d, fun n => x.stageMap _ _ d (b n), by simp [hv], ?_⟩
  rw [← x.stageMap_comp]
  simpa using hk

lemma flat_ofStage (i : x.Idx) : (x.ofStage i).Flat := by
  let := (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k, e, w, hv, hw⟩ := x.spread_rel i f v h
  let := (x.stageMap _ _ e).toAlgebra
  obtain ⟨m, a, u, h₁, h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R := x.basis.ring i) (M := x.basis.ring k)).mp
      (x.flat_stageMap e) (f := f) (x := w) hw
  refine ⟨m, a, fun j => x.ofStage k (u j), fun n => ?_, h₂⟩
  rw [← hv n, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul, ofStage_stageMap]

instance (i : x.Idx) : Flat (x.proj i) := Flat.SpecMap_iff.mpr (x.flat_ofStage i)

instance : Flat x.locMap := by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance

lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc, w, e])⟩)

lemma faithfullyFlat_ofOs : x.ofOs.FaithfullyFlat := by
  have h : Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let := x.ofOs.toAlgebra
  have : Module.Flat (X.Os x.center) x.O := Flat.SpecMap_iff.mp h
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

lemma ofOs_injective : Function.Injective x.ofOs := x.faithfullyFlat_ofOs.injective

lemma germ_eq_iff (s t : Γ(X, ⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t := by
  rw [← x.ofOs_injective.eq_iff, x.ofOs_germOs_top, x.ofOs_germOs_top]

lemma ext_germ {s t : Γ(X, ⊤)} (h : ∀ x : X.GeomPt, x.germ s = x.germ t) : s = t := by
  apply X.germOs_ext
  intro y _
  obtain ⟨x, rfl⟩ := center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)

lemma fpqc_ofOs : Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs

lemma ext_locMap {f g : X ⟶ Y}
    (h : ∀ x : X.GeomPt, x.locMap ≫ f = x.locMap ≫ g) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x, rfl⟩ := center_surjective y
  obtain ⟨_, _⟩ := x.fpqc_ofOs
  have := Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs), Scheme.pt.hom_pt, Scheme.pt.hom_pt,
    ← Category.assoc, ← Category.assoc, e]
  exact h x

lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center} := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have := x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp, (Sp.map x.ofOs).surjective.range_eq, Set.image_univ]
  exact Scheme.range_fromSpecStalk

section
variable (f : Y ⟶ X) [StrictUniqueLift f]

lemma exists_lift_strict (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x.hom) y default h
  obtain ⟨p, rfl⟩ := center_surjective p
  let a := p.hom ≫ pullback.fst f x.hom
  let b := p.hom ≫ pullback.snd f x.hom
  obtain ⟨l, w, e⟩ := StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a, b, pullback.condition])
  refine ⟨⟨l, w⟩, ?_⟩
  change l default = _
  rw [Subsingleton.elim (default : Sp x.Ω) (b default), ← Scheme.Hom.comp_apply, e]
  exact hp

lemma nonempty_lift_strict : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_, t.apply_center_up⟩, fun ⟨y, hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩

end

lemma nonempty_lift_locMap (y : X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center := by
  rw [nonempty_lift_strict, range_locMap]
  rfl

end OAI.NumberTheory.Transcendence.OverPoint

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Et.EtO
section

/-!
# Schemes, charts and the structure sheaf on the étale site

* Morphisms from the strict localizations glue uniquely to a morphism
  of schemes provided they are étale locally represented by such.
* Charts on the small étale site are sheaves (subcanonicity).
* Ring sheaf `EtO X` with stalks the strict henselizations
  and sections identified with the usual global sections functor.
-/

section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open OverPoint

variable {X Y Z : Scheme.{0}}

namespace EtSite

variable {U V W : X.EtChart} {ι : Type*}

lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)

/-- Cover criterion. -/
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩

lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), a ≫ f i = b ≫ f j →
      a.left ≫ g i = b.left ≫ g j) :
    ∃ l : U.left ⟶ Y, ∀ i, (f i).left ≫ l = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : p ≫ (f i).left = q ≫ (f j).left := pullback.condition
  have e : p ≫ g i = q ≫ g j := hg i j (.of (p ≫ (V i).hom)) ⟨p, rfl⟩
    ⟨q, show q ≫ (V j).hom = p ≫ (V i).hom by
      simpa [(f i).w, (f j).w] using congrArg (· ≫ U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (pullback.lift a b h ≫ ·) e

lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.span ≫ a = t.span ≫ b) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]

lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.span ≫ g) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = t.span ≫ g := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = i.2.span ≫ l
  rw [← hu i, hg, span_res, Category.assoc, hl]

lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : g ≫ V.hom = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩

lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]

/-- Subcanonicity. -/
def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩

@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl

variable {D : Y.EtChart} {f : X ⟶ Y}

lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).over D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨i.left ≫ D.fst f, ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))

lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]

lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).over D).Global s ↔ ∃ g : X ⟶ D.left, g ≫ D.hom = f ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩

lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, g ≫ V.hom = 𝟙 X ∧
      ∀ x, (s x).hom = x.hom ≫ g := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨U.hom ≫ g, by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)

end EtSite

local instance etaleComposition : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{0}) :=
  by
    have h : MorphismProperty.IsMultiplicative (@Etale : MorphismProperty Scheme.{0}) := by infer_instance
    exact h.toIsStableUnderComposition

namespace OverPoint.Lift

variable {x : X.GeomPt}

section
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)

abbrev spanPt : Y.pt x.O := ⟨t.span⟩

lemma pt_spanPt : f.pt t.spanPt = x.locPoint := Scheme.pt.ext t.span_fac

lemma spanPt_val : t.spanPt.map x.val = t.up.pt := Scheme.pt.ext t.locPt_span

@[simp] lemma support_spanPt : t.spanPt.support = t.up.center := by
  change t.span (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg (· default) t.locPt_span

/-- Identification in the direction from strict henselization downstairs
to strict henselization upstairs. -/
def downO : x.O ≃+* t.up.O :=
  RingEquiv.ofBijective _ (bijective_pre t.down)

lemma spanPt_downO : t.spanPt.map t.downO.toRingHom = t.up.locPoint :=
  Scheme.pt.ext (show Sp.map (Sp.pre t.down) ≫ t.span = _ by
    rw [Sp.map_pre]; exact t.down_span)

/-- Germ of a section over a chart. -/
def germ : Γ(Y, ⊤) →+* x.O := t.spanPt.evalΓ

lemma germ_def (s : Γ(Y, ⊤)) : t.germ s = Sp.global.symm (t.span.appTop s) := rfl

lemma germ_val (s : Γ(Y, ⊤)) : x.val (t.germ s) = t.up.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_val]

@[simp] lemma germ_appTop (s : Γ(X, ⊤)) : t.germ (f.appTop s) = x.germ s := by
  rw [germ, ← Scheme.pt.evalΓ_pt, pt_spanPt, OverPoint.germ]

@[simp] lemma downO_germ (s : Γ(Y, ⊤)) : t.downO (t.germ s) = t.up.germ s := by
  rw [OverPoint.germ, ← t.spanPt_downO, Scheme.pt.evalΓ_map]
  rfl

lemma germ_isUnit (s : Γ(Y, ⊤)) : IsUnit (t.germ s) ↔ t.up.center ∈ Y.basicOpen s := by
  rw [← t.support_spanPt, Scheme.pt.support_basicOpen_iff_evalΓ, germ]

lemma germ_eq_iff (s r : Γ(Y, ⊤)) : t.germ s = t.germ r ↔
    Y.germOs ⊤ t.up.center trivial s = Y.germOs ⊤ t.up.center trivial r := by
  rw [← t.downO.injective.eq_iff, downO_germ, downO_germ, OverPoint.germ_eq_iff]

lemma germ_taut (y : Y.GeomPt) (s : Γ(Y, ⊤)) :
    y.mapO f ((y.taut f).germ s) = y.germ s :=
  (y.taut f).downO_germ s

lemma germ_ext (f : Y ⟶ X) [StrictUniqueLift f] {s r : Γ(Y, ⊤)}
    (h : ∀ (x : X.GeomPt) (t : x.Lift f), t.germ s = t.germ r) : s = r :=
  ext_germ (fun y => by rw [← germ_taut (f := f), h, germ_taut])

end

lemma germ_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) (s : Γ(V.left, ⊤)) :
    (t.res i).germ s = t.germ (i.left.appTop s) := by
  rw [germ_def, span_res]
  rfl

lemma spanPt_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) :
    (t.map w).spanPt.map (x.mapO f) = i.pt t.spanPt :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.span_map f w t)

lemma germ_map {W : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ W} {u : Z ⟶ X} {v : W ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (t : x.Lift u) (w : CommSq i u v f) (s : Γ(W, ⊤)) :
    x.mapO f ((t.map w).germ s) = t.germ (i.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, spanPt_map, Scheme.pt.evalΓ_pt, germ]

lemma germ_basis (i : x.Idx) (a : x.basis.ring i) :
    (x.basis.pt i).germ (Sp.global a) = x.ofStage i a := by
  rw [germ_def, span_proj]
  change Sp.global.symm ((Sp.map (x.ofStage i)).appTop (Sp.global a)) = _
  rw [Sp.appTop_map_global, RingEquiv.symm_apply_apply]

lemma germ_eq_open {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
    {s r : Γ(Y, ⊤)} (h : t.germ s = t.germ r) :
    ∃ W : Y.Opens, t.up.center ∈ W ∧ W.ι.appTop s = W.ι.appTop r := by
  obtain ⟨W, hw, i, j, he⟩ := Y.presheaf.germ_eq t.up.center
    (U := ⊤) (V := ⊤) trivial trivial s r ((t.germ_eq_iff ..).mp h)
  change Y.Opens at W
  refine ⟨W, hw, ?_⟩
  rw [Scheme.Opens.ι_appTop]
  have hw' : W.ι ''ᵁ ⊤ = W := by simp
  -- change codomain
  have eq (A : Y.Opens) (e : A = W) :
      let g := Y.presheaf.map (homOfLE (show A ≤ ⊤ from le_top)).op
      g s = g r := by subst A; exact he
  exact eq _ hw'

lemma refine_open {U : X.EtChart} (t : x.Lift U.hom)
    (W : U.left.Opens) (h : t.up.center ∈ W) :
    let V := Scheme.EtChart.of W.ι
    ∃ v : x.Lift (U.join V).hom, v.res (U.joinHom V) = t := by
  obtain ⟨u⟩ := (t.up.nonempty_lift_iff W.ι).mpr (by rw [W.range_ι]; exact h)
  exact ⟨⟨u.hom, (u.fac_assoc _).trans t.fac⟩, Lift.ext u.fac⟩

lemma exists_germ (a : x.O) :
    ∃ (U : X.EtChart) (t : x.Lift U.hom) (s : Γ(U.left, ⊤)), t.germ s = a := by
  obtain ⟨i, a, rfl⟩ := x.exists_ofStage a
  exact ⟨.of (x.basis.map i), x.basis.pt i, _, germ_basis i a⟩

end OverPoint.Lift

namespace EtO

private def classify (s : Γ(X, ⊤)) : X ⟶ Sp (Polynomial ℤ) :=
  Sp.adj.symm (Polynomial.eval₂RingHom (Int.castRingHom _) s)

private lemma classify_X (s : Γ(X, ⊤)) : Sp.adj (classify s) Polynomial.X = s := by
  rw [classify, Equiv.apply_symm_apply]
  exact Polynomial.eval₂_X ..

private lemma classify_eq (s : Γ(X, ⊤)) (f : X ⟶ Sp (Polynomial ℤ))
    (h : s = Sp.adj f Polynomial.X) : classify s = f := by
  apply Sp.adj.injective
  exact Polynomial.ringHom_ext (DFunLike.congr_fun (show
    (Sp.adj (classify s)).comp Polynomial.C = (Sp.adj f).comp Polynomial.C
      from Subsingleton.elim ..)) ((classify_X s).trans h)

lemma glue_germ {U : X.EtChart} (s : ∀ x : X.GeomPt, x.Lift U.hom → x.O)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ r : Γ(V.left, ⊤), ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = v.germ r) :
    ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := by
  obtain ⟨g, hg⟩ := EtSite.glue_span (U := U) (fun x t => classify (Sp.global (s x t))) (by
    intro x t
    obtain ⟨V, u, f, e, r, hr⟩ := h x t
    refine ⟨V, u, f, e, classify r, fun y v => classify_eq _ _ ?_⟩
    rw [Sp.adj_comp, classify_X, hr, Lift.germ_def, RingEquiv.apply_symm_apply])
  refine ⟨Sp.adj g Polynomial.X, fun x t => ?_⟩
  rw [Lift.germ_def, ← Sp.adj_comp, ← hg, classify_X, RingEquiv.symm_apply_apply]

end EtO

def EtOSheets (X : Scheme.{0}) : Sheets (fun x : (EtSite X).pt => x.O) where
  Good {U} s := ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r
  res i _ := by
    rintro ⟨r, hr⟩
    exact ⟨i.left.appTop r, fun x t => (hr _ _).trans (t.germ_res i r)⟩
  locality h := EtO.glue_germ _ h
  exists_good a := by
    obtain ⟨U, t, r, e⟩ := Lift.exists_germ a
    exact ⟨U, t, fun _ v => v.germ r, ⟨r, fun _ _ => rfl⟩, e⟩
  local_eq := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩ x t h
    rw [hr, hr'] at h
    obtain ⟨W, hw, he⟩ := t.germ_eq_open h
    obtain ⟨u, e⟩ := t.refine_open W hw
    let i := U.joinHom (Scheme.EtChart.of W.ι)
    refine ⟨_, u, i, e, fun y v => ?_⟩
    rw [hr, hr']
    exact (v.germ_res i r).trans ((congrArg v.germ he).trans (v.germ_res i r').symm)

/-- Structure ring on the small étale site, with stalks `x.O`. -/
abbrev EtO (X : Scheme.{0}) : RingSh (EtSite X) where
  stalk x := x.O
  sheets := EtOSheets X
  good_zero := ⟨0, fun _ t => (map_zero t.germ).symm⟩
  good_one := ⟨1, fun _ t => (map_one t.germ).symm⟩
  good_add := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r + r', fun x t => ?_⟩
    rw [map_add, ← hr, ← hr']; rfl
  good_neg := by
    rintro U s ⟨r, hr⟩
    refine ⟨-r, fun x t => ?_⟩
    rw [map_neg, ← hr]; rfl
  good_mul := by
    rintro U s s' ⟨r, hr⟩ ⟨r', hr'⟩
    refine ⟨r * r', fun x t => ?_⟩
    rw [map_mul, ← hr, ← hr']; rfl

namespace EtO

instance : (EtOSheets X).Additive :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.Additive)) (EtO X)

instance : (EtOSheets X).HasMul :=
  (fun R : RingSh (EtSite X) => (inferInstance : R.sheets.HasMul)) (EtO X)

instance (M : ModSh (EtO X)) (x : X.GeomPt) : Module x.O (M x) := M.instModule x

instance (M : ModSh (EtO X)) : (EtOSheets X).HasSMul M.sheets := ⟨fun _ _ _ => M.good_smul⟩

instance : (EtOSheets X).HasSMul (EtOSheets X) := ⟨fun _ _ _ => (EtO X).good_mul⟩

variable {U V : X.EtChart}

lemma good_iff (s : (EtO X).Fam U) :
    (EtO X).Good s ↔ ∃ r : Γ(U.left, ⊤), ∀ x t, s x t = t.germ r := Iff.rfl

lemma germ_good (U : X.EtChart) (r : Γ(U.left, ⊤)) :
    (EtO X).Good (U := U) (fun _ t => t.germ r) := ⟨r, fun _ _ => rfl⟩

/-- Sections over a chart. -/
def secEquiv (U : X.EtChart) : Γ(U.left, ⊤) ≃+* (EtO X).Sec U where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkSec _ (germ_good U r))
    ⟨fun _ _ e => Lift.germ_ext U.hom fun x t => congrArg (fun s => s.app x t) e, fun s => by
      obtain ⟨r, hr⟩ := s.good
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun t => (hr x t).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_add t.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun t => map_mul t.germ _ _)

@[simp] lemma secEquiv_apply (U : X.EtChart) (r : Γ(U.left, ⊤))
    (x : X.GeomPt) (t : x.Lift U.hom) :
    secEquiv U r x t = t.germ r := rfl

lemma secEquiv_res (i : V ⟶ U) (r : Γ(U.left, ⊤)) :
    (EtO X).res i (secEquiv U r) = secEquiv V (i.left.appTop r) := by
  apply Sheets.Hom.ext; funext x t; exact t.germ_res i r

lemma global_germ (r : Γ(X, ⊤)) :
    (EtO X).sheets.Global (fun x => x.germ r) :=
  fun U => ⟨U.hom.appTop r, fun _ t => (t.germ_appTop r).symm⟩

lemma global_iff (s : (EtO X).Raw) :
    (EtO X).sheets.Global s ↔ ∃ r : Γ(X, ⊤), ∀ x, s x = x.germ r := by
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := hs (Scheme.EtChart.of (𝟙 X))
    let t (x : X.GeomPt) : x.Lift (𝟙 X) := ⟨x.hom, Category.comp_id _⟩
    exact ⟨r, fun x => (hr x (t x)).trans ((t x).germ_appTop r)⟩
  · rintro ⟨r, hr⟩
    exact (funext hr).symm ▸ global_germ r

def globalEquiv (X : Scheme.{0}) : Γ(X, ⊤) ≃+* (EtO X).Sections where
  toEquiv := Equiv.ofBijective (fun r => (EtO X).sheets.mkGlobal _ (global_germ r))
    ⟨fun _ _ e => ext_germ fun x => congrArg (fun s => s.app x ()) e, fun s => by
      obtain ⟨r, hr⟩ := (global_iff _).mp s.isGlobal
      exact ⟨r, Sheets.Hom.ext (funext fun x => funext fun _ => (hr x).symm)⟩⟩
  map_add' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_add x.germ _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun x => funext fun _ => map_mul x.germ _ _)

@[simp] lemma globalEquiv_apply (r : Γ(X, ⊤)) (x : X.GeomPt) (u : Unit) :
    globalEquiv X r x u = x.germ r := rfl

/-- Functoriality of the étale structure sheaf. -/
abbrev map (f : X ⟶ Y) : RingSh.Map (EtSite.map f) (EtO Y) (EtO X) where
  stalk x := x.mapO f
  good := by
    apply OverSite.from_pull
    intro U V i w s
    obtain ⟨r, rfl⟩ := (secEquiv V).surjective s
    exact ⟨i.appTop r, fun x t => t.germ_map w r⟩

lemma map_stalk (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.mapO f := rfl

lemma rawMap_apply (f : X ⟶ Y) (s : (EtO Y).Raw) (x : X.GeomPt) :
    (map f).rawMap s x = x.mapO f (s (x.push f)) := rfl

@[simp] lemma rawMap_id (s : (EtO X).Raw) : (map (𝟙 X)).rawMap s = s :=
  funext fun x => DFunLike.congr_fun x.mapO_id (s x)

lemma rawMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : (EtO Z).Raw) :
    (map (f ≫ g)).rawMap s = (map f).rawMap ((map g).rawMap s) :=
  funext fun x => DFunLike.congr_fun (x.mapO_comp f g) (s (x.push (f ≫ g)))

lemma sections_globalEquiv (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (map f).sections (globalEquiv Y r) = globalEquiv X (f.appTop r) := by
  apply Sheets.Hom.ext; funext x t
  exact x.germ_naturality f r

lemma sec_secEquiv {V : Y.EtChart} {f : X ⟶ Y} {i : U.left ⟶ V.left}
    (w : CommSq i U.hom V.hom f) (r : Γ(V.left, ⊤)) :
    (map f).sec (OverSite.square _ w) (secEquiv V r) = secEquiv U (i.appTop r) := by
  apply Sheets.Hom.ext; funext x t
  exact t.germ_map w r

end EtO

end OAI.NumberTheory.Transcendence

end
end
end
