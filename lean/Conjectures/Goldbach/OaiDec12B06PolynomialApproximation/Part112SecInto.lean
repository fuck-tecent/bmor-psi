import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part029EtO
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part021CohNat
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part018TermBC
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part019Defs
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part039Trunc
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part055StrictBasis
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part068Free
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part088Scheme
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part095SectionsBC
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part102Units
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part109RawForms
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part110LocOmega
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part111Affine
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Log.RingForms
section

/-!
# Ordinary forms in affine coordinates

Given coordinates `B → 𝒪(U)` constant for d on a base A, i.e.
a `RingCoord` over `A → B`, map the ring de Rham algebra to sections
of forms on U. In the affine strict setup, prove bijectivity;
thus also quasi-coherence of ordinary forms.

Everything is over general rings and schemes. Ordinary includes
relative log forms for strict morphisms (in particular usual forms
via trivial logs). The maps themselves work even into general log forms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace DiffSh

variable {S : Site} {R : RingSh S} {P : PrelogSh R} (D : DiffSh P)

/-- Total forms as a module. -/
def formTotal : ModSh R where
  stalk p := (D.stalk p).Forms
  sheets := D.cdga.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (D.map_of h).mul k

end DiffSh

namespace ModSh

variable {S : Site} {R : RingSh S} (M : ModSh R)
  {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]
  {U : S.Obj} (φ : A →+* R.Sec U)

/-- Define a semilinear map into sections stalkwise. -/
def intoSec
    (f : (p : S.pt) → (x : S.ptOver U p) → D →ₛₗ[(R.germ U p x).comp φ] M p)
    (h : ∀ a, M.sheets.Good (fun p x => f p x a)) :
    D →ₛₗ[φ] M.Sec U where
  toFun a := M.sheets.mkSec _ (h a)
  map_add' _ _ := Sheets.Hom.ext (funext fun p => funext fun x => map_add (f p x) ..)
  map_smul' _ _ := Sheets.Hom.ext (funext fun p => funext fun x => (f p x).map_smulₛₗ ..)

lemma intoSec_apply (f) (h) (a : D) (p x) :
    M.intoSec φ f h a p x = f p x a := rfl

end ModSh

namespace LogFam

variable {S : LogSch} {A B : Type} [CommRing A] [CommRing B]

abbrev rd (f : A →+* B) := Diff.over (Prelog.triv B) f

structure RingCoord (X : LogFam S) (U : X.X.Opens) (f : A →+* B) where
  ring : B →+* X.X.𝒪.Sec U
  const (a : A) (p : X.X) (hp) :
    (X.diff.stalk p).dx (ring (f a) p hp) = 0

namespace RingCoord

variable {X : LogFam S} {U : X.X.Opens} {f : A →+* B}
variable (c : X.RingCoord U f)

def stalk (p : X.X) (hp : (TopSite X.X).ptOver U p) : B →+* X.X.Os p :=
  (X.X.𝒪.germ U p hp).comp c.ring

lemma stalk_apply (p hp) (b : B) : c.stalk p hp b = c.ring b p hp := rfl

lemma allows (p hp) :
    (rd f).Allows (X.diff.stalk p) (Prelog.trivHom _ (c.stalk p hp)) :=
  Diff.allows_over (fun a => c.const a p hp)

lemma good (x : (rd f).Forms) :
    X.diff.cdga.sheets.Good (fun p hp => (c.allows p hp).map.f x) := by
  induction x using Diff.forms_induction with
  | of b => exact (X.diff.map_of (c.ring b).good).congr (fun p hp => ((c.allows p hp).map_of b).symm)
  | Dx b => exact (X.diff.map_Dx (c.ring b).good).congr (fun p hp => ((c.allows p hp).map_Dx b).symm)
  | Dlog m =>
    have : (rd f).Dlog m = 0 := ((rd f).Dlog_eq_zero m).mpr (Diff.triv_dlog ..)
    simp only [this, map_zero]
    exact Sheets.good_zero _ _
  | mul _ _ hx hy => simp only [map_mul]; exact hx.mul hy
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy

def secForms : (rd f).Forms →ₛₗ[c.ring] X.diff.formTotal.Sec U :=
  X.diff.formTotal.intoSec c.ring
    (fun p hp =>
      { toFun := fun x => (c.allows p hp).map.f x
        map_add' := fun x y => map_add (c.allows p hp).map.f x y
        map_smul' := (c.allows p hp).map_smul })
    c.good

def secPiece (i : ℤ) : (rd f).cdga.Piece i →ₛₗ[c.ring] (X.diff.piece i).Sec U :=
  (X.diff.piece i).intoSec c.ring (fun p hp => (c.allows p hp).pieceMap i)
    (fun x => c.good x.val)

def secOmega : (rd f).Omega →ₛₗ[c.ring] X.diff.omega.Sec U :=
  X.diff.omega.intoSec c.ring (fun p hp => (c.allows p hp).omegaMap)
    (fun x => (c.good ((rd f).ι x)).congr (fun p hp => (c.allows p hp).map_ι x))

lemma secForms_apply (x) (p hp) :
    c.secForms x p hp = (c.allows p hp).map.f x := rfl

def IsModel : Prop :=
  ∀ p hp, (rd f).OmegaBC (X.diff.stalk p) (Prelog.trivHom _ (c.stalk p hp))

structure AffineModel : Prop where
  model : c.IsModel
  affine : IsAffineOpen U
  bij : Function.Bijective c.ring

variable {c}

lemma IsModel.forms (h : c.IsModel) :
    X.diff.formTotal.Models U c.ring c.secForms :=
  ⟨fun p hp => (h p hp).forms⟩

lemma IsModel.piece (h : c.IsModel) (i : ℤ) :
    (X.diff.piece i).Models U c.ring (c.secPiece i) :=
  ⟨fun p hp => (h p hp).piece i⟩

lemma IsModel.omega (h : c.IsModel) :
    X.diff.omega.Models U c.ring c.secOmega :=
  ⟨fun p hp => (h p hp).bc⟩

lemma AffineModel.secForms_bij (h : c.AffineModel) :
    Function.Bijective c.secForms :=
  (h.model.forms.isBC h.affine.affineData).bijective h.bij

lemma AffineModel.secPiece_bij (h : c.AffineModel) (i : ℤ) :
    Function.Bijective (c.secPiece i) :=
  ((h.model.piece i).isBC h.affine.affineData).bijective h.bij

lemma AffineModel.secOmega_bij (h : c.AffineModel) :
    Function.Bijective c.secOmega :=
  (h.model.omega.isBC h.affine.affineData).bijective h.bij

end RingCoord

/-- Terms of section complex as sections. -/
def termSec (X : LogFam S) (i : ℤ) : X.secCx.E i ≃+ (X.diff.piece i).Sec ⊤ where
  toFun x := (X.diff.piece i).sheets.mkSec _ (x.isGlobal _)
  invFun s := (X.diff.piece i).sheets.mkGlobal (fun p => s p ⟨trivial⟩)
    (Sheets.regOn_univ.mp (Sheets.Good.regOn (U := ⊤) s.good))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma termSec_apply (X : LogFam S) (i : ℤ) (x) (p hp) :
    X.termSec i x p hp = x.app p () := rfl

namespace RingCoord

variable {X : LogFam S} {f : A →+* B} (c : X.RingCoord ⊤ f)

def toRaw : (rd f).cdga.Hom X.raw :=
  CDGA.toFamily (fun p => (c.allows p ⟨trivial⟩).map)

def coords : B →+* X.X.Raw :=
  RingHom.pi (fun p => c.stalk p ⟨trivial⟩)

lemma toRaw_of (b : B) : c.toRaw.f ((rd f).of b) = X.rawOf (c.coords b) :=
  funext fun p => (c.allows p _).map_of b

lemma toRaw_reg (x) : X.RawRegOn Set.univ (c.toRaw.f x) :=
  Sheets.Good.regOn (U := ⊤) (c.good x)

lemma toRaw_apply (x) (p) :
    c.toRaw.f x p = (c.allows p ⟨trivial⟩).map.f x := rfl

lemma coords_apply (b) (p) :
    c.coords b p = c.ring b p ⟨trivial⟩ := rfl

def toSec : (rd f).cdga.cx.Hom X.secCx where
  f i := (X.termSec i).symm.toAddMonoidHom.comp (c.secPiece i).toAddMonoidHom
  comm h x := by
    apply X.rawVal_injective
    rw [X.rawVal_d]
    subst h
    exact (c.toRaw.map_d x.val).symm

lemma rawVal_toSec (i : ℤ) (x : (rd f).cdga.Piece i) :
    X.rawVal i (c.toSec.f i x) = c.toRaw.f x.val := rfl

lemma termSec_toSec (i : ℤ) (x : (rd f).cdga.Piece i) :
    X.termSec i (c.toSec.f i x) = c.secPiece i x := rfl

variable {c}

lemma AffineModel.toSec_bij (h : c.AffineModel) (i : ℤ) :
    Function.Bijective (c.toSec.f i) :=
  (X.termSec i).symm.bijective.comp (h.secPiece_bij i)

end RingCoord

/-! ## Models from strictness -/

variable {X : LogFam S} {U : X.X.Opens} {f : A →+* B}

lemma omegaBC_rel_ordinary
    {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} {P : Prelog A} {Q : Prelog B} {φ : P.Hom Q f}
    (h : φ.IsStrict) :
    (Diff.over (Prelog.triv B) f).OmegaBC (Diff.rel φ) (Prelog.trivHom _ (RingHom.id B)) :=
  ⟨(Diff.rel φ).ordinary_allows,
    IsBC.of_bijective _ Function.surjective_id (Diff.rel_ordinary_bijective h)⟩

lemma RingCoord.isModel_of_strict (c : X.RingCoord U f)
    (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (sq : ∀ p hp, ∃ a, RingHom.LocalizedPushout f a (c.stalk p hp) (X.π.hom.mapOs p)) :
    c.IsModel := by
  intro p hp
  obtain ⟨_, h⟩ := sq p hp
  exact (omegaBC_rel_ordinary (strict p hp.down)).comp h.omegaBC

lemma loc_comp
    {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {U : TopologicalSpace.Opens T} (w : R.AffineData U)
    {α : A →+* R.Sec U} (hα : Function.Bijective α) (p : T) (hp) :
    letI := ((R.germ U p hp).comp α).toAlgebra
    ∃ M : Submonoid A, IsLocalization M (R p) := by
  let := ((R.germ U p hp).comp α).toAlgebra
  let := (R.germ U p hp).toAlgebra
  let N := (w.toSpec ⟨p, hp.down⟩).asIdeal.primeCompl
  have : IsLocalization N (R p) := w.loc ⟨p, hp.down⟩
  let e := RingEquiv.ofBijective α hα
  exact ⟨_, IsLocalization.of_ringEquiv_left e
    (Submonoid.map_comap_eq_of_surjective e.surjective N) (fun _ => rfl)⟩

variable {V : S.X.Opens}

def squareCoord (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (α : A →+* S.X.𝒪.Sec V) (β : B →+* X.X.𝒪.Sec U)
    (h : β.comp f = (X.π.hom.map𝒪.appLE e).comp α) :
    X.RingCoord U f where
  ring := β
  const a p hp := by
    rw [← RingHom.comp_apply, h]
    exact Diff.rel_dx _ _

lemma RingCoord.affineModel_of_square (c : X.RingCoord U f)
    (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (α : A →+* S.X.𝒪.Sec V)
    (h : c.ring.comp f = (X.π.hom.map𝒪.appLE e).comp α)
    (ha : Function.Bijective α) (hb : Function.Bijective c.ring) :
    c.AffineModel := by
  refine ⟨c.isModel_of_strict strict fun p hp => ?_, hU, hb⟩
  obtain ⟨M, hM⟩ := loc_comp hV.affineData ha (X.π.hom p) ⟨e hp.down⟩
  obtain ⟨N, hN⟩ := loc_comp hU.affineData hb p hp
  exact ⟨_, .of_localization (RingHom.ext (fun a =>
    congrArg (fun s => s.app p hp) (DFunLike.congr_fun h a))) M N hM hN⟩

lemma secEquiv_appLE
    {X Y : Scheme.{0}} (g : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ g ⁻¹ᵁ V) (s : Γ(Y, V)) :
    X.secEquiv U (g.appLE V U e s) = g.map𝒪.appLE e (Y.secEquiv V s) := by
  refine (X.secEquiv_res (homOfLE e) (g.app V s)).trans ?_
  rw [g.secEquiv_app]
  rfl

/-- Coordinates in local section rings. -/
def appCoord (X : LogFam S) {U : X.X.Opens} (e : U ≤ X.π.hom ⁻¹ᵁ V) :
    X.RingCoord U (X.π.hom.appLE V U e).hom :=
  squareCoord e (S.X.secEquiv V).toRingHom (X.X.secEquiv U).toRingHom
    (RingHom.ext (secEquiv_appLE X.π.hom e))

lemma affineModel_appCoord (e : U ≤ X.π.hom ⁻¹ᵁ V)
    (strict : ∀ p ∈ U, (X.π.log.stalk p).IsStrict)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    (X.appCoord e).AffineModel :=
  (X.appCoord e).affineModel_of_square strict hU hV e (S.X.secEquiv V).toRingHom
    (RingHom.ext (secEquiv_appLE X.π.hom e))
    (S.X.secEquiv V).bijective (X.X.secEquiv U).bijective

open Filter Topology in
lemma qcAt_of_strict (p : X.X) (strict : ∀ᶠ q in 𝓝 p, (X.π.log.stalk q).IsStrict) :
    X.diff.formTotal.QCAt p ∧ X.diff.omega.QCAt p ∧ ∀ i, (X.diff.piece i).QCAt p := by
  obtain ⟨V, hV, hp, _⟩ := ModSh.exists_affine (x := X.π.hom p) Filter.univ_mem
  obtain ⟨U, hU, hp, sub⟩ := ModSh.exists_affine (x := p)
    (inter_mem strict ((X.π.hom ⁻¹ᵁ V).isOpen.mem_nhds hp))
  have h := (affineModel_appCoord (X := X) (fun _ hm => (sub hm).2)
    (fun _ hm => (sub hm).1) hU hV).model
  exact ⟨h.forms.qcAt hp, h.omega.qcAt hp, fun i => (h.piece i).qcAt hp⟩

lemma formTotal_qc (h : X.π.IsStrict) : X.diff.formTotal.QC :=
  fun p => (qcAt_of_strict p (Filter.Eventually.of_forall h)).1

lemma omega_qc (h : X.π.IsStrict) : X.diff.omega.QC :=
  fun p => (qcAt_of_strict p (Filter.Eventually.of_forall h)).2.1

lemma piece_qc (h : X.π.IsStrict) (i : ℤ) : (X.diff.piece i).QC :=
  fun p => (qcAt_of_strict p (Filter.Eventually.of_forall h)).2.2 i

lemma spSec_top_bijective
    {X : Scheme.{0}} (g : X ⟶ Sp A) [IsIso g] : Function.Bijective (g.spSec ⊤) := by
  rw [funext (g.spSec_eq ⊤)]
  have e := ConcreteCategory.bijective_of_isIso (g.app ⊤)
  have happ : g.appLE ⊤ ⊤ le_top = g.app ⊤ := g.appLE_eq_app
  rw [happ]
  exact (X.secEquiv ⊤).bijective.comp (e.comp Sp.global.bijective)

variable (X) (f) (s : S.X ⟶ Sp A) (t : X.X ⟶ Sp B)
variable (h : X.π.hom ≫ s = t ≫ Sp.map f)

include h in
lemma spCoord_square :
    (t.spSec ⊤).comp f =
      (X.π.hom.map𝒪.appLE (U := ⊤) (V := ⊤) le_top).comp (s.spSec ⊤) := by
  calc
    (t.spSec ⊤).comp f = (t ≫ Sp.map f).spSec ⊤ := (t.spSec_comp_map f ⊤).symm
    _ = (X.π.hom ≫ s).spSec ⊤ :=
      congrArg (fun g : X.X ⟶ Sp A => g.spSec ⊤) h.symm
    _ = _ := X.π.hom.comp_spSec s (U := ⊤) (V := ⊤) le_top

include h in
/-- Coordinates from a square of scheme morphisms. -/
def spCoord : X.RingCoord ⊤ f :=
  squareCoord (V := ⊤) le_top _ _ (spCoord_square X f s t h)

lemma coords_spCoord : (X.spCoord f s t h).coords = t.spCoord := rfl

lemma affineModel_spCoord [IsIso s] [IsIso t] (strict : X.π.IsStrict) :
    (X.spCoord f s t h).AffineModel := by
  have := IsAffine.of_isIso t
  have := IsAffine.of_isIso s
  exact (X.spCoord f s t h).affineModel_of_square (fun p _ => strict p)
    (isAffineOpen_top _) (isAffineOpen_top _) le_top _
    (spCoord_square X f s t h) (spSec_top_bijective s) (spSec_top_bijective t)

end LogFam
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.Naive
section

/-!
# Naïve de Rham cochains

For a (small) base ring:

* `Geo.N`: derived global sections of the relative de Rham complex.
* `Geo.NΓ`: global sections.
* `Geo.Ninto`, `Geo.Nbase`.

Also `Geo.naive F` for any theory `F`, to accommodate variants.
Performance: see header of `Log.DR`, consider

    open OAI.NumberTheory.Transcendence
    tag [local irreducible]
      DiffSpace.derived DiffSpace.sections DiffSpace.into
      LogFam.space LogFam.Map.space LogFam.spaceScalar

-/

section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]

namespace LogSch

/-- Global sections from the base ring on a spectrum. -/
abbrev spScalars (K : Type) [CommRing K] := Scheme.Hom.spSections (𝟙 (Sp K))

lemma Hom.mapSec_spScalars {S T : LogSch} (u : S ⟶ T) {f : T.X ⟶ Sp K} {g : S.X ⟶ Sp L}
    (σ : K →+* L) (h : u.hom ≫ f = g ≫ Sp.map σ) (x : K) :
    u.mapSec (f.spSections x) = g.spSections (σ x) :=
  DFunLike.congr_fun (Scheme.Hom.liesOver_spSections h) x

lemma unitsMap_mapSec (σ : K →+* L) (x : K) :
    (unitsMap (Sp.map σ)).mapSec (spScalars K x) = spScalars L (σ x) :=
  Hom.mapSec_spScalars _ _ ((Category.comp_id _).trans (Category.id_comp _).symm) _

end LogSch

local instance fieldbpi225p1 : OAI.piProjectionType (@Cx.ScalarF.comp') := @Cx.ScalarF.comp'

namespace Geo

open LogFam LogSch

variable (K) in
def naiveSpaces : SchFT K ⥤ DiffSpace := spaces (ofSFT (Sp K))

variable (K) in
def naiveScalars : DiffSpace.Scalars (naiveSpaces K) K :=
  spaceScalars _ (spScalars K)

/-! ### Applying theories -/

section
variable (F : DiffSpace.Theory)

/-- The naïve presheaf given a theory. -/
def naive (F : DiffSpace.Theory) (K : Type) [CommRing K] : (SchFT K)ᵒᵖ ⥤ Cx :=
  F.eval (naiveSpaces K)

instance : Cx.ScalarF K (naive F K) :=
  F.scalars (naiveScalars K)

end

section

variable {F G : DiffSpace.Theory} (u : DiffSpace.TheoryMap F G)

def naiveMap (u : DiffSpace.TheoryMap F G) (K : Type) [CommRing K] :
    Cx.NatX (naive F K) (naive G K) :=
  u.eval (naiveSpaces K)

lemma naiveMap_linear : (naiveMap u K).Linear K :=
  u.eval_linear (naiveScalars K)

end

/-! ### The de Rham presheaves -/

/-- Naïve de Rham cochains (hypercohomology). -/
abbrev N (K : Type) [CommRing K] := naive DiffSpace.derived K

/-- Global forms. -/
abbrev NΓ (K : Type) [CommRing K] := naive DiffSpace.sections K

abbrev Ninto (K : Type) [CommRing K] : Cx.NatX (NΓ K) (N K) := naiveMap DiffSpace.into K

lemma Ninto_linear : (Ninto K).Linear K := naiveMap_linear _

end Geo
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.SecBC
section

/-!
# Section complex of de Rham forms: base change

For quasi-coherent forms, termwise base change under flat base change.
For ordinary forms we also specialize the section API to the `NΓ`
functor.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory DiffSpace

variable {K L : Type} [CommRing K] [CommRing L]
variable {S T U : LogSch} {X : LogFam S} {Y : LogFam T} {Z : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

/-- Scalars on sections. -/
abbrev secAction (X : LogFam S) (α : K →+* S.X.𝒪.Sections) : X.secCx.Scalar K :=
  sections.scalar (X.spaceScalar α)

lemma RingCoord.toSec_smul {B : Type} [CommRing B] {f : K →+* B}
    (c : X.RingCoord ⊤ f) (α : K →+* S.X.𝒪.Sections)
    (ha : ∀ k, c.coords (f k) = X.π.hom.rawMap (fun p => α k p ()))
    (i : ℤ) (k) (x : (rd f).cdga.Piece i) :
    letI := X.secAction α
    c.toSec.f i (f k • x) = k • c.toSec.f i x := by
  let := X.secAction α
  apply X.rawVal_injective
  rw [X.rawVal_smul α, c.rawVal_toSec, c.rawVal_toSec]
  rw [Diff.coe_smul, Diff.smul_def, map_mul, c.toRaw_of, ha]

lemma spCoord_toSec_smul {B : Type} [CommRing B] (f : K →+* B)
    (s : S.X ⟶ Sp K) (t : X.X ⟶ Sp B)
    (h : X.π.hom ≫ s = t ≫ Sp.map f)
    (i : ℤ) (k) (x : (rd f).cdga.Piece i) :
    letI := X.secAction s.spSections
    (X.spCoord f s t h).toSec.f i (f k • x) =
      k • (X.spCoord f s t h).toSec.f i x :=
  RingCoord.toSec_smul _ _ (fun a => by
    rw [X.coords_spCoord, ← t.spCoord_comp_map, ← h, Scheme.Hom.comp_spCoord]
    rfl) i k x

end OAI.NumberTheory.Transcendence.LogFam

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.CohSpec
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory

variable {S T U : LogSch}
variable {A : LogFam S} {B : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}
variable {R K L : Type} [CommRing R] [CommRing K] [CommRing L]

abbrev drCx (A : LogFam S) := DiffSpace.derived.obj A.space

end OAI.NumberTheory.Transcendence.LogFam

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.SecInto
section

/-!
# The complex of de Rham forms computes derived sections in the affine case
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory DiffSpace

variable {K : Type} [CommRing K]
variable {S T : LogSch} {X : LogFam S} {Y : LogFam T} {u : S ⟶ T}

section

/-- Global forms give derived cochains. -/
def secInto (X : LogFam S) : X.secCx.Hom X.drCx :=
  DiffSpace.into.obj X.space

end

lemma secInto_qiso (X : LogFam S) [IsAffine X.X] (qc : ∀ i, (X.diff.piece i).QC) :
    X.secInto.Qiso :=
  X.diff.cdga.cx.intoRsections_qiso_affine
    ⟨0, fun p => (X.diff.stalk p).cdga.isGE_zero (X.diff.stalk p).cdga_nonneg⟩
    (fun i => ⟨(X.diff.piece i).action, qc i⟩)

lemma secInto_qiso_strict (X : LogFam S) [IsAffine X.X] (h : X.π.IsStrict) :
    X.secInto.Qiso :=
  X.secInto_qiso (piece_qc h)

end OAI.NumberTheory.Transcendence.LogFam

namespace OAI.NumberTheory.Transcendence.Geo

open AlgebraicGeometry LogSch LogFam Opposite

set_option maxHeartbeats 700000 in
lemma Ninto_qiso_affine {K : Type} [CommRing K] (X : SchFT K) [IsAffine X.X] :
    ((Ninto K).app (op X)).Qiso := by
  let Y := (ofSFT (Sp K)).obj X
  letI : IsAffine Y.X := show IsAffine X.X from inferInstance
  change Y.secInto.Qiso
  exact secInto_qiso_strict Y (unitsMap_strict X.π)

end OAI.NumberTheory.Transcendence.Geo

end
end
end
