import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part058Godement
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part071GodExact
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part083GodExcision
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part090SliceBasic

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
section

/-!
# Derived direct image

`f.Rpush A` is direct image of the Godement complex.
* `u.Rpush` has the same signature as ordinary `u.push`, in particular
  for arrows it is a **base-change arrow**, functorial in commuting
  squares.
* `f.leray A` goes from global cochains of A to global cochains
  of `f.Rpush A`.
* `Geom.composeR f g A` goes from the composite Rpush to iterated Rpush.

Here just definitions, maps, functoriality, identities of chain maps.
The bounded-below quasi-isomorphism statements will follow by acyclicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable {f : A.Hom B} {g : B.Hom C}

lemma qiso_id : (id A).Qiso := fun _ => Cx.Hom.qiso_id

lemma Qiso.comp (hg : g.Qiso) (hf : f.Qiso) : (g.comp f).Qiso :=
  fun p => (hg p).comp (hf p)

lemma Qiso.cancel_left (hg : g.Qiso) (h : (g.comp f).Qiso) : f.Qiso :=
  fun p => (hg p).cancel_left (h p)

lemma Qiso.cancel_right (hf : f.Qiso) (h : (g.comp f).Qiso) : g.Qiso :=
  fun p => (hf p).cancel_right (h p)

end Hom

namespace Arrow
variable {A : CxSh S} {B : CxSh T} {C : CxSh R}
variable {u : A.Arrow B} {v : B.Arrow C}

/-- Stalkwise quasi-isomorphism (pullback to target site's side). -/
def Qiso (u : A.Arrow B) : Prop :=
  ∀ p, (u.app p).Qiso

lemma qiso_id : (id A).Qiso := fun _ => Cx.Hom.qiso_id

lemma Qiso.comp (hv : v.Qiso) (hu : u.Qiso) : (v.comp u).Qiso :=
  fun p => (hv p).comp (hu _)

lemma Qiso.cancel_right (hu : u.Qiso) (h : (v.comp u).Qiso) : v.Qiso :=
  fun p => (hu _).cancel_right (h p)

lemma Qiso.cancel_surjective (hv : v.Qiso) (hs : Function.Surjective v.base)
    (h : (v.comp u).Qiso) : u.Qiso := by
  intro q
  obtain ⟨p,rfl⟩ := hs q
  exact (hv p).cancel_left (h p)

end Arrow

lemma Hom.Qiso.arrow {A : CxSh S} {B : CxSh S} {f : A.Hom B} (hf : f.Qiso) :
    f.arrow.Qiso := hf

lemma Hom.Qiso.cancel_arrow {A : CxSh S} {B : CxSh T} {C : CxSh T}
    {u : A.Arrow B} {g : B.Hom C} (hg : g.Qiso) (h : (g.arrow.comp u).Qiso) :
    u.Qiso :=
  hg.arrow.cancel_surjective Function.surjective_id h

end CxSh

namespace Geom
variable (f : Geom S T) (A : CxSh S)

abbrev Rpush : CxSh T := f.pushCx A.god

abbrev Rcounit : (f.Rpush A).Arrow A.god := f.counitCx A.god

abbrev pushToR : (f.pushCx A).Hom (f.Rpush A) :=
  A.augment.push f

lemma Rcounit_pushToR :
    (f.Rcounit A).comp (f.pushToR A).arrow =
      A.augment.arrow.comp (f.counitCx A) :=
  A.augment.counit_push f

lemma linear_pushToR [A.Scalar K] : (f.pushToR A).Linear K :=
  A.augment_linear.push f

end Geom

namespace CxSh

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable (f : Geom S T)

def Rpush (u : A.Hom B) (f : Geom S T) : (f.Rpush A).Hom (f.Rpush B) :=
  u.god.push f

lemma Rcounit_Rpush (u : A.Hom B) :
    (f.Rcounit B).comp (u.Rpush f).arrow = u.god.arrow.comp (f.Rcounit A) :=
  u.god.counit_push f

@[simp] lemma Rpush_id : (id A).Rpush f = id _ := by
  rw [Rpush, god_id, push_id]

lemma Rpush_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).Rpush f = (v.Rpush f).comp (u.Rpush f) := by
  rw [Rpush, god_comp]
  exact push_comp ..

@[simp] lemma Rpush_zero : (0 : A.Hom B).Rpush f = 0 := by
  rw [Rpush, god_zero, push_zero]

lemma Rpush_add (u v : A.Hom B) : (u+v).Rpush f = u.Rpush f + v.Rpush f := by
  rw [Rpush, god_add]
  exact push_add ..

lemma Semilinear.Rpush [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (hu : u.Semilinear σ) :
    (u.Rpush f).Semilinear σ := hu.god.push f

lemma Linear.Rpush [A.Scalar K] [B.Scalar K] {u : A.Hom B}
    (hu : u.Linear K) : (u.Rpush f).Linear K :=
  hu.semi.Rpush f

lemma pushToR (u : A.Hom B) :
    (f.pushToR B).comp (u.push f) =
      (u.Rpush f).comp (f.pushToR A) := by
  rw [Geom.pushToR, ← push_comp, u.augment]
  exact push_comp ..

end Hom

lemma push_smulMap (A : CxSh S) (f : Geom S T) [A.Scalar K] (r : K) :
    (A.smulMap r).push f = (f.pushCx A).smulMap r :=
  Hom.ext fun p => Cx.Hom.ext fun i x => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i x
    rfl

lemma Rpush_smulMap (A : CxSh S) (f : Geom S T) [A.Scalar K] (r : K) :
    (A.smulMap r).Rpush f = (f.Rpush A).smulMap r := by
  rw [Hom.Rpush, A.god_smulMap, push_smulMap]

end CxSh

namespace Geom

variable (f : Geom S T) (A : CxSh S)

/-! ### Global sections -/

def globalToPush :
    (OAI.NumberTheory.Transcendence.Cx.Hom (A.globalCx) ((f.pushCx A).globalCx)) :=
  (f.pushGlobalCx A).inverse (f.pushGlobalCx_bijective A)

@[simp] lemma pushGlobal_toPush :
    (f.pushGlobalCx A).comp (f.globalToPush A) = .id _ :=
  Cx.Hom.ext fun _ => Cx.Hom.f_inverse_apply (f.pushGlobalCx A) (f.pushGlobalCx_bijective A)

@[simp] lemma globalToPush_push :
    (f.globalToPush A).comp (f.pushGlobalCx A) = .id _ :=
  Cx.Hom.ext fun _ => Cx.Hom.inverse_f_apply (f.pushGlobalCx A) (f.pushGlobalCx_bijective A)

lemma linear_globalToPush [A.Scalar K] :
    (f.globalToPush A).Linear K :=
  (f.pushGlobalCx_linear A).inverse _

def leray :
    (OAI.NumberTheory.Transcendence.Cx.Hom (A.Rsections) ((f.Rpush A).Rsections)) :=
  (f.Rpush A).intoRsections.comp (f.globalToPush A.god)

lemma leray_comp_global :
    (f.leray A).comp (f.Rcounit A).global = (f.Rpush A).intoRsections := by
  change (f.leray A).comp (f.pushGlobalCx A.god) = _
  rw [leray, Cx.Hom.comp_assoc, globalToPush_push, Cx.Hom.comp_id]

lemma linear_leray [A.Scalar K] : (f.leray A).Linear K :=
  (f.Rpush A).intoRsections_linear.comp (f.linear_globalToPush A.god)

lemma rg_Rcounit_leray :
    (f.Rcounit A).rg.comp (f.leray A) = A.god.intoRsections := by
  rw [leray, ← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoRsections, Cx.Hom.comp_assoc]
  rw [show (f.Rcounit A).global = f.pushGlobalCx A.god from rfl,
      pushGlobal_toPush, Cx.Hom.comp_id]

/-- Version over any object. -/
def lerayOn (U : Sh T) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (A.cochains (f.pullSh U)) ((f.Rpush A).cochains U)) :=
  ((f.Rpush A).intoCochains U).comp (f.sectionsPush A.god U)

lemma linear_sectionsPush (U : Sh T) [A.Scalar K] :
    (f.sectionsPush A U).Linear K := by
  intro i r x
  apply (f.pushSection_bijective A U i).1
  rw [f.pushSection_linear (K := K), pushSection_sectionsPush, pushSection_sectionsPush]

lemma linear_lerayOn (U : Sh T) [A.Scalar K] : (f.lerayOn A U).Linear K :=
  ((f.Rpush A).intoCochains_linear U).comp (f.linear_sectionsPush A.god U)

end Geom

namespace Geom

variable (f : Geom S T) (g : Geom T R)

/-! ### Ordinary adjunction and composition -/

def adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.pushCx A) :=
  (f.intoPush (.id _) u (h.trans (Geom.id_comp f).symm)).vertical rfl

lemma counit_adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.counitCx A).comp (f.adjoint u h).arrow = u := by
  rw [adjoint, CxSh.Arrow.arrow_vertical, counit_intoPush]

variable (A : CxSh S)

/-- First counit over g. -/
def mid :
    ((g.comp f).pushCx A).Arrow (f.pushCx A) :=
  f.intoPush g ((g.comp f).counitCx A) rfl

lemma counit_mid :
    (f.counitCx A).comp (f.mid g A) = (g.comp f).counitCx A :=
  f.counit_intoPush ..

def composePush :
    ((g.comp f).pushCx A).Hom (g.pushCx (f.pushCx A)) :=
  g.adjoint (f.mid g A) rfl

def composePushInv :
    (g.pushCx (f.pushCx A)).Hom ((g.comp f).pushCx A) :=
  (g.comp f).adjoint ((f.counitCx A).comp (g.counitCx (f.pushCx A))) rfl

lemma counit_composePush :
    (g.counitCx (f.pushCx A)).comp (f.composePush g A).arrow = f.mid g A :=
  g.counit_adjoint ..

lemma counit_composePushInv :
    ((g.comp f).counitCx A).comp (f.composePushInv g A).arrow =
      (f.counitCx A).comp (g.counitCx (f.pushCx A)) :=
  (g.comp f).counit_adjoint ..

lemma composePushInv_comp :
    (f.composePushInv g A).comp (f.composePush g A) = .id _ := by
  refine CxSh.Hom.arrow_injective ?_
  refine (g.comp f).intoPush_ext rfl ?_
  rw [CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, counit_composePushInv,
      CxSh.Arrow.comp_assoc, counit_composePush, counit_mid]
  exact (CxSh.Arrow.comp_id _).symm

lemma composePush_comp_inv :
    (f.composePush g A).comp (f.composePushInv g A) = .id _ := by
  refine CxSh.Hom.arrow_injective ?_
  refine g.intoPush_ext rfl ?_
  rw [CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, counit_composePush]
  refine f.intoPush_ext rfl ?_
  rw [← CxSh.Arrow.comp_assoc, counit_mid, counit_composePushInv,
      ← CxSh.Arrow.comp_assoc]
  exact (CxSh.Arrow.comp_id _).symm

lemma linear_composePush [A.Scalar K] : (f.composePush g A).Linear K := by
  change (f.composePush g A).arrow.Semilinear (RingHom.id K)
  apply g.semilinear_of_counit
  rw [counit_composePush]
  apply f.semilinear_of_counit
  rw [counit_mid]
  exact ((g.comp f).counitCx_linear _).semi

/-- Derived composition comparison. -/
def composeR :
    ((g.comp f).Rpush A).Hom (g.Rpush (f.Rpush A)) :=
  (g.pushToR (f.Rpush A)).comp (f.composePush g A.god)

lemma Rcounit_composeR :
    (g.Rcounit (f.Rpush A)).comp (f.composeR g A).arrow =
      (f.Rpush A).augment.arrow.comp (f.mid g A.god) := by
  rw [composeR, CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc,
      Rcounit_pushToR, CxSh.Arrow.comp_assoc, counit_composePush]

lemma linear_composeR [A.Scalar K] :
    (f.composeR g A).Linear K :=
  (g.linear_pushToR _).comp (f.linear_composePush g A.god)

end Geom

namespace Geom

variable (f : Geom S T)

/-- A representative of the derived adjoint of an actual arrow. -/
def Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.Rpush A) :=
  (f.pushToR A).comp (f.adjoint u h)

lemma Rcounit_Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.Rcounit A).comp (f.Radjoint u h).arrow = A.augment.arrow.comp u := by
  rw [Radjoint, CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, Rcounit_pushToR,
      CxSh.Arrow.comp_assoc, counit_adjoint]

end Geom
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact
section

/-!
# Exactness of derived pushforward

* Stalk API for ordinary push (also computes Rpush).
* Section and stalk criteria for exactness properties.
* Rpush preserves quasi-isomorphisms, low quasi-isomorphisms, lower
  bounds and short exact sequences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

namespace Geom

open CategoryTheory

variable (f : Geom S T) (A)

lemma pushGermCx (q : T.pt) :
    Site.IsCxGerm (f.pushPre A) (fun U (x : T.ptOver U q) => f.pushCxGerm A x) :=
  fun i => {
    comm := fun j y s => f.pushCxGerm_res A j y i s
    surj := f.pushCxGerm_surj A i
    zero := by
      intro U x s w
      obtain ⟨V,y,j,e,d⟩ := (f.pushCxGerm_eq A x i s 0).mp (w.trans (map_zero _).symm)
      exact ⟨V,y,j,e,d.trans (map_zero _)⟩ }

variable {q : T.pt} {U V : T.Obj}

lemma pushCxGerm_H_surj (i : ℤ) (a : ((f.pushCx A).stalk q).H i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (A.sectionCx (f.overSh U)).H i),
      (f.pushCxGerm A x).H i s = a :=
  ((f.pushGermCx A q).H i).surj a

lemma pushCxGerm_H_eq (x : T.ptOver U q) (i s t) :
    (f.pushCxGerm A x).H i s = (f.pushCxGerm A x).H i t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (j : V ⟶ U), T.map j q y = x ∧
        (A.res (f.overHom j)).H i s = (A.res (f.overHom j)).H i t :=
  ((f.pushGermCx A q).H i).eq_iff x s t

lemma pushCxGerm_res_H (j : V ⟶ U) (y : T.ptOver V q) (i s) :
    (f.pushCxGerm A y).H i ((A.res (f.overHom j)).H i s) =
      (f.pushCxGerm A (T.map j q y)).H i s :=
  ((f.pushGermCx A q).H i).comm j y s

lemma sectionsPush_bijective (U : Sh T) (i) :
    Function.Bijective ((f.sectionsPush A U).f i) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨_, f.pushSection_sectionsPush A U i, f.sectionsPush_pushSection A U i⟩

lemma globalToPush_bijective (i) :
    Function.Bijective ((f.globalToPush A).f i) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨(f.pushGlobalCx A).f i, Cx.Hom.congr_f (f.pushGlobal_toPush A), Cx.Hom.congr_f (f.globalToPush_push A)⟩

lemma pushSection_qiso (U : Sh T) : (f.pushSection A U).Qiso :=
  (f.pushSection A U).qiso_of_bijective (f.pushSection_bijective A U)

lemma pushGlobalCx_qiso : (f.pushGlobalCx A).Qiso :=
  (f.pushGlobalCx A).qiso_of_bijective (f.pushGlobalCx_bijective A)

lemma sectionsPush_qiso (U : Sh T) : (f.sectionsPush A U).Qiso :=
  (f.sectionsPush A U).qiso_of_bijective (f.sectionsPush_bijective A U)

lemma globalToPush_qiso : (f.globalToPush A).Qiso :=
  (f.globalToPush A).qiso_of_bijective (f.globalToPush_bijective A)

end Geom

namespace CxSh

namespace Hom

variable (u : A.Hom B) (v : B.Hom C) (f : Geom S T)

lemma pushSection_natural (U : Sh T) :
    (f.pushSection B U).comp ((u.push f).onSection U) =
      (u.onSection _).comp (f.pushSection A U) :=
  ((f.counitCx B).comp_onSection (u.push f).arrow (.id U) (.canonical f U)).symm.trans <|
    (Arrow.onSection_congr (u.counit_push f) (k' := (Sh.Piece.canonical f U).trans (.id _))
      (fun _ _ _ => rfl)).trans (u.arrow.comp_onSection _ _ _)

def prePush : Cx.NatX (f.pushPre A) (f.pushPre B) where
  app _ := u.onSection _
  naturality _ := rfl

lemma pushGerm_maps (q : T.pt) :
    (f.pushGermCx A q).Maps (f.pushGermCx B q) (u.prePush f) ((u.push f).app q) :=
  fun _ _ => rfl

lemma test_push_of_often (t : ExactTest) (q : T.pt) (i)
    (h : Site.OftenChart q fun U =>
      t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i)) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  ((u.pushGerm_maps f q).term i).test ((v.pushGerm_maps f q).term i) t h

lemma test_push (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i))
    (q : T.pt) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  u.test_push_of_often v f t q i (Site.oftenChart_of_forall q h)

lemma test_push_onSection_iff (t : ExactTest) (U : Sh T) (i) :
    t.Holds (((u.push f).onSection U).f i) (((v.push f).onSection U).f i) ↔
      t.Holds ((u.onSection (f.pullSh U)).f i) ((v.onSection (f.pullSh U)).f i) :=
  t.across _ _ _ (f.pushSection_bijective A U i) (f.pushSection_bijective B U i)
    (f.pushSection_bijective C U i)
    (fun x => by simpa using Cx.Hom.congr_f (u.pushSection_natural f U) x)
    (fun x => by simpa using Cx.Hom.congr_f (v.pushSection_natural f U) x)

lemma test_H_push_of_often (t : ExactTest) (q : T.pt) (i)
    (h : Site.OftenChart q fun U =>
      t.Holds ((u.onSection (f.overSh U)).H i) ((v.onSection (f.overSh U)).H i)) :
    t.Holds (((u.push f).app q).H i) (((v.push f).app q).H i) :=
  ((u.pushGerm_maps f q).H i).test ((v.pushGerm_maps f q).H i) t h

lemma test_H_push (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((u.onSection (f.overSh U)).H i) ((v.onSection (f.overSh U)).H i))
    (q : T.pt) :
    t.Holds (((u.push f).app q).H i) (((v.push f).app q).H i) :=
  u.test_H_push_of_often v f t q i (Site.oftenChart_of_forall q h)

lemma test_H_push_onSection_iff (t : ExactTest) (U : Sh T) (i) :
    t.Holds (((u.push f).onSection U).H i) (((v.push f).onSection U).H i) ↔
      t.Holds ((u.onSection (f.pullSh U)).H i) ((v.onSection (f.pullSh U)).H i) :=
  t.across _ _ _ (f.pushSection_qiso A U i) (f.pushSection_qiso B U i)
    (f.pushSection_qiso C U i)
    (fun x => by simpa using Cx.Hom.congr_H (u.pushSection_natural f U) x)
    (fun x => by simpa using Cx.Hom.congr_H (v.pushSection_natural f U) x)

lemma qisoLE_push {b : ℤ}
    (h : ∀ U, (u.onSection (f.overSh U)).QisoLE b) :
    (u.push f).QisoLE b :=
  fun q i hi => u.test_H_push (.id B) f .bij i (fun U => h U i hi) q

lemma qiso_push (h : ∀ U, (u.onSection (f.overSh U)).Qiso) :
    (u.push f).Qiso :=
  fun q i => u.test_H_push (.id B) f .bij i (fun U => h U i) q

lemma test_Rpush_onSection (U : Sh T) (t : ExactTest) (i)
    (h : ∀ p, U (f p) → ∀ j ≤ i, t.Holds ((u.app p).f j) ((v.app p).f j)) :
    t.Holds (((u.Rpush f).onSection U).f i) (((v.Rpush f).onSection U).f i) :=
  (u.god.test_push_onSection_iff v.god f t U i).mpr
    (u.test_onCochains v (f.pullSh U) t i h)

lemma test_Rpush (t : ExactTest) (i)
    (h : ∀ p j, j ≤ i → t.Holds ((u.app p).f j) ((v.app p).f j)) (q) :
    t.Holds (((u.Rpush f).app q).f i) (((v.Rpush f).app q).f i) :=
  u.god.test_push v.god f t i
    (fun U => u.test_onCochains v (f.overSh U) t i (fun p _ => h p)) q

lemma injective_Rpush_H (i)
    (hs : ∀ p j, j < i → Function.Surjective ((u.app p).H j))
    (hi : ∀ p j, j ≤ i → Function.Injective ((u.app p).H j)) (q) :
    Function.Injective (((u.Rpush f).app q).H i) :=
  u.god.test_H_push (.id _) f .inj i
    (fun U => u.injective_onCochains_H (f.overSh U) i (fun p _ => hs p) (fun p _ => hi p)) q

variable {u v} {f}

lemma QisoLE.Rpush {b} (h : u.QisoLE b) (f : Geom S T) : (u.Rpush f).QisoLE b :=
  u.god.qisoLE_push f fun _ => h.onCochains _

lemma Qiso.Rpush (h : u.Qiso) (f : Geom S T) : (u.Rpush f).Qiso :=
  u.god.qiso_push f fun _ => h.onCochains _

end Hom

variable {b : ℤ}

lemma Rpush_H_zero (A : CxSh S) (f : Geom S T) (i)
    (h : ∀ p j, j ≤ i → Subsingleton ((A.stalk p).H j)) (q) :
    Subsingleton (((f.Rpush A).stalk q).H i) :=
  (Hom.id A.god).test_H_push (.id _) f .trivial i
    (fun U => A.cochains_H_zero (f.overSh U) i (fun p _ => h p)) q

lemma IsGE.pushCx (h : A.IsGE b) (f : Geom S T) :
    (f.pushCx A).IsGE b :=
  fun q i hi => (Hom.id A).test_push (.id _) f .trivial i
    (fun U => h.sectionCx (f.overSh U) i hi) q

lemma BoundedBelow.pushCx (h : A.BoundedBelow) (f : Geom S T) :
    (f.pushCx A).BoundedBelow :=
  h.imp fun _ h => h.pushCx f

lemma IsGE.Rpush (h : A.IsGE b) (f : Geom S T) :
    (f.Rpush A).IsGE b :=
  h.god.pushCx f

lemma BoundedBelow.Rpush (h : A.BoundedBelow) (f : Geom S T) :
    (f.Rpush A).BoundedBelow :=
  h.god.pushCx f

namespace ShortExact

variable {u : A.Hom B} {v : B.Hom C}

lemma push_of_over (f : Geom S T)
    (h : ∀ U, Cx.ShortExact (u.onSection (f.overSh U)) (v.onSection (f.overSh U))) :
    ShortExact (u.push f) (v.push f) := fun q => {
  inj i := u.test_push v f .inj i (fun U => (h U).inj i) q
  exact i := u.test_push v f .exact i (fun U => (h U).exact i) q
  surj i := v.test_push (.id C) f .surj i (fun U => (h U).surj i) q }

lemma Rpush (h : ShortExact u v) (f : Geom S T) :
    ShortExact (u.Rpush f) (v.Rpush f) :=
  push_of_over f fun _ => h.onCochains _

lemma Rpush_onSection (h : ShortExact u v) (f : Geom S T) (U : Sh T) :
    Cx.ShortExact ((u.Rpush f).onSection U) ((v.Rpush f).onSection U) where
  inj i := u.test_Rpush_onSection v f U .inj i (fun p _ j _ => (h p).inj j)
  exact i := u.test_Rpush_onSection v f U .exact i (fun p _ j _ => (h p).exact j)
  surj i := v.test_Rpush_onSection (.id C) f U .surj i (fun p _ j _ => (h p).surj j)

end ShortExact

namespace Arrow

variable {B : CxSh T} {R : Site} {C : CxSh R}

def QisoLE (u : A.Arrow B) (b : ℤ) : Prop :=
  ∀ p, (u.app p).QisoLE b

variable {u : A.Arrow B} {v : B.Arrow C}

lemma Qiso.qisoLE (hu : u.Qiso) (b) : u.QisoLE b :=
  fun p => (hu p).qisoLE b

lemma QisoLE.mono (hu : u.QisoLE b) {a} (e : a ≤ b) : u.QisoLE a :=
  fun p => (hu p).mono e

lemma QisoLE.comp (hv : v.QisoLE b) (hu : u.QisoLE b) : (v.comp u).QisoLE b :=
  fun p => (hv p).comp (hu _)

lemma QisoLE.cancel_right (hu : u.QisoLE b) (h : (v.comp u).QisoLE b) : v.QisoLE b :=
  fun p => (hu _).cancel_right (h p)

lemma QisoLE.cancel_surjective (hv : v.QisoLE b) (hs : Function.Surjective v.base)
    (h : (v.comp u).QisoLE b) : u.QisoLE b := by
  intro q
  obtain ⟨p,rfl⟩ := hs q
  exact (hv p).cancel_left (h p)

end Arrow

lemma Hom.QisoLE.arrow {u : A.Hom B} (hu : u.QisoLE b) : u.arrow.QisoLE b := hu

end CxSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Slice
section

/-!
# Slice invariance

Invariance of discontinuous data for an arrow is enough to get
invariance of cochains for pieces bijective on total points.

Given `Piece.IsSlice`, invariance of stalks implies invariance of
data, ordinary and Godement sections, and resolution. We also get
quasi-isomorphism versions for cochains.
-/

section

open Function

namespace OAI.NumberTheory.Transcendence.CxSh.Arrow

variable {S : Site} {T : Site}
variable {A : CxSh T} {B : CxSh S}
variable {U : Sh T} {V : Sh S}
variable (u : A.Arrow B) {k : Sh.Piece u.base U V}

lemma bijective_onCochains (hk : Bijective k.total) (i : ℤ)
    (h : ∀ p, V p → Bijective (u.dataMap p i)) :
    Bijective ((u.onCochains k).f i) := by
  rw [← Bijective.of_comp_iff' (B.dataEval_bijective V i)]
  have h' := (Sh.Piece.bijective_act (A := fun p => A.godData i p) hk h).comp
    (A.dataEval_bijective U i)
  refine (congrArg Bijective ?_).mp h'
  exact funext fun s => funext fun _ => funext fun x =>
    (u.dataEval_onCochains k x s).symm

lemma bijective_onSection_of_slice (hk : k.IsSlice) (i : ℤ)
    (h : ∀ p, V p → Bijective ((u.app p).f i)) :
    Bijective ((u.onSection k).f i) :=
  hk.bijective_actHom (u.map i) h

lemma bijective_sky_of_slice (hk : k.IsSlice) (i : ℤ)
    (h : ∀ p, V p → Bijective ((u.app p).f i)) (p) (x : V p) :
    Bijective ((u.sky.app p).f i) :=
  hk.bijective_gOver (A := fun p => (A.stalk p).E i) h p x

lemma bijective_step_of_slice (hk : k.IsSlice) (i : ℤ)
    (h : ∀ p, V p → Bijective ((u.app p).f i)) (n : ℕ) (p) (x : V p) :
    Bijective (((u.step n).app p).f i) := by
  induction n generalizing p with
  | zero => exact u.bijective_sky_of_slice hk i h p x
  | succ n ih => exact (u.step n).bijective_sky_of_slice hk i ih p x

section

variable (hk : k.IsSlice) (h : ∀ p, V p → ∀ i, Bijective ((u.app p).f i))
include hk h

lemma bijective_dataMap (p) (x : V p) (i) : Bijective (u.dataMap p i) :=
  (h p x i).prodMap <| Bijective.piMap <|
    fun n => u.bijective_step_of_slice hk (Cx.Tower.vdeg i (n+1)) (fun q z => h q z _) n p x

lemma bijective_onCochains_of_slice (i) :
    Bijective ((u.onCochains k).f i) :=
  u.bijective_onCochains hk.bijective i fun p x => u.bijective_dataMap hk h p x i

lemma bijective_god_of_slice (p) (x : V p) (i) :
    Bijective ((u.god.app p).f i) :=
  hk.bijective_of_sections (u.god.map i) (fun _ _ _ s b =>
    u.bijective_onCochains_of_slice (hk.subpiece s b)
      (by obtain ⟨_,j,_⟩ := s; exact fun q z => h q (j q z)) i) p x

end

section

variable {u} (hu : u.IsPull) (hk : k.IsSlice)
include hu hk

lemma IsPull.onCochains_of_slice (i) : Bijective ((u.onCochains k).f i) :=
  u.bijective_onCochains_of_slice hk (fun p _ => hu p) i

lemma IsPull.dataMap_of_slice (p) (x : V p) (i) : Bijective (u.dataMap p i) :=
  u.bijective_dataMap hk (fun q _ => hu q) p x i

end

lemma onCochains_factorPull (k : Sh.Piece u.base U V) :
    u.onCochains k =
      (u.hom.onCochains V).comp ((u.base.pullCxArrow A).onCochains k) := by
  erw [← Hom.onCochains_arrow, ← onCochains_comp]
  exact onCochains_congr (ext (Geom.comp_id _).symm fun _ => .refl _) (fun _ _ _ => rfl)

lemma qisoLE_onCochains_of_slice (hk : k.IsSlice) {n : ℤ}
    (h : ∀ p, V p → (u.app p).QisoLE n) : (u.onCochains k).QisoLE n := by
  rw [onCochains_factorPull]
  exact (u.hom.qisoLE_onCochains V h).comp
    ((Cx.Hom.qiso_of_bijective _
      ((u.base.isPull_pullCxArrow A).onCochains_of_slice hk)).qisoLE n)

lemma qiso_onCochains_of_slice (hk : k.IsSlice)
    (h : ∀ p, V p → (u.app p).Qiso) : (u.onCochains k).Qiso :=
  fun i => u.qisoLE_onCochains_of_slice hk (fun p x => (h p x).qisoLE i) i le_rfl

variable {u}

lemma QisoLE.onCochains_of_slice {n : ℤ} (hu : u.QisoLE n) (hk : k.IsSlice) :
    (u.onCochains k).QisoLE n :=
  u.qisoLE_onCochains_of_slice hk (fun p _ => hu p)

lemma Qiso.onCochains_of_slice (hu : u.Qiso) (hk : k.IsSlice) :
    (u.onCochains k).Qiso :=
  u.qiso_onCochains_of_slice hk (fun p _ => hu p)

end OAI.NumberTheory.Transcendence.CxSh.Arrow

end
end
