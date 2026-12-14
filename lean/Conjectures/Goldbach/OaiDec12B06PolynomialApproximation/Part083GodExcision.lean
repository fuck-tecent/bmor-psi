import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part039TopPath
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part020Cart
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part058Godement
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part071GodExact

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.Fiber
section

/-!
# Fiber of a map of complexes of sheaves

Uses `Cx.fiber` on stalks, with product sheet structure. Its complex
of sections identifies with the fiber of the map on sections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {A' : CxSh S} {B' : CxSh S}
variable {i : ℤ}

def fiber (u : A.Hom B) : CxSh S where
  stalk p := Cx.fiber (u.app p)
  sheets i := (A.sheets i).prod (B.sheets (i-1))
  additive i := inferInstanceAs (((A.sheets i).prod (B.sheets _)).Additive)
  d_map {i j} h _ _ hs := ⟨A.d_map h hs.1,
    (B.map_reindex (show i = j-1 by omega) (u.map i hs.1)).sub
      (B.d_map (by omega) hs.2)⟩

variable {u : A.Hom B} {u' : A'.Hom B'}

theorem IsGE.fiber {b c} (ha : A.IsGE b) (hb : B.IsGE c) :
    (fiber u).IsGE (min b (c+1)) :=
  fun p => Cx.fiber.isGE (ha p) (hb p)

theorem BoundedBelow.fiber (ha : A.BoundedBelow) (hb : B.BoundedBelow) :
    (fiber u).BoundedBelow := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact (ha.fiber hb).boundedBelow

namespace fiber

def π (u : A.Hom B) : (fiber u).Hom A where
  app p := Cx.fiber.π (u.app p)
  map _ := Sheets.map_fst _ _

theorem sq_stalk {a : A.Hom A'} {b : B.Hom B'} (h : u'.comp a = b.comp u) (p : S.pt) :
    (u'.app p).comp (a.app p) = (b.app p).comp (u.app p) :=
  congrArg (fun f => f.app p) h

def map (a : A.Hom A') (b : B.Hom B') (h : u'.comp a = b.comp u) :
    (fiber u).Hom (fiber u') where
  app p := Cx.fiber.map _ _ (sq_stalk h p)
  map _ _ _ hs := ⟨a.map _ hs.1, b.map _ hs.2⟩

theorem sq_section {a : A.Hom A'} {b : B.Hom B'} (h : u'.comp a = b.comp u) (U : Sh S) :
    (u'.onSection U).comp (a.onSection U) = (b.onSection U).comp (u.onSection U) :=
  congrArg (fun f => f.onSection U) h

/-- Identification on sections. -/
def pack (u : A.Hom B) (U : Sh S) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (Cx.fiber (u.onSection U)) ((fiber u).sectionCx U)) :=
  (fiber u).toSection U
    (fun p x => Cx.fiber.map (A.sectionEval U p x) (B.sectionEval U p x) rfl)
    (fun _ s => (Cx.fiber.fst s).map.pair (Cx.fiber.snd s).map)

def unpack {U : Sh S} (s : ((fiber u).sectionCx U).E i) :
    (Cx.fiber (u.onSection U)).E i :=
  Cx.fiber.mk ⟨_, (Sheets.map_fst _ _).comp s.map⟩ ⟨_, (Sheets.map_snd _ _).comp s.map⟩

theorem bijective_pack (u : A.Hom B) (U : Sh S) (i) :
    Function.Bijective ((pack u U).f i) :=
  ⟨fun _ _ h => congrArg unpack h, fun s => ⟨unpack s, rfl⟩⟩

theorem qiso_pack (u : A.Hom B) (U : Sh S) : (pack u U).Qiso :=
  Cx.Hom.qiso_of_bijective _ (bijective_pack u U)

theorem map_pack (a : A.Hom A') (b : B.Hom B') (h : u'.comp a = b.comp u) (U : Sh S) :
    ((map a b h).onSection U).comp (pack u U) =
      (pack u' U).comp (Cx.fiber.map _ _ (sq_section h U)) := rfl

theorem acyclic_section_iff {U : Sh S} :
    ((fiber u).sectionCx U).Acyclic ↔ (u.onSection U).Qiso := by
  rw [← Cx.fiber.acyclic_iff]
  refine forall_congr' fun i => ?_
  exact (Equiv.ofBijective _ (qiso_pack u U i)).subsingleton_congr.symm

theorem qiso_map_section_iff (a : A.Hom A') (b : B.Hom B')
    (h : u'.comp a = b.comp u) (U : Sh S) :
    ((map a b h).onSection U).Qiso ↔
      (Cx.fiber.map _ _ (sq_section h U)).Qiso :=
  ⟨fun hm => (qiso_pack u' U).cancel_left (by rw [← map_pack]; exact hm.comp (qiso_pack u U)),
    fun hm => (qiso_pack u U).cancel_right (by rw [map_pack]; exact (qiso_pack u' U).comp hm)⟩

end fiber

end OAI.NumberTheory.Transcendence.CxSh

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.GodData
section

/-!
# Product data for a Godement cochain

`A.dataEval U p x i` extracts data from degree `i` cochains on `U` at
one point `p, x`. `A.dataEval_bijective` says they are freely assignable.
This presentation is natural with respect to all arrows and pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable (A : CxSh S)

/-- Product of entries at one point: entry 0 in the stalk of A,
entry n+1 in the stalk of step n. -/
def godData (i : ℤ) (p : S.pt) : AddCommGrpCat :=
  AddCommGrpCat.of ((A.stalk p).E i ×
    (∀ n : ℕ, ((A.step n).stalk p).E (vdeg i (n+1))))

variable {A} {p : S.pt} {i : ℤ}

def dataHead : A.godData i p →+ (A.stalk p).E i :=
  AddMonoidHom.fst _ _

def dataTail (n : ℕ) :
    A.godData i p →+ ((A.step n).stalk p).E (vdeg i (n+1)) :=
  (Pi.evalAddMonoidHom _ n).comp (AddMonoidHom.snd _ _)

def mkData (A : CxSh S) (x : (A.stalk p).E i)
    (y : ∀ n, ((A.step n).stalk p).E (vdeg i (n+1))) :
    A.godData i p := (x, y)

@[simp] lemma dataHead_mkData (x : (A.stalk p).E i) (y) :
    dataHead (A.mkData x y) = x := rfl

@[simp] lemma dataTail_mkData (x : (A.stalk p).E i) (y) (n) :
    dataTail n (A.mkData x y) = y n := rfl

lemma data_ext {z w : A.godData i p} (h : dataHead z = dataHead w)
    (k : ∀ n, dataTail n z = dataTail n w) : z = w :=
  Prod.ext h (funext k)

def mkDataAdd (A : CxSh S) {D : Type*} [AddCommGroup D]
    (x : D →+ (A.stalk p).E i)
    (y : ∀ n, D →+ ((A.step n).stalk p).E (vdeg i (n+1))) :
    D →+ A.godData i p :=
  x.prod (AddMonoidHom.pi y)

instance (priority := low) [A.Scalar K] : Module K (A.godData i p) :=
  (inferInstance : Module K ((A.stalk p).E i ×
    (∀ n : ℕ, ((A.step n).stalk p).E (vdeg i (n+1)))))

@[simp] lemma dataHead_scalar [A.Scalar K] (r : K) (z : A.godData i p) :
    dataHead (r • z) = r • dataHead z := rfl

@[simp] lemma dataTail_scalar [A.Scalar K] (n) (r : K) (z : A.godData i p) :
    dataTail n (r • z) = r • dataTail n z := rfl

section
variable (A)

/-- Extract at a positive step. -/
def extractNext (n : ℕ) (p : S.pt) :
    (OAI.NumberTheory.Transcendence.Cx.Hom ((A.step (n+1)).stalk p) ((A.step n).stalk p)) :=
  extract (A.step n).stalk p

def extractEvalNext (n : ℕ) (U : Sh S) (p : S.pt) (x : U p) :
    (OAI.NumberTheory.Transcendence.Cx.Hom ((A.step (n+1)).sectionCx U) ((A.step n).stalk p)) :=
  (A.extractNext n p).comp ((A.step (n+1)).sectionEval U p x)

lemma extractNext_linear [A.Scalar K] (n : ℕ) (p : S.pt) :
    (A.extractNext n p).Linear K :=
  extract_linear (A.step n).stalk p

lemma extractEvalNext_bijective (n : ℕ) (U : Sh S) (i : ℤ) :
    Function.Bijective (fun s p x => (A.extractEvalNext n U p x).f i s) :=
  extractEval_bijective (A.step n).stalk U i

def dataOfTot (p : S.pt) (i : ℤ) :
    (A.cosimp.stalk p).tot.E i →+ A.godData i p :=
  A.mkDataAdd
    (((A.stalk p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp
      (((extract A.stalk p).f _).comp (Cx.Tower.eval 0)))
    (fun n => ((A.extractNext n p).f _).comp (Cx.Tower.eval (n+1)))

lemma dataHead_ofTot (z : (A.cosimp.stalk p).tot.E i) :
    dataHead (A.dataOfTot p i z) =
      (A.stalk p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((extract _ p).f _ (Cx.Tower.eval 0 z)) := rfl

lemma dataTail_ofTot (n : ℕ) (z : (A.cosimp.stalk p).tot.E i) :
    dataTail n (A.dataOfTot p i z) =
      (A.extractNext n p).f _ (Cx.Tower.eval (n+1) z) := rfl

lemma dataOfTot_scalar [A.Scalar K] (r : K) (z : (A.cosimp.stalk p).tot.E i) :
    A.dataOfTot p i (r • z) = r • A.dataOfTot p i z := by
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_scalar, dataHead_ofTot, dataHead_ofTot, Cx.Tower.eval_smul,
        extract_linear (K := K), Cx.reindex_smul]
  · rw [dataTail_scalar, dataTail_ofTot, dataTail_ofTot, Cx.Tower.eval_smul,
        A.extractNext_linear (K := K)]

def dataExtract (p : S.pt) (i : ℤ) : (A.god.stalk p).E i →+ A.godData i p :=
  (A.dataOfTot p i).comp ((A.godProj p).f i)

lemma dataExtract_scalar [A.Scalar K] (r : K) (z : (A.god.stalk p).E i) :
    A.dataExtract p i (r • z) = r • A.dataExtract p i z := by
  unfold dataExtract
  rw [AddMonoidHom.comp_apply, A.godProj_linear (K := K), dataOfTot_scalar]; rfl

def dataEval (U : Sh S) (p : S.pt) (x : U p) (i : ℤ) :
    (A.cochains U).E i →+ A.godData i p :=
  (A.dataExtract p i).comp ((A.god.sectionEval U p x).f i)

variable {U : Sh S}

lemma dataHead_eval (x : U p) (s : (A.cochains U).E i) :
    dataHead (A.dataEval U p x i s) =
      (A.stalk p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) ((extractEval A.stalk U p x).f _
        (Cx.Tower.eval 0 ((A.cochainUnpack U).f i s))) := rfl

lemma dataTail_eval (n : ℕ) (x : U p) (s : (A.cochains U).E i) :
    dataTail n (A.dataEval U p x i s) =
      (A.extractEvalNext n U p x).f _ (Cx.Tower.eval (n+1) ((A.cochainUnpack U).f i s)) :=
  rfl

lemma dataEval_ext {s t : (A.cochains U).E i}
    (h : ∀ p x, A.dataEval U p x i s = A.dataEval U p x i t) :
    s = t := by
  refine (A.cochainUnpack_bijective U i).1 (Cx.Tower.tot_ext ?_)
  rintro (_ | n)
  · refine extractEval_ext A.stalk (U := U) (fun p x => ?_)
    have e := congrArg dataHead (h p x)
    rw [dataHead_eval, dataHead_eval] at e
    exact (Cx.bijective_reindex _).1 e
  · refine (A.extractEvalNext_bijective n U _).1 (funext fun p => funext fun x => ?_)
    have e := congrArg (dataTail n) (h p x)
    rw [dataTail_eval, dataTail_eval] at e
    exact e

lemma dataEval_bijective (U : Sh S) (i : ℤ) :
    Function.Bijective (fun s p x => A.dataEval U p x i s) := by
  refine ⟨fun _ _ e => A.dataEval_ext (fun p x => congrFun (congrFun e p) x), ?_⟩
  intro z
  obtain ⟨a,ha⟩ := (extractEval_bijective A.stalk U (vdeg i 0)).2
    (fun p x => (A.stalk p).reindex (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega)) (dataHead (z p x)))
  choose b hb using fun n =>
    (A.extractEvalNext_bijective n U _).2 (fun p x => dataTail n (z p x))
  let t : (A.cosimp.sec U).tot.E i :=
    Cx.Tower.pack _ (fun n => match n with | 0 => a | n+1 => b n)
  refine ⟨(A.cochainPack U).f i t, funext fun p => funext fun x => ?_⟩
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_eval, cochainUnpack_pack]
    have e := congrFun (congrFun ha p) x
    dsimp only at e
    change (A.stalk p).reindex _ ((extractEval A.stalk U p x).f _ a) = _
    rw [e, Cx.reindex_reindex, Cx.reindex_refl]
  · rw [dataTail_eval, cochainUnpack_pack]
    exact congrFun (congrFun (hb n) p) x

lemma dataEval_scalar [A.Scalar K] (r : K) (x : U p) (s : (A.cochains U).E i) :
    A.dataEval U p x i (r • s) = r • A.dataEval U p x i s :=
  A.dataExtract_scalar r _

lemma dataEval_res {V : Sh S} (k : V.Hom U) (x : V p) (s : (A.cochains U).E i) :
    A.dataEval V p x i ((A.god.res k).f i s) = A.dataEval U p (k p x) i s :=
  rfl

def stalkRetraction (p : S.pt) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.god.stalk p) (A.stalk p)) :=
  (extract _ p).comp (A.cosimp.π.app p)

lemma stalkRetraction_linear [A.Scalar K] (p : S.pt) :
    (A.stalkRetraction p).Linear K :=
  (extract_linear _ p).comp (A.cosimp.tower.linear_π p)

lemma stalkRetraction_augment (p : S.pt) :
    (A.stalkRetraction p).comp (A.augment.app p) = .id _ := by
  have h : A.cosimp.π.comp A.augment = A.coact :=
    A.cosimp.tower.π_aug _ A.isAug_coact.w
  erw [stalkRetraction, Cx.Hom.comp_assoc, ← Hom.comp_app, h, extract_coact]

lemma dataHead_extract (z : (A.god.stalk p).E i) :
    dataHead (A.dataExtract p i z) = (A.stalkRetraction p).f i z :=
  (Cx.Hom.f_reindex (extract A.stalk p) (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))
    (Cx.Tower.eval 0 ((A.godProj p).f i z))).symm

lemma dataExtract_augment (z : (A.stalk p).E i) :
    A.dataExtract p i ((A.augment.app p).f i z) = A.mkData z 0 := by
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_extract, dataHead_mkData]
    exact Cx.Hom.congr_f (A.stalkRetraction_augment p) z
  · have e := Cx.Hom.congr_f (A.godProj_augment p) z
    rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply] at e
    rw [dataExtract, AddMonoidHom.comp_apply, dataTail_ofTot, dataTail_mkData]
    rw [e, Cx.Semi.aug, Cx.Tower.aug_f_apply,
        Cx.Tower.eval_entry_ne (Nat.succ_ne_zero _), map_zero]
    rfl

lemma dataEval_into (x : U p) (s : (A.sectionCx U).E i) :
    A.dataEval U p x i ((A.intoCochains U).f i s) =
      A.mkData ((A.sectionEval U p x).f i s) 0 :=
  A.dataExtract_augment _

end

namespace Arrow
variable {B : CxSh T} {C : CxSh R}
variable (u : A.Arrow B)

lemma extractNext (n : ℕ) (q : T.pt) :
    (B.extractNext n q).comp ((u.step (n+1)).app q) =
      ((u.step n).app q).comp (A.extractNext n (u.base q)) :=
  (u.step n).extract_sky q

def dataMap (q : T.pt) (i : ℤ) : A.godData i (u.base q) →+ B.godData i q :=
  B.mkDataAdd
    (((u.app q).f i).comp dataHead)
    (fun n => (((u.step n).app q).f _).comp (dataTail n))

variable {q : T.pt}

@[simp] lemma dataHead_map (z : A.godData i (u.base q)) :
    dataHead (u.dataMap q i z) = (u.app q).f i (dataHead z) :=
  rfl

@[simp] lemma dataTail_map (n : ℕ) (z : A.godData i (u.base q)) :
    dataTail n (u.dataMap q i z) = ((u.step n).app q).f _ (dataTail (p := u.base q) n z) :=
  rfl

lemma dataOfTot_map (z : (A.cosimp.stalk (u.base q)).tot.E i) :
    B.dataOfTot q i ((u.cosimp.stalk q).tot.f i z) =
      u.dataMap q i (A.dataOfTot (u.base q) i z) := by
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_ofTot, dataHead_map, dataHead_ofTot, Cx.Hom.f_reindex]
    exact congrArg _ (Cx.Hom.congr_f (u.extract_sky q) (Cx.Tower.eval 0 z))
  · rw [dataTail_ofTot, dataTail_map, dataTail_ofTot]
    exact Cx.Hom.congr_f (u.extractNext n q) (Cx.Tower.eval (n+1) z)

lemma dataExtract_god (z : (A.god.stalk (u.base q)).E i) :
    B.dataExtract q i ((u.god.app q).f i z) =
      u.dataMap q i (A.dataExtract (u.base q) i z) := by
  change B.dataOfTot q i (((B.godProj q).comp (u.god.app q)).f i z) = _
  rw [godProj_god]
  exact u.dataOfTot_map ((A.godProj (u.base q)).f i z)

lemma dataEval_onCochains {U : Sh S} {V : Sh T}
    (k : Sh.Piece u.base U V) (x : V q) (s : (A.cochains U).E i) :
    B.dataEval V q x i ((u.onCochains k).f i s) =
      u.dataMap q i (A.dataEval U (u.base q) (k.app q x) i s) :=
  u.dataExtract_god ((A.god.sectionEval U _ (k.app q x)).f i s)

end Arrow

def dataGlobal (A : CxSh S) (p : S.pt) (i : ℤ) :
    A.Rsections.E i →+ A.godData i p :=
  A.dataEval (Sh.const S Unit) p () i

lemma dataGlobal_bijective (A : CxSh S) (i : ℤ) :
    Function.Bijective (fun s p => A.dataGlobal p i s) := by
  refine ⟨fun _ _ e => A.dataEval_ext (fun p _ => congrFun e p), ?_⟩
  intro z
  obtain ⟨s,h⟩ := (A.dataEval_bijective (Sh.const S Unit) i).2 (fun p _ => z p)
  exact ⟨s,funext fun p => congrFun (congrFun h p) ()⟩

lemma dataGlobal_surjective (A : CxSh S) (p : S.pt) (i : ℤ) :
    Function.Surjective (A.dataGlobal p i) := by
  classical
  intro z
  obtain ⟨s,h⟩ := (A.dataGlobal_bijective i).2 (Pi.single p z)
  exact ⟨s,(congrFun h p).trans (Pi.single_eq_same ..)⟩

lemma dataExtract_surjective (A : CxSh S) (p : S.pt) (i : ℤ) :
    Function.Surjective (A.dataExtract p i) := by
  intro z
  obtain ⟨s,hs⟩ := A.dataGlobal_surjective p i z
  exact ⟨(A.god.sectionEval (Sh.const S Unit) p ()).f i s,hs⟩

namespace Arrow

variable {B : CxSh T} {C : CxSh R} (u : A.Arrow B)

lemma dataGlobal_rg (q : T.pt) (s : A.Rsections.E i) :
    B.dataGlobal q i (u.rg.f i s) =
      u.dataMap q i (A.dataGlobal (u.base q) i s) :=
  u.dataEval_onCochains (.unit _ (Sh.const T Unit)) () s

lemma dataMap_id (z : A.godData i p) : (id A).dataMap p i z = z := by
  obtain ⟨s,rfl⟩ := A.dataGlobal_surjective p i z
  exact ((id A).dataGlobal_rg p s).symm.trans
    (by rw [rg_id]; rfl)

lemma dataMap_comp (v : B.Arrow C) (r : R.pt) (z : A.godData i (u.base (v.base r))) :
    (v.comp u).dataMap r i z = v.dataMap r i (u.dataMap (v.base r) i z) := by
  obtain ⟨s,rfl⟩ := A.dataGlobal_surjective _ i z
  refine ((v.comp u).dataGlobal_rg r s).symm.trans ?_
  rw [rg_comp, Cx.Hom.comp_f, AddMonoidHom.comp_apply, dataGlobal_rg, dataGlobal_rg]

lemma Semilinear.dataMap [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (h : u.Semilinear σ) (q : T.pt) (r : K) (z : A.godData i (u.base q)) :
    u.dataMap q i (r • z) = σ r • u.dataMap q i z :=
  data_ext (h q i r (dataHead z)) fun n => h.step n q _ r (dataTail n z)

lemma Linear.dataMap [A.Scalar K] [B.Scalar K]
    {u : A.Arrow B} (h : u.Linear K) (q : T.pt) (r : K) (z : A.godData i (u.base q)) :
    u.dataMap q i (r • z) = r • u.dataMap q i z :=
  h.semi.dataMap q r z

end Arrow

namespace Hom
variable {B : CxSh S} (u : A.Hom B)

lemma extractNext (n : ℕ) (p : S.pt) :
    (B.extractNext n p).comp ((u.step (n+1)).app p) =
      ((u.step n).app p).comp (A.extractNext n p) :=
  (u.step n).extract_sky p

def dataMap (p : S.pt) (i : ℤ) : A.godData i p →+ B.godData i p :=
  B.mkDataAdd
    (((u.app p).f i).comp dataHead)
    (fun n => (((u.step n).app p).f _).comp (dataTail n))

@[simp] lemma dataHead_map (z : A.godData i p) :
    dataHead (u.dataMap p i z) = (u.app p).f i (dataHead z) :=
  rfl

@[simp] lemma dataTail_map (n : ℕ) (z : A.godData i p) :
    dataTail n (u.dataMap p i z) = ((u.step n).app p).f _ (dataTail n z) :=
  rfl

lemma dataMap_arrow (z : A.godData i p) :
    u.arrow.dataMap p i z = u.dataMap p i z := by
  refine data_ext rfl (fun n => ?_)
  have e : (u.arrow.step n).app p = (u.step n).app p :=
    eq_of_heq (Arrow.congr_heq_app (u.arrow_step n).symm p)
  exact Cx.Hom.congr_f e (dataTail n z)

lemma dataExtract_god (z : (A.god.stalk p).E i) :
    B.dataExtract p i ((u.god.app p).f i z) =
      u.dataMap p i (A.dataExtract p i z) := by
  have e : u.god.app p = u.arrow.god.app p :=
    eq_of_heq (Arrow.congr_heq_app u.arrow_god p)
  rw [e, ← dataMap_arrow]
  exact u.arrow.dataExtract_god z

lemma dataEval_onCochains {U : Sh S} (x : U p) (s : (A.cochains U).E i) :
    B.dataEval U p x i ((u.onCochains U).f i s) =
      u.dataMap p i (A.dataEval U p x i s) :=
  u.dataExtract_god ((A.god.sectionEval U p x).f i s)

lemma dataGlobal_rg (s : A.Rsections.E i) :
    B.dataGlobal p i (u.rg.f i s) = u.dataMap p i (A.dataGlobal p i s) :=
  u.dataEval_onCochains (U := Sh.const S Unit) () s

end Hom
end OAI.NumberTheory.Transcendence.CxSh

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
section

/-!
# Godement augmentation

* The augmentation is a quasi-isomorphism for bounded below complexes.
* On any domain, in the lowest degree it gives isomorphism
  from sections cohomology to hypercohomology (and injective in next degree).
* Also: tower stalk comparison whenever finite diagonal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {X : ℕ → CxSh S} (T : Tower X)

lemma proj_injective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Injective ((T.proj p).f i) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U,x,s,rfl,N,hN⟩ := (T.tot.chartGerm p i).surj_often h a
  let z := fun q (y : S.ptOver U q) => (T.tot.chartEval y).f i s
  have hz : (T.tot.sheets i).Good z := (T.tot.map_sectionEval s).good
  let P := fun n q y => (T.component i n).app q (z q y) = 0
  have hh (n : Fin N) : Site.Near x (P n) := by
    refine ((X n).sheets _).local_eq ((T.component i n).map hz) (Sheets.good_zero _ U) x ?_
    change Cx.Tower.eval n.val ((T.proj p).f i ((T.tot.chartEval x).f i s)) = 0
    rw [ha, map_zero]
  obtain ⟨V,y,j,w,d⟩ := Site.Near.all hh
  change z p x = 0
  rw [← w]
  refine T.good_ext_proj (hz.res j) (Sheets.good_zero _ V)
    (fun q v => ?_) p y
  rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  refine Cx.Tower.tot_ext fun n => ?_
  rw [map_zero]
  rcases lt_or_ge n N with e|e
  · exact d q v ⟨n,e⟩
  · exact (hN n e q (S.map j q v)).elim ..

lemma lift_finite (p : S.pt) (i : ℤ) (a : (T.stalk p).tot.E i)
    (N : ℕ) (ha : ∀ n ≥ N, Cx.Tower.eval n a = 0) :
    ∃ b, (T.proj p).f i b = a := by
  choose U x s hs using (fun n : Fin N => (X n).chartEval_surj _ (Cx.Tower.eval n a))
  obtain ⟨V,y,j,w⟩ := S.refine_family x
  have lift (n : ℕ) :
      ∃ t, ((X n).chartEval y).f _ t = Cx.Tower.eval n a := by
    rcases lt_or_ge n N with h|h
    · let k : Fin N := ⟨n,h⟩
      change ∃ t, ((X k).chartEval y).f _ t = Cx.Tower.eval k.val a
      exact ⟨((X k).chartRes (j k)).f _ (s k), by rw [chartEval_res, w, hs]⟩
    · exact ⟨0, by rw [map_zero, ha n h]⟩
  choose t ht using lift
  exact ⟨(T.germ y).f i ((T.sec _).pack t), Cx.Tower.tot_ext ht⟩

lemma proj_bijective_local (p : S.pt) (i : ℤ)
    (h : Site.OftenChart p fun U =>
      ∃ N : ℕ, ∀ n ≥ N, ∀ q, S.ptOver U q → Subsingleton (((X n).stalk q).E (vdeg i n))) :
    Function.Bijective ((T.proj p).f i) := by
  refine ⟨T.proj_injective_local p i h, fun a => ?_⟩
  obtain ⟨U,⟨x⟩⟩ := S.inhabited p
  obtain ⟨V,y,_,_,N,hN⟩ := h U x
  exact T.lift_finite p i a N (fun n hn => (hN n hn p y).elim ..)

lemma proj_bijective_on (U : Sh S) {b}
    (h : ∀ n q, U q → ((X n).stalk q).IsGE b)
    {p} (x : U p) (i) :
    Function.Bijective ((T.proj p).f i) :=
  T.proj_bijective_local p i <| (U.often_hom x).mono fun _ ⟨k⟩ =>
    ⟨(i-b+1).toNat, fun n _ q y => h n q (k q y) _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))⟩

lemma proj_bijective {b} (h : ∀ n, (X n).IsGE b) (p i) :
    Function.Bijective ((T.proj p).f i) :=
  T.proj_bijective_on (Sh.const S Unit) (fun n q _ => h n q) (p := p) () i

end Tower

variable (A : CxSh S)

/-- Extra codegeneracy on the semicosimplicial stalk complex. -/
def godExtra (p : S.pt) :
    (A.cosimp.stalk p).Extra (A.coact.app p) where
  r := extract A.stalk p
  s n := A.extractNext n p
  retract := extract_coact p
  s_zero n := by
    change (A.extractNext n p).comp ((A.coface 0).app p) = _
    rw [A.coface_zero]
    exact extract_coact (A := A.step n) p
  s_one := A.coact.extract_sky p
  s_succ i := (A.coface i).extract_sky p

lemma qiso_proj_augment (p : S.pt) :
    ((A.godProj p).comp (A.augment.app p)).Qiso := by
  rw [godProj_augment]
  exact (A.godExtra p).qiso_aug _

lemma augment_injective (p i) :
    Function.Injective ((A.augment.app p).f i) :=
  Function.LeftInverse.injective (g := (A.stalkRetraction p).f i)
    (Cx.Hom.congr_f (A.stalkRetraction_augment p))

lemma augment_injective_H (p i) :
    Function.Injective ((A.augment.app p).H i) :=
  Function.LeftInverse.injective (g := (A.stalkRetraction p).H i)
    (fun x => by simpa using Cx.Hom.congr_H (A.stalkRetraction_augment p) x)

lemma godProj_bijective_on (U : Sh S) {b}
    (h : ∀ q, U q → (A.stalk q).IsGE b) {p} (x : U p) (i) :
    Function.Bijective ((A.godProj p).f i) :=
  A.cosimp.tower.proj_bijective_on U (b := b)
    (fun n q y j hj =>
      test_stageMap_app (Hom.id A).app (Hom.id A).app U .trivial j
        (fun z w => h z w j hj) n q y) x i

lemma godProj_bijective (h : A.BoundedBelow) (p i) :
    Function.Bijective ((A.godProj p).f i) := by
  obtain ⟨b,h⟩ := h
  exact A.cosimp.tower.proj_bijective h.step p i

lemma augment_qiso_on (U : Sh S) {b}
    (h : ∀ q, U q → (A.stalk q).IsGE b) {p} (x : U p) :
    (A.augment.app p).Qiso :=
  ((A.godProj p).qiso_of_bijective (A.godProj_bijective_on U h x)).cancel_left
    (A.qiso_proj_augment p)

/-- The Godement complex is a resolution (bounded below). -/
lemma augment_qiso (h : A.BoundedBelow) : A.augment.Qiso :=
  fun p => ((A.godProj p).qiso_of_bijective (A.godProj_bijective h p)).cancel_left
    (A.qiso_proj_augment p)

lemma stalkRetraction_qiso (h : A.BoundedBelow) (p : S.pt) :
    (A.stalkRetraction p).Qiso :=
  (A.augment_qiso h p).cancel_right (by rw [stalkRetraction_augment]; exact Cx.Hom.qiso_id)

variable {A}

lemma Arrow.stalkRetraction_god {T : Site} {B : CxSh T} (u : A.Arrow B) (q : T.pt) :
    (B.stalkRetraction q).comp (u.god.app q) = (u.app q).comp (A.stalkRetraction (u.base q)) := by
  apply Cx.Hom.ext; intro i x
  erw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, Cx.Hom.comp_f, AddMonoidHom.comp_apply,
    ← dataHead_extract, u.dataExtract_god, u.dataHead_map, dataHead_extract]
  rfl

lemma Hom.stalkRetraction_god {B : CxSh S} (u : A.Hom B) (p : S.pt) :
    (B.stalkRetraction p).comp (u.god.app p) = (u.app p).comp (A.stalkRetraction p) := by
  apply Cx.Hom.ext; intro i x
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, ← dataHead_extract, u.dataExtract_god,
    u.dataHead_map]

end CxSh

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

lemma Map.reflect_here {f : ∀ p, A p → B p} (hf : a.Map b f)
    {U} (hi : ∀ p, S.ptOver U p → Function.Injective (f p))
    {s : S.Fam A U} (hs : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V,y,i,rfl,t,ht,w⟩ := a.exists_good_over x (s p x)
  obtain ⟨W,z,j,rfl,e⟩ := b.local_eq (hf ht) (hs.res i) y (congrArg (f p) w)
  exact ⟨W,z,j ≫ i,S.map_comp .., (ht.res j).congr fun q w =>
    hi q (S.map (j ≫ i) q w) (by simpa using e q w)⟩

lemma Map.reflect_map {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hi : ∀ p, C p → Function.Injective (f p))
    {s : ∀ p, C p → A p} (hs : c.Map b (fun p x => f p (s p x))) : c.Map a s :=
  fun _ z hz => hf.reflect_here (fun p x => hi p (z p x)) (hs hz)

lemma Map.exists_map {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hi : ∀ p, C p → Function.Injective (f p))
    {s : ∀ p, C p → B p} (hs : c.Map b s)
    (h : ∀ p x, ∃ y, f p y = s p x) :
    ∃ t : c.Hom a, ∀ p x, f p (t p x) = s p x := by
  choose t w using h
  exact ⟨⟨t,hf.reflect_map hi (fun _ _ hz => (hs hz).congr fun _ _ => (w ..).symm)⟩,w⟩

end Sheets

namespace CxSh

variable {A : CxSh S} {B : CxSh S}
variable {i j b : ℤ}

lemma Hom.onSection_injective (u : A.Hom B) (U : Sh S) (i)
    (h : ∀ p, U p → Function.Injective ((u.app p).f i)) :
    Function.Injective ((u.onSection U).f i) :=
  fun _ _ e => section_ext fun p x => h p x (congrArg ((B.sectionEval U p x).f i) e)

lemma Hom.onSection_lift (u : A.Hom B) (U : Sh S) (i)
    (h : ∀ p, U p → Function.Injective ((u.app p).f i))
    (s : (B.sectionCx U).E i)
    (hs : ∀ p x, ∃ y, (u.app p).f i y = (B.sectionEval U p x).f i s) :
    ∃ t, (u.onSection U).f i t = s := by
  obtain ⟨t,w⟩ := (u.map i).exists_map h (B.map_sectionEval s) hs
  exact ⟨t, section_ext w⟩

lemma Hom.onSection_bijective (u : A.Hom B) (U : Sh S) (i)
    (h : ∀ p, U p → Function.Bijective ((u.app p).f i)) :
    Function.Bijective ((u.onSection U).f i) :=
  have hi p x := (h p x).1
  ⟨u.onSection_injective U i hi, fun s => u.onSection_lift U i hi s fun p x => (h p x).2 _⟩

lemma section_H_zero_of_low (A : CxSh S) (U : Sh S) (i : ℤ)
    (h : ∀ p, U p → (A.stalk p).IsGE (i-1))
    (he : ∀ p, U p → (A.stalk p).Acyclic) :
    Subsingleton ((A.sectionCx U).H i) := by
  apply Cx.exact_iff.mpr
  intro s hs
  have hi (p) (x : U p) : Function.Injective ((A.stalk p).d (sub_add_cancel i 1)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨y,hy⟩ := Cx.exact_iff.mp (he p x _) a ((Cx.cycle_iff _ _).mpr ha)
    rw [← hy, (h p x _ (by omega)).elim y 0, map_zero]
  obtain ⟨t,w⟩ := (A.d_map _).exists_map hi (A.map_sectionEval s)
    (fun p x => Cx.exact_iff.mp (he p x i) _ (hs.map (A.sectionEval U p x)))
  exact ⟨t, section_ext w⟩

lemma Hom.onSection_H_low (u : A.Hom B) (U : Sh S) (b : ℤ)
    (ha : ∀ p, U p → (A.stalk p).IsGE b)
    (hb : ∀ p, U p → (B.stalk p).IsGE b)
    (h : ∀ p, U p → (u.app p).Qiso)
    (w : i+1=j) (hi : i ≤ b) :
    Function.Surjective ((u.onSection U).H i) ∧ Function.Injective ((u.onSection U).H j) := by
  rw [← Cx.fiber.H_zero_iff w]
  have := (fiber u).section_H_zero_of_low U j
    (fun p x k _ => Cx.fiber.isGE (ha p x) (hb p x) k (by omega))
    (fun p x => Cx.fiber.acyclic_iff.mpr (h p x))
  exact (fiber.qiso_pack u U j).1.subsingleton

lemma isGE_god_on (A : CxSh S) (U : Sh S) (h : ∀ p, U p → (A.stalk p).IsGE b)
    (p) (x : U p) : (A.god.stalk p).IsGE b := by
  intro i hi
  refine (Hom.id A).god.test_of_often (.id _) .trivial p i ((U.often_hom x).mono fun V ⟨k⟩ => ?_)
  exact (Hom.id A).test_onCochains (.id _) (S.yon V) .trivial i
    (fun q y j hj => h q (k q y) j (lt_of_le_of_lt hj hi))

variable (A)

lemma intoCochains_H_low (U : Sh S) (b : ℤ)
    (h : ∀ p, U p → (A.stalk p).IsGE b) (w : i+1=j) (hi : i ≤ b) :
    Function.Surjective ((A.intoCochains U).H i) ∧
      Function.Injective ((A.intoCochains U).H j) :=
  A.augment.onSection_H_low U b h (A.isGE_god_on U h)
    (fun _ => A.augment_qiso_on U h) w hi

lemma intoCochains_qisoLE (h : A.IsGE b) (U : Sh S) :
    (A.intoCochains U).QisoLE b :=
  fun i hi =>
    ⟨(A.intoCochains_H_low U b (fun p _ => h p) (sub_add_cancel i 1) (by omega)).2,
     (A.intoCochains_H_low U b (fun p _ => h p) rfl hi).1⟩

end CxSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision
section

/-!
# Excision for Godement cochains

A pushout of sections domains, along one mono, gives a short exact
sequence on Godement cochains. We express the pushout condition pointwise.
-/

section

namespace OAI.NumberTheory.Transcendence

/-- An excision square of sets:
```
 W --a→ Z
 |      |
 b      i
 ↓      ↓
 Y --f→ X
```
The vertical maps are injective and f identifies the complements. -/
structure Excises {W : Type*} {Z : Type*} {Y : Type*} {X : Type*} (a : W → Z) (b : W → Y)
    (i : Z → X) (f : Y → X) : Prop where
  comm w : i (a w) = f (b w)
  mono : Function.Injective i
  mono' : Function.Injective b
  pull z y : i z = f y → ∃ w, a w = z ∧ b w = y
  lifts x : x ∉ Set.range i → ∃! y, f y = x

namespace Excises

variable {W : Type*} {Z : Type*} {Y : Type*} {X : Type*}
  {a : W → Z} {b : W → Y} {i : Z → X} {f : Y → X}

lemma cover (e : Excises a b i f) (x) : x ∈ Set.range i ∨ x ∈ Set.range f :=
  (em _).imp_right fun h => (e.lifts x h).exists

lemma glue (e : Excises a b i f) {T : Sort*}
    (u : Z → T) (v : Y → T) (hu : ∀ w, u (a w) = v (b w)) :
    ∃ t : X → T, (∀ z, t (i z) = u z) ∧ (∀ y, t (f y) = v y) := by
  have h (x : X) : ∃ t, (∀ z, i z = x → t = u z) ∧ (∀ y, f y = x → t = v y) := by
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      refine ⟨u z,fun _ h => congrArg u (e.mono h.symm),fun y h => ?_⟩
      obtain ⟨w,rfl,rfl⟩ := e.pull z y h.symm
      exact hu w
    · obtain ⟨y,_,un⟩ := e.lifts x hx
      exact ⟨v y,fun z h => (hx ⟨z,h⟩).elim,fun _ h => congrArg v (un _ h).symm⟩
  choose t ht kt using h
  exact ⟨t,fun _ => ht _ _ rfl,fun _ => kt _ _ rfl⟩

end Excises

namespace CxSh

variable {S : Site} (A : CxSh S)
  {W : Sh S} {Z : Sh S} {Y : Sh S} {X : Sh S}
  (a : W.Hom Z) (b : W.Hom Y) (i : Z.Hom X) (f : Y.Hom X)
  (h : ∀ p, Excises (a p) (b p) (i p) (f p))
  {n : ℤ}

lemma dataEval_exists (t : ∀ p, X p → A.godData n p) :
    ∃ s, ∀ p x, A.dataEval X p x n s = t p x := by
  obtain ⟨s,e⟩ := (A.dataEval_bijective X n).2 t
  exact ⟨s,fun p x => congrFun (congrFun e p) x⟩

include h

lemma glue_cochains (u : (A.cochains Z).E n) (v : (A.cochains Y).E n)
    (e : (A.god.res a).f n u = (A.god.res b).f n v) :
    ∃ s, (A.god.res i).f n s = u ∧ (A.god.res f).f n s = v := by
  choose t h₁ h₂ using fun p => (h p).glue
    (fun z => A.dataEval Z p z n u) (fun y => A.dataEval Y p y n v)
    (fun w => congrArg (A.dataEval W p w n) e)
  obtain ⟨s,hs⟩ := A.dataEval_exists t
  exact ⟨s,A.dataEval_ext fun p z => (hs p _).trans (h₁ p z),
    A.dataEval_ext fun p y => (hs p _).trans (h₂ p y)⟩

lemma shortExact_excision :
    Cx.ShortExact (Cx.prod.lift (A.god.res i) (A.god.res f))
      (Cx.MV.diff (A.god.res a) (A.god.res b)) where
  inj n _ _ e := by
    refine section_ext fun p x => ?_
    rcases (h p).cover x with ⟨z,rfl⟩ | ⟨y,rfl⟩
    · exact congrArg ((A.god.sectionEval Z p z).f n) (congrArg Cx.prod.fst e)
    · exact congrArg ((A.god.sectionEval Y p y).f n) (congrArg Cx.prod.snd e)
  exact n uv := by
    rw [Cx.MV.diff_f, sub_eq_zero]
    constructor
    · intro e
      obtain ⟨s,hu,hv⟩ := A.glue_cochains a b i f h _ _ e
      exact ⟨s,Cx.prod.ext hu hv⟩
    · rintro ⟨s,rfl⟩
      exact section_ext fun p w => congrArg
        (fun x => (A.god.sectionEval X p x).f n s) ((h p).comm w)
  surj n t := by
    -- Or use res_god_surj (TopSite.Acyclic)
    obtain ⟨v,hv⟩ := A.dataEval_exists (X := Y) (fun p =>
      Function.extend (b p) (fun w => A.dataEval W p w n (-t)) (fun _ => 0))
    have e : (A.god.res b).f n v = -t := A.dataEval_ext fun p w =>
      (hv p (b p w)).trans ((h p).mono'.extend_apply _ _ w)
    refine ⟨Cx.prod.mk 0 v, ?_⟩
    rw [Cx.MV.diff_f]
    change (A.god.res a).f n 0 - (A.god.res b).f n v = t
    rw [e,map_zero,zero_sub,neg_neg]

lemma cart_excision :
    Cx.IsCart (A.god.res i) (A.god.res f) (A.god.res a) (A.god.res b) :=
  .of_shortExact (A.shortExact_excision a b i f h)

end CxSh
end OAI.NumberTheory.Transcendence

end
end
