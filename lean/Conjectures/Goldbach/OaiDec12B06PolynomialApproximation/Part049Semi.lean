import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part016QisoLE
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part037PushCx
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part038Semi
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.Tower
section

/-!
# Double complexes and product totalization

`CxSh.Tower X` analogous to `Cx.Tower`.
Key API:
* `T.stalk p`, `T.sec U` extracted towers of abelian groups;
* `T.tot`, with
* sections `T.unpack U` bijective onto totals of `T.sec U`;
* stalk map `T.proj p` to total of `T.stalk p` (not in general bijective);
* `T.hom_ext` for maps into the total, via stalk projections.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

variable {S : Site}
variable {K : Type*} [Ring K]

lemma Site.yonMap_id (S : Site) (U : S.Obj) :
    S.yonMap (𝟙 U) = (S.yon U).sheets.id :=
  Sheets.Hom.ext (funext fun p => funext (S.map_id p))

lemma Site.yonMap_comp (S : Site) {U V W : S.Obj} (f : U ⟶ V) (g : V ⟶ W) :
    S.yonMap (f ≫ g) = (S.yonMap g).comp (S.yonMap f) :=
  Sheets.Hom.ext (funext fun p => funext (S.map_comp f g p))

namespace CxSh

section
variable {A : CxSh S} {B : CxSh S}
variable {U : Sh S} {i : ℤ}

lemma res_id : A.res (V := U) (U := U) (Sheets.id U.sheets) = .id _ := rfl

lemma section_ext_charts {s t : (A.sectionCx U).E i}
    (h : ∀ V (v : (S.yon V).Hom U), (A.res v).f i s = (A.res v).f i t) : s = t :=
  section_ext fun p x => by
    obtain ⟨V,y,v,rfl⟩ := U.sheets.exists_sec x
    exact congrArg ((A.chartEval y).f i) (h V v)

/-- Section specified by tests on charts. -/
def ofCharts (A : CxSh S)
    (z : ∀ V, (S.yon V).Hom U → (A.chartCx V).E i)
    (h : ∀ ⦃V W⦄ (j : W ⟶ V) v, (A.chartRes j).f i (z V v) = z W (v.comp (S.yonMap j))) :
    (A.sectionCx U).E i :=
  Sheets.ofCharts (b := A.sheets i) z (fun _ _ j v => (h j v).symm)

lemma res_ofCharts (A : CxSh S)
    (z : ∀ V, (S.yon V).Hom U → (A.chartCx V).E i) (h) (V) (v : (S.yon V).Hom U) :
    (A.res v).f i (A.ofCharts z h) = z V v :=
  Sheets.ofCharts_comp (b := A.sheets i) z (fun _ _ j v => (h j v).symm) v

namespace Hom

lemma onSection_zero (U : Sh S) : (0 : A.Hom B).onSection U = 0 := rfl

lemma onSection_add (f g : A.Hom B) (U : Sh S) :
    (f+g).onSection U = f.onSection U + g.onSection U := rfl

def ofPresheaf (k : Cx.NatX A.presheaf B.presheaf) : A.Hom B :=
  (Arrow.ofPresheaf (.id S) (A := B) k).vertical rfl

lemma presheaf_ofPresheaf (k : Cx.NatX A.presheaf B.presheaf) :
    (ofPresheaf k).presheaf = k :=
  Arrow.presheaf_ofPresheaf (.id S) (A := B) k

lemma ofPresheaf_presheaf (f : A.Hom B) : ofPresheaf f.presheaf = f :=
  arrow_injective (Arrow.ofPresheaf_presheaf f.arrow)

lemma presheaf_injective : Function.Injective (presheaf : A.Hom B → _) :=
  Function.LeftInverse.injective ofPresheaf_presheaf

lemma onSection_ext {f g : A.Hom B}
    (h : ∀ V, f.onSection (S.yon V) = g.onSection (S.yon V)) : f = g :=
  presheaf_injective (Cx.NatX.ext fun U => h U.unop)

lemma semilinear_iff_presheaf (f : A.Hom B) {L : Type*} [Ring L] (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] :
    f.Semilinear σ ↔ f.presheaf.Semilinear σ :=
  f.arrow.semilinear_iff_presheaf σ

lemma linear_iff_presheaf (f : A.Hom B) [A.Scalar K] [B.Scalar K] :
    f.Linear K ↔ f.presheaf.Linear K :=
  f.semilinear_iff_presheaf (.id K)

end Hom

end

end CxSh

namespace Site

lemma assocCx_map (S : Site) (P : S.Objᵒᵖ ⥤ Cx) {Z : S.pt → Type*} {z : Sheets Z} (i : ℤ)
    {m : ∀ p, ((S.assocCx P).stalk p).E i → Z p}
    (h : ∀ U (s : (P.obj (op U)).E i), z.Good
      (fun p x => m p ((S.cxGerm P x).f i s))) :
    ((S.assocCx P).sheets i).Map z m :=
  S.assoc_map ((Cx.familyAt P i) ⋙ forget _) h

lemma assocUnit_ext (S : Site) (P : S.Objᵒᵖ ⥤ Cx) {A : CxSh S}
    {f g : Cx.NatX (S.assocCx P).presheaf A.presheaf}
    (h : f.comp (S.assocUnit P) = g.comp (S.assocUnit P)) :
    f = g := by
  obtain ⟨f,rfl⟩ := (show Function.Surjective (CxSh.Hom.presheaf (A := S.assocCx P) (B := A))
    from fun k => ⟨_,CxSh.Hom.presheaf_ofPresheaf k⟩) f
  obtain ⟨g,rfl⟩ := (show Function.Surjective (CxSh.Hom.presheaf (A := S.assocCx P) (B := A))
    from fun k => ⟨_,CxSh.Hom.presheaf_ofPresheaf k⟩) g
  rw [← S.liftHom_ofHom P f, ← S.liftHom_ofHom P g, h]

lemma assocUnit_comp (S : Site) (P : S.Objᵒᵖ ⥤ Cx)
    (r : Cx.NatX (S.assocCx P).presheaf P)
    (h : r.comp (S.assocUnit P) = .id _) :
    (S.assocUnit P).comp r = .id _ := by
  apply S.assocUnit_ext P
  change (S.assocUnit P).comp (r.comp _) = _
  rw [h]
  rfl

end Site

namespace CxSh

structure Tower (X : ℕ → CxSh S) where
  d (n : ℕ) : (X n).Hom (X (n+1))
  d_d (n : ℕ) : (d (n+1)).comp (d n) = 0

namespace Tower

variable {X : ℕ → CxSh S} (T : Tower X)

def stalk (p : S.pt) : Cx.Tower (fun n => (X n).stalk p) where
  d n := (T.d n).app p
  d_d n := congrArg (fun f => f.app p) (T.d_d n)

def sec (U : Sh S) : Cx.Tower (fun n => (X n).sectionCx U) where
  d n := (T.d n).onSection U
  d_d n := congrArg (fun f => f.onSection U) (T.d_d n)

def eval (U : Sh S) (p : S.pt) (x : U p) : (T.sec U).Hom (T.stalk p) where
  app n := (X n).sectionEval U p x
  comm _ := rfl

def res {U : Sh S} {V : Sh S} (v : V.Hom U) : (T.sec U).Hom (T.sec V) where
  app n := (X n).res v
  comm _ := rfl

variable {U : Sh S} {V : Sh S} {p : S.pt} {i : ℤ}

lemma eval_res (v : V.Hom U) (x : V p) :
    (T.eval V p x).comp (T.res v) = T.eval U p (v p x) := rfl

lemma eval_res_tot (v : V.Hom U) (x : V p) :
    (T.eval V p x).tot.comp (T.res v).tot = (T.eval U p (v p x)).tot := rfl

lemma eval_ext {s t : (T.sec U).tot.E i}
    (h : ∀ p x, (T.eval U p x).tot.f i s = (T.eval U p x).tot.f i t) : s = t :=
  Cx.Tower.tot_ext fun n => section_ext fun p x =>
    congrArg (Cx.Tower.eval n) (h p x)

lemma charts_ext {s t : (T.sec U).tot.E i}
    (h : ∀ W (w : (S.yon W).Hom U), (T.res w).tot.f i s = (T.res w).tot.f i t) : s = t :=
  Cx.Tower.tot_ext fun n => section_ext_charts fun W w =>
    congrArg (Cx.Tower.eval n) (h W w)

def pre : S.Objᵒᵖ ⥤ Cx where
  obj W := (T.sec (S.yon W.unop)).tot
  map j := (T.res (S.yonMap j.unop)).tot
  map_id W := by
    change (T.res (S.yonMap (𝟙 _))).tot = _
    rw [S.yonMap_id]
    rfl
  map_comp j k := by
    change (T.res (S.yonMap (k.unop ≫ j.unop))).tot = _
    rw [S.yonMap_comp]
    rfl

def tot : CxSh S := S.assocCx T.pre

variable {W : S.Obj}

def germ (x : S.ptOver W p) :
    (OAI.NumberTheory.Transcendence.Cx.Hom ((T.sec (S.yon W)).tot) (T.tot.stalk p)) :=
  S.cxGerm T.pre x

lemma germ_surj (z : (T.tot.stalk p).E i) :
    ∃ (W : S.Obj) (x : S.ptOver W p) (s : (T.sec (S.yon W)).tot.E i), (T.germ x).f i s = z :=
  S.cxGerm_surj T.pre i z

def proj (p : S.pt) : (OAI.NumberTheory.Transcendence.Cx.Hom (T.tot.stalk p) ((T.stalk p).tot)) :=
  S.germCxLift T.pre (fun W x => (T.eval (S.yon W) p x).tot) (fun _ _ _ _ _ _ => rfl)

lemma proj_germ (x : S.ptOver W p) :
    (T.proj p).comp (T.germ x) = (T.eval (S.yon W) p x).tot := rfl

lemma proj_germ_f (x : S.ptOver W p) (i s) :
    (T.proj p).f i ((T.germ x).f i s) = (T.eval (S.yon W) p x).tot.f i s := rfl

/-- Entry projection. -/
def component (i : ℤ) (n : ℕ) :
    (T.tot.term i).Hom ((X n).term (Cx.Tower.vdeg i n)) where
  app p := (Cx.Tower.eval n).comp ((T.proj p).f i)
  map := S.assocCx_map T.pre i fun W s =>
    ((X n).map_sectionEval (U := S.yon W) (Cx.Tower.eval n s)).good

def unpackVal (U : Sh S) (s : (T.tot.sectionCx U).E i) : (T.sec U).tot.E i :=
  Cx.Tower.pack _ fun n => (X n).mkSection _ ((T.component i n).map.comp (T.tot.map_sectionEval s))

lemma eval_unpackVal (x : U p) (s : (T.tot.sectionCx U).E i) :
    (T.eval U p x).tot.f i (T.unpackVal U s) =
      (T.proj p).f i ((T.tot.sectionEval U p x).f i s) := rfl

def unpack (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom (T.tot.sectionCx U) ((T.sec U).tot)) where
  f i := {
    toFun := T.unpackVal U
    map_zero' := T.eval_ext fun p x => by rw [eval_unpackVal, map_zero, map_zero, map_zero]
    map_add' := fun s t => T.eval_ext fun p x => by
      rw [map_add, eval_unpackVal, eval_unpackVal, eval_unpackVal, map_add, map_add] }
  comm h s := T.eval_ext fun p x => by
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← Cx.Hom.comm, eval_unpackVal, eval_unpackVal, Cx.Hom.comm]; rfl

lemma eval_unpack (x : U p) :
    (T.eval U p x).tot.comp (T.unpack U) =
      (T.proj p).comp (T.tot.sectionEval U p x) := rfl

lemma eval_unpack_f (x : U p) (i s) :
    (T.eval U p x).tot.f i ((T.unpack U).f i s) =
      (T.proj p).f i ((T.tot.sectionEval U p x).f i s) := rfl

lemma unpack_res (v : V.Hom U) :
    (T.unpack V).comp (T.tot.res v) = (T.res v).tot.comp (T.unpack U) := rfl

def unpackPre : Cx.NatX T.tot.presheaf T.pre where
  app W := T.unpack (S.yon W.unop)
  naturality _ := rfl

lemma unpack_unit :
    T.unpackPre.comp (S.assocUnit T.pre) = .id _ := rfl

lemma unit_unpack :
    (S.assocUnit T.pre).comp T.unpackPre = .id _ :=
  S.assocUnit_comp T.pre T.unpackPre T.unpack_unit

lemma unpack_injective_chart (W : S.Obj) (i : ℤ) :
    Function.Injective ((T.unpack (S.yon W)).f i) :=
  Function.LeftInverse.injective
    (g := ((S.assocUnit T.pre).app (op W)).f i)
    (fun s => congrArg (fun k => (k.app (op W)).f i s) T.unit_unpack)

lemma unpack_injective (U : Sh S) (i : ℤ) :
    Function.Injective ((T.unpack U).f i) :=
  fun _ _ e => section_ext_charts fun W w =>
    T.unpack_injective_chart W i (congrArg ((T.res w).tot.f i) e)

lemma unpack_surjective (U : Sh S) (i : ℤ) :
    Function.Surjective ((T.unpack U).f i) := by
  intro s
  let z : ∀ W, (S.yon W).Hom U → (T.tot.chartCx W).E i :=
    fun W w => ((S.assocUnit T.pre).app (op W)).f i ((T.res w).tot.f i s)
  have h : ∀ ⦃V W⦄ (j : W ⟶ V) w, (T.tot.chartRes j).f i (z V w) = z W (w.comp (S.yonMap j)) :=
    fun _ _ j w => (S.assocUnit T.pre).naturality_apply j.op ((T.res w).tot.f i s)
  exact ⟨T.tot.ofCharts z h, T.charts_ext fun W w =>
    congrArg ((T.unpack (S.yon W)).f i) (T.tot.res_ofCharts z h W w)⟩

lemma unpack_bijective (U : Sh S) (i : ℤ) :
    Function.Bijective ((T.unpack U).f i) :=
  ⟨T.unpack_injective U i, T.unpack_surjective U i⟩

def pack (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom ((T.sec U).tot) (T.tot.sectionCx U)) :=
  (T.unpack U).inverse (T.unpack_bijective U)

@[simp] lemma unpack_pack (s : (T.sec U).tot.E i) :
    (T.unpack U).f i ((T.pack U).f i s) = s :=
  Cx.Hom.f_inverse_apply ..

@[simp] lemma pack_unpack (s : (T.tot.sectionCx U).E i) :
    (T.pack U).f i ((T.unpack U).f i s) = s :=
  Cx.Hom.inverse_f_apply ..

def iso (U : Sh S) : T.tot.sectionCx U ≅ (T.sec U).tot where
  hom := T.unpack U
  inv := T.pack U
  hom_inv_id := Cx.Hom.ext fun _ => T.pack_unpack
  inv_hom_id := Cx.Hom.ext fun _ => T.unpack_pack

lemma section_ext_proj {s t : (T.tot.sectionCx U).E i}
    (h : ∀ p x, (T.proj p).f i ((T.tot.sectionEval U p x).f i s) =
      (T.proj p).f i ((T.tot.sectionEval U p x).f i t)) : s = t :=
  T.unpack_injective U i (T.eval_ext h)

lemma sheets_ext_proj {A : S.pt → Type*} {a : Sheets A}
    {s t : a.Hom (T.tot.sheets i)}
    (h : ∀ p x, (T.proj p).f i (s p x) = (T.proj p).f i (t p x)) :
    s = t :=
  T.section_ext_proj (U := ⟨_,a⟩) h

lemma hom_ext_apply {A : CxSh S} {f g : A.Hom T.tot}
    (h : ∀ p i x, (T.proj p).f i ((f.app p).f i x) = (T.proj p).f i ((g.app p).f i x)) :
    f = g :=
  Hom.onSection_ext fun _ => Cx.Hom.ext fun _ _ => T.section_ext_proj fun _ _ => h ..

lemma hom_ext {A : CxSh S} {f g : A.Hom T.tot}
    (h : ∀ p, (T.proj p).comp (f.app p) = (T.proj p).comp (g.app p)) : f = g :=
  T.hom_ext_apply fun p _ x => Cx.Hom.congr_f (h p) x

lemma arrow_ext {R : Site} {A : CxSh R} {f g : A.Arrow T.tot}
    (e : f.base = g.base)
    (h : ∀ p, HEq ((T.proj p).comp (f.app p)) ((T.proj p).comp (g.app p))) :
    f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  change b = b' at e
  subst b'
  exact congrArg (Arrow.ofHom b)
    (show (⟨f,hf⟩ : (b.pullCx A).Hom T.tot) = ⟨g,hg⟩ from
      T.hom_ext fun p => eq_of_heq (h p))

/-! ### Scalar actions -/

class IsLinear (T : Tower X) (K : Type*) [Ring K] [∀ n, (X n).Scalar K] : Prop where
  linear (n : ℕ) : (T.d n).Linear K

section
variable [∀ n, (X n).Scalar K] [T.IsLinear K]

lemma linear_d (n : ℕ) : (T.d n).Linear K := IsLinear.linear n

instance (p : S.pt) : (T.stalk p).IsLinear K where
  linear n := T.linear_d n p

instance (U : Sh S) : (T.sec U).IsLinear K where
  linear n := (T.linear_d n).onSection U

omit [T.IsLinear K] in
lemma linear_eval (x : U p) : (T.eval U p x).Linear K :=
  fun n => (X n).sectionEval_linear U p x

omit [T.IsLinear K] in
lemma linear_res (v : V.Hom U) : (T.res v).Linear K :=
  fun n => (X n).res_linear v

instance : Cx.ScalarF K T.pre where
  scalar W := (inferInstance : (T.sec (S.yon W.unop)).tot.Scalar K)
  linear j := (T.linear_res (S.yonMap j.unop)).tot

instance scalarTot : T.tot.Scalar K := S.assocCxScalar T.pre

lemma linear_germ (x : S.ptOver W p) : (T.germ x).Linear K :=
  fun _ _ _ => rfl

lemma linear_proj (p : S.pt) : (T.proj p).Linear K := by
  intro i r z
  obtain ⟨W,x,s,rfl⟩ := T.germ_surj z
  exact (T.linear_eval (U := S.yon W) x).tot i r s

lemma linear_component (i : ℤ) (n : ℕ) : (T.component i n).Linear K :=
  fun p r x => congrArg (Cx.Tower.eval n) (T.linear_proj p i r x)

lemma linear_unpack (U : Sh S) : (T.unpack U).Linear K :=
  fun i r _ => T.eval_ext fun p _ => T.linear_proj p i r _

lemma linear_pack (U : Sh S) : (T.pack U).Linear K :=
  (T.linear_unpack U).inverse _

end

local instance fieldbpi190p0 : OAI.piProjectionType (@CxSh.scalarInt) := @CxSh.scalarInt in
lemma linear_int : T.IsLinear ℤ where
  linear _ := Hom.linear_int _

/-! ### Lifting on stalks -/

lemma good_ext_proj {s t : S.Fam (fun p => (T.tot.stalk p).E i) W}
    (hs : (T.tot.sheets i).Good s) (ht : (T.tot.sheets i).Good t)
    (h : ∀ p x, (T.proj p).f i (s p x) = (T.proj p).f i (t p x)) :
    ∀ p x, s p x = t p x :=
  fun p x => congrArg (fun z => z p x)
    (T.sheets_ext_proj (s := ⟨_,hs.map⟩) (t := ⟨_,ht.map⟩) h)

section
variable {A : S.pt → Type*} (a : Sheets A)
variable (z : ∀ p, A p → (T.stalk p).tot.E i)
variable (h : ∀ n, a.Map ((X n).sheets (Cx.Tower.vdeg i n))
  (fun p x => Cx.Tower.eval n (z p x)))

def liftSheets : a.Hom (T.tot.sheets i) :=
  (T.pack ⟨_,a⟩).f i (Cx.Tower.pack _ fun n => (X n).mkSection _ (h n))

lemma proj_liftSheets (x : A p) :
    (T.proj p).f i (T.liftSheets a z h p x) = z p x :=
  congrArg ((T.eval ⟨_,a⟩ p x).tot.f i)
    (T.unpack_pack (Cx.Tower.pack _ fun n => (X n).mkSection _ (h n)))

end

section
variable {A : CxSh S}
variable (z : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (A.stalk p) ((T.stalk p).tot)))
variable (h : ∀ i n, (A.sheets i).Map ((X n).sheets (Cx.Tower.vdeg i n))
  (fun p x => Cx.Tower.eval n ((z p).f i x)))

def liftSec (i : ℤ) : (A.sheets i).Hom (T.tot.sheets i) :=
  T.liftSheets _ _ (h i)

lemma proj_liftSec (x : (A.stalk p).E i) :
    (T.proj p).f i (T.liftSec z h i p x) = (z p).f i x :=
  T.proj_liftSheets _ _ (h i) x

lemma liftSec_zero : T.liftSec z h i p 0 = 0 := by
  obtain ⟨W,⟨x⟩⟩ := S.inhabited p
  refine T.good_ext_proj
    ((T.liftSec z h i).map ((A.sheets i).good_zero W))
    (Sheets.good_zero _ W) ?_ p x
  intro q y
  change (T.proj q).f i (T.liftSec z h i q 0) = (T.proj q).f i 0
  rw [proj_liftSec, map_zero, map_zero]

lemma liftSec_add (x y : (A.stalk p).E i) :
    T.liftSec z h i p (x+y) = T.liftSec z h i p x + T.liftSec z h i p y := by
  obtain ⟨W,w,s,t,rfl,rfl⟩ := A.chartEval_surj₂ A i i x y
  have gs := (A.map_sectionEval s).good
  have gt := (A.map_sectionEval t).good
  refine T.good_ext_proj
    ((T.liftSec z h i).map (gs.add gt))
    (((T.liftSec z h i).map gs).add ((T.liftSec z h i).map gt)) ?_ p w
  intro q v
  simp only [Pi.add_apply, proj_liftSec, map_add]
  exact map_add _ _ _

lemma liftSec_d {j : ℤ} (e : i+1=j) (x : (A.stalk p).E i) :
    (T.tot.stalk p).d e (T.liftSec z h i p x) =
      T.liftSec z h j p ((A.stalk p).d e x) := by
  obtain ⟨W,w,s,rfl⟩ := A.chartEval_surj i x
  have gs := (A.map_sectionEval s).good
  refine T.good_ext_proj (T.tot.d_map e ((T.liftSec z h i).map gs))
    ((T.liftSec z h j).map (A.d_map e gs)) ?_ p w
  intro q v
  rw [← Cx.Hom.comm, proj_liftSec, proj_liftSec, Cx.Hom.comm]

/-- Map into the total from maps on stalks to totals on stalks; compatibility
with the sheet structure can be checked componentwise. -/
def liftHom : A.Hom T.tot where
  app p := {
    f i := {
      toFun := T.liftSec z h i p
      map_zero' := T.liftSec_zero z h
      map_add' := T.liftSec_add z h }
    comm := T.liftSec_d z h }
  map i := (T.liftSec z h i).map

lemma proj_liftHom (p : S.pt) :
    (T.proj p).comp ((T.liftHom z h).app p) = z p :=
  Cx.Hom.ext fun _ => T.proj_liftSec z h

end

variable {L : Type*} [Ring L] [∀ n, (X n).Scalar L] [T.IsLinear L]

lemma semilinear_of_proj {A : CxSh S} [A.Scalar K]
    {f : A.Hom T.tot} {σ : K →+* L}
    (h : ∀ p, ((T.proj p).comp (f.app p)).Semilinear σ) :
    f.Semilinear σ := by
  intro p i r x
  obtain ⟨W,w,s,rfl⟩ := A.chartEval_surj i x
  have gs := (A.map_sectionEval s).good
  refine T.good_ext_proj (f.map i (gs.scalar r))
    ((f.map i gs).scalar (σ r)) ?_ p w
  intro q v
  change _ = (T.proj q).f i (σ r • (f.app q).f i ((A.chartEval v).f i s))
  rw [T.linear_proj (K := L)]
  exact h q i r _

lemma semilinear_arrow_of_proj {R : Site} {A : CxSh R} [A.Scalar K]
    {f : A.Arrow T.tot} {σ : K →+* L}
    (h : ∀ p, ((T.proj p).comp (f.app p)).Semilinear σ) :
    f.Semilinear σ :=
  T.semilinear_of_proj (f := f.hom) h

end Tower
end CxSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.TowerMap
section

/-!
# Maps on product totalization

`CxSh.Tower.Arrow`: map of towers over a change of site.
`CxSh.Tower.Hom`: ordinary map of towers.
Both have functorial `tot`, compatible with stalk/section towers,
and with the projection π to column 0 and the augmentation aug.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

lemma Arrow.congr_heq_app {S : Site} {R : Site} {A : CxSh S} {B : CxSh R}
    {f g : A.Arrow B} (h : f = g) (p : R.pt) : HEq (f.app p) (g.app p) := by rw [h]

namespace Hom

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S}

@[simp] lemma comp_zero (g : B.Hom C) : g.comp (0 : A.Hom B) = 0 :=
  ext fun p => Cx.Hom.ext fun i _ => map_zero ((g.app p).f i)

@[simp] lemma zero_comp (f : A.Hom B) : (0 : B.Hom C).comp f = 0 := rfl

lemma comp_add (g : B.Hom C) (f f' : A.Hom B) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext fun p => Cx.Hom.ext fun i _ => map_add ((g.app p).f i) _ _

lemma add_comp (g g' : B.Hom C) (f : A.Hom B) :
    (g + g').comp f = g.comp f + g'.comp f := rfl

def compAdd : B.Hom C →+ A.Hom B →+ A.Hom C where
  toFun g := ⟨⟨g.comp, comp_zero g⟩, comp_add g⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def appAdd (p : S.pt) : A.Hom B →+ ((OAI.NumberTheory.Transcendence.Cx.Hom (A.stalk p) (B.stalk p))) where
  toFun f := f.app p
  map_zero' := rfl
  map_add' _ _ := rfl

def onSectionAdd (U : Sh S) : A.Hom B →+ ((OAI.NumberTheory.Transcendence.Cx.Hom (A.sectionCx U) (B.sectionCx U))) where
  toFun f := f.onSection U
  map_zero' := rfl
  map_add' _ _ := rfl

end Hom
namespace Tower

open CategoryTheory

variable {S : Site} {R : Site} {Q : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable {X : ℕ → CxSh S} {T : Tower X}

section
variable {Y : ℕ → CxSh R} {Z : ℕ → CxSh Q} {U : Tower Y} {V : Tower Z}

structure Arrow (T : Tower X) (U : Tower Y) where
  base : Geom R S
  stalk (p : R.pt) : (T.stalk (base p)).Hom (U.stalk p)
  map (n : ℕ) (i : ℤ) :
    (base.pullSheets ((X n).sheets i)).Map ((Y n).sheets i)
      (fun p => ((stalk p).app n).f i)

namespace Arrow

def app (f : Arrow T U) (n : ℕ) : (X n).Arrow (Y n) where
  base := f.base
  app p := (f.stalk p).app n
  map := f.map n

lemma comm (f : Arrow T U) (n : ℕ) :
    (U.d n).arrow.comp (f.app n) = (f.app (n+1)).comp (T.d n).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm)
    fun p => heq_of_eq ((f.stalk p).comm n)

lemma ext {f g : Arrow T U} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  obtain rfl : b = b' := congrArg CxSh.Arrow.base (h 0)
  obtain rfl : f = g := funext fun p => Cx.Tower.Hom.ext fun n =>
    eq_of_heq (CxSh.Arrow.congr_heq_app (h n) p)
  rfl

def id (T : Tower X) : Arrow T T where
  base := .id _
  stalk _ := .id _
  map n := (CxSh.Arrow.id (X n)).map

def comp (g : Arrow U V) (f : Arrow T U) : Arrow T V where
  base := f.base.comp g.base
  stalk p := (g.stalk p).comp (f.stalk _)
  map n := ((g.app n).comp (f.app n)).map

lemma app_id (n : ℕ) : (id T).app n = .id _ := rfl

lemma app_comp (g : Arrow U V) (f : Arrow T U) (n : ℕ) :
    (g.comp f).app n = (g.app n).comp (f.app n) := rfl

lemma id_comp (f : Arrow T U) : (id U).comp f = f := ext fun n => by
  simp [app_comp, app_id]
lemma comp_id (f : Arrow T U) : f.comp (id T) = f := ext fun n => by
  simp [app_comp, app_id]

def sec (f : Arrow T U) {A : Sh S} {B : Sh R} (k : Sh.Piece f.base A B) :
    (T.sec A).Hom (U.sec B) where
  app n := (f.app n).onSection k
  comm n := Cx.Hom.ext fun _ _ => section_ext fun p _ =>
    Cx.Hom.congr_f ((f.stalk p).comm n) _

lemma eval_sec (f : Arrow T U) {A : Sh S} {B : Sh R} (k : Sh.Piece f.base A B)
    (p : R.pt) (x : B p) :
    (U.eval B p x).comp (f.sec k) =
      (f.stalk p).comp (T.eval A _ (k.app p x)) := rfl

def tot (f : Arrow T U) : T.tot.Arrow U.tot :=
  .ofHom f.base (U.liftHom
    (fun p => (f.stalk p).tot.comp (T.proj (f.base p)))
    (fun i n => (f.map n _).comp (f.base.pull_map (T.component i n).map)))

lemma tot_base (f : Arrow T U) : f.tot.base = f.base := rfl

lemma proj_tot (f : Arrow T U) (p : R.pt) :
    (U.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (T.proj (f.base p)) :=
  U.proj_liftHom ..

lemma unpack_tot (f : Arrow T U) {A : Sh S} {B : Sh R} (k : Sh.Piece f.base A B) :
    (U.unpack B).comp (f.tot.onSection k) = (f.sec k).tot.comp (T.unpack A) :=
  Cx.Hom.ext fun i s => U.eval_ext fun p x =>
    Cx.Hom.congr_f (f.proj_tot p)
      ((T.tot.sectionEval A _ (k.app p x)).f i s)

lemma tot_id : (id T).tot = .id _ :=
  T.arrow_ext rfl fun p => heq_of_eq ((id T).proj_tot p)

lemma tot_comp (g : Arrow U V) (f : Arrow T U) :
    (g.comp f).tot = g.tot.comp f.tot := by
  refine V.arrow_ext rfl fun p => heq_of_eq ?_
  erw [CxSh.Arrow.comp_app, ← Cx.Hom.comp_assoc, proj_tot, proj_tot,
    Cx.Hom.comp_assoc, proj_tot]
  rfl

lemma semilinear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar L] [U.IsLinear L] {σ : K →+* L}
    (f : Arrow T U) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  U.semilinear_arrow_of_proj fun p => by
    rw [proj_tot]
    have hp : (f.stalk p).Semilinear σ := fun n => h n p
    exact hp.tot.comp (T.linear_proj _).semi

lemma linear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar K] [U.IsLinear K]
    (f : Arrow T U) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.semilinear_tot (fun n => (h n).semi)

end Arrow
end

section
variable {Y : ℕ → CxSh S} {Z : ℕ → CxSh S} {U : Tower Y} {V : Tower Z}

structure Hom (T : Tower X) (U : Tower Y) where
  app (n : ℕ) : (X n).Hom (Y n)
  comm (n : ℕ) : (U.d n).comp (app n) = (app (n+1)).comp (T.d n)

namespace Hom

lemma ext {f g : Hom T U} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  obtain rfl : f = g := funext h
  rfl

def stalk (f : Hom T U) (p : S.pt) : (T.stalk p).Hom (U.stalk p) where
  app n := (f.app n).app p
  comm n := congrArg (fun g => g.app p) (f.comm n)

def arrow (f : Hom T U) : Arrow T U where
  base := .id _
  stalk := f.stalk
  map n := (f.app n).arrow.map

lemma app_arrow (f : Hom T U) (n : ℕ) : f.arrow.app n = (f.app n).arrow := rfl

def sec (f : Hom T U) (A : Sh S) : (T.sec A).Hom (U.sec A) where
  app n := (f.app n).onSection A
  comm n := congrArg (fun g => g.onSection A) (f.comm n)

def tot (f : Hom T U) : T.tot.Hom U.tot :=
  f.arrow.tot.vertical rfl

lemma arrow_tot (f : Hom T U) : f.tot.arrow = f.arrow.tot := rfl

lemma proj_tot (f : Hom T U) (p : S.pt) :
    (U.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (T.proj p) :=
  f.arrow.proj_tot p

lemma proj_tot_f (f : Hom T U) (p : S.pt) (i x) :
    (U.proj p).f i ((f.tot.app p).f i x) =
      (f.stalk p).tot.f i ((T.proj p).f i x) :=
  Cx.Hom.congr_f (f.proj_tot p) x

lemma unpack_tot (f : Hom T U) (A : Sh S) :
    (U.unpack A).comp (f.tot.onSection A) = (f.sec A).tot.comp (T.unpack A) :=
  f.arrow.unpack_tot (.id A)

def id (T : Tower X) : Hom T T where
  app _ := .id _
  comm _ := rfl

def comp (g : Hom U V) (f : Hom T U) : Hom T V where
  app n := (g.app n).comp (f.app n)
  comm n := by
    rw [← CxSh.Hom.comp_assoc, g.comm, CxSh.Hom.comp_assoc, f.comm]
    rfl

lemma arrow_id : (id T).arrow = .id _ := rfl

lemma arrow_comp (g : Hom U V) (f : Hom T U) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext fun _ => CxSh.Hom.comp_arrow _ _

lemma tot_id : (id T).tot = .id _ :=
  CxSh.Hom.arrow_injective Arrow.tot_id

lemma tot_comp (g : Hom U V) (f : Hom T U) :
    (g.comp f).tot = g.tot.comp f.tot := by
  apply CxSh.Hom.arrow_injective
  rw [arrow_tot, arrow_comp, Arrow.tot_comp, CxSh.Hom.comp_arrow]
  rfl

instance : Zero (Hom T U) where
  zero := ⟨fun _ => 0, by simp⟩

instance : Add (Hom T U) where
  add f g := ⟨fun i => f.app i + g.app i, fun i =>
    (map_add (CxSh.Hom.compAdd (A := X i) (U.d i)) _ _).trans (by
      change ((U.d i).comp (f.app i)) + ((U.d i).comp (g.app i)) = _
      rw [f.comm, g.comm]
      rfl)⟩

instance : Neg (Hom T U) where
  neg f := ⟨fun i => -f.app i, fun i =>
    (map_neg (CxSh.Hom.compAdd (A := X i) (U.d i)) _).trans (by
      change -((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

instance : Sub (Hom T U) where
  sub f g := ⟨fun i => f.app i - g.app i, fun i =>
    (map_sub (CxSh.Hom.compAdd (A := X i) (U.d i)) _ _).trans (by
      change ((U.d i).comp (f.app i)) - ((U.d i).comp (g.app i)) = _
      rw [f.comm, g.comm]
      rfl)⟩

instance : SMul ℕ (Hom T U) where
  smul z f := ⟨fun i => z • f.app i, fun i =>
    (map_nsmul (CxSh.Hom.compAdd (A := X i) (U.d i)) z _).trans (by
      change z • ((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

instance : SMul ℤ (Hom T U) where
  smul z f := ⟨fun i => z • f.app i, fun i =>
    (map_zsmul (CxSh.Hom.compAdd (A := X i) (U.d i)) z _).trans (by
      change z • ((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

lemma app_injective : Function.Injective (app : Hom T U → _) :=
  fun _ _ h => ext (congrFun h)

instance : AddCommGroup (Hom T U) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma app_zero (n : ℕ) : (0 : Hom T U).app n = 0 := rfl
lemma app_add (f g : Hom T U) (n : ℕ) : (f+g).app n = f.app n + g.app n := rfl

lemma tot_zero : (0 : Hom T U).tot = 0 := by
  refine U.hom_ext_apply fun p i x => ?_
  rw [proj_tot_f]
  exact (map_zero ((U.proj p).f i)).symm

lemma tot_add (f g : Hom T U) : (f + g).tot = f.tot + g.tot := by
  refine U.hom_ext_apply fun p i x => ?_
  rw [proj_tot_f]
  change _ = (U.proj p).f i ((f.tot.app p).f i x + (g.tot.app p).f i x)
  rw [map_add, proj_tot_f, proj_tot_f]
  rfl

def totAdd : Hom T U →+ T.tot.Hom U.tot where
  toFun := tot
  map_zero' := tot_zero
  map_add' := tot_add

lemma semilinear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar L] [U.IsLinear L] {σ : K →+* L}
    (f : Hom T U) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.arrow.semilinear_tot h

lemma linear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar K] [U.IsLinear K]
    (f : Hom T U) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.arrow.linear_tot h

end Hom
end

end Tower

lemma map_reindex {S : Site} (A : CxSh S) {i j : ℤ} (h : i=j) :
    (A.sheets i).Map (A.sheets j) (fun p => (A.stalk p).reindex h) := by
  subst j
  exact .id _

namespace Tower

variable {S : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable {X : ℕ → CxSh S} {Y : ℕ → CxSh R} (T : Tower X) {U : Tower Y}
open Cx.Tower (vdeg)
open scoped Cx.Tower

/-! ### Projection and augmentation -/

def π : T.tot.Hom (X 0) where
  app p := (T.stalk p).π.comp (T.proj p)
  map i := ((X 0).map_reindex (show vdeg i 0 = i by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))).comp (T.component i 0).map

lemma π_stalk (p : S.pt) : T.π.app p = (T.stalk p).π.comp (T.proj p) := rfl

lemma π_section (A : Sh S) :
    T.π.onSection A = (T.sec A).π.comp (T.unpack A) := by
  refine Cx.Hom.ext fun i s => section_ext fun p x => ?_
  exact Cx.Hom.congr_f (Cx.Tower.π_tot (T.eval A p x)) ((T.unpack A).f i s)

lemma linear_π [∀ n, (X n).Scalar K] [T.IsLinear K] :
    T.π.Linear K :=
  fun p => Cx.Tower.linear_π.comp (T.linear_proj p)

lemma Arrow.π_tot {T : Tower X} (f : Arrow T U) :
    U.π.arrow.comp f.tot = (f.app 0).comp T.π.arrow := by
  refine CxSh.Arrow.ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm)
    fun p => heq_of_eq ?_
  change ((U.stalk p).π.comp (U.proj p)).comp (f.tot.app p) =
    ((f.stalk p).app 0).comp ((T.stalk _).π.comp (T.proj _))
  erw [Cx.Hom.comp_assoc, f.proj_tot, ← Cx.Hom.comp_assoc, Cx.Tower.π_tot]
  rfl

lemma Hom.π_tot {T : Tower X} {Y : ℕ → CxSh S} {U : Tower Y} (f : Hom T U) :
    U.π.comp f.tot = (f.app 0).comp T.π := by
  apply CxSh.Hom.arrow_injective
  rw [CxSh.Hom.comp_arrow, CxSh.Hom.comp_arrow]
  exact f.arrow.π_tot

section
variable {A : CxSh S}
variable (a : A.Hom (X 0)) (w : (T.d 0).comp a = 0)

include w in
lemma stalk_aug_cond (p : S.pt) :
    ((T.stalk p).d 0).comp (a.app p) = 0 :=
  congrArg (fun f => f.app p) w

include w in
lemma sec_aug_cond (V : Sh S) :
    ((T.sec V).d 0).comp (a.onSection V) = 0 :=
  congrArg (fun f => f.onSection V) w

def aug : A.Hom T.tot :=
  T.liftHom (fun p => (T.stalk p).aug (a.app p) (T.stalk_aug_cond a w p))
    (by
      intro i n
      by_cases hn : n = 0
      · subst n
        simp only [Cx.Tower.aug_f_apply, Cx.Tower.eval_entry]
        exact ((X 0).map_reindex _).comp (a.map i)
      · simp only [Cx.Tower.aug_f_apply, Cx.Tower.eval_entry_ne hn]
        exact fun _ _ _ => Sheets.good_zero _ _)

lemma proj_aug (p : S.pt) :
    (T.proj p).comp ((T.aug a w).app p) =
      (T.stalk p).aug (a.app p) (T.stalk_aug_cond a w p) :=
  T.proj_liftHom ..

lemma unpack_aug (V : Sh S) :
    (T.unpack V).comp ((T.aug a w).onSection V) =
      (T.sec V).aug (a.onSection V) (T.sec_aug_cond a w V) := by
  refine Cx.Hom.ext fun i s => T.eval_ext fun p x => ?_
  change ((T.proj p).comp ((T.aug a w).app p)).f i ((A.sectionEval V p x).f i s) = _
  rw [T.proj_aug]
  exact Cx.Hom.congr_f (Cx.Tower.map_aug _ (T.sec_aug_cond a w V)
    _ (T.stalk_aug_cond a w p) (T.eval V p x) (A.sectionEval V p x) rfl) s

lemma π_aug : T.π.comp (T.aug a w) = a := by
  refine CxSh.Hom.ext fun p => ?_
  rw [CxSh.Hom.comp_app, π_stalk, Cx.Hom.comp_assoc, proj_aug, Cx.Tower.π_aug]

lemma semilinear_aug [A.Scalar K] [∀ n, (X n).Scalar L] [T.IsLinear L]
    {σ : K →+* L} (ha : a.Semilinear σ) :
    (T.aug a w).Semilinear σ :=
  T.semilinear_of_proj fun p => by
    rw [T.proj_aug]
    exact Cx.Tower.semilinear_aug _ _ (ha p)

lemma linear_aug [A.Scalar K] [∀ n, (X n).Scalar K] [T.IsLinear K]
    (ha : a.Linear K) :
    (T.aug a w).Linear K := T.semilinear_aug a w ha.semi

lemma Hom.map_aug {B : CxSh S} {Y : ℕ → CxSh S} {U : Tower Y}
    (b : B.Hom (Y 0)) (w' : (U.d 0).comp b = 0)
    (f : Hom T U) (g : A.Hom B) (h : b.comp g = (f.app 0).comp a) :
    (U.aug b w').comp g = f.tot.comp (T.aug a w) := by
  refine U.hom_ext fun p => ?_
  rw [CxSh.Hom.comp_app, CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, proj_aug,
    ← Cx.Hom.comp_assoc, f.proj_tot, Cx.Hom.comp_assoc, proj_aug]
  exact Cx.Tower.map_aug _ _ _ _ _ _ (congrArg (fun k => k.app p) h)

lemma Arrow.map_aug {B : CxSh R} (b : B.Hom (Y 0)) (w' : (U.d 0).comp b = 0)
    (f : Arrow T U) (g : A.Arrow B)
    (h : b.arrow.comp g = (f.app 0).comp a.arrow) :
    (U.aug b w').arrow.comp g = f.tot.comp (T.aug a w).arrow := by
  rcases g with ⟨c,g,hg⟩
  have e := congrArg CxSh.Arrow.base h
  change c.comp (.id _) = (Geom.id _).comp f.base at e
  rw [Geom.comp_id, Geom.id_comp] at e
  subst c
  refine U.arrow_ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm) fun p => heq_of_eq ?_
  change (U.proj p).comp (((U.aug b w').app p).comp (g p)) =
    (U.proj p).comp ((f.tot.app p).comp ((T.aug a w).app (f.base p)))
  erw [← Cx.Hom.comp_assoc, proj_aug, ← Cx.Hom.comp_assoc,
    f.proj_tot, Cx.Hom.comp_assoc, proj_aug]
  have ep : (b.app p).comp (g p) =
      ((f.stalk p).app 0).comp (a.app (f.base p)) :=
    eq_of_heq (CxSh.Arrow.congr_heq_app h p)
  exact Cx.Tower.map_aug _ _ _ _ _ _ ep

end
end Tower
end OAI.NumberTheory.Transcendence.CxSh

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.Semi
section

/-!
# Semicosimplicial complexes of sheaves

Indexing convention as `Cx.Semi`. For `F : CxSh.Semi X`:
* `F.tot` for the alternating tower `F.tower`;
* `F.tower.stalk p` definitionally `(F.stalk p).tower`;
* `F.unpack U` bijective from sections to `(F.sec U).tot`.
Arrow and Hom compatibility with all of these.

The tower underlying sections is only propositionally equal, since
alternating sums through `onSection` are only propositionally equal.
Prefer sticking to `F.sec U` rather than crossing back and forth
(kernel checking may be expensive even where defeq).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

structure Semi (X : ℕ → CxSh S) where
  face {n} (i : Fin (n+2)) : (X n).Hom (X (n+1))
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j)

namespace Semi

open Cx.Semi (alt)
variable {X : ℕ → CxSh S} (F : Semi X)

def stalk (p : S.pt) : Cx.Semi (fun n => (X n).stalk p) where
  face i := (F.face i).app p
  face_face h := congrArg (fun f => f.app p) (F.face_face h)

def sec (U : Sh S) : Cx.Semi (fun n => (X n).sectionCx U) where
  face i := (F.face i).onSection U
  face_face h := congrArg (fun f => f.onSection U) (F.face_face h)

def eval (U : Sh S) (p : S.pt) (x : U p) : (F.sec U).Hom (F.stalk p) where
  app n := (X n).sectionEval U p x
  comm _ := rfl

def res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (F.sec U).Hom (F.sec V) where
  app n := (X n).res k
  comm _ := rfl

lemma alt_app (p : S.pt) (n : ℕ) :
    (alt F.face).app p = (F.stalk p).tower.d n :=
  Cx.Semi.map_alt (Hom.appAdd p) F.face

def tower : Tower X where
  d n := {
    app p := (F.stalk p).tower.d n
    map i := by
      simp only [← F.alt_app]
      exact (alt F.face).map i }
  d_d n := Hom.ext fun p => (F.stalk p).tower.d_d n

lemma tower_d (n : ℕ) : F.tower.d n = alt F.face :=
  Hom.ext fun p => (F.alt_app p n).symm

lemma tower_stalk (p : S.pt) : F.tower.stalk p = (F.stalk p).tower := rfl

lemma tower_sec (U : Sh S) : F.tower.sec U = (F.sec U).tower := by
  have ext {Y : ℕ → Cx} (G H : Cx.Tower Y) (h : G.d = H.d) : G = H := by
    cases G; cases H; congr
  refine ext _ _ (funext fun n => ?_)
  change (F.tower.d n).onSection U = _
  rw [tower_d]
  exact Cx.Semi.map_alt (Hom.onSectionAdd U) F.face

abbrev tot := F.tower.tot

abbrev proj (p : S.pt) : (OAI.NumberTheory.Transcendence.Cx.Hom (F.tot.stalk p) ((F.stalk p).tot)) := F.tower.proj p

abbrev π : F.tot.Hom (X 0) := F.tower.π

def unpack (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom (F.tot.sectionCx U) ((F.sec U).tot)) where
  f i := (F.tower.unpack U).f i
  comm h x := by
    unfold Cx.Semi.tot
    rw [← F.tower_sec U]
    exact (F.tower.unpack U).comm h x

lemma unpack_bijective (U : Sh S) (i : ℤ) : Function.Bijective ((F.unpack U).f i) :=
  F.tower.unpack_bijective U i

lemma eval_unpack (U : Sh S) (p : S.pt) (x : U p) :
    (F.eval U p x).tot.comp (F.unpack U) =
      (F.proj p).comp (F.tot.sectionEval U p x) := rfl

lemma unpack_res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (F.unpack V).comp (F.tot.res k) = (F.res k).tot.comp (F.unpack U) := rfl

lemma π_section (U : Sh S) :
    F.π.onSection U = (F.sec U).tower.π.comp (F.unpack U) :=
  Cx.Hom.ext fun _ s => section_ext fun p x =>
    Cx.Hom.congr_f (Cx.Tower.π_tot (F.eval U p x).tower) ((F.unpack U).f _ s)

def pack (U : Sh S) : (OAI.NumberTheory.Transcendence.Cx.Hom ((F.sec U).tot) (F.tot.sectionCx U)) where
  f i := (F.tower.pack U).f i
  comm := by
    unfold Cx.Semi.tot
    rw [← F.tower_sec U]
    exact (F.tower.pack U).comm

section
variable {U : Sh S} {i : ℤ}

@[simp] lemma unpack_pack (s : (F.sec U).tot.E i) :
    (F.unpack U).f i ((F.pack U).f i s) = s :=
  F.tower.unpack_pack s

@[simp] lemma pack_unpack (s : (F.tot.sectionCx U).E i) :
    (F.pack U).f i ((F.unpack U).f i s) = s :=
  F.tower.pack_unpack s

end

class IsLinear (K : Type*) [Ring K] [∀ n, (X n).Scalar K] : Prop where
  linear {n} (i : Fin (n+2)) : (F.face i).Linear K

section
variable [∀ n, (X n).Scalar K] [F.IsLinear K]

lemma linear_face {n} (i : Fin (n+2)) : (F.face i).Linear K :=
  IsLinear.linear i

instance (p : S.pt) : (F.stalk p).IsLinear K where
  linear i := F.linear_face i p

instance (U : Sh S) : (F.sec U).IsLinear K where
  linear i := (F.linear_face i).onSection U

instance : F.tower.IsLinear K where
  linear n p := (F.stalk p).tower.linear_d n

lemma linear_unpack (U : Sh S) : (F.unpack U).Linear K :=
  fun _ _ _ => F.tower.linear_unpack (K := K) U ..

lemma linear_pack (U : Sh S) : (F.pack U).Linear K :=
  fun _ _ _ => F.tower.linear_pack (K := K) U ..

end

lemma eval_ext {U : Sh S} {i : ℤ} {s t : (F.sec U).tot.E i}
    (h : ∀ p x, (F.eval U p x).tot.f i s = (F.eval U p x).tot.f i t) :
    s = t :=
  Cx.Tower.tot_ext fun n => section_ext fun p x =>
    congrArg (Cx.Tower.eval n) (h p x)

/-! ### Maps -/

section
variable {Y : ℕ → CxSh T} {Z : ℕ → CxSh R}
variable {F} {G : Semi Y} {J : Semi Z}

structure Arrow (F : Semi X) (G : Semi Y) where
  base : Geom T S
  stalk (p : T.pt) : (F.stalk (base p)).Hom (G.stalk p)
  map (n : ℕ) (i : ℤ) :
    (base.pullSheets ((X n).sheets i)).Map ((Y n).sheets i)
      (fun p => ((stalk p).app n).f i)

namespace Arrow

def tower (f : Arrow F G) : F.tower.Arrow G.tower where
  base := f.base
  stalk p := (f.stalk p).tower
  map := f.map

def app (f : Arrow F G) (n : ℕ) : (X n).Arrow (Y n) where
  base := f.base
  app p := (f.stalk p).app n
  map := f.map n

lemma tower_app (f : Arrow F G) (n : ℕ) :
    f.tower.app n = f.app n := rfl

lemma comm (f : Arrow F G) {n} (i : Fin (n+2)) :
    (G.face i).arrow.comp (f.app n) = (f.app (n+1)).comp (F.face i).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm)
    fun p => heq_of_eq ((f.stalk p).comm i)

lemma ext {f g : Arrow F G} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  obtain rfl : b = b' := congrArg CxSh.Arrow.base (h 0)
  obtain rfl : f = g := funext fun p => Cx.Semi.Hom.ext fun n =>
    eq_of_heq (CxSh.Arrow.congr_heq_app (h n) p)
  rfl

def id (F : Semi X) : Arrow F F where
  base := .id _
  stalk _ := .id _
  map n := (CxSh.Arrow.id (X n)).map

def comp (g : Arrow G J) (f : Arrow F G) : Arrow F J where
  base := f.base.comp g.base
  stalk p := (g.stalk p).comp (f.stalk _)
  map n := ((g.app n).comp (f.app n)).map

lemma app_id (n : ℕ) : (id F).app n = .id _ := rfl

lemma app_comp (g : Arrow G J) (f : Arrow F G) (n : ℕ) :
    (g.comp f).app n = (g.app n).comp (f.app n) := rfl

lemma tower_id : (id F).tower = .id _ := rfl

lemma tower_comp (g : Arrow G J) (f : Arrow F G) :
    (g.comp f).tower = g.tower.comp f.tower := rfl

def tot (f : Arrow F G) : F.tot.Arrow G.tot := f.tower.tot

lemma tot_id : (id F).tot = .id _ := Tower.Arrow.tot_id

lemma tot_comp (g : Arrow G J) (f : Arrow F G) :
    (g.comp f).tot = g.tot.comp f.tot :=
  g.tower.tot_comp f.tower

lemma semilinear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar L] [G.IsLinear L] {σ : K →+* L}
    (f : Arrow F G) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.tower.semilinear_tot h

lemma linear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar K] [G.IsLinear K]
    (f : Arrow F G) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.tower.linear_tot h

lemma proj_tot (f : Arrow F G) (p : T.pt) :
    (G.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (F.proj (f.base p)) :=
  f.tower.proj_tot p

variable {U : Sh S} {V : Sh T}

def sec (f : Arrow F G) (k : Sh.Piece f.base U V) :
    (F.sec U).Hom (G.sec V) where
  app n := (f.app n).onSection k
  comm i := Cx.Hom.ext fun _ _ => section_ext fun p _ =>
    Cx.Hom.congr_f ((f.stalk p).comm i) _

lemma unpack_tot (f : Arrow F G) (k : Sh.Piece f.base U V) :
    (G.unpack V).comp (f.tot.onSection k) = (f.sec k).tot.comp (F.unpack U) :=
  Cx.Hom.ext fun i s => G.eval_ext fun p x =>
    Cx.Hom.congr_f (f.proj_tot p)
      ((F.tot.sectionEval U _ (k.app p x)).f i s)

end Arrow
end

section
variable {Y : ℕ → CxSh S} {Z : ℕ → CxSh S}
variable {F} {G : Semi Y} {J : Semi Z}

structure Hom (F : Semi X) (G : Semi Y) where
  app (n : ℕ) : (X n).Hom (Y n)
  comm {n} (i : Fin (n+2)) :
    (G.face i).comp (app n) = (app (n+1)).comp (F.face i)

namespace Hom

lemma ext {f g : Hom F G} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  obtain rfl : f = g := funext h
  rfl

def stalk (f : Hom F G) (p : S.pt) :
    (F.stalk p).Hom (G.stalk p) where
  app n := (f.app n).app p
  comm i := congrArg (fun g => g.app p) (f.comm i)

def arrow (f : Hom F G) : Arrow F G where
  base := .id _
  stalk := f.stalk
  map n := (f.app n).arrow.map

lemma app_arrow (f : Hom F G) (n : ℕ) :
    f.arrow.app n = (f.app n).arrow := rfl

def tower (f : Hom F G) : F.tower.Hom G.tower where
  app := f.app
  comm n := CxSh.Hom.ext fun p => (f.stalk p).tower.comm n

lemma arrow_tower (f : Hom F G) :
    f.tower.arrow = f.arrow.tower := rfl

def tot (f : Hom F G) : F.tot.Hom G.tot := f.tower.tot

lemma arrow_tot (f : Hom F G) : f.tot.arrow = f.arrow.tot := rfl

def sec (f : Hom F G) (U : Sh S) : (F.sec U).Hom (G.sec U) where
  app n := (f.app n).onSection U
  comm i := congrArg (fun g => g.onSection U) (f.comm i)

lemma proj_tot (f : Hom F G) (p : S.pt) :
    (G.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (F.proj p) :=
  f.tower.proj_tot p

lemma unpack_tot (f : Hom F G) (U : Sh S) :
    (G.unpack U).comp (f.tot.onSection U) = (f.sec U).tot.comp (F.unpack U) :=
  f.arrow.unpack_tot (.id U)

def id (F : Semi X) : Hom F F where
  app _ := .id _
  comm _ := rfl

def comp (g : Hom G J) (f : Hom F G) : Hom F J where
  app n := (g.app n).comp (f.app n)
  comm i := by
    rw [← CxSh.Hom.comp_assoc, g.comm, CxSh.Hom.comp_assoc, f.comm]
    rfl

lemma tot_id : (id F).tot = .id _ := Tower.Hom.tot_id

lemma tot_comp (g : Hom G J) (f : Hom F G) :
    (g.comp f).tot = g.tot.comp f.tot :=
  g.tower.tot_comp f.tower

instance : Zero (Hom F G) where
  zero := ⟨fun _ => 0, fun _ => by rw [CxSh.Hom.comp_zero, CxSh.Hom.zero_comp]⟩

instance : Add (Hom F G) where
  add f g := ⟨fun n => f.app n + g.app n, fun _ => by
    rw [CxSh.Hom.comp_add, CxSh.Hom.add_comp, f.comm, g.comm]⟩

lemma tot_zero : (0 : Hom F G).tot = 0 := Tower.Hom.tot_zero

lemma tot_add (f g : Hom F G) : (f + g).tot = f.tot + g.tot :=
  Tower.Hom.tot_add f.tower g.tower

lemma semilinear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar L] [G.IsLinear L] {σ : K →+* L}
    (f : Hom F G) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.tower.semilinear_tot h

lemma linear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar K] [G.IsLinear K]
    (f : Hom F G) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.tower.linear_tot h

end Hom
end

/-! ### Augmentations -/

variable {A : CxSh S}

def IsAug (a : A.Hom (X 0)) : Prop := (F.face 0).comp a = (F.face 1).comp a

lemma IsAug.stalk {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) (p : S.pt) :
    (F.stalk p).IsAug (a.app p) :=
  congrArg (fun f : A.Hom (X 1) => f.app p) h

lemma IsAug.sec {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) (U : Sh S) :
    (F.sec U).IsAug (a.onSection U) :=
  congrArg (fun f : A.Hom (X 1) => f.onSection U) h

lemma IsAug.w {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) : (F.tower.d 0).comp a = 0 :=
  CxSh.Hom.ext fun p => (h.stalk p).w

abbrev aug (a : A.Hom (X 0)) (ha : F.IsAug a) : A.Hom F.tot :=
  F.tower.aug a ha.w

variable {F} {a : A.Hom (X 0)}

lemma proj_aug (ha : F.IsAug a) (p : S.pt) :
    (F.proj p).comp ((F.aug a ha).app p) =
      (F.stalk p).aug (a.app p) (ha.stalk p) :=
  F.tower.proj_aug ..

lemma unpack_aug (ha : F.IsAug a) (U : Sh S) :
    (F.unpack U).comp ((F.aug a ha).onSection U) =
      (F.sec U).aug (a.onSection U) (ha.sec U) := by
  refine Cx.Hom.ext fun i s => F.eval_ext fun p x => ?_
  change ((F.proj p).comp ((F.aug a ha).app p)).f i ((A.sectionEval U p x).f i s) = _
  rw [proj_aug]
  exact Cx.Hom.congr_f (Cx.Semi.map_aug (F.eval U p x)
    (ha.sec U) (ha.stalk p) (A.sectionEval U p x) rfl) s

lemma linear_aug [A.Scalar K] [∀ n, (X n).Scalar K] [F.IsLinear K]
    (ha : F.IsAug a) (hl : a.Linear K) : (F.aug a ha).Linear K :=
  F.tower.linear_aug _ _ hl

lemma Arrow.map_aug {B : CxSh T} {Y : ℕ → CxSh T} {G : Semi Y}
    (f : Arrow F G) {b : B.Hom (Y 0)} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : A.Arrow B) (h : b.arrow.comp g = (f.app 0).comp a.arrow) :
    (G.aug b hb).arrow.comp g = f.tot.comp (F.aug a ha).arrow :=
  Tower.Arrow.map_aug _ _ _ _ _ f.tower _ h

lemma Hom.map_aug {B : CxSh S} {Y : ℕ → CxSh S} {G : Semi Y}
    (f : Hom F G) {b : B.Hom (Y 0)} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : A.Hom B) (h : b.comp g = (f.app 0).comp a) :
    (G.aug b hb).comp g = f.tot.comp (F.aug a ha) :=
  Tower.Hom.map_aug _ _ _ _ _ f.tower _ h

end Semi
end OAI.NumberTheory.Transcendence.CxSh

end
end
end
