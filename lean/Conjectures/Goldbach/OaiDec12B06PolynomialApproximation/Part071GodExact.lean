import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part016QisoLE
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part037PushCx
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part058Godement

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
section

/-!
# Tools for transferring exactness

* `Site.IsAddGerm`, `Site.IsCxGerm`: concrete filtered colimit
  condition for a stalk.
* `ExactTest` is a small convenience to treat various flavors of
  exactness uniformly. Transfer across products, equivs, stalks.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

inductive ExactTest
  | inj | surj | bij | trivial | exact

namespace ExactTest

variable {A : Type*} {B : Type*} {C : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Except in the `exact` case, the second argument `g` can be a dummy (e.g. identity). -/
abbrev Holds (t : ExactTest) (f : A →+ B) (g : B →+ C) : Prop :=
  match t with
  | .inj => Function.Injective f
  | .surj => Function.Surjective f
  | .bij => Function.Bijective f
  | .trivial => Subsingleton A
  | .exact => Function.Exact f g

lemma across (t : ExactTest) {A' : Type*} {B' : Type*} {C' : Type*}
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f : A →+ B} {g : B →+ C} {f' : A' →+ B'} {g' : B' →+ C'}
    (a : A →+ A') (b : B →+ B') (c : C →+ C')
    (ha : Function.Bijective a) (hb : Function.Bijective b) (hc : Function.Bijective c)
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ x, c (g x) = g' (b x)) :
    t.Holds f g ↔ t.Holds f' g' := by
  have e : b ∘ f = f' ∘ a := funext hf
  cases t <;> unfold Holds
  · rw [← hb.1.of_comp_iff, e, Function.Injective.of_comp_iff' _ ha]
  · rw [← Function.Surjective.of_comp_iff' hb, e, Function.Surjective.of_comp_iff _ ha.2]
  · rw [← hb.of_comp_iff', e, Function.Bijective.of_comp_iff _ ha]
  · exact ⟨fun _ => ha.2.subsingleton, fun _ => ha.1.subsingleton⟩
  · exact AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ a b c
      (AddMonoidHom.ext hf).symm (AddMonoidHom.ext hg).symm ha.2 hb hc.1

lemma of_pi (t : ExactTest) {ι : Type*} {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
    (a : ∀ i, A →+ X i) (b : ∀ i, B →+ Y i) (c : ∀ i, C →+ Z i)
    (ha : Function.Bijective (fun x i => a i x))
    (hb : Function.Bijective (fun y i => b i y))
    (hc : Function.Bijective (fun z i => c i z))
    {f : A →+ B} {g : B →+ C}
    (u : ∀ i, X i →+ Y i) (v : ∀ i, Y i →+ Z i)
    (hu : ∀ i x, b i (f x) = u i (a i x)) (hv : ∀ i y, c i (g y) = v i (b i y))
    (h : ∀ i, t.Holds (u i) (v i)) :
    t.Holds f g := by
  have pre (y : B) (hy : ∀ i, ∃ x, u i x = b i y) : ∃ x, f x = y := by
    choose x hx using hy
    obtain ⟨w,rfl⟩ := ha.2 x
    exact ⟨w, hb.1 (funext fun i => (hu i w).trans (hx i))⟩
  have inject (w : ∀ i, Function.Injective (u i)) : Function.Injective f :=
    fun _ _ e => ha.1 (funext fun i => w i (by rw [← hu, ← hu, e]))
  have surject (w : ∀ i, Function.Surjective (u i)) : Function.Surjective f :=
    fun y => pre y fun i => w i _
  cases t
  · exact inject h
  · exact surject h
  · exact ⟨inject fun i => (h i).1, surject fun i => (h i).2⟩
  · have : ∀ i, Subsingleton (X i) := h
    exact ha.1.subsingleton
  · intro y
    constructor
    · exact fun w => pre y fun i => (h i _).mp (by rw [← hv, w, map_zero])
    · rintro ⟨x,rfl⟩
      refine hc.1 (funext fun i => ?_)
      beta_reduce
      rw [hv, hu, map_zero]
      exact (h i _).mpr ⟨_,rfl⟩

end ExactTest

namespace Cx

lemma pi_bijective_H {ι : Type*} {X : ι → Cx} {A : Cx} (a : ∀ i, (OAI.NumberTheory.Transcendence.Cx.Hom (A) (X i)))
    (ha : ∀ j, Function.Bijective (fun x i => (a i).f j x)) (j : ℤ) :
    Function.Bijective (fun x i => (a i).H j x) := by
  convert (pi.HEquiv X j).bijective.comp ((pi.lift a).qiso_of_bijective ha j) using 1
  ext x i
  simp

end Cx

namespace Site

variable {S : Site} {p : S.pt}

def OftenChart (p : S.pt) (D : S.Obj → Prop) : Prop :=
  ∀ U (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ D V

lemma oftenChart_of_forall (p : S.pt) {D} (h : ∀ U, D U) : OftenChart p D :=
  fun U x => ⟨U,x,𝟙 U,S.map_id ..,h U⟩

lemma OftenChart.mono {D D'} (h : OftenChart p D) (k : ∀ U, D U → D' U) :
    OftenChart p D' := by
  intro U x
  obtain ⟨V,y,i,w,d⟩ := h U x
  exact ⟨V,y,i,w,k V d⟩

section Add

variable {X : S.Obj → Type*} [∀ U, AddCommGroup (X U)]
variable {A : Type*} [AddCommGroup A]

structure IsAddGerm (res : ∀ ⦃U V⦄, (V ⟶ U) → (X U →+ X V))
    (ev : ∀ U, S.ptOver U p → (X U →+ A)) : Prop where
  comm {U V} (i : V ⟶ U) (y : S.ptOver V p) (s) : ev V y (res i s) = ev U (S.map i p y) s
  surj (a : A) : ∃ U x s, ev U x s = a
  zero {U x s} : ev U x s = 0 → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ res i s = 0

namespace IsAddGerm

variable {res : ∀ ⦃U V⦄, (V ⟶ U) → (X U →+ X V)}
variable {ev : ∀ U, S.ptOver U p → (X U →+ A)}

lemma eq_iff (h : IsAddGerm res ev) {U} (x : S.ptOver U p) (s t) :
    ev U x s = ev U x t ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ res i s = res i t := by
  constructor
  · rw [← sub_eq_zero, ← map_sub]
    intro e
    obtain ⟨V,y,i,w,e'⟩ := h.zero e
    exact ⟨V,y,i,w, by simpa only [map_sub, sub_eq_zero] using e'⟩
  · rintro ⟨V,y,i,rfl,e⟩
    rw [← h.comm, ← h.comm, e]

lemma surj_often (h : IsAddGerm res ev) {D} (hD : OftenChart p D) (a : A) :
    ∃ U x s, ev U x s = a ∧ D U := by
  obtain ⟨U,x,s,rfl⟩ := h.surj a
  obtain ⟨V,y,i,rfl,d⟩ := hD U x
  exact ⟨V,y,_,h.comm i y s,d⟩

lemma surj_over (h : IsAddGerm res ev) (a : A) {U} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s, ev V y s = a := by
  obtain ⟨W,z,s,rfl⟩ := h.surj a
  obtain ⟨V,y,i,j,hx,rfl⟩ := S.refine_pair x z
  exact ⟨V,y,i,hx,_,h.comm j y s⟩

variable {Y : S.Obj → Type*} [∀ U, AddCommGroup (Y U)]
variable {B : Type*} [AddCommGroup B]
variable {r : ∀ ⦃U V⦄, (V ⟶ U) → (Y U →+ Y V)}
variable {e : ∀ U, S.ptOver U p → (Y U →+ B)}

structure Maps (_ : IsAddGerm res ev) (_ : IsAddGerm r e)
    (u : ∀ U, X U →+ Y U) (f : A →+ B) : Prop where
  naturality {U V} (i : V ⟶ U) (s) : r i (u U s) = u V (res i s)
  eval (U) (x : S.ptOver U p) (s) : f (ev U x s) = e U x (u U s)

namespace Maps

variable {h : IsAddGerm res ev} {k : IsAddGerm r e}
variable {u : ∀ U, X U →+ Y U} {f : A →+ B}

lemma ker (hf : h.Maps k u f) {D} (hD : OftenChart p D) {a} (ha : f a = 0) :
    ∃ U x s, ev U x s = a ∧ u U s = 0 ∧ D U := by
  obtain ⟨U,x,s,rfl⟩ := h.surj a
  rw [hf.eval] at ha
  obtain ⟨V,y,i,rfl,w⟩ := k.zero ha
  obtain ⟨W,z,j,rfl,d⟩ := hD V y
  refine ⟨W,z,res j (res i s), ?_, ?_, d⟩
  · rw [h.comm, h.comm]
  · rw [← hf.naturality, ← hf.naturality, w, map_zero]

lemma injective (hf : h.Maps k u f) (hu : OftenChart p fun U => Function.Injective (u U)) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨U,x,s,rfl,w,d⟩ := hf.ker hu ha
  rw [d (w.trans (map_zero _).symm), map_zero]

lemma surjective (hf : h.Maps k u f) (hu : OftenChart p fun U => Function.Surjective (u U)) :
    Function.Surjective f := by
  intro b
  obtain ⟨U,x,t,rfl,d⟩ := k.surj_often hu b
  obtain ⟨s,rfl⟩ := d t
  exact ⟨ev U x s, hf.eval ..⟩

lemma test {Z : S.Obj → Type*} [∀ U, AddCommGroup (Z U)]
    {C : Type*} [AddCommGroup C]
    {r' : ∀ ⦃U V⦄, (V ⟶ U) → (Z U →+ Z V)}
    {e' : ∀ U, S.ptOver U p → (Z U →+ C)}
    {k' : IsAddGerm r' e'}
    {v : ∀ U, Y U →+ Z U} {g : B →+ C}
    (hf : h.Maps k u f) (hg : k.Maps k' v g)
    (t : ExactTest) (w : OftenChart p fun U => t.Holds (u U) (v U)) :
    t.Holds f g := by
  cases t
  · exact hf.injective w
  · exact hf.surjective w
  · exact ⟨hf.injective (w.mono fun _ d => d.1), hf.surjective (w.mono fun _ d => d.2)⟩
  · refine ⟨fun a b => sub_eq_zero.mp ?_⟩
    obtain ⟨U,x,s,w,d⟩ := h.surj_often w (a-b)
    have : Subsingleton (X U) := d
    rw [← w, Subsingleton.elim s 0, map_zero]
  · intro b
    constructor
    · intro hb
      obtain ⟨U,x,t,rfl,wt,d⟩ := hg.ker w hb
      obtain ⟨s,rfl⟩ := (d t).mp wt
      exact ⟨ev U x s, hf.eval ..⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨U,x,s,rfl,d⟩ := h.surj_often w a
      rw [hf.eval, hg.eval, (d _).mpr ⟨_,rfl⟩, map_zero]

end Maps
end IsAddGerm
end Add

variable {A : Cx} {B : Cx}

def IsCxGerm (P : S.Objᵒᵖ ⥤ Cx)
    (ev : ∀ U, S.ptOver U p → ((OAI.NumberTheory.Transcendence.Cx.Hom (P.obj (op U)) (A)))) : Prop :=
  ∀ i, IsAddGerm (fun _ _ j => (P.map j.op).f i) (fun U x => (ev U x).f i)

namespace IsCxGerm

variable {P : S.Objᵒᵖ ⥤ Cx} {ev : ∀ U, S.ptOver U p → ((OAI.NumberTheory.Transcendence.Cx.Hom (P.obj (op U)) (A)))}
variable {Q : S.Objᵒᵖ ⥤ Cx} {e : ∀ U, S.ptOver U p → ((OAI.NumberTheory.Transcendence.Cx.Hom (Q.obj (op U)) (B)))}

lemma comm (h : IsCxGerm P ev) {U V} (i : V ⟶ U) (y : S.ptOver V p) :
    (ev V y).comp (P.map i.op) = ev U (S.map i p y) :=
  Cx.Hom.ext fun j => (h j).comm i y

lemma surj_cycle (h : IsCxGerm P ev) {i} {a : A.E i} (ha : A.Cycle a) :
    ∃ U x s, (P.obj (op U)).Cycle s ∧ (ev U x).f i s = a := by
  obtain ⟨U,x,s,rfl⟩ := (h i).surj a
  rw [Cx.Cycle, Cx.Hom.comm] at ha
  obtain ⟨V,y,j,rfl,w⟩ := (h _).zero ha
  exact ⟨V,y,_,by rw [Cx.Cycle, Cx.Hom.comm]; exact w, (h i).comm j y s⟩

lemma bdry (h : IsCxGerm P ev) {U} (x : S.ptOver U p) {i s}
    (ha : A.Bdry ((ev U x).f i s)) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (j : V ⟶ U), S.map j p y = x ∧
      (P.obj (op V)).Bdry ((P.map j.op).f i s) := by
  obtain ⟨b,w⟩ := ha
  obtain ⟨V,y,j,rfl,t,rfl⟩ := (h _).surj_over b x
  rw [Cx.Hom.comm] at w
  obtain ⟨W,z,k,rfl,e⟩ := ((h i).eq_iff y _ _).mp (w.trans ((h i).comm j y s).symm)
  refine ⟨W,z,k ≫ j,S.map_comp ..,(P.map k.op).f _ t, ?_⟩
  rw [Cx.Hom.comm, op_comp, P.map_comp]
  exact e

lemma H (h : IsCxGerm P ev) (i) :
    IsAddGerm (fun _ _ j => (P.map j.op).H i) (fun U x => (ev U x).H i) where
  comm j y s := by
    rw [← h.comm, Cx.Hom.comp_H]
    rfl
  surj a := by
    obtain ⟨a,ha,rfl⟩ := Cx.cl_surj a
    obtain ⟨U,x,s,hs,rfl⟩ := h.surj_cycle ha
    exact ⟨U,x,_,(ev U x).H_cl hs⟩
  zero {U x s} w := by
    obtain ⟨s,hs,rfl⟩ := Cx.cl_surj s
    rw [Cx.Hom.H_cl _ hs, Cx.cl_eq_zero (hs.map _)] at w
    obtain ⟨V,y,j,hy,d⟩ := h.bdry x w
    exact ⟨V,y,j,hy, by rwa [Cx.Hom.H_cl _ hs, Cx.cl_eq_zero (hs.map _)]⟩

def Maps (_ : IsCxGerm P ev) (_ : IsCxGerm Q e) (u : Cx.NatX P Q) (f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))) : Prop :=
  ∀ U x, f.comp (ev U x) = (e U x).comp (u.app (op U))

variable {h : IsCxGerm P ev} {k : IsCxGerm Q e} {u : Cx.NatX P Q} {f : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))}

lemma Maps.term (w : h.Maps k u f) (i) :
    (h i).Maps (k i) (fun U => (u.app (op U)).f i) (f.f i) where
  naturality j s := u.naturality_apply j.op s
  eval U x s := congrArg (fun a => a.f i s) (w U x)

lemma Maps.H (w : h.Maps k u f) (i) :
    (h.H i).Maps (k.H i) (fun U => (u.app (op U)).H i) (f.H i) where
  naturality j s := by simpa using congrArg (fun a => a.H i s) (u.naturality j.op)
  eval U x s := by simpa using congrArg (fun a => a.H i s) (w U x)

end IsCxGerm

lemma assocCx_germ (S : Site) (P : S.Objᵒᵖ ⥤ Cx) (p : S.pt) :
    IsCxGerm P (fun U (x : S.ptOver U p) => S.cxGerm P x) := fun i => {
  comm := fun j y s => S.cxGerm_map P j y i s
  surj := S.cxGerm_surj P i
  zero := by
    intro U x s w
    simpa only [map_zero] using (S.cxGerm_eq P x i s 0).mp (w.trans (map_zero _).symm) }

lemma assocMap_germ_maps (S : Site) (P : S.Objᵒᵖ ⥤ Cx) {Q : S.Objᵒᵖ ⥤ Cx}
    (u : Cx.NatX P Q) (p : S.pt) :
    (S.assocCx_germ P p).Maps (S.assocCx_germ Q p) u ((S.assocMap P u).app p) :=
  fun _ _ => rfl

end Site

namespace CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S}

lemma chartGerm (A : CxSh S) (p : S.pt) :
    Site.IsCxGerm A.presheaf (fun U (x : S.ptOver U p) => A.chartEval x) := fun i => {
  comm := fun _ _ _ => rfl
  surj := A.chartEval_surj i
  zero := by
    intro U x s w
    obtain ⟨V,y,j,hy,d⟩ := (A.chartEval_eq x i s 0).mp (w.trans (map_zero _).symm)
    exact ⟨V,y,j,hy,d.trans (map_zero _)⟩ }

lemma chartEval_H_surj (A : CxSh S) {p : S.pt} (i) (a : (A.stalk p).H i) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : (A.chartCx U).H i), (A.chartEval x).H i s = a :=
  ((A.chartGerm p).H i).surj a

lemma chartEval_H_eq (A : CxSh S) {p : S.pt} {U} (x : S.ptOver U p) (i s t) :
    (A.chartEval x).H i s = (A.chartEval x).H i t ↔
    ∃ (V : S.Obj) (y : S.ptOver V p) (j : V ⟶ U), S.map j p y = x ∧
      (A.chartRes j).H i s = (A.chartRes j).H i t :=
  ((A.chartGerm p).H i).eq_iff x s t

lemma chartEval_res_H (A : CxSh S) {p : S.pt} {U V} (j : V ⟶ U) (y : S.ptOver V p) (i s) :
    (A.chartEval y).H i ((A.chartRes j).H i s) = (A.chartEval (S.map j p y)).H i s :=
  ((A.chartGerm p).H i).comm j y s

namespace Hom

lemma chartGerm_maps (f : A.Hom B) (p : S.pt) :
    (A.chartGerm p).Maps (B.chartGerm p) f.presheaf (f.app p) :=
  fun _ _ => rfl

lemma test_of_often (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (p : S.pt) (i)
    (h : Site.OftenChart p fun U =>
      t.Holds ((f.onSection (S.yon U)).f i) ((g.onSection (S.yon U)).f i)) :
    t.Holds ((f.app p).f i) ((g.app p).f i) :=
  ((f.chartGerm_maps p).term i).test ((g.chartGerm_maps p).term i) t h

lemma test_of_chart (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((f.onSection (S.yon U)).f i) ((g.onSection (S.yon U)).f i))
    (p : S.pt) :
    t.Holds ((f.app p).f i) ((g.app p).f i) :=
  f.test_of_often g t p i (Site.oftenChart_of_forall p h)

lemma bijective_of_chart (f : A.Hom B) (i)
    (h : ∀ U, Function.Bijective ((f.onSection (S.yon U)).f i)) (p : S.pt) :
    Function.Bijective ((f.app p).f i) :=
  f.test_of_chart (.id B) .bij i h p

lemma test_H_of_often (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (p : S.pt) (i)
    (h : Site.OftenChart p fun U =>
      t.Holds ((f.onSection (S.yon U)).H i) ((g.onSection (S.yon U)).H i)) :
    t.Holds ((f.app p).H i) ((g.app p).H i) :=
  ((f.chartGerm_maps p).H i).test ((g.chartGerm_maps p).H i) t h

lemma test_H_of_chart (f : A.Hom B) (g : B.Hom C) (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((f.onSection (S.yon U)).H i) ((g.onSection (S.yon U)).H i))
    (p : S.pt) :
    t.Holds ((f.app p).H i) ((g.app p).H i) :=
  f.test_H_of_often g t p i (Site.oftenChart_of_forall p h)

lemma bijective_H_of_chart (f : A.Hom B) (i)
    (h : ∀ U, Function.Bijective ((f.onSection (S.yon U)).H i)) (p : S.pt) :
    Function.Bijective ((f.app p).H i) :=
  f.test_H_of_chart (.id B) .bij i h p

lemma qiso_of_chart (f : A.Hom B) (h : ∀ U, (f.onSection (S.yon U)).Qiso) : f.Qiso :=
  fun p i => f.bijective_H_of_chart i (fun U => h U i) p

end Hom
end CxSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
section

/-!
# Exactness of Godement cohomology

* Preservation of short exact sequences (even degreewise exactness),
  termwise lower bounds, quasi-isomorphisms, low vanishing and low
  quasi-isomorphisms, **without boundedness assumptions**.
* For sections on a sheaf U we can weaken stalk hypotheses to points
  meeting U (e.g. `qiso_onCochains`).

Method: each Godement step is a product on sections, hence preserves
various kinds of exactness; iterate by the stalk property as filtered
colimit of sections. Product totalization is also exact in the needed senses.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

lemma Sh.often_hom (U : Sh S) {p} (x : U p) :
    Site.OftenChart p fun V => Nonempty ((S.yon V).Hom U) := by
  intro V y
  obtain ⟨W,z,i,w,s,hs,_⟩ := U.sheets.exists_good_over y x
  exact ⟨W,z,i,w,⟨⟨s,hs.map⟩⟩⟩

namespace CxSh

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

section

variable {X : S.pt → Cx} {Y : S.pt → Cx} {Z : S.pt → Cx}

lemma extractEval_bijective' (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s (x : Σ p, U p) => (extractEval X U x.1 x.2).f i s) :=
  (Equiv.piCurry (fun p (_ : U p) => (X p).E i)).symm.bijective.comp (extractEval_bijective X U i)

lemma extractEval_bijective_H' (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s (x : Σ p, U p) => (extractEval X U x.1 x.2).H i s) :=
  Cx.pi_bijective_H _ (extractEval_bijective' X U) i

lemma extractEval_bijective_H (X : S.pt → Cx) (U : Sh S) (i) :
    Function.Bijective (fun s p x => (extractEval X U p x).H i s) :=
  (Equiv.piCurry (fun p (_ : U p) => (X p).H i)).bijective.comp (extractEval_bijective_H' X U i)

variable (f : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (X p) (Y p))) (g : ∀ p, (OAI.NumberTheory.Transcendence.Cx.Hom (Y p) (Z p)))

lemma extractEval_stageMap (U : Sh S) (p) (x : U p) :
    (extractEval Y U p x).comp ((stageMap 0 f).onSection U) =
      (f p).comp (extractEval X U p x) :=
  congrArg (·.comp ((coind X).sectionEval U p x)) (extract_stageMap f p)

lemma test_coind (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) :
    t.Holds (((stageMap 0 f).onSection U).f i) (((stageMap 0 g).onSection U).f i) :=
  t.of_pi _ _ _ (extractEval_bijective' X U i) (extractEval_bijective' Y U i)
    (extractEval_bijective' Z U i)
    (fun x => (f x.1).f i) (fun x => (g x.1).f i)
    (fun x s => by simpa using Cx.Hom.congr_f (extractEval_stageMap f U x.1 x.2) s)
    (fun x s => by simpa using Cx.Hom.congr_f (extractEval_stageMap g U x.1 x.2) s)
    (fun x => h x.1 x.2)

lemma test_coind_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (p) (x : U p) :
    t.Holds (((stageMap 0 f).app p).f i) (((stageMap 0 g).app p).f i) :=
  Hom.test_of_often _ _ t p i ((U.often_hom x).mono fun V ⟨k⟩ =>
    test_coind f g (S.yon V) t i fun q y => h q (k q y))

lemma test_stageMap_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (n : ℕ) :
    ∀ p, U p → t.Holds (((stageMap n f).app p).f i) (((stageMap n g).app p).f i) := by
  induction n with
  | zero => exact test_coind_app f g U t i h
  | succ n ih => exact test_coind_app (stageMap n f).app (stageMap n g).app U t i ih

lemma test_stageMap (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).f i) ((g p).f i)) (n : ℕ) :
    t.Holds (((stageMap n f).onSection U).f i) (((stageMap n g).onSection U).f i) := by
  cases n with
  | zero => exact test_coind f g U t i h
  | succ n =>
    exact test_coind (stageMap n f).app (stageMap n g).app U t i
      (test_stageMap_app f g U t i h n)

lemma test_H_coind (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) :
    t.Holds (((stageMap 0 f).onSection U).H i) (((stageMap 0 g).onSection U).H i) :=
  t.of_pi _ _ _ (extractEval_bijective_H' X U i) (extractEval_bijective_H' Y U i)
    (extractEval_bijective_H' Z U i)
    (fun x => (f x.1).H i) (fun x => (g x.1).H i)
    (fun x s => by simpa using Cx.Hom.congr_H (extractEval_stageMap f U x.1 x.2) s)
    (fun x s => by simpa using Cx.Hom.congr_H (extractEval_stageMap g U x.1 x.2) s)
    (fun x => h x.1 x.2)

lemma test_H_coind_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (p) (x : U p) :
    t.Holds (((stageMap 0 f).app p).H i) (((stageMap 0 g).app p).H i) :=
  Hom.test_H_of_often _ _ t p i ((U.often_hom x).mono fun V ⟨k⟩ =>
    test_H_coind f g (S.yon V) t i fun q y => h q (k q y))

lemma test_H_stageMap_app (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (n : ℕ) :
    ∀ p, U p → t.Holds (((stageMap n f).app p).H i) (((stageMap n g).app p).H i) := by
  induction n with
  | zero => exact test_H_coind_app f g U t i h
  | succ n ih => exact test_H_coind_app (stageMap n f).app (stageMap n g).app U t i ih
private def sectionsExact {A B C : CxSh S} (u : A.Hom B) (v : B.Hom C)
    (U : Sh S) (t : ExactTest) (i : ℤ) : Prop :=
  t.Holds ((u.onSection U).H i) ((v.onSection U).H i)

private lemma coindExact (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) :
    sectionsExact (stageMap 0 f) (stageMap 0 g) U t i := test_H_coind f g U t i h

lemma test_H_stageMap (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f p).H i) ((g p).H i)) (n : ℕ) :
    t.Holds (((stageMap n f).onSection U).H i) (((stageMap n g).onSection U).H i) := by
  cases n with
  | zero => exact test_H_coind f g U t i h
  | succ n =>
    change sectionsExact (stageMap (n+1) f) (stageMap (n+1) g) U t i
    exact coindExact (stageMap n f).app (stageMap n g).app U t i

      (test_H_stageMap_app f g U t i h n)

end

open Cx.Tower (vdeg)
open scoped Cx.Tower

namespace Hom

variable (f : A.Hom B) (g : B.Hom C)

lemma test_step (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).f i) ((g.app p).f i)) (n : ℕ) (p) :
    t.Holds (((f.step n).app p).f i) (((g.step n).app p).f i) :=
  test_stageMap_app f.app g.app (Sh.const S Unit) t i (fun q _ => h q) n p ()

lemma test_step_onSection (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f.app p).f i) ((g.app p).f i)) (n : ℕ) :
    t.Holds (((f.step n).onSection U).f i) (((g.step n).onSection U).f i) :=
  test_stageMap f.app g.app U t i h n

lemma test_H_step (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).H i) ((g.app p).H i)) (n : ℕ) (p) :
    t.Holds (((f.step n).app p).H i) (((g.step n).app p).H i) :=
  test_H_stageMap_app f.app g.app (Sh.const S Unit) t i (fun q _ => h q) n p ()

lemma test_H_step_onSection (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → t.Holds ((f.app p).H i) ((g.app p).H i)) (n : ℕ) :
    t.Holds (((f.step n).onSection U).H i) (((g.step n).onSection U).H i) :=
  test_H_stageMap f.app g.app U t i h n

end Hom
end CxSh

namespace Cx.Tower

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
variable {T : Tower X} {U : Tower Y} {V : Tower Z}

lemma eval_family_bijective (T : Tower X) (i) :
    Function.Bijective (fun x : T.tot.E i => fun p => eval p x) :=
  ⟨fun _ _ h => tot_ext (congrFun h), fun x => ⟨T.pack x, funext (eval_pack x)⟩⟩

lemma Hom.test_tot (f : T.Hom U) (g : U.Hom V) (t : ExactTest) (i)
    (h : ∀ p, t.Holds ((f.app p).f (vdeg i p)) ((g.app p).f (vdeg i p))) :
    t.Holds (f.tot.f i) (g.tot.f i) :=
  t.of_pi _ _ _ (T.eval_family_bijective i) (U.eval_family_bijective i)
    (V.eval_family_bijective i) _ _ (fun p => f.eval_tot p) (fun p => g.eval_tot p) h

end Cx.Tower

namespace CxSh
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

open Cx.Tower (vdeg)
open scoped Cx.Tower

lemma cochainUnpack_qiso (A : CxSh S) (U : Sh S) :
    (A.cochainUnpack U).Qiso :=
  (A.cochainUnpack U).qiso_of_bijective (A.cochainUnpack_bijective U)

namespace Hom
variable (f : A.Hom B) (g : B.Hom C)

lemma test_onCochains (U : Sh S) (t : ExactTest) (i)
    (h : ∀ p, U p → ∀ j ≤ i, t.Holds ((f.app p).f j) ((g.app p).f j)) :
    t.Holds ((f.onCochains U).f i) ((g.onCochains U).f i) :=
  (t.across _ _ _ (A.cochainUnpack_bijective U i) (B.cochainUnpack_bijective U i)
      (C.cochainUnpack_bijective U i)
      (Cx.Hom.congr_f (f.unpack_onCochains U))
      (Cx.Hom.congr_f (g.unpack_onCochains U))).mpr <|
    (f.cosimp.sec U).tower.test_tot (g.cosimp.sec U).tower t i fun n =>
      f.test_step_onSection g U t _ (fun p x => h p x _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))) n

lemma test_god (t : ExactTest) (i)
    (h : ∀ p j, j ≤ i → t.Holds ((f.app p).f j) ((g.app p).f j)) (p) :
    t.Holds ((f.god.app p).f i) ((g.god.app p).f i) :=
  test_of_chart _ _ t i (fun U => f.test_onCochains g (S.yon U) t i fun q _ => h q) p

lemma unpack_onCochains_H (U : Sh S) (i x) :
    (B.cochainUnpack U).H i ((f.onCochains U).H i x) =
      (f.cosimp.sec U).tot.H i ((A.cochainUnpack U).H i x) := by
  simpa using Cx.Hom.congr_H (f.unpack_onCochains U) x

lemma test_H_onCochains_iff (U : Sh S) (t : ExactTest) (i) :
    t.Holds ((f.onCochains U).H i) ((g.onCochains U).H i) ↔
      t.Holds ((f.cosimp.sec U).tot.H i) ((g.cosimp.sec U).tot.H i) :=
  t.across _ _ _ (A.cochainUnpack_qiso U i) (B.cochainUnpack_qiso U i)
    (C.cochainUnpack_qiso U i)
    (f.unpack_onCochains_H U i) (g.unpack_onCochains_H U i)

lemma injective_onCochains_H (U : Sh S) (i)
    (hs : ∀ p, U p → ∀ j < i, Function.Surjective ((f.app p).H j))
    (hi : ∀ p, U p → ∀ j ≤ i, Function.Injective ((f.app p).H j)) :
    Function.Injective ((f.onCochains U).H i) :=
  (f.test_H_onCochains_iff (.id B) U .inj i).mpr <|
    (f.cosimp.sec U).tower.injective_tot_H i
      (fun n => f.test_H_step_onSection (.id B) U .surj _
        (fun p x => hs p x _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))) n)
      (fun n => f.test_H_step_onSection (.id B) U .inj _
        (fun p x => hi p x _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))) n)

lemma injective_god_H (i)
    (hs : ∀ p j, j < i → Function.Surjective ((f.app p).H j))
    (hi : ∀ p j, j ≤ i → Function.Injective ((f.app p).H j)) (p) :
    Function.Injective ((f.god.app p).H i) :=
  f.god.test_H_of_chart (.id _) .inj i
    (fun U => f.injective_onCochains_H (S.yon U) i (fun q _ => hs q) (fun q _ => hi q)) p

def QisoLE (b : ℤ) : Prop :=
  ∀ p, (f.app p).QisoLE b

lemma qisoLE_onCochains (U : Sh S) {b}
    (h : ∀ p, U p → (f.app p).QisoLE b) :
    (f.onCochains U).QisoLE b := by
  intro i hi
  apply (f.test_H_onCochains_iff (.id _) U .bij i).mpr
  exact (f.cosimp.sec U).tower.qisoLE_tot
    (fun n j hj => f.test_H_step_onSection (.id B) U .bij j (fun p x => h p x j hj) n) i hi

lemma qiso_onCochains (U : Sh S) (h : ∀ p, U p → (f.app p).Qiso) :
    (f.onCochains U).Qiso :=
  fun i => f.qisoLE_onCochains U (fun p x => (h p x).qisoLE i) i le_rfl

variable {f g}

lemma Qiso.qisoLE (h : f.Qiso) (b : ℤ) : f.QisoLE b :=
  fun p => (h p).qisoLE b

namespace QisoLE

variable {b : ℤ}

lemma mono (h : f.QisoLE b) {a} (e : a ≤ b) : f.QisoLE a := fun p => (h p).mono e

lemma comp (hg : g.QisoLE b) (hf : f.QisoLE b) : (g.comp f).QisoLE b :=
  fun p => (hg p).comp (hf p)

lemma cancel_left (hg : g.QisoLE b) (h : (g.comp f).QisoLE b) : f.QisoLE b :=
  fun p => (hg p).cancel_left (h p)

lemma cancel_right (hf : f.QisoLE b) (h : (g.comp f).QisoLE b) : g.QisoLE b :=
  fun p => (hf p).cancel_right (h p)

lemma step (h : f.QisoLE b) (n : ℕ) : (f.step n).QisoLE b :=
  fun p i hi => f.test_H_step (.id B) .bij i (fun q => h q i hi) n p

lemma onCochains (h : f.QisoLE b) (U : Sh S) : (f.onCochains U).QisoLE b :=
  f.qisoLE_onCochains U fun p _ => h p

lemma rg (h : f.QisoLE b) : f.rg.QisoLE b := h.onCochains _

lemma god (h : f.QisoLE b) : f.god.QisoLE b :=
  fun p i hi => f.god.bijective_H_of_chart i (fun U => h.onCochains (S.yon U) i hi) p

end QisoLE

namespace Qiso

lemma step (h : f.Qiso) (n : ℕ) : (f.step n).Qiso :=
  fun p i => f.test_H_step (.id B) .bij i (fun q => h q i) n p

lemma onCochains (h : f.Qiso) (U : Sh S) : (f.onCochains U).Qiso :=
  f.qiso_onCochains U fun p _ => h p

lemma rg (h : f.Qiso) : f.rg.Qiso := h.onCochains _

lemma god (h : f.Qiso) : f.god.Qiso :=
  fun p i => f.god.bijective_H_of_chart i (fun U => h.onCochains (S.yon U) i) p

end Qiso
end Hom

section

variable (A)

lemma cochains_H_zero (U : Sh S) (i)
    (h : ∀ p, U p → ∀ j ≤ i, Subsingleton ((A.stalk p).H j)) :
    Subsingleton ((A.cochains U).H i) :=
  ((Hom.id A).test_H_onCochains_iff (.id A) U .trivial i).mpr <|
    (A.cosimp.sec U).tower.exact_of_columns i fun n =>
      (Hom.id A).test_H_step_onSection (.id A) U .trivial _ (fun p x => h p x _ (by ((try dsimp only [OAI.NumberTheory.Transcendence.Cx.Tower.vdeg] at *); omega))) n

lemma god_H_zero (i)
    (h : ∀ p j, j ≤ i → Subsingleton ((A.stalk p).H j)) (p) :
    Subsingleton ((A.god.stalk p).H i) :=
  (Hom.id A.god).test_H_of_chart (.id _) .trivial i
    (fun U => A.cochains_H_zero (S.yon U) i fun q _ => h q) p

lemma subsingleton_step (i) (h : ∀ p, Subsingleton ((A.stalk p).E i)) (n : ℕ) (p) :
    Subsingleton (((A.step n).stalk p).E i) :=
  (Hom.id A).test_step (.id A) .trivial i h n p

end

namespace IsGE

variable {b : ℤ}

lemma step (h : A.IsGE b) (n : ℕ) : (A.step n).IsGE b :=
  fun p i hi => A.subsingleton_step i (fun q => h q i hi) n p

lemma god (h : A.IsGE b) : A.god.IsGE b :=
  fun p i hi => (Hom.id A).test_god (.id A) .trivial i
    (fun q j hj => h q j (lt_of_le_of_lt hj hi)) p

lemma cochains (h : A.IsGE b) (U : Sh S) : (A.cochains U).IsGE b :=
  h.god.sectionCx U

lemma Rsections (h : A.IsGE b) : A.Rsections.IsGE b :=
  h.cochains _

end IsGE

lemma BoundedBelow.god (h : A.BoundedBelow) : A.god.BoundedBelow :=
  h.imp fun _ => IsGE.god

namespace ShortExact

variable {f : A.Hom B} {g : B.Hom C}

lemma of_chart (h : ∀ U,
    Cx.ShortExact (f.onSection (S.yon U)) (g.onSection (S.yon U))) :
    ShortExact f g := fun p => {
  inj := fun i => f.test_of_chart g .inj i (fun U => (h U).inj i) p
  exact := fun i => f.test_of_chart g .exact i (fun U => (h U).exact i) p
  surj := fun i => g.test_of_chart (.id C) .surj i (fun U => (h U).surj i) p }

lemma step_onSection (h : ShortExact f g) (n : ℕ) (U : Sh S) :
    Cx.ShortExact ((f.step n).onSection U) ((g.step n).onSection U) where
  inj i := f.test_step_onSection g U .inj i (fun p _ => (h p).inj i) n
  exact i := f.test_step_onSection g U .exact i (fun p _ => (h p).exact i) n
  surj i := g.test_step_onSection (.id C) U .surj i (fun p _ => (h p).surj i) n

lemma step (h : ShortExact f g) (n : ℕ) : ShortExact (f.step n) (g.step n) :=
  of_chart fun _ => h.step_onSection n _

lemma of_local_onCochains (U : Sh S) (h : ∀ p, U p → Cx.ShortExact (f.app p) (g.app p)) :
    Cx.ShortExact (f.onCochains U) (g.onCochains U) where
  inj i := f.test_onCochains g U .inj i (fun p x j _ => (h p x).inj j)
  exact i := f.test_onCochains g U .exact i (fun p x j _ => (h p x).exact j)
  surj i := g.test_onCochains (.id C) U .surj i (fun p x j _ => (h p x).surj j)

lemma onCochains (h : ShortExact f g) (U : Sh S) :
    Cx.ShortExact (f.onCochains U) (g.onCochains U) :=
  of_local_onCochains U fun p _ => h p

lemma rg (h : ShortExact f g) : Cx.ShortExact f.rg g.rg :=
  h.onCochains _

lemma god (h : ShortExact f g) : ShortExact f.god g.god :=
  of_chart fun _ => h.onCochains _

end ShortExact
end CxSh
end OAI.NumberTheory.Transcendence

end
end
