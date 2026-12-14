import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part011Finite
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part029EtO
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
section

/-!
# Local systems and the finite path groupoid

In the concrete points-and-sheets model of sheaves,
* `Sheets.IsLocal` says that a sheaf is a local system, i.e. locally constant.
* `Sheets.Lisse` requires in addition that the fibers are finite.
* `Site.FPath` uses these finite local systems, giving the profinite fundamental groupoid.

These notions are used both for topological spaces and for small étale sites,
e.g. in the étale–Betti comparison for suitable families over a curve
(moving the reader/writer data in paper 1).
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}

namespace Sheets

/-- The sheaf is a local system: there are frames on a covering. -/
def IsLocal (a : Sheets A) : Prop :=
  ∀ x, ∃ (U : S.Obj) (_ : S.ptOver U x) (e : ∀ y, S.ptOver U y → (A x ≃ A y)),
    ∀ i, a.Good (fun y v => e y v i)

/-- Finite local system. -/
structure Lisse (a : Sheets A) : Prop where
  isLocal : a.IsLocal
  finite (x : S.pt) : Finite (A x)

theorem IsLocal.of_map (ha : a.IsLocal) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.IsLocal := by
  intro x
  obtain ⟨U, u, t, ht⟩ := ha x
  exact ⟨U, u, fun y v => (e x).symm.trans ((t y v).trans (e y)), fun i => he (ht _)⟩

theorem Lisse.of_map (ha : a.Lisse) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.Lisse where
  isLocal := ha.isLocal.of_map e he
  finite x := have := ha.finite x; Finite.of_equiv _ (e x)

/-- A frame for a sheaf over a chart. -/
structure Frame (a : Sheets A) (U : S.Obj) (I : Type*) where
  equiv (p : S.pt) (x : S.ptOver U p) : I ≃ A p
  good (i : I) : a.Good (fun p x => equiv p x i)

variable {U V : S.Obj} {I : Type*} {J : Type*}

instance : CoeFun (a.Frame U I) (fun _ => ∀ p, S.ptOver U p → (I ≃ A p)) :=
  ⟨Frame.equiv⟩

def Frame.res (e : a.Frame U I) (f : V ⟶ U) : a.Frame V I :=
  ⟨fun p y => e p (S.map f p y), fun i => a.res f (e.good i)⟩

def Frame.relabel (e : a.Frame U I) (f : J ≃ I) : a.Frame U J :=
  ⟨fun p y => f.trans (e p y), fun i => e.good (f i)⟩

theorem IsLocal.frame (ha : a.IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : a.Frame U (A p)), e p x = .refl _ := by
  obtain ⟨U, x, e, he⟩ := ha p
  exact ⟨U, x, Frame.relabel ⟨e, he⟩ (e p x).symm, Equiv.symm_trans_self _⟩

theorem IsLocal.refine_frame (ha : a.IsLocal) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) (e : a.Frame V (A p)),
      S.map f p y = x ∧ e p y = .refl _ := by
  obtain ⟨W, z, d, hd⟩ := ha.frame p
  obtain ⟨V, y, f, g, hy, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, f, d.res g, hy, hd⟩

theorem IsLocal.of_frames
    (h : ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p) (I : Type*), Nonempty (a.Frame U I)) :
    a.IsLocal := by
  intro p
  obtain ⟨U, x, I, ⟨e⟩⟩ := h p
  let d := e.relabel (e p x).symm
  exact ⟨U, x, d, d.good⟩

/-- Transport along equivalences of stalks. -/
def reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  locality h := a.locality h
  exists_good {p} i := by
    obtain ⟨U, x, s, hs, eq⟩ := a.exists_good ((e p).symm i)
    exact ⟨U, x, fun q y => e q (s q y), by simpa, by simp [eq]⟩
  local_eq hs ht _ x eq := by
    obtain ⟨V, y, f, hy, h⟩ := a.local_eq hs ht x (by rw [eq])
    exact ⟨V, y, f, hy, fun q z => (e q).symm.injective (h q z)⟩

theorem map_reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p) := by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa

theorem map_reindex_symm (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm) := fun _ _ hs => hs

theorem Lisse.reindex (ha : a.Lisse) (e : ∀ p, A p ≃ B p) : (a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)

theorem IsLocal.reindex (ha : a.IsLocal) (e : ∀ p, A p ≃ B p) : (a.reindex e).IsLocal :=
  ha.of_map e (a.map_reindex e)

end Sheets

namespace Site

/-- Fiberwise skeleton test. Avoids universe growth of finite paths. -/
structure FTest (S : Site.{u}) where
  size : S.pt → ℕ
  sheets : Sheets (fun p => Fin (size p))
  isLocal : sheets.IsLocal

abbrev FTest.obj (T : FTest S) (p : S.pt) := Fin (T.size p)

theorem FTest.lisse (T : FTest S) : T.sheets.Lisse :=
  ⟨T.isLocal, fun _ => inferInstance⟩

/-- The profinite path groupoid, using finite local systems.
Extended to any universe of coefficients by `FPath.tr`. -/
structure FPath (S : Site.{u}) (x y : S.pt) where
  test (T : FTest S) : T.obj x ≃ T.obj y
  natural {T R : FTest S} (f : T.sheets.Hom R.sheets) (i : T.obj x) :
    test R (f x i) = f y (test T i)
end Site

namespace Sheets.Lisse

/-- Choose a skeleton test presenting the sheaf. -/
structure Model (a : Sheets A) where
  test : S.FTest
  equiv (p : S.pt) : A p ≃ test.obj p
  to_map : a.Map test.sheets (fun p => equiv p)
  from_map : test.sheets.Map a (fun p => (equiv p).symm)

theorem nonempty_model (ha : a.Lisse) : Nonempty (Model a) := by
  have := ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e' := fun p => (e p).some
  exact ⟨⟨⟨n, a.reindex e', (ha.reindex e').isLocal⟩, e', a.map_reindex _, a.map_reindex_symm _⟩⟩

def model (ha : a.Lisse) : Model a := ha.nonempty_model.some

end Sheets.Lisse

namespace Site.FPath

variable {x y z w : S.pt}

/-- Transport the fibers of a finite local system. -/
def tr (g : S.FPath x y) (ha : a.Lisse) : A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)

theorem tr_map (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p} (hf : a.Map b f) (i : A x) :
    g.tr hb (f x i) = f y (g.tr ha i) := by
  let f' : ha.model.test.sheets.Hom hb.model.test.sheets :=
    ⟨fun p j => hb.model.equiv p (f p ((ha.model.equiv p).symm j)),
      fun _ _ hs => hb.model.to_map (hf (ha.model.from_map hs))⟩
  apply (hb.model.equiv y).injective
  simpa [tr, f'] using g.natural f' (ha.model.equiv x i)

theorem tr_hom (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    (f : a.Hom b) (i : A x) : g.tr hb (f x i) = f y (g.tr ha i) :=
  g.tr_map ha hb f.map i

theorem tr_test (g : S.FPath x y) (T : FTest S) : g.tr T.lisse = g.test T := by
  ext i
  have h := g.natural (T := T) (R := T.lisse.model.test)
    ⟨fun p => T.lisse.model.equiv p, T.lisse.model.to_map⟩ i
  change g.test _ (T.lisse.model.equiv x i) = T.lisse.model.equiv y _ at h
  simp [tr, h]

theorem test_ext {g h : S.FPath x y} (H : ∀ T, g.test T = h.test T) : g = h := by
  cases g; cases h
  congr; exact funext H

theorem ext {g h : S.FPath x y}
    (H : ∀ {A : S.pt → Type} {a : Sheets A} (ha : a.Lisse), g.tr ha = h.tr ha) :
    g = h := test_ext fun T => by simpa only [tr_test] using H T.lisse

protected def refl (x : S.pt) : S.FPath x x := ⟨fun _ => .refl _, fun _ _ => rfl⟩

protected def trans (g : S.FPath x y) (h : S.FPath y z) : S.FPath x z where
  test T := (g.test T).trans (h.test T)
  natural f i := by simp [natural]

protected def symm (g : S.FPath x y) : S.FPath y x where
  test T := (g.test T).symm
  natural f i := by rw [Equiv.symm_apply_eq, natural, Equiv.apply_symm_apply]

@[simp] 
theorem tr_refl (x : S.pt) (ha : a.Lisse) : (FPath.refl x).tr ha = .refl _ := by
  ext; simp [tr, FPath.refl]

@[simp] 
theorem tr_trans (g : S.FPath x y) (h : S.FPath y z) (ha : a.Lisse) :
    (g.trans h).tr ha = (g.tr ha).trans (h.tr ha) := by
  ext; simp [tr, FPath.trans]

@[simp] 
theorem tr_symm (g : S.FPath x y) (ha : a.Lisse) : g.symm.tr ha = (g.tr ha).symm := rfl

@[simp] theorem refl_trans (g : S.FPath x y) : (FPath.refl x).trans g = g := by apply Site.FPath.ext; intros; simp
@[simp] theorem trans_refl (g : S.FPath x y) : g.trans (.refl y) = g := by apply Site.FPath.ext; intros; simp
@[simp] theorem symm_trans (g : S.FPath x y) : g.symm.trans g = .refl y := by apply Site.FPath.ext; intros; simp
@[simp] theorem trans_symm (g : S.FPath x y) : g.trans g.symm = .refl x := by apply Site.FPath.ext; intros; simp
@[simp] theorem symm_symm (g : S.FPath x y) : g.symm.symm = g := rfl
theorem symm_trans_rev (g : S.FPath x y) (h : S.FPath y z) :
    (g.trans h).symm = h.symm.trans g.symm := rfl
theorem trans_assoc (g : S.FPath x y) (h : S.FPath y z) (k : S.FPath z w) :
    (g.trans h).trans k = g.trans (h.trans k) := rfl

instance : Group (S.FPath x x) where
  mul g h := h.trans g
  one := .refl x
  inv g := g.symm
  mul_assoc _ _ _ := rfl
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm

theorem mul_def (g h : S.FPath x x) : g * h = h.trans g := rfl
theorem inv_def (g : S.FPath x x) : g⁻¹ = g.symm := rfl
theorem one_def : (1 : S.FPath x x) = .refl x := rfl

protected def cast (h : x = y) : S.FPath x y := h ▸ .refl _

theorem tr_cast (ha : a.Lisse) (h : x = y) :
    (FPath.cast h).tr ha = Equiv.cast (congrArg A h) := by
  subst y; exact tr_refl x ha

end Site.FPath

namespace Site

/-- Clopen predicate on a site's points. -/
def Clopen (S : Site) (P : S.pt → Prop) : Prop :=
  ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → (P p ↔ P q)

/-- Site with no nontrivial clopens. -/
def Preconnected (S : Site) : Prop :=
  ∀ ⦃P⦄, S.Clopen P → ∀ p q, (P p ↔ P q)

end Site

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Lisse.Near
section

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working near a chart point.
Finite products of sheaves in the concrete model.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Site

theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨f ≫ k, by simpa⟩

variable {S : Site} {p : S.pt} {U V : S.Obj}
/-- Predicate holds near a point of a chart. -/
abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)

namespace Near

variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}

theorem of_forall (h : ∀ q z, P q z) : Near x P :=
  ⟨U, x, 𝟙 _, by simp, fun _ _ => h ..⟩

theorem self (hp : Near x P) : P p x := by
  obtain ⟨_, y, _, rfl, h⟩ := hp
  exact h p y

theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩

theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, g ≫ f, by simp, by simpa⟩

theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩

theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)

theorem all {ι : Type*} [Finite ι] {P : ι → ∀ q, S.ptOver U q → Prop}
    (hp : ∀ i, Near x (P i)) : Near x (fun q z => ∀ i, P i q z) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, Near x (fun q z => ∀ i ∈ s, P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih

end Near
end Site
namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e

/-- Binary product. -/
def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2

theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩

theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1

theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2

theorem Map.pair {f : ∀ p, C p → A p} {g : ∀ p, C p → B p}
    (hf : c.Map a f) (hg : c.Map b g) :
    c.Map (a.prod b) (fun p x => (f p x, g p x)) :=
  fun _ _ h => ⟨hf h, hg h⟩

theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2

theorem Map.curry {f : ∀ p, A p × B p → C p} (hf : (a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x, y)) := fun _ _ _ hs ht => hf (hs.pair ht)

instance [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩

variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}

/-- Finite product. -/
def pi (d : ∀ i, Sheets (D i)) : Sheets (fun p => ∀ i, D i p) where
  Good s := ∀ i, (d i).Good (fun p x => s p x i)
  res f _ h i := (h i).res f
  locality h i := (d i).locality fun p x => by
    obtain ⟨_, _, _, e, g⟩ := h p x
    exact ⟨_, _, _, e, g i⟩
  exists_good {p} v := by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V, y, f, h⟩ := S.refine_family x
    exact ⟨V, y, fun q z i => s i q (S.map (f i) q z), fun i => (hs i).res _,
      funext fun i => by simp only [h, e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h

theorem map_eval (d : ∀ i, Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i) := fun _ _ h => h i

theorem Map.pi {d : ∀ i, Sheets (D i)} {f : ∀ i p, A p → D i p} (hf : ∀ i, a.Map (d i) (f i)) :
    a.Map (pi d) (fun p v i => f i p v) := fun _ _ h i => hf i h

instance {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg

theorem OAI.NumberTheory.Transcendence.Geom.pull_prod {R : Site} (f : Geom R S)
    (a : Sheets A) (b : Sheets B) :
    f.pullSheets (a.prod b) = (f.pullSheets a).prod (f.pullSheets b) :=
  eq_of_le ((f.pull_map (map_fst a b)).pair (f.pull_map (map_snd a b)))

theorem OAI.NumberTheory.Transcendence.Geom.pull_pi {R : Site} (f : Geom R S)
    (d : ∀ i, Sheets (D i)) :
    f.pullSheets (pi d) = pi (fun i => f.pullSheets (d i)) :=
  eq_of_le (Map.pi fun i => f.pull_map (map_eval d i))

end Sheets

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Deep.Lisse.Operations
section

/-!
# Local systems: operations and functoriality

Products, pullbacks, and the induced operations on finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}

namespace Sheets

theorem isLocal_const (S : Site) (I : Type*) : (const S I).IsLocal := by
  intro p
  obtain ⟨U, x⟩ := S.inhabited p
  exact ⟨U, x.some, fun _ _ => .refl I, fun i => global_const S i U⟩

theorem lisse_const (S : Site) (I : Type*) [Finite I] : (const S I).Lisse :=
  ⟨isLocal_const _ _, fun _ => inferInstance⟩

def Frame.prod (e : a.Frame U I) (f : b.Frame U J) : (a.prod b).Frame U (I × J) where
  equiv p x := (e p x).prodCongr (f p x)
  good ij := ⟨e.good ij.1, f.good ij.2⟩

theorem IsLocal.prod (ha : a.IsLocal) (hb : b.IsLocal) : (a.prod b).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame p
    obtain ⟨V, y, g, f, -⟩ := hb.refine_frame x
    exact ⟨V, y, _, ⟨(e.res g).prod f⟩⟩

theorem Lisse.prod (ha : a.Lisse) (hb : b.Lisse) : (a.prod b).Lisse where
  isLocal := ha.isLocal.prod hb.isLocal
  finite p := have := ha.finite p; have := hb.finite p; inferInstance

def Frame.pi {M : ι → Type*} (e : ∀ i, (d i).Frame U (M i)) :
    (pi d).Frame U (∀ i, M i) where
  equiv p x := Equiv.piCongrRight fun i => e i p x
  good m i := (e i).good (m i)

theorem family_frame (hd : ∀ i, (d i).IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : ∀ i, (d i).Frame U (D i p)),
      ∀ i, e i p x = .refl _ := by
  choose V y e he using fun i => (hd i).frame p
  obtain ⟨U, x, f, h⟩ := S.refine_family y
  exact ⟨U, x, fun i => (e i).res (f i), fun i => by simp [Frame.res, h, he]⟩

theorem IsLocal.pi (hd : ∀ i, (d i).IsLocal) : (pi d).IsLocal :=
  of_frames fun p => let ⟨_, x, e, _⟩ := family_frame hd p; ⟨_, x, _, ⟨.pi e⟩⟩

theorem Lisse.pi (hd : ∀ i, (d i).Lisse) : (pi d).Lisse where
  isLocal := IsLocal.pi fun i => (hd i).isLocal
  finite p := have := fun i => (hd i).finite p; inferInstance

def Frame.pull (e : a.Frame U I) (f : Geom R S) {V : R.Obj} (u : (f.over U).Sec V) :
    (f.pullSheets a).Frame V I where
  equiv p x := e (f p) (u p x)
  good i := f.pull_good u.good (e.good i)

theorem IsLocal.pull (ha : a.IsLocal) (f : Geom R S) : (f.pullSheets a).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame (f p)
    obtain ⟨V, y, u, hu, -⟩ := (f.over U).exists_good x
    exact ⟨V, y, _, ⟨e.pull f (mkSec _ u hu)⟩⟩

theorem Lisse.pull (ha : a.Lisse) (f : Geom R S) : (f.pullSheets a).Lisse :=
  ⟨ha.isLocal.pull f, fun p => ha.finite (f p)⟩

end Sheets

namespace Site.FPath

variable {p q : S.pt}
open Sheets

theorem tr_prod (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) :
    g.tr (ha.prod hb) = (g.tr ha).prodCongr (g.tr hb) := by
  ext v : 1
  exact Prod.ext (g.tr_map (ha.prod hb) ha (map_fst a b) v).symm
    (g.tr_map (ha.prod hb) hb (map_snd a b) v).symm

theorem tr_pi (g : S.FPath p q) (hd : ∀ i, (d i).Lisse) :
    g.tr (Lisse.pi hd) = Equiv.piCongrRight (fun i => g.tr (hd i)) := by
  ext v i
  exact (g.tr_map (Lisse.pi hd) (hd i) (map_eval d i) v).symm

theorem tr_map₂ (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) (hc : c.Lisse)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (v : A p) (w : B p) :
    g.tr hc (f p v w) = f q (g.tr ha v) (g.tr hb w) := by
  simpa [tr_prod _ ha hb] using g.tr_map (ha.prod hb) hc hf.uncurry (v, w)

variable [∀ p, AddCommGroup (A p)] [hadd : a.Additive] in
def trAdd (g : S.FPath p q) (ha : a.Lisse) : A p ≃+ A q :=
  ⟨g.tr ha, g.tr_map₂ ha ha ha hadd.add⟩

@[simp] theorem trAdd_toEquiv [∀ p, AddCommGroup (A p)] [a.Additive]
    (g : S.FPath p q) (ha : a.Lisse) : (g.trAdd ha).toEquiv = g.tr ha := rfl

theorem tr_congr (g : S.FPath p q) {a' : Sheets A} (e : a = a') (ha : a.Lisse) (ha' : a'.Lisse) :
    g.tr ha = g.tr ha' := by subst a'; rfl

theorem tr_global (g : S.FPath p q) (ha : a.Lisse)
    {s : ∀ r, A r} (hs : a.Global s) : g.tr ha (s p) = s q :=
  g.tr_hom (lisse_const S Unit) ha (mkGlobal a s hs) ()

@[simp] 
theorem tr_const (g : S.FPath p q) (I : Type*) [Finite I] :
    g.tr (lisse_const S I) = .refl _ := by
  ext i
  exact g.tr_global _ (global_const S i)

end Site.FPath

namespace Geom

open Site.FPath

variable (f : Geom R S) {p q r : R.pt}

/-- Action of a geometric map on finite paths. -/
def sendPath (g : R.FPath p q) : S.FPath (f p) (f q) where
  test t := g.tr (t.lisse.pull f)
  natural {_ _} k v := g.tr_hom _ _ (f.pullHom k) v

@[simp] 
theorem sendPath_tr (g : R.FPath p q) (ha : a.Lisse) :
    (f.sendPath g).tr ha = g.tr (ha.pull f) := by
  ext v
  apply (ha.model.equiv (f q)).injective
  simp only [Site.FPath.tr, sendPath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact g.tr_map (ha.pull f) (ha.model.test.lisse.pull f) (f.pull_map ha.model.to_map) v

@[simp] 
theorem sendPath_refl (p : R.pt) : f.sendPath (.refl p) = .refl _ := by apply Site.FPath.ext; intros; simp

@[simp] 
theorem sendPath_symm (g : R.FPath p q) :
    f.sendPath g.symm = (f.sendPath g).symm := by apply Site.FPath.ext; intros; simp

theorem sendPath_trans (g : R.FPath p q) (h : R.FPath q r) :
    f.sendPath (g.trans h) = (f.sendPath g).trans (f.sendPath h) := by apply Site.FPath.ext; intros; simp

theorem sendPath_comp {T : Site} (e : Geom S T) (g : R.FPath p q) :
    (e.comp f).sendPath g = e.sendPath (f.sendPath g) := by
  apply Site.FPath.ext
  intros
  erw [sendPath_tr, sendPath_tr, sendPath_tr]
  exact g.tr_congr (e.pull_comp f _) _ _

theorem sendPath_id (g : R.FPath p q) : (id R).sendPath g = g := by
  apply Site.FPath.ext
  intros
  rw [sendPath_tr]
  exact g.tr_congr (pull_id _) _ _

end Geom

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Lisse.Paths
section

/-!
# Existence of finite paths; local realization on frames

Finite paths are choices of equivalences on finite local systems,
subject to naturality constraints. We give them their profinite topology.
The key existence lemma is that frames on sufficiently fine charts can
be realized simultaneously on any finite set of tests by actual paths.
For simplicity we prove the version for a preconnected site.

Hence Galois theory on a preconnected site:
* finite paths exist (`nonempty`);
* monodromy fully faithful (`exists_map`, `map_unique`);
* every continuous finite action realized (`realize`, `realize_tr`);
* separation of closed subgroups by fixed vectors (`mem_closure_of_fixed`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Topology

variable {S : Site} {p q r : S.pt}

namespace Site

namespace FPath

-- For the internal topology arguments we use the discrete topology on
-- equivalences of finite ordinals.
local instance (a b : ℕ) : TopologicalSpace (Fin a ≃ Fin b) := ⊥
local instance (a b : ℕ) : DiscreteTopology (Fin a ≃ Fin b) := ⟨rfl⟩

abbrev Space (p q : S.pt) := ∀ t : FTest S, t.obj p ≃ t.obj q

/-- One naturality test. -/
structure Condition (S : Site) where
  a : FTest S
  b : FTest S
  f : a.sheets.Hom b.sheets

namespace Condition

def Holds (c : Condition S) (g : Space p q) : Prop :=
  ∀ i, g c.b (c.f p i) = c.f q (g c.a i)

theorem Holds.trans {c : Condition S} {g : Space p q} {h : Space q r}
    (hg : c.Holds g) (hh : c.Holds h) :
    c.Holds (fun t => (g t).trans (h t)) := by
  intro i; unfold Holds at hg hh; simp only [Equiv.trans_apply, hg, hh]

theorem Holds.symm {c : Condition S} {g : Space p q} (hg : c.Holds g) :
    c.Holds (fun t => (g t).symm) := by
  intro i; dsimp; rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]

theorem holds (c : Condition S) (g : S.FPath p q) : c.Holds g.test :=
  g.natural c.f

theorem closed (c : Condition S) : IsClosed {g : Space p q | c.Holds g} :=
  have h : Continuous (fun g : Space p q => (g c.a, g c.b)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  (isClosed_discrete {z : (c.a.obj p ≃ c.a.obj q) × (c.b.obj p ≃ c.b.obj q) |
    ∀ i, z.2 (c.f p i) = c.f q (z.1 i)}).preimage h

end Condition

theorem mem_range_test (g : Space p q) : g ∈ Set.range test ↔ ∀ c : Condition S, c.Holds g := by
  constructor
  · rintro ⟨h, rfl⟩ c; exact c.holds h
  · intro h
    exact ⟨⟨g, fun {t u} f => h ⟨t, u, f⟩⟩, rfl⟩

instance : TopologicalSpace (S.FPath p q) :=
  .induced test inferInstance

theorem closedEmbedding_test : IsClosedEmbedding (test : S.FPath p q → _) :=
  ⟨⟨⟨rfl⟩, fun _ _ e => test_ext (congr_fun e)⟩, by
    rw [show Set.range test = {g : Space p q | ∀ c : Condition S, c.Holds g} from
      Set.ext mem_range_test, Set.ofPred_forall]; exact isClosed_iInter Condition.closed⟩

instance : CompactSpace (S.FPath p q) := closedEmbedding_test.compactSpace
instance : T2Space (S.FPath p q) := closedEmbedding_test.isEmbedding.t2Space

theorem locallyConstant_test (t : FTest S) : IsLocallyConstant (fun g : S.FPath p q => g.test t) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply _).comp closedEmbedding_test.continuous)

theorem continuous_of_test {X : Type*} [TopologicalSpace X] {f : X → S.FPath p q}
    (h : ∀ t, IsLocallyConstant fun x => (f x).test t) : Continuous f :=
  closedEmbedding_test.isInducing.continuous_iff.mpr
    (continuous_pi fun t => (h t).continuous)

theorem locallyConstant_tr {A : S.pt → Type*} {a : Sheets A} (ha : a.Lisse) :
    IsLocallyConstant (fun g : S.FPath p q => g.tr ha) :=
  (locallyConstant_test ha.model.test).comp fun e =>
    (ha.model.equiv p).trans (e.trans (ha.model.equiv q).symm)

theorem continuous_symm : Continuous (FPath.symm : S.FPath p q → _) :=
  continuous_of_test fun t => (locallyConstant_test t).comp Equiv.symm

theorem continuous_trans :
    Continuous (fun z : S.FPath p q × S.FPath q r => z.1.trans z.2) :=
  continuous_of_test fun t =>
    (((locallyConstant_test t).comp_continuous continuous_fst).prodMk
      ((locallyConstant_test t).comp_continuous continuous_snd)).comp fun z => z.1.trans z.2

instance : IsTopologicalGroup (S.FPath p p) where
  continuous_inv := continuous_symm
  continuous_mul := continuous_trans.comp continuous_swap

theorem pathContinuous {T : Site} (f : Geom S T) :
    Continuous (f.sendPath : S.FPath p q → _) :=
  continuous_of_test fun t => locallyConstant_tr (t.lisse.pull f)

/-- Compactness principle: a condition on all paths which is open in test space
can be guaranteed with only finitely many naturality constraints. -/
theorem finite_control {U : Set (Space p q)} (ho : IsOpen U)
    (h : ∀ g : S.FPath p q, g.test ∈ U) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) → g ∈ U := by
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    _ Condition.closed (by
      rw [Set.disjoint_left]
      intro g hg hc
      obtain ⟨k, rfl⟩ := (mem_range_test _).mpr (Set.mem_iInter.mp hc)
      exact hg (h k))
  exact ⟨s, fun g hg => by
    by_contra hn
    exact Set.disjoint_left.mp hs hn (Set.mem_iInter₂.mpr hg)⟩

/-- Control the effect on finitely many tests. -/
theorem finite_control_test (p q : S.pt) (ts : Finset (FTest S)) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) →
      ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t := by
  refine finite_control (U := {g | ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t})
    ?_ (fun k => ⟨k, fun _ _ => rfl⟩)
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun k => ?_
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ =>
    (isOpen_discrete {_}).preimage (continuous_apply _)

open Sheets

theorem nonempty_space (h : S.Preconnected) (p q : S.pt) : Nonempty (Space p q) := by
  refine Classical.nonempty_pi.mpr fun t => ?_
  let P r := Nonempty (t.obj p ≃ t.obj r)
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, e, -⟩ := t.isLocal.frame r
    exact ⟨U, x, fun _ y => ⟨Nonempty.map (·.trans (e _ y)), Nonempty.map (·.trans (e _ y).symm)⟩⟩
  exact (h this p q).mp ⟨.refl _⟩

theorem partial_frames (h : S.Preconnected) (p : S.pt)
    (s : Finset (Condition S)) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (_ : S.ptOver U p) (g : ∀ q, S.ptOver U q → Space p q),
      (∀ q y, ∀ c ∈ s, c.Holds (g q y)) ∧
      (∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => g q y t i)) := by
  classical
  let js := (s.image Condition.a ∪ s.image Condition.b) ∪ ts
  obtain ⟨U, x, e, he⟩ := family_frame (fun t : js => t.val.isLocal) p
  let g (q) (y : S.ptOver U q) : Space p q :=
    fun t => if ht : t ∈ js then e ⟨t, ht⟩ q y else (nonempty_space h p q).some t
  have hg (t : FTest S) (ht : t ∈ js) i :
      t.sheets.Good (fun q y => g q y t i) := by
    simpa only [g, dite_eq_left ht] using (e ⟨t, ht⟩).good i
  have : Near x (fun q y => ∀ c : s, c.val.Holds (g q y)) := by
    apply Near.all
    rintro ⟨c, hc⟩
    have ha : c.a ∈ js := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    have hb : c.b ∈ js := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    show Near x (fun q y => ∀ _, _)
    apply Near.all
    intro i
    exact (hg _ hb _).near_eq (c.f.map (hg _ ha i)) (by simp [g, ha, hb, he])
  obtain ⟨V, y, f, -, h'⟩ := this
  exact ⟨V, y, fun q z => g q (S.map f q z), fun q z c hc => h' q z ⟨c, hc⟩,
    fun _ ht i => (hg _ (Finset.mem_union_right _ ht) i).res f⟩

theorem nonempty (h : S.Preconnected) (p q : S.pt) : Nonempty (S.FPath p q) := by
  obtain ⟨s, hs⟩ := finite_control_test p q ∅
  let P r := ∃ g : Space p r, ∀ c ∈ s, c.Holds g
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, g, hg, -⟩ := partial_frames h r s ∅
    exact ⟨U, x, fun u y =>
      ⟨fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc)⟩,
       fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc).symm⟩⟩⟩
  obtain ⟨g, hg⟩ := (h this p q).mp ⟨fun _ => .refl _, fun _ _ _ => rfl⟩
  exact (hs g hg).nonempty

/-- Simultaneously frame finitely many tests by actual paths. -/
theorem frames (h : S.Preconnected) (p : S.pt) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (k : ∀ q, S.ptOver U q → S.FPath p q),
      k p x = .refl p ∧
      ∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => (k q y).test t i) := by
  obtain ⟨s, hs⟩ := finite_control_test p p ts
  obtain ⟨U, x, g, hc, hg⟩ := partial_frames h p s ts
  have (q) (y : S.ptOver U q) : ∃ k : S.FPath p q, ∀ t ∈ ts, k.test t = g q y t := by
    obtain ⟨l⟩ := nonempty h p q
    obtain ⟨k, hk⟩ := hs _ fun c hcs => (hc q y c hcs).trans (c.holds l.symm)
    exact ⟨k.trans l, fun t ht => by
      simp [FPath.trans, ← hk t ht, FPath.symm, Equiv.trans_assoc]⟩
  choose k hk using this
  exact ⟨U, x, fun q y => (k p x).symm.trans (k q y), symm_trans _,
    fun t ht i => (hg t ht ((k p x).symm.test t i)).congr
      (fun q y => by simp [FPath.trans, hk q y t ht])⟩

/-- A family of paths around p. -/
structure Web (p : S.pt) where
  U : S.Obj
  x : S.ptOver U p
  path (q : S.pt) (y : S.ptOver U q) : S.FPath p q
  here : path p x = .refl p

variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}

def Web.Frames (w : Web p) (ha : a.Lisse) :=
  ∀ i, a.Good (fun q y => (w.path q y).tr ha i)

theorem Web.frames_of_test (w : Web p) (ha : a.Lisse)
    (hw : ∀ j, ha.model.test.sheets.Good (fun q y => (w.path q y).test ha.model.test j)) :
    w.Frames ha :=
  fun i => ha.model.from_map (hw (ha.model.equiv p i))

theorem frame (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) : ∃ w : Web p, w.Frames ha := by
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp))⟩

theorem frame_pair (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) (hb : b.Lisse) :
    ∃ w : Web p, w.Frames ha ∧ w.Frames hb := by
  classical
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test, hb.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp)),
    Web.frames_of_test _ _ (hk _ (by simp))⟩

theorem Web.Frames.local_move {w : Web p} {ha : a.Lisse} (hw : w.Frames ha)
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) :
    ∃ (V : S.Obj) (z : S.ptOver V p) (f : V ⟶ w.U) (g : V ⟶ U),
      S.map g p z = y ∧ S.map f p z = w.x ∧
      ∀ q t, (w.path q (S.map f q t)).tr ha (s p y) = s q (S.map g q t) := by
  obtain ⟨V, z, f, g, hz, hz'⟩ := S.refine_pair w.x y
  obtain ⟨W, v, i, rfl, hi⟩ := a.local_eq ((hw (s p y)).res f) (hs.res g) z
    (by simp [hz, hz', w.here])
  exact ⟨W, v, i ≫ f, i ≫ g, by simpa, by simpa, by simpa⟩

/-- Full faithfulness of the local-system representation on the path groupoid. -/
theorem map_of_tr (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p}
    (hf : ∀ p q (k : S.FPath p q) i, k.tr hb (f p i) = f q (k.tr ha i)) :
    a.Map b f :=
  fun _ s hs => b.locality fun p y => by
    obtain ⟨w, wa, wb⟩ := frame_pair h p ha hb
    obtain ⟨V, z, g, l, hz, -, e⟩ := wa.local_move hs y
    exact ⟨V, z, l, hz, ((wb (f p (s p y))).res g).congr fun q t => by rw [hf, e]⟩

theorem exists_map (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    (f : A p → B p) (hf : ∀ k : S.FPath p p, ∀ i, k.tr hb (f i) = f (k.tr ha i)) :
    ∃ g : ∀ p, A p → B p, a.Map b g ∧ g p = f := by
  let k := fun q => (nonempty h p q).some
  let g q v := (k q).tr hb (f (((k q).tr ha).symm v))
  have e (q) (l : S.FPath p q) (i) : g q (l.tr ha i) = l.tr hb (f i) := by
    apply ((k q).tr hb).symm.injective
    simpa [g] using (hf (l.trans (k q).symm) i).symm
  refine ⟨g, map_of_tr h ha hb fun q r l v => ?_,
    funext fun i => by simpa using e p (.refl _) i⟩
  obtain ⟨i, rfl⟩ := ((k q).tr ha).surjective v
  rw [e]
  simpa using (e r ((k q).trans l) i).symm

theorem map_unique (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f g : ∀ p, A p → B p} (hf : a.Map b f) (hg : a.Map b g) (hfg : f p = g p) :
    f = g := by
  funext q v
  obtain ⟨k⟩ := nonempty h p q
  obtain ⟨i, rfl⟩ := (k.tr ha).surjective v
  rw [← k.tr_map ha hb hf, hfg, k.tr_map ha hb hg]

theorem global_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {s : ∀ p, A p} (hs : ∀ p q (k : S.FPath p q), k.tr ha (s p) = s q) :
    a.Global s :=
  (map_of_tr h (lisse_const S Unit) ha (f := fun p _ => s p)
    (fun p q k _ => hs p q k)).global (global_const S ())

theorem global_of_fixed (h : S.Preconnected) (ha : a.Lisse)
    (v : A p) (hv : ∀ k : S.FPath p p, k.tr ha v = v) :
    ∃ s, a.Global s ∧ s p = v := by
  obtain ⟨_, hm, he⟩ := exists_map (p := p) h (lisse_const S Unit) ha (fun _ => v) (fun k _ => hv k)
  exact ⟨_, hm.global (global_const S ()), congr_fun he ()⟩

/-- Monodromy on a finite local system. -/
def action (ha : a.Lisse) (p : S.pt) : S.FPath p p →* Equiv.Perm (A p) where
  toFun k := k.tr ha
  map_one' := tr_refl p ha
  map_mul' k l := tr_trans l k ha

theorem locallyConstant_action (ha : a.Lisse) (p : S.pt) : IsLocallyConstant (action ha p) :=
  locallyConstant_tr ha

/-- The topology can be tested with one element of one fiber at a time. -/
theorem nhds_basis {U : Set (S.FPath p q)} (k : S.FPath p q) (hU : U ∈ 𝓝 k) :
    ∃ (t : FTest S) (v : t.obj p), ∀ l : S.FPath p q,
      l.tr t.lisse v = k.tr t.lisse v → l ∈ U := by
  obtain ⟨V, hv, ho, hk⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, u, hu, hw⟩ := isOpen_pi_iff.mp hw k.test hk
  let J := Σ t : I, t.val.obj p
  let d := fun j : J => j.1.val
  let c := pi fun j => (d j).sheets
  have hc : c.Lisse := Lisse.pi fun j => (d j).lisse
  let v := fun j : J => j.2
  refine ⟨hc.model.test, hc.model.equiv p v, fun l hl => hv (hw fun t ht => ?_)⟩
  rw [tr_map l hc _ hc.model.to_map, tr_map k hc _ hc.model.to_map] at hl
  have e := (hc.model.equiv q).injective hl
  suffices l.test t = k.test t from this.symm ▸ (hu t ht).2
  rw [tr_pi l (fun j => (d j).lisse), tr_pi k (fun j => (d j).lisse)] at e
  ext i : 1
  simpa [d, v, tr_test] using congr_fun e ⟨⟨t, ht⟩, i⟩

theorem near_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i))
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) (hy : P p (s p y)) :
    Near y (fun q z => P q (s q z)) := by
  obtain ⟨w, hw⟩ := frame h p ha
  obtain ⟨V, v, f, g, ev, -, hh⟩ := hw.local_move hs y
  exact ⟨V, v, g, ev,
    fun q z => by dsimp; exact (hh q z) ▸ hP p q (w.path q _) _ hy⟩

theorem exists_lisse_sub (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i)) :
    ∃ b : Sheets (fun p => Subtype (P p)), b.Lisse ∧ b.Map a (fun _ => Subtype.val) := by
  have ho : a.Open P := fun _ _ hs _ => near_of_tr h ha hP hs
  have iff (p q) (k : S.FPath p q) (i) : P p i ↔ P q (k.tr ha i) :=
    ⟨hP p q k i, fun hi => by simpa using hP q p k.symm _ hi⟩
  have := ha.finite
  refine ⟨ho.sub, ⟨fun p => ?_, fun _ => inferInstance⟩, ho.map_val⟩
  obtain ⟨w, hw⟩ := frame h p ha
  exact ⟨w.U, w.x, fun q y => ((w.path q y).tr ha).subtypeEquiv (iff p q _),
    fun i => hw i.val⟩

theorem exists_lisse_quotient (h : S.Preconnected) (ha : a.Lisse)
    (f : ∀ p, A p → B p) (hf : ∀ p, Function.Surjective (f p))
    (tr' : ∀ {p q}, S.FPath p q → B p ≃ B q)
    (he : ∀ p q (k : S.FPath p q) i, f q (k.tr ha i) = tr' k (f p i)) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, a.Map b f ∧
      ∀ p q (k : S.FPath p q), k.tr hb = tr' k := by
  have hop : a.KernelPairOpen f := fun _ _ _ hs ht _ y hy =>
    near_of_tr h (ha.prod ha) (P := fun p z => f p z.1 = f p z.2) (by
      intro p q k i hi
      rw [tr_prod k ha ha]
      change f q (k.tr ha _) = f q (k.tr ha _)
      rw [he, he, hi]) (hs.pair ht) y hy
  let b := a.quotient f hop hf
  have hm : a.Map b f := map_quotient hop hf
  have := ha.finite
  have hb : b.Lisse := by
    refine ⟨fun p => ?_, fun q => Finite.of_surjective _ (hf q)⟩
    obtain ⟨w, hw⟩ := frame h p ha
    refine ⟨w.U, w.x, fun q y => tr' (w.path q y), fun i => ?_⟩
    obtain ⟨v, rfl⟩ := hf p i
    exact (hm (hw v)).congr fun q y => he ..
  exact ⟨b, hb, hm, fun p q k => by
    ext v
    obtain ⟨i, rfl⟩ := hf p v
    rw [tr_map k ha hb hm, he]⟩

/-- Realize given finite transport on given fibers as monodromy. -/
theorem realize_tr (h : S.Preconnected) (p : S.pt) [Finite (B p)]
    (tr' : ∀ {q r}, S.FPath q r → B q ≃ B r)
    (hid : ∀ q, tr' (.refl q) = .refl _)
    (ht : ∀ q r s (k : S.FPath q r) (l : S.FPath r s),
      tr' (k.trans l) = (tr' k).trans (tr' l))
    (hc : IsLocallyConstant fun k : S.FPath p p => tr' k) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, ∀ q r (k : S.FPath q r), k.tr hb = tr' k := by
  -- Find a single element with stabilizer acting trivially.
  obtain ⟨t, v, hv⟩ := nhds_basis (.refl p) ((hc {Equiv.refl _}).mem_nhds (hid p))
  have key (q) (k l : S.FPath p q) (e : k.tr t.lisse v = l.tr t.lisse v) :
      tr' k = tr' l := by
    have e' : tr' (k.trans l.symm) = Equiv.refl _ := hv _ (by simp [e])
    calc tr' k
        _ = tr' ((k.trans l.symm).trans l) := by simp [trans_assoc]
        _ = tr' l := by rw [ht, e', Equiv.refl_trans]
  -- Frames from the orbit trivialize the desired system.
  let P q (i : t.obj q) := ∃ k : S.FPath p q, k.tr t.lisse v = i
  obtain ⟨o, ho, hm⟩ := exists_lisse_sub h t.lisse (P := P) (by
    rintro q r l i ⟨k, rfl⟩
    exact ⟨k.trans l, by simp⟩)
  choose k hk using (fun q (i : Subtype (P q)) => show ∃ _, _ from i.property)
  let f q (z : Subtype (P q) × B p) := tr' (k q z.1) z.2
  have hf (q) : Function.Surjective (f q) := by
    obtain ⟨l⟩ := nonempty h p q
    let i : Subtype (P q) := ⟨_, l, rfl⟩
    exact fun b => ⟨(i, _), (tr' (k q i)).apply_symm_apply b⟩
  obtain ⟨b, hb, -, e⟩ := exists_lisse_quotient h (ho.prod (lisse_const S (B p))) f hf tr' (by
    intro q r l z
    rw [tr_prod l ho (lisse_const S (B p)), tr_const]
    have : tr' (k r (l.tr ho z.1)) = tr' ((k q z.1).trans l) :=
      key r _ _ (by rw [hk, tr_trans, Equiv.trans_apply, hk]; exact (l.tr_map ho _ hm _).symm)
    rw [ht] at this
    exact DFunLike.congr_fun this z.2)
  exact ⟨b, hb, e⟩

/-- Every continuous finite action of the fundamental group is a monodromy. -/
theorem realize (h : S.Preconnected) {I : Type*} [Finite I]
    (act : S.FPath p p →* Equiv.Perm I) (hc : IsLocallyConstant act) :
    ∃ b : Sheets (fun _ : S.pt => I), ∃ hb : b.Lisse, ∀ k : S.FPath p p, k.tr hb = act k := by
  let r q := (nonempty h p q).some
  let l q := (r p).symm.trans (r q)
  let close {q s} (k : S.FPath q s) := (l q).trans (k.trans (l s).symm)
  have ce (k : S.FPath p p) : close k = k := by simp [close, l]; exact trans_refl k
  obtain ⟨b, hb, e⟩ := realize_tr h p (B := fun _ => I) (fun k => act (close k))
    (fun q => by simp [close]; exact map_one act)
    (fun q r s k g => by
      have : close (k.trans g) = close g * close k := by
        simp only [mul_def, close, trans_assoc]
        rw [← trans_assoc (l r).symm, symm_trans, refl_trans]
      rw [this, map_mul]; rfl)
    (by simpa only [ce])
  exact ⟨b, hb, fun k => by rw [e, ce]⟩

/-- Separation of closed subgroups by vectors in finite local systems. -/
theorem mem_closure_of_fixed (h : S.Preconnected) (H : Subgroup (S.FPath p p)) (k : S.FPath p p)
    (hk : ∀ (A : S.pt → Type) (a : Sheets A) (ha : a.Lisse) (v : A p),
      (∀ g ∈ H, g.tr ha v = v) → k.tr ha v = v) :
    k ∈ closure (H : Set (S.FPath p p)) := by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨t, v, hv⟩ := nhds_basis k hU
  let orbit (i : t.obj p) := ∃ l ∈ H, l.tr t.lisse v = i
  let act : S.FPath p p →* Equiv.Perm (t.obj p → Prop) :=
    { toFun := fun g => Equiv.arrowCongr (g.tr t.lisse) (.refl _)
      map_one' := by rw [one_def, tr_refl]; rfl
      map_mul' := by intros; rw [mul_def, tr_trans]; rfl }
  obtain ⟨b, hb, he⟩ := realize h act ((locallyConstant_tr t.lisse).comp
    fun e => Equiv.arrowCongr e (.refl _))
  have iff (g : S.FPath p p) :
      g.tr hb orbit = orbit ↔ ∀ i, orbit i ↔ orbit (g.tr t.lisse i) := by
    rw [he, funext_iff, ← (g.tr t.lisse).forall_congr_right]
    simp [act]

  have inv (g) (hg : g ∈ H) (i) (hi : orbit i) : orbit (tr g t.lisse i) := by
    obtain ⟨l, hl, rfl⟩ := hi
    exact ⟨g * l, H.mul_mem hg hl, by simp [mul_def]⟩
  have e := hk _ b hb orbit (fun g hg => (iff _).mpr fun i =>
    ⟨inv g hg i, fun hi => by simpa [inv_def] using inv _ (H.inv_mem hg) _ hi⟩)
  obtain ⟨g, hg, he⟩ := ((iff _).mp e v).mp ⟨1, H.one_mem, by simp [one_def]⟩
  exact ⟨g, hv g he, hg⟩

end FPath
end Site
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Geom
alias continuous_sendPath := Site.FPath.pathContinuous
end OAI.NumberTheory.Transcendence.Geom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.GermMap
section

/-!
# Morphism criterion using sufficiently many germs
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

lemma Sheets.map_of_enough_germs {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A p → B p}
    (h : ∀ p (t : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, t, e, ht, hm⟩ := h p (s p x)
  obtain ⟨W, z, i, j, hi, hj⟩ := S.refine_pair x y
  obtain ⟨W', z', k, hk, he⟩ := a.local_eq (ht.res j) (hs.res i) z (by simpa [hi, hj])
  exact ⟨W', z', k ≫ i, by simp [hk, hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩

lemma Geom.from_pull_enough_germs {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ p (t : A (f p)), ∃ (U : T.Obj) (x : T.ptOver U (f p)) (s : T.Fam A U),
      s (f p) x = t ∧ a.Good s ∧
      (f.over U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a).Map b m := by
  apply Sheets.map_of_enough_germs
  intro p t
  obtain ⟨U, x, s, e, hs, hm⟩ := h p t
  obtain ⟨V, y, u, hu, rfl⟩ := (f.over U).exists_good x
  exact ⟨V, y, _, e, f.pull_good hu hs, hm hu⟩

lemma Geom.from_pull_generate {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    (a : Sheets.Basis A) {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ {U : T.Obj} (s : T.Fam A U), a.Basic s →
      (f.over U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a.generate).Map b m := by
  apply Geom.from_pull_enough_germs
  intro p t
  obtain ⟨U, x, s, hs, e⟩ := a.exists_basic t
  exact ⟨_, x, s, e, a.good hs, h s hs⟩

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Deep.Lisse.Affine
section

/-!
# Lisse sheaves on the small étale site

Here we represent finite local systems over a connected affine scheme by
finite étale algebras (`Sheets.Lisse.represent`); conversely every finite
étale algebra gives a finite local system (`EtSite.lisse_sol`). We develop
the symbol for affine charts (`EtSite.affine`) and frames thereon.

For the related full faithfulness / Yoneda statements see also the APIs
on the étale site (`OAI.NumberTheory.Transcendence.Deep.Et`).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct

variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace OverPoint

/-- Geometric point specified by a ring map. -/
abbrev ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (Sp R).GeomPt := .of (Sp.map t)

/-- Affine evaluation at a geometric point. -/
def rv (x : (Sp R).GeomPt) : R →+* x.Ω := Sp.pre x.hom

variable (x : (Sp R).GeomPt)

@[simp] theorem map_rv : Sp.map x.rv = x.hom := Sp.map_pre _

@[simp] theorem rv_ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (ofRing t).rv = t := Sp.pre_map t

theorem rv_push (f : S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f := by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]

/-- underlying prime ideal. -/
def ps : PrimeSpectrum R := x.center

theorem ps_mem_basicOpen (r : R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, ps, center, ← map_rv]
  generalize (default : Sp x.Ω) = p
  let q : PrimeSpectrum x.Ω := p
  change x.rv r ∉ q.asIdeal ↔ _
  have h : q = ⟨⊥, inferInstance⟩ := Subsingleton.elim ..
  rw [h]; rfl

theorem ps_surjective : Function.Surjective (ps (R := R)) := center_surjective

end OverPoint

open OverPoint

theorem rv_ext_idem {s t : R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (h : ∀ x : (Sp R).GeomPt, x.rv s = x.rv t) : s = t := by
  suffices e : (⟨s, hs⟩ : {s : R // IsIdempotentElem s}) = ⟨t, ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x, rfl⟩ := ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)

namespace EtSite

theorem of_clopen {P : X.GeomPt → Prop} (h : (EtSite X).Clopen P) :
    ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s := by
  let s : Set X := {x | P (ofPoint x)}
  have key (x : X.GeomPt) : ∀ᶠ y in nhds x.center, P x ↔ y ∈ s := by
    obtain ⟨U, t, ht⟩ := h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s, And.symm ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x, y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)

theorem preconnected (X : Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected := by
  intro P h
  obtain ⟨s, hs, h⟩ := of_clopen h
  suffices ∀ x y, P x → P y from fun x y => ⟨this x y, this y x⟩
  rintro x y
  rw [h, h]
  intro hx
  rw [hs.eq_univ ⟨_, hx⟩]
  trivial

open scoped Classical in
theorem of_clopen_affine {P : (Sp R).GeomPt → Prop} (h : (EtSite (Sp R)).Clopen P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x.rv e = if P x then 1 else 0 := by
  obtain ⟨s, hs, h⟩ := of_clopen h
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R := R) hs
  refine ⟨e, he, fun x => ?_⟩
  have hh : P x ↔ x.rv e ≠ 0 := (h x).trans <| by
    change x.ps ∈ (s : Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh, H]

end EtSite

namespace Sheets

theorem IsLocal.clopen_eq {S : Site} {M : S.pt → Type*} {a : Sheets M}
    (ha : a.IsLocal) {s t : ∀ x, M x} (hs : a.Global s) (ht : a.Global t) :
    S.Clopen (fun x => s x = t x) := by
  intro x
  obtain ⟨U, y, e, he⟩ := ha.frame x
  have h := ((hs U).near_eq (e.good (s x)) (x := y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x := y) (by simp [he]))
  obtain ⟨V, z, f, -, h⟩ := h
  exact ⟨V, z, fun p w => by dsimp; rw [(h p w).1, (h p w).2, Equiv.apply_eq_iff_eq]⟩

end Sheets

namespace OverPoint

variable [Algebra R S]

def liftSol (x : (Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t := ⟨t.up.rv, fun r => by
    have h : t.up.rv.comp (algebraMap R S) = x.rv := by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp, map_rv, map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u := ⟨Sp.map u.toRingHom, by
    have h : u.toRingHom.comp (algebraMap R S) = x.rv := RingHom.ext u.commutes
    rw [← Sp.map_comp, h, map_rv]⟩
  left_inv t := Lift.ext t.up.map_rv
  right_inv u := Sol.ext (by have := DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)

end OverPoint

variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]

namespace Sol

variable {K : Type*} [CommRing K] [IsDomain K] {σ : R →+* K}

theorem pi_bijective : Function.Bijective
    (fun p : (i : I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)) := by
  classical
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h' (a : ∀ i, D i) : u (a i) = v (a j) := by
      have := DFunLike.congr_fun h a; exact this
    obtain rfl : i = j := by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    apply Sol.ext; intro a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f := Pi.evalRingHom D i
    have ker : RingHom.ker f ≤ RingHom.ker u.toRingHom := by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g := f.liftOfSurjective (Function.surjective_eval _) ⟨_, ker⟩
    have hg (a : ∀ i, D i) : g (a i) = u a := by
      have hh : g.comp f = u.toRingHom := RingHom.liftOfSurjective_comp ..
      have := DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i, g, fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩, Sol.ext hg⟩

def ofPi : (Σ i, Sol σ (D i)) ≃ Sol σ (∀ i, D i) :=
  Equiv.ofBijective _ pi_bijective

@[simp] 
theorem ofPi_symm_eval (i : I) (u : Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i, u⟩ :=
  ofPi.symm_apply_apply ⟨i, u⟩

end Sol

namespace EtSite

variable [Algebra R S]

theorem etale_iff : Etale (Sp.map (algebraMap R S)) ↔ Algebra.Etale R S :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap

variable [Algebra.Etale R S]

abbrev affine (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    (Sp R).EtChart :=
  ⟨Sp S, Sp.map (algebraMap R S), etale_iff.mpr inferInstance⟩

variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]

def affineMap (f : A →ₐ[R] B) : affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom, by
    change Sp.map f.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩

theorem liftSol_res {x : (Sp R).GeomPt} (u : x.Lift (affine R B).hom) (f : A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f := by
  have := DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this

theorem sp_etale : Etale (Sp.map (algebraMap R S)) := (affine R S).prop

local instance fieldb135p0 : OAI.projectionType (@sp_etale) := @sp_etale

theorem hasSol [Module.FaithfullyFlat R S] (x : (Sp R).GeomPt) : Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) x.ps)).map x.liftSol

end EtSite

namespace Sheets

open EtSite
local instance fieldb135p1 : OAI.projectionType (@sp_etale) := @sp_etale

variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]

/-- A section on an affine chart. -/
def AffGood (a : Sheets M) (s : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x) : Prop :=
  a.Good (U := affine R S) (fun x t => s x (x.liftSol t))

variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}

theorem AffGood.res (hs : a.AffGood s) (f : S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)

open scoped Classical in
/-- The locus where two sections agree. -/
theorem AffGood.equalizer (hs : a.AffGood s) (ht : a.AffGood t) (ha : a.IsLocal) :
    ∃ e : S, IsIdempotentElem e ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u e = if s x u = t x u then 1 else 0 := by
  let V := affine R S
  let f := OverSite.map (@Etale) EtField.sp V.hom
  have h {v : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x} (hv : a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e, he, H⟩ := of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e, he, fun x u => ?_⟩
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact H y

variable [∀ i, Algebra.Etale R (D i)]

theorem AffGood.pi {v : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x}
    (h : ∀ i, a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v := by
  apply a.locality
  intro x w
  obtain ⟨⟨i, u⟩, eq⟩ := Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y, rfl⟩ := x.liftSol.surjective u
  refine ⟨_, y, affineMap (Pi.evalAlgHom R D i), x.liftSol.injective
    ((liftSol_res _ _).trans eq), ?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm

theorem AffGood.glue (v : ∀ (i : I) (x : (Sp R).GeomPt), Sol x.rv (D i) → M x)
    (h : ∀ i, a.AffGood (v i)) :
    ∃ w : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x, a.AffGood w ∧
      ∀ i x u, w x (u.comp (Pi.evalAlgHom R D i)) = v i x u := by
  refine ⟨fun x u => (fun p : Σ i, Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u), ?_, ?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]

structure AffFrame (a : Sheets M) (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J : Type*) where
  equiv (x : (Sp R).GeomPt) (u : Sol x.rv S) : J ≃ M x
  good (i : J) : a.AffGood (fun x u => equiv x u i)

variable {J : Type*}

instance : CoeFun (a.AffFrame S J) (fun _ => ∀ x, Sol x.rv S → (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩

def Frame.affine (f : a.Frame (EtSite.affine R S) J) : a.AffFrame S J where
  equiv x u := f x (x.liftSol.symm u)
  good i := (f.good i).congr (fun _ _ => by simp)

def AffFrame.frame (f : a.AffFrame S J) : a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u), f.good⟩

def AffFrame.pi (f : ∀ i, a.AffFrame (D i) J) : a.AffFrame (∀ i, D i) J where
  equiv x u := (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j := AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])

private theorem affine_refinement (U : (Sp R).EtChart) (p : U.left) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C)
      (g : affine R C ⟶ U), p ∈ Set.range g.left := by
  suffices h : ∃ (C : CommRingCat) (f : Spec C ⟶ U.left), Etale f ∧ p ∈ Set.range f by
    obtain ⟨C, f, hf, hp⟩ := h
    let i : Sp C ⟶ U.left := f
    have : Etale i := hf
    let := (Sp.pre (i ≫ U.hom)).toAlgebra
    have w : i ≫ U.hom = Sp.map (algebraMap R C) := (Sp.map_pre _).symm
    have : Algebra.Etale R C := etale_iff.mp (w ▸ inferInstanceAs (Etale (i ≫ U.hom)))
    exact ⟨C, _, _, this, ⟨i, w⟩, hp⟩
  obtain ⟨i, hi⟩ := U.left.affineCover.exists_eq p
  have : Etale (U.left.affineCover.f i) := by infer_instance
  exact ⟨_, U.left.affineCover.f i, this, hi⟩

theorem IsLocal.affine_frame (ha : a.IsLocal)
    (e : ∀ x, Nonempty (J ≃ M x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S), Nonempty (a.AffFrame S J) := by
  have h (p : Sp R) :
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J) := by
    obtain ⟨x, rfl⟩ := center_surjective p
    obtain ⟨U, u, f, -⟩ := ha.frame x
    obtain ⟨C, _, _, _, g, y, hy⟩ := affine_refinement U u.up.center
    exact ⟨C, _, _, inferInstance, ⟨y, by rw [← g.w, Scheme.Hom.comp_apply, hy,
      Lift.apply_center_up]⟩, ⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i : t, C i, inferInstance, inferInstance, inferInstance, ?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective

  change Function.Surjective (affine R (∀ i : t, C i)).hom
  intro p
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g := affineMap (Pi.evalAlgHom R (fun i : t => C i) ⟨i, hi⟩)
  exact ⟨g.left y, by rw [← Scheme.Hom.comp_apply, g.w]; exact hy⟩

theorem Lisse.affine_frame (ha : a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (n : ℕ), Nonempty (a.AffFrame S (Fin n)) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sp R))
  let x := ofPoint p
  have := ha.finite x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (M x)
  obtain ⟨S, _, _, _, _, h⟩ := ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S, _, _, _, inferInstance, n, h⟩

variable [Module.FaithfullyFlat R S]

theorem AffFrame.lisse [Finite J] (f : a.AffFrame S J) : a.Lisse where
  isLocal := .of_frames (fun x => ⟨_, x.liftSol.symm (hasSol x).some, _, ⟨f.frame⟩⟩)
  finite x := Finite.of_equiv J (f x (hasSol x).some)

theorem AffFrame.compare {N : (EtSite (Sp R)).pt → Type*} {b : Sheets N}
    (f : a.AffFrame S J) (g : b.AffFrame S J)
    (h : ∀ x u v i j, f x u i = f x v j → g x u i = g x v j) :
    ∃ m : ∀ x, M x ≃ N x, a.Map b (fun x => m x) := by
  let u (x : (Sp R).GeomPt) : Sol x.rv S := (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)), map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i, rfl⟩ := (f x (u x)).surjective w
  exact ⟨_, x.liftSol.symm (u x), _, by simp, f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩

end Sheets

namespace EtSite

/-- Sheaf represented by an étale algebra. -/
def sol (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S := EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)

variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]

theorem affGood_sol : (sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good

theorem map_sol_iff {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
    {f : ∀ x : (Sp R).GeomPt, Sol x.rv A → M x} :
    (sol R A).Map a f ↔ a.AffGood f := by
  refine ⟨fun h => h affGood_sol, fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_, x.liftSol.symm u, _, by simp, affGood_sol, h⟩

theorem map_sol_comp (f : A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)

end EtSite
namespace EtSite

variable [Algebra R A] [Algebra R S]
variable {K : Type*} [CommRing K] {σ τ : R →+* K}

/-- Change base map by definitional action on points. -/
def solCast (h : σ = τ) : Sol σ A ≃ Sol τ A where
  toFun x := x.ofEq h
  invFun x := x.ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl

def solEquiv (e : A ≃ₐ[R] S) : Sol σ S ≃ Sol σ A where
  toFun x := x.comp e.toAlgHom
  invFun x := x.comp e.symm.toAlgHom
  left_inv _ := Sol.ext (by simp)
  right_inv _ := Sol.ext (by simp)

def solPi [IsDomain K] : I ≃ Sol σ (I → R) :=
  Equiv.trans (β := Σ _i : I, Sol σ R)
    { toFun i := ⟨i, σ, fun _ => rfl⟩
      invFun := Sigma.fst
      left_inv _ := rfl
      right_inv := by rintro ⟨i, u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi

def ofSplit [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) (u : Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ := u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))

theorem ofSplit_apply [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S))
    (u : Sol σ S) (i : I) (a) :
    ofSplit e u i a = u (e (1 ⊗ₜ a) i) := rfl

variable [Algebra.Etale R A] [Algebra.Etale R S]

def splitFrame (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) :
    (sol R A).AffFrame S I where
  equiv _ u := ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight

theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h : Module.rankAtStalk (R := R) A = (Module.rankAtStalk A p : ℕ) := by
    ext q; simp only [Pi.natCast_apply, Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse

end EtSite

namespace EtSite

variable [Algebra R S]

theorem idem_ext {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u a = u b) : a = b :=
  rv_ext_idem ha hb fun y => h _ (OAI.NumberTheory.Transcendence.OverPoint.liftSol _ (y.taut _))

private theorem zero_cover {J : Type*} (e : J → S)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), ∃ i, u (e i) ≠ 0)
    (z : S) (hz : ∀ i, e i * z = 0) : z = 0 := by
  let K := LinearMap.ker (LinearMap.mulRight S z)
  have top : K = ⊤ := by
    by_contra hK
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨y, hy⟩ := ps_surjective ⟨P, inferInstance⟩
    have : ∃ i, y.rv (e i) ≠ 0 := h _ (liftSol _ (y.taut _))
    obtain ⟨i, hi⟩ := this
    rw [← y.ps_mem_basicOpen, hy, PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have : (1 : S) ∈ K := top ▸ trivial
  simpa using (show 1 * z = 0 from this)

end EtSite

end OAI.NumberTheory.Transcendence
end
end

/-!
### Descending the representing algebra

Look at the étale equivalence relation on a single affine chart D
presenting the sheaf. Represent it by the diagonal idempotent
E ∈ D ⊗ D. The descended algebra is the equalizer B ⊆ D.

Compute after base change to an affine frame S (faithfully flat).
This gives a finite family of maps dᵢ : D → S; restrict to B and
show this splits B after extending scalars to S. Indeed we get
point mass functions by evaluating E at these sections in the first
slot. These lie in S ⊗ B because flat tensor preserves equalizers.

See `Lisse.represent` for the resulting theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets

open AlgebraicGeometry TensorProduct EtSite
open scoped Classical

variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}

namespace Descend

open Algebra.TensorProduct (includeLeft includeRight)

structure Witness (τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x) where
  E : D ⊗[R] D
  idem : IsIdempotentElem E
  detect (x : (Sp R).GeomPt) (u : Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp ((includeLeft : D →ₐ[R] D ⊗[R] D))) = τ x (u.comp ((includeRight : D →ₐ[R] D ⊗[R] D))) then 1 else 0

  O : Type
  [ring : CommRing O]
  [algebra : Algebra R O]
  p : D →ₐ[R] O
  q : D →ₐ[R] O
  related (x : (Sp R).GeomPt) (u : Sol x.rv O) : τ x (u.comp p) = τ x (u.comp q)
  comm (z : D) (hz : p z = q z) : E * ((includeLeft : D →ₐ[R] D ⊗[R] D)) z = E * ((includeRight : D →ₐ[R] D ⊗[R] D)) z

variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}

theorem witness [Algebra.Etale R D] (ha : a.IsLocal) (hτ : a.AffGood τ) :
    Nonempty (Witness τ) := by
  have : Algebra.Etale R (D ⊗[R] D) := .comp _ D _
  obtain ⟨E, he, detect⟩ := (hτ.res ((includeLeft : D →ₐ[R] D ⊗[R] D))).equalizer (hτ.res ((includeRight : D →ₐ[R] D ⊗[R] D))) ha
  let g := IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E, he, detect, Localization.Away E, g.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)), g.comp ((includeRight : D →ₐ[R] D ⊗[R] D)), ?_, ?_⟩⟩
  · intro x u
    have h : IsUnit (g E) := IsLocalization.Away.algebraMap_isUnit E
    have h' : (u.comp g) E ≠ 0 := (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (ite_eq_right h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (((includeLeft : D →ₐ[R] D ⊗[R] D)) z) = algebraMap _ _ (((includeRight : D →ₐ[R] D ⊗[R] D)) z) at hz
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n, pow_succ', mul_assoc, mul_assoc, h]

namespace Witness

instance fieldb135p2 : OAI.projectionType (@ring) := @ring
instance fieldb135p3 : OAI.projectionType (@algebra) := @algebra

variable (W : Witness τ)

abbrev B := W.p.equalizer W.q

def diag (d : D →ₐ[R] S) : S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E

theorem idem_diag (d : D →ₐ[R] S) : IsIdempotentElem (W.diag d) := W.idem.map _

theorem diag_detect (d : D →ₐ[R] S) (x : (Sp R).GeomPt) (u : Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0 := by
  let v := u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁ : v.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)) = (u.comp includeLeft).comp d := by apply Sol.ext; intro; simp [v]
  have h₂ : v.comp ((includeRight : D →ₐ[R] D ⊗[R] D)) = u.comp includeRight := by apply Sol.ext; intro; simp [v]
  change v W.E = _
  simpa only [h₁, h₂] using W.detect x v

def inc : S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val

theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S := S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) W.B.val.toLinearMap
    Subtype.val_injective

theorem exists_inc_diag [Module.Flat R S] (d : D →ₐ[R] S) :
    ∃ z, W.inc z = W.diag d := by
  suffices h : Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z, hz⟩ := (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_, h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z, by have hh := congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R := R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f : D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0 := by
    let v := u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁ : v.comp includeLeft = u.comp includeLeft := by apply Sol.ext; intro; simp [v]
    have h₂ : v.comp includeRight = (u.comp includeRight).comp f := by apply Sol.ext; intro; simp [v]
    rw [← h₁, ← h₂]
    exact W.diag_detect d x v
  rw [H, H, W.related]

def eval (d : D →ₐ[R] S) : S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..

theorem diag_eval (d : D →ₐ[R] S) (z : S ⊗[R] W.B) :
    W.diag d * includeLeft (S := R) (eval d (W.inc z)) = W.diag d * W.inc z := by
  induction z with
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | tmul s b =>
    have h := congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul, map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b : D)) at h
    have h' := congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval, inc, mul_assoc, mul_comm (d b) s] using h'

variable {I : Type} [Finite I]

def splitMap (d : I → D →ₐ[R] S) : S ⊗[R] W.B →ₐ[S] (I → S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))

omit [Finite I] in
theorem splitMap_apply (d : I → D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z) := rfl

variable (d : I → D →ₐ[R] S)
  (hd : ∀ x (u : Sol x.rv S), Function.Bijective (fun i => τ x (u.comp (d i))))

include hd

omit [Finite I] in
theorem splitMap_injective [Module.Flat R S] : Function.Injective (W.splitMap d) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R := R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i, hi⟩ := (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i, by rw [diag_detect, ite_eq_left hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval, ← splitMap_apply, h]
    simp

omit [Finite I] in
theorem eval_diag (i j : I) : eval (d j) (W.diag (d i)) = if i = j then 1 else 0 := by
  apply idem_ext (R := R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v := u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁ : v.comp includeLeft = u := by apply Sol.ext; intro; simp [v, eval]
  have h₂ : v.comp includeRight = u.comp (d j) := by apply Sol.ext; intro; simp [v, eval]
  rw [diag_detect, h₁, h₂]
  have eq : τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq, apply_ite u, map_one, map_zero]

theorem splitMap_surjective [Module.Flat R S] : Function.Surjective (W.splitMap d) := by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i, t i • z i, funext fun j => ?_⟩
  simp only [map_sum, map_smul]
  simp [splitMap_apply, h, W.eval_diag d hd]

omit hd

theorem exists_tensor_pair {K : Type*} [CommRing K] {σ : R →+* K} (u : Sol σ S) (v : Sol σ D) :
    ∃ z : Sol σ (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v := by
  let := σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w := Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z : Sol (algebraMap R K) (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w, by apply Sol.ext; intro; simp [w], by apply Sol.ext; intro; simp [w]⟩

theorem desc {x : (Sp R).GeomPt} {u v : Sol x.rv D} (h : τ x u = τ x v) (b : W.B) :
    u b = v b := by
  obtain ⟨z, rfl, rfl⟩ := exists_tensor_pair u v
  have he : z W.E = 1 := by rw [W.detect, ite_eq_left h]
  have := congrArg z (W.comm b b.property)
  rw [map_mul, map_mul, he, one_mul, one_mul] at this
  exact this

end Witness

variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]

theorem represent {I : Type} [Finite I] (f : a.AffFrame S I)
    (hτ : a.AffGood τ) (d : I → D →ₐ[R] S)
    (hd : ∀ x u i, τ x (u.comp (d i)) = f x u i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨W⟩ := witness f.lisse.isLocal hτ
  have h (x) (u : Sol x.rv S) : Function.Bijective (fun i => τ x (u.comp (d i))) := by
    simp_rw [hd]; exact (f x u).bijective
  let e := AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have : Algebra.IsFiniteSplit S (S ⊗[R] W.B) := .of_algEquiv e.symm
  have : Module.Finite R W.B := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Algebra.Etale R W.B := .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b : W.B) : splitFrame e x u i b = u (d i b) := by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply, Witness.inc, Witness.eval]
  refine ⟨W.B, _, _, _, inferInstance, f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  apply Sol.ext; intro b
  rw [eval, eval]
  rw [← hd, ← hd] at eq
  exact W.desc eq b

end Descend

theorem Lisse.represent [ConnectedSpace (PrimeSpectrum R)] (ha : a.Lisse) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨S, _, _, _, _, n, ⟨f⟩⟩ := ha.affine_frame
  obtain ⟨τ, hτ, e⟩ := AffGood.glue (D := fun _ => S) _ f.good
  exact Descend.represent f hτ (Pi.evalAlgHom R _) (fun x u i => e i x u)

end OAI.NumberTheory.Transcendence.Sheets

namespace OAI.NumberTheory.Transcendence.Sol
alias exists_tensor_pair := Sheets.Descend.Witness.exists_tensor_pair
end OAI.NumberTheory.Transcendence.Sol

end
end

-- OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
section

/-!
# Étale Galois theory

Combining the abstract Galois theory of finite local systems with
their representability by finite étale covers on an affine scheme.
We also show a criterion for a finite étale algebra over the generic
fiber to extend to the base. As an application treated here, transport of
roots of units. Others (§§F,B,T): realizing packets with idempotent
markers on the measurement curve.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

namespace EtSite

abbrev spMap (σ : R →+* S) := map (Sp.map σ)

variable {σ : R →+* S} [Algebra R A]

/-- The fiber of a section. -/
def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm

@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl

local instance fieldb152p0 : OAI.projectionType (@sp_etale) := @sp_etale

theorem triangle (s : Sol σ A) :
    Sp.map s.toRingHom ≫ Sp.map (algebraMap R A) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)

theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : g ≫ Sp.map (algebraMap R A) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩

theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = x.hom ≫ Sp.map s.toRingHom := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]

variable [Algebra.Etale R A]

theorem ev_ext (s t : Sol σ A) (h : ∀ x, ev x s = ev x t) : s = t := by
  have hh : Sp.map s.toRingHom = Sp.map t.toRingHom := by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff, ← hom_ev, ← hom_ev, h]
  have he := DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he

theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..

theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).over (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩

variable [Algebra R B]

/-- Generic section. -/
def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩

theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y

theorem hom_ext (f g : A →ₐ[R] B)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), u.comp f = u.comp g) : f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))

theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩

omit [Algebra.Etale R A] in
def evalSelf (x : (Sp R).GeomPt) : Sol x.rv R := ⟨x.rv, fun _ => rfl⟩

theorem global_evalSelf : (sol R R).Global evalSelf := by
  -- Only one possible section
  have hu (x : (Sp R).GeomPt) (u : Sol x.rv R) : u = evalSelf x := Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_, _, _, e, s, hs, -⟩ := (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_, _, _, e, hs.congr (fun y _ => hu y _)⟩

theorem global_sol {s : ∀ x : (Sp R).GeomPt, Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f : A →ₐ[R] R, ∀ x, (evalSelf x).comp f = s x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := of_map (B := R) (f := fun x _ => s x) fun _ _ _ => h _
    exact ⟨f, fun x => hf x _⟩
  · rintro ⟨f, hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf

end EtSite

namespace EtSite

variable [Algebra R A]

/-- A square with A → B, over σ : R → S, pulls back affine solutions. -/
def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)

@[simp] 
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl

theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f) := by
  have w : CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have := DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this

variable [Algebra R S]

def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)

@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl

theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))

end EtSite

namespace Geom
variable {S T : Site}

def sendLoop (f : Geom S T) (x : S.pt) : S.FPath x x →* T.FPath (f x) (f x) where
  toFun := f.sendPath
  map_one' := f.sendPath_refl x
  map_mul' _ _ := f.sendPath_trans _ _

theorem continuous_sendLoop (f : Geom S T) (x : S.pt) : Continuous (f.sendLoop x) :=
  f.continuous_sendPath

end Geom

abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y

namespace Site.FPath

open EtSite

variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

/-- Monodromy on geometric solutions. -/
def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol

theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol

@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol

@[simp] 
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol

@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol

theorem trSol_ev (g : EtPath u v) (s : Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)

theorem trSol_evalSelf (g : EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf

theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s

variable [ConnectedSpace (PrimeSpectrum S)]

theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g : EtPath u v) (s : Sol u.rv B) (f : Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s

theorem trSol_tensor [Algebra R S] (g : EtPath u v) (s : Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s

end Site.FPath

namespace EtSite

open Site

variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}

theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _

theorem path_nonempty (x y : (Sp R).GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y

theorem realize {I : Type*} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩

variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

theorem fixed (s : Sol x.rv A) (h : ∀ g : EtPath x x, g.trSol s = s) :
    ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s := by
  obtain ⟨t, ht, e⟩ := FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f, hf⟩ := global_sol.mp ht
  exact ⟨f, (hf x).trans e⟩

variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]

theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩

theorem faithful (f g : A →ₐ[R] B) (h : ∀ s : Sol x.rv B, s.comp f = s.comp g) :
    f = g := by
  have := FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)

theorem full_iso (e : Sol x.rv B ≃ Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (e s) = e (g.trSol s)) :
    ∃ m : A ≃ₐ[R] B, ∀ s, s.comp m.toAlgHom = e s := by
  obtain ⟨f, hf⟩ := full e h
  obtain ⟨g, hg⟩ := full e.symm fun k s =>
    e.injective (by rw [← h, e.apply_symm_apply, e.apply_symm_apply])
  have fg : f.comp g = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg, hf, e.symm_apply_apply]

  have gf : g.comp f = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf, hg, e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf, hf⟩

theorem mem_closure (H : Subgroup (EtPath x x)) (k : EtPath x x)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) → k.trSol s = s) :
    k ∈ closure (H : Set (EtPath x x)) := by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  have eq (g : EtPath x x) : g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq, hv g hg]

theorem dense (H : Subgroup (EtPath x x))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) →
        ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s) :
    Dense (H : Set (EtPath x x)) := fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f, rfl⟩ := h A s hs
  rw [k.trSol_comp, k.trSol_evalSelf]

variable [ConnectedSpace (PrimeSpectrum S)]

theorem pull_fixed {σ : R →+* S} (y : (Sp S).GeomPt)
    (s : Sol (spMap σ y).rv A)
    (h : ∀ g : EtPath y y, ((spMap σ).sendPath g).trSol s = s) :
    ∃ t, ev y t = s := by
  simp only [FPath.trSol, Geom.sendPath_tr] at h
  obtain ⟨r, hr, rfl⟩ := FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t, ht⟩ := of_global hr
  exact ⟨t, ht y⟩

variable [Algebra R S]

theorem send_surjective (R : Type) [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
    [IsIntegrallyClosedIn R S] (y : (Sp S).GeomPt) :
    Function.Surjective ((spMap (algebraMap R S)).sendLoop y) := by
  intro k
  let H := (spMap (algebraMap R S)).sendLoop y
  change k ∈ Set.range H
  apply (isCompact_range ((spMap (algebraMap R S)).continuous_sendLoop y)).isClosed.closure_subset
  refine dense ((spMap (algebraMap R S)).sendLoop y).range ?_ k
  intro A _ _ _ _ s h
  obtain ⟨t, rfl⟩ := pull_fixed (σ := algebraMap R S) y s fun g => h _ ⟨g, rfl⟩
  let := t.toRingHom.toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun r => (t.commutes r).symm
  refine ⟨IsIntegralClosure.lift R R S, Sol.ext fun a => ?_⟩
  change (y.push (Sp.map (algebraMap R S))).rv (IsIntegralClosure.lift R R S a) = y.rv (t a)
  rw [rv_push, RingHom.comp_apply, IsIntegralClosure.algebraMap_lift]
  rfl

private theorem factor {G H I : Type*} [Group G] [Group H] [Group I]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hc : Continuous f) (hs : Function.Surjective f)
    (g : G →* I) (hg : IsLocallyConstant g) (hk : f.ker ≤ g.ker) :
    ∃ h : H →* I, IsLocallyConstant h ∧ ∀ x, h (f x) = g x := by
  let h := f.liftOfSurjective hs ⟨g, hk⟩
  have hf : h.comp f = g := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨h, fun s => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.mp ?_,
    DFunLike.congr_fun hf⟩
  change IsOpen ((h.comp f) ⁻¹' s)
  rw [hf]
  exact hg s

/-- Descent of a finite étale algebra along an integrally closed inclusion,
if its monodromy kills the kernel. -/
theorem descend [IsIntegrallyClosedIn R S] (y : (EtSite (Sp S)).pt)
    (C : Type) [CommRing C] [Algebra S C] [Algebra.Etale S C] [Module.Finite S C]
    (h : ∀ g : EtPath y y,
      (spMap (algebraMap R S)).sendPath g = 1 → g.trSol (A := C) = .refl _) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B),
      Nonempty (S ⊗[R] B ≃ₐ[S] C) := by
  have l : (sol S C).Lisse := lisse_sol
  have := l.finite y
  obtain ⟨act, hc, ha⟩ := factor _ (Geom.continuous_sendLoop ..)
    (send_surjective R y) _ (FPath.locallyConstant_action l y) (fun g hg => h g hg)
  obtain ⟨B, _, _, _, _, e, he⟩ := realize act hc
  let e' := e.trans (tensor R B y).symm
  have eq (g : EtPath y y) (s) : g.trSol (e' s) = e' (g.trSol s) := by
    apply (tensor R B y).injective
    rw [← g.trSol_tensor]
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply, he]
    rw [show (spMap _).sendPath g = (spMap _).sendLoop y g from rfl, ha]
    rfl
  obtain ⟨m, _⟩ := full_iso e' eq
  exact ⟨B, _, _, inferInstance, inferInstance, ⟨m⟩⟩

end EtSite

namespace EtSite

open scoped Classical
open Site

variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp

variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)

/-- To record an invariant zero/one value on pairs of geometric solutions on A and B,
the coefficients in a basis of A can be taken in B. -/
theorem transfer_idem {I : Type*} [Fintype I] (b : Module.Basis I R A)
    (P : Sol x.rv A → Sol x.rv B → Prop)
    (h : ∀ (g : EtPath x x) s t, P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c : I → B, IsIdempotentElem (∑ i, c i ⊗ₜ[R] b i) ∧
      ∀ y (g : EtPath x y) s t,
        ∑ i, g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0 := by
  have : Algebra.Etale R (B ⊗[R] A) := .comp _ B _
  have : Module.Finite R (B ⊗[R] A) := .trans B _
  obtain ⟨J, hJ, e⟩ := invariant_idem (fun z : Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp, ← g.trSol_comp]; exact h ..)
  let c := fun i => (b.baseChange B).repr J i
  have Jc : ∑ i, c i ⊗ₜ[R] b i = J := by
    simpa [c, smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c, by rw [Jc]; exact hJ, fun y g s t => ?_⟩
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair t s

  rw [← e y g z, g.trSol_comp, g.trSol_comp, ← Jc]
  simp [← map_mul]

end EtSite

/-- Kummer equation X^n = t for invertible n and t. -/

structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)

namespace EtRoot

open Polynomial EtSite

theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f, add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm

variable (P : EtRoot R)

def poly : R[X] := X ^ P.n - C P.t

theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne

theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit

abbrev Alg := AdjoinRoot P.poly

instance : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable

instance : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis

def root : P.Alg := AdjoinRoot.root P.poly

theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩

@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..

def equiv (σ : R →+* S) : Sol σ P.Alg ≃ {z : S // z ^ P.n = σ P.t} where
  toFun s := ⟨s P.root, by rw [← map_pow, root_pow, Sol.commutes]⟩
  invFun z := P.lift σ z z.property
  left_inv s := by
    let u := P.lift σ (s P.root) (by rw [← map_pow, root_pow, Sol.commutes])
    have : u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z := Subtype.ext (P.lift_root ..)

abbrev Roots (x : (EtSite (Sp R)).pt) := {z : x.Ω // z ^ P.n = x.rv P.t}

def base (σ : R →+* S) : EtRoot S :=
  ⟨P.n, P.ne, σ P.t, P.t_unit.map σ, by rw [← map_natCast σ]; exact P.n_unit.map σ⟩

variable [ConnectedSpace (PrimeSpectrum R)] {x y z : (EtSite (Sp R)).pt}

def tr (g : EtPath x y) : P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))

@[simp] theorem tr_refl : P.tr (.refl x) = .refl _ := by ext; simp [tr]
@[simp] theorem tr_trans (g : EtPath x y) (k : EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k) := by ext; simp [tr]

theorem locallyConstant_tr : IsLocallyConstant (P.tr (x := x) (y := y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))

/-- Graph of transport. -/
def Moves (g : EtPath x y) (u : x.Ω) (v : y.Ω) : Prop :=
  ∃ s : Sol x.rv P.Alg, u = s P.root ∧ v = g.trSol s P.root

theorem moves_tr (g : EtPath x y) (u : P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u, (P.lift_root _ _ u.2).symm, rfl⟩

variable {P} {g : EtPath x y} {u : x.Ω} {v : y.Ω}

theorem Moves.unique (h : P.Moves g u v) {v'} (h' : P.Moves g u v') : v = v' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨s', e, rfl⟩ := h'
  obtain rfl : s = s' := (P.equiv _).injective (Subtype.ext e)
  rfl

theorem Moves.eq_tr (h : P.Moves g u v) {t : P.Roots x} (ht : t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)

theorem moves_of_sol (P : EtRoot R) (g : EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol x.rv A) (a : A) (h : a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a) := by
  let f := Sol.equivAlgHom (P.lift _ a h)
  have e : f P.root = a := P.lift_root _ _ h
  exact ⟨s.comp f, by rw [Sol.comp_apply, e], by rw [g.trSol_comp, Sol.comp_apply, e]⟩

theorem Moves.pow (h : P.Moves g u v) (Q : EtRoot R) (k : ℕ)
    (hn : P.n = Q.n * k) (ht : P.t = Q.t) :
    Q.Moves g (u^k) (v^k) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [← map_pow, ← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul', ← hn, root_pow, ht])

theorem Moves.mul {Q : EtRoot R} (h : P.Moves g u v) {u' v'} (h' : Q.Moves g u' v')
    (L : EtRoot R) (hn : P.n = L.n) (hn' : Q.n = L.n) (ht : P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v') := by
  have : Algebra.Etale R (P.Alg ⊗[R] Q.Alg) := .comp _ P.Alg _
  have : Module.Finite R (P.Alg ⊗[R] Q.Alg) := .trans P.Alg _
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair s t
  rw [g.trSol_comp, g.trSol_comp, Sol.comp_apply, Sol.comp_apply, Sol.comp_apply,
    Sol.comp_apply, ← map_mul, ← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow, ← map_pow, ← map_pow, ← hn, P.root_pow, hn, ← hn', Q.root_pow,
      AlgHom.commutes, AlgHom.commutes, ← map_mul, ht])

theorem Moves.eq_refl {u v : x.Ω} (h : P.Moves (.refl x) u v) : u = v := by
  obtain ⟨s, rfl, rfl⟩ := h
  simp

variable (P) {x' y' : (EtSite (Sp S)).pt}

theorem moves_ev (σ : R →+* S) (g : EtPath x' y') (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h), by rw [ev_apply, lift_root], by rw [g.trSol_ev, ev_apply, lift_root]⟩

theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ : R →+* S) (g : EtPath x' y')
    {u v} (h : (P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v := by
  let Q := P.base σ
  let f := P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e : f P.root = Q.root := P.lift_root _ _ Q.root_pow
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨res f _ s, by rw [res_apply, e], by rw [g.trSol_res, res_apply, e]⟩

end EtRoot

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Lisse.TopPath
section

/-!
# Path transport for local systems

Local systems on a topological space are the sheaves whose total spaces are coverings.
Thus we have `Sheets.IsLocal.tr`, transport along paths, using the actual
monodromy of the covering. Also the map to finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open TopologicalSpace Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}

namespace Sheets

section Covering

variable {U : Opens X} {ι : Type*}

/-- A frame identifies the covering over an open with a product. -/
def Frame.homeo [TopologicalSpace ι] [DiscreteTopology ι] (e : a.Frame U ι) :
    (Total.base (a := a) ⁻¹' (U : Set X)) ≃ₜ U × ι where
  toFun z := (⟨z.1.base, z.2⟩, (e z.1.base ⟨z.2⟩).symm z.1.fiber)
  invFun p := ⟨⟨p.1, e p.1 ⟨p.1.prop⟩ p.2⟩, p.1.prop⟩
  left_inv := by intro z; simp
  right_inv := by intro p; simp
  continuous_invFun := continuous_prod_of_discrete_right.mpr fun i =>
    (e.good i).continuous_graph.subtype_mk _
  continuous_toFun := by
    refine (((Total.continuous_base a).comp continuous_subtype_val).subtype_mk _).prodMk ?_
    apply IsLocallyConstant.continuous
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    convert (e.good i).isOpen_range_graph.preimage continuous_subtype_val using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_range_graph, Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨⟨z.prop⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

theorem IsLocal.covering (ha : a.IsLocal) :
    IsCoveringMap (Total.base (a := a)) := by
  intro x
  obtain ⟨U, hx, e, -⟩ := ha.frame x
  let : TopologicalSpace (A x) := ⊥
  have : DiscreteTopology (A x) := ⟨rfl⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A x)
    ⟨this, U, hx.down, U.isOpen, U.isOpen.preimage (Total.continuous_base _), e.homeo, fun _ => rfl⟩

theorem isLocal_ofFiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p) :
    (ofFiber hp.isLocalHomeomorph).IsLocal := by
  intro x
  obtain ⟨-, U, hx, ho, -, e, he⟩ := hp x
  have hs z : p (e.symm z) = z.1 := by rw [← he, e.apply_symm_apply]
  exact ⟨⟨U, ho⟩, ⟨hx⟩, fun y hy =>
    { toFun := fun z => ⟨e.symm (⟨y, hy.down⟩, z), hs _⟩
      invFun := fun z => (e ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩).2
      left_inv := by intro; simp
      right_inv := by
        intro z
        let z' : p ⁻¹' U := ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩
        have : (e z').1 = ⟨y, hy.down⟩ := Subtype.ext ((he z').trans z.prop)
        apply Subtype.ext
        change (e.symm (_, (e z').2)).val = z'.val
        rw [← this, Prod.mk.eta, e.symm_apply_apply] },
    fun z => continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
theorem isLocal_iff : a.IsLocal ↔ IsCoveringMap (Total.base (a := a)) := by
  refine ⟨IsLocal.covering, fun h => (isLocal_ofFiber h).of_map
    (fun x => (Total.fiberEquiv a x).symm) ?_⟩
  intro U s hs
  rw [good_iff_continuous_graph]
  change Continuous _ at hs
  refine hs.congr fun x => ?_
  exact congrArg Subtype.val ((Total.fiberEquiv a x).apply_symm_apply _).symm

end Covering

namespace IsLocal

open scoped unitInterval

variable {x y z : X}

/-- Transport a local system along a path. -/
def tr (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : A x ≃ A y :=
  (Total.fiberEquiv a x).trans
    ((Equiv.ofBijective _ (ha.covering.monodromy_bijective g)).trans (Total.fiberEquiv a y).symm)

theorem tr_eq (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) (v : A x) :
    Total.fiberEquiv a y (ha.tr g v) = ha.covering.monodromy g (Total.fiberEquiv a x v) :=
  (Total.fiberEquiv a y).apply_symm_apply _

@[simp] 
theorem tr_refl (ha : a.IsLocal) (x : X) : ha.tr (.refl x) = .refl _ := by
  ext
  apply (Total.fiberEquiv a x).injective
  rw [tr_eq, ha.covering.monodromy_refl]
  rfl

@[simp] 
theorem tr_trans (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) (h : (Path.Homotopic.Quotient) y z) :
    ha.tr (g.trans h) = (ha.tr g).trans (ha.tr h) := by
  ext
  apply (Total.fiberEquiv a z).injective
  erw [Equiv.trans_apply, tr_eq, tr_eq, tr_eq, ha.covering.monodromy_trans_apply] <;> exact ha

@[simp] 
theorem tr_symm (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : ha.tr g.symm = (ha.tr g).symm := by
  ext
  apply (ha.tr g).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← tr_trans]
  simp

theorem tr_iff (ha : a.IsLocal) {g : Path x y} {v : A x} {w : A y} :
    ha.tr (.mk g) v = w ↔
      ∃ l : I → a.Total, Continuous l ∧ (∀ t, (l t).base = g t) ∧
        l 0 = ⟨x, v⟩ ∧ l 1 = ⟨y, w⟩ := by
  rw [← (Total.fiberEquiv a y).injective.eq_iff, Subtype.ext_iff, tr_eq]
  refine (exists_eq_left (a' := ⇑(ha.covering.liftPath g ⟨x,v⟩ g.source))
    (p := fun l => l 1 = ⟨y, w⟩)).symm.trans ?_
  exact exists_congr fun l => by rw [IsCoveringMap.eq_liftPath_iff, and_assoc, and_assoc, funext_iff]; rfl

theorem tr_map (ha : a.IsLocal) (hb : b.IsLocal)
    {f : ∀ x, A x → B x} (hf : a.Map b f)
    (g : (Path.Homotopic.Quotient) x y) (v : A x) : hb.tr g (f x v) = f y (ha.tr g v) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  obtain ⟨l, hl, he, h0, h1⟩ := ha.tr_iff.mp (Eq.refl (ha.tr (.mk g) v))
  exact hb.tr_iff.mpr ⟨_, (map_iff_continuous.mp hf).comp hl, he,
    congrArg (Total.map f) h0, congrArg (Total.map f) h1⟩

theorem tr_pull {x y : Y} (ha : a.IsLocal) (f : C(Y, X))
    (h : ((TopSite.map f).pullSheets a).IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    h.tr g = ha.tr (g.map f) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  ext v
  obtain ⟨l, hl, he, h0, h1⟩ := h.tr_iff.mp (Eq.refl (h.tr (.mk g) v))
  refine (ha.tr_iff.mpr ?_).symm

  exact ⟨_, (Total.continuous_pullProj f).comp hl, fun t => congrArg f (he t),
    congrArg (Total.pullProj f) h0, congrArg (Total.pullProj f) h1⟩

theorem tr_global (ha : a.IsLocal) {s : ∀ x, A x} (hs : a.Global s)
    (g : (Path.Homotopic.Quotient) x y) : ha.tr g (s x) = s y := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  exact ha.tr_iff.mpr ⟨_, (global_iff_continuous.mp hs).comp g.continuous, fun _ => rfl,
    by rw [Function.comp_apply, g.source], by rw [Function.comp_apply, g.target]⟩

theorem tr_good (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U} (hs : a.Good s)
    (g : Path x y) (hg : ∀ t, g t ∈ U) (hx hy) : ha.tr (.mk g) (s x hx) = s y hy := by
  exact ha.tr_iff.mpr ⟨_, hs.continuous_graph.comp (g.continuous.subtype_mk hg), fun _ => rfl,
    congrArg (a.graph s) (show (⟨g 0, hg 0⟩ : U) = ⟨x, hx.down⟩ from Subtype.ext g.source),
    congrArg (a.graph s) (show (⟨g 1, hg 1⟩ : U) = ⟨y, hy.down⟩ from Subtype.ext g.target)⟩

theorem tr_of_fiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p)
    (g : (Path.Homotopic.Quotient) x y) (v : {z // p z = x}) :
    (isLocal_ofFiber hp).tr g v = hp.monodromy g v := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  apply ((isLocal_ofFiber hp).tr_iff).mpr

  refine ⟨_, (totalFiber hp.isLocalHomeomorph).symm.continuous.comp
    (hp.liftPath g v (g.source.trans v.prop.symm)).continuous,
    congr_fun (hp.liftPath_lifts ..), ?_, ?_⟩ <;>
    rw [Function.comp_apply, Homeomorph.symm_apply_eq]
  · exact hp.liftPath_zero ..
  · rfl

variable {ι : Type*} [Finite ι] {D : ι → X → Type*} {d : ∀ i, TopSheets (D i)}
  {C : X → Type*} {c : TopSheets C}

theorem tr_prod (ha : a.IsLocal) (hb : b.IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    (ha.prod hb).tr g = (ha.tr g).prodCongr (hb.tr g) := by
  ext v : 1
  exact Prod.ext ((ha.prod hb).tr_map ha (map_fst a b) g v).symm
    ((ha.prod hb).tr_map hb (map_snd a b) g v).symm

theorem tr_pi (hd : ∀ i, (d i).IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    (IsLocal.pi hd).tr g = Equiv.piCongrRight (fun i => (hd i).tr g) := by
  ext v i
  exact ((IsLocal.pi hd).tr_map (hd i) (map_eval d i) g v).symm

theorem tr_map₂ (ha : a.IsLocal) (hb : b.IsLocal) (hc : c.IsLocal)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (g : (Path.Homotopic.Quotient) x y) (v : A x) (w : B x) :
    hc.tr g (f x v w) = f y (ha.tr g v) (hb.tr g w) := by
  simpa [tr_prod ha hb] using (ha.prod hb).tr_map hc hf.uncurry g (v, w)

variable [∀ x, AddCommGroup (A x)] [hadd : a.Additive] in
def trAdd (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : A x ≃+ A y :=
  ⟨ha.tr g, ha.tr_map₂ ha ha hadd.add g⟩

@[simp] theorem trAdd_toEquiv [∀ x, AddCommGroup (A x)] [a.Additive]
    (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : (ha.trAdd g).toEquiv = ha.tr g := rfl

theorem tr_congr {a' : TopSheets A} (e : a = a') (ha : a.IsLocal) (ha' : a'.IsLocal)
    (g : (Path.Homotopic.Quotient) x y) : ha.tr g = ha'.tr g := by subst a'; rfl

variable [LocallyPathConnectedSpace X]

theorem good_of_tr (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U}
    (hs : ∀ (x y : X) (g : Path x y), (∀ t, g t ∈ U) → ∀ hx hy,
      ha.tr (.mk g) (s x hx) = s y hy) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, y, i, rfl, t, ht, eq⟩ := a.exists_good_over hx (s x hx)
  let W : Opens X := ⟨pathComponentIn (V : Set X) x, V.isOpen.pathComponentIn x⟩
  have e : W ≤ V := pathComponentIn_subset ..
  refine ⟨W, ⟨mem_pathComponentIn_self y.down⟩, (e.trans i.le).hom, rfl,
    (ht.res e.hom).congr fun z hz => ?_⟩
  obtain ⟨g, hg⟩ := hz.down
  rw [← ha.tr_good ht g hg y, eq, hs _ _ _ (fun t => i.le (hg t))]

theorem global_of_tr (ha : a.IsLocal) {s : ∀ x, A x}
    (hs : ∀ (x y : X) (g : (Path.Homotopic.Quotient) x y), ha.tr g (s x) = s y) :
    a.Global s :=
  fun _ => ha.good_of_tr fun x y _ _ _ _ => hs x y _

theorem map_of_tr (ha : a.IsLocal) (hb : b.IsLocal) {f : ∀ x, A x → B x}
    (hf : ∀ (x y : X) (g : (Path.Homotopic.Quotient) x y) v, hb.tr g (f x v) = f y (ha.tr g v)) :
    a.Map b f :=
  fun _ _ h => hb.good_of_tr fun x y g hg hx hy =>
    (hf x y _ _).trans (congrArg _ (ha.tr_good h g hg hx hy))

end IsLocal

end Sheets

namespace TopSite

variable {x y z : X}

/-- From ordinary paths to finite paths. -/
def finitePath (g : (Path.Homotopic.Quotient) x y) : (TopSite X).FPath x y where
  test t := t.isLocal.tr g
  natural {s t} f v := s.isLocal.tr_map t.isLocal f.map g v

@[simp] 
theorem finitePath_tr (g : (Path.Homotopic.Quotient) x y) (ha : a.Lisse) :
    (finitePath g).tr ha = ha.isLocal.tr g := by
  ext v
  apply (ha.model.equiv y).injective
  simp only [Site.FPath.tr, finitePath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ha.isLocal.tr_map _ ha.model.to_map g v

@[simp] 
theorem finitePath_refl (x : X) : finitePath (.refl x) = .refl _ := by apply Site.FPath.ext; intros; simp

@[simp] 
theorem finitePath_symm (g : (Path.Homotopic.Quotient) x y) : finitePath g.symm = (finitePath g).symm := by apply Site.FPath.ext; intros; simp

theorem finitePath_trans (g : (Path.Homotopic.Quotient) x y) (h : (Path.Homotopic.Quotient) y z) :
    finitePath (g.trans h) = (finitePath g).trans (finitePath h) := by apply Site.FPath.ext; intros; simp

theorem send_finitePath (g : (Path.Homotopic.Quotient) x y) (f : C(X, Y)) :
    (map f).sendPath (finitePath g) = finitePath (g.map f) := by
  apply Site.FPath.ext
  intro _ _ hb
  erw [Geom.sendPath_tr, finitePath_tr, finitePath_tr]
  exact hb.isLocal.tr_pull f _ g

end TopSite

end OAI.NumberTheory.Transcendence

end
end
end
