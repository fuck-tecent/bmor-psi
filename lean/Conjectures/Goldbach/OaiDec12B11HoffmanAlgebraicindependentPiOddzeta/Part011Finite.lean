import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Set.Finite.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.Comonad.Basic
section

/-!
# Germs of arbitrary sections

For a site with points and a family `A` indexed by its points, `G A` is the
family of germs of arbitrary sections of `A`. This is the comonad of the
Godement resolution. Its coalgebras are sheaves.

This file develops the elementary germ calculus and comonad operations.

* `Site.G A`, `germ`, `lift` invariant under restriction,
  elimination via `inductionOn` (also subscripts `₂`, `₃`, `₄` for tuples).
* `map`, `map₂`, `global`, `pair`, `Pred` (germ of a relation).
* `extract`, `dup` and comonad identities.
* `Sheets.coact`, `Sheets.ofCoalgebra` are mutually inverse.
* `Sheets.map_iff_coact`: sheaf maps = coalgebra homs.
* `Site.G.sheets`: right adjoint of stalks (`skyEquiv`).

One use is constructing new sheaves whose stalks are defined by some universal
property in a finitary algebraic category (e.g. tensor product):
`G` preserves the algebraic structure, so `coact` and its laws are induced by
the universal property.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory
universe u v

variable {S : Site.{u}} {A : S.pt → Type v}

namespace Site.G

structure Rep (A : S.pt → Type*) (p : S.pt) where
  chart : S.Obj
  family : S.Fam A chart
  pt : S.ptOver chart p

namespace Rep
variable {p : S.pt}

def Common (a b : Rep A p) : Prop :=
  ∃ (U : S.Obj) (x : S.ptOver U p) (i : U ⟶ a.chart) (j : U ⟶ b.chart),
    S.map i p x = a.pt ∧ S.map j p x = b.pt ∧
    ∀ q y, a.family q (S.map i q y) = b.family q (S.map j q y)

instance : Setoid (Rep A p) where
  r := Common
  iseqv := by
    constructor
    · intro a
      exact ⟨a.chart, a.pt, 𝟙 _, 𝟙 _, S.map_id _ _, S.map_id _ _, fun _ _ => rfl⟩
    · rintro a b ⟨U, x, i, j, hi, hj, h⟩
      exact ⟨U, x, j, i, hj, hi, fun q y => (h q y).symm⟩
    · rintro a b c ⟨U, x, i, j, hi, hj, h⟩ ⟨V, y, k, l, hk, hl, h'⟩
      obtain ⟨W, z, f, g, hf, hg⟩ := S.refine_pair x y
      have eq : S.map (f ≫ j) p z = S.map (g ≫ k) p z := by simp [hf, hg, hj, hk]
      obtain ⟨T, t, e, he, heq⟩ := S.refine_eq _ _ _ eq
      refine ⟨T, t, e ≫ f ≫ i, e ≫ g ≫ l, by simp [he, hf, hi], by simp [he, hg, hl], ?_⟩
      intro q w
      simp only [map_comp]
      rw [h, ← h']
      simp only [← map_comp, Category.assoc, heq]

end Rep
end Site.G

namespace Site

/-- Germs of arbitrary sections at `p`. -/
def G (A : S.pt → Type v) (p : S.pt) : Type (max u v) :=
  Quotient (α := G.Rep A p) inferInstance

namespace G

variable {p : S.pt} {U V : S.Obj}
variable {B : S.pt → Type*} {C : S.pt → Type*} {D : S.pt → Type*}

def germ (s : S.Fam A U) (x : S.ptOver U p) : G A p :=
  Quotient.mk _ ⟨U, s, x⟩

theorem inductionOn {P : G A p → Prop} (g : G A p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p), P (germ s x)) : P g :=
  Quotient.inductionOn g (fun ⟨_, s, x⟩ => of_germ _ s x)

theorem germ_eq_iff (s : S.Fam A U) (x : S.ptOver U p)
    (t : S.Fam A V) (y : S.ptOver V p) :
    germ s x = germ t y ↔ ∃ (W : S.Obj) (z : S.ptOver W p) (i : W ⟶ U) (j : W ⟶ V),
      S.map i p z = x ∧ S.map j p z = y ∧ ∀ q w, s q (S.map i q w) = t q (S.map j q w) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem germ_eq (s t : S.Fam A U) (x : S.ptOver U p) :
    germ s x = germ t x ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q w, s q (S.map i q w) = t q (S.map i q w) := by
  rw [germ_eq_iff]
  constructor
  · rintro ⟨W, z, i, j, hi, hj, h⟩
    obtain ⟨V, y, k, hk, e⟩ := S.refine_eq i j z (hi.trans hj.symm)
    refine ⟨V, y, k ≫ i, by rw [map_comp, hk, hi], ?_⟩
    intro q w
    rw [map_comp, h, ← map_comp, ← e, map_comp]
  · rintro ⟨V, y, i, hi, h⟩; exact ⟨V, y, i, i, hi, hi, h⟩

theorem germ_congr {s t : S.Fam A U} {x : S.ptOver U p}
    (h : ∀ q y, s q y = t q y) : germ s x = germ t x :=
  congrArg (germ · x) (funext fun q => funext (h q))

theorem germ_res (s : S.Fam A U) (f : V ⟶ U) (y : S.ptOver V p) :
    germ (A := A) (fun q w => s q (S.map f q w)) y = germ s (S.map f p y) :=
  (germ_eq_iff ..).2 ⟨V, y, 𝟙 _, f, S.map_id .., rfl, by simp⟩

/-- Lift a function on sections invariant under restriction. -/
def lift {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : ∀ {U V} (s : S.Fam A U) (i : V ⟶ U) (y : S.ptOver V p),
      f (fun q w => s q (S.map i q w)) y = f s (S.map i p y)) : G A p → α :=
  Quotient.lift (fun a => f a.family a.pt) (by
    rintro a b ⟨W, z, i, j, hi, hj, e⟩
    rw [← hi, ← hj, ← h, ← h]
    exact congrArg (f · z) (funext fun q => funext (e q)))

@[simp] theorem lift_germ {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : _) (s : S.Fam A U) (x : S.ptOver U p) :
    lift f h (germ s x) = f s x := rfl

theorem inductionOn₂ {P : G A p → G B p → Prop} (a : G A p) (b : G B p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p),
      P (germ s x) (germ t x)) : P a b := by
  induction a using inductionOn with | _ U s x =>
  induction b using inductionOn with | _ V t y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t j z]
  exact of_germ ..

theorem inductionOn₃ {P : G A p → G B p → G C p → Prop}
    (a : G A p) (b : G B p) (c : G C p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (u : S.Fam C U)
      (x : S.ptOver U p), P (germ s x) (germ t x) (germ u x)) : P a b c := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c using inductionOn with | _ V u y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z]
  exact of_germ ..

theorem inductionOn₄ {P : G A p → G B p → G C p → G D p → Prop}
    (a : G A p) (b : G B p) (c : G C p) (d : G D p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U)
      (u : S.Fam C U) (v : S.Fam D U) (x : S.ptOver U p),
      P (germ s x) (germ t x) (germ u x) (germ v x)) : P a b c d := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c, d using inductionOn₂ with | _ V u v y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z, ← germ_res v j z]
  exact of_germ ..

/-- Functoriality on families. -/
def map (f : ∀ q, A q → B q) : G A p → G B p :=
  lift (fun s x => germ (fun q y => f q (s q y)) x)
    (fun s i x => germ_res (fun q y => f q (s q y)) i x)

@[simp] theorem map_germ (f : ∀ q, A q → B q) (s : S.Fam A U) (x : S.ptOver U p) :
    map f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

@[simp] theorem map_id (a : G A p) : map (fun _ x => x) a = a := by
  induction a using inductionOn; rfl

theorem map_map (f : ∀ q, B q → C q) (g : ∀ q, A q → B q) (a : G A p) :
    map f (map g a) = map (fun q x => f q (g q x)) a := by
  induction a using inductionOn; rfl

theorem map_injective {f : ∀ q, A q → B q} (h : ∀ q, Function.Injective (f q)) :
    Function.Injective (map (p := p) f) := by
  intro a b
  induction a, b using inductionOn₂ with | _ U s t x =>
  rw [map_germ, map_germ, germ_eq, germ_eq]
  rintro ⟨V, y, i, hi, e⟩
  exact ⟨V, y, i, hi, fun q z => h q (e q z)⟩

theorem map_surjective {f : ∀ q, A q → B q} (h : ∀ q, Function.Surjective (f q)) :
    Function.Surjective (map (p := p) f) := by
  intro b
  obtain ⟨g, hg⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
  exact ⟨map g b, by rw [map_map]; simp [hg]⟩

def global (s : ∀ q, A q) (p : S.pt) : G A p :=
  germ (fun q _ => s q) (S.inhabited p).choose_spec.some

theorem global_eq_germ (s : ∀ q, A q) (x : S.ptOver U p) :
    global s p = germ (fun q _ => s q) x := by
  obtain ⟨_, _, _, _, hi, hj⟩ := S.refine_pair _ x
  exact (germ_eq_iff ..).2 ⟨_, _, _, _, hi, hj, fun _ _ => rfl⟩

@[simp] theorem map_global (f : ∀ q, A q → B q) (s : ∀ q, A q) (p : S.pt) :
    map f (global s p) = global (fun q => f q (s q)) p := rfl

def unpair : G (fun q => A q × B q) p → (G A p × G B p) :=
  fun g => (map (fun _ => Prod.fst) g, map (fun _ => Prod.snd) g)

/-- `G` preserves products. -/
def prodEquiv : G (fun q => A q × B q) p ≃ (G A p × G B p) :=
  Equiv.ofBijective unpair <| by
    constructor
    · intro a b
      induction a, b using inductionOn₂ with | _ U s t x =>
      intro h
      simp only [unpair, map_germ, Prod.mk.injEq] at h
      obtain ⟨V, y, i, hi, e⟩ := (germ_eq _ _ _).1 h.1
      rw [← hi, ← germ_res, ← germ_res]
      have h2 := h.2
      rw [← hi, ← germ_res, ← germ_res, germ_eq] at h2
      obtain ⟨W, z, j, hj, d⟩ := h2
      exact (germ_eq ..).2 ⟨W, z, j, hj, fun q w => Prod.ext (e q _) (d q w)⟩
    · rintro ⟨a, b⟩
      induction a, b using inductionOn₂ with | _ U s t x =>
      exact ⟨germ (fun q y => (s q y, t q y)) x, rfl⟩

def pair (a : G A p) (b : G B p) : G (fun q => A q × B q) p :=
  prodEquiv.symm (a, b)

@[simp] theorem pair_germ (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p) :
    pair (germ s x) (germ t x) = germ (fun q y => (s q y, t q y)) x :=
  prodEquiv.symm_apply_eq.mpr rfl

def map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) : G C p :=
  map (fun q x => f q x.1 x.2) (pair a b)

@[simp] theorem map₂_germ (f : ∀ q, A q → B q → C q) (s : S.Fam A U) (t : S.Fam B U)
    (x : S.ptOver U p) :
    map₂ f (germ s x) (germ t x) = germ (fun q y => f q (s q y) (t q y)) x := by
  rw [map₂, pair_germ, map_germ]

@[simp] theorem map₂_global (f : ∀ q, A q → B q → C q) (s : ∀ q, A q) (t : ∀ q, B q) :
    map₂ f (global s p) (global t p) = global (fun q => f q (s q) (t q)) p := by
  simp [global]

theorem map_map₂ (f : ∀ q, A q → B q → C q) (g : ∀ q, C q → D q)
    (a : G A p) (b : G B p) :
    map g (map₂ f a b) = map₂ (fun q x y => g q (f q x y)) a b := by
  induction a, b using inductionOn₂; simp

theorem map₂_map_left (f : ∀ q, C q → B q → D q) (g : ∀ q, A q → C q)
    (a : G A p) (b : G B p) :
    map₂ f (map g a) b = map₂ (fun q x y => f q (g q x) y) a b := by
  induction a, b using inductionOn₂; simp

theorem map₂_map_right (f : ∀ q, A q → C q → D q) (g : ∀ q, B q → C q)
    (a : G A p) (b : G B p) :
    map₂ f a (map g b) = map₂ (fun q x y => f q x (g q y)) a b := by
  induction a, b using inductionOn₂; simp

/-! ## Comonad -/

/-- Evaluation (counit). -/
def extract : G A p → A p :=
  lift (fun s x => s p x) (fun _ _ _ => rfl)

@[simp] theorem extract_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).extract = s p x := rfl

@[simp] theorem extract_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).extract = s p := rfl

/-- Comultiplication. Applies germ formation to a representative. -/
def dup : G A p → G (G A) p :=
  lift (fun s x => germ (fun _ y => germ s y) x)
    (by
      intro _ _ s i x
      rw [← germ_res]
      exact germ_congr (fun _ y => germ_res s i y))

@[simp] theorem dup_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).dup = germ (fun _ y => germ s y) x := rfl

@[simp] theorem dup_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).dup = global (global s) p := by
  obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
  rw [global_eq_germ _ x, global_eq_germ (global s) x, dup_germ]
  exact germ_congr (fun _ y => (global_eq_germ _ y).symm)

@[simp] theorem extract_dup (a : G A p) : a.dup.extract = a := by
  induction a using inductionOn; rfl

@[simp] theorem map_extract_dup (a : G A p) :
    map (fun _ => extract) a.dup = a := by
  induction a using inductionOn; rfl

theorem dup_dup (a : G A p) : a.dup.dup = map (fun _ => dup) a.dup := by
  induction a using inductionOn; rfl

@[simp] theorem extract_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).extract = f p a.extract := by
  induction a using inductionOn; rfl

theorem dup_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).dup = map (fun _ => map f) a.dup := by
  induction a using inductionOn; rfl

@[simp] theorem extract_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).extract = f p a.extract b.extract := by
  induction a, b using inductionOn₂; simp

theorem dup_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).dup = map₂ (fun _ => map₂ f) a.dup b.dup := by
  induction a, b using inductionOn₂; simp

/-! ## Germs of predicates -/

/-- Germ of the predicate `P`. -/
def Pred (P : ∀ q, A q → Prop) (a : G A p) : Prop :=
  ∃ y : G (fun q => Subtype (P q)) p, a = map (fun _ => Subtype.val) y

variable {P : ∀ q, A q → Prop} {Q : ∀ q, B q → Prop} {R : ∀ q, C q → Prop}

theorem pred_germ {s : S.Fam A U} (x : S.ptOver U p)
    (h : ∀ q y, P q (s q y)) : Pred P (germ s x) :=
  ⟨germ (fun q y => ⟨s q y, h q y⟩) x, rfl⟩

theorem pred_global {s : ∀ q, A q} (p : S.pt) (h : ∀ q, P q (s q)) :
    Pred P (global s p) := pred_germ _ (fun q _ => h q)

theorem pred_germ_iff (s : S.Fam A U) (x : S.ptOver U p) :
    Pred P (germ s x) ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z)) := by
  constructor
  · rintro ⟨g, h⟩
    induction g using inductionOn with | _ W t w =>
    rw [map_germ, germ_eq_iff] at h
    obtain ⟨V, y, i, j, hi, _, e⟩ := h
    exact ⟨V, y, i, hi, fun q z => e q z ▸ (t q _).2⟩
  · rintro ⟨V, y, i, rfl, h⟩
    rw [← germ_res]
    exact pred_germ y h

theorem Pred.inductionOn {F : ∀ a : G A p, Pred P a → Prop} (a : G A p) (h : Pred P a)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)), F (germ s x) (pred_germ _ h)) : F a h := by
  obtain ⟨g, rfl⟩ := h
  induction g using G.inductionOn with | _ U s x =>
  exact of_germ U _ x (fun q y => (s q y).2)

theorem Pred.inductionOn₂ {F : ∀ a : G A p, Pred P a → ∀ b : G B p, Pred Q b → Prop}
    (a : G A p) (ha : Pred P a) (b : G B p) (hb : Pred Q b)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)) (h' : ∀ q y, Q q (t q y)),
      F (germ s x) (pred_germ _ h) (germ t x) (pred_germ _ h')) : F a ha b hb := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  exact of_germ U _ _ x (fun q y => (s q y).2) (fun q y => (t q y).2)

theorem Pred.mono {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a)
    (f : ∀ q x, P q x → P' q x) : Pred P' a := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact pred_germ _ (fun q y => f _ _ (hs q y))

theorem Pred.map {a : G A p} (h : Pred P a) {f : ∀ q, A q → B q}
    (hf : ∀ q x, P q x → Q q (f q x)) : Pred Q (map f a) := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [map_germ]
  exact pred_germ _ (fun q y => hf _ _ (hs q y))

theorem Pred.map₂ {a : G A p} (ha : Pred P a) {b : G B p} (hb : Pred Q b)
    {f : ∀ q, A q → B q → C q}
    (hf : ∀ q x y, P q x → Q q y → R q (f q x y)) : Pred R (map₂ f a b) := by
  induction a, ha, b, hb using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
  rw [map₂_germ]
  exact pred_germ _ (fun q y => hf _ _ _ (hs q y) (ht q y))

theorem Pred.extract {a : G A p} (h : Pred P a) : P p a.extract := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact hs ..

theorem Pred.dup {a : G A p} (h : Pred P a) :
    Pred (fun _ => Pred P) a.dup := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [dup_germ]
  exact pred_germ _ (fun _ _ => pred_germ _ hs)

theorem Pred.and {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a) (h' : Pred P' a) :
    Pred (fun q x => P q x ∧ P' q x) a := by
  induction a, h using Pred.inductionOn with | _ U s x hs =>
  obtain ⟨V, y, i, hi, d⟩ := (pred_germ_iff ..).1 h'
  exact (pred_germ_iff ..).2 ⟨V, y, i, hi, fun q z => ⟨hs .., d q z⟩⟩

theorem pred_map_iff (f : ∀ q, A q → B q) (a : G A p) :
    Pred Q (map f a) ↔ Pred (fun q x => Q q (f q x)) a := by
  induction a using inductionOn
  rw [map_germ, pred_germ_iff, pred_germ_iff]

theorem pred_eq_iff (f g : ∀ q, A q → B q) (a : G A p) :
    Pred (fun q x => f q x = g q x) a ↔ map f a = map g a := by
  induction a using inductionOn
  rw [map_germ, map_germ, germ_eq, pred_germ_iff]

/-- `G` preserves subtypes. -/
def subtypeEquiv (P : ∀ q, A q → Prop) (p : S.pt) :
    G (fun q => Subtype (P q)) p ≃ Subtype (Pred (p := p) P) :=
  Equiv.ofBijective
    (fun a => ⟨map (fun _ => Subtype.val) a, a, rfl⟩)
    ⟨fun _ _ e => map_injective (fun _ => Subtype.val_injective) (congrArg Subtype.val e),
      fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e.symm⟩⟩

/-! ## Sheaves as coalgebras -/

structure IsCoaction (f : ∀ p, A p → G A p) : Prop where
  counit (p : S.pt) (a : A p) : (f p a).extract = a
  coassoc (p : S.pt) (a : A p) : (f p a).dup = map f (f p a)

theorem isCoaction_dup (A : S.pt → Type*) :
    IsCoaction (A := G A) (fun _ => dup) := ⟨fun _ => extract_dup, fun _ => dup_dup⟩

end G
end Site

open Site (G)

namespace Sheets

variable {B : S.pt → Type*} {C : S.pt → Type*}
variable {p : S.pt} {U V : S.Obj}

/-- Each stalk element determines a unique germ. -/
def coact (a : Sheets A) (p : S.pt) (v : A p) : G A p :=
  let h := a.exists_good v
  G.germ h.choose_spec.choose_spec.choose h.choose_spec.choose

theorem coact_repr (a : Sheets A) (p : S.pt) (v : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      a.coact p v = G.germ s x ∧ a.Good s ∧ s p x = v :=
  ⟨_, _, _, rfl, (a.exists_good v).choose_spec.choose_spec.choose_spec⟩

theorem coact_good (a : Sheets A) {s : S.Fam A U} (hs : a.Good s) (x : S.ptOver U p) :
    a.coact p (s p x) = G.germ s x := by
  obtain ⟨V, y, t, e, ht, h⟩ := a.coact_repr p (s p x)
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [e, ← G.germ_res t j z, ← G.germ_res s i z, G.germ_eq]
  exact a.local_eq (a.res j ht) (a.res i hs) z h

theorem good_iff_coact (a : Sheets A) (s : S.Fam A U) :
    a.Good s ↔ ∀ p x, a.coact p (s p x) = G.germ s x := by
  refine ⟨fun hs _ => a.coact_good hs, fun h => a.locality ?_⟩
  intro p x
  obtain ⟨V, y, t, e, ht, _⟩ := a.coact_repr p (s p x)
  rw [h, G.germ_eq_iff] at e
  obtain ⟨W, z, i, j, hi, _, hst⟩ := e
  exact ⟨W, z, i, hi, by simp_rw [hst]; exact a.res j ht⟩

@[simp] theorem extract_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).extract = v := by
  obtain ⟨_, _, _, e, _, h⟩ := a.coact_repr p v
  rw [e, G.extract_germ, h]

theorem dup_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).dup = G.map a.coact (a.coact p v) := by
  obtain ⟨U, x, s, e, hs, _⟩ := a.coact_repr p v
  simp [e, a.coact_good hs]

theorem isCoaction_coact (a : Sheets A) : G.IsCoaction a.coact :=
  ⟨a.extract_coact, a.dup_coact⟩

theorem coact_injective (a : Sheets A) (p : S.pt) : Function.Injective (a.coact p) :=
  Function.LeftInverse.injective (a.extract_coact p)

/-- A sheaf map is the same as a coalgebra homomorphism. -/
theorem map_iff_coact (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) :
    a.Map b f ↔ ∀ p v, b.coact p (f p v) = G.map f (a.coact p v) := by
  constructor
  · intro h p v
    obtain ⟨_, _, _, e, hs, rfl⟩ := a.coact_repr p v
    rw [e, G.map_germ]
    exact b.coact_good (h hs) _
  · intro h _ _ hs
    exact (b.good_iff_coact _).2 (by simp [h, a.coact_good hs])

theorem Map.coact {a : Sheets A} {b : Sheets B} {f : ∀ p, A p → B p}
    (h : a.Map b f) (p : S.pt) (v : A p) :
    b.coact p (f p v) = G.map f (a.coact p v) :=
  (a.map_iff_coact b f).1 h _ _

theorem map₂_iff_coact (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (f : ∀ p, A p → B p → C p) :
    a.Map₂ b c f ↔ ∀ p u v, c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) := by
  constructor
  · intro h p u v
    obtain ⟨_, x, s, e, hs, rfl⟩ := a.coact_repr p u
    obtain ⟨_, y, t, d, ht, rfl⟩ := b.coact_repr p v
    obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
    rw [e, d, ← G.germ_res s i z, ← G.germ_res t j z, G.map₂_germ]
    exact c.coact_good (h (a.res i hs) (b.res j ht)) _
  · intro h _ _ _ hs ht
    exact (c.good_iff_coact _).2 (by simp [h, a.coact_good hs, b.coact_good ht])

theorem Map₂.coact {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {f : ∀ p, A p → B p → C p} (h : a.Map₂ b c f) (p : S.pt) (u : A p) (v : B p) :
    c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) :=
  (a.map₂_iff_coact ..).1 h _ _ _

theorem global_iff_coact (a : Sheets A) (f : ∀ p, A p) :
    a.Global f ↔ ∀ p, a.coact p (f p) = G.global f p := by
  constructor
  · intro h p
    unfold G.global
    exact a.coact_good (h _) _
  · intro h U
    exact (a.good_iff_coact _).2 (fun _ x => (h _).trans (G.global_eq_germ f x))

theorem Global.coact {a : Sheets A} {f : ∀ p, A p} (h : a.Global f) (p : S.pt) :
    a.coact p (f p) = G.global f p := (a.global_iff_coact _).1 h p

/-- Construct a sheaf from a candidate coaction. -/
def ofCoact (f : ∀ p, A p → G A p)
    (hf : ∀ p (a : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      (∀ q y, f q (s q y) = G.germ s y) ∧ s p x = a) : Sheets A where
  Good s := ∀ p x, f p (s p x) = G.germ s x
  res i _ hs p x := (hs p _).trans (G.germ_res _ i x).symm
  locality := by
    intro _ _ h p x
    obtain ⟨_, y, i, rfl, e⟩ := h p x
    exact (e _ _).trans (G.germ_res _ i y)
  exists_good := hf _
  local_eq hs ht _ x h := (G.germ_eq ..).1 (by rw [← hs, ← ht, h])

@[simp] theorem coact_ofCoact (f : ∀ p, A p → G A p) (hf : _) :
    (ofCoact f hf).coact = f := by
  funext p v
  obtain ⟨_, _, _, e, hs, rfl⟩ := (ofCoact f hf).coact_repr p v
  exact e.trans (hs ..).symm

/-- Construct a sheaf from a coaction. -/
def ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) : Sheets A :=
  ofCoact f (by
    intro p v
    have e := h.coassoc p v
    have d := h.counit p v
    generalize f p v = g at d e
    induction g using G.inductionOn with | _ U s x =>
    rw [G.dup_germ, G.map_germ, G.germ_eq] at e
    obtain ⟨V, y, i, rfl, e⟩ := e
    exact ⟨V, y, fun q z => s q (S.map i q z), fun q z => by rw [G.germ_res, e], d⟩)

@[simp] theorem coact_ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) :
    (ofCoalgebra f h).coact = f := coact_ofCoact ..

/-- The coaction determines the sheaf. -/
theorem eq_of_coact_eq (a b : Sheets A) (h : a.coact = b.coact) : a = b := by
  have e : @Good _ _ a = @Good _ _ b := by
    funext U s
    rw [good_iff_coact, good_iff_coact, h]
  cases a; cases b; cases e; rfl

end Sheets

/-! ## Coinduced sheaves -/

namespace Site.G
variable {B : S.pt → Type*} {C : S.pt → Type*}

/-- Coinduction from a family (product of skyscrapers). -/
def sheets (A : S.pt → Type*) : Sheets (G A) :=
  Sheets.ofCoalgebra _ (isCoaction_dup A)

@[simp] theorem coact_sheets (A : S.pt → Type*) :
    (sheets A).coact = fun _ => dup := Sheets.coact_ofCoalgebra _ _

theorem sheets_coact (a : Sheets A) :
    a.Map (sheets A) a.coact :=
  (a.map_iff_coact ..).2 (by rw [coact_sheets]; exact a.dup_coact)

theorem sheets_map (f : ∀ p, A p → B p) :
    (sheets A).Map (sheets B) (fun _ => map f) :=
  ((sheets A).map_iff_coact ..).2 (by simp [dup_map])

theorem sheets_map₂ (f : ∀ p, A p → B p → C p) :
    (sheets A).Map₂ (sheets B) (sheets C) (fun _ => map₂ f) :=
  ((sheets A).map₂_iff_coact ..).2 (by simp [dup_map₂])

theorem sheets_global (f : ∀ p, A p) : (sheets A).Global (global f) :=
  ((sheets A).global_iff_coact _).2 (by simp)

theorem sky_unique (a : Sheets A) (f : ∀ p, A p → G B p) (hf : a.Map (sheets B) f)
    (p : S.pt) (u : A p) :
    map (fun q v => (f q v).extract) (a.coact p u) = f p u := by
  rw [← map_map (fun _ => extract) f, ← hf.coact, coact_sheets, map_extract_dup]

theorem sky_ext {a : Sheets A} {f g : ∀ p, A p → G B p}
    (hf : a.Map (sheets B) f) (hg : a.Map (sheets B) g)
    (h : ∀ p u, (f p u).extract = (g p u).extract) : f = g := by
  funext p u
  rw [← sky_unique a f hf, ← sky_unique a g hg]
  simp_rw [h]

/-- Adjunction of coinduction. -/
def skyEquiv (a : Sheets A) (B : S.pt → Type*) :
    a.Hom (sheets B) ≃ (∀ p, A p → B p) where
  toFun f p u := (f p u).extract
  invFun f := {
    app := fun p u => map f (a.coact p u)
    map := fun _ _ hs => sheets_map f (sheets_coact a hs) }
  left_inv f := Sheets.Hom.ext (funext fun p => funext fun u =>
    sky_unique a f.app f.map p u)
  right_inv f := funext fun p => funext fun u =>
    show (map f (a.coact p u)).extract = f p u by simp

@[simp] theorem skyEquiv_apply (a : Sheets A) (f : a.Hom (sheets B)) (p) (u) :
    skyEquiv a B f p u = (f p u).extract := rfl

theorem skyEquiv_symm_apply (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    (skyEquiv a B).symm f p u = map f (a.coact p u) := rfl

@[simp] theorem extract_skyEquiv_symm (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    ((skyEquiv a B).symm f p u).extract = f p u := by simp [skyEquiv_symm_apply]

/-- Coinduced sections are exactly germs of families. -/
theorem good_sheets {U : S.Obj} (s : S.Fam (G A) U) :
    (sheets A).Good s ↔ ∀ p x, germ (fun q y => (s q y).extract) x = s p x := by
  constructor
  · intro h p x
    rw [← map_germ (fun _ => extract) s, ← (sheets A).coact_good h, coact_sheets,
      map_extract_dup]
  · intro h
    have eq := funext fun p => funext fun x => h p x
    rw [← eq]
    intro p x
    rfl

theorem good_germ {U : S.Obj} (s : S.Fam A U) : (sheets A).Good (fun _ x => germ s x) :=
  fun _ _ => rfl

end Site.G
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Comonad.Algebra
section

/-!
# Algebra structures on Godement germs

The Godement comonad operates on algebraic structures. This file gives
instances for rings, modules and some related structures.

Only *germ scalars* get module instances. For constant scalars one may
restrict along the map into germ scalars (not an instance: these can
overlap when constant scalars happen to be a germ type themselves).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}

section
variable [∀ q, One (A q)]

instance : One (G A p) := ⟨global (fun _ => 1) p⟩

@[simp] theorem global_one :
    global (A := A) (fun _ => 1) p = 1 := rfl

theorem germ_one (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 1) x = 1 := (global_eq_germ (fun _ => 1) x).symm

@[simp] theorem extract_one : (1 : G A p).extract = 1 := rfl

@[simp] theorem dup_one : (1 : G A p).dup = 1 :=
  dup_global (fun _ => 1) p

end

section
variable [∀ q, Mul (A q)]

instance : Mul (G A p) := ⟨map₂ (fun _ => (· * ·))⟩

theorem global_mul (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q * t q) p = global s p * global t p :=
  (map₂_global (fun _ => (· * ·)) s t).symm

theorem germ_mul (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y * t q y) x = germ s x * germ t x :=
  (map₂_germ (fun _ => (· * ·)) s t x).symm

@[simp] theorem extract_mul (a : G A p) (b : G A p) :
    (a * b).extract = a.extract * b.extract :=
  extract_map₂ (fun _ => (· * ·)) a b

@[simp] theorem dup_mul (a : G A p) (b : G A p) :
    (a * b).dup = a.dup * b.dup :=
  dup_map₂ (fun _ => (· * ·)) a b

end

section
variable [∀ q, Div (A q)]

instance : Div (G A p) := ⟨map₂ (fun _ => (· / ·))⟩

theorem global_div (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q / t q) p = global s p / global t p :=
  (map₂_global (fun _ => (· / ·)) s t).symm

theorem germ_div (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y / t q y) x = germ s x / germ t x :=
  (map₂_germ (fun _ => (· / ·)) s t x).symm

@[simp] theorem extract_div (a : G A p) (b : G A p) :
    (a / b).extract = a.extract / b.extract :=
  extract_map₂ (fun _ => (· / ·)) a b

@[simp] theorem dup_div (a : G A p) (b : G A p) :
    (a / b).dup = a.dup / b.dup :=
  dup_map₂ (fun _ => (· / ·)) a b

end

section
variable [∀ q, SMul (R q) (A q)]

instance : SMul (G R p) (G A p) := ⟨map₂ (fun _ => (· • ·))⟩

theorem global_smul (s : ∀ q, R q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q • t q) p = global s p • global t p :=
  (map₂_global (fun _ => (· • ·)) s t).symm

theorem germ_smul (s : S.Fam R U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y • t q y) x = germ s x • germ t x :=
  (map₂_germ (fun _ => (· • ·)) s t x).symm

@[simp] theorem extract_smul (a : G R p) (b : G A p) :
    (a • b).extract = a.extract • b.extract :=
  extract_map₂ (fun _ => (· • ·)) a b

@[simp] theorem dup_smul (a : G R p) (b : G A p) :
    (a • b).dup = a.dup • b.dup :=
  dup_map₂ (fun _ => (· • ·)) a b

end

section
variable [∀ q, Inv (A q)]

instance : Inv (G A p) := ⟨map (fun _ => (·⁻¹))⟩

theorem global_inv (s : ∀ q, A q) (p : S.pt) :
    global (fun q => (s q)⁻¹) p = (global s p)⁻¹ := rfl

theorem germ_inv (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => (s q y)⁻¹) x = (germ s x)⁻¹ := rfl

@[simp] theorem extract_inv (a : G A p) :
    (a⁻¹).extract = (a.extract)⁻¹ :=
  extract_map (fun _ => (·⁻¹)) a

@[simp] theorem dup_inv (a : G A p) :
    (a⁻¹).dup = (a.dup)⁻¹ :=
  dup_map (fun _ => (·⁻¹)) a

end

instance [∀ q, Semigroup (A q)] : Semigroup (G A p) where
  mul_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, mul_assoc]

instance [∀ q, CommSemigroup (A q)] : CommSemigroup (G A p) where
  mul_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_mul, ← germ_mul]
    exact germ_congr (fun _ _ => mul_comm ..)

section
variable [∀ q, NPow (A q)]

instance : NPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

theorem global_npow (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

theorem germ_npow (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[simp] theorem extract_npow (a : G A p) (n : ℕ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[simp] theorem dup_npow (a : G A p) (n : ℕ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

section
variable [∀ q, ZPow (A q)]

instance : ZPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩

theorem global_zpow (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl

theorem germ_zpow (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl

@[simp] theorem extract_zpow (a : G A p) (n : ℤ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a

@[simp] theorem dup_zpow (a : G A p) (n : ℤ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a

end

instance [∀ q, MulOneClass (A q)] : MulOneClass (G A p) where
  one_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
  mul_one a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp

instance [∀ q, Monoid (A q)] : Monoid (G A p) where
  npow_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_npow, ← germ_one x]
    simp
  npow_succ n a := by
    induction a using inductionOn
    simp [← germ_npow, ← germ_mul, pow_succ]

instance [∀ q, CommMonoid (A q)] : CommMonoid (G A p) where

instance [∀ q, DivInvMonoid (A q)] : DivInvMonoid (G A p) where
  div_eq_mul_inv a b := by
    induction a, b using inductionOn₂
    simp [← germ_div, ← germ_mul, ← germ_inv, div_eq_mul_inv]
  zpow_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zpow, ← germ_one x]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_mul]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_succ' ..)
  zpow_neg' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_inv]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_neg' ..)

instance [∀ q, Group (A q)] : Group (G A p) where
  inv_mul_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_inv, ← germ_mul]
    simp

instance [∀ q, CommGroup (A q)] : CommGroup (G A p) where

section
variable [∀ q, Zero (A q)]

 instance : Zero (G A p) := ⟨global (fun _ => 0) p⟩

@[simp] theorem global_zero :
    global (A := A) (fun _ => 0) p = 0 := rfl

 theorem germ_zero (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 0) x = 0 := (global_eq_germ (fun _ => 0) x).symm

@[simp] theorem extract_zero : (0 : G A p).extract = 0 := rfl

@[simp] theorem dup_zero : (0 : G A p).dup = 0 :=
  dup_global (fun _ => 0) p

end

section
variable [∀ q, Add (A q)]

 instance : Add (G A p) := ⟨map₂ (fun _ => (· + ·))⟩

 theorem global_add (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q + t q) p = global s p + global t p :=
  (map₂_global (fun _ => (· + ·)) s t).symm

 theorem germ_add (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y + t q y) x = germ s x + germ t x :=
  (map₂_germ (fun _ => (· + ·)) s t x).symm

@[simp] theorem extract_add (a : G A p) (b : G A p) :
    (a + b).extract = a.extract + b.extract :=
  extract_map₂ (fun _ => (· + ·)) a b

@[simp] theorem dup_add (a : G A p) (b : G A p) :
    (a + b).dup = a.dup + b.dup :=
  dup_map₂ (fun _ => (· + ·)) a b

end

section
variable [∀ q, Sub (A q)]

 instance : Sub (G A p) := ⟨map₂ (fun _ => (· - ·))⟩

 theorem global_sub (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q - t q) p = global s p - global t p :=
  (map₂_global (fun _ => (· - ·)) s t).symm

 theorem germ_sub (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y - t q y) x = germ s x - germ t x :=
  (map₂_germ (fun _ => (· - ·)) s t x).symm

@[simp] theorem extract_sub (a : G A p) (b : G A p) :
    (a - b).extract = a.extract - b.extract :=
  extract_map₂ (fun _ => (· - ·)) a b

@[simp] theorem dup_sub (a : G A p) (b : G A p) :
    (a - b).dup = a.dup - b.dup :=
  dup_map₂ (fun _ => (· - ·)) a b

end
section
variable [∀ q, Neg (A q)]

 instance : Neg (G A p) := ⟨map (fun _ => (-·))⟩

 theorem global_neg (s : ∀ q, A q) (p : S.pt) :
    global (fun q => -(s q)) p = -(global s p) := rfl

 theorem germ_neg (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => -(s q y)) x = -(germ s x) := rfl

@[simp] theorem extract_neg (a : G A p) :
    (-a).extract = -(a.extract) :=
  extract_map (fun _ => (-·)) a

@[simp] theorem dup_neg (a : G A p) :
    (-a).dup = -(a.dup) :=
  dup_map (fun _ => (-·)) a

end

 instance [∀ q, AddSemigroup (A q)] : AddSemigroup (G A p) :=
  { add_assoc a b c := by
      induction a, b, c using inductionOn₃
      simp [← germ_add, add_assoc] }

 instance [∀ q, AddCommSemigroup (A q)] : AddCommSemigroup (G A p) :=
  { add_comm a b := by
      induction a, b using inductionOn₂
      rw [← germ_add, ← germ_add]
      exact germ_congr (fun _ _ => add_comm ..) }

section
variable [∀ q, NSMul (A q)]

 instance : NSMul (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩

 theorem global_nsmul (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => n • s q) p = n • global s p := rfl

 theorem germ_nsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl

@[simp] theorem extract_nsmul (a : G A p) (n : ℕ) :
    (n • a).extract = n • a.extract :=
  extract_map (fun _ => (n • ·)) a

@[simp] theorem dup_nsmul (a : G A p) (n : ℕ) :
    (n • a).dup = n • a.dup :=
  dup_map (fun _ => (n • ·)) a

end

section
variable [∀ q, ZSMul (A q)]

 instance : ZSMul (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩

 theorem global_zsmul (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => n • s q) p = n • global s p := rfl

 theorem germ_zsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl

@[simp] theorem extract_zsmul (a : G A p) (n : ℤ) :
    (n • a).extract = n • a.extract :=
  extract_map (fun _ => (n • ·)) a

@[simp] theorem dup_zsmul (a : G A p) (n : ℤ) :
    (n • a).dup = n • a.dup :=
  dup_map (fun _ => (n • ·)) a

end

 instance [∀ q, AddZeroClass (A q)] : AddZeroClass (G A p) := {
  zero_add a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]
    simp
  , add_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]
    simp }

 instance [∀ q, AddMonoid (A q)] : AddMonoid (G A p) where
  nsmul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_nsmul, ← germ_zero x]
    simp
  nsmul_succ n a := by
    induction a using inductionOn
    simp [← germ_nsmul, ← germ_add, succ_nsmul]

 instance [∀ q, AddCommMonoid (A q)] : AddCommMonoid (G A p) where

 instance [∀ q, SubNegMonoid (A q)] : SubNegMonoid (G A p) where
  sub_eq_add_neg a b := by
    induction a, b using inductionOn₂
    simp [← germ_sub, ← germ_add, ← germ_neg, sub_eq_add_neg]
  zsmul_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zsmul, ← germ_zero x]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n a := by
    induction a using inductionOn
    rw [← germ_zsmul, ← germ_zsmul, ← germ_add]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' n a := by
    induction a using inductionOn
    rw [← germ_zsmul, ← germ_zsmul, ← germ_neg]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_neg' ..)

 instance [∀ q, AddGroup (A q)] : AddGroup (G A p) where
  neg_add_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_neg, ← germ_add]
    simp

 instance [∀ q, AddCommGroup (A q)] : AddCommGroup (G A p) where

section
variable [∀ q, NatCast (A q)]

instance : NatCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

theorem global_natCast (n : ℕ) : global (A := A) (fun q => (n : A q)) p = n := rfl

theorem germ_natCast (n : ℕ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm

@[simp] theorem extract_natCast (n : ℕ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_natCast (n : ℕ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

section
variable [∀ q, IntCast (A q)]

instance : IntCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩

theorem global_intCast (n : ℤ) : global (A := A) (fun q => (n : A q)) p = n := rfl

theorem germ_intCast (n : ℤ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm

@[simp] theorem extract_intCast (n : ℤ) : (n : G A p).extract = n := rfl

@[simp] theorem dup_intCast (n : ℤ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p

end

instance [∀ q, AddMonoidWithOne (A q)] : AddMonoidWithOne (G A p) where
  natCast_zero := by
    change ((0 : ℕ) : G A p) = 0
    rw [← global_natCast]
    simp
  natCast_succ n := by
    change ((n+1 : ℕ) : G A p) = n + 1
    rw [← global_natCast, ← global_natCast, ← global_one, ← global_add]
    simp

instance [∀ q, AddGroupWithOne (A q)] : AddGroupWithOne (G A p) where
  intCast_ofNat n := by
    change ((n : ℤ) : G A p) = n
    rw [← global_intCast, ← global_natCast]
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : G A p) = -((n+1 : ℕ) : G A p)
    rw [← global_intCast, ← global_natCast, ← global_neg]
    simp

instance [∀ q, Distrib (A q)] : Distrib (G A p) where
  left_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, left_distrib]
  right_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, right_distrib]

instance [∀ q, MulZeroClass (A q)] : MulZeroClass (G A p) where
  zero_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
  mul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp

instance [∀ q, AddCommMonoidWithOne (A q)] : AddCommMonoidWithOne (G A p) where

instance [∀ q, AddCommGroupWithOne (A q)] : AddCommGroupWithOne (G A p) where

instance [∀ q, MulZeroOneClass (A q)] : MulZeroOneClass (G A p) where

instance [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where

instance [∀ q, NonUnitalNonAssocSemiring (A q)] : NonUnitalNonAssocSemiring (G A p) where

instance [∀ q, NonAssocSemiring (A q)] : NonAssocSemiring (G A p) where

instance [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where

instance [∀ q, Semiring (A q)] : Semiring (G A p) where

instance [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where

instance [∀ q, NonAssocRing (A q)] : NonAssocRing (G A p) where

instance [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where

instance [∀ q, Ring (A q)] : Ring (G A p) where

instance [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where

instance [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where

instance [∀ q, CommRing (A q)] : CommRing (G A p) where

instance [∀ q, Monoid (R q)] [∀ q, MulAction (R q) (A q)] :
    MulAction (G R p) (G A p) where
  one_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_smul]
    simp
  mul_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_smul, mul_smul]

instance [∀ q, Monoid (R q)] [∀ q, AddMonoid (A q)] [∀ q, DistribMulAction (R q) (A q)] :
    DistribMulAction (G R p) (G A p) where
  smul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_smul]
    simp
  smul_add a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, smul_add]

instance [∀ q, Semiring (R q)] [∀ q, AddCommMonoid (A q)] [∀ q, Module (R q) (A q)] :
    Module (G R p) (G A p) := {
  zero_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_zero x, ← germ_smul]
    simp
  , add_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, add_smul] }

/-! ## Maps -/

section Monoid
variable [∀ q, MulOneClass (A q)] [∀ q, MulOneClass (B q)]

def germMulHom (x : S.ptOver U p) : S.Fam A U →* G A p where
  toFun s := germ s x
  map_one' := germ_one x
  map_mul' _ _ := germ_mul ..

@[simp] 
theorem germMulHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germMulHom x s = germ s x := rfl

def extractMulHom : G A p →* A p where
  toFun := extract
  map_one' := extract_one
  map_mul' := extract_mul

@[simp] theorem extractMulHom_apply (a : G A p) :
    extractMulHom a = a.extract := rfl

def dupMulHom : G A p →* G (G A) p where
  toFun := dup
  map_one' := dup_one
  map_mul' := dup_mul

@[simp] theorem dupMulHom_apply (a : G A p) :
    dupMulHom a = a.dup := rfl

def mapMulHom (f : ∀ q, A q →* B q) : G A p →* G B p where
  toFun := map (fun q => f q)
  map_one' := by rw [← global_one, map_global]; simp
  map_mul' a b := by
    induction a, b using inductionOn₂
    simp [← germ_mul]

theorem mapMulHom_apply (f : ∀ q, A q →* B q) (a : G A p) :
    mapMulHom f a = G.map (fun q => f q) a := rfl

@[simp] theorem mapMulHom_germ (f : ∀ q, A q →* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapMulHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Monoid
section AddMonoid
variable [∀ q, AddZeroClass (A q)] [∀ q, AddZeroClass (B q)]

def germAddHom (x : S.ptOver U p) : S.Fam A U →+ G A p where
  toFun s := germ s x
  map_zero' := germ_zero x
  map_add' _ _ := germ_add ..

@[simp] 
theorem germAddHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germAddHom x s = germ s x := rfl

def extractAddHom : G A p →+ A p where
  toFun := extract
  map_zero' := extract_zero
  map_add' := extract_add

@[simp] theorem extractAddHom_apply (a : G A p) :
    extractAddHom a = a.extract := rfl

def dupAddHom : G A p →+ G (G A) p where
  toFun := dup
  map_zero' := dup_zero
  map_add' := dup_add

@[simp] theorem dupAddHom_apply (a : G A p) :
    dupAddHom a = a.dup := rfl

def mapAddHom (f : ∀ q, A q →+ B q) : G A p →+ G B p where
  toFun := map (fun q => f q)
  map_zero' := by rw [← global_zero, map_global]; simp
  map_add' a b := by
    induction a, b using inductionOn₂
    simp [← germ_add]

 theorem mapAddHom_apply (f : ∀ q, A q →+ B q) (a : G A p) :
    mapAddHom f a = G.map (fun q => f q) a := rfl

@[simp] theorem mapAddHom_germ (f : ∀ q, A q →+ B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapAddHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end AddMonoid

section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]

def extractRingHom : G A p →+* A p where
  __ := extractMulHom
  __ := extractAddHom

@[simp] theorem extractRingHom_apply (a : G A p) :
    extractRingHom a = a.extract := rfl

def dupRingHom : G A p →+* G (G A) p where
  __ := dupMulHom
  __ := dupAddHom

@[simp] theorem dupRingHom_apply (a : G A p) :
    dupRingHom a = a.dup := rfl

def mapRingHom (f : ∀ q, A q →+* B q) : G A p →+* G B p where
  __ := mapMulHom (fun q => (f q).toMonoidHom)
  __ := mapAddHom (fun q => (f q).toAddMonoidHom)

theorem mapRingHom_apply (f : ∀ q, A q →+* B q) (a : G A p) :
    mapRingHom f a = G.map (fun q => f q) a := rfl

@[simp] theorem mapRingHom_germ (f : ∀ q, A q →+* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapRingHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl

end Ring

/-- Constant scalars. -/
def constRingHom (K : Type*) [Semiring K] (p : S.pt) : K →+* G (fun _ => K) p where
  toFun a := global (fun _ => a) p
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := global_mul ..
  map_add' _ _ := global_add ..

theorem constRingHom_apply (K : Type*) [Semiring K] (p : S.pt) (a : K) :
    constRingHom K p a = global (fun _ => a) p := rfl

/-- Module structure for constant scalars. -/
abbrev constModule (K : Type*) [Semiring K] [∀ q, AddCommMonoid (A q)] [∀ q, Module K (A q)] :
    Module K (G A p) := {
  smul k := map (fun _ a => k • a)
  one_smul a := by change map _ _ = _; simp
  mul_smul k l a := by change map _ _ = map _ (map _ _); rw [map_map]; simp [mul_smul]
  smul_zero k := by change map _ _ = _; rw [← global_zero, map_global]; simp
  smul_add k a b := by
    change map _ _ = map _ _ + map _ _
    induction a, b using inductionOn₂
    simp [← germ_add, smul_add]
  , add_smul k l a := by
    change map _ _ = map _ _ + map _ _
    induction a using inductionOn
    simp [← germ_add, add_smul]
  zero_smul a := by
    change map _ _ = _
    induction a using inductionOn with | _ U s x =>
    rw [map_germ, ← germ_zero x]
    simp }

/-! ## Additive sheaves -/

instance [∀ q, AddCommGroup (A q)] : Sheets.Additive (sheets A) where
  zero := sheets_global (fun _ => 0)
  add := sheets_map₂ (fun _ => (· + ·))
  neg := sheets_map (fun _ => (- ·))

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)

section
variable [a.Additive]

@[simp] theorem coact_zero (p : S.pt) : a.coact p 0 = 0 :=
  (Additive.zero (a := a)).coact p

@[simp] theorem coact_add (p : S.pt) (x y : A p) :
    a.coact p (x + y) = a.coact p x + a.coact p y :=
  (Additive.add (a := a)).coact ..

@[simp] theorem coact_neg (p : S.pt) (x : A p) :
    a.coact p (-x) = -a.coact p x :=
  (Additive.neg (a := a)).coact ..

def coactAddHom (p : S.pt) : A p →+ G A p where
  toFun := a.coact p
  map_zero' := a.coact_zero p
  map_add' := a.coact_add p

@[simp] theorem coactAddHom_apply (p : S.pt) (x : A p) : a.coactAddHom p x = a.coact p x := rfl

@[simp] theorem coact_sub (p : S.pt) (x y : A p) :
    a.coact p (x - y) = a.coact p x - a.coact p y :=
  map_sub (a.coactAddHom p) x y

end

theorem additive_of_coact_add
    (h : ∀ p x y, a.coact p (x+y) = a.coact p x + a.coact p y) :
    a.Additive := by
  have hz (p) : a.coact p 0 = 0 := by simpa using h p 0 0
  exact {
    zero := (global_iff_coact ..).2 hz
    add := (map₂_iff_coact ..).2 h
    neg := (map_iff_coact ..).2 (fun p x => by
      change _ = -a.coact p x
      exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, hz]))
  }

end OAI.NumberTheory.Transcendence.Sheets

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Comonad.Geom
section

/-!
# Functoriality across sites of the Godement comonad

We construct the maps `gMap` that move germs through a geometric morphism,
and prove compatibility with the comonad structure, coalgebras, base change,
and algebra.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}

/-- Pull a germ at `f p` back to a germ at `p`. -/
def gMap : G A (f p) → G (fun q => A (f q)) p :=
  G.lift (fun {U} s x => G.map (fun q => s (f q)) ((f.over U).coact p x)) (by
    intro _ _ _ i y
    rw [(f.map i).coact, G.map_map])

theorem gMap_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gMap (G.germ s x) = G.map (fun q => s (f q)) ((f.over U).coact p x) := rfl

theorem gMap_germ_good (s : T.Fam A U) {u : S.Fam (fun q => T.ptOver U (f q)) D}
    (hu : (f.over U).Good u) (x : S.ptOver D p) :
    f.gMap (G.germ s (u p x)) = G.germ (fun q y => s (f q) (u q y)) x := by
  rw [gMap_germ, (f.over U).coact_good hu, G.map_germ]

@[simp] theorem gMap_global (s : ∀ q, A q) :
    f.gMap (G.global s (f p)) = G.global (fun q => s (f q)) p := by
  obtain ⟨U, ⟨x⟩⟩ := T.inhabited (f p)
  obtain ⟨D, y, u, hu, rfl⟩ := (f.over U).exists_good x
  rw [G.global_eq_germ s (u p y), gMap_germ_good _ _ hu, ← G.global_eq_germ]

theorem gMap_map (g : ∀ q, A q → B q) (a : G A (f p)) :
    f.gMap (G.map g a) = G.map (fun q => g (f q)) (f.gMap a) := by
  induction a using G.inductionOn
  rw [G.map_germ, gMap_germ, gMap_germ, G.map_map]

theorem gMap_map₂ (g : ∀ q, A q → B q → C q) (a : G A (f p)) (b : G B (f p)) :
    f.gMap (G.map₂ g a b) = G.map₂ (fun q => g (f q)) (f.gMap a) (f.gMap b) := by
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

theorem gMap_pred {P : ∀ q, A q → Prop} {a : G A (f p)} (h : G.Pred P a) :
    G.Pred (fun q => P (f q)) (f.gMap a) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨f.gMap y, f.gMap_map ..⟩

@[simp] theorem extract_gMap (a : G A (f p)) : (f.gMap a).extract = a.extract := by
  induction a using G.inductionOn
  simp [gMap_germ]

theorem dup_gMap (a : G A (f p)) :
    (f.gMap a).dup = G.map (fun _ => f.gMap) (f.gMap a.dup) := by
  induction a using G.inductionOn with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

theorem coact_pull (a : Sheets A) (p : S.pt) (x : A (f p)) :
    (f.pullSheets a).coact p x = f.gMap (a.coact (f p) x) := by
  obtain ⟨U, v, s, e, hs, rfl⟩ := a.coact_repr (f p) x
  rw [e]
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good v
  rw [f.gMap_germ_good _ hu]
  exact (f.pullSheets a).coact_good (f.pull_good hu hs) _

theorem sheets_gMap :
    (f.pullSheets (G.sheets A)).Map (G.sheets _) (fun _ => f.gMap) :=
  (Sheets.map_iff_coact ..).2 (by simp [f.coact_pull, f.dup_gMap])

theorem id_gMap (q : T.pt) (a : G A q) : (id T).gMap (p := q) a = a := by
  induction a using G.inductionOn with | _ U s x =>
  exact (id T).gMap_germ_good s (T.chart_good_id U) x

theorem comp_gMap (g : Geom R S) (p : R.pt) (a : G A (f (g p))) :
    (f.comp g).gMap (p := p) a = g.gMap (f.gMap a) := by
  induction a using G.inductionOn with | _ U s x =>
  rw [f.gMap_germ, g.gMap_map]
  exact congrArg (G.map (fun q => s (f (g q)))) (g.coact_pull (f.over U) p x)

@[simp] 
theorem gMap_one [∀ q, One (A q)] : f.gMap (p := p) (A := A) 1 = 1 :=
  f.gMap_global (fun _ => 1)

@[simp] 
theorem gMap_zero [∀ q, Zero (A q)] : f.gMap (p := p) (A := A) 0 = 0 :=
  f.gMap_global (fun _ => 0)

@[simp] 
theorem gMap_mul [∀ q, Mul (A q)] (a b : G A (f p)) :
    f.gMap (a*b) = f.gMap a * f.gMap b :=
  f.gMap_map₂ (fun _ => (· * ·)) a b

@[simp] 
theorem gMap_add [∀ q, Add (A q)] (a b : G A (f p)) :
    f.gMap (a+b) = f.gMap a + f.gMap b :=
  f.gMap_map₂ (fun _ => (· + ·)) a b

@[simp] 
theorem gMap_inv [∀ q, Inv (A q)] (a : G A (f p)) : f.gMap a⁻¹ = (f.gMap a)⁻¹ :=
  f.gMap_map (fun _ => Inv.inv) a

@[simp] 
theorem gMap_neg [∀ q, Neg (A q)] (a : G A (f p)) : f.gMap (-a) = -(f.gMap a) :=
  f.gMap_map (fun _ => Neg.neg) a

@[simp] theorem gMap_smul [∀ q, SMul (A q) (B q)] (a : G A (f p)) (b : G B (f p)) :
    f.gMap (a • b) = f.gMap a • f.gMap b :=
  f.gMap_map₂ (fun _ => (· • ·)) a b

/-! ## Germ maps over a geometric morphism -/

variable {X : S.pt → Type*} {Y : S.pt → Type*}

/-- First pull back along `f`, then apply `m` to each stalk. -/
def gOver (m : ∀ p, A (f p) → X p) (a : G A (f p)) : G X p :=
  G.map m (f.gMap a)

variable (m : ∀ p, A (f p) → X p)

theorem gOver_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gOver m (G.germ s x) =
    G.map (fun q y => m q (s (f q) y)) ((f.over U).coact p x) := by
  rw [gOver, gMap_germ, G.map_map]

@[simp] theorem gOver_global (s : ∀ q, A q) :
    f.gOver m (G.global s (f p)) = G.global (fun q => m q (s (f q))) p := by
  simp [gOver]

theorem map_gOver (n : ∀ q, X q → Y q) (a : G A (f p)) :
    G.map n (f.gOver m a) = f.gOver (fun q x => n q (m q x)) a :=
  G.map_map ..

theorem gOver_map (k : ∀ q, B q → A q) (a : G B (f p)) :
    f.gOver m (G.map k a) = f.gOver (fun q x => m q (k (f q) x)) a := by
  simp [gOver, gMap_map, G.map_map]

@[simp] theorem extract_gOver (a : G A (f p)) : (f.gOver m a).extract = m p a.extract := by
  simp [gOver]

theorem dup_gOver (a : G A (f p)) :
    (f.gOver m a).dup = f.gOver (fun _ => f.gOver m) a.dup := by
  rw [gOver, G.dup_map, dup_gMap, G.map_map]; rfl

theorem sheets_gOver :
    (f.pullSheets (G.sheets A)).Map (G.sheets X) (fun _ => f.gOver m) :=
  (G.sheets_map m).comp f.sheets_gMap

theorem map_pull_iff_coact (a : Sheets A) (b : Sheets X) :
    (f.pullSheets a).Map b m ↔
    ∀ p x, b.coact p (m p x) = f.gOver m (a.coact (f p) x) := by
  rw [Sheets.map_iff_coact]
  simp [coact_pull, gOver]

theorem gOver_gOver {Z : R.pt → Type*} (g : Geom R S)
    (n : ∀ q, X (g q) → Z q) (p : R.pt) (a : G A (f (g p))) :
    g.gOver n (f.gOver m a) =
    (f.comp g).gOver (fun q x => n q (m (g q) x)) (p := p) a := by
  unfold gOver
  erw [gMap_map, G.map_map]
  exact congrArg _ (f.comp_gMap g p a).symm

theorem id_gOver (k : ∀ q, A q → B q) (p : T.pt) (a : G A p) :
    (id T).gOver (p := p) (A := A) k a = G.map k a :=
  congrArg _ (id_gMap p a)

theorem gOver_map₂ {Z : S.pt → Type*}
    (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : G A (f p)) (b : G B (f p)) :
    f.gOver v (G.map₂ h a b) = G.map₂ k (f.gOver m a) (f.gOver u b) := by
  simp only [gOver, gMap_map₂, G.map_map₂, G.map₂_map_left, G.map₂_map_right, e]

def gOverMulHom [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) : G A (f p) →* G X p where
  toFun := f.gOver (fun p => h p)
  map_one' := by rw [← G.global_one, gOver_global]; simp
  map_mul' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· * ·)) (fun _ => (· * ·)) (fun p x y => map_mul (h p) x y)

def gOverAddHom [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) : G A (f p) →+ G X p where
  toFun := f.gOver (fun p => h p)
  map_zero' := by rw [← G.global_zero, gOver_global]; simp
  map_add' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· + ·)) (fun _ => (· + ·)) (fun p x y => map_add (h p) x y)

theorem gOverMulHom_apply [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) (a : G A (f p)) :
    f.gOverMulHom h a = f.gOver (fun p => h p) a := rfl

 theorem gOverAddHom_apply [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) (a : G A (f p)) :
    f.gOverAddHom h a = f.gOver (fun p => h p) a := rfl

def gOverRingHom [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) : G A (f p) →+* G X p where
  __ := f.gOverMulHom (fun p => (h p).toMonoidHom)
  __ := f.gOverAddHom (fun p => (h p).toAddMonoidHom)

theorem gOverRingHom_apply [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) (a : G A (f p)) :
    f.gOverRingHom h a = f.gOver (fun p => h p) a := rfl

end Geom

@[simp] theorem Sheets.coact_const (S : Site) {X : Type*} (p : S.pt) (x : X) :
    (Sheets.const S X).coact p x = G.global (fun _ => x) p :=
  (Sheets.global_const S x).coact p

@[simp] theorem Site.coact_chart (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    (S.chart U).coact p x = G.germ (fun _ y => y) x :=
  (S.chart U).coact_good (S.chart_good_id U) x

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
section

/-!
# Finite products and predicates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {p : S.pt}
variable {ι : Type*} {P : ι → ∀ q, A q → Prop}

theorem pred_true (a : G A p) : Pred (fun _ _ => True) a := by
  induction a using inductionOn
  exact pred_germ _ (by simp)

theorem pred_forall_mem_iff {s : Set ι} (hs : s.Finite) (a : G A p) :
    Pred (fun q x => ∀ i ∈ s, P i q x) a ↔ ∀ i ∈ s, Pred (P i) a := by
  refine ⟨fun h i hi => h.mono (fun _ _ hh => hh _ hi), ?_⟩
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [pred_true]
  | @insert i s _ _ ih =>
    simp
    exact fun hi hs => hi.and (ih hs)

theorem pred_forall_iff [Finite ι] (a : G A p) :
    Pred (fun q x => ∀ i, P i q x) a ↔ ∀ i, Pred (P i) a := by
  simpa using pred_forall_mem_iff (P := P) Set.finite_univ a

variable {B : ι → S.pt → Type*}

/-- Represent a finite family of germs at the same plot. -/
theorem exists_common {s : Set ι} (hs : s.Finite) (a : ∀ i, G (B i) p) :
    ∃ (U : S.Obj) (x : S.ptOver U p), ∀ i ∈ s, ∃ t, germ t x = a i := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
    exact ⟨U, x, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨U, x, h⟩ := ih
    obtain ⟨V, v, y, e⟩ : ∃ V v, ∃ (y : S.ptOver V p), germ v y = a i := by
      induction a i using inductionOn
      exact ⟨_, _, _, rfl⟩
    obtain ⟨W, w, f, g, rfl, rfl⟩ := S.refine_pair x y
    refine ⟨W, w, ?_⟩
    rintro j (rfl|hj)
    · exact ⟨_, (germ_res v g w).trans e⟩
    · obtain ⟨t, ht⟩ := h j hj
      exact ⟨_, (germ_res t f w).trans ht⟩

def split (a : G (fun q => ∀ i, B i q) p) (i : ι) : G (B i) p :=
  map (fun _ x => x i) a

variable [Finite ι]

theorem inductionOnPi {F : (∀ i, G (B i) p) → Prop}
    (a : ∀ i, G (B i) p)
    (of_germ : ∀ (U : S.Obj) (s : ∀ i, S.Fam (B i) U) (x : S.ptOver U p),
      F (fun i => germ (s i) x)) : F a := by
  obtain ⟨U, x, h⟩ := exists_common Set.finite_univ a
  obtain ⟨t, e⟩ := Classical.axiom_of_choice (fun i => h i (Set.mem_univ _))
  exact funext e ▸ of_germ U t x

def splitEquiv : G (fun q => ∀ i, B i q) p ≃ (∀ i, G (B i) p) :=
  Equiv.ofBijective split <| by
    constructor
    · intro a b e
      have h : Pred (fun q (x : (∀ i, B i q) × (∀ i, B i q)) => ∀ i, x.1 i = x.2 i) (pair a b) := by
        rw [pred_forall_iff]
        intro i
        rw [pred_eq_iff]
        induction a, b using inductionOn₂
        rw [pair_germ]
        exact congrFun e i
      have h' := h.mono (fun _ _ => funext)
      rw [pred_eq_iff] at h'
      induction a, b using inductionOn₂
      rw [pair_germ] at h'; exact h'
    · intro a
      induction a using inductionOnPi with | _ U s x =>
      exact ⟨germ (fun q y i => s i q y) x, rfl⟩

def bundle (a : ∀ i, G (B i) p) : G (fun q => ∀ i, B i q) p :=
  splitEquiv.symm a

@[simp] theorem split_bundle (a : ∀ i, G (B i) p) : split (bundle a) = a :=
  splitEquiv.apply_symm_apply ..

@[simp] theorem bundle_split (a : G (fun q => ∀ i, B i q) p) : bundle (split a) = a :=
  splitEquiv.symm_apply_apply ..

@[simp] theorem bundle_germ {U : S.Obj} (s : ∀ i, S.Fam (B i) U) (x : S.ptOver U p) :
    bundle (fun i => germ (s i) x) = germ (fun q y i => s i q y) x :=
  bundle_split (B := B) (germ (fun q y i => s i q y) x)

@[simp] theorem extract_bundle (a : ∀ i, G (B i) p) (i : ι) :
    (bundle a).extract i = (a i).extract := by
  induction a using inductionOnPi; simp

theorem dup_bundle (a : ∀ i, G (B i) p) :
    (bundle a).dup = map (fun _ => bundle) (bundle (fun i => (a i).dup)) := by
  induction a using inductionOnPi; simp

theorem gMap_bundle {T : Site} (f : Geom T S) (q : T.pt)
    (a : ∀ i, G (B i) (f q)) :
    f.gMap (bundle a) = bundle (fun i => f.gMap (a i)) := by
  induction a using inductionOnPi with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
open CategoryTheory

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}

/-- A predicate on the stalks defines a subsheaf. -/
def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))

theorem open_iff_coact (a : Sheets A) (P : ∀ p, A p → Prop) :
    a.Open P ↔ ∀ p x, P p x → G.Pred P (a.coact p x) := by
  constructor
  · intro h p x hx
    obtain ⟨_, y, s, e, hs, rfl⟩ := a.coact_repr p x
    rw [e, G.pred_germ_iff]
    exact h hs y hx
  · intro h _ _ hs _ x hx
    rw [← G.pred_germ_iff, ← a.coact_good hs]
    exact h _ _ hx

theorem Open.coact (h : a.Open P) {p : S.pt} {x : A p} (hx : P p x) :
    G.Pred P (a.coact p x) := (a.open_iff_coact _).1 h p x hx

theorem open_true (a : Sheets A) : a.Open (fun _ _ => True) :=
  (a.open_iff_coact _).2 (fun _ _ _ => G.pred_true _)

theorem open_false (a : Sheets A) : a.Open (fun _ _ => False) :=
  (a.open_iff_coact _).2 (fun _ _ => False.elim)

theorem Open.and (hp : a.Open P) (hq : a.Open Q) :
    a.Open (fun p x => P p x ∧ Q p x) :=
  (a.open_iff_coact _).2 (fun _ _ h => (hp.coact h.1).and (hq.coact h.2))

theorem open_forall {ι : Type*} [Finite ι] {P : ι → ∀ p, A p → Prop}
    (hp : ∀ i, a.Open (P i)) : a.Open (fun p x => ∀ i, P i p x) :=
  (a.open_iff_coact _).2 (fun _ _ h =>
    (G.pred_forall_iff _).2 (fun i => (hp i).coact (h i)))

theorem Open.or (hp : a.Open P) (hq : a.Open Q) :
    a.Open (fun p x => P p x ∨ Q p x) :=
  (a.open_iff_coact _).2 (fun _ _ h => h.elim
    (fun l => (hp.coact l).mono (fun _ _ => Or.inl))
    (fun r => (hq.coact r).mono (fun _ _ => Or.inr)))

theorem open_exists {ι : Sort*} {P : ι → ∀ p, A p → Prop}
    (hp : ∀ i, a.Open (P i)) : a.Open (fun p x => ∃ i, P i p x) :=
  (a.open_iff_coact _).2 (fun _ _ ⟨i, h⟩ =>
    ((hp i).coact h).mono (fun _ _ h => ⟨i, h⟩))

theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp

theorem Open.preimage (hp : a.Open P) {f : ∀ p, B p → A p} (hf : b.Map a f) :
    b.Open (fun p x => P p (f p x)) := by
  intro _ _ hs _ x hx
  exact hp (hf hs) x hx

theorem Open.image (hp : a.Open P) {f : ∀ p, A p → B p} (hf : a.Map b f) :
    b.Open (fun p y => ∃ x, P p x ∧ f p x = y) := by
  rw [open_iff_coact]
  rintro p _ ⟨x, hx, rfl⟩
  rw [hf.coact]
  exact (hp.coact hx).map (fun _ u h => ⟨u, h, rfl⟩)

theorem Map.open_range {f : ∀ p, A p → B p} (hf : a.Map b f) :
    b.Open (fun p y => ∃ x, f p x = y) := by
  simpa using a.open_true.image hf

theorem Map.open_equal {f g : ∀ p, A p → B p} (hf : a.Map b f) (hg : a.Map b g) :
    a.Open (fun p x => f p x = g p x) := by
  intro _ _ hs _ x h
  exact b.local_eq (hf hs) (hg hs) x h

theorem Open.pull {T : Site} (hp : a.Open P) (f : Geom T S) :
    (f.pullSheets a).Open (fun p => P (f p)) := by
  rw [open_iff_coact]
  intro p x hx
  rw [Geom.coact_pull]
  exact f.gMap_pred (hp.coact hx)

/-- Sheaf induced on a family by an injection with open range. -/
def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩

theorem map_induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) :
    (a.induceOpen i hi ho).Map a i := fun _ _ h => h

theorem Map.eq_induceOpen {i : ∀ p, B p → A p} (h : b.Map a i)
    (hi : ∀ p, Function.Injective (i p)) :
    b = a.induceOpen i hi h.open_range :=
  eq_of_le (fun _ _ hs => h hs)

theorem pull_induceOpen {T : Site} (f : Geom T S)
    (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) :
    f.pullSheets (a.induceOpen i hi ho) =
      (f.pullSheets a).induceOpen (fun p => i (f p)) (fun p => hi (f p)) (ho.pull f) :=
  (f.pull_map (a.map_induceOpen i hi ho)).eq_induceOpen _

def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))

theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h

theorem Open.pull_sub {T : Site} (hp : a.Open P) (f : Geom T S) :
    f.pullSheets hp.sub = (hp.pull f).sub := pull_induceOpen ..

end OAI.NumberTheory.Transcendence.Sheets

end
end
end
