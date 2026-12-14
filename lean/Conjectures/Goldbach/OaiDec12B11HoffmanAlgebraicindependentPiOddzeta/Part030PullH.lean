import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part008Pairing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part019Shuffle
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part020Fiber
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part021CohNat

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Betti.Frame
section

/-!
# Cochains represented on generators, and their chains

A frame `F` is a functor in coefficients `A ↦ F.cochain A` (a cochain
complex) together with an identification degreewise with all functions
from a set of generators `F.gen i` to `A`.

This allows constructing a chain complex for `F` automatically: terms are
`F.gen i →₀ A`; mapping this out to `B` represents cochains with
coefficients in `A →+ B`. So we transpose the differential simply using
Yoneda; there are no finiteness conditions to check. Similarly any natural
map of cochains induces a chain map in the other direction.

We provide both orientations of the degrees:
* Natural orientation, degree i chains are `F.gen i →₀ A`.
  Boundary operator `F.boundary (h : i + 1 = j)`.
* As `F.chain A : Cx`, degrees negated. `F.chainEq i (h : i + j = 0)`
  identifies the term in cohomological degree j with `F.gen i →₀ A`.

This file provides the additive adjunction with `A →+ B`. See elsewhere
for duality over fields.
-/

section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Betti

/-- A cochain complex functor in coefficients, represented degreewise. -/
structure Frame where
  cochain (A : Type) [AddCommGroup A] : Cx.{0}
  post {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (Cx.Hom (cochain A) (cochain B))
  gen : ℤ → Type
  eval {A : Type} [AddCommGroup A] {i : ℤ} : (cochain A).E i ≃+ (gen i → A)
  eval_post {A B : Type} [AddCommGroup A] [AddCommGroup B] {i : ℤ} (f : A →+ B)
      (x : (cochain A).E i) (s : gen i) :
    eval ((post f).f i x) s = f (eval x s)

namespace Frame

@[simp] alias projb580p0 := eval_post

variable (F : Frame) {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {i j k : ℤ}

lemma eval_ext {x y : (F.cochain A).E i} (h : ∀ s, F.eval x s = F.eval y s) : x = y :=
  F.eval.injective (funext h)

@[simp] lemma post_id : F.post (AddMonoidHom.id A) = Cx.Hom.id _ := by
  apply Cx.Hom.ext; intro _ _
  apply eval_ext
  simp

@[simp] lemma post_comp (g : B →+ C) (f : A →+ B) :
    F.post (g.comp f) = (F.post g).comp (F.post f) := by
  apply Cx.Hom.ext; intro _ _
  apply eval_ext
  simp

@[simp] lemma post_zero : F.post (0 : A →+ B) = 0 := by
  apply Cx.Hom.ext; intro _ _
  apply eval_ext
  simp

@[simp] lemma post_add (f g : A →+ B) : F.post (f + g) = F.post f + F.post g := by
  apply Cx.Hom.ext; intro _ _
  apply eval_ext
  simp

/-! ## Category of frames -/

/-- A map of frames: transformation on cochains in the opposite direction. -/
structure Hom (F G : Frame) where
  pull (A : Type) [AddCommGroup A] : (Cx.Hom (G.cochain A) (F.cochain A))
  naturality {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    (F.post g).comp (pull A) = (pull B).comp (G.post g)

section

variable {F} {G H : Frame}

lemma Hom.pull_injective : Function.Injective (fun f : Hom F G => @f.pull) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma Hom.ext {f g : Hom F G} (h : ∀ A [AddCommGroup A], f.pull A = g.pull A) : f = g :=
  Hom.pull_injective (by funext A a; exact h A)

instance : Category Frame where
  Hom := Hom
  id F :=
    { pull := fun _ _ => Cx.Hom.id _
      naturality := fun _ => rfl }
  comp f g :=
    { pull := fun A _ => (f.pull A).comp (g.pull A)
      naturality := fun h => by
        rw [← Cx.Hom.comp_assoc, f.naturality, Cx.Hom.comp_assoc, g.naturality]
        rfl }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma hom_ext {f g : F ⟶ G} (h : ∀ A [AddCommGroup A], f.pull A = g.pull A) :
    f = g := Hom.ext h

@[simp] lemma id_pull : Hom.pull (𝟙 F) A = Cx.Hom.id _ := rfl

@[simp] lemma comp_pull (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).pull A = (f.pull A).comp (g.pull A) := rfl

lemma Hom.post_pull (f : F ⟶ G) (g : A →+ B) (x : (G.cochain A).E i) :
    (F.post g).f i ((f.pull A).f i x) = (f.pull B).f i ((G.post g).f i x) :=
  congrArg (fun h : (Cx.Hom (_) (_)) => h.f i x) (f.naturality g)

end

/-! ## Chains and the evaluation adjunction -/

/-- Cochains with values in `A →+ B` identify with additive maps from
chains with coefficients in `A` to `B`. -/
def adj : (F.cochain (A →+ B)).E i ≃+ ((F.gen i →₀ A) →+ B) :=
  F.eval.trans Finsupp.liftAddHom

@[simp] lemma adj_single (x : (F.cochain (A →+ B)).E i) (s : F.gen i) (a : A) :
    F.adj x (.single s a) = F.eval x s a :=
  Finsupp.liftAddHom_apply_single ..

lemma adj_ext {c d : F.gen i →₀ A}
    (h : ∀ (B : Type) [AddCommGroup B] (x : (F.cochain (A →+ B)).E i),
      F.adj x c = F.adj x d) : c = d := by
  simpa using h _ (F.adj.symm (AddMonoidHom.id _))

lemma adj_post (f : B →+ C) (x : (F.cochain (A →+ B)).E i) (c : F.gen i →₀ A) :
    F.adj ((F.post (AddMonoidHom.compHom f)).f i x) c = f (F.adj x c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp [h, g]
  | single => rw [adj_single, eval_post, adj_single]; rfl

/-- Change of coefficients on chains. -/
def coeff (f : A →+ B) : (F.gen i →₀ A) →+ F.gen i →₀ B :=
  Finsupp.mapRange.addMonoidHom f

@[simp] lemma coeff_single (f : A →+ B) (s : F.gen i) (a : A) :
    F.coeff f (.single s a) = .single s (f a) := by simp [coeff]

@[simp] lemma coeff_apply (f : A →+ B) (c : F.gen i →₀ A) (s : F.gen i) :
    F.coeff f c s = f (c s) := rfl

lemma adj_coeff (f : A →+ B) (x : (F.cochain (B →+ C)).E i) (c : F.gen i →₀ A) :
    F.adj x (F.coeff f c) = F.adj ((F.post (AddMonoidHom.compHom' f)).f i x) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp [h, g]
  | single => rw [coeff_single, adj_single, adj_single, eval_post]; rfl

/-- Universal cochain: corresponds to identity under adjunction. -/
def universal (A : Type) [AddCommGroup A] (i : ℤ) :
    (F.cochain (A →+ F.gen i →₀ A)).E i :=
  F.adj.symm (AddMonoidHom.id _)

@[simp] lemma adj_universal : F.adj (F.universal A i) = AddMonoidHom.id _ :=
  F.adj.apply_symm_apply _

@[simp] lemma eval_universal (s : F.gen i) (a : A) :
    F.eval (F.universal A i) s a = Finsupp.single s a := by
  rw [← adj_single, adj_universal]
  rfl

@[simp] lemma post_universal (x : (F.cochain (A →+ B)).E i) :
    (F.post (AddMonoidHom.compHom (F.adj x))).f i (F.universal A i) = x := by
  apply F.adj.injective
  exact AddMonoidHom.ext fun c => by rw [adj_post, adj_universal]; rfl

/-! ## Boundary operator -/

/-- The boundary operator with coefficients in A. -/
def boundary (h : i + 1 = j) : (F.gen j →₀ A) →+ F.gen i →₀ A :=
  F.adj ((F.cochain _).d h (F.universal A i))

lemma adj_boundary (h : i + 1 = j) (x : (F.cochain (A →+ B)).E i) (c : F.gen j →₀ A) :
    F.adj x (F.boundary h c) = F.adj ((F.cochain _).d h x) c := by
  rw [boundary, ← adj_post, ← Cx.Hom.comm, post_universal]

lemma boundary_single (h : i + 1 = j) (s : F.gen j) (a : A) :
    F.boundary h (.single s a) =
      F.eval ((F.cochain _).d h (F.universal A i)) s a :=
  F.adj_single _ _ _

@[simp] lemma boundary_boundary (h : i + 1 = j) (g : j + 1 = k) (c : F.gen k →₀ A) :
    F.boundary h (F.boundary g c) = 0 := by
  apply F.adj_ext
  simp [adj_boundary]

lemma boundary_coeff (h : i + 1 = j) (f : A →+ B) (c : F.gen j →₀ A) :
    F.boundary h (F.coeff f c) = F.coeff f (F.boundary h c) := by
  apply F.adj_ext
  simp [adj_boundary, adj_coeff]

/-! ## Pushforward on chains -/

namespace Hom

variable {F} {G H : Frame}

/-- The pushforward on chains with coefficients in A. -/
def push (f : F ⟶ G) : (F.gen i →₀ A) →+ G.gen i →₀ A :=
  F.adj ((f.pull _).f i (G.universal A i))

lemma adj_push (f : F ⟶ G) (x : (G.cochain (A →+ B)).E i) (c : F.gen i →₀ A) :
    G.adj x (f.push c) = F.adj ((f.pull _).f i x) c := by
  rw [push, ← adj_post, post_pull, post_universal]

lemma push_single (f : F ⟶ G) (s : F.gen i) (a : A) :
    f.push (.single s a) = F.eval ((f.pull _).f i (G.universal A i)) s a :=
  F.adj_single _ _ _

@[simp] lemma id_push (c : F.gen i →₀ A) : push (𝟙 F) c = c := by
  apply F.adj_ext
  simp [adj_push]

@[simp] lemma comp_push (f : F ⟶ G) (g : G ⟶ H) (c : F.gen i →₀ A) :
    (f ≫ g).push c = g.push (f.push c) := by
  apply H.adj_ext
  simp [adj_push]

lemma boundary_push (f : F ⟶ G) (h : i + 1 = j) (c : F.gen j →₀ A) :
    G.boundary h (f.push c) = f.push (F.boundary h c) := by
  apply G.adj_ext
  simp [adj_boundary, adj_push]

lemma coeff_push (f : F ⟶ G) (g : A →+ B) (c : F.gen i →₀ A) :
    G.coeff g (f.push c) = f.push (F.coeff g c) := by
  apply G.adj_ext
  simp [adj_coeff, adj_push, post_pull]

end Hom

/-! ## Chain complex, in cohomological indexing -/

/-- Chains with coefficients in A, with degrees negated.
No sign is applied to the boundary operator. -/
def chain (A : Type) [AddCommGroup A] : Cx where
  E i := .of (F.gen (-i) →₀ A)
  d h := F.boundary (by omega)
  d_d _ _ _ := F.boundary_boundary ..

def chainEq (i : ℤ) (h : i + j = 0) : (F.chain A).E j ≃+ (F.gen i →₀ A) := by
  obtain rfl : i = -j := by omega
  exact AddEquiv.refl _

lemma chainEq_d {l : ℤ} (g : i + 1 = j) (h : i + l = 0) (e : k + 1 = l)
    (c : (F.chain A).E k) :
    F.chainEq i h ((F.chain A).d e c) =
      F.boundary g (F.chainEq j (by omega) c) := by
  obtain rfl : i = -l := by omega
  obtain rfl : j = -k := by omega
  rfl

lemma d_chainEq_symm {l : ℤ} (g : i + 1 = j) (h : j + k = 0) (e : k + 1 = l)
    (c : F.gen j →₀ A) :
    (F.chain A).d e ((F.chainEq j h).symm c) =
      (F.chainEq i (by omega)).symm (F.boundary g c) := by
  obtain rfl : i = -l := by omega
  obtain rfl : j = -k := by omega
  rfl

lemma chain_cycle_iff (g : i + 1 = j) (h : j + k = 0) (c : (F.chain A).E k) :
    (F.chain A).Cycle c ↔ F.boundary g (F.chainEq j h c) = 0 := by
  rw [Cx.Cycle, ← chainEq_d (l := k+1) _ g (by omega) rfl]
  simp

def chainPost (g : A →+ B) : (Cx.Hom (F.chain A) (F.chain B)) where
  f _ := F.coeff g
  comm _ _ := F.boundary_coeff ..

@[simp] lemma chainEq_chainPost (g : A →+ B) (h : i + j = 0) (c : (F.chain A).E j) :
    F.chainEq i h ((F.chainPost g).f j c) = F.coeff g (F.chainEq i h c) := by
  obtain rfl : i = -j := by omega
  rfl

@[simp] lemma chainPost_id : F.chainPost (AddMonoidHom.id A) = Cx.Hom.id _ := by
  apply Cx.Hom.ext; intro j c
  exact Finsupp.ext fun _ => rfl

@[simp] lemma chainPost_comp (f : B →+ C) (g : A →+ B) :
    F.chainPost (f.comp g) = (F.chainPost f).comp (F.chainPost g) := by
  apply Cx.Hom.ext; intro j c
  exact Finsupp.ext fun _ => rfl

namespace Hom

variable {F} {G H : Frame}

def chainMap (f : F ⟶ G) (A : Type) [AddCommGroup A] : (Cx.Hom (F.chain A) (G.chain A)) where
  f _ := f.push
  comm _ _ := f.boundary_push ..

@[simp] lemma chainEq_chainMap (f : F ⟶ G) (h : i + j = 0) (c : (F.chain A).E j) :
    G.chainEq i h ((f.chainMap A).f j c) = f.push (F.chainEq i h c) := by
  obtain rfl : i = -j := by omega
  rfl

@[simp] lemma id_chainMap : chainMap (𝟙 F) A = Cx.Hom.id _ :=
  Cx.Hom.ext fun _ c => id_push c

@[simp] lemma comp_chainMap (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).chainMap A = (g.chainMap A).comp (f.chainMap A) :=
  Cx.Hom.ext fun _ c => comp_push f g c

lemma chainPost_chainMap (f : F ⟶ G) (g : A →+ B) :
    (G.chainPost g).comp (f.chainMap A) = (f.chainMap B).comp (F.chainPost g) :=
  Cx.Hom.ext fun _ c => f.coeff_push g c

end Hom

/-! ## Evaluation pairing -/

section

variable (p : A →+ B →+ C)

/-- Evaluation via an arbitrary bi-additive pairing on coefficients.
Cochain argument first. -/
def pair : (F.cochain A).E i →+ (F.gen i →₀ B) →+ C :=
  F.adj.toAddMonoidHom.comp ((F.post p).f i)

@[simp] lemma pair_single (x : (F.cochain A).E i) (s : F.gen i) (b : B) :
    F.pair p x (.single s b) = p (F.eval x s) b := by
  rw [pair, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, adj_single, eval_post]

lemma pair_boundary (h : i + 1 = j) (x : (F.cochain A).E i) (c : F.gen j →₀ B) :
    F.pair p x (F.boundary h c) = F.pair p ((F.cochain A).d h x) c := by
  simp [pair, adj_boundary]

lemma pair_push {F G : Frame} (f : F ⟶ G) (x : (G.cochain A).E i) (c : F.gen i →₀ B) :
    G.pair p x (f.push c) = F.pair p ((f.pull A).f i x) c := by
  simp [pair, Hom.adj_push, Hom.post_pull]

lemma pair_boundary_zero (h : i + 1 = j) {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    (c : F.gen j →₀ B) : F.pair p x (F.boundary h c) = 0 := by
  simp [pair_boundary, hx.d_zero]

end

/-! ## Positive indexing: cycles and their classes -/

def IsCycle (c : F.gen i →₀ A) : Prop :=
  F.boundary (sub_add_cancel i 1) c = 0

lemma isCycle_iff (h : i + 1 = j) (c : F.gen j →₀ A) :
    F.IsCycle c ↔ F.boundary h c = 0 := by
  obtain rfl : i = j - 1 := by omega
  rfl

@[simp] lemma isCycle_chainEq (h : i + j = 0) (c : (F.chain A).E j) :
    F.IsCycle (F.chainEq i h c) ↔ (F.chain A).Cycle c :=
  (F.chain_cycle_iff (sub_add_cancel i 1) h c).symm

@[simp] lemma cycle_chainEq_symm (h : i + j = 0) (c : F.gen i →₀ A) :
    (F.chain A).Cycle ((F.chainEq i h).symm c) ↔ F.IsCycle c := by
  rw [← F.isCycle_chainEq h, AddEquiv.apply_symm_apply]

@[simp] lemma isCycle_zero : F.IsCycle (0 : F.gen i →₀ A) := map_zero _

@[simp] lemma isCycle_boundary (h : i + 1 = j) (c : F.gen j →₀ A) :
    F.IsCycle (F.boundary h c) := F.boundary_boundary ..

namespace IsCycle

variable {F}

lemma boundary_zero {c : F.gen j →₀ A} (hc : F.IsCycle c) (h : i + 1 = j) :
    F.boundary h c = 0 := (F.isCycle_iff h c).mp hc

variable {c d : F.gen i →₀ A}

@[simp] lemma add (hc : F.IsCycle c) (hd : F.IsCycle d) : F.IsCycle (c + d) := by
  simp [IsCycle, hc.boundary_zero, hd.boundary_zero]

@[simp] lemma neg (hc : F.IsCycle c) : F.IsCycle (-c) := by
  simp [IsCycle, hc.boundary_zero]

@[simp] lemma coeff (hc : F.IsCycle c) (f : A →+ B) : F.IsCycle (F.coeff f c) := by
  simp [IsCycle, boundary_coeff, hc.boundary_zero]

@[simp] lemma push (hc : F.IsCycle c) {G : Frame} (f : F ⟶ G) : G.IsCycle (f.push c) := by
  simp [IsCycle, Hom.boundary_push, hc.boundary_zero]

end IsCycle

/-- Class in homology of a cycle. -/
def cycleClass (h : i + j = 0) (c : F.gen i →₀ A) : (F.chain A).H j :=
  (F.chain A).cl ((F.chainEq i h).symm c)

@[simp] lemma cycleClass_chainEq (h : i + j = 0) (c : (F.chain A).E j) :
    F.cycleClass h (F.chainEq i h c) = (F.chain A).cl c := by simp [cycleClass]

lemma cycleClass_surj (h : i + j = 0) (a : (F.chain A).H j) :
    ∃ c, F.IsCycle c ∧ F.cycleClass h c = a := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj a
  exact ⟨F.chainEq i h c, (F.isCycle_chainEq h _).mpr hc, F.cycleClass_chainEq h c⟩

@[simp] lemma cycleClass_zero (h : i + j = 0) :
    F.cycleClass h (0 : F.gen i →₀ A) = 0 := by simp [cycleClass]

@[simp] lemma cycleClass_add (h : i + j = 0) {c d : F.gen i →₀ A}
    (hc : F.IsCycle c) (hd : F.IsCycle d) :
    F.cycleClass h (c + d) = F.cycleClass h c + F.cycleClass h d := by
  simp [cycleClass, hc, hd]

lemma cycleClass_eq_zero (h : i + j = 0) (g : i + 1 = k)
    {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    F.cycleClass h c = 0 ↔ ∃ d, F.boundary g d = c := by
  obtain rfl : i = -j := by omega
  obtain rfl : k = -(j - 1) := by omega
  exact Cx.cl_eq_zero ((F.cycle_chainEq_symm h c).mpr hc)

@[simp] lemma chainPost_cycleClass (f : A →+ B) (h : i + j = 0)
    {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    (F.chainPost f).H j (F.cycleClass h c) = F.cycleClass h (F.coeff f c) := by
  obtain rfl : i = -j := by omega
  exact Cx.Hom.H_cl _ ((F.cycle_chainEq_symm h c).mpr hc)

@[simp] lemma Hom.chainMap_cycleClass {F G : Frame} (f : F ⟶ G) (h : i + j = 0)
    {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    (f.chainMap A).H j (F.cycleClass h c) = G.cycleClass h (f.push c) := by
  obtain rfl : i = -j := by omega
  exact Cx.Hom.H_cl _ ((F.cycle_chainEq_symm h c).mpr hc)

/-! ## Evaluation descends to (co)homology -/

variable (p : A →+ B →+ C)

lemma pair_bdry_zero {x : (F.cochain A).E i} (hx : (F.cochain A).Bdry x)
    {c : F.gen i →₀ B} (hc : F.IsCycle c) : F.pair p x c = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [← pair_boundary, hc.boundary_zero, map_zero]

/-- Evaluate cohomology classes on a cycle. Totalized by zero on non-cycles. -/
def cycleEval (c : F.gen i →₀ B) : (F.cochain A).H i →+ C := by
  classical
  exact if hc : F.IsCycle c then
    (F.cochain A).desc (fun x => F.pair p x c)
      (by intro x y _ _; simp)
      (fun _ hx => F.pair_bdry_zero p hx hc)
  else 0

@[simp] lemma cycleEval_cl {c : F.gen i →₀ B} (hc : F.IsCycle c)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x) :
    F.cycleEval p c ((F.cochain A).cl x) = F.pair p x c := by
  simp [cycleEval, hc, hx]

@[simp] lemma cycleEval_add {c d : F.gen i →₀ B} (hc : F.IsCycle c) (hd : F.IsCycle d) :
    F.cycleEval p (c + d) = F.cycleEval p c + F.cycleEval p d := by
  apply Cx.H_ext
  intro x hx
  simp [hc, hd, hx]

@[simp] lemma cycleEval_boundary (h : i + 1 = j) (c : F.gen j →₀ B) :
    F.cycleEval p (F.boundary h c) = 0 := by
  apply Cx.H_ext
  intro x hx
  rw [cycleEval_cl _ _ (isCycle_boundary ..) hx, pair_boundary_zero _ _ _ hx]
  rfl

lemma cycleEval_push {F G : Frame} (f : F ⟶ G)
    {c : F.gen i →₀ B} (hc : F.IsCycle c) (a : (G.cochain A).H i) :
    G.cycleEval p (f.push c) a = F.cycleEval p c ((f.pull A).H i a) := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj a
  simp [hx, hc, pair_push]

/-- Evaluation of cohomology against homology. -/
def pairH (h : i + j = 0) : (F.cochain A).H i →+ (F.chain B).H j →+ C :=
  AddMonoidHom.flip <|
    (F.chain B).desc (fun c => F.cycleEval p (F.chainEq i h c))
      (by intro c d hc hd; simp [hc, hd])
      (by rintro _ ⟨c, rfl⟩; rw [chainEq_d _ (j := i + 1) rfl, cycleEval_boundary])

lemma pairH_cl_right (h : i + j = 0) (a : (F.cochain A).H i)
    {c : (F.chain B).E j} (hc : (F.chain B).Cycle c) :
    F.pairH p h a ((F.chain B).cl c) = F.cycleEval p (F.chainEq i h c) a := by
  simp [pairH, hc]

@[simp] lemma pairH_cycleClass (h : i + j = 0) (a : (F.cochain A).H i)
    {c : F.gen i →₀ B} (hc : F.IsCycle c) :
    F.pairH p h a (F.cycleClass h c) = F.cycleEval p c a := by
  simp [cycleClass, pairH_cl_right, hc]

@[simp] lemma pairH_cl (h : i + j = 0)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    {c : (F.chain B).E j} (hc : (F.chain B).Cycle c) :
    F.pairH p h ((F.cochain A).cl x) ((F.chain B).cl c) = F.pair p x (F.chainEq i h c) := by
  simp [pairH_cl_right, hx, hc]

lemma pairH_map {F G : Frame} (f : F ⟶ G) (h : i + j = 0)
    (a : (G.cochain A).H i) (b : (F.chain B).H j) :
    G.pairH p h a ((f.chainMap B).H j b) = F.pairH p h ((f.pull A).H i a) b := by
  obtain ⟨c, hc, rfl⟩ := F.cycleClass_surj h b
  simp [hc, cycleEval_push]

/-! ## Compatibility with coefficient maps -/

variable {A' B' C' : Type} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  (q : A' →+ B' →+ C') (f : A →+ A') (g : B →+ B') (t : C →+ C')
  (comm : ∀ a b, t (p a b) = q (f a) (g b))
include comm

lemma map_pair (x : (F.cochain A).E i) (c : F.gen i →₀ B) :
    t (F.pair p x c) = F.pair q ((F.post f).f i x) (F.coeff g c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h, k]
  | single => simp [comm]

lemma map_cycleEval {c : F.gen i →₀ B} (hc : F.IsCycle c) (a : (F.cochain A).H i) :
    t (F.cycleEval p c a) = F.cycleEval q (F.coeff g c) ((F.post f).H i a) := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj a
  simp [hx, hc, map_pair F p q f g t comm]

lemma map_pairH (h : i + j = 0) (a : (F.cochain A).H i) (b : (F.chain B).H j) :
    t (F.pairH p h a b) = F.pairH q h ((F.post f).H i a) ((F.chainPost g).H j b) := by
  obtain ⟨c, hc, rfl⟩ := F.cycleClass_surj h b
  simp [hc, map_cycleEval F p q f g t comm]

end Frame
end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Chain
section

/-!
# Singular chains

As for singular cochains, we also work with chains on simplicial sets.
Here we install frames for both cases. In particular

* `chain A X`, `SS.chain A K` are the chain complexes with coefficients
  in the additive group `A`, in **cohomological indexing**.
* `chainGen n (by omega) s a` (resp. `SS.mk`) is the chain (in degree
  negating n) formed from an n-simplex s and coefficient a.
* `push A f`, `SS.push A f` are the chain maps.
* Use the frame API for duality; e.g. `(frame X).pairH p` for the
  evaluation on (co)homology via a pairing p of coefficients.

When mixing frame and more concrete APIs, projections of frames are
transparent by design for rewriting. This means the simplifier can
unfold them and lose syntactic matches. Try `rw` or `simp -proj`.
-/

section

noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {i j : ℤ} {n : ℕ}

namespace SS

variable {K L M : SSet.{0}}

-- A named equivalence here keeps the simplifier from losing
-- the identification when it reduces projections of `frame`.
def genEval : (cochain A K).E i ≃+ (Gen K i → A) :=
  AddEquiv.refl _

abbrev frame (K : SSet.{0}) : Frame where
  cochain A _ := cochain A K
  post := post K
  gen := Gen K
  eval := genEval
  eval_post _ _ _ := rfl

abbrev frameMap (f : K ⟶ L) : frame K ⟶ frame L where
  pull A _ := pull A f
  naturality _ := rfl

@[simp] lemma frameMap_id : frameMap (𝟙 K) = 𝟙 _ := by
  apply Frame.hom_ext
  intro A _
  exact pull_id

@[simp] lemma frameMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    frameMap (f ≫ g) = frameMap f ≫ frameMap g := by
  apply Frame.hom_ext
  intro A _
  exact pull_comp _ _

/-! ### Generators -/

def gen (n : ℕ) (h : (n : ℤ) = i) : K _⦋n⦌ ≃ (frame K).gen i := by
  subst i; exact Equiv.refl _

lemma exists_gen (s : (frame K).gen i) :
    ∃ (n : ℕ) (h : (n : ℤ) = i) (t : K _⦋n⦌), gen n h t = s := by
  cases i with
  | ofNat n => exact ⟨n, rfl, s, rfl⟩
  | negSucc => exact isEmptyElim s

@[simp] lemma eval_gen (h : (n : ℤ) = i) (x : (cochain A K).E i) (s : K _⦋n⦌) :
    (frame K).eval x (gen n h s) = eval n h x s := by
  subst i; rfl

@[simp] lemma push_gen (f : K ⟶ L) (h : (n : ℤ) = i) (s : K _⦋n⦌) (a : A) :
    (frameMap f).push (.single (gen n h s) a) =
      .single (gen n h (f.app _ s)) a := by
  subst i
  rw [Frame.Hom.push_single]
  exact (frame L).eval_universal (gen n rfl (f.app _ s)) a

lemma boundary_gen (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) = j)
    (s : K _⦋n + 1⦌) (a : A) :
    (frame K).boundary g (.single (gen (n + 1) h s) a) =
      altSum fun l => Finsupp.single (gen n (by omega) (K.δ l s)) a := by
  rw [Frame.boundary_single, eval_gen, eval_d]
  refine (map_altSum (AddMonoidHom.eval (N := (frame K).gen i →₀ A) a) _).trans ?_
  congr 1
  funext l
  rw [← eval_gen]
  exact Frame.eval_universal ..

lemma boundary_zero (g : i + 1 = j) (h : 0 = j)
    (c : (frame K).gen j →₀ A) : (frame K).boundary g c = 0 := by
  obtain rfl : i = Int.negSucc 0 := by omega
  exact Finsupp.ext (fun s => isEmptyElim s)

/-! ### Chains -/

abbrev chain (A : Type) [AddCommGroup A] (K : SSet.{0}) : Cx :=
  (frame K).chain A

lemma chain_isLE : (chain A K).IsLE 0 := by
  intro i hi
  refine ⟨fun _ _ => Finsupp.ext fun s => ?_⟩
  obtain ⟨n, h, _, _⟩ := exists_gen s
  omega

/-- Chain of an individual simplex. The index equality is due to
using cohomological indexing on chains. -/
def mk (n : ℕ) (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) :
    A →+ (chain A K).E i :=
  Finsupp.singleAddHom (gen n (by omega : (n : ℤ) = -i) s)

@[simp] lemma chainEq_mk (g : j + i = 0) (h : (n : ℤ) + i = 0)
    (s : K _⦋n⦌) (a : A) :
    (frame K).chainEq j g (mk n h s a) = Finsupp.single (gen n (by omega) s) a := by
  obtain rfl : j = -i := by omega
  rfl

lemma d_mk (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) + i = 0)
    (s : K _⦋n + 1⦌) (a : A) :
    (chain A K).d g (mk (n + 1) h s a) =
      altSum fun l => mk n (by omega) (K.δ l s) a :=
  boundary_gen (i := -j) (j := -i) (by omega) (by omega) s a

lemma chain_d_zero (g : i + 1 = j) (h : i = 0) (c : (chain A K).E i) :
    (chain A K).d g c = 0 :=
  (chain_isLE _ (by omega)).allEq _ _

lemma induction {motive : (chain A K).E i → Prop} (c : (chain A K).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (mk : ∀ (n : ℕ) (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) (a : A), motive (mk n h s a)) :
    motive c := by
  refine Finsupp.induction_linear (motive := motive) c zero add ?_
  intro s a
  obtain ⟨n, h, t, rfl⟩ := exists_gen s
  exact mk n (by omega) t a

lemma inductionAt (n : ℕ) (h : (n : ℤ) + i = 0) {motive : (chain A K).E i → Prop}
    (c : (chain A K).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (mk : ∀ (s : K _⦋n⦌) (a : A), motive (mk n h s a)) :
    motive c := by
  refine induction c zero add ?_
  intro m hm
  obtain rfl : m = n := by omega
  exact mk

section

variable {D : Type*} [AddCommGroup D]

def liftAt (n : ℕ) (h : (n : ℤ) + i = 0) (f : K _⦋n⦌ → A →+ D) :
    (chain A K).E i →+ D :=
  Finsupp.liftAddHom fun s => f ((gen n (by omega : (n : ℤ) = -i)).symm s)

@[simp] lemma liftAt_mk (h : (n : ℤ) + i = 0) (f : K _⦋n⦌ → A →+ D)
    (s : K _⦋n⦌) (a : A) :
    liftAt n h f (mk n h s a) = f s a := by
  let e := gen (K := K) n (by omega : (n : ℤ) = -i)
  exact (Finsupp.liftAddHom_apply_single (fun t => f (e.symm t)) (e s) a).trans
    (by rw [e.symm_apply_apply])

def lift (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → K _⦋n⦌ → A →+ D) :
    (chain A K).E i →+ D :=
  if h : i ≤ 0 then
    liftAt (-i).toNat (by omega) (f _ (by omega))
  else 0

@[simp] lemma lift_mk (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → K _⦋n⦌ → A →+ D)
    (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) (a : A) :
    lift f (mk n h s a) = f n h s a := by
  obtain rfl : n = (-i).toNat := by omega
  rw [lift, dite_eq_left (by omega), liftAt_mk]

end

/-- The chain map of a simplicial map. -/
def push (A : Type) [AddCommGroup A] (f : K ⟶ L) : (Cx.Hom (chain A K) (chain A L)) :=
  (frameMap f).chainMap A

@[simp] lemma push_id : push A (𝟙 K) = Cx.Hom.id _ := by
  rw [push, frameMap_id, Frame.Hom.id_chainMap]

@[simp] lemma push_comp (f : K ⟶ L) (g : L ⟶ M) :
    push A (f ≫ g) = (push A g).comp (push A f) := by
  rw [push, frameMap_comp, Frame.Hom.comp_chainMap]
  rfl

@[simp] lemma push_mk (f : K ⟶ L) (h : (n : ℤ) + i = 0)
    (s : K _⦋n⦌) (a : A) :
    (push A f).f i (mk n h s a) = mk n h (f.app _ s) a :=
  push_gen f (by omega : (n : ℤ) = -i) s a

@[simp] lemma chainPost_mk (f : A →+ B) (h : (n : ℤ) + i = 0)
    (s : K _⦋n⦌) (a : A) :
    ((frame K).chainPost f).f i (mk n h s a) = mk n h s (f a) :=
  (frame K).coeff_single f (gen n (by omega : (n : ℤ) = -i) s) a

end SS

/-! ## Singular chains -/

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev frame (X : Type) [TopologicalSpace X] := SS.frame (sing X)

def frameMap (f : C(X, Y)) : frame X ⟶ frame Y := SS.frameMap (singMap f)

@[simp] lemma frameMap_pull (f : C(X, Y)) : (frameMap f).pull A = pull A f := rfl

@[simp] lemma frameMap_id : frameMap (ContinuousMap.id X) = 𝟙 _ :=
  SS.frameMap_id

@[simp] lemma frameMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    frameMap (g.comp f) = frameMap f ≫ frameMap g :=
  SS.frameMap_comp (singMap f) (singMap g)

/-- Generator of the frame of singular chains. -/
def gen (n : ℕ) (h : (n : ℤ) = i) : C(simplex n, X) ≃ (frame X).gen i :=
  SS.gen (K := sing X) n h

lemma exists_gen (s : (frame X).gen i) :
    ∃ (n : ℕ) (h : (n : ℤ) = i) (t : C(simplex n, X)), gen n h t = s :=
  SS.exists_gen s

@[simp] lemma eval_gen (h : (n : ℤ) = i) (x : (cochain A X).E i) (s : C(simplex n, X)) :
    (frame X).eval x (gen n h s) = eval n h x s :=
  SS.eval_gen h x s

@[simp] lemma push_gen (f : C(X, Y)) (h : (n : ℤ) = i)
    (s : C(simplex n, X)) (a : A) :
    (frameMap f).push (.single (gen n h s) a) =
      .single (gen n h (f.comp s)) a :=
  SS.push_gen (singMap f) h s a

lemma boundary_gen (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) = j)
    (s : C(simplex (n + 1), X)) (a : A) :
    (frame X).boundary g (.single (gen (n + 1) h s) a) =
      altSum fun l => Finsupp.single (gen n (by omega) (s.comp (face l))) a :=
  SS.boundary_gen (K := sing X) g h s a

/-- Singular chains in cohomological indexing (degrees negated). -/
abbrev chain (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] : Cx :=
  SS.chain A (sing X)

/-- Singular homology (ordinary indexing, extended over the integers). -/
abbrev homology (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (i : ℤ) :=
  (chain A X).H (-i)

/-- Generator of singular chains. -/
def chainGen (n : ℕ) (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) :
    A →+ (chain A X).E i :=
  SS.mk (K := sing X) n h s

lemma chain_isLE : (chain A X).IsLE 0 := SS.chain_isLE

@[simp] lemma chainEq_chainGen (g : j + i = 0) (h : (n : ℤ) + i = 0)
    (s : C(simplex n, X)) (a : A) :
    (frame X).chainEq j g (chainGen n h s a) =
      Finsupp.single (gen n (by omega) s) a :=
  SS.chainEq_mk (K := sing X) g h s a

lemma d_chainGen (g : i + 1 = j) (h : ((n + 1 : ℕ) : ℤ) + i = 0)
    (s : C(simplex (n + 1), X)) (a : A) :
    (chain A X).d g (chainGen (n + 1) h s a) =
      altSum fun l => chainGen n (by omega) (s.comp (face l)) a :=
  SS.d_mk (K := sing X) g h s a

lemma chain_d_zero (g : i + 1 = j) (h : i = 0) (c : (chain A X).E i) :
    (chain A X).d g c = 0 := SS.chain_d_zero g h c

lemma chainInduction {motive : (chain A X).E i → Prop} (c : (chain A X).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (gen : ∀ (n : ℕ) (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) (a : A),
      motive (chainGen n h s a)) :
    motive c :=
  SS.induction (motive := motive) c zero add gen

lemma chainInductionAt (n : ℕ) (h : (n : ℤ) + i = 0) {motive : (chain A X).E i → Prop}
    (c : (chain A X).E i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (gen : ∀ (s : C(simplex n, X)) (a : A), motive (chainGen n h s a)) :
    motive c :=
  SS.inductionAt (motive := motive) n h c zero add gen

section

variable {D : Type*} [AddCommGroup D]

def chainLift (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → C(simplex n, X) → A →+ D) :
    (chain A X).E i →+ D :=
  SS.lift (K := sing X) f

@[simp] lemma chainLift_chainGen (f : ∀ (n : ℕ), (n : ℤ) + i = 0 → C(simplex n, X) → A →+ D)
    (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) (a : A) :
    chainLift f (chainGen n h s a) = f n h s a :=
  SS.lift_mk (K := sing X) f h s a

def chainLiftAt (n : ℕ) (h : (n : ℤ) + i = 0) (f : C(simplex n, X) → A →+ D) :
    (chain A X).E i →+ D :=
  SS.liftAt (K := sing X) n h f

@[simp] lemma chainLiftAt_chainGen (h : (n : ℤ) + i = 0) (f : C(simplex n, X) → A →+ D)
    (s : C(simplex n, X)) (a : A) :
    chainLiftAt n h f (chainGen n h s a) = f s a :=
  SS.liftAt_mk (K := sing X) h f s a

end

/-- Pushforward of singular chains. -/
def push (A : Type) [AddCommGroup A] (f : C(X, Y)) : (Cx.Hom (chain A X) (chain A Y)) :=
  SS.push A (singMap f)

lemma push_def (f : C(X, Y)) : push A f = (frameMap f).chainMap A := rfl

@[simp] lemma push_id : push A (ContinuousMap.id X) = Cx.Hom.id _ := SS.push_id

@[simp] lemma push_comp (g : C(Y, Z)) (f : C(X, Y)) :
    push A (g.comp f) = (push A g).comp (push A f) :=
  SS.push_comp (singMap f) (singMap g)

@[simp] lemma push_chainGen (f : C(X, Y)) (h : (n : ℤ) + i = 0)
    (s : C(simplex n, X)) (a : A) :
    (push A f).f i (chainGen n h s a) = chainGen n h (f.comp s) a :=
  SS.push_mk (singMap f) h s a

@[simp] lemma chainPost_chainGen (f : A →+ B) (h : (n : ℤ) + i = 0)
    (s : C(simplex n, X)) (a : A) :
    ((frame X).chainPost f).f i (chainGen n h s a) = chainGen n h s (f a) :=
  SS.chainPost_mk (K := sing X) f h s a

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
section

/-!
# Scalar actions and singular cochains on cells

* `Cx.Scalar` actions on singular (co)chains and chains of any frame,
  linearity of maps, linear evaluation (`Frame.evalL`, `Frame.evalH`).
* `Betti.via F A`: cochains for a diagram of spaces. Also variant
  `Betti.SS.via` using simplicial sets. `viaPost`, `viaPull` as
  `Cx.NatX` transformations.
* `Cell.CS`, `Cell.HS` abbreviations for singular cochains/cohomology
  of a cell. Use `Cell.pull (Betti.via F A) f` etc for maps. For module
  instances dependency the scalar-action API on Cell as well.

Implementation notes: `via` is reducible and has a `Cx.ScalarF` instance.
Prefer using this over `F.op ⋙ cochains A` which would only be
semi-reducible. For interactions with composition of diagrams,
if needed try
`tag [local implicit_reducible] Functor.comp Functor.op`.
Note the simplifier can reduce projections of abbreviations.
-/

section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  {i j : ℤ} {n : ℕ}

/-! ## Scalars on frames -/

namespace Frame

/-- Scalars on a framed cochain complex are pointwise. This is only a
Prop: we don't generally install a scalar action by transporting
through the frame. Instead scalar actions constructed in other ways
can be recorded as compatible by this class. -/
class Compatible (F : Frame) (R : Type*) (A : Type)
    [Ring R] [AddCommGroup A] [Module R A] [(F.cochain A).Scalar R] : Prop where
  eval_smul {i : ℤ} (r : R) (x : (F.cochain A).E i) :
    F.eval (r • x) = r • F.eval x

variable (F : Frame)

section

variable {R S : Type*} [Ring R] [Ring S]
  [Module R A] [(F.cochain A).Scalar R] [F.Compatible R A]

@[simp] lemma eval_smul (r : R) (x : (F.cochain A).E i) :
    F.eval (r • x) = r • F.eval x :=
  Compatible.eval_smul r x

lemma post_smul (r : R) :
    F.post (DistribSMul.toAddMonoidHom A r) = (F.cochain A).smulMap r := by
  apply Cx.Hom.ext; intro i x
  apply eval_ext
  simp

lemma post_semilinear [Module S B] [(F.cochain B).Scalar S] [F.Compatible S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (F.post f).Semilinear σ := by
  intro i r x
  apply eval_ext
  simp [hf]

variable (R)

lemma post_linear [Module R B] [(F.cochain B).Scalar R] [F.Compatible R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (F.post f).Linear R :=
  F.post_semilinear f (RingHom.id R) hf

variable {F}

lemma Hom.pull_linear {G : Frame}
    [(G.cochain A).Scalar R] [G.Compatible R A] (f : F ⟶ G) :
    (f.pull A).Linear R := by
  intro i r x
  have h := (Hom.post_pull f (DistribSMul.toAddMonoidHom A r) x).symm
  rw [post_smul, post_smul] at h
  exact h

variable (F S) [Module S A] [(F.cochain A).Scalar S] [F.Compatible S A]

lemma smulCommClass [SMulCommClass R S A] :
    SMulCommClass R S ((F.cochain A).E i) :=
  ⟨fun r s x => F.eval.injective (by simp only [eval_smul]; exact smul_comm ..)⟩

lemma isScalarTower [SMul R S] [IsScalarTower R S A] :
    IsScalarTower R S ((F.cochain A).E i) :=
  ⟨fun r s x => F.eval.injective (by simp only [eval_smul]; exact smul_assoc ..)⟩

end

/-! ### Scalars on chains -/

section

variable {R S : Type*} [Ring R] [Ring S] [Module R A]

@[simp] lemma coeff_smul (r : R) (c : F.gen i →₀ A) :
    F.coeff (DistribSMul.toAddMonoidHom A r) c = r • c :=
  Finsupp.ext fun _ => rfl

@[simp] lemma boundary_smul (h : i + 1 = j) (r : R) (c : F.gen j →₀ A) :
    F.boundary h (r • c) = r • F.boundary h c := by
  simpa only [coeff_smul] using F.boundary_coeff h (DistribSMul.toAddMonoidHom A r) c

instance : (F.chain A).Scalar R where
  inst i := (inferInstance : Module R (F.gen (-i) →₀ A))
  d_smul _ _ _ := F.boundary_smul ..

instance [Module S A] [SMulCommClass R S A] :
    SMulCommClass R S ((F.chain A).E i) :=
  (inferInstance : SMulCommClass R S (F.gen (-i) →₀ A))

instance [Module S A] [SMul R S] [IsScalarTower R S A] :
    IsScalarTower R S ((F.chain A).E i) :=
  (inferInstance : IsScalarTower R S (F.gen (-i) →₀ A))

@[simp] lemma chainEq_smul (h : i + j = 0) (r : R) (c : (F.chain A).E j) :
    F.chainEq i h (r • c) = r • F.chainEq i h c := by
  obtain rfl : i = -j := by omega
  rfl

@[simp] lemma chainEq_symm_smul (h : i + j = 0) (r : R) (c : F.gen i →₀ A) :
    (F.chainEq i h).symm (r • c) = r • (F.chainEq i h).symm c := by
  obtain rfl : i = -j := by omega
  rfl

lemma chainPost_smul (r : R) :
    F.chainPost (DistribSMul.toAddMonoidHom A r) = (F.chain A).smulMap r :=
  Cx.Hom.ext fun _ _ => F.coeff_smul ..

lemma chainPost_semilinear [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (F.chainPost f).Semilinear σ := by
  intro i r c
  exact Finsupp.ext fun _ => hf ..

variable (R) in
lemma chainPost_linear [Module R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (F.chainPost f).Linear R :=
  F.chainPost_semilinear f (RingHom.id R) hf

@[simp] lemma cycleClass_smul (h : i + j = 0) (r : R) {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    F.cycleClass h (r • c) = r • F.cycleClass h c := by simp [cycleClass, hc]

variable {F} {G : Frame}

@[simp] lemma IsCycle.smul (r : R) {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    F.IsCycle (r • c) := by simp [IsCycle, hc.boundary_zero]

@[simp] lemma Hom.push_smul (f : F ⟶ G) (r : R) (c : F.gen i →₀ A) :
    f.push (r • c) = r • f.push c := by
  simpa only [coeff_smul] using (f.coeff_push (DistribSMul.toAddMonoidHom A r) c).symm

variable (R) in
@[simp] lemma Hom.chainMap_linear (f : F ⟶ G) :
    (f.chainMap A).Linear R :=
  fun _ _ _ => f.push_smul ..

end

/-! ### Linearity of evaluation -/

lemma coeff_id (c : F.gen i →₀ A) : F.coeff (AddMonoidHom.id A) c = c :=
  Finsupp.ext fun _ => rfl

section

variable {R : Type*} [Ring R] [Module R A] [(F.cochain A).Scalar R] [F.Compatible R A]
  [Module R D] (p : A →+ B →+ D) (hp : ∀ r : R, ∀ a b, p (r • a) b = r • p a b)
include hp

lemma pair_smul_left (r : R)
    (a : (F.cochain A).E i) (c : F.gen i →₀ B) :
    F.pair p (r • a) c = r • F.pair p a c := by
  simpa [post_smul, coeff_id] using
    (F.map_pair p p (DistribSMul.toAddMonoidHom A r) (AddMonoidHom.id B)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) a c).symm

lemma cycleEval_smul_left (r : R)
    (a : (F.cochain A).H i) {c : F.gen i →₀ B} (hc : F.IsCycle c) :
    F.cycleEval p c (r • a) = r • F.cycleEval p c a := by
  simpa [post_smul, coeff_id] using
    (F.map_cycleEval p p (DistribSMul.toAddMonoidHom A r) (AddMonoidHom.id B)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) hc a).symm

lemma pairH_smul_left (h : i + j = 0) (r : R)
    (a : (F.cochain A).H i) (c : (F.chain B).H j) :
    F.pairH p h (r • a) c = r • F.pairH p h a c := by
  simpa [post_smul] using
    (F.map_pairH p p (DistribSMul.toAddMonoidHom A r) (AddMonoidHom.id B)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) h a c).symm

end

section

variable {R : Type*} [Ring R] [Module R B] [Module R D]
  (p : A →+ B →+ D) (hp : ∀ r : R, ∀ a b, p a (r • b) = r • p a b)
include hp

lemma pair_smul_right (r : R)
    (a : (F.cochain A).E i) (c : F.gen i →₀ B) :
    F.pair p a (r • c) = r • F.pair p a c := by
  simpa [post_id] using
    (F.map_pair p p (AddMonoidHom.id A) (DistribSMul.toAddMonoidHom B r)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) a c).symm

lemma cycleEval_smul_right (r : R)
    (a : (F.cochain A).H i) {c : F.gen i →₀ B} (hc : F.IsCycle c) :
    F.cycleEval p (r • c) a = r • F.cycleEval p c a := by
  simpa [post_id] using
    (F.map_cycleEval p p (AddMonoidHom.id A) (DistribSMul.toAddMonoidHom B r)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) hc a).symm

lemma pairH_smul_right (h : i + j = 0) (r : R)
    (a : (F.cochain A).H i) (c : (F.chain B).H j) :
    F.pairH p h a (r • c) = r • F.pairH p h a c := by
  simpa [chainPost_smul] using
    (F.map_pairH p p (AddMonoidHom.id A) (DistribSMul.toAddMonoidHom B r)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) h a c).symm

end

section

variable (R : Type) [CommRing R] [Module R A]
  [(F.cochain A).Scalar R] [F.Compatible R A]

/-- Canonical linear evaluation on chains with coefficients in the
ground ring. -/
def evalL : (F.cochain A).E i →ₗ[R] (F.gen i →₀ R) →ₗ[R] A :=
  LinearMap.mk₂ R (fun x c => F.pair (AddMonoidHom.smul.flip : A →+ R →+ A) x c)
    (by intros; simp)
    (by
      exact F.pair_smul_left (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_comm b r a))
    (by intros; simp)
    (by
      exact F.pair_smul_right (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_assoc r b a))

lemma evalL_def (x : (F.cochain A).E i) (c : F.gen i →₀ R) :
    F.evalL R x c = F.pair (AddMonoidHom.smul.flip : A →+ R →+ A) x c := rfl

@[simp] lemma evalL_single (x : (F.cochain A).E i) (s : F.gen i) (r : R) :
    F.evalL R x (.single s r) = r • F.eval x s :=
  F.pair_single ..

lemma evalL_boundary (h : i + 1 = j) (x : (F.cochain A).E i) (c : F.gen j →₀ R) :
    F.evalL R x (F.boundary h c) = F.evalL R ((F.cochain A).d h x) c :=
  F.pair_boundary ..

lemma evalL_bijective :
    Function.Bijective (F.evalL R : (F.cochain A).E i →ₗ[R] _) := by
  constructor
  · intro x y h
    apply eval_ext
    intro s
    simpa using DFunLike.congr_fun h (.single s 1)
  · intro l
    refine ⟨F.eval.symm (fun s => l (.single s 1)), ?_⟩
    refine LinearMap.ext (fun c => ?_)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h g => simp [h, g]
    | single s r =>
      simpa [Finsupp.smul_single] using (l.map_smul r (.single s 1)).symm

/-- Evaluation of cohomology on homology, with chains over the ground ring. -/
def evalH (h : i + j = 0) :
    (F.cochain A).H i →ₗ[R] (F.chain R).H j →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun a b => F.pairH (AddMonoidHom.smul.flip : A →+ R →+ A) h a b)
    (by intros; simp)
    (by
      exact F.pairH_smul_left (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_comm b r a) h)
    (by intros; simp)
    (by
      exact F.pairH_smul_right (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_assoc r b a) h)

lemma evalH_def (h : i + j = 0) (a : (F.cochain A).H i) (b : (F.chain R).H j) :
    F.evalH R h a b = F.pairH AddMonoidHom.smul.flip h a b := rfl

@[simp] lemma evalH_cycleClass (h : i + j = 0)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    {c : F.gen i →₀ R} (hc : F.IsCycle c) :
    F.evalH R h ((F.cochain A).cl x) (F.cycleClass h c) = F.evalL R x c := by
  simp [evalH_def, evalL_def, hx, hc]

@[simp] lemma evalH_cl (h : i + j = 0)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    {c : (F.chain R).E j} (hc : (F.chain R).Cycle c) :
    F.evalH R h ((F.cochain A).cl x) ((F.chain R).cl c) =
      F.evalL R x (F.chainEq i h c) := by
  simp [evalH_def, evalL_def, hx, hc]

variable {F} {G : Frame} [(G.cochain A).Scalar R] [G.Compatible R A]

lemma evalL_push (f : F ⟶ G) (x : (G.cochain A).E i) (c : F.gen i →₀ R) :
    G.evalL R x (f.push c) = F.evalL R ((f.pull A).f i x) c := by
  rw [evalL_def, evalL_def, pair_push]

lemma evalH_map (f : F ⟶ G) (h : i + j = 0)
    (a : (G.cochain A).H i) (b : (F.chain R).H j) :
    G.evalH R h a ((f.chainMap R).H j b) = F.evalH R h ((f.pull A).H i a) b := by
  rw [evalH_def, evalH_def, pairH_map]

end
end Frame

/-! ## Singular (co)chains -/

section

variable {K L : SSet.{0}} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R S : Type*} [Ring R] [Ring S] [Module R A]

namespace SS

instance : (cochain A K).Scalar R where
  inst i := (inferInstance : Module R (Gen K i → A))
  d_smul h r x := (post K (DistribSMul.toAddMonoidHom A r)).comm h x

instance : (frame K).Compatible R A := ⟨fun _ _ => rfl⟩

instance [Module S A] [SMulCommClass R S A] :
    SMulCommClass R S ((cochain A K).E i) :=
  (frame K).smulCommClass R S

instance [Module S A] [SMul R S] [IsScalarTower R S A] :
    IsScalarTower R S ((cochain A K).E i) :=
  (frame K).isScalarTower R S

@[simp] lemma eval_smul (h : (n : ℤ) = i) (r : R) (x : (cochain A K).E i) :
    eval n h (r • x) = r • eval n h x := by
  subst i; rfl

@[simp] lemma aug_smul (r : R) (a : A) : aug K (r • a) = r • aug K a := rfl

@[simp] lemma mk_smul (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) (r : R) (a : A) :
    mk n h s (r • a) = r • mk n h s a :=
  (Finsupp.smul_single ..).symm

lemma post_smul (r : R) :
    post K (DistribSMul.toAddMonoidHom A r) = (cochain A K).smulMap r := rfl

lemma post_semilinear [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (post K f).Semilinear σ :=
  (frame K).post_semilinear f σ hf

variable (R)

lemma post_linear [Module R B] (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (post K f).Linear R :=
  (frame K).post_linear R f hf

@[simp] lemma pull_linear (f : K ⟶ L) : (pull A f).Linear R :=
  fun _ _ _ => rfl

@[simp] lemma push_linear (f : K ⟶ L) : (push A f).Linear R :=
  (frameMap f).chainMap_linear R

end SS

@[simp] lemma eval_smul (h : (n : ℤ) = i) (r : R) (x : (cochain A X).E i) :
    eval n h (r • x) = r • eval n h x := by
  subst i; rfl

@[simp] lemma aug_smul (r : R) (a : A) : aug X (r • a) = r • aug X a := rfl

@[simp] lemma constClass_smul (r : R) (a : A) :
    constClass X (r • a) = r • constClass X a := by
  rw [← cl_aug, aug_smul, Cx.cl_smul _ (cycle_aug a), cl_aug]

@[simp] lemma chainGen_smul (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) (r : R) (a : A) :
    chainGen n h s (r • a) = r • chainGen n h s a :=
  SS.mk_smul (K := sing X) h s r a

lemma post_smul (r : R) :
    post X (DistribSMul.toAddMonoidHom A r) = (cochain A X).smulMap r := rfl

lemma post_semilinear [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (post X f).Semilinear σ :=
  SS.post_semilinear f σ hf

instance : Cx.ScalarF R (cochains A) where
  scalar X := (inferInstance : (cochain A X.unop).Scalar R)
  linear _ := fun _ _ _ => rfl

variable (R)

lemma post_linear [Module R B] (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (post X f).Linear R :=
  SS.post_linear R f hf

lemma pull_linear (f : C(X, Y)) : (pull A f).Linear R :=
  fun _ _ _ => rfl

@[simp] lemma push_linear (f : C(X, Y)) : (push A f).Linear R :=
  SS.push_linear R (singMap f)

end

/-! ## Diagrams -/

variable {C : Type*} [Category* C] {R S : Type*} [Ring R] [Ring S]

namespace SS

/-- Cochains evaluated via a diagram of simplicial sets. -/
abbrev via (F : C ⥤ SSet.{0}) (A : Type) [AddCommGroup A] : Cᵒᵖ ⥤ Cx.{0} where
  obj X := cochain A (F.obj X.unop)
  map f := pull A (F.map f.unop)
  map_id X := by simp; rfl
  map_comp f g := by simp; rfl

variable (F : C ⥤ SSet.{0}) {G H : C ⥤ SSet.{0}}

instance [Module R A] : Cx.ScalarF R (via F A) where
  scalar X := (inferInstance : (cochain A (F.obj X.unop)).Scalar R)
  linear _ := fun _ _ _ => rfl

lemma via_obj (X : Cᵒᵖ) : (via F A).obj X = cochain A (F.obj X.unop) := rfl

lemma via_map {X Y : Cᵒᵖ} (f : X ⟶ Y) : (via F A).map f = pull A (F.map f.unop) := rfl

/-- Change of coefficients in a diagram. -/
def viaPost (f : A →+ B) : Cx.NatX (via F A) (via F B) where
  app X := post (F.obj X.unop) f
  naturality _ := rfl

@[simp] lemma viaPost_app (f : A →+ B) (X : Cᵒᵖ) :
    (viaPost F f).app X = post (F.obj X.unop) f := rfl

@[simp] lemma viaPost_id :
    viaPost F (AddMonoidHom.id A) = Cx.NatX.id _ := rfl

@[simp] lemma viaPost_comp (f : B →+ D) (g : A →+ B) :
    viaPost F (f.comp g) = (viaPost F f).comp (viaPost F g) := rfl

@[simp] lemma viaPost_zero : viaPost F (0 : A →+ B) = 0 := rfl

@[simp] lemma viaPost_add (f g : A →+ B) :
    viaPost F (f + g) = viaPost F f + viaPost F g := rfl

lemma viaPost_semilinear [Module R A] [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (viaPost F f).Semilinear σ := fun _ => post_semilinear f σ hf

variable (R) in
lemma viaPost_linear [Module R A] [Module R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (viaPost F f).Linear R := fun _ => post_linear R f hf

variable {F}

/-- Pullback along a morphism of diagrams. -/
def viaPull (A : Type) [AddCommGroup A] (f : F ⟶ G) :
    Cx.NatX (via G A) (via F A) where
  app X := pull A (f.app X.unop)
  naturality g := by
    rw [via_map, via_map, ← pull_comp, ← pull_comp, f.naturality]

@[simp] lemma viaPull_app (f : F ⟶ G) (X : Cᵒᵖ) :
    (viaPull A f).app X = pull A (f.app X.unop) := rfl

@[simp] lemma viaPull_id : viaPull A (𝟙 F) = Cx.NatX.id _ :=
  Cx.NatX.ext fun _ => pull_id

@[simp] lemma viaPull_comp (f : F ⟶ G) (g : G ⟶ H) :
    viaPull A (f ≫ g) = (viaPull A f).comp (viaPull A g) :=
  Cx.NatX.ext fun _ => pull_comp _ _

lemma viaPost_viaPull (f : A →+ B) (g : F ⟶ G) :
    (viaPost F f).comp (viaPull A g) = (viaPull B g).comp (viaPost G f) := rfl

variable (R) in
@[simp] lemma viaPull_linear [Module R A] (f : F ⟶ G) :
    (viaPull A f).Linear R := fun _ => pull_linear R _

end SS

/-- Singular simplicial sets in a diagram. -/
abbrev singDiagram (F : C ⥤ TopCat.{0}) : C ⥤ SSet.{0} where
  obj X := sing (F.obj X)
  map f := singMap (F.map f).hom
  map_id X := by rw [F.map_id]; rfl
  map_comp f g := by rw [F.map_comp]; rfl

variable (F : C ⥤ TopCat.{0}) {G H : C ⥤ TopCat.{0}}

abbrev singDiagramMap {F G : C ⥤ TopCat.{0}} (f : F ⟶ G) :
    singDiagram F ⟶ singDiagram G where
  app X := singMap (f.app X).hom
  naturality _ _ g :=
    congrArg (fun h => singMap (TopCat.Hom.hom h)) (f.naturality g)

/-- Singular cochains evaluated via a diagram of spaces. -/
abbrev via (A : Type) [AddCommGroup A] : Cᵒᵖ ⥤ Cx.{0} :=
  SS.via (singDiagram F) A

lemma via_eq : via F A = F.op ⋙ cochains A := rfl

lemma via_obj (X : Cᵒᵖ) : (via F A).obj X = cochain A (F.obj X.unop) := rfl

lemma via_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (via F A).map f = pull A (F.map f.unop).hom := rfl

abbrev viaPost (f : A →+ B) : Cx.NatX (via F A) (via F B) :=
  SS.viaPost _ f

lemma viaPost_app (f : A →+ B) (X : Cᵒᵖ) :
    (viaPost F f).app X = post (F.obj X.unop) f := rfl

lemma viaPost_id :
    viaPost F (AddMonoidHom.id A) = Cx.NatX.id _ := rfl

lemma viaPost_comp (f : B →+ D) (g : A →+ B) :
    viaPost F (f.comp g) = (viaPost F f).comp (viaPost F g) := rfl

lemma viaPost_zero : viaPost F (0 : A →+ B) = 0 := rfl

lemma viaPost_add (f g : A →+ B) :
    viaPost F (f + g) = viaPost F f + viaPost F g := rfl

lemma viaPost_semilinear [Module R A] [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (viaPost F f).Semilinear σ := fun _ => post_semilinear f σ hf

variable (R) in
lemma viaPost_linear [Module R A] [Module R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (viaPost F f).Linear R := fun _ => post_linear R f hf

variable {F}

abbrev viaPull (A : Type) [AddCommGroup A] (f : F ⟶ G) :
    Cx.NatX (via G A) (via F A) :=
  SS.viaPull A (singDiagramMap f)

lemma viaPull_app (f : F ⟶ G) (X : Cᵒᵖ) :
    (viaPull A f).app X = pull A (f.app X.unop).hom := rfl

@[simp] lemma viaPull_id : viaPull A (𝟙 F) = Cx.NatX.id _ :=
  Cx.NatX.ext fun _ => pull_id

@[simp] lemma viaPull_comp (f : F ⟶ G) (g : G ⟶ H) :
    viaPull A (f ≫ g) = (viaPull A f).comp (viaPull A g) :=
  Cx.NatX.ext fun X => pull_comp (g.app X.unop).hom (f.app X.unop).hom

lemma viaPost_viaPull (f : A →+ B) (g : F ⟶ G) :
    (viaPost F f).comp (viaPull A g) = (viaPull B g).comp (viaPost G f) := rfl

variable (R) in
lemma viaPull_linear [Module R A] (f : F ⟶ G) :
    (viaPull A f).Linear R := fun _ => pull_linear R _

lemma viaPull_qiso (f : F ⟶ G) [IsIso f] : (viaPull A f).Qiso := by
  intro X
  rw [viaPull_app]
  exact pull_qiso_of_homeo _ ((TopCat.isIso_iff_isHomeomorph _).mp (by infer_instance))

end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {C : Type*} [Category* C]

/-- Evaluate a cell on the singular cochains of a diagram of spaces. -/
abbrev CS (c : Cell C) (F : C ⥤ TopCat.{0}) (A : Type) [AddCommGroup A] : Cx.{0} :=
  c.coh (via F A)

/-- Singular cohomology of a cell. -/
abbrev HS (c : Cell C) (F : C ⥤ TopCat.{0}) (A : Type) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{0} :=
  (c.CS F A).H i

end OAI.NumberTheory.Transcendence.Cell

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.Relative
section

/-!
# Relative singular (co)chains

`relCochain A u` for `u : C(D, X)` is the fiber of restriction. Thus
a relative cochain is a pair (x,y) where y has degree one less.
Differential (dx, res x - dy). Connecting map in cohomology from D
is represented by y ↦ (0,-y), to agree with the lift-and-differentiate
boundary in the kernel model.

* Use `Cx.fiber` API directly, e.g. `.les (pull A u)`, `.δ`, `.π`.
* `relPull` pullback for maps of pairs. `relPost` for coefficients.
* `Frame.cone` duality for the fiber construction.
  `relFrame u` specializes to relative singular cochains.
  `relChainMk u c b` is a relative chain built from c upstairs and b
  on D one degree lower, with boundary (∂c + push b, -∂b).
  Thus b is *minus* the boundary lift in the cycle case.
-/

section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.fiber

variable {X : Cx} {Y : Cx} {f : (Cx.Hom (X) (Y))} {R S : Type*} [Ring R] [Ring S] {i : ℤ}
  [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] [X.Scalar S] [Y.Scalar S] [Fact (f.Linear S)]

instance [SMulCommClass R S (X.E i)] [SMulCommClass R S (Y.E (i-1))] :
    SMulCommClass R S ((fiber f).E i) :=
  (inferInstance : SMulCommClass R S (X.E i × Y.E (i-1)))

instance [SMul R S] [IsScalarTower R S (X.E i)] [IsScalarTower R S (Y.E (i-1))] :
    IsScalarTower R S ((fiber f).E i) :=
  (inferInstance : IsScalarTower R S (X.E i × Y.E (i-1)))

end OAI.NumberTheory.Transcendence.Cx.fiber

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {R S : Type*} [Ring R] [Ring S] {i j : ℤ}

namespace SS

variable {X Y : SSet.{0}}

instance [Module R A] (f : X ⟶ Y) : Fact ((pull A f).Linear R) := ⟨pull_linear R f⟩

end SS

section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
  {D D' D'' : Type} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace D'']

/-- Relative singular cochains, for an arbitrary continuous arrow of spaces. -/
abbrev relCochain (A : Type) [AddCommGroup A] (u : C(D, X)) : Cx.{0} :=
  Cx.fiber (pull A u)

/-- Relative singular cohomology. -/
abbrev relCohom (A : Type) [AddCommGroup A] (u : C(D, X)) (k : ℤ) :
    AddCommGrpCat.{0} :=
  (relCochain A u).H k

section

variable (u : C(D, X)) (v : C(D', Y))
  (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g)

/-- Pullback for relative singular cochains. -/
abbrev relPull (A : Type) [AddCommGroup A] (u : C(D, X)) (v : C(D', Y))
    (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g) :
    (Cx.Hom (relCochain A v) (relCochain A u)) :=
  Cx.fiber.map (pull A f) (pull A g) (by rw [← pull_comp, w, pull_comp])

@[simp] lemma relPull_id :
    relPull A u u (.id X) (.id D) rfl = Cx.Hom.id _ := by
  apply Cx.Hom.ext; intro _ _; apply Cx.fiber.ext <;> simp

lemma relPull_comp (t : C(D'', Z))
    (f' : C(Y, Z)) (g' : C(D', D'')) (w' : f'.comp v = t.comp g') :
    (relPull A u v f g w).comp (relPull A v t f' g' w') =
      relPull A u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) := by
  apply Cx.Hom.ext; intro _ _; apply Cx.fiber.ext <;> simp

variable (R) in
@[simp] lemma relPull_linear [Module R A] : (relPull A u v f g w).Linear R :=
  Cx.fiber.linear_map _ _ _ (pull_linear R f) (pull_linear R g)

lemma relPull_δ (h : i+1=j) (a : cohom A D' i) :
    (relPull A u v f g w).H j (Cx.fiber.δ _ h a) =
      Cx.fiber.δ _ h ((pull A g).H i a) :=
  (Cx.fiber.naturality ..).symm

lemma relPull_qiso (hf : (pull A f).Qiso) (hg : (pull A g).Qiso) :
    (relPull A u v f g w).Qiso :=
  Cx.fiber.qiso_map _ hf hg

lemma relPull_bijective (hf : IsHomeomorph f) (hg : IsHomeomorph g) :
    Function.Bijective ((relPull A u v f g w).f i) :=
  (pull_bijective f hf).prodMap (pull_bijective g hg)

/-- Change of coefficients for relative singular cochains. -/
abbrev relPost (φ : A →+ B) :
    (Cx.Hom (relCochain A u) (relCochain B u)) :=
  Cx.fiber.map (post X φ) (post D φ) rfl

@[simp] lemma relPost_id :
    relPost u (AddMonoidHom.id A) = Cx.Hom.id _ := rfl

@[simp] lemma relPost_comp (φ : B →+ C) (ψ : A →+ B) :
    relPost u (φ.comp ψ) = (relPost u φ).comp (relPost u ψ) := rfl

@[simp] lemma relPost_zero :
    relPost u (0 : A →+ B) = 0 := rfl

@[simp] lemma relPost_add (φ ψ : A →+ B) :
    relPost u (φ + ψ) = relPost u φ + relPost u ψ := rfl

lemma relPost_relPull (φ : A →+ B) :
    (relPost u φ).comp (relPull A u v f g w) =
      (relPull B u v f g w).comp (relPost v φ) := rfl

lemma relPost_δ (φ : A →+ B) (h : i+1=j) (a : cohom A D i) :
    (relPost u φ).H j (Cx.fiber.δ _ h a) =
      Cx.fiber.δ _ h ((post D φ).H i a) :=
  (Cx.fiber.naturality ..).symm

lemma relPost_smul [Module R A] (r : R) :
    relPost u (DistribSMul.toAddMonoidHom A r) = (relCochain A u).smulMap r := rfl

lemma relPost_semilinear [Module R A] [Module S B]
    (φ : A →+ B) (σ : R →+* S) (hφ : ∀ r : R, ∀ a, φ (r • a) = σ r • φ a) :
    (relPost u φ).Semilinear σ :=
  Cx.fiber.semilinear_map _ _ _ (post_semilinear φ σ hφ) (post_semilinear φ σ hφ)

variable (R) in
lemma relPost_linear [Module R A] [Module R B]
    (φ : A →+ B) (hφ : ∀ r : R, ∀ a, φ (r • a) = r • φ a) :
    (relPost u φ).Linear R :=
  relPost_semilinear u φ (RingHom.id R) hφ

lemma rel_isGE : (relCochain A u).IsGE 0 :=
  Cx.fiber.isGE isGE isGE

lemma rel_acyclic_of_homeo (hu : IsHomeomorph u) : (relCochain A u).Acyclic :=
  Cx.fiber.acyclic_iff.mpr (pull_qiso_of_homeo _ hu)

lemma fiberπ_bijective [IsEmpty D] :
    Function.Bijective ((Cx.fiber.π (pull A u)).f i) :=
  ⟨fun _ _ h => Cx.fiber.ext h (Subsingleton.elim ..),
    fun x => ⟨Cx.fiber.mk x 0, rfl⟩⟩

lemma fiberπ_qiso [IsEmpty D] :
    (Cx.fiber.π (pull A u)).Qiso :=
  Cx.Hom.qiso_of_bijective _ (fun _ => fiberπ_bijective u)

end

end

/-! ## Cone of frames -/

namespace Frame

open Cx.fiber

variable {F G F' G' : Frame} (f : F ⟶ G)

def coneEval :
    (Cx.fiber (f.pull A)).E i ≃+ (G.gen i ⊕ F.gen (i-1) → A) where
  toFun x := Sum.elim (G.eval (fst x)) (F.eval (snd x))
  invFun l := Cx.fiber.mk (G.eval.symm (l ∘ Sum.inl)) (F.eval.symm (l ∘ Sum.inr))
  left_inv x := by apply Cx.fiber.ext <;> simp [Function.comp_def]
  right_inv l := by funext s; cases s <;> simp
  map_add' x y := by funext s; cases s <;> simp

/-- Frame on cochains given by the fiber of a map of cochains. -/
abbrev cone : Frame where
  cochain A _ := Cx.fiber (f.pull A)
  post φ := Cx.fiber.map (G.post φ) (F.post φ) (f.naturality φ).symm
  gen i := G.gen i ⊕ F.gen (i-1)
  eval := coneEval f
  eval_post φ x s := by
    cases s with
    | inl s => exact G.eval_post φ (fst x) s
    | inr s => exact F.eval_post φ (snd x) s

namespace cone

@[simp] lemma eval_inl (x : ((cone f).cochain A).E i) (s : G.gen i) :
    (cone f).eval x (.inl s) = G.eval (fst x) s := rfl

@[simp] lemma eval_inr (x : ((cone f).cochain A).E i) (s : F.gen (i-1)) :
    (cone f).eval x (.inr s) = F.eval (snd x) s := rfl

instance [Module R A]
    [(F.cochain A).Scalar R] [(G.cochain A).Scalar R]
    [Fact ((f.pull A).Linear R)] [F.Compatible R A] [G.Compatible R A] :
    (cone f).Compatible R A where
  eval_smul r x := by
    funext s; cases s with
    | inl s => exact congrFun (G.eval_smul r (fst x)) s
    | inr s => exact congrFun (F.eval_smul r (snd x)) s

/-- Canonical map to a cone. -/
abbrev inclusion : G ⟶ cone f where
  pull A _ := π (f.pull A)
  naturality _ := rfl

abbrev map (f' : F' ⟶ G') (g : G ⟶ G') (h : F ⟶ F') (w : f ≫ g = h ≫ f') :
    cone f ⟶ cone f' where
  pull A _ := Cx.fiber.map (g.pull A) (h.pull A)
    (congrArg (fun m => m.pull A) w)
  naturality φ := by
    apply Cx.Hom.ext; intro i x; apply Cx.fiber.ext
    · exact g.post_pull φ (fst x)
    · exact h.post_pull φ (snd x)

/-- A cone chain from its two components. -/
def chainMk (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) : (cone f).gen i →₀ A :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm (c, b)

lemma exists_chainMk (d : (cone f).gen i →₀ A) : ∃ c b, chainMk f c b = d := by
  obtain ⟨⟨c, b⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective d
  exact ⟨c, b, rfl⟩

@[simp] lemma chainMk_inl (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) (s : G.gen i) :
    chainMk f c b (.inl s) = c s := rfl

@[simp] lemma chainMk_inr (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) (s : F.gen (i-1)) :
    chainMk f c b (.inr s) = b s := rfl

@[simp] lemma chainMk_zero : chainMk f (0 : G.gen i →₀ A) 0 = 0 := map_zero _

@[simp] lemma chainMk_add (c c' : G.gen i →₀ A) (b b' : F.gen (i-1) →₀ A) :
    chainMk f (c+c') (b+b') = chainMk f c b + chainMk f c' b' :=
  map_add _ (c, b) (c', b')

@[simp] lemma chainMk_eq_zero (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    chainMk f c b = 0 ↔ c = 0 ∧ b = 0 := by
  rw [chainMk, AddEquiv.map_eq_zero_iff, Prod.ext_iff]; rfl

@[simp] lemma chainMk_single_left (s : G.gen i) (a : A) :
    chainMk f (.single s a) 0 = .single (.inl s) a := by
  classical
  apply Finsupp.ext
  rintro (t|t) <;> simp [chainMk, Finsupp.single_apply]

@[simp] lemma chainMk_single_right (s : F.gen (i-1)) (a : A) :
    chainMk f 0 (.single s a) = .single (.inr s) a := by
  classical
  apply Finsupp.ext
  rintro (t|t) <;> simp [chainMk, Finsupp.single_apply]

lemma adj_chainMk (x : (Cx.fiber (f.pull (A →+ B))).E i)
    (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).adj x (chainMk f c b) = G.adj (fst x) c + F.adj (snd x) b := by
  have hl : _ := chainMk_add f c 0 0 b
  rw [add_zero, zero_add] at hl
  rw [hl, map_add]
  clear hl
  congr 1
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' h g => rw [← add_zero (0 : _ →₀ A), chainMk_add, map_add, h, g, map_add]
    | single => rw [chainMk_single_left, adj_single, adj_single]; rfl
  · induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' h g => rw [← add_zero (0 : _ →₀ A), chainMk_add, map_add, h, g, map_add]
    | single => rw [chainMk_single_right, adj_single, adj_single]; rfl

@[simp] lemma pair_chainMk (p : A →+ B →+ C) (x : (Cx.fiber (f.pull A)).E i)
    (c : G.gen i →₀ B) (b : F.gen (i-1) →₀ B) :
    (cone f).pair p x (chainMk f c b) = G.pair p (fst x) c + F.pair p (snd x) b :=
  adj_chainMk f (((cone f).post p).f i x) c b

lemma inclusion_push (c : G.gen i →₀ A) :
    (inclusion f).push c = chainMk f c 0 := by
  apply adj_ext
  intros
  rw [Hom.adj_push, adj_chainMk, map_zero, add_zero]; rfl

@[simp] lemma map_push (f' : F' ⟶ G') (g : G ⟶ G') (h : F ⟶ F') (w : f ≫ g = h ≫ f')
    (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (map f f' g h w).push (chainMk f c b) = chainMk f' (g.push c) (h.push b) := by
  apply adj_ext
  intros
  rw [Hom.adj_push, adj_chainMk, adj_chainMk, Hom.adj_push, Hom.adj_push]; rfl

@[simp] lemma coeff_chainMk (φ : A →+ B)
    (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).coeff φ (chainMk f c b) =
      chainMk f (G.coeff φ c) (F.coeff φ b) := by
  apply Finsupp.ext
  rintro (_|_) <;> rfl

lemma boundary_chainMk (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).boundary (sub_add_cancel i 1) (chainMk f c b) =
      chainMk f (G.boundary (sub_add_cancel i 1) c + f.push b)
        (-F.boundary (sub_add_cancel _ 1) b) := by
  apply adj_ext
  intro B _ x
  rw [adj_boundary, adj_chainMk, adj_chainMk, map_add, map_neg, adj_boundary, adj_boundary,
    Hom.adj_push, fst_d, snd_d]
  rw [Cx.reindex_refl, map_sub, AddMonoidHom.sub_apply, add_assoc, ← sub_eq_add_neg]

@[simp] lemma isCycle_chainMk (c : G.gen i →₀ A) (b : F.gen (i-1) →₀ A) :
    (cone f).IsCycle (chainMk f c b) ↔
      G.boundary (sub_add_cancel i 1) c + f.push b = 0 ∧ F.IsCycle b := by
  rw [IsCycle, boundary_chainMk, chainMk_eq_zero, neg_eq_zero]; rfl

/-- Evaluation on the connecting map: minus evaluation on the second component. -/
lemma cycleEval_δ (p : A →+ B →+ C)
    {c : G.gen i →₀ B} {b : F.gen (i-1) →₀ B}
    (h : (cone f).IsCycle (chainMk f c b)) (a : (F.cochain A).H (i-1)) :
    (cone f).cycleEval p (chainMk f c b) (δ (f.pull A) (sub_add_cancel i 1) a) =
      -F.cycleEval p b a := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj a
  rw [δ_cl (sub_add_cancel i 1) hx, cycleEval_cl _ _ h (cycle_δ_mk (sub_add_cancel i 1) hx), pair_chainMk,
    cycleEval_cl _ _ ((isCycle_chainMk ..).mp h).2 hx]
  simp

end cone
end Frame

/-! ## Relative singular chains -/

variable {X Y Z D D' D'' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace D'']
  (u : C(D, X)) (v : C(D', Y)) (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g)

/-- Frame for relative singular (co)chains.

We write `SS.frameMap (singMap _)` here instead of `frameMap` so
the cochain map is reducibly `pull`. -/
abbrev relFrame : Frame :=
  Frame.cone (SS.frameMap (singMap u))

example [Module R A] : (relFrame u).Compatible R A := inferInstance

abbrev absToRelFrame : frame X ⟶ relFrame u :=
  Frame.cone.inclusion _

abbrev relFrameMap (u : C(D, X)) (v : C(D', Y))
    (f : C(X, Y)) (g : C(D, D')) (w : f.comp u = v.comp g) :
    relFrame u ⟶ relFrame v :=
  Frame.cone.map _ _ (SS.frameMap (singMap f)) (SS.frameMap (singMap g)) (by
    rw [← SS.frameMap_comp, ← SS.frameMap_comp, ← singMap_comp, ← singMap_comp, w])

lemma relFrameMap_pull : (relFrameMap u v f g w).pull A = relPull A u v f g w := rfl

@[simp] lemma relFrameMap_id : relFrameMap u u (.id X) (.id D) rfl = 𝟙 _ :=
  Frame.hom_ext fun _ => relPull_id u

lemma relFrameMap_comp (t : C(D'', Z))
    (f' : C(Y, Z)) (g' : C(D', D'')) (w' : f'.comp v = t.comp g') :
    relFrameMap u v f g w ≫ relFrameMap v t f' g' w' =
      relFrameMap u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) :=
  Frame.hom_ext fun _ => relPull_comp u v f g w t f' g' w'

lemma absToRelFrame_relFrameMap :
    absToRelFrame u ≫ relFrameMap u v f g w =
      frameMap f ≫ absToRelFrame v := rfl

abbrev relChainMk (c : (frame X).gen i →₀ A) (b : (frame D).gen (i-1) →₀ A) :
    (relFrame u).gen i →₀ A :=
  Frame.cone.chainMk (SS.frameMap (singMap u)) c b

lemma isCycle_relChainMk (c : (frame X).gen i →₀ A) (b : (frame D).gen (i-1) →₀ A) :
    (relFrame u).IsCycle (relChainMk u c b) ↔
      (frame X).boundary (sub_add_cancel i 1) c + (frameMap u).push b = 0 ∧
      (frame D).IsCycle b :=
  Frame.cone.isCycle_chainMk _ _ _

lemma push_relChainMk (c : (frame X).gen i →₀ A) (b : (frame D).gen (i-1) →₀ A) :
    (relFrameMap u v f g w).push (relChainMk u c b) =
      relChainMk v ((frameMap f).push c) ((frameMap g).push b) :=
  Frame.cone.map_push ..

end OAI.NumberTheory.Transcendence.Betti

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Betti.PullH
section

/-! # Pullback and LES maps as linear maps -/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y Z D E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F] {i j : ℤ} (R : Type) [Ring R]

/-- Pullback on singular cohomology. -/
def pullH (f : C(X, Y)) (i : ℤ) : cohom R Y i →ₗ[R] cohom R X i :=
  (pull R f).HLinear (pull_linear R f) i

lemma pullH_apply (f : C(X, Y)) (x : cohom R Y i) :
    pullH R f i x = (pull R f).H i x := rfl

@[simp] lemma pullH_id (i : ℤ) : pullH R (.id X) i = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [pullH_apply, pull_id, Cx.Hom.id_H]
  rfl

@[simp] lemma pullH_comp (f : C(Y, Z)) (g : C(X, Y)) (i : ℤ) :
    pullH R (f.comp g) i = (pullH R g i) ∘ₗ (pullH R f i) := by
  refine LinearMap.ext fun x => ?_
  rw [pullH_apply, pull_comp, Cx.Hom.comp_H]
  rfl

lemma pullH_comp_apply (f : C(Y, Z)) (g : C(X, Y)) (x : cohom R Z i) :
    pullH R (f.comp g) i x = pullH R g i (pullH R f i x) := by rw [pullH_comp]; rfl

@[simp] lemma pullH_constClass (f : C(X, Y)) (a : R) :
    pullH R f 0 (constClass Y a) = constClass X a := pull_constClass f a

lemma pullH_bijective (f : C(X, Y)) (hf : IsHomeomorph f) (i : ℤ) :
    Function.Bijective (pullH R f i) := pull_qiso_of_homeo f hf i

variable (u : C(D, X))

/-- Forgetful map for relative cohomology. -/
def πH (i : ℤ) : relCohom R u i →ₗ[R] cohom R X i :=
  (Cx.fiber.π (pull R u)).HLinear Cx.fiber.linear_π i

lemma πH_apply (x : relCohom R u i) :
    πH R u i x = (Cx.fiber.π (pull R u)).H i x := rfl

/-- Boundary for relative cohomology. -/
def δH (h : i + 1 = j) : cohom R D i →ₗ[R] relCohom R u j where
  __ := Cx.fiber.δ (pull R u) h
  map_smul' := Cx.fiber.δ_smul h

lemma δH_apply (h : i + 1 = j) (x : cohom R D i) :
    δH R u h x = Cx.fiber.δ (pull R u) h x := rfl

lemma exact_πH_pullH (i : ℤ) : Function.Exact (πH R u i) (pullH R u i) :=
  (Cx.fiber.les _).mid i

lemma exact_pullH_δH (h : i + 1 = j) : Function.Exact (pullH R u i) (δH R u h) :=
  (Cx.fiber.les _).right h

lemma exact_δH_πH (h : i + 1 = j) : Function.Exact (δH R u h) (πH R u j) :=
  (Cx.fiber.les _).left h

@[simp] lemma pullH_πH (x : relCohom R u i) : pullH R u i (πH R u i x) = 0 :=
  (exact_πH_pullH R u i).apply_apply_eq_zero x

@[simp] lemma δH_pullH (h : i + 1 = j) (x : cohom R X i) :
    δH R u h (pullH R u i x) = 0 :=
  (exact_pullH_δH R u h).apply_apply_eq_zero x

@[simp] lemma πH_δH (h : i + 1 = j) (x : cohom R D i) : πH R u j (δH R u h x) = 0 :=
  (exact_δH_πH R u h).apply_apply_eq_zero x

variable (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E)) (w : f.comp u = v.comp g)

/-- Pullback on relative cohomology. -/
def relPullH (w : f.comp u = v.comp g) (i : ℤ) :
    relCohom R v i →ₗ[R] relCohom R u i :=
  (relPull R u v f g w).HLinear (relPull_linear R u v f g w) i

lemma relPullH_apply (x : relCohom R v i) :
    relPullH R u v f g w i x = (relPull R u v f g w).H i x := rfl

@[simp] lemma relPullH_id (i : ℤ) :
    relPullH R u u (.id _) (.id _) rfl i = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  erw [relPullH_apply, relPull_id, Cx.Hom.id_H]
  rfl

lemma relPullH_comp (t : C(F, Z)) (f' : C(Y, Z)) (g' : C(E, F))
    (w' : f'.comp v = t.comp g') (i : ℤ) :
    (relPullH R u v f g w i) ∘ₗ (relPullH R v t f' g' w' i) =
      relPullH R u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) i := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, relPullH_apply, relPullH_apply, relPullH_apply,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, relPull_comp]

lemma relPullH_δH (h : i + 1 = j) (x : cohom R E i) :
    relPullH R u v f g w j (δH R v h x) = δH R u h (pullH R g i x) :=
  relPull_δ u v f g w h x

lemma πH_relPullH (x : relCohom R v i) :
    πH R u i (relPullH R u v f g w i x) = pullH R f i (πH R v i x) := by
  rw [πH_apply, relPullH_apply, pullH_apply, πH_apply,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  rfl

lemma relPullH_comp_apply (t : C(F, Z)) (f' : C(Y, Z)) (g' : C(E, F))
    (w' : f'.comp v = t.comp g') (x : relCohom R t i) :
    relPullH R u v f g w i (relPullH R v t f' g' w' i x) =
      relPullH R u t (f'.comp f) (g'.comp g)
        (by rw [ContinuousMap.comp_assoc, w, ← ContinuousMap.comp_assoc, w']; rfl) i x :=
  DFunLike.congr_fun (relPullH_comp R u v f g w t f' g' w' i) x

lemma relPullH_bijective (hf : ∀ i, Function.Bijective (pullH R f i))
    (hg : ∀ i, Function.Bijective (pullH R g i)) (i : ℤ) :
    Function.Bijective (relPullH R u v f g w i) :=
  relPull_qiso u v f g w hf hg i

end OAI.NumberTheory.Transcendence.Betti

end
end
end
