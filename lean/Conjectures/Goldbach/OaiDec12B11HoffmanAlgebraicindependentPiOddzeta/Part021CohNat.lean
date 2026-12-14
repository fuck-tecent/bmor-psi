import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.GroupTheory.FreeAbelianGroup
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part008Pairing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Cell.Basic
section

/-!
# Cell complexes

Here a `Cell C` is a formal finite complex of objects of a category
`C`. These formal complexes are our basic objects for many constructions:
* Cohomology (of varieties, pairs, etc.) and period comparisons by
  means of diagram-level zigzags;
* The category of geometric motives, essentially a localization on
  these formal complexes.

Concretely this is a strictly finite complex in the additive envelope of
`C`. For ease of use we keep a single index type and a degree function;
Mathlib's `Mat_` or similar constructions degree-by-degree tend to introduce
dependent types. Also this permits finite data (algorithmic use).

Grading convention: `deg` is the **chain** degree, so that a single
`X` in degree one corresponds in cohomological conventions to
the complex concentrated in degree −1, or `X[1]`. Consequently in
**cochains** `A.coh P`, the total (cohomological) degree is
`A.deg i + (internal degree)`. Total differential convention:
horizontal = cell direction (pull back by matrix entries),
vertical sign `(-1)^(A.deg i)`.

API:
* Notation `(FreeAbelianGroup (X ⟶ Y))` = `FreeAbelianGroup (X ⟶ Y)`, generators
  `FreeAbelianGroup.of`; `ZArrow.comp` for composition. No
  preadditive structure on `C` needed.
* `Cell C` is a preadditive category. Objects `A : Cell C`, matrix
  maps `f : A ⟶ B`; entries `f.f i j : (FreeAbelianGroup (A.X i ⟶ B.X j))`.
  `Cell.comp_f` expands a composite.
* `A.coh P` is a `Cx` for a presheaf complex `P : Cᵒᵖ ⥤ Cx`;
  use form `x : (A.coh P).E n` for cochains consistently
  (rather than definitionally equal `A.Cochain P n` form).
  Term `x.val i q` in degree `q` of `P(A.X i)`, zero unless
  `A.deg i + q = n` (`x.supp i q h`). Expand the differential
  with `Cell.val_d` (auto (q-1)) or `Cell.val_d'`.
* `Cell.pull P f : B.coh P ⟶ A.coh P`; `Cell.val_pull` to expand.

Tip: spell out the universes of `Cx` explicitly while proving
theorems if `simp` unexpectedly doesn't simplify, due to universe
metavariables.
-/

section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe v u w
variable {C : Type u} [Category.{v} C]

/- Formal integral sums of arrows. -/

namespace ZArrow

open FreeAbelianGroup

variable {W X Y Z : C}

/-- Composition, bundled. -/
def compAdd : ((FreeAbelianGroup (X ⟶ Y))) →+ ((FreeAbelianGroup (Y ⟶ Z))) →+ ((FreeAbelianGroup (X ⟶ Z))) :=
  lift (fun f => map (fun g => f ≫ g))

/-- Composition. -/
def comp (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) : (FreeAbelianGroup (X ⟶ Z)) :=
  compAdd f g

@[simp] lemma of_comp_of (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp (of f) (of g) = of (f ≫ g) := by simp [comp, compAdd, map_of_apply]

@[simp] lemma zero_comp (g : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (0 : (FreeAbelianGroup (X ⟶ Y))) g = 0 := map_zero (compAdd.flip g)

@[simp] lemma comp_zero (g : (FreeAbelianGroup (X ⟶ Y))) :
    comp g (0 : (FreeAbelianGroup (Y ⟶ Z))) = 0 := map_zero (compAdd g)

@[simp] lemma add_comp (f f' : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (f + f') g = comp f g + comp f' g :=
  map_add (compAdd.flip g) f f'

@[simp] lemma sub_comp (f f' : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (f - f') g = comp f g - comp f' g :=
  map_sub (compAdd.flip g) f f'

@[simp] lemma neg_comp (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (-f) g = -comp f g :=
  map_neg (compAdd.flip g) f

@[simp] lemma nsmul_comp (n : ℕ) (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (n • f) g = n • comp f g :=
  map_nsmul (compAdd.flip g) n f

@[simp] lemma zsmul_comp (n : ℤ) (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (n • f) g = n • comp f g :=
  map_zsmul (compAdd.flip g) n f

lemma sum_comp {ι : Type*} (s : Finset ι) (f : ι → ((FreeAbelianGroup (X ⟶ Y)))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (∑ i ∈ s, f i) g = ∑ i ∈ s, comp (f i) g :=
  map_sum (compAdd.flip g) f s

@[simp] lemma comp_add (g : (FreeAbelianGroup (X ⟶ Y))) (f f' : (FreeAbelianGroup (Y ⟶ Z))) :
    comp g (f + f') = comp g f + comp g f' :=
  map_add (compAdd g) f f'

@[simp] lemma comp_sub (g : (FreeAbelianGroup (X ⟶ Y))) (f f' : (FreeAbelianGroup (Y ⟶ Z))) :
    comp g (f - f') = comp g f - comp g f' :=
  map_sub (compAdd g) f f'

@[simp] lemma comp_neg (g : (FreeAbelianGroup (X ⟶ Y))) (f : (FreeAbelianGroup (Y ⟶ Z))) :
    comp g (-f) = -comp g f :=
  map_neg (compAdd g) f

@[simp] lemma comp_nsmul (n : ℕ) (g : (FreeAbelianGroup (X ⟶ Y))) (f : (FreeAbelianGroup (Y ⟶ Z))) :
    comp g (n • f) = n • comp g f :=
  map_nsmul (compAdd g) n f

@[simp] lemma comp_zsmul (n : ℤ) (g : (FreeAbelianGroup (X ⟶ Y))) (f : (FreeAbelianGroup (Y ⟶ Z))) :
    comp g (n • f) = n • comp g f :=
  map_zsmul (compAdd g) n f

lemma comp_sum {ι : Type*} (s : Finset ι) (g : (FreeAbelianGroup (X ⟶ Y))) (f : ι → ((FreeAbelianGroup (Y ⟶ Z)))) :
    comp g (∑ i ∈ s, f i) = ∑ i ∈ s, comp g (f i) :=
  map_sum (compAdd g) f s

@[simp] lemma id_comp (f : (FreeAbelianGroup (X ⟶ Y))) : comp (of (𝟙 X)) f = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] lemma comp_id (f : (FreeAbelianGroup (X ⟶ Y))) : comp f (of (𝟙 Y)) = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma assoc (f : (FreeAbelianGroup (W ⟶ X))) (g : (FreeAbelianGroup (X ⟶ Y))) (h : (FreeAbelianGroup (Y ⟶ Z))) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> try solve | simp [-of_comp_of, *]
  rw [of_comp_of]
  induction h using FreeAbelianGroup.induction_on <;> simp_all

lemma massoc {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → C} {Y : κ → C}
    (f : ∀ i, (FreeAbelianGroup (W ⟶ X i))) (g : ∀ i j, (FreeAbelianGroup (X i ⟶ Y j))) (h : ∀ j, (FreeAbelianGroup (Y j ⟶ Z))) :
    ∑ j, comp (∑ i, comp (f i) (g i j)) (h j) =
      ∑ i, comp (f i) (∑ j, comp (g i j) (h j)) := by
  simp only [sum_comp, comp_sum, assoc]
  rw [Finset.sum_comm]

section diag
variable {ι : Type*} (X : ι → C)
open scoped Classical in
/-- Kronecker delta. -/
def delta (i j : ι) : (FreeAbelianGroup (X i ⟶ X j)) :=
  if h : i = j then of (eqToHom (congrArg X h)) else 0

@[simp] lemma delta_self (i : ι) : delta X i i = of (𝟙 (X i)) := by simp [delta]

@[simp] lemma delta_of_ne {i j : ι} (h : i ≠ j) : delta X i j = 0 := by simp [delta, h]

variable [Fintype ι]

@[simp] lemma delta_comp (f : ∀ i, (FreeAbelianGroup (X i ⟶ Y))) (i : ι) :
    ∑ j, comp (delta X i j) (f j) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

@[simp] lemma comp_delta (f : ∀ i, (FreeAbelianGroup (W ⟶ X i))) (i : ι) :
    ∑ j, comp (f j) (delta X j i) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h])]
  simp

end diag
end ZArrow
open ZArrow

/-- A finite formal complex. -/
structure Cell (C : Type u) [Category.{v} C] where
  ι : Type
  [fintype : Fintype ι]
  deg : ι → ℤ
  X : ι → C
  d (i j : ι) : (FreeAbelianGroup (X i ⟶ X j))
  d_deg (i j : ι) : deg i ≠ deg j + 1 → d i j = 0
  dd (i k : ι) : ∑ j, comp (d i j) (d j k) = 0

namespace Cell

instance fieldb582p0 : OAI.projectionType (@fintype) := @fintype
@[simp] alias projb582p1 := dd

variable {A B D : Cell C}

structure Hom (A B : Cell C) where
  f (i : A.ι) (j : B.ι) : (FreeAbelianGroup (A.X i ⟶ B.X j))
  f_deg (i j) : A.deg i ≠ B.deg j → f i j = 0
  comm (i k) : ∑ j, comp (f i j) (B.d j k) = ∑ j, comp (A.d i j) (f j k)

lemma Hom.f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : Category.{v} (Cell C) where
  Hom := Hom
  id A :=
    { f := delta A.X
      f_deg := fun _ _ h => delta_of_ne _ (ne_of_apply_ne _ h)
      comm := by intros; rw [delta_comp, comp_delta] }
  comp {A B D} f g :=
    { f := fun i k => ∑ j, comp (f.f i j) (g.f j k)
      f_deg := by
        intro i k h
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h' : A.deg i = B.deg j
        · rw [h'] at h
          simp [g.f_deg _ _ h]
        · simp [f.f_deg _ _ h']
      comm := by
        intro i k
        rw [massoc]
        simp_rw [g.comm]
        rw [← massoc]
        simp_rw [f.comm]
        rw [massoc] }
  id_comp f := Hom.f_injective <| funext fun _ => funext fun _ => delta_comp ..
  comp_id f := Hom.f_injective <| funext fun _ => funext fun _ => comp_delta ..
  assoc _ _ _ := Hom.f_injective <| funext fun _ => funext fun _ => massoc ..

lemma Hom.ext {f g : A ⟶ B} (h : ∀ i j, f.f i j = g.f i j) : f = g :=
  Hom.f_injective (funext fun i => funext (h i))

@[simp] lemma id_f (i j : A.ι) : (𝟙 A : A ⟶ A).f i j = delta A.X i j := rfl

lemma comp_f (f : A ⟶ B) (g : B ⟶ D) (i k) :
    (f ≫ g).f i k = ∑ j, comp (f.f i j) (g.f j k) := rfl

-- Additive operations as local instances until bundled into Preadditive.
section
local instance : Zero (A ⟶ B) := ⟨⟨0, fun _ _ _ => rfl, by simp⟩⟩
local instance : Add (A ⟶ B) := ⟨fun f g => ⟨f.f + g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_add_distrib, f.comm, g.comm]⟩⟩
local instance : Sub (A ⟶ B) := ⟨fun f g => ⟨f.f - g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_sub_distrib, f.comm, g.comm]⟩⟩
local instance : Neg (A ⟶ B) := ⟨fun f => ⟨-f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [f.comm]⟩⟩
local instance : SMul ℕ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩
local instance : SMul ℤ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩

instance : Preadditive (Cell C) := {
  homGroup A B := Function.Injective.addCommGroup (Hom.f : (A ⟶ B) → _) Hom.f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  , add_comp A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j + g.f i j) (h.f j k) = _ from
    (by simp only [ZArrow.add_comp, Finset.sum_add_distrib]; rfl)
  comp_add A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j) (g.f j k + h.f j k) = _ from
    (by simp only [ZArrow.comp_add, Finset.sum_add_distrib]; rfl) }
end

@[simp] lemma zero_f (i j) : (0 : A ⟶ B).f i j = 0 := rfl
@[simp] lemma add_f (f g : A ⟶ B) (i j) : (f + g).f i j = f.f i j + g.f i j := rfl
@[simp] lemma sub_f (f g : A ⟶ B) (i j) : (f - g).f i j = f.f i j - g.f i j := rfl
@[simp] lemma neg_f (f : A ⟶ B) (i j) : (-f).f i j = -f.f i j := rfl
@[simp] lemma nsmul_f (n : ℕ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl
@[simp] lemma zsmul_f (n : ℤ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl

def entry (i : A.ι) (j : B.ι) : (A ⟶ B) →+ ((FreeAbelianGroup (A.X i ⟶ B.X j))) where
  toFun f := f.f i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma entry_apply (i : A.ι) (j : B.ι) (f : A ⟶ B) : entry i j f = f.f i j := rfl

@[simp] lemma sum_f {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (i j) :
    (∑ a ∈ s, f a).f i j = ∑ a ∈ s, (f a).f i j := map_sum (entry i j) f s

end Cell
open Opposite

namespace ZArrow
open FreeAbelianGroup

-- Evaluation of formal arrows on contravariant cochains
variable (P : Cᵒᵖ ⥤ Cx) {X Y Z : C}

def act : ((FreeAbelianGroup (X ⟶ Y))) →+ (P.obj (op Y) ⟶ P.obj (op X)) :=
  lift (fun f => P.map f.op)

@[simp] lemma act_of (f : X ⟶ Y) : act P (of f) = P.map f.op :=
  lift_apply_of _ _

@[simp] lemma act_comp (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    act P (comp f g) = act P g ≫ act P f := by
  induction f using FreeAbelianGroup.induction_on <;> try solve
    | simp [*, Preadditive.comp_add]
  induction g using FreeAbelianGroup.induction_on <;> simp_all [Preadditive.add_comp]

lemma act_comp_apply (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) (q : ℤ) (x : (P.obj (op Z)).E q) :
    (act P (comp f g)).f q x = (act P f).f q ((act P g).f q x) := by simp

lemma act_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ((FreeAbelianGroup (X ⟶ Y))))
    (q : ℤ) (x : (P.obj (op Y)).E q) :
    (act P (∑ i ∈ s, f i)).f q x = ∑ i ∈ s, (act P (f i)).f q x := by
  let ev : (P.obj (op Y) ⟶ P.obj (op X)) →+ (P.obj (op X)).E q :=
    ⟨⟨fun g => g.f q x, rfl⟩, fun _ _ => rfl⟩
  exact map_sum (ev.comp (act P)) f s

/-- Matrix evaluation identity. -/
lemma act_mat {ι κ : Type*} [Fintype ι] [Fintype κ] {Y : ι → C} {Z : κ → C}
    (f : ∀ i, (FreeAbelianGroup (X ⟶ Y i))) (g : ∀ i j, (FreeAbelianGroup (Y i ⟶ Z j)))
    (q : ℤ) (x : ∀ j, (P.obj (op (Z j))).E q) :
    ∑ j, (act P (∑ i, comp (f i) (g i j))).f q (x j) =
      ∑ i, (act P (f i)).f q (∑ j, (act P (g i j)).f q (x j)) := by
  simp_rw [act_sum_apply, act_comp_apply, map_sum]
  rw [Finset.sum_comm]

@[simp] lemma act_delta {ι : Type*} [Fintype ι] (X : ι → C) (i : ι)
    (q : ℤ) (x : ∀ j, (P.obj (op (X j))).E q) :
    ∑ j, (act P (delta X i j)).f q (x j) = x i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

end ZArrow

namespace Cell

/-- A total cochain with components indexed by both cell and internal
degree; forced zero outside the correct degree. This reduces the
dependent-type overhead of working with totals. -/
structure Cochain (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) where
  val (i : A.ι) (q : ℤ) : (P.obj (op (A.X i))).E q
  supp (i : A.ι) (q : ℤ) : A.deg i + q ≠ n → val i q = 0

variable {A B D : Cell C} {P : Cᵒᵖ ⥤ Cx.{w}} {l m n : ℤ}

namespace Cochain

lemma val_injective : Function.Injective (val : A.Cochain P n → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma ext {x y : A.Cochain P n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  val_injective (funext fun i => funext (h i))

instance : Zero (A.Cochain P n) := ⟨⟨0, by simp⟩⟩
instance : Neg (A.Cochain P n) := ⟨fun x => ⟨-x.val, fun i q h => by simp [x.supp i q h]⟩⟩
instance : Add (A.Cochain P n) := ⟨fun x y => ⟨x.val + y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance : Sub (A.Cochain P n) := ⟨fun x y => ⟨x.val - y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance : SMul ℕ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance : SMul ℤ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance : AddCommGroup (A.Cochain P n) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma val_zero (i q) : (0 : A.Cochain P n).val i q = 0 := rfl
@[simp] lemma val_add (x y : A.Cochain P n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : A.Cochain P n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : A.Cochain P n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

/-- Matrix action, with degree supplied by a support condition. -/
def mat (f : ∀ i j, (FreeAbelianGroup (A.X i ⟶ B.X j)))
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0) :
    B.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => ∑ j, (act P (f i j)).f q (x.val j q), fun i q hi =>
    Finset.sum_eq_zero fun j _ => by
      by_cases hj : B.deg j + q = m
      · simp [h i j (by omega)]
      · simp [x.supp j q hj]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; apply Cochain.ext; intro _ _; simp [Finset.sum_add_distrib]

@[simp] lemma val_mat (f : ∀ i j, (FreeAbelianGroup (A.X i ⟶ B.X j)))
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (x : B.Cochain P m) (i q) :
    (mat f h x).val i q = ∑ j, (act P (f i j)).f q (x.val j q) := rfl

/-- Vertical differential. -/
def vert (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => Cx.sign (A.deg i) •
    (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)),
    fun i q hn => by simp [x.supp i (q - 1) (by omega)]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; apply Cochain.ext; intro _ _; simp [smul_add]

@[simp] lemma val_vert (h : m + 1 = n) (x : A.Cochain P m) (i q) :
    (vert h x).val i q = Cx.sign (A.deg i) •
      (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)) := rfl

lemma vert_vert (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (vert h x) = 0 := by apply Cochain.ext; intro _ _; simp

lemma vert_mat {m' n' : ℤ} (hm : m + 1 = m') (hn : n + 1 = n')
    (f : ∀ i j, (FreeAbelianGroup (A.X i ⟶ B.X j)))
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (h' : ∀ i j, A.deg i - B.deg j ≠ n' - m' → f i j = 0)
    (x : B.Cochain P m) :
    vert hn (mat f h x) = Cx.sign (n - m) • mat f h' (vert hm x) := by
  apply Cochain.ext; intro i q
  simp only [val_vert, val_mat, val_zsmul, map_zsmul, map_sum,
    Cx.Hom.comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : A.deg i - B.deg j = n - m
  · rw [← mul_smul, ← Cx.sign_add, (by omega : n - m + B.deg j = A.deg i)]
  · simp [h i j hj]

def horiz (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n :=
  mat A.d (fun _ _ _ => A.d_deg _ _ (by omega))

lemma horiz_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    horiz g (horiz h x) = 0 := by
  apply Cochain.ext; intro _ _
  simp only [horiz, val_mat]
  rw [← act_mat]
  simp

lemma vert_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (horiz h x) = -horiz g (vert h x) := by
  unfold horiz
  convert vert_mat h g A.d (fun _ _ _ => A.d_deg _ _ (by omega))
    (fun _ _ _ => A.d_deg _ _ (by omega)) x using 1
  rw [show m - l = 1 by omega, Cx.sign_one, neg_one_smul]

end Cochain
open Cochain

/-- Total cochains on a cell for a presheaf complex. -/
def coh (A : Cell C) (P : Cᵒᵖ ⥤ Cx) : Cx where
  E n := .of (A.Cochain P n)
  d h := show A.Cochain P _ →+ A.Cochain P _ from horiz h + vert h
  d_d {i j k} h g x := by
    change A.Cochain P i at x
    simp [vert_vert, horiz_horiz, vert_horiz]

lemma coh_ext {x y : (A.coh P).E n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  Cochain.ext h

@[simp] lemma val_zero (i q) : (0 : (A.coh P).E n).val i q = 0 := rfl
@[simp] lemma val_add (x y : (A.coh P).E n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : (A.coh P).E n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : (A.coh P).E n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

def ev (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) (i : A.ι) (q : ℤ) :
    (A.coh P).E n →+ (P.obj (op (A.X i))).E q where
  toFun x := x.val i q
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma ev_apply (x : (A.coh P).E n) (i q) : A.ev P n i q x = x.val i q := rfl

@[simp] lemma val_sum {ι : Type*} (s : Finset ι) (x : ι → (A.coh P).E n) (i q) :
    (∑ a ∈ s, x a).val i q = ∑ a ∈ s, (x a).val i q := map_sum (A.ev P n i q) x s

lemma val_d (h : m + 1 = n) (x : (A.coh P).E m) (i q) :
    ((A.coh P).d h x).val i q =
      ∑ j, (act P (A.d i j)).f q (x.val j q) +
      Cx.sign (A.deg i) • (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q-1)) :=
  rfl

lemma val_d' (h : m + 1 = n) (x : (A.coh P).E m) (i) {q q' : ℤ} (hq : q + 1 = q') :
    ((A.coh P).d h x).val i q' =
      ∑ j, (act P (A.d i j)).f q' (x.val j q') +
      Cx.sign (A.deg i) • (P.obj (op (A.X i))).d hq (x.val i q) := by
  obtain rfl : q = q' - 1 := by omega
  rfl

variable (P)

def Cochain.pull (f : A ⟶ B) (n : ℤ) : B.Cochain P n →+ A.Cochain P n :=
  mat f.f (fun _ _ _ => f.f_deg _ _ (by omega))

lemma Cochain.vert_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    vert h (pull P f m x) = pull P f n (vert h x) := by
  unfold pull
  convert vert_mat h h f.f (fun _ _ _ => f.f_deg _ _ (by omega))
    (fun _ _ _ => f.f_deg _ _ (by omega)) x using 1
  rw [sub_self, Cx.sign_zero, one_smul]

lemma Cochain.horiz_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    horiz h (pull P f m x) = pull P f n (horiz h x) := by
  apply Cochain.ext; intro _ _
  simp only [horiz, pull, val_mat]
  rw [← act_mat, ← act_mat]
  simp_rw [f.comm]

/-- Pullback of cochains. -/
def pull (f : A ⟶ B) : B.coh P ⟶ A.coh P where
  f n := Cochain.pull P f n
  comm h x :=
    show horiz h (Cochain.pull P f _ x) + vert h (Cochain.pull P f _ x) =
      Cochain.pull P f _ (horiz h x + vert h x) from
    by erw [map_add, horiz_pull, vert_pull]

lemma val_pull (f : A ⟶ B) (x : (B.coh P).E n) (i q) :
    ((Cell.pull P f).f n x).val i q = ∑ j, (act P (f.f i j)).f q (x.val j q) := rfl

@[simp] lemma pull_id (A : Cell C) : pull P (𝟙 A) = 𝟙 _ := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [val_pull]

@[simp] lemma pull_comp (f : A ⟶ B) (g : B ⟶ D) :
    pull P (f ≫ g) = pull P g ≫ pull P f := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _
  simp only [val_pull, comp_f, Cx.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [act_mat]

@[simp] lemma pull_zero : pull P (0 : A ⟶ B) = 0 := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [val_pull]

@[simp] lemma pull_add (f g : A ⟶ B) :
    pull P (f + g) = pull P f + pull P g := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [val_pull, Finset.sum_add_distrib]

def pullAdd : (A ⟶ B) →+ (B.coh P ⟶ A.coh P) where
  toFun := pull P
  map_zero' := pull_zero P
  map_add' := pull_add P

@[simp] lemma pullAdd_apply (f : A ⟶ B) : pullAdd P f = pull P f := rfl

@[simp] lemma pull_neg (f : A ⟶ B) : pull P (-f) = -pull P f :=
  map_neg (pullAdd P) f

@[simp] lemma pull_sub (f g : A ⟶ B) : pull P (f - g) = pull P f - pull P g :=
  map_sub (pullAdd P) f g

@[simp] lemma pull_nsmul (n : ℕ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_nsmul (pullAdd P) n f

@[simp] lemma pull_zsmul (n : ℤ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_zsmul (pullAdd P) n f

lemma pull_sum {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    pull P (∑ i ∈ s, f i) = ∑ i ∈ s, pull P (f i) :=
  map_sum (pullAdd P) f s

def cohFunctor : (Cell C)ᵒᵖ ⥤ Cx where
  obj A := A.unop.coh P
  map f := pull P f.unop
  map_id _ := pull_id P _
  map_comp _ _ := pull_comp P _ _

lemma cohFunctor_obj (A : (Cell C)ᵒᵖ) : (cohFunctor P).obj A = A.unop.coh P := rfl
lemma cohFunctor_map {A B : (Cell C)ᵒᵖ} (f : A ⟶ B) :
    (cohFunctor P).map f = pull P f.unop := rfl

def pullIso (e : A ≅ B) : B.coh P ≅ A.coh P where
  hom := pull P e.hom
  inv := pull P e.inv
  hom_inv_id := by rw [← pull_comp, e.inv_hom_id, pull_id]
  inv_hom_id := by rw [← pull_comp, e.hom_inv_id, pull_id]

@[simp] lemma pullIso_hom (e : A ≅ B) : (pullIso P e).hom = pull P e.hom := rfl
@[simp] lemma pullIso_inv (e : A ≅ B) : (pullIso P e).inv = pull P e.inv := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (pull P f) := (pullIso P (asIso f)).isIso_hom

end Cell
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops
section

/-!
# Operations on cells

Basic constructions `empty`, `single`, `shift`, `cone`.
Also permuting the indices: `Cell.diag` constructs a morphism,
`Cell.diagIso` constructs an isomorphism.

Constructions of *cells* (not necessarily their morphisms) usually have
`tag [implicit_reducible]` + `simp` projection rules for `ι`, `deg`, `X`.
This is useful e.g. for rewriting sums indexed by the cells of a cone.

Tips:
* Try `ext (i|i) (k|k) <;> simp [Cell.comp_f, Fintype.sum_sum_type]`
  for morphism identities between cones.
* When `rw [h]` for e.g. a sum lemma seems to miss an obvious match, try
  `rw (transparency := .instances) [h]`, or apply as term.
* When creating new `simp` lemmas on entries of a morphism from/to
  `Cell.cone` (cases inl/inr), it's helpful to replace `Sum.inl` in
  the LHS by `@Sum.inl (no_index _) (no_index _)`; similarly `inr`.
  This is only to help simp when later using these in the presence of
  nested cones and similar operations, since the types will have
  simplified. Or use `rw`.
* Avoid clash with other namespaces called `Hom`,
  `Functor`, `cone`, etc. In particular
  `comp` in this file refers to `OAI.NumberTheory.Transcendence.ZArrow.comp`.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow

universe v u w
variable {C : Type u} [Category.{v} C] {A B D : Cell C}

section diag

/-- The row of `f` at `i` has only one possibly nonzero entry `a`, at column `j`. -/
structure Hom.Row (f : A ⟶ B) (i : A.ι) (j : B.ι) (a : (FreeAbelianGroup (A.X i ⟶ B.X j))) : Prop where
  eq : f.f i j = a
  off (k : B.ι) : k ≠ j → f.f i k = 0

namespace Hom.Row

variable {f : A ⟶ B} {i : A.ι} {j : B.ι} {a : (FreeAbelianGroup (A.X i ⟶ B.X j))}

lemma entry (h : f.Row i j a) (k : B.ι) :
    f.f i k = comp a (delta B.X j k) := by
  obtain rfl | ne := eq_or_ne j k
  · simp [h.eq]
  · simp [ne, h.off _ (Ne.symm ne)]

lemma unique {g : A ⟶ B} (h : f.Row i j a) (h' : g.Row i j a) (k : B.ι) :
    f.f i k = g.f i k := by rw [h.entry, h'.entry]

lemma comp_entry (h : f.Row i j a) (g : B ⟶ D) (k : D.ι) :
    (f ≫ g).f i k = comp a (g.f j k) := by
  rw [comp_f, Fintype.sum_eq_single j (fun l hl => by simp [h.off _ hl]), h.eq]

lemma id (i : A.ι) : Hom.Row (𝟙 A) i i (of (𝟙 _)) := by
  exact ⟨by simp, fun _ h => by simp [Ne.symm h]⟩

lemma comp {g : B ⟶ D} {k : D.ι} {b : (FreeAbelianGroup (B.X j ⟶ D.X k))}
    (h : f.Row i j a) (h' : g.Row j k b) :
    (f ≫ g).Row i k (comp a b) where
  eq := by rw [h.comp_entry, h'.eq]
  off _ hk := by rw [h.comp_entry, h'.off _ hk, comp_zero]

lemma val_pull (h : f.Row i j a) {P : Cᵒᵖ ⥤ Cx.{w}} {n : ℤ} (x : (B.coh P).E n) (q : ℤ) :
    ((pull P f).f n x).val i q = (act P a).f q (x.val j q) := by
  rw [Cell.val_pull, Fintype.sum_eq_single j (fun l hl => by simp [h.off _ hl]), h.eq]

end Hom.Row

/-- Diagonal morphism along an index equivalence. -/
def diag (e : A.ι ≃ B.ι) (a : ∀ i, (FreeAbelianGroup (A.X i ⟶ B.X (e i))))
    (deg : ∀ i, A.deg i = B.deg (e i))
    (comm : ∀ i j, comp (a i) (B.d (e i) (e j)) = comp (A.d i j) (a j)) :
    A ⟶ B where
  f i k := comp (a i) (delta B.X (e i) k)
  f_deg i k h := by
    rw [deg] at h
    simp [ne_of_apply_ne _ h]
  comm i k := by
    obtain ⟨j, rfl⟩ := e.surjective k
    rw [Fintype.sum_eq_single (e i) (fun k hk => by simp [Ne.symm hk]),
      Fintype.sum_eq_single j (fun l hl => by simp [e.injective.ne hl])]
    simpa using comm i j

lemma diag_f (e : A.ι ≃ B.ι) (a : ∀ i, (FreeAbelianGroup (A.X i ⟶ B.X (e i)))) (deg comm) (i j) :
    (diag e a deg comm).f i j = comp (a i) (delta B.X (e i) j) := rfl

lemma diag_row (e : A.ι ≃ B.ι) (a : ∀ i, (FreeAbelianGroup (A.X i ⟶ B.X (e i)))) (deg comm) (i) :
    (diag e a deg comm).Row i (e i) (a i) :=
  ⟨by simp [diag_f], fun _ h => by simp [diag_f, Ne.symm h]⟩

variable (e : A.ι ≃ B.ι) (a : ∀ i, (FreeAbelianGroup (A.X i ⟶ B.X (e i)))) (b : ∀ i, (FreeAbelianGroup (B.X (e i) ⟶ A.X i)))
  (deg : ∀ i, A.deg i = B.deg (e i))
  (comm : ∀ i j, comp (a i) (B.d (e i) (e j)) = comp (A.d i j) (a j))
  (ab : ∀ i, comp (a i) (b i) = of (𝟙 _)) (ba : ∀ i, comp (b i) (a i) = of (𝟙 _))

/-- Diagonal morphism along the inverse equivalence. -/
def diagBack (comm' : ∀ i j, comp (b i) (A.d i j) = comp (B.d (e i) (e j)) (b j)) :
    B ⟶ A where
  f k j := comp (delta B.X k (e j)) (b j)
  f_deg k j h := by
    rw [deg] at h
    simp [ne_of_apply_ne _ h]
  comm k j := by
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [Fintype.sum_eq_single i (fun l hl => by simp [e.injective.ne (Ne.symm hl)]),
      Fintype.sum_eq_single (e j) (fun _ h => by simp [h])]
    simpa using comm' i j

lemma diagBack_row (hc) (i) :
    (diagBack e b deg hc).Row (e i) i (b i) :=
  ⟨by simp [diagBack], fun _ h => by simp [diagBack, e.injective.ne (Ne.symm h)]⟩

/-- Diagonal isomorphism along an index equivalence. -/
def diagIso : A ≅ B where
  hom := diag e a deg comm
  inv := diagBack e b deg (fun i j => by
    rw [← comp_id (A.d i j), ← ab j, ← assoc (A.d i j), ← comm,
      ← assoc, ← assoc, ba, id_comp])
  hom_inv_id := Hom.ext fun i _ =>
    ((diag_row e a deg comm i).comp (diagBack_row ..)).unique
      (by rw [ab]; exact Hom.Row.id _) _
  inv_hom_id := by
    apply Cell.Hom.ext; rintro k l
    obtain ⟨i, rfl⟩ := e.surjective k
    exact ((diagBack_row ..).comp (diag_row e a deg comm i)).unique
      (by rw [ba]; exact Hom.Row.id _) _

lemma diagIso_hom_row (i) :
    (diagIso e a b deg comm ab ba).hom.Row i (e i) (a i) := by
  simp only [diagIso]
  exact diag_row ..

lemma diagIso_inv_row (i) :
    (diagIso e a b deg comm ab ba).inv.Row (e i) i (b i) := by
  simp only [diagIso]
  exact diagBack_row ..

end diag

/-- Empty cell. -/
abbrev empty (C : Type u) [Category.{v} C] : Cell C where
  ι := Empty
  deg i := Empty.elim i
  X i := Empty.elim i
  d i := Empty.elim i
  d_deg i := Empty.elim i
  dd i := Empty.elim i

@[simp] lemma empty_ι : (empty C).ι = Empty := rfl

instance : Subsingleton (empty C ⟶ A) := ⟨fun _ _ => by apply Cell.Hom.ext; rintro i _; cases i⟩
instance : Subsingleton (A ⟶ empty C) := ⟨fun _ _ => by apply Cell.Hom.ext; rintro i j; cases j⟩

instance (P : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    Subsingleton (((empty C).coh P).E n) := ⟨fun _ _ => by apply Cochain.ext; intro i; cases i⟩

/-- Single cell (degree zero). -/
abbrev single (X : C) : Cell C where
  ι := Unit
  deg _ := 0
  X _ := X
  d _ _ := 0
  d_deg _ _ _ := rfl
  dd := by simp

@[simp] lemma single_ι (X : C) : (single X).ι = Unit := rfl
@[simp] lemma single_deg (X : C) (i : Unit) : (single X).deg i = 0 := rfl
@[simp] lemma single_X (X : C) (i : Unit) : (single X).X i = X := rfl
@[simp] lemma single_d (X : C) (i j : Unit) : (single X).d i j = 0 := rfl

section single
variable {X Y Z : C}

/-- Single-cell arrow from a formal sum. -/
def singleZ (f : (FreeAbelianGroup (X ⟶ Y))) : single X ⟶ single Y where
  f _ _ := f
  f_deg _ _ h := (h rfl).elim
  comm := by simp

@[simp] lemma singleZ_f (f : (FreeAbelianGroup (X ⟶ Y))) (i j : Unit) : (singleZ f).f i j = f := rfl

@[simp] lemma singleZ_comp (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    singleZ (comp f g) = singleZ f ≫ singleZ g := by apply Cell.Hom.ext; rintro _ _; simp [comp_f]

def singleEquiv : ((FreeAbelianGroup (X ⟶ Y))) ≃+ (single X ⟶ single Y) where
  toFun := singleZ
  map_add' _ _ := rfl
  invFun f := f.f () ()
  left_inv _ := rfl
  right_inv _ := by apply Cell.Hom.ext; rintro _ _; rfl

@[simp] lemma singleEquiv_apply (f : (FreeAbelianGroup (X ⟶ Y))) : singleEquiv f = singleZ f := rfl

def singleMap (f : X ⟶ Y) : single X ⟶ single Y := singleZ (of f)

@[simp] lemma singleMap_f (f : X ⟶ Y) (i j : Unit) : (singleMap f).f i j = of f := rfl

@[simp] lemma singleMap_id (X : C) : singleMap (𝟙 X) = 𝟙 _ := by
  apply Cell.Hom.ext; rintro ⟨⟩ ⟨⟩
  simp

@[simp] lemma singleZ_of (f : X ⟶ Y) : singleZ (of f) = singleMap f := rfl

@[simp] lemma singleMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleMap (f ≫ g) = singleMap f ≫ singleMap g := by
  simpa using singleZ_comp (of f) (of g)

@[simp] lemma singleZ_zero : singleZ (0 : (FreeAbelianGroup (X ⟶ Y))) = 0 := rfl
@[simp] lemma singleZ_add (f g : (FreeAbelianGroup (X ⟶ Y))) : singleZ (f + g) = singleZ f + singleZ g := rfl
@[simp] lemma singleZ_sub (f g : (FreeAbelianGroup (X ⟶ Y))) : singleZ (f - g) = singleZ f - singleZ g := rfl
@[simp] lemma singleZ_neg (f : (FreeAbelianGroup (X ⟶ Y))) : singleZ (-f) = -singleZ f := rfl
@[simp] lemma singleZ_nsmul (f : (FreeAbelianGroup (X ⟶ Y))) (n : ℕ) : singleZ (n • f) = n • singleZ f := rfl
@[simp] lemma singleZ_zsmul (f : (FreeAbelianGroup (X ⟶ Y))) (n : ℤ) : singleZ (n • f) = n • singleZ f := rfl
lemma singleZ_sum {ι : Type*} (s : Finset ι) (f : ι → ((FreeAbelianGroup (X ⟶ Y)))) :
    singleZ (∑ i ∈ s, f i) = ∑ i ∈ s, singleZ (f i) :=
  map_sum singleEquiv f s

abbrev singleFunctor (C : Type u) [Category.{v} C] : C ⥤ Cell C where
  obj := single
  map := singleMap
  map_id := singleMap_id
  map_comp := singleMap_comp

@[simp] lemma singleFunctor_obj (X : C) : (singleFunctor C).obj X = single X := rfl
@[simp] lemma singleFunctor_map (f : X ⟶ Y) : (singleFunctor C).map f = singleMap f := rfl

instance (f : X ⟶ Y) [IsIso f] : IsIso (singleMap f) :=
  Functor.map_isIso (singleFunctor C) f

def singleIso (e : X ≅ Y) : single X ≅ single Y := (singleFunctor C).mapIso e

@[simp] lemma singleIso_hom (e : X ≅ Y) : (singleIso e).hom = singleMap e.hom := rfl
@[simp] lemma singleIso_inv (e : X ≅ Y) : (singleIso e).inv = singleMap e.inv := rfl

end single

/-! ## Shifts -/

/-- Positive shift increases cell degrees. -/
abbrev shift (A : Cell C) (n : ℤ) : Cell C where
  ι := A.ι
  deg i := A.deg i + n
  X := A.X
  d i j := Cx.sign n • A.d i j
  d_deg i j h := by simp [A.d_deg i j (by omega)]
  dd := by simp

section shift
variable (A) (n : ℤ)
@[simp] lemma shift_ι : (A.shift n).ι = A.ι := rfl
@[simp] lemma shift_deg (i : A.ι) : (A.shift n).deg i = A.deg i + n := rfl
@[simp] lemma shift_X : (A.shift n).X = A.X := rfl
@[simp] lemma shift_d (i j : A.ι) : (A.shift n).d i j = Cx.sign n • A.d i j := rfl

variable {A}

def shiftMap (f : A ⟶ B) (n : ℤ) : A.shift n ⟶ B.shift n where
  f := f.f
  f_deg i j h := f.f_deg i j (by simpa using h)
  comm := by simp [← Finset.smul_sum, f.comm]

@[simp] lemma shiftMap_f (f : A ⟶ B) : (shiftMap f n).f = f.f := rfl
@[simp] lemma shiftMap_id (A : Cell C) : shiftMap (𝟙 A) n = 𝟙 _ := rfl
@[simp] lemma shiftMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    shiftMap (f ≫ g) n = shiftMap f n ≫ shiftMap g n := rfl
@[simp] lemma shiftMap_zero : shiftMap (0 : A ⟶ B) n = 0 := rfl
@[simp] lemma shiftMap_add (f g : A ⟶ B) : shiftMap (f + g) n = shiftMap f n + shiftMap g n := rfl
@[simp] lemma shiftMap_neg (f : A ⟶ B) : shiftMap (-f) n = -shiftMap f n := rfl
@[simp] lemma shiftMap_sub (f g : A ⟶ B) : shiftMap (f - g) n = shiftMap f n - shiftMap g n := rfl
@[simp] lemma shiftMap_nsmul (f : A ⟶ B) (m : ℕ) : shiftMap (m • f) n = m • shiftMap f n := rfl
@[simp] lemma shiftMap_zsmul (f : A ⟶ B) (m : ℤ) : shiftMap (m • f) n = m • shiftMap f n := rfl

abbrev shifting (C : Type u) [Category.{v} C] (n : ℤ) : Cell C ⥤ Cell C where
  obj A := A.shift n
  map f := shiftMap f n
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma shifting_obj : (shifting C n).obj A = A.shift n := rfl
@[simp] lemma shifting_map (f : A ⟶ B) : (shifting C n).map f = shiftMap f n := rfl

def shiftIso (e : A ≅ B) (n : ℤ) : A.shift n ≅ B.shift n := (shifting C n).mapIso e

@[simp] lemma shiftIso_hom (e : A ≅ B) : (shiftIso e n).hom = shiftMap e.hom n := rfl
@[simp] lemma shiftIso_inv (e : A ≅ B) : (shiftIso e n).inv = shiftMap e.inv n := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (shiftMap f n) :=
  Functor.map_isIso (shifting C n) f

/-- Identity matrix is an isomorphism when degrees and differentials
agree. This helper is useful when cells definitionally share the same
indices and underlying objects, and it avoids transport. -/
def sameIso (A : Cell C) {deg : A.ι → ℤ}
    {d : ∀ i j, (FreeAbelianGroup (A.X i ⟶ A.X j))} {dg dd}
    (h : ∀ i, A.deg i = deg i) (g : ∀ i j, A.d i j = d i j) :
    A ≅ Cell.mk A.ι deg A.X d dg dd where
  hom := {
    f := delta A.X
    f_deg := by simp [h]; exact fun _ _ hij => delta_of_ne _ (ne_of_apply_ne _ hij)
    comm := by intro i k; simp [g]
  }
  inv := {
    f := delta A.X
    f_deg := by simp [h]; exact fun _ _ hij => delta_of_ne _ (ne_of_apply_ne _ hij)
    comm := by intro i k; simp [g]
  }
  hom_inv_id := Hom.ext fun _ _ => delta_comp ..
  inv_hom_id := Hom.ext fun _ _ => delta_comp ..

def shiftZeroIso (A : Cell C) : A.shift 0 ≅ A :=
  sameIso _ (by simp) (by simp)

def shiftAddIso (A : Cell C) (m n : ℤ) :
    A.shift (m + n) ≅ (A.shift m).shift n :=
  sameIso _ (by simp [add_assoc]) (by simp [Cx.sign_add, ← mul_smul, mul_comm])

@[simp] lemma shiftZeroIso_hom_f : A.shiftZeroIso.hom.f = delta A.X := rfl
@[simp] lemma shiftZeroIso_inv_f : A.shiftZeroIso.inv.f = delta A.X := rfl
@[simp] lemma shiftAddIso_hom_f (m n : ℤ) : (A.shiftAddIso m n).hom.f = delta A.X := rfl
@[simp] lemma shiftAddIso_inv_f (m n : ℤ) : (A.shiftAddIso m n).inv.f = delta A.X := rfl

/-- Moving a shift across Hom. Both directions are identity matrices
on entries. -/
def slide (m n : ℤ) (h : m + n = 0) :
    (A.shift m ⟶ B) ≃+ (A ⟶ B.shift n) where
  toFun f :=
    { f := f.f
      f_deg := fun i j hij => f.f_deg _ _ (by simp at hij ⊢; omega)
      comm := by
        intro i k
        simp only [shift_d, comp_zsmul, ← Finset.smul_sum]
        erw [f.comm i k]
        simp [show m = -n by omega, ← Finset.smul_sum] }
  invFun f :=
    { f := f.f
      f_deg := fun i j hij => f.f_deg _ _ (by simp at hij ⊢; omega)
      comm := by
        intro i k
        simp only [shift_d, zsmul_comp, ← Finset.smul_sum]
        erw [← f.comm i k]
        simp [show m = -n by omega, ← Finset.smul_sum] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma slide_f (m n) (h) (f : A.shift m ⟶ B) : (slide m n h f).f = f.f := rfl
@[simp] lemma slide_symm_f (m n) (h) (f : A ⟶ B.shift n) :
    ((slide m n h).symm f).f = f.f := rfl

end shift

/-! ## Mapping cone -/
open Sum (inl inr)

-- Hide the type arguments from discrimination tree indexing; they
-- change when simplifying e.g. `(cone f).ι` to a sum type.

/-- Mapping cone; domain cells indexed by inl. Differential blocks
(redirection symbol): LL `-d`, LR `f`, RL `0`, RR `d`. -/
abbrev cone (f : A ⟶ B) : Cell C where
  ι := A.ι ⊕ B.ι
  deg := Sum.rec (fun i => A.deg i + 1) B.deg
  X := Sum.rec A.X B.X
  d := Sum.rec
    (fun i => Sum.rec (fun j => -A.d i j) (f.f i))
    (fun i => Sum.rec (fun _ => 0) (B.d i))
  d_deg := by
    rintro (i|i) (j|j) h
    · simp at h
      simp [A.d_deg i j h]
    · simp at h
      exact f.f_deg i j h
    · rfl
    · exact B.d_deg i j h
  dd := by
    rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type, f.comm]

section cone
variable (f : A ⟶ B)
@[simp] lemma cone_ι : (cone f).ι = (A.ι ⊕ B.ι) := rfl
@[simp] lemma cone_deg_inl (i) : (cone f).deg ((@Sum.inl (no_index _) (no_index _)) i) = A.deg i + 1 := rfl
@[simp] lemma cone_deg_inr (i) : (cone f).deg ((@Sum.inr (no_index _) (no_index _)) i) = B.deg i := rfl
@[simp] lemma cone_X_inl (i) : (cone f).X ((@Sum.inl (no_index _) (no_index _)) i) = A.X i := rfl
@[simp] lemma cone_X_inr (i) : (cone f).X ((@Sum.inr (no_index _) (no_index _)) i) = B.X i := rfl
@[simp] lemma cone_d_inl_inl (i j) : (cone f).d ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = -A.d i j := rfl
@[simp] lemma cone_d_inl_inr (i j) : (cone f).d ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = f.f i j := rfl
@[simp] lemma cone_d_inr_inl (i j) : (cone f).d ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = 0 := rfl
@[simp] lemma cone_d_inr_inr (i j) : (cone f).d ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = B.d i j := rfl

@[simp] lemma cone_delta_inl (i j) :
    delta (ι := no_index (_)) (cone f).X (inl i) (inl j) = delta A.X i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all
@[simp] lemma cone_delta_inr (i j) :
    delta (ι := no_index (_)) (cone f).X (inr i) (inr j) = delta B.X i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all

/-- Inclusion into mapping cone. -/
def inCone : B ⟶ cone f where
  f i := Sum.rec (fun _ => 0) (delta B.X i)
  f_deg := by
    rintro i (j|j) h
    · rfl
    · simp at h
      simp [ne_of_apply_ne _ h]
  comm := by
    rintro i (k|k) <;> simp [Fintype.sum_sum_type]

/-- Projection from mapping cone, positive sign. -/
def πCone : cone f ⟶ A.shift 1 where
  f := Sum.rec (delta A.X) (fun _ _ => 0)
  f_deg := by
    rintro (i|i) j h
    · simp at h
      simp [ne_of_apply_ne _ h]
    · rfl
  comm := by
    rintro (i|i) k <;> simp [Fintype.sum_sum_type]

@[simp] lemma inCone_f_inl (i j) : (inCone f).f i ((@Sum.inl (no_index _) (no_index _)) j) = 0 := rfl
@[simp] lemma inCone_f_inr (i j) : (inCone f).f i ((@Sum.inr (no_index _) (no_index _)) j) = delta B.X i j := rfl
@[simp] lemma πCone_f_inl (i j) : (πCone f).f ((@Sum.inl (no_index _) (no_index _)) i) j = delta A.X i j := rfl
@[simp] lemma πCone_f_inr (i j) : (πCone f).f ((@Sum.inr (no_index _) (no_index _)) i) j = 0 := rfl

lemma inCone_πCone : inCone f ≫ πCone f = 0 := by
  apply Cell.Hom.ext; rintro _ _; simp [comp_f, Fintype.sum_sum_type]

lemma inCone_comp_f (g : cone f ⟶ D) (i j) :
    (inCone f ≫ g).f i j = g.f (inr i) j := by
  simp [comp_f, Fintype.sum_sum_type]

lemma comp_πCone_f (g : D ⟶ cone f) (i j) :
    (g ≫ πCone f).f i j = g.f i (inl j) := by
  simp [comp_f, Fintype.sum_sum_type]

/-- Canonical descent through a cone when the composite is zero. -/
def coneDesc (g : B ⟶ D) (h : f ≫ g = 0) : cone f ⟶ D where
  f := Sum.rec (fun _ _ => 0) g.f
  f_deg := by
    rintro (i|i) j e
    · rfl
    · exact g.f_deg i j e
  comm := by
    rintro (i|i) k <;> simp [Fintype.sum_sum_type]
    · exact (congrArg (fun u => u.f i k) h).symm
    · exact g.comm i k

@[simp] lemma coneDesc_f_inl (g : B ⟶ D) (h) (i j) :
    (coneDesc f g h).f ((@Sum.inl (no_index _) (no_index _)) i) j = 0 := rfl
@[simp] lemma coneDesc_f_inr (g : B ⟶ D) (h) (i j) :
    (coneDesc f g h).f ((@Sum.inr (no_index _) (no_index _)) i) j = g.f i j := rfl
lemma inCone_desc (g : B ⟶ D) (h) :
    inCone f ≫ coneDesc f g h = g := by apply Cell.Hom.ext; rintro _ _; simp [inCone_comp_f]

def coneLift (g : D ⟶ A.shift 1) (h : g ≫ shiftMap f 1 = 0) : D ⟶ cone f where
  f i := Sum.rec (g.f i) (fun _ => 0)
  f_deg := by
    rintro i (j|j) e
    · exact g.f_deg i j e
    · rfl
  comm := by
    rintro i (k|k) <;> simp [Fintype.sum_sum_type]
    · simpa using g.comm i k
    · exact congrArg (fun u => u.f i k) h

@[simp] lemma coneLift_f_inl (g : D ⟶ A.shift 1) (h) (i j) :
    (coneLift f g h).f i ((@Sum.inl (no_index _) (no_index _)) j) = g.f i j := rfl
@[simp] lemma coneLift_f_inr (g : D ⟶ A.shift 1) (h) (i j) :
    (coneLift f g h).f i ((@Sum.inr (no_index _) (no_index _)) j) = 0 := rfl
lemma lift_πCone (g : D ⟶ A.shift 1) (h) :
    coneLift f g h ≫ πCone f = g := by apply Cell.Hom.ext; rintro _ _; simp [comp_πCone_f]

variable {A' B' : Cell C} (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : a ≫ f' = f ≫ b)

/-- Morphism between cones from a strict square. -/
def coneMap (h : a ≫ f' = f ≫ b) : cone f ⟶ cone f' where
  f := Sum.rec (fun i => Sum.rec (a.f i) (fun _ => 0))
    (fun i => Sum.rec (fun _ => 0) (b.f i))
  f_deg := by
    rintro (i|i) (j|j) e
    · exact a.f_deg i j (by simpa using e)
    · rfl
    · rfl
    · exact b.f_deg i j e
  comm := by
    rintro (i|i) (k|k) <;> simp [Fintype.sum_sum_type]
    · exact a.comm i k
    · exact congrArg (fun u => u.f i k) h
    · exact b.comm i k

@[simp] lemma coneMap_f_inl_inl (i j) :
    (coneMap f f' a b h).f ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = a.f i j := rfl
@[simp] lemma coneMap_f_inl_inr (i j) :
    (coneMap f f' a b h).f ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = 0 := rfl
@[simp] lemma coneMap_f_inr_inl (i j) :
    (coneMap f f' a b h).f ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = 0 := rfl
@[simp] lemma coneMap_f_inr_inr (i j) :
    (coneMap f f' a b h).f ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = b.f i j := rfl

lemma inCone_coneMap :
    inCone f ≫ coneMap f f' a b h = b ≫ inCone f' := by
  apply Cell.Hom.ext; rintro i (j|j) <;> rw [inCone_comp_f] <;> simp [comp_f]

lemma coneMap_πCone :
    coneMap f f' a b h ≫ πCone f' = πCone f ≫ shiftMap a 1 := by
  apply Cell.Hom.ext; rintro (i|i) j <;> rw [comp_πCone_f] <;> simp [comp_f]

@[simp] lemma coneMap_id (h0) :
    coneMap f f (𝟙 _) (𝟙 _) h0 = 𝟙 _ := by
  apply Cell.Hom.ext; rintro (i|i) (j|j) <;> simp <;> obtain rfl | ne := eq_or_ne i j <;> simp_all

lemma coneMap_comp {A'' B'' : Cell C} (f'' : A'' ⟶ B'')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (h') :
    coneMap f f' a b h ≫ coneMap f' f'' a' b' h' =
      coneMap f f'' (a ≫ a') (b ≫ b')
        (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) := by
  apply Cell.Hom.ext; rintro (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

def coneIso (x : A ≅ A') (y : B ≅ B') (w : x.hom ≫ f' = f ≫ y.hom) :
    cone f ≅ cone f' where
  hom := coneMap f f' x.hom y.hom w
  inv := coneMap f' f x.inv y.inv (by
    rw [Iso.inv_comp_eq, ← Category.assoc, w, Category.assoc, y.hom_inv_id, Category.comp_id])
  hom_inv_id := by rw [coneMap_comp]; simp
  inv_hom_id := by rw [coneMap_comp]; simp

instance [IsIso a] [IsIso b] : IsIso (coneMap f f' a b h) :=
  (coneIso f f' (asIso a) (asIso b) h).isIso_hom

end cone

/-- Cell of a pair `(X, Y)` (argument the map `Y ⟶ X`). -/
abbrev pair {X Y : C} (f : Y ⟶ X) : Cell C := cone (singleMap f)

/-- Between cells of pairs. -/
abbrev pairMap {X Y X' Y' : C}
    (f : Y ⟶ X) (f' : Y' ⟶ X') (a : Y ⟶ Y') (b : X ⟶ X') (h : a ≫ f' = f ≫ b) :
    pair f ⟶ pair f' :=
  coneMap _ _ (singleMap a) (singleMap b) (by rw [← singleMap_comp, h, singleMap_comp])

end OAI.NumberTheory.Transcendence.Cell

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Cell.Map
section

/-!
# Applying functors to cells

* `ZArrow.mapZ`.
* `A.map F`, `Cell.mapMap F f`, `A.mapTrans τ`, `A.mapCompIso F G`.
* `mapSingleIso`, `mapConeIso`, `mapPairIso`, `mapShiftIso`.

Also API `Cell.Hom.Spot` asserting a matrix has given `ij`
entry, isolated in both row and column. This composes and is
preserved by many operations. Handy for coherence checks: reduce
to comparing entries by `ext`, then compute composite `Spot`s
and use `.compare`, `.post`, `.pre`. See e.g. `mapTrans_naturality`.

Tip: when composing spot facts, give the morphism and index
explicitly in the `*_spot` facts (so procession doesn't try
inferring a morphism from reduced entries). For coherence
related to map composition, consider
`tag [local implicit_reducible] CategoryTheory.Functor.comp CategoryTheory.Functor.id`
`tag [local simp] Cell.functor_comp_obj Cell.functor_id_obj`.
-/

section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

universe v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

/-- Version of `Functor.comp_obj` for dsimp, to use with
`tag [local implicit_reducible] CategoryTheory.Functor.comp`. -/
lemma Cell.functor_comp_obj (F : C ⥤ D) (G : D ⥤ E) (X : C) :
    (F ⋙ G).obj X = G.obj (F.obj X) := rfl
lemma Cell.functor_id_obj (X : C) : (𝟭 C).obj X = X := rfl
@[local simp] alias projb591p0 := Cell.functor_comp_obj
@[local simp] alias projb591p1 := Cell.functor_id_obj

namespace ZArrow
variable (F : C ⥤ D) {X Y Z : C}

def mapZAdd : ((FreeAbelianGroup (X ⟶ Y))) →+ ((FreeAbelianGroup (F.obj X ⟶ F.obj Y))) := FreeAbelianGroup.map F.map

/-- Applying a functor to formal sums. -/
def mapZ (f : (FreeAbelianGroup (X ⟶ Y))) : (FreeAbelianGroup (F.obj X ⟶ F.obj Y)) := mapZAdd F f

@[simp] lemma mapZAdd_apply (f : (FreeAbelianGroup (X ⟶ Y))) : mapZAdd F f = mapZ F f := rfl

@[simp] lemma mapZ_zero : mapZ F (0 : (FreeAbelianGroup (X ⟶ Y))) = 0 := map_zero (mapZAdd F)
@[simp] lemma mapZ_add (f g : (FreeAbelianGroup (X ⟶ Y))) : mapZ F (f + g) = mapZ F f + mapZ F g :=
  map_add (mapZAdd F) f g
@[simp] lemma mapZ_sub (f g : (FreeAbelianGroup (X ⟶ Y))) : mapZ F (f - g) = mapZ F f - mapZ F g :=
  map_sub (mapZAdd F) f g
@[simp] lemma mapZ_neg (f : (FreeAbelianGroup (X ⟶ Y))) : mapZ F (-f) = -mapZ F f := map_neg (mapZAdd F) f
@[simp] lemma mapZ_nsmul (n : ℕ) (f : (FreeAbelianGroup (X ⟶ Y))) : mapZ F (n • f) = n • mapZ F f :=
  map_nsmul (mapZAdd F) n f
@[simp] lemma mapZ_zsmul (n : ℤ) (f : (FreeAbelianGroup (X ⟶ Y))) : mapZ F (n • f) = n • mapZ F f :=
  map_zsmul (mapZAdd F) n f

@[simp] lemma mapZ_of (f : X ⟶ Y) : mapZ F (of f) = of (F.map f) :=
  FreeAbelianGroup.map_of_apply _

@[simp] lemma mapZ_comp (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    mapZ F (comp f g) = comp (mapZ F f) (mapZ F g) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> simp_all

@[simp] lemma mapZ_delta {ι : Type*} (X : ι → C) (i j : ι) :
    mapZ F (delta X i j) = delta (fun i => F.obj (X i)) i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all

@[simp] lemma id_mapZ (f : (FreeAbelianGroup (X ⟶ Y))) : mapZ (𝟭 C) f = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] lemma comp_mapZ (G : D ⥤ E) (f : (FreeAbelianGroup (X ⟶ Y))) :
    mapZ (F ⋙ G) f = mapZ G (mapZ F f) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma naturality {F G : C ⥤ D} (τ : F ⟶ G) (f : (FreeAbelianGroup (X ⟶ Y))) :
    comp (mapZ F f) (of (τ.app Y)) = comp (of (τ.app X)) (mapZ G f) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma mapZ_sum {ι : Type*} (s : Finset ι) (f : ι → ((FreeAbelianGroup (X ⟶ Y)))) :
    mapZ F (∑ i ∈ s, f i) = ∑ i ∈ s, mapZ F (f i) :=
  map_sum (mapZAdd F) f s

end ZArrow

namespace Cell
open ZArrow

variable {A B L : Cell C}

/-- An entry isolated in both row and column. -/
structure Hom.Spot (f : A ⟶ B) (i : A.ι) (j : B.ι) (a : (FreeAbelianGroup (A.X i ⟶ B.X j))) : Prop
    extends Hom.Row f i j a where
  off' (k : A.ι) : k ≠ i → f.f k j = 0

namespace Hom.Spot
variable {f : A ⟶ B} {i : A.ι} {j : B.ι} {a a' : (FreeAbelianGroup (A.X i ⟶ B.X j))}

lemma congr (h : f.Spot i j a) (e : a = a') : f.Spot i j a' := e ▸ h

lemma id (i : A.ι) : Hom.Spot (𝟙 A) i i (of (𝟙 _)) :=
  ⟨Row.id _, fun _ h => by simp [h]⟩

/-- Compare entries in a row. -/
lemma compare {g : A ⟶ B} (h : f.Spot i j a) (h' : g.Spot i j a') (e : a = a') (k : B.ι) :
    f.f i k = g.f i k := (h.congr e).toRow.unique h'.toRow k

lemma post (h : f.Spot i j a) (g : B ⟶ L) (k : L.ι) :
    (f ≫ g).f i k = comp a (g.f j k) := h.toRow.comp_entry g k

lemma pre (h : f.Spot i j a) (g : L ⟶ A) (k : L.ι) :
    (g ≫ f).f k j = comp (g.f k i) a := by
  rw [comp_f, Fintype.sum_eq_single i (fun l hl => by simp [h.off' _ hl]), h.eq]

lemma inverse {e : A ≅ B} (h : e.hom.Spot i j a) (b : (FreeAbelianGroup (B.X j ⟶ A.X i)))
    (ab : comp a b = of (𝟙 _)) (ba : comp b a = of (𝟙 _)) :
    e.inv.Spot j i b := by
  have r (k : A.ι) : e.inv.f j k = comp b (delta A.X i k) := by
    rw [← id_comp (e.inv.f j k), ← ba, assoc, ← h.post, e.hom_inv_id, id_f]
  have c (k : B.ι) : e.inv.f k i = comp (delta B.X k j) b := by
    rw [← comp_id (e.inv.f k i), ← ab, ← assoc, ← h.pre, e.inv_hom_id, id_f]
  exact ⟨⟨by simp [r], fun _ hk => by simp [r, Ne.symm hk]⟩, fun _ hk => by simp [c, hk]⟩

lemma comp {g : B ⟶ L} {k} {b} (h : f.Spot i j a) (h' : g.Spot j k b) :
    (f ≫ g).Spot i k (comp a b) :=
  ⟨h.toRow.comp h'.toRow, fun _ hl => by rw [h'.pre, h.off' _ hl, zero_comp]⟩

lemma shift (h : f.Spot i j a) (n : ℤ) : (shiftMap f n).Spot i j a :=
  ⟨⟨h.eq, h.off⟩, h.off'⟩

end Hom.Spot

section diag
variable (e : A.ι ≃ B.ι) (a : ∀ i, (FreeAbelianGroup (A.X i ⟶ B.X (e i)))) (b : ∀ i, (FreeAbelianGroup (B.X (e i) ⟶ A.X i)))

lemma diag_spot (deg comm) (i) : (diag e a deg comm).Spot i (e i) (a i) :=
  ⟨diag_row .., fun _ hk => by simp [diag_f, e.injective.ne hk]⟩

lemma diagIso_hom_spot (deg comm ab ba) (i) :
    (diagIso e a b deg comm ab ba).hom.Spot i (e i) (a i) :=
  diag_spot e a deg comm i

lemma diagIso_inv_spot (deg comm ab ba) (i) :
    (diagIso e a b deg comm ab ba).inv.Spot (e i) i (b i) :=
  (diagIso_hom_spot ..).inverse _ (ab i) (ba i)

end diag

/-- Apply a functor. -/
abbrev map (A : Cell C) (F : C ⥤ D) : Cell D where
  ι := A.ι
  deg := A.deg
  X i := F.obj (A.X i)
  d i j := mapZ F (A.d i j)
  d_deg i j h := by rw [A.d_deg i j h, mapZ_zero]
  dd := by simp [← mapZ_comp, ← mapZ_sum]

variable (F : C ⥤ D)

@[simp] lemma map_ι : (A.map F).ι = A.ι := rfl
@[simp] lemma map_deg : (A.map F).deg = A.deg := rfl
@[simp] lemma map_X : (A.map F).X = fun i => F.obj (A.X i) := rfl
@[simp] lemma map_d (i j) : (A.map F).d i j = mapZ F (A.d i j) := rfl

def mapMap (f : A ⟶ B) : A.map F ⟶ B.map F where
  f i j := mapZ F (f.f i j)
  f_deg i j h := by rw [f.f_deg i j h, mapZ_zero]
  comm := by simp [← mapZ_comp, ← mapZ_sum, f.comm]

@[simp] lemma mapMap_f (f : A ⟶ B) (i j) : (mapMap F f).f i j = mapZ F (f.f i j) := rfl
@[simp] lemma mapMap_id (A : Cell C) : mapMap F (𝟙 A) = 𝟙 _ := by apply Cell.Hom.ext; rintro _ _; simp
@[simp] lemma mapMap_comp (f : A ⟶ B) (g : B ⟶ L) :
    mapMap F (f ≫ g) = mapMap F f ≫ mapMap F g := by
  apply Cell.Hom.ext; rintro _ _; simp [comp_f, mapZ_sum]

@[simp] lemma mapMap_zero : mapMap F (0 : A ⟶ B) = 0 := by apply Cell.Hom.ext; rintro _ _; simp
@[simp] lemma mapMap_add (f g : A ⟶ B) : mapMap F (f + g) = mapMap F f + mapMap F g := by
  apply Cell.Hom.ext; rintro _ _; simp
@[simp] lemma mapMap_sub (f g : A ⟶ B) : mapMap F (f - g) = mapMap F f - mapMap F g := by
  apply Cell.Hom.ext; rintro _ _; simp
@[simp] lemma mapMap_neg (f : A ⟶ B) : mapMap F (-f) = -mapMap F f := by apply Cell.Hom.ext; rintro _ _; simp
@[simp] lemma mapMap_nsmul (n : ℕ) (f : A ⟶ B) :
    mapMap F (n • f) = n • mapMap F f := by apply Cell.Hom.ext; rintro _ _; simp
@[simp] lemma mapMap_zsmul (n : ℤ) (f : A ⟶ B) :
    mapMap F (n • f) = n • mapMap F f := by apply Cell.Hom.ext; rintro _ _; simp

lemma mapMap_sum {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    mapMap F (∑ i ∈ s, f i) = ∑ i ∈ s, mapMap F (f i) := by apply Cell.Hom.ext; rintro _ _; simp [mapZ_sum]

lemma Hom.Row.map {f : A ⟶ B} {i j a} (h : f.Row i j a) :
    (mapMap F f).Row i j (mapZ F a) :=
  ⟨by simp [h.eq], fun _ hk => by simp [h.off _ hk]⟩

lemma Hom.Spot.map {f : A ⟶ B} {i j a} (h : f.Spot i j a) :
    (mapMap F f).Spot i j (mapZ F a) :=
  ⟨h.toRow.map F, fun _ hk => by simp [h.off' _ hk]⟩

abbrev mapFunctor : Cell C ⥤ Cell D where
  obj A := A.map F
  map := mapMap F
  map_id := mapMap_id F
  map_comp := mapMap_comp F

@[simp] lemma mapFunctor_obj : (mapFunctor F).obj A = A.map F := rfl
@[simp] lemma mapFunctor_map (f : A ⟶ B) : (mapFunctor F).map f = mapMap F f := rfl

def mapIso (e : A ≅ B) : A.map F ≅ B.map F := (mapFunctor F).mapIso e

@[simp] lemma mapIso_hom (e : A ≅ B) : (mapIso F e).hom = mapMap F e.hom := rfl
@[simp] lemma mapIso_inv (e : A ≅ B) : (mapIso F e).inv = mapMap F e.inv := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (mapMap F f) :=
  (mapIso F (asIso f)).isIso_hom

section nat
variable (A) {F} {G H : C ⥤ D}

def mapTrans (τ : F ⟶ G) : A.map F ⟶ A.map G :=
  diag (Equiv.refl _) (fun i => of (τ.app (A.X i)))
    (fun _ => rfl) (fun i j => (naturality τ (A.d i j)).symm)

lemma mapTrans_spot (τ : F ⟶ G) (i) :
    (A.mapTrans τ).Spot i i (of (τ.app (A.X i))) := by
  unfold mapTrans
  exact diag_spot ..

lemma mapTrans_f (τ : F ⟶ G) (i j) :
    (A.mapTrans τ).f i j =
      comp (of (τ.app (A.X i))) (delta (A.map G).X i j) := rfl

@[simp] lemma mapTrans_id (F : C ⥤ D) : A.mapTrans (𝟙 F) = 𝟙 _ := by
  apply Cell.Hom.ext; rintro _ _
  simp [mapTrans_f]

@[simp] lemma mapTrans_comp (τ : F ⟶ G) (υ : G ⟶ H) :
    A.mapTrans (τ ≫ υ) = A.mapTrans τ ≫ A.mapTrans υ := by
  apply Cell.Hom.ext; rintro i _
  exact (mapTrans_spot A (τ ≫ υ) i).compare
    ((mapTrans_spot A τ i).comp (mapTrans_spot A υ i)) (by simp) _

lemma mapTrans_naturality {A : Cell C} (τ : F ⟶ G) (f : A ⟶ B) :
    mapMap F f ≫ B.mapTrans τ = A.mapTrans τ ≫ mapMap G f := by
  apply Cell.Hom.ext; rintro i j
  rw [(mapTrans_spot B τ j).pre, (mapTrans_spot A τ i).post]
  exact naturality _ _

def mapNatIso (e : F ≅ G) : A.map F ≅ A.map G where
  hom := A.mapTrans e.hom
  inv := A.mapTrans e.inv
  hom_inv_id := by rw [← mapTrans_comp, e.hom_inv_id, mapTrans_id]
  inv_hom_id := by rw [← mapTrans_comp, e.inv_hom_id, mapTrans_id]

instance (τ : F ⟶ G) [IsIso τ] : IsIso (A.mapTrans τ) :=
  (A.mapNatIso (asIso τ)).isIso_hom

end nat

/-! ## Comparison isomorphisms -/

def mapIdIso (A : Cell C) : A.map (𝟭 C) ≅ A :=
  sameIso _ (fun _ => rfl) (fun _ _ => id_mapZ _)

def mapCompIso (A : Cell C) (F : C ⥤ D) (G : D ⥤ E) :
    A.map (F ⋙ G) ≅ (A.map F).map G :=
  sameIso _ (fun _ => rfl) (fun _ _ => comp_mapZ _ _ _)

def mapShiftIso (A : Cell C) (F : C ⥤ D) (n : ℤ) :
    (A.shift n).map F ≅ (A.map F).shift n :=
  sameIso _ (fun _ => rfl) (fun _ _ => mapZ_zsmul _ _ _)

section
variable (A) (G : D ⥤ E) (n : ℤ)

@[simp] lemma mapIdIso_hom_f : (mapIdIso A).hom.f = delta A.X := rfl
lemma mapIdIso_hom_spot (i) :
    (mapIdIso A).hom.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapIdIso_inv_f : (mapIdIso A).inv.f = delta A.X := rfl
lemma mapIdIso_inv_spot (i) :
    (mapIdIso A).inv.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapCompIso_hom_f : (mapCompIso A F G).hom.f = delta ((A.map F).map G).X := rfl
lemma mapCompIso_hom_spot (i) :
    (mapCompIso A F G).hom.Spot i i (of (𝟙 (G.obj (F.obj (A.X i))))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapCompIso_inv_f : (mapCompIso A F G).inv.f = delta ((A.map F).map G).X := rfl
lemma mapCompIso_inv_spot (i) :
    (mapCompIso A F G).inv.Spot i i (of (𝟙 (G.obj (F.obj (A.X i))))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapShiftIso_hom_f : (mapShiftIso A F n).hom.f = delta (A.map F).X := rfl
lemma mapShiftIso_hom_spot (i) :
    (mapShiftIso A F n).hom.Spot i i (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapShiftIso_inv_f : (mapShiftIso A F n).inv.f = delta (A.map F).X := rfl
lemma mapShiftIso_inv_spot (i) :
    (mapShiftIso A F n).inv.Spot i i (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

variable {A}

lemma mapIdIso_naturality (f : A ⟶ B) :
    mapMap (𝟭 C) f ≫ B.mapIdIso.hom = A.mapIdIso.hom ≫ f := by
  apply Cell.Hom.ext; rintro _ _; simp [comp_f]

lemma mapCompIso_naturality (f : A ⟶ B) :
    mapMap (F ⋙ G) f ≫ (B.mapCompIso F G).hom =
      (A.mapCompIso F G).hom ≫ mapMap G (mapMap F f) := by
  apply Cell.Hom.ext; rintro _ _; simp [comp_f]

lemma mapShiftIso_naturality (f : A ⟶ B) :
    mapMap F (shiftMap f n) ≫ (B.mapShiftIso F n).hom =
      (A.mapShiftIso F n).hom ≫ shiftMap (mapMap F f) n := by
  apply Cell.Hom.ext; rintro _ _; simp [comp_f]

lemma mapShiftIso_trans {F F' : C ⥤ D} (τ : F ⟶ F') (A : Cell C) :
    (A.shift n).mapTrans τ ≫ (A.mapShiftIso F' n).hom =
      (A.mapShiftIso F n).hom ≫ shiftMap (A.mapTrans τ) n := by
  apply Cell.Hom.ext; rintro _ _; simp [comp_f, mapTrans_f]

lemma mapCompIso_whiskerRight {F F' : C ⥤ D} (τ : F ⟶ F') (A : Cell C) :
    A.mapTrans (Functor.whiskerRight τ G) ≫ (A.mapCompIso F' G).hom =
      (A.mapCompIso F G).hom ≫ mapMap G (A.mapTrans τ) := by
  apply Cell.Hom.ext; rintro i j
  rw [(mapCompIso_hom_spot A F' G j).pre, (mapCompIso_hom_spot A F G i).post]
  simp [mapTrans_f]

lemma mapCompIso_whiskerLeft {G G' : D ⥤ E} (τ : G ⟶ G') (A : Cell C) :
    A.mapTrans (Functor.whiskerLeft F τ) ≫ (A.mapCompIso F G').hom =
      (A.mapCompIso F G).hom ≫ (A.map F).mapTrans τ := by
  apply Cell.Hom.ext; rintro i j
  rw [(mapCompIso_hom_spot A F G' j).pre, (mapCompIso_hom_spot A F G i).post]
  simp [mapTrans_f]

end

def mapSingleIso (X : C) : (single X).map F ≅ single (F.obj X) :=
  sameIso _ (fun _ => rfl) (fun _ _ => mapZ_zero _)

@[simp] lemma mapSingleIso_hom_f (X : C) (i j : Unit) :
    (mapSingleIso F X).hom.f i j = of (𝟙 (F.obj X)) := by
  cases i; cases j
  exact delta_self ..

@[simp] lemma mapSingleIso_inv_f (X : C) (i j : Unit) :
    (mapSingleIso F X).inv.f i j = of (𝟙 (F.obj X)) := by
  cases i; cases j
  exact delta_self ..

lemma mapSingleIso_naturalityZ {X Y : C} (f : (FreeAbelianGroup (X ⟶ Y))) :
    mapMap F (singleZ f) ≫ (mapSingleIso F Y).hom =
      (mapSingleIso F X).hom ≫ singleZ (mapZ F f) := by
  apply Cell.Hom.ext; rintro _ _; simp [comp_f]

lemma mapSingleIso_naturality {X Y : C} (f : X ⟶ Y) :
    mapMap F (singleMap f) ≫ (mapSingleIso F Y).hom =
      (mapSingleIso F X).hom ≫ singleMap (F.map f) := by
  simpa using mapSingleIso_naturalityZ F (of f)

lemma mapSingleIso_trans {F G : C ⥤ D} (τ : F ⟶ G) (X : C) :
    (single X).mapTrans τ ≫ (mapSingleIso G X).hom =
      (mapSingleIso F X).hom ≫ singleMap (τ.app X) := by
  apply Cell.Hom.ext; rintro ⟨⟩ ⟨⟩; simp [comp_f, mapTrans_f]

open Sum (inl inr)

section cone
variable (f : A ⟶ B)

def mapConeIso : (cone f).map F ≅ cone (mapMap F f) where
  hom :=
    { f := Sum.rec (fun i => Sum.rec (delta (A.map F).X i) (fun _ => 0))
        (fun i => Sum.rec (fun _ => 0) (delta (B.map F).X i))
      f_deg := by
        rintro (i|i) (j|j) h <;> simp at h ⊢ <;> simp [ne_of_apply_ne _ h]
      comm := by
        rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type] }
  inv :=
    { f := Sum.rec (fun i => Sum.rec (delta (A.map F).X i) (fun _ => 0))
        (fun i => Sum.rec (fun _ => 0) (delta (B.map F).X i))
      f_deg := by
        rintro (i|i) (j|j) h <;> simp at h ⊢ <;> simp [ne_of_apply_ne _ h]
      comm := by
        rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type] }
  hom_inv_id := by
    apply Cell.Hom.ext; rintro (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type] <;>
      obtain rfl | ne := eq_or_ne i j <;> simp_all
  inv_hom_id := by
    apply Cell.Hom.ext; rintro (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type] <;> obtain rfl | ne := eq_or_ne i j <;> simp_all

@[simp] lemma mapConeIso_hom_f_inl_inl (i j) :
    (mapConeIso F f).hom.f ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = delta (A.map F).X i j := rfl
@[simp] lemma mapConeIso_hom_f_inl_inr (i j) :
    (mapConeIso F f).hom.f ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = 0 := rfl

@[simp] lemma mapConeIso_hom_f_inr_inl (i j) :
    (mapConeIso F f).hom.f ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = 0 := rfl
@[simp] lemma mapConeIso_hom_f_inr_inr (i j) :
    (mapConeIso F f).hom.f ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = delta (B.map F).X i j := rfl

@[simp] lemma mapConeIso_inv_f_inl_inl (i j) :
    (mapConeIso F f).inv.f ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = delta (A.map F).X i j := rfl
@[simp] lemma mapConeIso_inv_f_inl_inr (i j) :
    (mapConeIso F f).inv.f ((@Sum.inl (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = 0 := rfl

@[simp] lemma mapConeIso_inv_f_inr_inl (i j) :
    (mapConeIso F f).inv.f ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inl (no_index _) (no_index _)) j) = 0 := rfl
@[simp] lemma mapConeIso_inv_f_inr_inr (i j) :
    (mapConeIso F f).inv.f ((@Sum.inr (no_index _) (no_index _)) i) ((@Sum.inr (no_index _) (no_index _)) j) = delta (B.map F).X i j := rfl

lemma mapConeIso_hom_spot_inl (i) :
    (mapConeIso F f).hom.Spot (inl i) (inl i) (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

lemma mapConeIso_hom_spot_inr (i) :
    (mapConeIso F f).hom.Spot (inr i) (inr i) (of (𝟙 (F.obj (B.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

lemma mapConeIso_inv_spot_inl (i) :
    (mapConeIso F f).inv.Spot (inl i) (inl i) (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

lemma mapConeIso_inv_spot_inr (i) :
    (mapConeIso F f).inv.Spot (inr i) (inr i) (of (𝟙 (F.obj (B.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

lemma map_inCone :
    mapMap F (inCone f) ≫ (mapConeIso F f).hom = inCone _ := by
  apply Cell.Hom.ext; rintro i (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

lemma map_πCone :
    mapMap F (πCone f) ≫ (A.mapShiftIso F 1).hom =
      (mapConeIso F f).hom ≫ πCone _ := by
  apply Cell.Hom.ext; rintro (i|i) j <;> simp [comp_f, Fintype.sum_sum_type]

lemma mapConeIso_naturality {A' B' : Cell C}
    (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (h) :
    mapMap F (coneMap f f' a b h) ≫ (mapConeIso F f').hom =
      (mapConeIso F f).hom ≫ coneMap _ _ (mapMap F a) (mapMap F b)
        (by rw [← mapMap_comp, h, mapMap_comp]) := by
  apply Cell.Hom.ext; rintro (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type] <;> obtain rfl | ne := eq_or_ne i j <;> simp_all

lemma Hom.Spot.coneMap_inl {A' B' : Cell C} {a : A ⟶ A'}
    (f' : A' ⟶ B') (b : B ⟶ B') (w) {i j x} (h : a.Spot i j x) :
    (Cell.coneMap f f' a b w).Spot (inl i) (inl j) x :=
  ⟨⟨h.eq, by rintro (_|_) <;> simp; exact h.off _⟩,
    by rintro (_|_) <;> simp; exact h.off' _⟩

lemma Hom.Spot.coneMap_inr {A' B' : Cell C} {b : B ⟶ B'}
    (f' : A' ⟶ B') (a : A ⟶ A') (w) {i j x} (h : b.Spot i j x) :
    (Cell.coneMap f f' a b w).Spot (inr i) (inr j) x :=
  ⟨⟨h.eq, by rintro (_|_) <;> simp; exact h.off _⟩,
    by rintro (_|_) <;> simp; exact h.off' _⟩

lemma mapConeIso_trans {F G : C ⥤ D} (τ : F ⟶ G) :
    (cone f).mapTrans τ ≫ (mapConeIso G f).hom =
      (mapConeIso F f).hom ≫ coneMap _ _ (A.mapTrans τ) (B.mapTrans τ)
        (mapTrans_naturality τ f).symm := by
  apply Cell.Hom.ext; rintro (i | i) _
  · exact (((cone f).mapTrans_spot τ (inl i)).comp (mapConeIso_hom_spot_inl G f i)).compare
      ((mapConeIso_hom_spot_inl F f i).comp
        (Hom.Spot.coneMap_inl _ _ _ (mapTrans_naturality τ f).symm (A.mapTrans_spot τ i)))
      (by simp) _
  · exact (((cone f).mapTrans_spot τ (inr i)).comp (mapConeIso_hom_spot_inr G f i)).compare
      ((mapConeIso_hom_spot_inr F f i).comp
        (Hom.Spot.coneMap_inr _ _ _ (mapTrans_naturality τ f).symm (B.mapTrans_spot τ i)))
      (by simp) _

end cone

section pair
variable {X Y X' Y' : C} (f : Y ⟶ X)

/-- Comparison for the cell of a pair. -/
def mapPairIso : (pair f).map F ≅ pair (F.map f) :=
  mapConeIso F _ ≪≫ coneIso _ _ (mapSingleIso F Y) (mapSingleIso F X)
    (mapSingleIso_naturality F f).symm

lemma mapPairIso_hom :
    (mapPairIso F f).hom =
      (mapConeIso F _).hom ≫ coneMap _ _ (mapSingleIso F Y).hom (mapSingleIso F X).hom
        (mapSingleIso_naturality F f).symm := rfl

lemma mapPairIso_naturality (f' : Y' ⟶ X') (a : Y ⟶ Y') (b : X ⟶ X') (h) :
    mapMap F (pairMap f f' a b h) ≫ (mapPairIso F f').hom =
      (mapPairIso F f).hom ≫ pairMap _ _ (F.map a) (F.map b)
        (by rw [← F.map_comp, h, F.map_comp]) := by
  rw [mapPairIso_hom, mapPairIso_hom, Category.assoc]
  unfold pairMap
  rw [← Category.assoc, mapConeIso_naturality, Category.assoc, coneMap_comp, coneMap_comp]
  simp only [mapSingleIso_naturality]

lemma mapPairIso_trans {F G : C ⥤ D} (τ : F ⟶ G) :
    (pair f).mapTrans τ ≫ (mapPairIso G f).hom =
      (mapPairIso F f).hom ≫ pairMap _ _ (τ.app Y) (τ.app X) (τ.naturality f).symm := by
  rw [mapPairIso_hom, mapPairIso_hom, Category.assoc]
  unfold pairMap
  rw [← Category.assoc, mapConeIso_trans, Category.assoc, coneMap_comp, coneMap_comp]
  simp only [mapSingleIso_trans]

end pair

end Cell
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat
section

/-!
# Naturality of cell cochains, and scalars

* `A.cohNat (α : NatX P Q)` the induced map `A.coh (Cx.Hom P A).coh Q`.
  `A.cohTrans` categorical spelling (same universe).
* `A.cohMapIso F Q : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q)`.
* `A.cohAlong F (α : NatX P (F.op ⋙ Q))` the map
  `A.coh P ⟶ₖ (A.map F).coh Q`.
* Scalar action instance `[ScalarF R P] → (A.coh P).Scalar R`.
-/

section
noncomputable section
open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence
open Cx (NatX ScalarF)

@[local simp] alias projb592p0 := Cell.functor_comp_obj

universe v u v' u' v'' u'' w z t
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]
variable {P : Cᵒᵖ ⥤ Cx.{w}} {Q : Cᵒᵖ ⥤ Cx.{z}} {n : ℤ}

lemma Cell.functor_op_obj_op (F : C ⥤ D) (X : C) :
    F.op.obj (op X) = op (F.obj X) := rfl

@[local simp] alias projb592p1 := Cell.functor_op_obj_op

/-- Like `ScalarF.comp`, avoiding instance wrappers.
To use effectively:
```
tag [local simp] Cell.functor_comp_obj
tag [local instance] ScalarF.comp'
```
-/
abbrev Cx.ScalarF.comp' (R : Type*) [Ring R] (F : D ⥤ C) (P : C ⥤ Cx) [ScalarF R P] :
    ScalarF R (F ⋙ P) where
  scalar i := (inferInstance : (P.obj (F.obj i)).Scalar R)
  linear f := ScalarF.linear (F.map f)

local instance fieldb592p2 : OAI.projectionType (@ScalarF.comp') := @ScalarF.comp'

-- The syntactic shape of (P.obj _) changes after simp.

namespace ZArrow
variable {X Y : C}

@[simp] lemma act_of' (P : Cᵒᵖ ⥤ Cx) (f : X ⟶ Y) :
    (@DFunLike.coe (no_index _) _ _ _) (act P) (FreeAbelianGroup.of f) = P.map f.op := act_of P f

@[simp] lemma act_comp' (P : Cᵒᵖ ⥤ Cx) {Z : C} (f : (FreeAbelianGroup (X ⟶ Y))) (g : (FreeAbelianGroup (Y ⟶ Z))) :
    (@DFunLike.coe (no_index _) _ _ _) (act P) (comp f g) = act P g ≫ act P f := act_comp P f g

lemma act_nat_apply (α : NatX P Q) (f : (FreeAbelianGroup (X ⟶ Y))) (x : (P.obj (op Y)).E n) :
    (act Q f).f n ((α.app _).f n x) = (α.app _).f n ((act P f).f n x) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*, α.naturality_apply]

lemma act_nat (α : NatX P Q) (f : (FreeAbelianGroup (X ⟶ Y))) :
    (act Q f).comp (α.app _) = (α.app _).comp (act P f) := by
  apply Cx.Hom.ext; intro _ _
  exact act_nat_apply ..

lemma act_mapZ (Q : Dᵒᵖ ⥤ Cx.{z}) (F : C ⥤ D) (f : (FreeAbelianGroup (X ⟶ Y))) :
    (@DFunLike.coe (no_index _) _ _ _) (act Q) (mapZ F f) = act (F.op ⋙ Q) f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma act_linear (P : Cᵒᵖ ⥤ Cx.{w}) (R : Type*) [Ring R] [ScalarF R P] (f : (FreeAbelianGroup (X ⟶ Y))) :
    (act P f).Linear R := by
  induction f using FreeAbelianGroup.induction_on
  · rw [map_zero]; exact Cx.Hom.linear_zero
  · rw [act_of]; exact Cx.linear_map P _
  · rw [map_neg]; exact Cx.Hom.Linear.neg ‹_›
  · rw [map_add]; exact Cx.Hom.Linear.add ‹_› ‹_›

end ZArrow

namespace Cell
open ZArrow
variable (A : Cell C) {B : Cell C}

/-- Applying a natural transformation to cell cochains. -/
def cohNat (α : NatX P Q) : (Cx.Hom (A.coh P) (A.coh Q)) where
  f n :=
    { toFun x :=
        ⟨fun i q => (α.app _).f q (x.val i q),
          fun i q h => by simp [x.supp i q h]⟩
      map_zero' := by apply Cochain.ext; intro _ _; simp
      map_add' := by intros; apply Cochain.ext; intro _ _; simp; rfl }
  comm {i j} h x := by
    apply Cochain.ext; intro k q
    change (((A.coh Q).d h) (⟨fun i q => (α.app _).f q (x.val i q), fun i q h => by simp [x.supp i q h]⟩ : (A.coh Q).E i)).val k q =
      (α.app _).f q ((((A.coh P).d h) x).val k q)
    erw [val_d, val_d]
    simp [act_nat_apply]

@[simp] lemma val_cohNat (α : NatX P Q) (x : (A.coh P).E n) (i q) :
    ((A.cohNat α).f n x).val i q = (α.app _).f q (x.val i q) := rfl

@[simp] lemma cohNat_id (P : Cᵒᵖ ⥤ Cx) :
    A.cohNat (.id P) = Cx.Hom.id _ := rfl

@[simp] lemma cohNat_comp {R : Cᵒᵖ ⥤ Cx} (β : NatX Q R) (α : NatX P Q) :
    A.cohNat (β.comp α) = (A.cohNat β).comp (A.cohNat α) := rfl

@[simp] lemma cohNat_zero : A.cohNat (0 : NatX P Q) = 0 := rfl
@[simp] lemma cohNat_add (α β : NatX P Q) : A.cohNat (α + β) = A.cohNat α + A.cohNat β := rfl
@[simp] lemma cohNat_sub (α β : NatX P Q) : A.cohNat (α - β) = A.cohNat α - A.cohNat β := rfl
@[simp] lemma cohNat_neg (α : NatX P Q) : A.cohNat (-α) = -A.cohNat α := rfl
@[simp] lemma cohNat_nsmul (k : ℕ) (α : NatX P Q) :
    A.cohNat (k • α) = k • A.cohNat α := rfl
@[simp] lemma cohNat_zsmul (k : ℤ) (α : NatX P Q) :
    A.cohNat (k • α) = k • A.cohNat α := rfl

lemma cohNat_naturality {A : Cell C} (α : NatX P Q) (f : A ⟶ B) :
    (pull Q f).comp (B.cohNat α) = (A.cohNat α).comp (pull P f) := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [val_pull, act_nat_apply]

lemma cohNat_congr {α β : NatX P Q} (h : ∀ i, α.app (op (A.X i)) = β.app (op (A.X i))) :
    A.cohNat α = A.cohNat β := by apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [h]

section
variable {Q R : Cᵒᵖ ⥤ Cx.{w}}

/-- Categorical version of `cohNat`. -/
def cohTrans (τ : P ⟶ Q) : A.coh P ⟶ A.coh Q := A.cohNat (.ofNatTrans τ)

@[simp] lemma cohTrans_toNatTrans (α : NatX P Q) :
    A.cohTrans α.toNatTrans = A.cohNat α := rfl

@[simp] lemma cohNat_ofNatTrans (τ : P ⟶ Q) :
    A.cohNat (.ofNatTrans τ) = A.cohTrans τ := rfl

@[simp] lemma val_cohTrans (τ : P ⟶ Q) (x : (A.coh P).E n) (i q) :
    ((A.cohTrans τ).f n x).val i q = (τ.app _).f q (x.val i q) := rfl

@[simp] lemma cohTrans_id : A.cohTrans (𝟙 P) = 𝟙 _ := rfl
@[simp] lemma cohTrans_comp (τ : P ⟶ Q) (υ : Q ⟶ R) :
    A.cohTrans (τ ≫ υ) = A.cohTrans τ ≫ A.cohTrans υ := rfl

lemma cohTrans_naturality {A : Cell C} (τ : P ⟶ Q) (f : A ⟶ B) :
    pull P f ≫ A.cohTrans τ = B.cohTrans τ ≫ pull Q f :=
  (cohNat_naturality (.ofNatTrans τ) f).symm

abbrev cohTransFunctor : (Cᵒᵖ ⥤ Cx.{w}) ⥤ Cx where
  obj := A.coh
  map := A.cohTrans
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma cohTransFunctor_obj : A.cohTransFunctor.obj P = A.coh P := rfl
@[simp] lemma cohTransFunctor_map (τ : P ⟶ Q) :
    A.cohTransFunctor.map τ = A.cohTrans τ := rfl

instance (τ : P ⟶ Q) [IsIso τ] : IsIso (A.cohTrans τ) :=
  Functor.map_isIso A.cohTransFunctor τ

def cohNatIso (e : P ≅ Q) : A.coh P ≅ A.coh Q := A.cohTransFunctor.mapIso e

@[simp] lemma cohNatIso_hom (e : P ≅ Q) : (A.cohNatIso e).hom = A.cohTrans e.hom := rfl
@[simp] lemma cohNatIso_inv (e : P ≅ Q) : (A.cohNatIso e).inv = A.cohTrans e.inv := rfl

end

/-! ## Comparing cochains on mapped cells -/

variable (F : C ⥤ D)

section
variable (Q : Dᵒᵖ ⥤ Cx.{z})

/-- Cochains on a mapped cell; identity on all entries. -/
def cohMapIso : (A.map F).coh Q ≅ A.coh (F.op ⋙ Q) where
  hom :=
    { f _ := ⟨⟨fun x => ⟨x.val, x.supp⟩, rfl⟩, fun _ _ => rfl⟩
      comm := by
        intro a b h z
        apply Cochain.ext; intro i q
        change (((A.coh (F.op ⋙ Q)).d h) (⟨z.val, z.supp⟩ : (A.coh (F.op ⋙ Q)).E a)).val i q =
          ((((A.map F).coh Q).d h) z).val i q
        erw [val_d, val_d]
        simp [act_mapZ] }
  inv :=
    { f _ := ⟨⟨fun x => ⟨x.val, x.supp⟩, rfl⟩, fun _ _ => rfl⟩
      comm := by
        intro a b h z
        apply Cochain.ext; intro i q
        change ((((A.map F).coh Q).d h) (⟨z.val, z.supp⟩ : ((A.map F).coh Q).E a)).val i q =
          (((A.coh (F.op ⋙ Q)).d h) z).val i q
        erw [val_d, val_d]
        simp [act_mapZ] }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma val_cohMapIso_hom (x : ((A.map F).coh Q).E n) (i q) :
    ((A.cohMapIso F Q).hom.f n x).val i q = x.val i q := rfl
@[simp] lemma val_cohMapIso_inv (x : (A.coh (F.op ⋙ Q)).E n) (i q) :
    ((A.cohMapIso F Q).inv.f n x).val i q = x.val i q := rfl

variable {A}

lemma cohMapIso_naturality (f : A ⟶ B) :
    pull Q (mapMap F f) ≫ (A.cohMapIso F Q).hom =
      (B.cohMapIso F Q).hom ≫ pull (F.op ⋙ Q) f := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [val_pull, act_mapZ]

lemma cohMapIso_nat {R : Dᵒᵖ ⥤ Cx} (α : NatX Q R) :
    (A.cohMapIso F R).hom.comp ((A.map F).cohNat α) =
      (A.cohNat (α.whisker F.op)).comp (A.cohMapIso F Q).hom := rfl

variable {F} {G : C ⥤ D}

@[simp] lemma val_pull_mapTrans (τ : F ⟶ G)
    (x : ((A.map G).coh Q).E n) (i q) :
    ((pull Q (A.mapTrans τ)).f n x).val i q =
      (Q.map (τ.app (A.X i)).op).f q (x.val i q) := by
  rw [(A.mapTrans_spot τ i).toRow.val_pull, act_of]

lemma cohMapIso_trans (τ : F ⟶ G) :
    pull Q (A.mapTrans τ) ≫ (A.cohMapIso F Q).hom =
      (A.cohMapIso G Q).hom ≫ A.cohTrans (Functor.whiskerRight (NatTrans.op τ) Q) := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp

end

section
variable {A} (G : D ⥤ E) (R : Eᵒᵖ ⥤ Cx.{z})
@[local simp] alias projb592p3 := Cell.functor_id_obj
variable (P)

@[simp] lemma val_pull_mapIdIso_hom
    (x : (A.coh P).E n) (i q) :
    ((pull P (A.mapIdIso).hom).f n x).val i q = x.val i q := by
  simp [val_pull]

@[simp] lemma val_pull_mapIdIso_inv
    (x : ((A.map (𝟭 C)).coh P).E n) (i q) :
    ((pull P (A.mapIdIso).inv).f n x).val i q = x.val i q := by
  simp [val_pull]

@[simp] lemma val_pull_mapCompIso_hom
    (x : (((A.map F).map G).coh R).E n) (i q) :
    ((pull R (A.mapCompIso F G).hom).f n x).val i q = x.val i q := by
  rw [(A.mapCompIso_hom_spot F G i).toRow.val_pull]
  simp

@[simp] lemma val_pull_mapCompIso_inv
    (x : ((A.map (F ⋙ G)).coh R).E n) (i q) :
    ((pull R (A.mapCompIso F G).inv).f n x).val i q = x.val i q := by
  rw [(A.mapCompIso_inv_spot F G i).toRow.val_pull]
  simp

end

section
variable {Q : Dᵒᵖ ⥤ Cx.{z}}

/-- Cochains comparison along a functor, e.g. base change. -/
def cohAlong (α : NatX P (F.op ⋙ Q)) : (Cx.Hom (A.coh P) ((A.map F).coh Q)) :=
  (A.cohMapIso F Q).inv.comp (A.cohNat α)

variable (α : NatX P (F.op ⋙ Q))

@[simp] lemma val_cohAlong (x : (A.coh P).E n) (i q) :
    ((A.cohAlong F α).f n x).val i q =
      (α.app (op (A.X i))).f q (x.val i q) := rfl

lemma cohAlong_eq :
    A.cohAlong F α = (A.cohMapIso F Q).inv.comp (A.cohNat α) := rfl

lemma cohMapIso_cohAlong :
    (A.cohMapIso F Q).hom.comp (A.cohAlong F α) = A.cohNat α := rfl

lemma cohAlong_naturality {A : Cell C} (f : A ⟶ B) :
    (pull Q (mapMap F f)).comp (B.cohAlong F α) = (A.cohAlong F α).comp (pull P f) := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [val_pull, act_mapZ, act_nat_apply]

lemma cohAlong_pre {P' : Cᵒᵖ ⥤ Cx} (g : NatX P' P) :
    (A.cohAlong F α).comp (A.cohNat g) = A.cohAlong F (α.comp g) := rfl

lemma cohAlong_post {Q' : Dᵒᵖ ⥤ Cx} (g : NatX Q Q') :
    ((A.map F).cohNat g).comp (A.cohAlong F α) =
      A.cohAlong F ((g.whisker F.op).comp α) := rfl

lemma cohAlong_trans {F' : C ⥤ D} (τ : F' ⟶ F)
    (α' : NatX P (F'.op ⋙ Q))
    (h : ∀ X, (Q.map (τ.app X).op).comp (α.app (op X)) = α'.app (op X)) :
    (pull Q (A.mapTrans τ)).comp (A.cohAlong F α) = A.cohAlong F' α' := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [← h]

lemma cohAlong_comp {R : Eᵒᵖ ⥤ Cx.{t}}
    (G : D ⥤ E) (β : NatX Q (G.op ⋙ R))
    (γ : NatX P ((F ⋙ G).op ⋙ R))
    (h : ∀ X, (β.app (op (F.obj X))).comp (α.app (op X)) = γ.app (op X)) :
    (pull R (A.mapCompIso F G).hom).comp
        (((A.map F).cohAlong G β).comp (A.cohAlong F α)) =
      A.cohAlong (F ⋙ G) γ := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [← h]

lemma cohAlong_comp_trans {R : Eᵒᵖ ⥤ Cx.{t}}
    (G : D ⥤ E) (β : NatX Q (G.op ⋙ R))
    (H : C ⥤ E) (γ : NatX P (H.op ⋙ R)) (τ : H ⟶ F ⋙ G)
    (h : ∀ X, (R.map (τ.app X).op).comp
      ((β.app (op (F.obj X))).comp (α.app (op X))) = γ.app (op X)) :
    (pull R (A.mapTrans τ ≫ (A.mapCompIso F G).hom)).comp
        (((A.map F).cohAlong G β).comp (A.cohAlong F α)) =
      A.cohAlong H γ := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [← h]

end

lemma cohAlong_id (α : NatX P ((𝟭 C).op ⋙ Q)) (β : NatX P Q)
    (h : ∀ X, α.app (op X) = β.app (op X)) :
    (pull Q A.mapIdIso.inv).comp (A.cohAlong (𝟭 C) α) = A.cohNat β := by
  apply Cx.Hom.ext; intro _ _; apply Cochain.ext; intro _ _; simp [h]

/-! ## Scalars -/

variable {A} {R S : Type*} [Ring R] [Ring S] [ScalarF R P]

section
local instance : SMul R ((A.coh P).E n) := ⟨fun r x =>
  ⟨fun i q => r • x.val i q, fun i q h => by simp [x.supp i q h]⟩⟩

private lemma vsmul (r : R) (x : (A.coh P).E n) (i q) :
    (r • x).val i q = r • x.val i q := rfl

instance scalar : (A.coh P).Scalar R where
  inst n := {
    one_smul := by intros; apply Cochain.ext; intro _ _; simp [vsmul]
    mul_smul := by intros; apply Cochain.ext; intro _ _; simp [vsmul, mul_smul]
    smul_add := by intros; apply Cochain.ext; intro _ _; simp [vsmul, smul_add]
    smul_zero := by intros; apply Cochain.ext; intro _ _; simp [vsmul]
    , add_smul := by intros; apply Cochain.ext; intro _ _; simp [vsmul, add_smul]
    zero_smul := by intros; apply Cochain.ext; intro _ _; simp [vsmul] }
  d_smul _ r x := by
    apply Cochain.ext; intro _ _
    simp [vsmul, val_d, (act_linear P R _).map_smul,
      smul_add, Finset.smul_sum, smul_comm _ r]

end

@[simp] lemma val_smul (r : R) (x : (A.coh P).E n) (i q) :
    (r • x).val i q = r • x.val i q := rfl

instance [ScalarF S P] [∀ X n, SMulCommClass R S ((P.obj X).E n)] :
    SMulCommClass R S ((A.coh P).E n) :=
  ⟨fun r s _ => by apply Cochain.ext; intro _ _; simp [smul_comm r s]⟩

instance [ScalarF S P] [SMul R S] [∀ X n, IsScalarTower R S ((P.obj X).E n)] :
    IsScalarTower R S ((A.coh P).E n) :=
  ⟨fun r s _ => by apply Cochain.ext; intro _ _; simp [smul_assoc]⟩

section
variable (P) (R)
/-- Linear over presheaf scalars. -/
lemma pull_linear (f : A ⟶ B) : (pull P f).Linear R := by
  intro n r x; apply Cochain.ext; intro _ _
  simp [val_pull, (act_linear P R _).map_smul, Finset.smul_sum]
end

lemma cohNat_semilinear [ScalarF S Q] {σ : R →+* S} {α : NatX P Q} (h : α.Semilinear σ) :
    (A.cohNat α).Semilinear σ := by
  intro n r x; apply Cochain.ext; intro _ _; simp [(h _).map_smul]

lemma cohNat_linear [ScalarF R Q] {α : NatX P Q} (h : α.Linear R) :
    (A.cohNat α).Linear R :=
  cohNat_semilinear (σ := RingHom.id R) h

variable (A)

lemma cohMapIso_linear (Q : Dᵒᵖ ⥤ Cx) (S : Type*) [Ring S] [ScalarF S Q] :
    (A.cohMapIso F Q).hom.Linear S := by intro n s x; apply Cochain.ext; intro _ _; simp

lemma cohMapIso_inv_linear (Q : Dᵒᵖ ⥤ Cx) (S : Type*) [Ring S] [ScalarF S Q] :
    (A.cohMapIso F Q).inv.Linear S := by intro n s x; apply Cochain.ext; intro _ _; simp

lemma cohAlong_semilinear {Q : Dᵒᵖ ⥤ Cx} [ScalarF S Q] {σ : R →+* S}
    {α : NatX P (F.op ⋙ Q)} (h : α.Semilinear σ) :
    (A.cohAlong F α).Semilinear σ :=
  (A.cohMapIso_inv_linear F Q S).semi.comp (cohNat_semilinear h)

lemma cohAlong_linear {Q : Dᵒᵖ ⥤ Cx} [ScalarF R Q]
    {α : NatX P (F.op ⋙ Q)} (h : α.Linear R) :
    (A.cohAlong F α).Linear R :=
  A.cohAlong_semilinear F (σ := RingHom.id R) h

/-- If using scalar actions with `cohFunctor`, consider
`tag [local implicit_reducible] Cell.cohFunctor`. -/
instance : ScalarF R (cohFunctor P) where
  scalar A := scalar (A := A.unop) (P := P)
  linear f := pull_linear P R f.unop

end Cell

namespace Cx.NatX

/-- Lift to cell cochains as natural transformation. -/
def cell (α : NatX P Q) : NatX (Cell.cohFunctor P) (Cell.cohFunctor Q) where
  app A := A.unop.cohNat α
  naturality f := Cell.cohNat_naturality α f.unop

lemma cell_app (α : NatX P Q) (A : (Cell C)ᵒᵖ) :
    α.cell.app A = A.unop.cohNat α := rfl

@[simp] lemma cell_id : (id P).cell = id _ := rfl
@[simp] lemma cell_comp {R : Cᵒᵖ ⥤ Cx} (β : NatX Q R) (α : NatX P Q) :
    (β.comp α).cell = β.cell.comp α.cell := rfl

variable {R S : Type*} [Ring R] [Ring S] [ScalarF R P] {α : NatX P Q}

lemma Linear.cell [ScalarF R Q] (h : α.Linear R) : α.cell.Linear R :=
  fun _ => Cell.cohNat_linear h

lemma Semilinear.cell [ScalarF S Q] {σ : R →+* S} (h : α.Semilinear σ) :
    α.cell.Semilinear σ :=
  fun _ => Cell.cohNat_semilinear h

end Cx.NatX
end OAI.NumberTheory.Transcendence

end
end
end
