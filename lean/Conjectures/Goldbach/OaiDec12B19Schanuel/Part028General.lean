import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part019Defs
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part045Exact
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part008Regular
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part010Basic
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part011Regular
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part049Rational
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.Lemmas

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Groups.Tangent.Defs
section

/-!
# Zariski tangent spaces over ℂ and differentiation

On a preaffine space `X`, `ZTangent x` is the complex vector space of derivations
at a point on the coordinate ring. The ordinary calculus rules are provided
on *unbundled* regular functions (`D.eval f`, by convention zero if not regular).

For a regular map we provide the linear map on tangent spaces `dmap`, and a
version `dmapTo` with codomain transported to a specified target point.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Module

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]

/-- Zariski tangent space, inside the dual to the coordinate ring. -/
def zsTan (x : X) : Submodule ℂ (Dual ℂ (coords X)) := {
  carrier := {D | ∀ f g, D (f * g) = D f * g.val x + f.val x * D g}
  zero_mem' _ _ := by simp
  , add_mem' {_ _} h₁ h₂ f g := by
    simp only [LinearMap.add_apply, h₁ f g, h₂ f g, add_mul, mul_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' a _ h f g := by
    rw [LinearMap.smul_apply, h, smul_add,
      ← smul_mul_assoc, ← mul_smul_comm]
    rfl }

/-- The Zariski tangent space (derivations to scalars). -/
def ZTangent (x : X) : Type := zsTan x

namespace ZTangent

variable {x : X}

instance : AddCommGroup (ZTangent x) := inferInstanceAs (AddCommGroup (zsTan x))
instance : Module ℂ (ZTangent x) := inferInstanceAs (Module ℂ (zsTan x))

/-- Constructor from a functional. -/
def mk (d : Dual ℂ (coords X)) (h : ∀ f g, d (f * g) = d f * g.val x + f.val x * d g) :
    ZTangent x := ⟨d, h⟩

/-- As a functional on the coordinates. -/
def toDual : ZTangent x →ₗ[ℂ] Dual ℂ (coords X) := (zsTan x).subtype

theorem toDual_injective : Function.Injective (toDual (x := x)) :=
  (zsTan x).subtype_injective

open Classical in
/-- Differentiation of a regular function in the given tangent direction; junk on
non-regular functions. -/
def eval (D : ZTangent x) (f : X → ℂ) : ℂ :=
  if h : f ∈ coords X then toDual D ⟨f, h⟩ else 0

theorem eval_eq (D : ZTangent x) {f : X → ℂ} (h : f ∈ coords X) :
    D.eval f = toDual D ⟨f, h⟩ :=
  dite_eq_left h

theorem eval_of_notMem (D : ZTangent x) {f : X → ℂ} (h : f ∉ coords X) :
    D.eval f = 0 :=
  dite_eq_right h

theorem toDual_apply (D : ZTangent x) (f : coords X) :
    toDual D f = D.eval f.val := (D.eval_eq f.prop).symm

theorem eval_mk (d : Dual ℂ (coords X)) (h) {f : X → ℂ} (hf : f ∈ coords X) :
    (mk (x := x) d h).eval f = d ⟨f, hf⟩ :=
  eval_eq _ hf

def evalLinear (f : X → ℂ) : Dual ℂ (ZTangent x) where
  toFun D := D.eval f
  map_add' := by by_cases h : f ∈ coords X <;> simp [eval, h]
  map_smul' := by simp [eval]

theorem evalLinear_apply (f : X → ℂ) (D : ZTangent x) :
    evalLinear f D = D.eval f := rfl

@[simp]
theorem zero_eval (f : X → ℂ) : (0 : ZTangent x).eval f = 0 := map_zero (evalLinear f (x := x))

@[simp]
theorem add_eval (D D' : ZTangent x) (f : X → ℂ) : (D + D').eval f = D.eval f + D'.eval f :=
  map_add (evalLinear f) _ _

@[simp]
theorem neg_eval (D : ZTangent x) (f : X → ℂ) : (-D).eval f = - D.eval f :=
  map_neg (evalLinear f) _

@[simp]
theorem sub_eval (D D' : ZTangent x) (f : X → ℂ) : (D - D').eval f = D.eval f - D'.eval f :=
  map_sub (evalLinear f) _ _

@[simp]
theorem smul_eval (a : ℂ) (D : ZTangent x) (f : X → ℂ) : (a • D).eval f = a * D.eval f :=
  map_smul (evalLinear f) _ _

theorem sum_eval {ι : Type*} (s : Finset ι) (d : ι → ZTangent x) (f : X → ℂ) :
    (∑ i ∈ s, d i).eval f = ∑ i ∈ s, (d i).eval f :=
  map_sum (evalLinear f) _ _

theorem toDual_mul (D : ZTangent x) (f g : coords X) :
    toDual D (f * g) = toDual D f * g.val x + f.val x * toDual D g :=
  D.2 f g

theorem toDual_one (D : ZTangent x) : toDual D 1 = 0 := by
  simpa only [one_mul, OneMemClass.coe_one, Pi.one_apply, mul_one, left_eq_add] using
    toDual_mul D 1 1

theorem toDual_algebraMap (D : ZTangent x) (a : ℂ) :
    toDual D (algebraMap ℂ (coords X) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, toDual_one, smul_zero]

@[simp]
theorem eval_const (D : ZTangent x) (a : ℂ) : D.eval (fun _ => a) = 0 := by
  have h := toDual_algebraMap D a
  rw [toDual_apply] at h
  exact h

theorem ext {D D' : ZTangent x} (h : ∀ f, Regular f → D.eval f = D'.eval f) : D = D' := by
  apply toDual_injective
  exact LinearMap.ext fun f => by
    rw [toDual_apply, toDual_apply]
    exact h _ (regular_iff.mpr f.prop)

variable (D : ZTangent x) {f g : X → ℂ}

theorem eval_congr (h : ∀ y, f y = g y) : D.eval f = D.eval g :=
  congrArg _ (funext h)

theorem eval_add (hf : Regular f) (hg : Regular g) :
    D.eval (fun y => f y + g y) = D.eval f + D.eval g := by
  have h := map_add (toDual D) hf.coord hg.coord
  simp only [toDual_apply] at h
  exact h

theorem eval_sub (hf : Regular f) (hg : Regular g) :
    D.eval (fun y => f y - g y) = D.eval f - D.eval g := by
  have h := map_sub (toDual D) hf.coord hg.coord
  simp only [toDual_apply] at h
  exact h

theorem eval_mul (hf : Regular f) (hg : Regular g) :
    D.eval (fun y => f y * g y) = D.eval f * g x + f x * D.eval g := by
  have h := D.toDual_mul hf.coord hg.coord
  simp only [toDual_apply] at h
  exact h

@[simp]
theorem eval_const_mul (c : ℂ) (f : X → ℂ) :
    D.eval (fun y => c * f y) = c * D.eval f := by
  by_cases h : f ∈ coords X
  · have he := map_smul (toDual D) c ⟨f, h⟩
    simp only [toDual_apply] at he
    exact he
  · by_cases hc : c = 0
    · simp [hc]
    rw [D.eval_of_notMem h, mul_zero]
    apply D.eval_of_notMem
    intro hh
    exact h (inv_smul_smul₀ hc f ▸ (coords X).smul_mem (show c • f ∈ coords X from hh) c⁻¹)

@[simp]
theorem eval_mul_const (f : X → ℂ) (c : ℂ) :
    D.eval (fun y => f y * c) = D.eval f * c := by
  rw [mul_comm, ← eval_const_mul]
  exact D.eval_congr fun _ => mul_comm ..

@[simp]
theorem eval_neg (f : X → ℂ) :
    D.eval (fun y => -f y) = -D.eval f := by
  simpa only [neg_one_mul] using D.eval_const_mul (-1) f

theorem eval_sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, Regular (f i)) :
    D.eval (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, D.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    rw [D.eval_add hf.1 (regular_finsetSum _ hf.2), ih hf.2]

/-- The regular functions on which two tangents agree form a subalgebra. -/
def agree (D D' : ZTangent x) : Subalgebra ℂ (X → ℂ) := {
  carrier := {f | f ∈ coords X ∧ D.eval f = D'.eval f}
  , add_mem' {f g} hf hg := by
    refine ⟨(coords X).add_mem hf.1 hg.1, ?_⟩
    have h₁ := regular_iff.mpr hf.1
    have h₂ := regular_iff.mpr hg.1
    exact (D.eval_add h₁ h₂).trans ((congrArg₂ _ hf.2 hg.2).trans (D'.eval_add h₁ h₂).symm)
  mul_mem' {f g} hf hg := by
    refine ⟨(coords X).mul_mem hf.1 hg.1, ?_⟩
    have h₁ := regular_iff.mpr hf.1
    have h₂ := regular_iff.mpr hg.1
    change D.eval (fun y => f y * g y) = D'.eval (fun y => f y * g y)
    rw [eval_mul _ h₁ h₂, eval_mul _ h₁ h₂, hf.2, hg.2]
  algebraMap_mem' a :=
    ⟨(coords X).algebraMap_mem _, (D.eval_const a).trans (D'.eval_const a).symm⟩ }

variable {D} {D' : ZTangent x}

theorem eq_of_agree (h : coords X ≤ agree D D') : D = D' :=
  ext fun _ hf => (h hf.mem_coords).2

theorem ext_generators {s : Set (X → ℂ)} (hs : Algebra.adjoin ℂ s = coords X)
    (h : ∀ f ∈ s, D.eval f = D'.eval f) :
    D = D' := by
  apply eq_of_agree
  rw [← hs]
  apply Algebra.adjoin_le
  intro f hf
  exact ⟨hs ▸ Algebra.subset_adjoin hf, h f hf⟩

instance [Affine X] : FiniteDimensional ℂ (ZTangent x) := by
  obtain ⟨s, hs⟩ := Affine.fg X
  let L : ZTangent x →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun f => evalLinear f.val
  exact FiniteDimensional.of_injective L fun _ _ he =>
    ext_generators hs (fun f hf => congrFun he ⟨f, hf⟩)

end ZTangent

namespace Regular

variable {x : X} {y : Y} {z : Z} {f : X → Y} {g : Y → Z}

open ZTangent

/-- Tangent map at a point, landing in the tangent space at a specified point. -/
def dmapTo (hf : Regular f) (h : f x = y) : ZTangent x →ₗ[ℂ] ZTangent y where
  toFun D := ZTangent.mk ((toDual D).comp hf.pull.toLinearMap) (fun a b => by
    subst y
    change toDual D (hf.pull _) = _
    rw [map_mul]
    exact D.toDual_mul _ _)
  map_add' _ _ := toDual_injective <| LinearMap.ext fun _ => rfl
  map_smul' _ _ := toDual_injective <| LinearMap.ext fun _ => rfl

theorem dmapTo_toDual (hf : Regular f) (h : f x = y) (D : ZTangent x) (a : coords Y) :
    toDual (hf.dmapTo h D) a = toDual D (hf.pull a) := rfl

theorem dmapTo_eval (hf : Regular f) (h : f x = y) (D : ZTangent x)
    {a : Y → ℂ} (ha : Regular a) :
    (hf.dmapTo h D).eval a = D.eval (fun u => a (f u)) := by
  rw [eval_eq _ ha.mem_coords, dmapTo_toDual]
  exact D.toDual_apply _

/-- Tangent map at a point. -/
abbrev dmap (hf : Regular f) (x : X) : ZTangent x →ₗ[ℂ] ZTangent (f x) :=
  hf.dmapTo rfl

theorem dmapTo_comp (hf : Regular f) (hg : Regular g) (h : f x = y) (h' : g y = z) :
    (hg.dmapTo h').comp (hf.dmapTo h) =
      (hg.comp' hf).dmapTo ((congrArg g h).trans h') := rfl

theorem dmapTo_dmapTo (hf : Regular f) (hg : Regular g) (h : f x = y) (h' : g y = z)
    (D : ZTangent x) :
    hg.dmapTo h' (hf.dmapTo h D) =
      (hg.comp' hf).dmapTo ((congrArg g h).trans h') D := rfl

theorem dmapTo_congr {f' : X → Y} (hf : Regular f) (hf' : Regular f') (h : f x = y)
    (h' : f' x = y) (H : ∀ u, f u = f' u) :
    hf.dmapTo h = hf'.dmapTo h' := by
  obtain rfl := funext H
  rfl

theorem dmapTo_of_id {f : X → X} (hf : Regular f) (H : ∀ u, f u = u) :
    hf.dmapTo (H x) = LinearMap.id := by
  obtain rfl := funext H
  rfl

theorem dmapTo_of_const (hf : Regular f) (H : ∀ u, f u = y) :
    hf.dmapTo (H x) = 0 := by
  obtain rfl := funext H
  apply LinearMap.ext
  intro D
  apply ZTangent.ext
  intro a ha
  simp only [dmapTo_eval, ha, eval_const, LinearMap.zero_apply, zero_eval]

theorem dmapTo_leftInverse {g : Y → X} (hf : Regular f) (hg : Regular g)
    (h : f x = y) (h' : g y = x) (H : Function.LeftInverse g f) :
    Function.LeftInverse (hg.dmapTo h') (hf.dmapTo h) := by
  intro D
  rw [dmapTo_dmapTo, (hg.comp' hf).dmapTo_of_id H]
  rfl

theorem dmapTo_injective (hf : Regular f) (h : f x = y) (hs : Function.Surjective hf.pull) :
    Function.Injective (hf.dmapTo h) := by
  intro D D' he
  apply toDual_injective
  apply LinearMap.ext
  intro a
  obtain ⟨a, rfl⟩ := hs a
  exact congrArg (fun v : ZTangent y => toDual v a) he

theorem mem_range_dmapTo_iff (hf : Regular f) (h : f x = y) (hs : Function.Surjective hf.pull)
    {D : ZTangent y} :
    D ∈ (hf.dmapTo h).range ↔
      ∀ a, Regular a → (∀ u, a (f u) = 0) → D.eval a = 0 := by
  subst y
  constructor
  · rintro ⟨D, rfl⟩ a ha h0
    rw [dmapTo_eval _ _ _ ha, D.eval_congr h0, eval_const]
  · intro h
    have h' : toDual D ∈ hf.pull.toLinearMap.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro a ha
      rw [ZTangent.toDual_apply]
      exact h _ (regular_iff.mpr a.prop) fun u =>
        congrArg (fun b : coords X => b.val u) (show hf.pull a = 0 from ha)
    obtain ⟨d, hd⟩ := h'
    refine ⟨ZTangent.mk d ?_, toDual_injective hd⟩
    intro a b
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    have he c : d (hf.pull c) = toDual D c := DFunLike.congr_fun hd c
    rw [← map_mul, he, he, he]
    exact D.toDual_mul a b

end Regular

namespace ZTangent
open scoped DualNumber
open TrivSqZeroExt

variable {x : X}

/-- Tangent vector as dual-number valued point. -/
def jet (D : ZTangent x) : coords X →ₐ[ℂ] ℂ[ε] where
  toFun a := ⟨a.val x, toDual D a⟩
  map_one' := TrivSqZeroExt.ext rfl D.toDual_one
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add _ _ _)
  map_mul' a b := TrivSqZeroExt.ext rfl ((D.toDual_mul a b).trans (add_comm ..))
  commutes' c := TrivSqZeroExt.ext rfl (D.toDual_algebraMap c)

theorem jet_fst (D : ZTangent x) :
    (fstHom ℂ ℂ ℂ).comp D.jet = point x := rfl

theorem fst_jet (D : ZTangent x) (a : coords X) :
    (D.jet a).fst = a.val x := rfl

theorem snd_jet (D : ZTangent x) (a : coords X) :
    (D.jet a).snd = toDual D a := rfl

theorem jet_injective : Function.Injective (jet (x := x)) :=
  fun _ _ h => toDual_injective <| LinearMap.ext fun a =>
    congrArg snd (DFunLike.congr_fun h a)

theorem exists_jet_eq (p : coords X →ₐ[ℂ] ℂ[ε]) (h : (fstHom ℂ ℂ ℂ).comp p = point x) :
    ∃ D : ZTangent x, D.jet = p := by
  have he (a : coords X) : (p a).fst = a.val x := DFunLike.congr_fun h a
  refine ⟨mk ((sndHom ℂ ℂ).comp p.toLinearMap) ?_, AlgHom.ext fun a =>
    TrivSqZeroExt.ext (he a).symm rfl⟩
  intro a b
  change (p _).snd = (p a).snd * _ + _ * (p b).snd
  rw [map_mul, DualNumber.snd_mul, he, he, add_comm]

theorem jet_dmapTo {f : X → Y} (hf : Regular f) {y : Y} (h : f x = y) (D : ZTangent x) :
    (hf.dmapTo h D).jet = D.jet.comp hf.pull := by subst y; rfl

end ZTangent

/-! ## Products -/

namespace ZTangent

variable {x : X} {y : Y}

theorem map_le_agree {D D' : ZTangent x} {f : X → Y} (hf : Regular f)
    (h : hf.dmap x D = hf.dmap x D') :
    (coords Y).map (functionPull f) ≤ agree D D' := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨hf ha, ?_⟩
  have he := congrArg (fun v : ZTangent (f x) => toDual v ⟨a, ha⟩) h
  rw [Regular.dmapTo_toDual, Regular.dmapTo_toDual, toDual_apply, toDual_apply] at he
  exact he

theorem ext_prod {p : X × Y} {D D' : ZTangent p}
    (h : regular_fst.dmap p D = regular_fst.dmap p D')
    (k : regular_snd.dmap p D = regular_snd.dmap p D') : D = D' :=
  eq_of_agree (sup_le (map_le_agree _ h) (map_le_agree _ k))

theorem ext_pi {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]
    {p : ∀ i, A i} {D D' : ZTangent p}
    (h : ∀ i, (regular_apply i).dmap p D = (regular_apply i).dmap p D') : D = D' :=
  eq_of_agree (iSup_le fun i => map_le_agree _ (h i))

theorem ext_complex {p : ℂ} {D D' : ZTangent p} (h : D.eval id = D'.eval id) :
    D = D' :=
  ext_generators (s := {id}) rfl (by rintro _ rfl; exact h)

/-- Pair of tangent vectors. -/
def prod (D : ZTangent x) (E : ZTangent y) : ZTangent (x, y) :=
  (regular_id'.prodMk regular_const).dmap x D + (regular_const.prodMk regular_id').dmap y E

theorem eval_prod (D : ZTangent x) (E : ZTangent y) {f : X × Y → ℂ} (hf : Regular f) :
    (D.prod E).eval f = D.eval (fun u => f (u, y)) + E.eval (fun v => f (x, v)) := by
  rw [prod, add_eval, Regular.dmapTo_eval _ _ _ hf, Regular.dmapTo_eval _ _ _ hf]

@[simp]
theorem fst_prod (D : ZTangent x) (E : ZTangent y) :
    regular_fst.dmap _ (D.prod E) = D := by
  apply ZTangent.ext
  intro f hf
  rw [Regular.dmapTo_eval _ _ _ hf, eval_prod _ _ (hf.comp' regular_fst)]
  simp

@[simp]
theorem snd_prod (D : ZTangent x) (E : ZTangent y) :
    regular_snd.dmap _ (D.prod E) = E := by
  apply ZTangent.ext
  intro f hf
  rw [Regular.dmapTo_eval _ _ _ hf, eval_prod _ _ (hf.comp' regular_snd)]
  simp

theorem prod_fst_snd {p : X × Y} (D : ZTangent p) :
    (regular_fst.dmap p D).prod (regular_snd.dmap p D) = D :=
  ext_prod (fst_prod ..) (snd_prod ..)

def prodEquiv (p : X × Y) : ZTangent p ≃ₗ[ℂ] ZTangent p.1 × ZTangent p.2 where
  __ := (regular_fst.dmap p).prod (regular_snd.dmap p)
  invFun v := v.1.prod v.2
  left_inv := prod_fst_snd
  right_inv _ := Prod.ext (fst_prod ..) (snd_prod ..)

end ZTangent

namespace Regular
open ZTangent

variable {x : X} {y : Y} {z : Z}

theorem dmapTo_pair {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g)
    (h : f x = y) (k : g x = z) (D : ZTangent x) :
    (hf.prodMk hg).dmapTo (congrArg₂ Prod.mk h k) D = (hf.dmapTo h D).prod (hg.dmapTo k D) := by
  subst y z
  apply ext_prod
  · rw [fst_prod, dmapTo_dmapTo]
  · rw [snd_prod, dmapTo_dmapTo]

theorem dmapTo_prod {f : X × Y → Z} (hf : Regular f) (h : f (x, y) = z)
    (D : ZTangent x) (E : ZTangent y) :
    hf.dmapTo h (D.prod E) =
      (hf.comp' (regular_id'.prodMk (regular_const (y := y)))).dmapTo h D +
      (hf.comp' ((regular_const (y := x)).prodMk regular_id')).dmapTo h E := by
  rw [prod, map_add]
  rfl

end Regular

namespace ZInducing
variable {x : X} {y : Y} {f : X → Y}

theorem dmapTo_injective (hf : ZInducing f) (h : f x = y) :
    Function.Injective (hf.regular.dmapTo h) :=
  Regular.dmapTo_injective _ _ hf.surjective_pull

theorem mem_range_dmapTo_iff (hf : ZInducing f) (h : f x = y) {D : ZTangent y} :
    D ∈ (hf.regular.dmapTo h).range ↔
      ∀ a, Regular a → (∀ u, a (f u) = 0) → D.eval a = 0 :=
  Regular.mem_range_dmapTo_iff _ _ hf.surjective_pull

end ZInducing

end OAI.NumberTheory.Transcendence.Groups

end
end

-- OAI.NumberTheory.Transcendence.Groups.Tangent.Field
section

/-!
# Tangent vectors at complex points vs field derivations

On the locus of a complex point over a subfield, a tangent vector is
exactly a derivation applied to coordinates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open TrivSqZeroExt
open scoped DualNumber
open Function

section Lift

variable {K : Type} [Field K] [Algebra K ℂ]

private theorem smooth (R : Type) [CommRing R] [Algebra R ℂ]
    (h : Injective (algebraMap R ℂ)) : Algebra.FormallySmooth R ℂ := by
  have : IsDomain R := h.isDomain _
  let L := FractionRing R
  let : Algebra L ℂ := (IsFractionRing.lift h).toAlgebra
  have : IsScalarTower R L ℂ := .of_algebraMap_eq' (RingHom.ext fun x =>
    (IsFractionRing.lift_algebraMap (K := L) h x).symm)
  have : Algebra.FormallySmooth R L := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth L ℂ := by
    obtain ⟨_, _, ht⟩ := exists_isTranscendenceBasis' L ℂ
    have := ht.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable ht.1
  exact .comp R L ℂ

private theorem exists_section {R : Type} [CommRing R]
    (p : R →+* ℂ) (hi : Injective p)
    (q : R →+* ℂ[ε]) (hq : ∀ a, (q a).fst = p a) :
    ∃ f : ℂ →+* ℂ[ε], (∀ a, (f a).fst = a) ∧ ∀ a, f (p a) = q a := by
  let : Algebra R ℂ := p.toAlgebra
  let : Algebra R ℂ[ε] := q.toAlgebra
  have := smooth R hi
  let π : ℂ[ε] →ₐ[R] ℂ :=
    { (fstHom ℂ ℂ ℂ).toRingHom with commutes' := hq }
  have hπ : Surjective π := fun x => ⟨(x,0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℂ ℂ⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R ℂ) π hπ hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hn, f.commutes⟩

theorem exists_derivation_of_jet {R : Type} [CommRing R] [Algebra K R]
    (p : R →ₐ[K] ℂ) (hi : Injective p)
    (q : R →ₐ[K] ℂ[ε]) (hq : ∀ a, (q a).fst = p a) :
    ∃ D : Derivation K ℂ ℂ, ∀ a, D (p a) = (q a).snd := by
  obtain ⟨f, hfst, hf⟩ := exists_section p.toRingHom hi q.toRingHom hq
  change ∀ a, f (p a) = q a at hf
  have hz (a : K) : f (algebraMap K ℂ a) = algebraMap K ℂ[ε] a := by
    rw [← p.commutes, hf, q.commutes]
  let F : ℂ →ₐ[K] ℂ[ε] := { f with commutes' := hz }
  let D : Derivation K ℂ ℂ :=
    { toFun := fun z => (F z).snd
      map_add' := by intros; simp
      map_smul' := by intros; simp
      map_one_eq_zero' := by simp
      leibniz' := by
        intro x y
        change (f (x * y)).snd = x * (f y).snd + y * (f x).snd
        simp [snd_mul, hfst, mul_comm] }
  exact ⟨D, fun a => congr_arg snd (hf a)⟩

variable {X : Type} [HasSigma X] [Preaffine X] {s : Set X} {x : s}

theorem ZTangent.exists_field_derivation (hi : Injective (rpoint K x)) (v : ZTangent x) :
    ∃ D : Derivation K ℂ ℂ, ∀ a : rcoords K s, D (a.val x) = v.eval a.val := by
  obtain ⟨D, hD⟩ := exists_derivation_of_jet (rpoint K x) hi
    ((v.jet.restrictScalars K).comp (rcoordsMap K s)) (fun _ => rfl)
  refine ⟨D, fun a => (hD a).trans ?_⟩
  exact v.toDual_apply (rcoordsMap K s a)

variable [RationalFrame X]

theorem DefinedOver.exists_tangent (hs : DefinedOver K s) (x : s) (D : Derivation K ℂ ℂ) :
    ∃ v : ZTangent x, ∀ a : rcoords K s, v.eval a.val = D (a.val x) := by
  let φ : ℂ →ₐ[K] ℂ[ε] :=
    { toFun := fun z => (z, D z)
      map_zero' := by rw [map_zero]; rfl
      map_one' := by rw [D.map_one_eq_zero]; rfl
      map_add' := by intros; rw [map_add]; rfl
      map_mul' := by
        intro a b
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
        rfl
      commutes' := by intro; rw [D.map_algebraMap]; rfl }
  let f := φ.comp (rpoint K x)
  have hf : (fstHom ℂ ℂ ℂ).comp (hs.lift f) = point x := by
    refine rcoordsMap_algHom_ext (K := K) fun a => ?_
    rw [AlgHom.comp_apply, hs.lift_rcoordsMap]
    rfl
  obtain ⟨v,hv⟩ := ZTangent.exists_jet_eq _ hf
  refine ⟨v, fun a => (v.toDual_apply (rcoordsMap K s a)).symm.trans ?_⟩
  rw [← v.snd_jet, hv, hs.lift_rcoordsMap]
  rfl

theorem DefinedOver.injective_rpoint_iff (hs : DefinedOver K s) :
    Injective (rpoint K x) ↔ s ⊆ zClosureOver K {x.val} := by
  rw [injective_iff_map_eq_zero, ← Set.image_singleton]
  constructor
  · intro h y hy
    apply (hs.mem_zClosureOver_iff_rcoords (y := ⟨y,hy⟩)).mpr
    intro f hf
    rw [h f (hf x rfl)]
    rfl
  · intro h f hf
    refine Subtype.ext (funext fun y => ?_)
    exact (hs.mem_zClosureOver_iff_rcoords (y := y)).mp (h y.property) f (by simpa using hf)

end Lift

end OAI.NumberTheory.Transcendence.Groups

end
end
end

-- OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
section

/-!
# Vector-valued regular functions

`VRegular` means regular after composing with any linear functional.
This is the criterion for regularity in any (linear) affine coordinates on a
finite-dimensional vector space, and does not require specifying such coordinates.
It is useful e.g. for representations.

For a tangent vector D, we provide the vector-valued version `D.deriv f`
of the derivative `D.eval`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Module

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]

def VRegular (f : X → V) : Prop :=
  ∀ l : Dual ℂ V, Regular fun x => l (f x)

variable {f : X → V} {g : X → W}

theorem vRegular_const {v : V} : VRegular (fun _ : X => v) :=
  fun _ => regular_const

theorem vRegular_complex {f : X → ℂ} : VRegular f ↔ Regular f := by
  refine ⟨fun h => h LinearMap.id, fun h l => ?_⟩
  exact (h.smul (regular_const (y := l 1))).congr fun _ => by rw [← map_smul, smul_eq_mul, mul_one]

namespace VRegular

theorem comp (hf : VRegular f) {p : Y → X} (hp : Regular p) :
    VRegular fun y => f (p y) :=
  fun l => (hf l).comp hp

theorem map (hf : VRegular f) (L : V →ₗ[ℂ] W) :
    VRegular fun x => L (f x) := fun l => hf (l.comp L)

theorem congr (hf : VRegular f) {f' : X → V} (h : ∀ x, f x = f' x) : VRegular f' :=
  funext h ▸ hf

theorem of_map (L : V →ₗ[ℂ] W) (hL : Function.Injective L)
    (h : VRegular fun x => L (f x)) : VRegular f := by
  obtain ⟨p, hp⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  exact (map h p).congr fun _ => DFunLike.congr_fun hp _

theorem add {g : X → V} (hf : VRegular f) (hg : VRegular g) :
    VRegular fun x => f x + g x :=
  fun l => by simpa only [map_add] using (hf l).add (hg l)

theorem neg (hf : VRegular f) : VRegular fun x => -f x :=
  fun l => by simpa only [map_neg] using (hf l).neg

theorem sub {g : X → V} (hf : VRegular f) (hg : VRegular g) :
    VRegular fun x => f x - g x :=
  fun l => by simpa only [map_sub] using (hf l).sub (hg l)

theorem smul (hf : VRegular f) {c : X → ℂ} (hc : Regular c) :
    VRegular fun x => c x • f x :=
  fun l => by simpa only [map_smul] using hc.smul (hf l)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → V}
    (hf : ∀ i ∈ s, VRegular (f i)) :
    VRegular fun x => ∑ i ∈ s, f i x := fun l => by
  simp only [map_sum]
  exact regular_finsetSum s fun i hi => hf i hi l

end VRegular

theorem vRegular_pi {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)] {f : X → ∀ i, A i} :
    VRegular f ↔ ∀ i, VRegular fun x => f x i := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  have hv : VRegular fun x => ∑ i, Pi.single i (f x i) :=
    VRegular.sum fun i _ => (h i).map (LinearMap.single ℂ A i)
  exact hv.congr fun _ => LinearMap.sum_single_apply _ _

theorem vRegular_pi_complex {ι : Type} [Finite ι] {f : X → ι → ℂ} :
    VRegular f ↔ Regular f := by
  simp only [vRegular_pi, vRegular_complex, regular_pi_iff]

theorem Regular.vPi {ι : Type} [Finite ι] {f : X → ι → ℂ}
    (hf : Regular f) : VRegular f := vRegular_pi_complex.mpr hf

theorem ext_by_dual {a b : V} (h : ∀ l : Dual ℂ V, l a = l b) : a = b :=
  sub_eq_zero.mp <| (forall_dual_apply_eq_zero_iff ℂ _).mp fun l => by rw [map_sub, h, sub_self]

-- OAI.NumberTheory.Transcendence.Groups.Representation.Basic
theorem VRegular.zClosed_eq {f g : X → V} (hf : VRegular f) (hg : VRegular g) :
    ZClosed {x | f x = g x} := by
  have he (x) : f x = g x ↔ ∀ l : Dual ℂ V, l (f x) = l (g x) :=
    ⟨fun h l => congrArg l h, ext_by_dual⟩
  simp_rw [he]
  exact zClosed_setOf_forall fun l => (hf l).zClosed_eq (hg l)

theorem VRegular.zClosed_mem {f : X → V} (hf : VRegular f) (P : Submodule ℂ V) :
    ZClosed {x | f x ∈ P} := by
  simp_rw [← Submodule.Quotient.mk_eq_zero P]
  exact (hf.map P.mkQ).zClosed_eq vRegular_const

end OAI.NumberTheory.Transcendence.Groups
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.Spec.General
section

/-!
# Very general embeddings
-/

section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Function

/-- A family of proper hypersurfaces in transcendence-basis coordinates. -/
def Avoid {r : ℕ} (E : Set (MvPolynomial (Fin r) ℂ)) (x : Fin r → ℂ) : Prop :=
  ∀ p ∈ E, p.eval x ≠ 0


variable {K : Type} [Field K] [CharZero K]
variable {r : ℕ}

local instance countable_Mv {ι : Type*} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  AddMonoidAlgebra.coeffEquiv.injective.countable

lemma dense_avoid {E : Set (MvPolynomial (Fin r) ℂ)} (hc : E.Countable) (h : 0 ∉ E) :
    Dense {x | Avoid E x} := by
  have := hc.to_subtype
  let s (p : E) := {x | p.val.eval x ≠ 0}
  refine (dense_iInter_of_isOpen (f := s)
    (fun p => isOpen_ne_fun p.val.continuous_eval continuous_const)
    (fun p => ?_)).mono (fun x hx q hq => Set.mem_iInter.mp hx ⟨q, hq⟩)
  rw [dense_iff_inter_open]
  rintro U ho ⟨x, hx⟩
  obtain ⟨ε, he, hu⟩ := Metric.isOpen_iff.mp ho _ hx
  rw [ball_pi x he] at hu
  by_contra hn
  have eq : p.val = 0 := by
    refine MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ he)) (fun y hy => ?_)
    rw [map_zero]
    exact not_not.mp (fun ne => hn ⟨y, hu hy, ne⟩)
  exact h (eq ▸ p.prop)

/-- Generic predicate on affine space. -/
def Most (p : (Fin r → ℂ) → Prop) : Prop :=
  ∃ E : Set (MvPolynomial (Fin r) ℂ), E.Countable ∧ 0 ∉ E ∧ ∀ x, Avoid E x → p x

namespace Most

variable {p q : (Fin r → ℂ) → Prop}

lemma witness (h : Most p) : ∃ x, p x := by
  obtain ⟨_, hc, h0, hp⟩ := h
  obtain ⟨x, hx⟩ := (dense_avoid hc h0).nonempty
  exact ⟨x, hp x hx⟩

lemma mono (h : Most p) (g : ∀ x, p x → q x) : Most q := by
  obtain ⟨_, hc, h0, hp⟩ := h
  exact ⟨_, hc, h0, fun x hx => g x (hp x hx)⟩

lemma of_all (h : ∀ x, p x) : Most p :=
  ⟨∅, Set.countable_empty, Set.notMem_empty _, fun x _ => h x⟩

lemma eval_ne {f : (MvPolynomial (Fin r) ℂ)} (hf : f ≠ 0) : Most (fun x => f.eval x ≠ 0) :=
  ⟨{f}, Set.countable_singleton _, hf.symm, fun _ h => h _ rfl⟩

lemma and (h : Most p) (g : Most q) : Most (fun x => p x ∧ q x) := by
  obtain ⟨_, hc, h0, hp⟩ := h
  obtain ⟨_, hc', h0', hq⟩ := g
  exact ⟨_, hc.union hc', not_or.mpr ⟨h0, h0'⟩, fun x hx =>
    ⟨hp x (fun _ hf => hx _ (.inl hf)), hq x (fun _ hf => hx _ (.inr hf))⟩⟩

lemma all {ι : Sort*} [Countable ι] {p : ι → (Fin r → ℂ) → Prop}
    (h : ∀ i, Most (p i)) : Most (fun x => ∀ i, p i x) := by
  choose E hc h0 hp using h
  exact ⟨_, Set.countable_iUnion hc, fun e => by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp e; exact h0 i hi,
    fun x hx i => hp i x (fun _ hf => hx _ (Set.mem_iUnion_of_mem i hf))⟩

lemma ai : Most (fun x : Fin r → ℂ => AlgebraicIndependent ℚ x) := by
  simp_rw [algebraicIndependent_iff]
  apply all
  intro p
  by_cases hp : p = 0
  · exact of_all fun _ _ => hp
  have hm : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    rw [← map_zero (MvPolynomial.map (algebraMap ℚ ℂ))]
    exact (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hp
  apply mono (eval_ne hm)
  intro x hx e
  rw [MvPolynomial.eval_map] at hx
  exact (hx e).elim

end Most
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
end
end
