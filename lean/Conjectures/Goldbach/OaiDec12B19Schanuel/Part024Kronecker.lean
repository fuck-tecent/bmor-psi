import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part015Kirsz
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.NumberField.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

/-- A raw tensor. -/
structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K

instance fieldsch1920p0 : OAI.schProjectionType (@Raw.finite) := @Raw.finite

variable {r s t : Raw K S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩

def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl

def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)

lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left

lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩

def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

end Raw

/-- Object (modulo local permutations, or both zero). -/
def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)

def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩

lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)

abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)

lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _

lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _

instance : One (Obj K S) := ⟨(Raw.one K S).obj⟩

instance : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)

@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl

instance : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw K S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw K S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw K S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val

lemma map_prod (f : S → S') (r s : Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intro s a b
  simp

lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm

lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

abbrev Raw.zero (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0

instance : Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩

@[simp] lemma Raw.zero_obj : (Raw.zero K S).obj = 0 := rfl

lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj, obj_eq]
  exact ⟨fun h => h.zero rfl, fun z => .inr ⟨z,rfl⟩⟩

lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero

lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))

lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)

instance : CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)

instance : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩

def Obj.map (f : S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

instance : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))

@[simp] lemma Obj.map_eq_zero (f : S → S') (x : Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]

/-! ### Restriction -/

lemma Raw.res_zero (r : Raw K S) (z : s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0 : K))

lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2

namespace Obj

/-- `x.Res y`: x restricts to y, supply to target. -/
def Res : Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s : Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)

variable {x y z a b : Obj K S}

lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl

lemma Res.refl (x : Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)

lemma Res.trans (h : x.Res y) (g : y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))

lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl

lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)

lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))

lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)

lemma Res.one (hx : x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)

lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f

lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Res.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Res.prod {J : Type*} {s : Finset J} {f g : J → Obj K S}
    (h : ∀ i ∈ s, (f i).Res (g i)) :
    (∏ i ∈ s, f i).Res (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Res.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

/-! ### Supports -/

def supp (x : Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp

@[simp] lemma supp_zero : (0 : Obj K S).supp = ∅ := ite_eq_left rfl

lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, ite_eq_right hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g

lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset

lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)

lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩

lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left

lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _

lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)

end Obj

/-! ### Wires and labels -/

namespace Raw

variable (K)

abbrev edge (a b : S) (X : Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)

@[simp]
lemma edge_ne (a b : S) (X : Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
  simp [wire] at g

variable (a b : S) [Finite X]

lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_equiv [Finite Y] (e : X ≃ Y) :
    (edge K a b X).obj = (edge K a b Y).obj := by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩)
  intro p
  change wire X K p = wire Y K (e p.1, e p.2)
  simp [wire]

lemma edge_pow (n : ℕ) :
    (edge K a b X).obj ^ n = (edge K a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X K (p i) = wire _ K (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Finite I]

abbrev label (f : I → S) (X : Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)

@[simp] lemma label_ne (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g

lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]

lemma label_pow (f : I → S) (n : ℕ) :
    (label K f X).obj ^ n = (label K f (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j, shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl

end Raw

/-! ### Base change -/

variable {L : Type} [Field L]

abbrev Raw.base (f : K →+* L) (r : Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))

lemma Raw.base_obj_zero (f : K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]

def Obj.base (f : K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))

@[simp] lemma Raw.base_obj (f : K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl

lemma Obj.Res.base {x y : Obj K S} (h : x.Res y) (f : K →+* L) :
    (Obj.base f x).Res (Obj.base f y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.base_obj, ← Raw.base_obj, Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f

@[simp]
lemma Obj.base_eq_zero (f : K →+* L) (x : Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f

lemma Obj.map_base (g : S → S') (f : K →+* L) (x : Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay
section

/-!
# Theta and addition on the elliptic curve

Two Fay identities for the Kronecker function. These will also be useful
for cyclic identities involving many factors. We use a log derivative of
the second identity to derive the chord law.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair UpperHalfPlane

variable {x y z : ℂ} {τ : ℍ} {w : ℂ}

lemma hasDeriv_L (hx : x ∉ lat τ) :
    HasDerivAt (L τ) (- ℘[stdPair τ] x - eta τ) x := by
  rw [show - ℘[stdPair τ] x - eta τ = deriv (L τ) x by rw [← deriv_L_defect hx]; ring]
  exact (L_joint hx).slice.differentiableAt.hasDerivAt

lemma ne_of_off (hx : x ∉ lat τ) : x ≠ 0 := fun e => hx (e ▸ (lat τ).zero_mem)

/-- Kronecker function. -/
def kron (τ : ℍ) (x w : ℂ) := theta τ (x + w) / (theta τ x * theta τ w)

namespace Kron

lemma joint (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    Joint (kron τ) x w :=
  ((joint_theta τ _).slice.comp (analyticAt_fst.add analyticAt_snd)).div
    (((joint_theta τ _).slice.comp analyticAt_fst).mul
      ((joint_theta τ _).slice.comp analyticAt_snd)) (mul_ne_zero (theta_ne hx) (theta_ne hw))

lemma symm (τ : ℍ) (x w : ℂ) : kron τ x w = kron τ w x := by
  rw [kron, kron, add_comm x, mul_comm]

lemma one (τ : ℍ) (x w : ℂ) : kron τ (x+1) w = kron τ x w := by
  simp [kron, add_right_comm x 1 w, theta_one]

lemma tau (τ : ℍ) (x w : ℂ) : kron τ (x+τ) w = ex (-w) * kron τ x w := by
  rw [kron, add_right_comm x _ w, theta_tau, theta_tau, ← sub_sub,
    sub_eq_add_neg _ w, ex_add, ← neg_mul, mul_assoc, mul_assoc,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _)), mul_div_assoc]
  rfl

def hat (τ : ℍ) (w x : ℂ) :=
  theta τ (x+w) / (thetaUnit τ x * theta τ w)

def reg (τ : ℍ) (w : ℂ) := dslope (hat τ w) 0

lemma hat_zero (hw : w ∉ lat τ) : hat τ w 0 = 1 := by
  simp [hat, thetaUnit_zero, theta_ne hw]

lemma hat_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (hat τ w) 0 :=
  ((joint_theta τ _).slice.comp (analyticAt_id.add analyticAt_const)).div
    ((joint_thetaUnit τ).slice.mul analyticAt_const)
    (mul_ne_zero (by simp [thetaUnit_zero]) (theta_ne hw))

lemma hat_div (τ : ℍ) (x w : ℂ) : kron τ x w = hat τ w x / x := by
  rw [kron, theta_factor τ x, mul_assoc, hat, div_div, mul_comm x]

lemma reg_ana (hw : w ∉ lat τ) : AnalyticAt ℂ (reg τ w) 0 := ana_dslope (hat_ana hw)

lemma reg_zero (hw : w ∉ lat τ) : reg τ w 0 = L τ w := by
  have e := L0_zero τ
  rw [L0, thetaUnit_zero, div_one] at e
  have d := (deriv_theta (τ := τ) (z := 0+w) (by simpa)).comp_add_const 0 w
  rw [reg, dslope_same]
  refine (d.div (((joint_thetaUnit τ).slice.differentiableAt.hasDerivAt).mul_const (theta τ w))
    (by simp [thetaUnit_zero, theta_ne hw])).deriv.trans ?_
  rw [e]
  simp [thetaUnit_zero]
  have := theta_ne hw
  field_simp

lemma regular (hx : x ≠ 0) (hw : w ∉ lat τ) : kron τ x w = 1/x + reg τ w x := by
  have e := sub_smul_dslope (hat τ w) 0 x
  rw [sub_zero, smul_eq_mul, hat_zero hw] at e
  rw [hat_div, reg]
  field_simp
  linear_combination -e

def d (τ : ℍ) (x w : ℂ) := deriv (kron τ x) w

lemma hasDeriv (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (kron τ x) (d τ x w) w :=
  (joint hx hw).slice.differentiableAt.hasDerivAt

lemma hasDeriv_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    HasDerivAt (fun z => kron τ z w) (d τ w x) x := by
  simp_rw [symm τ _ w]
  exact hasDeriv hw hx

lemma d_eq (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ x w = deriv (theta τ) (x+w) / (theta τ x * theta τ w) - L τ w * kron τ x w := by
  have he := ((joint_theta τ (x+w)).slice.differentiableAt.hasDerivAt.comp_const_add x w).div
    ((deriv_theta hw).const_mul (theta τ x)) (mul_ne_zero (theta_ne hx) (theta_ne hw))
  rw [(hasDeriv hx hw).unique he, kron]
  have := theta_ne hx; have := theta_ne hw
  field_simp

lemma d_swap (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ w x = d τ x w + (L τ w - L τ x) * kron τ x w := by
  rw [d_eq hx hw, d_eq hw hx, symm τ w x, add_comm w x, mul_comm (theta _ w)]
  ring

lemma d_log (hx : x ∉ lat τ) (hw : w ∉ lat τ) (hs : x+w ∉ lat τ) :
    d τ x w = (L τ (x+w) - L τ w) * kron τ x w := by
  rw [d_eq hx hw, (deriv_theta hs).deriv, kron]
  ring

lemma d_one (τ : ℍ) (x w : ℂ) : d τ (x+1) w = d τ x w := by
  unfold d; rw [show kron τ (x+1) = _ from funext (one τ x)]

lemma d_tau (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    d τ (x+τ) w = ex (-w) * (d τ x w - tatePeriod * kron τ x w) := by
  have he := ((ex_deriv _).comp w (hasDerivAt_id' w).neg).mul (hasDeriv hx hw)
  rw [(hasDeriv (off_add hx (tau_mem τ)) hw).unique
    (he.congr_of_eventuallyEq (.of_forall (tau τ x)))]
  dsimp
  ring

lemma d_regular (hw : w ∉ lat τ) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = deriv (L τ) w ∧
      (fun t => d τ t w) =ᶠ[𝓝[≠] 0] f := by
  let g (t : ℂ) := dslope (L τ) w (t+w)
  have hg : AnalyticAt ℂ g 0 :=
    (show AnalyticAt ℂ (dslope (L τ) w) (0+w) by simpa using ana_dslope (L_joint hw).slice).comp (f := (· + w))
      (analyticAt_id.add analyticAt_const)
  refine ⟨_,hg.mul (hat_ana hw), by simp [g, hat_zero hw],?_⟩

  filter_upwards [punct_off (stdPair τ) 0,
    (punct_add 0 w).eventually (punct_off (stdPair τ) _)] with t ht hs
  rw [d_log ht hw hs, ← sub_smul_dslope, add_sub_cancel_right, smul_eq_mul, hat_div]
  dsimp only [Pi.mul_apply,g]
  have := ne_of_off ht
  field_simp

private lemma kron_shift (τ : ℍ) (x y w p a : ℂ)
    (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
    kron τ (x+p) w * kron τ (y-p) w = kron τ x w * kron τ y w := by
  rw [h, mul_comm a, mul_assoc, ← h, sub_add_cancel]

/-- Product at opposite arguments. -/
lemma prod_neg (hx : x ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ (-x) w = ℘[stdPair τ] w - ℘[stdPair τ] x := by
  let f t := kron τ t w * kron τ (-t) w + ℘[stdPair τ] t
  have hp p a (hl : p ∈ lat τ) (h : ∀ t, kron τ (t+p) w = a * kron τ t w) :
      Per f p := .of_periodic fun t => by
    unfold f; rw [per_X hl t, neg_add, ← sub_eq_add_neg, kron_shift _ _ _ _ _ _ h]
  have h1 := hp 1 1 (one_lat τ) fun t => by rw [one,one_mul]
  have hτ := hp _ _ (tau_mem τ) fun t => tau τ t w
  have hf t (ht : t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul
      ((joint (off_neg ht) hw).transp.slice.comp analyticAt_id.neg)).add (ana_X ht)

  have h0 : ExtHol f 0 := by
    have hg : AnalyticAt ℂ (fun t => reg τ w (-t)) 0 :=
      (show AnalyticAt ℂ (reg τ w) (-0) by simpa using reg_ana hw).comp analyticAt_id.neg
    let r t := reg τ w (-t) - reg τ w t
    have ha : AnalyticAt ℂ (dslope r 0) 0 := ana_dslope (hg.sub (reg_ana hw))
    refine ⟨_, (ha.add ((reg_ana hw).mul hg)).add
      ((stdPair τ).analyticAt_weierstrassPExcept 0), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    have he : dslope r 0 t = (reg τ w (-t) - reg τ w t) / t := by
      rw [eq_div_iff ht,mul_comm,← smul_eq_mul]
      simpa [r] using sub_smul_dslope r 0 t
    dsimp only [Pi.add_apply,Pi.mul_apply,f]
    rw [he, regular ht hw, regular (neg_ne_zero.mpr ht) hw, expand_X]
    field_simp
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_lattice (L := stdPair τ) hτ h1 h0 (fun t ht => .analytic (hf t ht))) x w
  rw [fill_apply (hf _ hx).continuousAt, fill_apply (hf _ hw).continuousAt] at e
  have hzero : kron τ (-w) w = 0 := by simp [kron,theta_zero]
  simp only [f,hzero,mul_zero,zero_add] at e
  exact eq_sub_of_add_eq e

private lemma ext_symmetric {c : ℂ} {f : ℂ → ℂ} (hτ : Per f τ) (h1 : Per f 1)
    (h0 : ExtHol f 0) (hs : ∀ t, f (c-t) = f t)
    (hf : ∀ t, t ∉ lat τ → c-t ∉ lat τ → AnalyticAt ℂ f t) :
    ∀ t, ExtHol f t := by
  have h t (ht : t ∈ lat τ) : ExtHol f t :=
    (Per.lattice hτ h1 ht).neg.translate (by simpa)
  intro t
  by_cases ht : t ∈ lat τ
  · exact h t ht
  by_cases hct : c-t ∈ lat τ
  · exact ((h _ hct).comp (g := (c-·)) (by fun_prop)
      (punct_inj (by fun_prop) sub_right_injective)).congr (.of_forall hs)
  exact .analytic (hf _ ht hct)

set_option maxHeartbeats 750000 in
/-- Insertion identity, the edge `x+y` having been split at a new vertex. -/
lemma insert (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) (hw : w ∉ lat τ) :
    kron τ x w * kron τ y w = (L τ x + L τ y) * kron τ (x+y) w - d τ (x+y) w := by
  obtain ⟨c,rfl⟩ : ∃ c, y = c-x := ⟨x+y, by abel⟩
  rw [add_sub_cancel] at hs ⊢
  let f t := kron τ t w * kron τ (c-t) w - (L τ t + L τ (c-t)) * kron τ c w
  have sym t : f (c-t) = f t := by unfold f; rw [sub_sub_cancel, mul_comm, add_comm]
  have hp (p a b : ℂ) (hK : ∀ t, kron τ (t+p) w = a * kron τ t w)
      (hL : ∀ t, t ∉ lat τ → L τ (t+p) = L τ t - b) :
      Per f p := by
    intro u
    have ht : Tendsto (fun t => c-t-p) (𝓝[≠] u) (𝓝[≠] (c-u-p)) :=
      (punct_sub _ _).comp (punct_inj (by fun_prop) sub_right_injective)
    filter_upwards [punct_off (stdPair τ) u, ht.eventually (punct_off (stdPair τ) _)]
      with t ht hct
    have e := hL _ hct
    rw [sub_add_cancel] at e
    unfold f
    rw [← sub_sub, kron_shift _ _ _ _ _ _ hK, hL _ ht, e]; ring
  have hτ := hp _ _ _ (fun t => tau τ t w) (fun _ => L_tau)
  have h1 := hp 1 1 0 (fun t => by rw [one,one_mul]) (fun t ht => by rw [L_one ht,sub_zero])
  let k t := kron τ (c-t) w
  have hk t (ht : c-t ∉ lat τ) : AnalyticAt ℂ k t :=
    (joint ht hw).transp.slice.comp (analyticAt_const.sub analyticAt_id)
  have hl t (ht : c-t ∉ lat τ) : AnalyticAt ℂ (fun t => L τ (c-t)) t :=
    (L_joint ht).slice.comp (analyticAt_const.sub analyticAt_id)
  have hf t (ht : t ∉ lat τ) (hct : c-t ∉ lat τ) : AnalyticAt ℂ f t :=
    ((joint ht hw).transp.slice.mul (hk t hct)).sub
      (((L_joint ht).slice.add (hl t hct)).mul analyticAt_const)
  have hc : c-0 ∉ lat τ := by simpa
  let g t := reg τ w t * k t + dslope k 0 t - (L0 τ t + L τ (c-t)) * kron τ c w
  have hg : AnalyticAt ℂ g 0 :=
    (((reg_ana hw).mul (hk _ hc)).add (ana_dslope (hk _ hc))).sub
      (((L0_joint τ).slice.add (hl _ hc)).mul analyticAt_const)
  have eq : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with t ht
    have hn := ne_of_off ht
    have e := sub_smul_dslope k 0 t
    rw [sub_zero, smul_eq_mul, show k 0 = kron τ c w by simp [k]] at e
    unfold f g
    rw [regular hn hw, L_regular ht]
    change (_ + _) * k t - _ = _
    field_simp
    linear_combination -e
  have dg : g 0 = -d τ c w := by
    have dk := ((hasDeriv_swap hc hw).comp (h := (c-·)) 0 ((hasDerivAt_id' (0 : ℂ)).const_sub c))
    have dk' : deriv k 0 = -d τ w c := by
      simpa using! dk.deriv
    unfold g
    rw [dslope_same, dk', d_swap hs hw, reg_zero hw, sub_zero, L0_zero,
      show k 0 = kron τ c w by simp [k]]
    ring
  have e := elliptic_const (stdPair τ) hτ h1
    (ext_symmetric hτ h1 ⟨_,hg,eq⟩ sym hf) x 0
  rw [fill_apply (hf _ hx hy).continuousAt, fill_of_eq hg.continuousAt eq, dg] at e
  exact sub_eq_iff_eq_add'.mp e

end Kron

/-! ### Addition -/

namespace Chord

/-- The slope through the points at x, y. -/
def m (τ : ℍ) (x y : ℂ) := 2 * (L τ (x+y) - L τ x - L τ y)

lemma symm (τ : ℍ) (x y : ℂ) : m τ x y = m τ y x := by
  rw [m,m,add_comm x]; ring

open Kron

lemma slope (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] x - ℘'[stdPair τ] y =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] y) := by
  have hn := off_neg hy
  have dx := ((hasDeriv hy hx).mul (hasDeriv hn hx)).unique
    (((deriv_X hx).sub_const _).congr_of_eventuallyEq ((off_lat hx).mono fun _ => prod_neg hy))
  have dy := ((hasDeriv_swap hy hx).mul
    ((hasDeriv_swap hn hx).comp y (hasDerivAt_id' y).neg)).unique
    (((deriv_X hy).const_sub _).congr_of_eventuallyEq ((off_lat hy).mono fun _ ht => prod_neg ht hx))
  rw [← prod_neg hy hx,←dx,sub_eq_add_neg,←dy,d_swap hn hx,d_swap hy hx,
    d_log hy hx (add_comm x y ▸ hs),L_neg hy,add_comm y x,m]
  dsimp
  ring

lemma dm (hx : x ∉ lat τ) (hs : x+y ∉ lat τ) :
    HasDerivAt (fun t => m τ t y) (2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y))) x := by
  convert! ((((hasDeriv_L hs).comp_add_const x y).sub (hasDeriv_L hx)).sub_const (L τ y)).const_mul 2 using 1
  ring

lemma tangent (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    6 * ℘[stdPair τ] x ^ 2 - (stdPair τ).g₂ / 2 =
      2 * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) * (℘[stdPair τ] x - ℘[stdPair τ] y) +
        m τ x y * ℘'[stdPair τ] x := by
  refine ((deriv_Y hx).sub_const (℘'[stdPair τ] y)).unique
    (((dm hx hs).mul ((deriv_X hx).sub_const _)).congr_of_eventuallyEq ?_)
  filter_upwards [off_lat hx, (continuousAt_id.add continuousAt_const).eventually (off_lat hs)]
    with t ht hty
  exact slope ht hy hty

private lemma X_add_aux (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ)
    (h : ℘[stdPair τ] x ≠ ℘[stdPair τ] y) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  have d := tangent hy hx (add_comm x y ▸ hs)
  rw [add_comm y x, symm] at d
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination (tangent hx hy hs - d + m τ x y * slope hx hy hs) / 4

lemma X_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘[stdPair τ] (x+y) = m τ x y ^ 2 / 4 - ℘[stdPair τ] x - ℘[stdPair τ] y := by
  refine (fill_apply (f := fun t => ℘[stdPair τ] (t+y)) (x := x)
    ((deriv_X hs).comp_add_const x y).continuousAt).symm.trans ?_
  refine fill_of_eq (g := fun t => m τ t y ^ 2 / 4 - ℘[stdPair τ] t - ℘[stdPair τ] y) ?_ ?_
  · exact ((((dm hx hs).continuousAt.pow 2).div_const 4).sub (ana_X hx).continuousAt).sub
      continuousAt_const
  filter_upwards [punct_off (stdPair τ) x,
    (punct_add x y).eventually (punct_off (stdPair τ) _),
    (punct_sub x y).eventually (punct_off (stdPair τ) _)] with t ht h₁ h₂
  exact X_add_aux ht hy h₁ fun e => (X_eq_iff ht hy).mp e |>.elim h₂ h₁

lemma Y_add (hx : x ∉ lat τ) (hy : y ∉ lat τ) (hs : x+y ∉ lat τ) :
    ℘'[stdPair τ] (x+y) =
      m τ x y * (℘[stdPair τ] x - ℘[stdPair τ] (x+y)) - ℘'[stdPair τ] x := by
  have e : x + -(x+y) = -y := by abel
  have hm : m τ x (-(x+y)) = m τ x y := by
    rw [m,m,e,L_neg hy,L_neg hs]
    ring
  rw [← hm, ← weierstrassP_neg _ (x+y), ← slope hx (off_neg hs) (by rw [e]; exact off_neg hy),
    derivWeierstrassP_neg]
  ring

end Chord

structure IsChord (p x y x' y' x'' y'' m : ℂ) : Prop where
  slope : y - y' = m * (x - x')
  tangent : x = x' → 6 * x ^ 2 - p / 2 = m * y
  X : x'' = m^2 / 4 - x - x'
  Y : y'' = m * (x - x'') - y

lemma IsChord.scale {p x y x' y' x'' y'' m a : ℂ}
    (h : IsChord p x y x' y' x'' y'' m) (ha : a ≠ 0) :
    IsChord (p/a^4) (x/a^2) (y/a^3) (x'/a^2) (y'/a^3) (x''/a^2) (y''/a^3) (m/a) where
  slope := by rw [← sub_div, h.slope, ← sub_div]; ring
  tangent he := by
    have := h.tangent ((div_left_inj' (pow_ne_zero 2 ha)).mp he)
    linear_combination (norm := ring) this / a^4
  X := by rw [h.X]; ring
  Y := by rw [h.Y]; ring

variable {S : PeriodPair}

lemma exists_chord (hx : x ∉ S.lattice) (hy : y ∉ S.lattice) (hs : x+y ∉ S.lattice) :
    ∃ m, IsChord S.g₂ (℘[S] x) (℘'[S] x) (℘[S] y) (℘'[S] y) (℘[S] (x+y)) (℘'[S] (x+y)) m := by
  obtain ⟨τ,a,h⟩ := exists_scale_std S
  obtain ⟨x,rfl⟩ : ∃ t, x = a*t := ⟨_,(mul_div_cancel₀ x h.ne).symm⟩
  obtain ⟨y,rfl⟩ : ∃ t, y = a*t := ⟨_,(mul_div_cancel₀ y h.ne).symm⟩
  rw [← mul_add] at hs ⊢
  rw [h.mem] at hx hy hs
  simp_rw [h.X,h.Y,h.g₂]
  refine ⟨_, IsChord.scale ⟨Chord.slope hx hy hs, fun e => ?_,
    Chord.X_add hx hy hs, Chord.Y_add hx hy hs⟩ h.ne⟩
  rw [Chord.tangent hx hy hs, e, sub_self, mul_zero, zero_add]

lemma punct_X (hy : y ∉ S.lattice) (x) :
    ∀ᶠ t in 𝓝[≠] x, ℘[S] t ≠ ℘[S] y := by
  filter_upwards [punct_off S x,
    (punct_add x y).eventually (punct_off S _),
    (punct_sub x y).eventually (punct_off S _)] with t ht h₁ h₂ e
  exact (X_eq_iff ht hy).mp e |>.elim h₂ h₁

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

open Filter Topology
open scoped Pointwise

/-- Entry test for an obstruction vector to be short. Precision in bits. -/
def ShortEntry (c : ℝ) (x : K) : Prop :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 ^ c

/-- A dual ticketing of `t` by objects in `A`: choose at most
`2^b` terms, realized in the same layout, such that any short dual
vector annihilating them annihilates the target. -/
def Tests (A : Set (Obj K S)) (c b : ℝ)
    [Fintype X] (L : Layout S X) (t : X → K) : Prop :=
  ∃ W : Finset (X → K), (W.card : ℝ) ≤ 2 ^ b ∧
    (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧
    ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0

/-- Dual ticket. Test in any representative (equivalent, test
in some representative). -/
def DualBound (A : Set (Obj K S)) (c b : ℝ) (x : Obj K S) : Prop :=
  ∀ (X) [Fintype X] (L : Layout S X) (t : X → K),
    (Raw.of L t).obj = x → Tests A c b L t

/-- Alphabet of packets, tagged by length. -/
abbrev Alpha (K S : Type) [Field K] := Set (ℕ × Obj K S)

/-- Words of total length n using positive-length packets. -/
def Words (A : Alpha K S) (n : ℕ) : Set (Obj K S) :=
  {x | ∃ (I : Type) (_ : Fintype I) (l : I → ℕ) (w : I → Obj K S),
    (∀ i, 0 < l i) ∧ (∀ i, (l i, w i) ∈ A) ∧ ∑ i, l i = n ∧ ∏ i, w i = x}

/-- Primitive packets. -/
def Packets (U : Set (Obj K S)) : Alpha K S :=
  {p | ∃ y ∈ U ^ p.1, y.Res p.2}

/-- Purchase of singular `x` from a menu `U`. -/
def AsymptoticSpan (x : Obj K S) (U : Set (Obj K S)) : Prop :=
  ∀ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop, DualBound (Words A n) (c*n) (ε*n) (x^n)

/-- Asymptotic transaction. Includes closure under spectators,
restrictions and site maps as part of the test. -/
def AsymptoticOrder (U V : Set (Obj K S)) : Prop :=
  ∀ (T) [Finite T] [Nonempty T] (f : S → T) (m : ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z : Obj K T, (s * x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)

/-- Live menu (can include zero harmlessly). -/
def Live (U : Set (Obj K S)) := ∃ x ∈ U, x ≠ 0

/-- Predicate for log price (in bits; by convention log price of zero
is assigned 0, as a dummy value). -/
structure IsPrice (p : Obj K S → ℝ) : Prop where
  zero : p 0 = 0
  nonneg (x) : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y

/-- Log prices, as subtype. -/
def Price (K S : Type) [Field K] := {p : Obj K S → ℝ // IsPrice p}

instance : CoeFun (Price K S) fun _ => Obj K S → ℝ := ⟨Subtype.val⟩
instance : TopologicalSpace (Price K S) := by unfold Price; infer_instance

namespace Price

variable (p : Price K S)

lemma ext {p q : Price K S} (h : ∀ x, p x = q x) : p = q := Subtype.ext (funext h)

lemma spec : IsPrice (p : Obj K S → ℝ) := p.2

@[simp] lemma zero : p 0 = 0 := p.spec.zero

lemma nonneg (x) : 0 ≤ p x := p.spec.nonneg x

lemma mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y := p.spec.mul

lemma res {x y} : x.Res y → p y ≤ p x := p.spec.res

lemma tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y := p.spec.tx

@[simp] lemma one : p 1 = 0 := by
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this

lemma mul_le (x y) : p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  · simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le

@[simp] lemma pow (x) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {J : Type*} (s : Finset J) (f : J → Obj K S) (h : ∀ i ∈ s, f i ≠ 0) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      p.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ih h.2]

lemma prod_le {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  by_cases h : ∏ i ∈ s, f i = 0
  · rw [h,p.zero]
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ (Finset.prod_ne_zero_iff.mp h)).le

/-- Wire distance. -/
def d (a b : S) := p (Raw.edge K a b (Fin 2)).obj

/-- Width. -/
def width [Finite I] (g : I → S) := p (Raw.label K g (Fin 2)).obj

/-- Exponential units. -/
def ρ (x : Obj K S) : ℝ := if x = 0 then 0 else 2 ^ p x

lemma nonneg_ρ (x) : 0 ≤ p.ρ x := by unfold ρ; split <;> positivity

@[simp] lemma ρ_zero : p.ρ 0 = 0 := by simp [ρ]

lemma ρ_of {x} (h : x ≠ 0) : p.ρ x = 2 ^ p x := ite_eq_right h

lemma pos_ρ {x} (h : x ≠ 0) : 0 < p.ρ x := by rw [p.ρ_of h]; positivity

@[simp] lemma ρ_mul (x y) : p.ρ (x*y) = p.ρ x * p.ρ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [p.ρ_of (mul_ne_zero hx hy), p.ρ_of hx, p.ρ_of hy, p.mul hx hy,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]

lemma ρ_res {x y} (h : x.Res y) : p.ρ y ≤ p.ρ x := by
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg_ρ x
  rw [p.ρ_of hy, p.ρ_of (h.ne hy)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (p.res h)

@[simp] lemma ρ_one : p.ρ 1 = 1 := by simp [ρ]

lemma ρ_prod {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p.ρ (∏ i ∈ s, f i) = ∏ i ∈ s, p.ρ (f i) :=
  map_prod (⟨⟨p.ρ,p.ρ_one⟩,p.ρ_mul⟩ : Obj K S →* ℝ) _ _

end Price

/-! ### Changing the sites and scale -/

lemma AsymptoticOrder.map {U V : Set (Obj K S)} (h : AsymptoticOrder U V) (f : S → S') :
    AsymptoticOrder (Obj.map f '' U) (Obj.map f '' V) := by
  intro T _ _ g m
  rw [Set.image_image, Set.image_image]
  have eq : _ := funext (Obj.map_map (K := K) f g)
  simp_rw [eq]
  exact h T _ m

lemma Live.map {U : Set (Obj K S)} (h : Live U) (f : S → S') : Live (Obj.map f '' U) :=
  let ⟨x,hx,z⟩ := h
  ⟨Obj.map f x, ⟨_,hx,rfl⟩, by simpa using z⟩

def Price.pull (p : Price K S') (f : S → S') : Price K S :=
  ⟨fun x => p (Obj.map f x), {
    zero := by simp
    nonneg := fun _ => p.nonneg _
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact p.mul (by simpa using hx) (by simpa using hy)
    res := fun h => p.res (h.map _)
    tx := by
      intro x V hf hl h
      obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        (x := Obj.map f x) (by simpa using h.map f)
      exact ⟨_,hy,g⟩
  }⟩

@[simp] lemma Price.pull_apply (p : Price K S') (f : S → S') (x) :
    p.pull f x = p (Obj.map f x) := rfl

lemma Price.pull_comp (p : Price K S'') (f : S → S') (g : S' → S'') :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  apply Price.ext; intro x
  simp [Obj.map_map]

namespace Price

variable (p : Price K S)

@[simp] lemma d_pull (f : S' → S) (a b) : (p.pull f).d a b = p.d (f a) (f b) := by
  simp only [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]

@[simp] lemma width_pull [Finite I] (f : S' → S) (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  simp only [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]

def scale (c : ℝ) (h : 0 ≤ c) : Price K S :=
  ⟨fun x => c * p x, {
    zero := by simp
    nonneg := fun _ => mul_nonneg h (p.nonneg _)
    mul := by intro x y hx hy; rw [p.mul hx hy, mul_add]
    res := fun g => mul_le_mul_of_nonneg_left (p.res g) h
    tx := by
      intro x V hf hl t
      obtain ⟨y,hy,g⟩ := p.tx hf hl t
      exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩
  }⟩

@[simp] lemma scale_apply (c h x) : p.scale c h x = c * p x := rfl

@[simp] lemma d_scale (c h a b) : (p.scale c h).d a b = c * p.d a b := rfl

@[simp] lemma width_scale [Finite I] (c h) (g : I → S) :
    (p.scale c h).width g = c * p.width g := rfl

instance : Zero (Price K S) := ⟨⟨fun _ => 0, {
  zero := rfl
  nonneg := fun _ => le_rfl
  mul := by intros; simp
  res := fun _ => le_rfl
  tx := by
    rintro x V _ ⟨y,h,_⟩ _
    exact ⟨y,h,le_rfl⟩
}⟩⟩

@[simp] lemma zero_apply (x) : (0 : Price K S) x = 0 := rfl

instance : Nonempty (Price K S) := ⟨0⟩

/-! ### Pointwise topology -/

lemma continuous_val : Continuous (fun p : Price K S => (p : Obj K S → ℝ)) :=
  continuous_subtype_val

lemma continuous_eval (x) : Continuous (fun p : Price K S => p x) :=
  (continuous_apply x).comp continuous_val

lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Price K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  by
    have hc : Continuous (fun a => (f a : Obj K S → ℝ)) := continuous_pi h
    exact hc.subtype_mk (fun a => (f a).spec)



lemma continuous_pull (f : S → S') : Continuous (fun p : Price K S' => p.pull f) :=
  continuous_of (fun _ => continuous_eval _)

lemma continuous_d (a b : S) : Continuous (fun p : Price K S => p.d a b) :=
  continuous_eval _

instance : T2Space (Price K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPrice p})

lemma closed : IsClosed {p : Obj K S → ℝ | IsPrice p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  let D := {p : Obj K S → ℝ | IsPrice p}
  have aux (E : Set _) (hc : IsClosed E) (hs : D ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ g => g.zero)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (continuous_apply _))
        (fun _ g => g.nonneg _)
    mul := fun {x y} hx hy =>
      aux {p | p (x*y) = p x + p y}
        (isClosed_eq (continuous_apply _) ((e x).add (e y)))
        (fun _ g => g.mul hx hy)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x}
        (isClosed_le (continuous_apply _) (continuous_apply _)) (fun _ g => g.res hxy)
    tx := fun {x V} hf hl t =>
      aux {p | ∃ y ∈ V, p x ≤ p y} (by
        have eq : {p : Obj K S → ℝ | ∃ y ∈ V, p x ≤ p y} =
            ⋃ y ∈ V, {p | p x ≤ p y} := by ext; simp
        rw [eq]
        exact hf.isClosed_biUnion fun y _ => isClosed_le (e x) (e y))
        (fun _ g => g.tx hf hl t)
  }

lemma compact_of (E : Set (Price K S)) (he : IsClosed E)
    (hb : ∀ x, ∃ M, ∀ p ∈ E, p x ≤ M) : IsCompact E := by
  choose M h using hb
  have emb : IsClosedEmbedding (fun p : Price K S => (p : Obj K S → ℝ)) :=
    closed.isClosedEmbedding_subtypeVal
  rw [emb.isEmbedding.isCompact_iff]
  refine (isCompact_univ_pi (fun x => isCompact_Icc (a := 0) (b := M x))).of_isClosed_subset
    (emb.isClosedMap _ he) ?_
  rintro _ ⟨p,hp,rfl⟩ x _
  exact ⟨p.nonneg _, h x _ hp⟩

end Price

/-! ### Main interface -/

/--
Auxiliary law package for the Schanuel proof. Absolute,
including existence crucial to the argument (wire metric is the
Euclidean plane on some dual price).
-/
class Laws : Prop where

  /-- General purchase introduction. To prove a purchase:
  at each accuracy it suffices to ticket at sufficiently large
  multiples of some fixed block size. Even packets known to be
  purchasable suffice. -/
  splice {K S : Type} [Field K] (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V

  /-- Tropical separation implies transactions, including all spectators. -/
  compare {K S : Type} [Field K] [Finite S] [Nonempty S]
    (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V

  /-- Wire geometry, also on infinite site sets. -/
  wirelaws {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d

  /-- Add fresh sites; impose convexity constraints along a pair of
  retractions. This is simultaneous, with no loss in accuracy.
  In particular one can insert metric segments. -/
  stretch {K S T : Type} [Field K]
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)

  /-- Planar prices exist despite dual obstruction tests only asking about
  small functionals. -/
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, p.d = dist

  compact {K S : Type} [Field K] (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}

  /-- Extend exactly on complex tensors. Fit to ordinary profile
  formalism (for Plane) below. -/
  lift {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    ∃ q : Price ℂ S, ∀ x, q (Obj.base σ x) = p x
  profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj

  /-- Sharp sum cost at the actual site set. -/
  summation {K S : Type} [Field K] (p : Price K S)
    {X I J : Type} [Finite X] [Finite I] [Fintype J] [Nonempty J]
    (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J

  wire {K S : Type} [Field K] (p : Price K S)
    (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X

  label {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S)
    (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K g X).obj = p.width g * bits X

  width_mono {K S : Type} [Field K] (p : Price K S)
    {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g

  d_width {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S) (i j : I) :
    p.d (g i) (g j) ≤ p.width g

  width_star {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i)

  /-- Format bound via width. -/
  cost {K S : Type} [Field K] (p : Price K S)
    (r : Raw K S) {I : Type} [Finite I] (g : I → S) (h : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X

  colocate {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (a : T) : p (Obj.map (fun _ => a) x) = 0

  move {K S T : Type} [Field K] (p : Price K T)
    (r : Raw K S) (s : Finset S) (hs : r.lay.supp ⊆ s) (f g : S → T) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X

/-! ### High-level API -/

variable [Laws]

lemma compare_one [Finite S] [Nonempty S]
    (x y : Obj K S) (hne : x ≠ 0) (hne' : y ≠ 0)
    (h : ∀ p : Price K S, p x ≤ p y) :
    AsymptoticOrder {x} {y} :=
  Laws.compare _ _ (Set.finite_singleton _) ⟨_,rfl,hne⟩ (Set.finite_singleton _) ⟨_,rfl,hne'⟩
    (by rintro p _ rfl; exact ⟨_,rfl,h p⟩)

lemma buy_of_prices [Finite S] [Nonempty S] (x : Obj K S)
    (V : Set (Obj K S)) (hV : V.Finite) (hl : Live V)
    (h : ∀ p : Price K S, ∃ y ∈ V, p x ≤ p y) :
    AsymptoticSpan x V := by
  have t := Laws.compare ({x,1} : Set (Obj K S)) V
    ((Set.finite_singleton _).insert _) ⟨1,by simp,one_ne_zero⟩ hV hl
    (by
      rintro p _ (rfl | rfl)
      · exact h p
      · obtain ⟨y,hy,_⟩ := hl
        exact ⟨y,hy,p.one.le.trans (p.nonneg y)⟩)
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  specialize t S id 1 x
  rw [e, Set.image_id, pow_one] at t
  specialize t (by simp) 1 x (by rw [one_mul]; exact Obj.Res.refl _)
  simpa using t

omit [Laws] in
lemma Price.mono_context (p : Price K S)
    (x y : Obj K S) (hy : y ≠ 0)
    (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T) (m : ℕ) (s z : Obj K T),
      (s * Obj.map f x ^ m).Res z → AsymptoticSpan z {s * Obj.map f y ^ m}) :
    p x ≤ p y := by
  have t : AsymptoticOrder {x} {y} := by
    intro T _ _ f m
    rw [Set.image_singleton, Set.image_singleton, Set.singleton_pow, Set.singleton_pow]
    rintro _ rfl s z g
    rw [Set.singleton_mul_singleton]
    exact h _ _ _ _ g
  obtain ⟨_,rfl,b⟩ := p.tx (Set.finite_singleton _) ⟨_,rfl,hy⟩ t
  exact b

namespace Price

variable (p : Price K S)

omit [Laws] in
lemma d_nonneg (a b) : 0 ≤ p.d a b := p.nonneg _

omit [Laws] in
lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _

lemma add_le [Finite X] (L : Layout S X) (t u : X → K)
    {I} [Finite I] (g : I → S) (h : L.supp ⊆ Set.range g) :
    p (Raw.of L (t + u)).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj) + p.width g := by
  obtain ⟨j,b⟩ := Laws.summation p L (fun b : Bool => if b then t else u) g h
  have e : bits Bool = 1 := by norm_num [bits]
  rw [e,mul_one] at b
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at b
  apply b.trans
  split
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

end Price

lemma obj_motion [Fintype S] (x : Obj K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p (Obj.map f x) ≤ p (Obj.map g x) + (∑ i, p.d (f i) (g i)) * C := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨bits r.X, bits_nonneg _, fun p => Laws.move _ r _ (by simp)⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Kronecker
section

/-! # Kronecker–Lamé matrix -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

namespace Model

open MixedTate.Elliptic
open scoped Matrix MatrixGroups

/-- Weight one with unitary twist. -/
def K (τ : ℍ) (p : Row) (z : ℂ) : ℂ := ex (p 0 * z) * kron τ (arg τ p) z

/-- Constant term at zero of K. -/
def res (τ : ℍ) (p : Row) : ℂ := tatePeriod * p 0 + L τ (arg τ p)

def J (τ : ℍ) (p : Row) (z : ℂ) : ℂ := deriv (K τ p) z - res τ p * K τ p z

/-- Klein form. -/
def D (τ : ℍ) (p : Row) : ℂ := ex (p 0 * arg τ p / 2) * theta τ (arg τ p)

def R (τ : ℍ) (p : Row) : ℂ := -(D τ p ^ 3) / D τ (p+p)

def G (τ : ℍ) (p : Row) (z : ℂ) : Block :=
  !![D τ p * K τ p z, R τ p * J τ p z;
     D τ p * K τ (-p) z, R τ p * J τ (-p) z]

variable {τ : ℍ} {p : Row} {z : ℂ}

lemma D_ne (hp : Off p) (τ : ℍ) : D τ p ≠ 0 := mul_ne_zero (ex_ne _) (hp.w τ).nz

lemma K_ana (hp : Off p) (hz : Away τ z) : AnalyticAt ℂ (K τ p) z :=
  (ex_ana_comp (analyticAt_const.mul analyticAt_id)).mul
    (Kron.joint (hp.w τ).ok hz.ok).slice

lemma J_ana (hp : Off p) (hz : Away τ z) : AnalyticAt ℂ (J τ p) z :=
  (K_ana hp hz).deriv.sub (analyticAt_const.mul (K_ana hp hz))

set_option maxHeartbeats 750000 in
lemma G_ana (hp : Off p) (hz : Away τ z) (a b) :
    AnalyticAt ℂ (fun w => G τ p w a b) z := by
  fin_cases a <;> fin_cases b <;> simp [G]
  · exact analyticAt_const.mul (K_ana hp hz)
  · exact analyticAt_const.mul (J_ana hp hz)
  · exact analyticAt_const.mul (K_ana hp.neg hz)
  · exact analyticAt_const.mul (J_ana hp.neg hz)

lemma coeAna (τ : ℍ) : AnalyticAt ℂ (fun t => (ofComplex t : ℂ)) (τ : ℂ) := by
  refine analyticAt_id.congr ?_
  filter_upwards [nearby_tau τ] with t ht
  obtain ⟨u,rfl⟩ := ht
  simp

lemma argAna (τ : ℍ) (p) : AnalyticAt ℂ (fun t => arg (ofComplex t) p) (τ : ℂ) :=
  (analyticAt_const.mul (coeAna τ)).add analyticAt_const

set_option maxHeartbeats 750000 in
lemma K_joint (hp : Off p) (hz : Away τ z) :
    Joint (fun t => K (ofComplex t) p) τ z := by
  have a := (argAna τ p).comp_of_eq (analyticAt_fst (p := ((τ : ℂ),z))) rfl
  have b := (coeAna τ).comp_of_eq (analyticAt_fst (p := ((τ : ℂ),z))) rfl
  have y : AnalyticAt ℂ (fun t : ℂ × ℂ => t.2) ((τ:ℂ),z) := analyticAt_snd
  have u := Joint.comp (f := theta) (by simp; exact joint_theta _ _) b (a.add y)
  have v := Joint.comp (f := theta) (by simp; exact joint_theta _ _) b a
  have g := Joint.comp (f := theta) (by simp; exact joint_theta _ _) b y


  have j : AnalyticAt ℂ (fun t : ℂ × ℂ => (p 0 : ℂ)) ((τ:ℂ),z) := analyticAt_const
  have nz : theta (ofComplex (τ : ℂ)) (arg (ofComplex (τ : ℂ)) p) *
      theta (ofComplex (τ : ℂ)) z ≠ 0 := by
    simp
    exact ⟨(hp.w τ).nz, hz.nz⟩
  exact (ex_ana_comp (j.mul y)).mul (u.div (v.mul g) nz)






lemma G_base {x} (hp : Valid p) (hx : Off x) (τ : ℍ) (a b) :
    AnalyticAt ℂ (fun t => coord (ofComplex t) p x G a b) (τ : ℂ) := by
  have d (p) : AnalyticAt ℂ (fun t => D (ofComplex t) p) (τ : ℂ) :=
    (ex_ana_comp ((analyticAt_const.mul (argAna τ p)).div_const)).mul
      (Joint.comp (joint_theta _ _) (coeAna τ) (argAna τ p))
  have r : AnalyticAt ℂ (fun t => R (ofComplex t) p) (τ : ℂ) :=
    ((d _).pow _).neg.div (d _) (D_ne hp _)
  have joint (q) (hq : Off q) :
      Joint (fun t => K (ofComplex t) q) τ (arg (ofComplex τ) x) := by
    simpa using K_joint hq (hx.w τ)
  have k (q) (hq : Off q) := Joint.comp (joint q hq) analyticAt_id (argAna τ x)
  have j (q) (hq : Off q) :
      AnalyticAt ℂ (fun t => J (ofComplex t) q (arg (ofComplex t) x)) (τ : ℂ) :=
    (Joint.comp (joint q hq).deriv analyticAt_id (argAna τ x)).sub
      ((analyticAt_const.add (Joint.comp (g := fun t => (ofComplex t : ℂ))
        (h := fun t => arg (ofComplex t) q) (L_joint (hq.w _).ok) (coeAna τ)
        (argAna τ q))).mul (k q hq))
  fin_cases a <;> fin_cases b
  · exact (d _).mul (k _ hp.off)
  · exact r.mul (j _ hp.off)
  · exact (d _).mul (k _ hp.off.neg)
  · exact r.mul (j _ hp.off.neg)

/-! ## Determinant -/

lemma J_formula (hp : Off p) (hz : Away τ z) :
    J τ p z = ex (p 0 * z) * (Kron.d τ z (arg τ p) - L τ z * kron τ (arg τ p) z) := by
  have a := ((ex_deriv _).comp z ((hasDerivAt_id z).const_mul (p 0 : ℂ))).mul
    (Kron.hasDeriv (hp.w τ).ok hz.ok)
  change HasDerivAt (K τ p) _ z at a
  rw [J, a.deriv, Kron.d_swap (hp.w τ).ok hz.ok]
  simp [K,res]
  ring

def wr (τ : ℍ) (w z : ℂ) : ℂ :=
  kron τ w z * Kron.d τ z (-w) - kron τ (-w) z * Kron.d τ z w

set_option maxHeartbeats 750000 in
lemma wr_deriv {w} (hw : Away τ w) (hz : Away τ z) :
    HasDerivAt (fun x => kron τ x z * kron τ (-x) z) (-wr τ w z) w := by
  convert! (Kron.hasDeriv_swap hw.ok hz.ok).mul
    ((Kron.hasDeriv_swap hw.neg.ok hz.ok).comp w (hasDerivAt_id' w).neg) using 1
  simp [wr]; ring

open PeriodPair in
lemma wr_formula {w} (hw : Away τ w) (hz : Away τ z) :
    wr τ w z = -theta τ (w+w) / theta τ w ^ 4 := by
  have v := wr_deriv hw hw
  have e : wr τ w z = wr τ w w := by
    have a := wr_deriv hw hz
    apply neg_injective
    apply a.unique
    apply (v.add_const (℘[stdPair τ] z - ℘[stdPair τ] w)).congr_of_eventuallyEq
    filter_upwards [(stdPair τ).isClosed_lattice.isOpen_compl.mem_nhds hw.ok] with x hx
    rw [Kron.prod_neg hx hz.ok, Kron.prod_neg hx hw.ok]
    ring
  rw [e, wr, Kron.d_eq hw.ok hw.neg.ok]
  simp [kron, theta_neg, theta_zero, (deriv_theta_zero τ).deriv]
  field_simp [hw.nz]

lemma wr_K (hp : Off p) (hz : Away τ z) :
    K τ p z * J τ (-p) z - K τ (-p) z * J τ p z = wr τ (arg τ p) z := by
  rw [J_formula hp.neg hz, J_formula hp hz]
  simp [K,arg_neg,wr]
  field_simp
  ring

lemma wr_D (hp : Off p) (hz : Away τ z) :
    wr τ (arg τ p) z = -D τ (p+p) / D τ p ^ 4 := by
  rw [wr_formula (hp.w τ) hz, D,D,arg_add]
  have e : ex ((p+p) 0 * (arg τ p + arg τ p) / 2) = ex (p 0 * arg τ p / 2) ^ 4 := by
    rw [← ex_nat]
    congr 1
    simp
    ring
  rw [e, mul_pow]
  field_simp [(hp.w τ).nz]

lemma G_det (hp : Valid p) (hz : Away τ z) : (G τ p z).det = 1 := by
  calc
    _ = D τ p * R τ p * wr τ (arg τ p) z := by
      rw [← wr_K hp.off hz]
      simp [G,Matrix.det_fin_two]
      ring
    _ = _ := by
      rw [R, wr_D hp.off hz]
      field_simp [D_ne hp.off τ, D_ne hp τ]

/-! ## Twist -/

lemma kron_n (τ : ℍ) (w z : ℂ) (n : ℤ) :
    kron τ (z + n*τ) w = ex (-(n*w)) * kron τ z w := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Kron.tau, ih]
    rw [← mul_assoc, ← ex_add]
    ring_nf
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one]
    apply mul_left_cancel₀ (ex_ne (-w))
    rw [← Kron.tau, sub_mul, one_mul, add_assoc, sub_add_cancel, ih, ← mul_assoc, ← ex_add]
    ring_nf

lemma K_shift (τ : ℍ) (p) (z : ℂ) (n) :
    K τ p (z + lat τ n) = phase n p * K τ p z := by
  have one : Function.Periodic (fun x => kron τ x (arg τ p)) (n 1) := by
    simpa using (show Function.Periodic (fun x => kron τ x (arg τ p)) 1 from
       fun x => Kron.one τ x (arg τ p)).zsmul (n 1)
  have u := one (z + n 0 * τ)
  dsimp at u
  rw [K,K,Kron.symm, show lat τ n = n 0 * (τ : ℂ) + n 1 by simp [lat,arg,inc],
    ← add_assoc, u, kron_n, Kron.symm]
  rw [show phase n p = ex ((p 0 : ℂ) * n 1 - (p 1 : ℂ) * n 0) from rfl]
  simp only [← mul_assoc, ← ex_add,arg]
  ring_nf

lemma K_diff (hp : Off p) (hz : Away τ z) :
    HasDerivAt (K τ p) (deriv (K τ p) z) z :=
  (K_ana hp hz).differentiableAt.hasDerivAt

lemma J_shift (hp : Off p) (hz : Away τ z) (n) :
    J τ p (z + lat τ n) = phase n p * J τ p z := by
  have e := ((K_diff hp (hz.plus n)).comp_add_const z (lat τ n)).unique
    (((K_diff hp hz).const_mul (phase n p)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => K_shift τ p w n))
  rw [J,J,e,K_shift]
  ring

lemma G_shift (hp : Off p) (hz : Away τ z) (n) :
    G τ p (z + lat τ n) = phased n p * G τ p z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [G,phased,Matrix.mul_apply, Fin.sum_univ_two, K_shift, J_shift hp hz,
      J_shift hp.neg hz] <;> ring

/-! ## Regularization -/

def F (τ : ℍ) (p : Row) (z : ℂ) : ℂ :=
  ex (p 0 * z) * Kron.hat τ (arg τ p) z

lemma F_zero (hp : Off p) (τ : ℍ) : F τ p 0 = 1 := by
  simp [F,Kron.hat_zero (hp.w τ).ok]

lemma F_ne (τ : ℍ) (p) {z : ℂ} (hz : z ≠ 0) : F τ p z = z * K τ p z := by
  rw [F,K,Kron.symm,Kron.hat_div]
  field_simp

set_option maxHeartbeats 750000 in
lemma F_res (hp : Off p) (τ : ℍ) : HasDerivAt (F τ p) (res τ p) 0 := by
  have a := Kron.reg_zero (hp.w τ).ok
  rw [Kron.reg,dslope_same] at a
  convert! ((ex_deriv _).comp 0 ((hasDerivAt_id _).const_mul (p 0 : ℂ))).mul
    (Kron.hat_ana (hp.w τ).ok).differentiableAt.hasDerivAt using 1
  simp [res,a,Kron.hat_zero (hp.w τ).ok]

lemma F_ana (Y : 1 / 2 ≤ τ.im) (hp : Off p) (hz : ‖z‖ ≤ 1 / 4) :
    AnalyticAt ℂ (F τ p) z := by
  obtain rfl|zn := eq_or_ne z 0
  · exact (ex_ana_comp (analyticAt_const.mul analyticAt_id)).mul
      (Kron.hat_ana (hp.w τ).ok)
  · refine (analyticAt_id.mul (K_ana hp (tinyAway Y hz zn))).congr ?_
    filter_upwards [eventually_ne_nhds zn] with w hw
    exact (F_ne τ p hw).symm

def H (τ : ℍ) (p : Row) (z : ℂ) : ℂ :=
  z * deriv (F τ p) z - F τ p z - z * res τ p * F τ p z

set_option maxHeartbeats 750000 in
lemma H_ana (Y : 1 / 2 ≤ τ.im) (hp : Off p) (hz : ‖z‖ ≤ 1 / 4) :
    AnalyticAt ℂ (H τ p) z := by
  have f := F_ana Y hp hz
  have c : AnalyticAt ℂ (fun _ : ℂ => res τ p) z := analyticAt_const
  have d : AnalyticAt ℂ (fun t : ℂ => t) z := analyticAt_id
  have h₁ := (d.mul f.deriv).sub f
  have h₂ := (d.mul c).mul f
  exact h₁.sub h₂

lemma H_eq (hp : Off p) (hz : Away τ z) : H τ p z = z ^ 2 * J τ p z := by
  have zn : z ≠ 0 := ne_of_off hz.ok
  have a := ((hasDerivAt_id' z).mul (K_diff hp hz)).congr_of_eventuallyEq
    (show F τ p =ᶠ[𝓝 z] _ by
      filter_upwards [eventually_ne_nhds zn] with w hw
      exact F_ne τ p hw)
  rw [H,a.deriv,F_ne τ p zn,J]
  ring

def reg (τ : ℍ) (p : Row) (z : ℂ) : Block :=
  !![D τ p * z * F τ p z, R τ p * H τ p z;
     D τ p * z * F τ (-p) z, R τ p * H τ (-p) z]

lemma reg_ana (Y : 1 / 2 ≤ τ.im) (hp : Off p) (hz : ‖z‖ ≤ 1 / 4) (a b) :
    AnalyticAt ℂ (fun w => reg τ p w a b) z := by
  fin_cases a <;> fin_cases b
  · exact (analyticAt_const.mul analyticAt_id).mul (F_ana Y hp hz)
  · exact analyticAt_const.mul (H_ana Y hp hz)
  · exact (analyticAt_const.mul analyticAt_id).mul (F_ana Y hp.neg hz)
  · exact analyticAt_const.mul (H_ana Y hp.neg hz)

lemma reg_eq (hp : Off p) (hz : Away τ z) :
    z ^ 2 • G τ p z = reg τ p z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [reg,G,H_eq hp hz,H_eq hp.neg hz,F_ne τ _ (ne_of_off hz.ok)] <;> ring

/-! ## Modularity -/

structure Cov (γ : SL(2, ℤ)) (τ : ℍ) (r : ℂ) : Prop where
  ne : r ≠ 0
  arg_eq (p : Row) : arg (γ • τ) (move γ p) = arg τ p / r
  D_eq (p : Row) : D (γ • τ) (move γ p) = D τ p / r
  K_eq (p : Row) (z : ℂ) : K (γ • τ) (move γ p) (z / r) = r * K τ p z

namespace Cov

variable {γ : SL(2, ℤ)} {r : ℂ} (h : Cov γ τ r)
include h

lemma R_eq (p) : R (γ • τ) (move γ p) = R τ p / r ^ 2 := by
  rw [R,R, ← move_add, h.D_eq,h.D_eq]
  field_simp [h.ne]

lemma F_eq (hp : Off p) (z) : F (γ • τ) (move γ p) (z/r) = F τ p z := by
  obtain rfl|zn := eq_or_ne z 0
  · rw [zero_div,F_zero hp,F_zero (hp.move' γ)]
  rw [F_ne _ _ (div_ne_zero zn h.ne), F_ne τ p zn,h.K_eq]
  field_simp [h.ne]

set_option maxHeartbeats 750000 in
lemma res_eq (hp : Off p) : res (γ • τ) (move γ p) = r * res τ p := by
  have d : HasDerivAt (F (γ • τ) (move γ p)) (res (γ • τ) (move γ p)) (0/r) := by
    rw [zero_div]
    exact F_res (hp.move' γ) (γ • τ)
  have a := d.comp (h := fun z : ℂ => z / r) 0 ((hasDerivAt_id' (0 : ℂ)).div_const r)


  have b := a.unique ((F_res hp τ).congr_of_eventuallyEq (Eventually.of_forall (h.F_eq hp)))
  rw [← b]
  field_simp [h.ne]

lemma J_eq {x} (hp : Off p) (hx : Off x) :
    J (γ • τ) (move γ p) (arg τ x / r) = r ^ 2 * J τ p (arg τ x) := by
  have hz := (hx.move' γ).w (γ • τ)
  rw [h.arg_eq] at hz
  have a := ((K_diff (hp.move' γ) hz).comp (h := fun x => x / r)
    (h₂ := K (γ • τ) (move γ p)) (arg τ x)
    ((hasDerivAt_id' (arg τ x)).div_const r)).unique
      (((K_diff hp (hx.w τ)).const_mul r).congr_of_eventuallyEq
        (Eventually.of_forall (h.K_eq p)))
  field_simp [h.ne] at a
  rw [J,J,h.K_eq,h.res_eq hp,a]
  ring

lemma invt {x} (hp : Off p) (hx : Off x) :
    coord (γ • τ) (move γ p) (move γ x) G = coord τ p x G := by
  unfold coord G
  rw [h.arg_eq, h.D_eq,h.R_eq, ← move_neg, h.K_eq,h.K_eq,h.J_eq hp hx,h.J_eq hp.neg hx]
  field_simp [h.ne]

end Cov

open ModularGroup

lemma move_S (p) : move S p = ![-p 1,p 0] := by
  ext i
  fin_cases i <;> simp [move, S_inv, coe_S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma move_T (p) : move T p = ![p 0,p 1 - p 0] := by
  ext i
  fin_cases i <;> simp [move, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma cov_T (τ : ℍ) : Cov T τ 1 := by
  have a (p) : arg (T • τ) (move T p) = arg τ p := by
    rw [modular_T_smul]
    simp [arg,move_T]; ring
  have b (z) : theta (T • τ : ℍ) z = theta τ z := by
    rw [modular_T_smul]
    simp [theta,ex_sub,ex_add]
  refine ⟨one_ne_zero, fun p => by rw [a, div_one], ?_, ?_⟩
  · intro p
    rw [D,D,a,b]
    simp [move_T]
  · intro p z
    rw [K,K,a,div_one,kron,kron,b,b,b]
    simp [move_T]

open PeriodRelations.KugaSato.Siegel (theta_S)

lemma cov_S (τ : ℍ) : Cov S τ τ := by
  have a (p) : arg (S • τ) (move S p) = arg τ p / τ := by
    rw [modular_S_smul]
    simp [arg,move_S]
    field_simp [τ.ne_zero]; ring
  refine ⟨τ.ne_zero, a, ?_, ?_⟩
  · intro p
    rw [D,D,a,theta_S, ← mul_div_assoc, ← mul_assoc, ← ex_add]
    congr 3
    simp [arg,move_S]; field_simp [τ.ne_zero]; ring
  · intro p z
    rw [K,K,a,kron,kron, ← add_div,theta_S,theta_S,theta_S]
    have e : ex ((move S p 0 : ℂ) * (z / τ)) * ex ((arg τ p + z)^2 / (2*τ)) =
        ex (p 0 * z) * ex (arg τ p ^ 2 / (2 * τ)) * ex (z ^ 2 / (2 * τ)) := by
      simp only [← ex_add]
      congr 1
      simp [arg,move_S]; field_simp [τ.ne_zero]; ring
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, e]
    field_simp [τ.ne_zero,ex_ne]

lemma transform (γ : SL(2, ℤ)) :
    ∀ (τ : ℍ) (p x), Off p → Off x →
      coord (γ • τ) (move γ p) (move γ x) G = coord τ p x G := by
  have h : γ ∈ Subgroup.closure {S,T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction h using Subgroup.closure_induction with
  | mem γ m =>
    intro τ p x hp hx
    rcases m with rfl|rfl
    · exact (cov_S τ).invt hp hx
    · exact (cov_T τ).invt hp hx
  | one =>
    intro τ p x hp hx
    rw [one_smul, move_one, move_one]
  | mul γ δ _ _ i j =>
    intro τ p x hp hx
    rw [mul_smul, move_mul, move_mul, i _ _ _ (hp.move' δ) (hx.move' δ), j _ _ _ hp hx]
  | inv γ _ i =>
    intro τ p x hp hx
    rw [← i _ _ _ (hp.move' γ⁻¹) (hx.move' γ⁻¹), smul_inv_smul,
      ← move_mul, ← move_mul, mul_inv_cancel, move_one, move_one]

/-! ## Bounds -/

lemma norm_D (τ : ℍ) (p) : ‖D τ p‖ = U τ (arg τ p) := by
  rw [D,norm_mul,norm_ex,U,weight]
  congr 2
  simp [arg]
  field_simp [τ.im_ne_zero]

lemma norm_K (τ : ℍ) (p) (z : ℂ) :
    ‖K τ p z‖ = U τ (arg τ p + z) / (U τ (arg τ p) * U τ z) := by
  have e : -(2*Real.pi*((p 0 : ℂ) * z).im) =
      -weight τ (arg τ p + z) - (-weight τ (arg τ p) + -weight τ z) := by
    simp [weight,arg]
    field_simp [τ.im_ne_zero]
    ring
  simp only [K, kron, norm_mul,norm_ex,norm_div,e,Real.exp_sub,Real.exp_add,U]
  ring

section
variable (e : U.Estimate) (Y : 1 / 2 ≤ τ.im) {h : ℝ} (hn : 0 ≤ h)
include e Y hn

lemma K_bound {k} (kn : 0 ≤ k)
    (hp : Guard τ h (arg τ p)) (hz : Guard τ k z) :
    ‖K τ p z‖ ≤ Real.exp (3 * (e.C * τ.im) + h + k) := by
  rw [norm_K]
  calc
    _ ≤ Real.exp (e.C * τ.im) /
        (Real.exp (-h - e.C * τ.im) * Real.exp (-k - e.C * τ.im)) := by
      have := U_pos hp.away
      have := U_pos hz.away
      gcongr
      · exact e.upper _ Y _
      · exact e.lower _ Y _ _ hn hp
      · exact e.lower _ Y _ _ kn hz
    _ = _ := by rw [← Real.exp_add, ← Real.exp_sub]; ring_nf

lemma R_bound (hp : Guard τ h (arg τ (p+p))) :
    ‖R τ p‖ ≤ Real.exp (4 * (e.C * τ.im) + h) := by
  rw [R,norm_div,norm_neg,norm_pow,norm_D,norm_D]
  calc
    _ ≤ Real.exp (e.C * τ.im) ^ 3 / Real.exp (-h - e.C * τ.im) := by
      have := U_nonneg τ (arg τ p)
      gcongr
      · exact e.upper _ Y _
      · exact e.lower _ Y _ _ hn hp
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring

lemma res_bound (hp : Guard τ h (arg τ p)) :
    ‖res τ p‖ ≤ Real.exp (3 * (e.C * τ.im) + h + 2) := by
  have off := (away_iff ..).mp hp.away
  rw [← (F_res off τ).deriv]
  let M := Real.exp (3 * (e.C * τ.im) + h + 2)
  change _ ≤ M
  rw [show M = (1 / 4 * M) / (1/4) by ring]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
  · refine DifferentiableOn.diffContOnCl_ball ?_ (Set.Subset.refl _)
    intro z hz
    exact (F_ana Y off (by simpa using hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have a : ‖z‖ = 1 / 4 := by simpa using hz
    have g := sphereGuard Y a
    rw [F_ne τ p (ne_of_off g.away.ok), norm_mul,a]
    gcongr
    exact K_bound e Y hn (by norm_num) hp g

lemma der_bound {k} (kn : 0 ≤ k) (hp : Guard τ h (arg τ p)) (hz : Guard τ k z) :
    ‖deriv (K τ p) z‖ ≤ Real.exp (3 * (e.C * τ.im) + h + (k+1)) /
      Real.exp (-(k+1)) := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (Real.exp_pos _)
  · refine DifferentiableOn.diffContOnCl_ball ?_ (Set.Subset.refl _)
    intro w hw
    exact (K_diff ((away_iff ..).mp hp.away) (hz.near hw).away).differentiableAt.differentiableWithinAt
  · intro w hw
    exact K_bound e Y hn (by linarith) hp (hz.near (Metric.mem_sphere.mp hw).le)

lemma J_bound {k} (kn : 0 ≤ k) (hp : Guard τ h (arg τ p)) (hz : Guard τ k z) :
    ‖J τ p z‖ ≤ Real.exp (6 * (e.C * τ.im) + 2*h + 2*k + 3) := by
  let M := 6 * (e.C * τ.im) + 2*h + 2*k + 2
  have v := mul_nonneg e.pos.le τ.im_pos.le
  apply (norm_sub_le ..).trans
  calc
    _ ≤ Real.exp M + Real.exp M := by
      apply add_le_add
      · apply (der_bound e Y hn kn hp hz).trans
        rw [← Real.exp_sub, Real.exp_le_exp]
        unfold M; linarith
      · rw [norm_mul]
        apply (mul_le_mul (res_bound e Y hn hp) (K_bound e Y hn kn hp hz)
          (norm_nonneg _) (Real.exp_pos _).le).trans
        rw [← Real.exp_add, Real.exp_le_exp]
        unfold M; linarith
    _ ≤ Real.exp 1 * Real.exp M := by
      rw [← two_mul]
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_add]; unfold M; ring_nf

def cost (e : U.Estimate) (τ : ℍ) (h : ℝ) := 10 * (e.C * τ.im) + 5*h + 10

open scoped Matrix.Norms.Elementwise

lemma G_bound (hp : Guard τ h (arg τ (p+p))) (hz : Guard τ (h+2) z) :
    ‖G τ p z‖ ≤ Real.exp (cost e τ h) := by
  have v := mul_nonneg e.pos.le τ.im_pos.le
  have d : ‖D τ p‖ ≤ Real.exp (e.C * τ.im) := by rw [norm_D]; exact e.upper _ Y _
  have l (q) (hq : Guard τ (h+1) (arg τ q)) :
      ‖D τ p * K τ q z‖ ≤ Real.exp (cost e τ h) := by
    rw [norm_mul]
    apply (mul_le_mul d (K_bound e Y (by linarith) (by linarith) hq hz)
      (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp,cost]
    linarith
  have r (q) (hq : Guard τ (h+1) (arg τ q)) :
      ‖R τ p * J τ q z‖ ≤ Real.exp (cost e τ h) := by
    rw [norm_mul]
    apply (mul_le_mul (R_bound e Y hn hp) (J_bound e Y (by linarith) (by linarith) hq hz)
      (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp,cost]
    linarith
  have n : Guard τ (h+1) (arg τ (-p)) := by rw [arg_neg]; exact hp.half.neg
  apply (Matrix.norm_le_iff (Real.exp_pos _).le).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact l _ hp.half
  · exact r _ hp.half
  · exact l _ n
  · exact r _ n

def cst (e : U.Estimate) := 10*e.C + 8300

lemma cost_le : 4096 * Real.exp (cost e τ h) ≤ Real.exp (cst e * (τ.im + h)) := by
  have a : (4096:ℝ) ≤ Real.exp 4096 := by linarith [Real.add_one_le_exp 4096]
  apply (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp,cost,cst]
  linarith [mul_nonneg e.pos.le hn]

lemma bound (hp : Guard τ h (arg τ (p+p))) (hz : Guard τ h z) :
    ‖G τ p z‖ ≤ Real.exp (cst e * (τ.im + h)) := by
  apply (G_bound e Y hn hp (hz.mono (by linarith))).trans
  apply le_trans _ (cost_le e Y hn)
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

lemma peel (hp : Guard τ h (arg τ (p+p))) :
    Nonempty (Peel (G τ p) (Real.exp (cst e * (τ.im + h)))) := by
  have v : Valid p := (away_iff ..).mp hp.away
  refine Factory.Seed.make (f := reg τ p) ?_
    (fun z zn hz => reg_eq v.off (tinyAway Y hz zn)) (cost_le e Y hn)
  refine ⟨(Real.exp_pos _).le, fun _ hz => reg_ana Y v.off hz, ?_, ?_⟩
  · intro z hz zn
    have a := tinyAway Y hz zn
    rw [← reg_eq v.off a, Matrix.det_smul, G_det v a]
    simp; ring
  · intro z hz i j
    have a := sphereGuard Y hz
    apply (Matrix.norm_entry_le_entrywise_sup_norm _).trans
    rw [← reg_eq v.off a.away, norm_smul, norm_pow,hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      (G_bound e Y hn hp (a.mono (by linarith)))

end

end Model

open Model in
theorem HasTwist.of_estimates : HasTwist := by
  obtain ⟨e⟩ := U.estimate
  exact ⟨{
    G := G
    C := cst e
    pos := by unfold cst; linarith [e.pos]
    det := fun _ _ _ => G_det
    lattice := fun _ _ _ n hp hz => G_shift hp.off hz n
    transform := fun γ τ p x hp hx => transform γ τ p x hp.off hx
    hol := fun _ _ _ hp hz a b => (G_ana hp.off hz a b).differentiableAt
    holBase := fun _ _ hp hx τ a b => (G_base hp hx τ a b).differentiableAt
    bound := fun _ Y _ _ _ hn => bound e Y hn
    peel := fun _ Y _ _ hn hp => (peel e Y hn hp).some
  }⟩

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
end
end
end
