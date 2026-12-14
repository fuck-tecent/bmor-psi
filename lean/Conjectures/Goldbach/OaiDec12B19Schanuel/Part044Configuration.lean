import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part040Support

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Wedge
section

/-!
# Koszul signs for exterior products

A binary array records which sites are occupied in each mode. Counting inversions modulo two
gives the Koszul signs for reordering and merging modes, and for taking exterior products on
disjoint sets of sites.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

abbrev Bit := ZMod 2
abbrev Row (I : Type) := I → Bit
abbrev Col (n : ℕ) := Row (Fin n)
abbrev Sheet (I : Type) (n : ℕ) := I → Col n

variable {n : ℕ} {I : Type}

def sign (b : Bit) : ℂ := if b = 0 then 1 else -1

@[simp] lemma val_one : (1 : Bit).val = 1 := rfl

lemma cases_bit (b : Bit) : b = 0 ∨ b = 1 := by
  revert b; decide

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_one : sign 1 = -1 := rfl

@[simp] lemma sign_ne_zero (b : Bit) : sign b ≠ 0 := by unfold sign; split <;> simp

lemma bit_double (b : Bit) : b+b = 0 := by revert b; decide

lemma sign_add (b c : Bit) : sign (b+c) = sign b * sign c := by
  rcases cases_bit b with rfl|rfl <;> rcases cases_bit c with rfl|rfl <;> simp [bit_double]

@[simp] lemma sign_sign (b) : sign b * sign b = 1 := by rw [← sign_add, bit_double, sign_zero]

lemma sign_sum (s : Finset I) (f : I → Bit) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]

def hammingWeight [Fintype I] (x : Row I) := ∑ i, (x i).val
def parity [Fintype I] (x : Row I) := ∑ i, x i

@[simp] lemma cast_hammingWeight [Fintype I] (x : Row I) : ((hammingWeight x : ℕ) : Bit) = parity x := by simp [hammingWeight, parity]

def row (X : Sheet I n) (a : Fin n) : Row I := fun i => X i a

def blade (i : I) : Row I := fun j => if j = i then 1 else 0

@[simp] lemma blade_self (i : I) : blade i i = 1 := ite_eq_left rfl

@[simp] lemma blade_other {i j : I} (h : j ≠ i) : blade i j = 0 := ite_eq_right h

lemma blade_injective : Function.Injective (blade (I := I)) := by
  intro i j hij
  by_contra h
  simpa [h] using congrFun hij i

lemma blade_of_light [Fintype I] {x : Row I} (hx : hammingWeight x ≤ 1) {i} (hi : x i ≠ 0) :
    x = blade i := by
  have he := (cases_bit _).resolve_left hi
  unfold hammingWeight at hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), he] at hx
  simp at hx
  ext j
  by_cases hj : j = i
  · subst j; simp [he]
  · rw [blade_other hj]
    exact hx j hj

lemma sum_blade [Fintype I] {R : Type} [Semiring R] (i : I) (f : I → R) :
    ∑ j, f j * ((blade i j).val : R) = f i := by simp [blade, apply_ite]

@[simp] lemma hammingWeight_blade [Fintype I] (i : I) : hammingWeight (blade i) = 1 := by simp [hammingWeight, blade, apply_ite]

@[simp] lemma hammingWeight_zero [Fintype I] : hammingWeight (0 : Row I) = 0 := by simp [hammingWeight]

@[simp] lemma hammingWeight_one [Fintype I] : hammingWeight (1 : Row I) = Fintype.card I := by simp [hammingWeight]

lemma hammingWeight_eq_one [Fintype I] (x : Row I) : hammingWeight x = 1 ↔ ∃ i, x = blade i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! he
      simp [hammingWeight, he] at h
    exact ⟨i, blade_of_light h.le hi⟩
  · rintro ⟨i,rfl⟩
    simp

def Single (A : Finset I) (x : Row I) : Prop := ∃ i ∈ A, x = blade i

def Active (A : Finset I) (X : Sheet I n) : Prop := ∀ a, Single A (row X a)

def wave (A : Finset I) (x : Row I) : ℂ := if Single A x then 1 else 0

lemma wave_iff {A : Finset I} {x} : wave A x ≠ 0 ↔ Single A x := by simp [wave]

@[simp] lemma single_blade {A : Finset I} {i} : Single A (blade i) ↔ i ∈ A := by
  simp [Single, blade_injective.eq_iff]

lemma Single.hammingWeight_eq [Fintype I] {A : Finset I} {x} (h : Single A x) : hammingWeight x = 1 := by
  obtain ⟨i,_,rfl⟩ := h
  exact hammingWeight_blade i

lemma Single.off {A : Finset I} {x} (h : Single A x) {i} (hi : i ∉ A) : x i = 0 := by
  obtain ⟨j,hj,rfl⟩ := h
  exact blade_other (by rintro rfl; exact hi hj)

lemma single_mk [Fintype I] {A : Finset I} {x : Row I} (hw : hammingWeight x = 1)
    (hx : ∀ i, i ∉ A → x i = 0) : Single A x := by
  obtain ⟨i,rfl⟩ := (hammingWeight_eq_one x).mp hw
  rw [single_blade]
  by_contra hi
  simpa using hx i hi

lemma Active.off {A : Finset I} {X : Sheet I n} (h : Active A X) {i} (hi : i ∉ A) :
    X i = 0 :=
  funext fun a => (h a).off hi

lemma Active.sum_eq [Fintype I] {A : Finset I} {X : Sheet I n} (h : Active A X) :
    ∑ i, X i = (1 : Col n) := by
  ext a
  simpa [parity, row] using congrArg (Nat.cast (R := Bit)) (h a).hammingWeight_eq

lemma Active.sum_hammingWeight [Fintype I] {A : Finset I} {X : Sheet I n} (h : Active A X) :
    ∑ i, hammingWeight (X i) = n := by
  rw [show ∑ i, hammingWeight (X i) = ∑ a, hammingWeight (row X a) from Finset.sum_comm]
  simp [fun a => (h a).hammingWeight_eq]

/-! ### Inversion signs -/

section

variable [Fintype I] [LinearOrder I]

/-- Sum on the strict upper triangle. -/
def upper (f : I → I → Bit) := ∑ i, ∑ j with i < j, f i j

lemma upper_congr {f g : I → I → Bit} (h : ∀ i j, i < j → f i j = g i j) :
    upper f = upper g :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => h i j (Finset.mem_filter.mp hj).2

lemma upper_add (f g : I → I → Bit) :
    upper (fun i j => f i j + g i j) = upper f + upper g := by
  simp [upper,Finset.sum_add_distrib]

lemma upper_sum {J : Type} [Fintype J] (f : J → I → I → Bit) :
    upper (fun i j => ∑ a, f a i j) = ∑ a, upper (f a) := by
  unfold upper
  rw [Finset.sum_comm (γ := J)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma sum_triangles (f : I → I → Bit) :
    ∑ i, ∑ j, f i j =
      upper (fun i j => f i j + f j i) + ∑ i, f i i := by
  rw [upper_add]
  simp only [upper, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0),
    show (∑ i, f i i) = ∑ i, ∑ j, if i = j then f i j else 0 by simp]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.not_gt,h.ne]
  · simp
  · simp [h,h.not_gt,Ne.symm h.ne]

def cross (x y : Row I) := upper (fun i j => x j * y i)

lemma cross_add_left (x y z : Row I) : cross (x+y) z = cross x z + cross y z := by
  simp [cross,add_mul,upper_add]

lemma cross_add_right (x y z : Row I) : cross x (y+z) = cross x y + cross x z := by
  simp [cross,mul_add,upper_add]

@[simp] lemma cross_zero_left (x : Row I) : cross 0 x = 0 := by simp [cross,upper]
@[simp] lemma cross_zero_right (x : Row I) : cross x 0 = 0 := by simp [cross,upper]

lemma cross_sum_left {J : Type} [Fintype J] (f : J → Row I) (x) :
    cross (∑ j, f j) x = ∑ j, cross (f j) x := by
  simp [cross, Finset.sum_mul, upper_sum]

lemma cross_sum_right {J : Type} [Fintype J] (f : J → Row I) (x) :
    cross x (∑ j, f j) = ∑ j, cross x (f j) := by
  simp [cross, Finset.mul_sum, upper_sum]

lemma cross_swap (x y : Row I) :
    cross y x = cross x y + parity x * parity y + ∑ i, x i * y i := by
  have e : parity x * parity y = cross y x + cross x y + ∑ i, x i * y i := by
    rw [parity, parity, Finset.sum_mul_sum, sum_triangles, upper_add, cross, cross]
    simp [mul_comm]
  rw [e]
  ring_nf; simp [show (2 : Bit) = 0 by decide]

lemma cross_blade (i j : I) : cross (blade i) (blade j) = if j < i then 1 else 0 := by
  unfold cross upper
  simp [blade, eq_comm]

/-- Inversions from row to column reading. -/
def braid (X : Sheet I n) := upper (fun i j => cross (X i) (X j))

omit [Fintype I] [LinearOrder I] in
lemma Active.cross_switch {A : Finset I} {X : Sheet I n} (h : Active A X) {i j} (hne : i ≠ j) :
    cross (X j) (X i) = cross (X i) (X j) + parity (X i) * parity (X j) := by
  have z (a) : X i a * X j a = 0 := by
    obtain ⟨k,_,e⟩ := h a
    change row X a i * row X a j = 0
    rw [e]
    by_cases hi : i = k
    · subst k
      simp [Ne.symm hne]
    · simp [hi]
  rw [cross_swap]
  simp [z]

lemma braid_add (X Y : Sheet I n) :
    braid (X+Y) + (∑ a, cross (row X a) (row Y a)) =
      braid X + braid Y + cross (∑ i, X i) (∑ i, Y i) +
        (∑ i, cross (X i) (Y i)) + cross (fun i => parity (X i)) (fun i => parity (Y i)) := by
  rw [cross_sum_left]
  simp_rw [cross_sum_right]
  rw [sum_triangles, ← add_assoc, add_assoc _ (∑ i, cross (X i) (Y i)) (∑ i, cross (X i) (Y i)), bit_double, add_zero]
  rw [show (∑ a, cross (row X a) (row Y a)) = upper (fun i j => ∑ a, X j a * Y i a) from
    (upper_sum (fun a i j => X j a * Y i a)).symm, cross.eq_def (fun i => parity (X i))]
  simp only [braid, ← upper_add]
  refine upper_congr fun i j _ => ?_
  rw [Pi.add_apply, Pi.add_apply, cross_add_left, cross_add_right, cross_add_right,
    cross_swap (X j) (Y i)]
  ring_nf
  simp [show (2 : Bit) = 0 by decide]

def twist (n : ℕ) (u : Row I → ℂ) (X : Sheet I n) :=
  sign (braid X) * ∏ a, u (row X a)

lemma twist_iff (u : Row I → ℂ) (X : Sheet I n) :
    twist n u X ≠ 0 ↔ ∀ a, u (row X a) ≠ 0 := by
  simp [twist, Finset.prod_eq_zero_iff]

lemma twist_wave_iff (A : Finset I) (X : Sheet I n) :
    twist n (wave A) X ≠ 0 ↔ Active A X := by simp only [twist_iff, Active, wave_iff]

lemma Active.twist_eq {A : Finset I} {X : Sheet I n} (h : Active A X) :
    twist n (wave A) X = sign (braid X) := by
  simp [twist, wave, show ∀ a, Single A (row X a) from h]

lemma twist_ne_zero (n) {u : Row I → ℂ} (hu : u ≠ 0) : twist n u ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
  exact Function.ne_iff.mpr ⟨fun i _ => x i, (twist_iff ..).mpr (fun _ => hx)⟩

end

lemma wave_ne_zero {A : Finset I} (hA : A.Nonempty) : wave A ≠ 0 := by
  obtain ⟨i,hi⟩ := hA
  exact Function.ne_iff.mpr ⟨blade i, wave_iff.mpr (single_blade.mpr hi)⟩

/-! ### Routing and coalescing

We route along an arbitrary map of slots. Several origins
can coalesce. We erase inactive slots first.
-/

def mask (A : Finset I) (X : Sheet I n) : Sheet I n :=
  fun i => if i ∈ A then X i else 0

lemma mask_eq {A : Finset I} {X : Sheet I n} (h : ∀ i, i ∉ A → X i = 0) :
    mask A X = X :=
  funext fun i => by by_cases hi : i ∈ A <;> simp [mask,hi,h]

section

variable [Fintype I] {J : Type}

def fiber (f : I → J) (j : J) := Finset.univ.filter (fun i => f i = j)

def route (f : I → J) (X : Sheet I n) : Sheet J n :=
  fun j => ∑ i, if f i = j then X i else 0

def collisionFree (f : I → J) (X : Sheet I n) (j : J) : Prop :=
  ∀ a, ∑ i ∈ fiber f j, (X i a).val = (route f X j a).val

lemma route_fiber (f : I → J) (X : Sheet I n) (j : J) :
    route f X j = ∑ i ∈ fiber f j, X i := (Finset.sum_filter ..).symm

@[simp] lemma mem_fiber {f : I → J} {j i} : i ∈ fiber f j ↔ f i = j := by simp [fiber]

lemma route_at {X : Sheet I n} {i a} (h : row X a = blade i) (f : I → J) :
    row (route f X) a = blade (f i) := by
  ext j
  have e (k) : X k a = blade i k := congrFun h k
  simp [row, route_fiber, e, blade, eq_comm]

lemma Active.route_active {A : Finset I} {B : Finset J} {X : Sheet I n}
    (h : Active A X) {f : I → J} (hf : ∀ i ∈ A, f i ∈ B) :
    Active B (route f X) := by
  intro a
  obtain ⟨i,hi,e⟩ := h a
  rw [route_at e, single_blade]
  exact hf i hi

lemma Active.free {A : Finset I} {X : Sheet I n} (h : Active A X)
    (f : I → J) (j) : collisionFree f X j := by
  intro a
  obtain ⟨i,_,e⟩ := h a
  change (∑ k ∈ fiber f j, (row X a k).val) = (row (route f X) a j).val
  rw [route_at e, e]
  simp [blade, apply_ite, eq_comm]

lemma fiber_identity [Fintype J] (f : I → J) {M : Type} [AddCommMonoid M] (g : J → I → M) :
    ∑ j, ∑ i ∈ fiber f j, g j i = ∑ i, g (f i) i := by
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

lemma active_of_route [Fintype J] {f : I → J} {A : Finset I} {B : Finset J} {X : Sheet I n}
    (hoff : ∀ i, i ∉ A → X i = 0) (hfree : ∀ j, collisionFree f X j)
    (h : Active B (route f X)) : Active A X := by
  intro a
  apply single_mk _ (fun i hi => congrFun (hoff i hi) a)
  unfold hammingWeight
  rw [← fiber_identity f (fun _ i => (X i a).val)]
  simp only [fun j => hfree j a]
  exact (h a).hammingWeight_eq

variable [LinearOrder I] [LinearOrder J]

def internal (f : I → J) (X : Sheet I n) (z : J) :=
  upper (fun i j => if f i = z ∧ f j = z then cross (X i) (X j) else 0)

def reversal (f : I → J) (p : Row I) := upper (fun i j => if f j < f i then p i * p j else 0)

lemma internal_congr {f : I → J} {X X' : Sheet I n} {z : J}
    (h : ∀ i, f i = z → X i = X' i) : internal f X z = internal f X' z := by
  apply upper_congr
  intro i j _
  split
  · rename_i e
    rw [h i e.1, h j e.2]
  · rfl

variable [Fintype J]

lemma sum_internal (f : I → J) (X : Sheet I n) :
    ∑ z, internal f X z = upper (fun i j => if f j = f i then cross (X i) (X j) else 0) := by
  unfold internal
  rw [← upper_sum]
  apply upper_congr
  intro i j _
  simp [ite_and]

omit [LinearOrder I] in
lemma braid_route (f : I → J) (X : Sheet I n) :
    braid (route f X) = ∑ i, ∑ j, if f i < f j then cross (X i) (X j) else 0 := by
  simp_rw [braid, upper, route, cross_sum_left, cross_sum_right]
  simp_rw [Finset.sum_comm (γ := J) (α := I)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (f i)]
  · simp [apply_ite]
    split <;> grind
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma Active.braid_route {A : Finset I} {X : Sheet I n} (h : Active A X) (f : I → J) :
    braid (route f X) + (∑ z, internal f X z) =
      braid X + reversal f (fun i => parity (X i)) := by
  rw [sum_internal, ExteriorCost.braid_route, sum_triangles]
  simp only [lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
  rw [← upper_add, braid, reversal, ← upper_add]
  refine upper_congr fun i j hij => ?_
  rcases lt_trichotomy (f i) (f j) with hl|he|hr
  · simp [hl,hl.not_gt,Ne.symm hl.ne]
  · simp [he]
  · simp [hr,hr.not_gt,hr.ne,h.cross_switch hij.ne]

end

/-! ### Exterior multiplication -/

/-- Slot/coordinate combination, only allowed if no overlap. -/
def Merge (x y z : Row I) : Prop := ∀ i, (x i).val + (y i).val = (z i).val

lemma Merge.add {x y z : Row I} (h : Merge x y z) : x + y = z := by
  ext i
  simpa using congrArg (Nat.cast (R := Bit)) (h i)

lemma Merge.hammingWeight_add [Fintype I] {x y z : Row I} (h : Merge x y z) :
    hammingWeight x + hammingWeight y = hammingWeight z := by simp [hammingWeight, ← Finset.sum_add_distrib, h _]

lemma Merge.flip {x y z : Row I} (h : Merge x y z) : Merge y x z :=
  fun i => by rw [add_comm,h]

lemma Merge.no_touch {x y z : Row I} (h : Merge x y z) (i : I) :
    x i = 0 ∨ y i = 0 := by
  have hi := h i
  generalize x i = a, y i = b, z i = c at *
  revert a b c
  decide

section

variable [Fintype I] [LinearOrder I]

def putSign (z x y : Row I) : ℂ := if Merge x y z then sign (cross x y) else 0

def wedge (u v : Row I → ℂ) (z : Row I) :=
  ∑ x, ∑ y, u x * v y * putSign z x y

def First (u : Row I → ℂ) : Prop := ∀ x, u x ≠ 0 → hammingWeight x = 1

lemma sign_flip {x y z : Row I} (h : Merge x y z) (hx : hammingWeight x = 1) (hy : hammingWeight y = 1) :
    sign (cross y x) = -sign (cross x y) := by
  rw [cross_swap, Finset.sum_eq_zero (fun i _ => mul_eq_zero.mpr (h.no_touch i)), add_zero, ← cast_hammingWeight, ← cast_hammingWeight, hx,hy]

  simp [sign_add]

lemma wedge_flip {u v : Row I → ℂ} (hu : First u) (hv : First v) (z) :
    wedge v u z = -wedge u v z := by
  unfold wedge
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hu' : u x = 0
  · simp [hu']
  by_cases hv' : v y = 0
  · simp [hv']
  by_cases h : Merge x y z
  · rw [putSign, putSign, ite_eq_left h.flip, ite_eq_left h, sign_flip h (hu x hu') (hv y hv')]
    ring
  · simp [putSign,h,show ¬Merge y x z from fun g => h g.flip]

lemma wedge_add_left (u u' v : Row I → ℂ) :
    wedge (u+u') v = wedge u v + wedge u' v := by
  ext; simp [wedge,add_mul,Finset.sum_add_distrib]

lemma wedge_add_right (v u u' : Row I → ℂ) :
    wedge v (u+u') = wedge v u + wedge v u' := by
  ext; simp [wedge,mul_add,add_mul,Finset.sum_add_distrib]

lemma wedge_sub_left (u u' v : Row I → ℂ) :
    wedge (u-u') v = wedge u v - wedge u' v := by
  ext; simp [wedge,sub_mul,Finset.sum_sub_distrib]

omit [LinearOrder I] in
lemma first_wave (A : Finset I) : First (wave A) :=
  fun _ hx => (wave_iff.mp hx).hammingWeight_eq

lemma wedge_self_wave (V : Finset I) : wedge (wave V) (wave V) = 0 := by
  ext z
  have h := wedge_flip (first_wave V) (first_wave V) z
  rw [Pi.zero_apply]
  linear_combination h / 2

omit [Fintype I] in
lemma single_union (A B : Finset I) (x : Row I) :
    Single (A ∪ B) x ↔ Single A x ∨ Single B x := by
  simp [Single, or_and_right, exists_or]

omit [LinearOrder I] [Fintype I] in
lemma Single.not_other {A B : Finset I} {x} (hx : Single A x) (hd : Disjoint A B) :
    ¬Single B x := by
  obtain ⟨i,hi,rfl⟩ := hx
  simpa using (Finset.disjoint_left.mp hd hi)

omit [Fintype I] in
lemma wave_union {A B : Finset I} (h : Disjoint A B) :
    wave (A ∪ B) = wave A + wave B := by
  ext x
  by_cases hx : Single A x
  · simp [wave,single_union,hx,hx.not_other h]
  · simp [wave,single_union,hx]

lemma wedge_shear {A V B : Finset I} (hAB : Disjoint A B) (hVB : Disjoint V B) :
    wedge (wave A - wave V) (wave (V ∪ B)) =
      wedge (wave (A ∪ B)) (wave V) + wedge (wave A) (wave B) := by
  rw [wave_union hVB, wave_union hAB, wedge_sub_left, wedge_add_right, wedge_add_right,
    wedge_self_wave, zero_add, wedge_add_left]
  ext z
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [wedge_flip (first_wave B) (first_wave V)]
  ring

def count (V : Finset I) (x : Row I) : ℕ := ∑ i ∈ V, (x i).val

omit [Fintype I] in
lemma count_blade (V : Finset I) (i : I) : count V (blade i) = if i ∈ V then 1 else 0 := by
  by_cases h : i ∈ V
  · rw [ite_eq_left h, count, Finset.sum_eq_single_of_mem i h]
    · simp
    · intro j _ hj; simp [blade_other hj]
  · simp [count, blade, apply_ite, h]

omit [Fintype I] in
lemma signed_wave {A V : Finset I} (h : Disjoint A V) (x) :
    (wave A - wave V) x = sign (count V x) * wave (A ∪ V) x := by
  by_cases hx : Single (A ∪ V) x
  · obtain ⟨i,hi,rfl⟩ := hx
    rcases Finset.mem_union.mp hi with ha|hv
    · simp [wave,ha,count_blade,Finset.disjoint_left.mp h ha]
    · simp [wave,hv,count_blade,Finset.disjoint_left.mp h.symm hv]
  · have h' := not_or.mp (mt (single_union A V x).mpr hx)
    simp [wave,hx,h'.1,h'.2]

lemma first_signed {A V : Finset I} (h : Disjoint A V) : First (wave A - wave V) := by
  intro x hx
  rw [signed_wave h, mul_ne_zero_iff] at hx
  exact first_wave _ _ hx.2

def mark (V : Finset I) (Z : Sheet I n) : ℕ := ∑ i ∈ V, hammingWeight (Z i)

omit [LinearOrder I] [Fintype I] in
lemma mark_eq (V : Finset I) (Z : Sheet I n) :
    mark V Z = ∑ a, count V (row Z a) := Finset.sum_comm

lemma signed_twist {A V : Finset I} (h : Disjoint A V) (X : Sheet I n) :
    twist n (wave A - wave V) X = sign (mark V X) * twist n (wave (A ∪ V)) X := by
  simp_rw [twist, signed_wave h, Finset.prod_mul_distrib, mark_eq, Nat.cast_sum, sign_sum]
  ring

lemma count_of_wedge {A B : Finset I} {z} (h : wedge (wave A) (wave B) z ≠ 0) (V : Finset I) :
    ∃ i ∈ A, ∃ j ∈ B, count V z = (if i ∈ V then 1 else 0) + (if j ∈ V then 1 else 0) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [mul_ne_zero_iff, mul_ne_zero_iff, wave_iff, wave_iff] at hy
  rcases hy with ⟨⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,hs⟩
  have m : Merge (blade i) (blade j) z := by by_contra hm; exact hs (ite_eq_right hm)
  refine ⟨i,hi,j,hj,?_⟩
  rw [← count_blade, ← count_blade, count, count, count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => (m k).symm

lemma twist_face_aux (V : Finset I) (u v : Row I → ℂ)
    (hu : ∀ x, u x ≠ 0 → count V x = 1)
    (hv : ∀ x, v x ≠ 0 → count V x = 0) (Z : Sheet I n) :
    (twist n (u+v) Z ≠ 0 → mark V Z ≤ n) ∧
    twist n u Z = if mark V Z = n then twist n (u+v) Z else 0 := by
  by_cases hall : ∀ a, count V (row Z a) = 1
  · have hm : mark V Z = n := by simp [mark_eq, hall]
    have e (a) : v (row Z a) = 0 := by
      by_contra h; simpa [hall] using hv _ h
    simp [twist, hm, e]
  obtain ⟨b,hb⟩ := not_forall.mp hall
  have hz : twist n u Z = 0 := by
    by_contra hz
    exact hb (hu _ ((twist_iff ..).mp hz b))
  by_cases hx : twist n (u+v) Z = 0
  · simp [hz,hx]
  have hn (a) : count V (row Z a) ≤ 1 := by
    by_cases h : u (row Z a) = 0
    · rw [hv]
      · norm_num
      · simpa [h] using (twist_iff ..).mp hx a
    · exact (hu _ h).le
  have hlt : mark V Z < n := by
    calc
      _ = _ := mark_eq ..
      _ < ∑ _ : Fin n, 1 := Finset.sum_lt_sum (fun _ _ => hn _) ⟨b, by simp, (hn b).lt_of_ne hb⟩
      _ = _ := by simp
  exact ⟨fun _ => hlt.le, by rw [hz, ite_eq_right hlt.ne]⟩

lemma shear_face {A V B : Finset I} (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V)
    (Z : Sheet I n) :
    let W := wedge (wave A - wave V) (wave (V ∪ B))
    (twist n W Z ≠ 0 → mark V Z ≤ n) ∧
    twist n (wedge (wave (A ∪ B)) (wave V)) Z =
      if mark V Z = n then twist n W Z else 0 := by
  rw [wedge_shear hAB hBV.symm]
  apply twist_face_aux
  · intro x hx
    obtain ⟨i,hi,j,hj,e⟩ := count_of_wedge hx V
    have d : Disjoint (A ∪ B) V := Finset.disjoint_union_left.mpr ⟨hAV,hBV⟩
    rw [e, ite_eq_left hj, ite_eq_right (Finset.disjoint_left.mp d hi), zero_add]
  · intro x hx
    obtain ⟨i,hi,j,hj,e⟩ := count_of_wedge hx V
    rw [e, ite_eq_right (Finset.disjoint_left.mp hAV hi), ite_eq_right (Finset.disjoint_left.mp hBV hj)]

/-! ### The merger kernel -/

def fuse (X Y Z : Sheet I n) : ℂ :=
  ∏ i, if Merge (X i) (Y i) (Z i) then sign (cross (X i) (Y i)) else 0

omit [LinearOrder I] in
lemma fuse_iff (X Y Z : Sheet I n) :
    fuse X Y Z ≠ 0 ↔ ∀ i, Merge (X i) (Y i) (Z i) := by
  simp [fuse,Finset.prod_eq_zero_iff]

omit [LinearOrder I] in
lemma fuse_sign {X Y Z : Sheet I n} (m : ∀ i, Merge (X i) (Y i) (Z i)) :
    fuse X Y Z = sign (∑ i, cross (X i) (Y i)) := by simp [fuse,m,sign_sum]

def phaseBit (p q : Row I) := cross p q

def phased (u v : Row I → ℂ) (P : Sheet I n × Sheet I n) :=
  sign (cross (1 : Col n) 1 +
      phaseBit (fun i => parity (P.1 i)) (fun i => parity (P.2 i))) *
    (twist n u P.1 * twist n v P.2)

lemma phased_iff (u v : Row I → ℂ) (X Y : Sheet I n) :
    phased u v (X,Y) ≠ 0 ↔ twist n u X ≠ 0 ∧ twist n v Y ≠ 0 := by
  rw [phased, mul_ne_zero_iff, and_iff_right (sign_ne_zero _), mul_ne_zero_iff]

omit [LinearOrder I] in
lemma First.sum_eq {u : Row I → ℂ} (hu : First u) {X : Sheet I n}
    (hx : ∏ a, u (row X a) ≠ 0) : ∑ i, X i = 1 := by
  refine Active.sum_eq (A := Finset.univ) (fun a => single_mk (hu _ ?_) (by simp))
  exact Finset.prod_ne_zero_iff.mp hx _ (Finset.mem_univ a)

lemma phased_mul_fuse {u v : Row I → ℂ} (hu : First u) (hv : First v)
    (X Y Z : Sheet I n) :
    sign (braid Z) * (∏ a, u (row X a) * v (row Y a) * putSign (row Z a) (row X a) (row Y a))
      = phased u v (X,Y) * fuse X Y Z := by
  simp only [Finset.prod_mul_distrib, phased, twist]
  by_cases hx : ∏ a, u (row X a) = 0
  · simp [hx]
  by_cases hy : ∏ a, v (row Y a) = 0
  · simp [hy]
  by_cases hm : ∀ a, Merge (row X a) (row Y a) (row Z a)
  · have he : ∀ i, Merge (X i) (Y i) (Z i) := fun i a => hm a i
    have e : X + Y = Z := funext (fun i => (he i).add)
    have h := braid_add X Y
    rw [hu.sum_eq hx, hv.sum_eq hy, e] at h
    simp only [putSign, hm, ↓reduceIte, ← sign_sum, fuse_sign he]
    rw [mul_left_comm, ← sign_add, h]
    simp only [sign_add, phaseBit]
    ring
  · have hf : fuse X Y Z = 0 := by
      by_contra hf
      exact hm (fun a i => (fuse_iff ..).mp hf i a)
    obtain ⟨a,ha⟩ := not_forall.mp hm
    rw [hf, Finset.prod_eq_zero (f := fun a => putSign (row Z a) (row X a) (row Y a))
      (Finset.mem_univ a) (ite_eq_right ha)]
    ring

lemma prod_sum_sheet (f : Fin n → Row I → ℂ) :
    (∏ a, ∑ x, f a x) = ∑ X : Sheet I n, ∏ a, f a (row X a) :=
  (Fintype.prod_sum f).trans ((Equiv.piComm (fun _ : I => fun _ : Fin n => Bit)).sum_comp
    (fun x => ∏ a, f a (x a))).symm

lemma twist_wedge {u v : Row I → ℂ} (hu : First u) (hv : First v) (Z : Sheet I n) :
    twist n (wedge u v) Z = ∑ P, phased u v P * fuse P.1 P.2 Z := by
  rw [Fintype.sum_prod_type]
  unfold twist wedge
  simp_rw [prod_sum_sheet, Finset.mul_sum, phased_mul_fuse hu hv]

def unzip (A : Finset I) (Z : Sheet I n) := (mask A Z, mask Aᶜ Z)

lemma unzip_merge (A : Finset I) (Z : Sheet I n) (i) :
    Merge ((unzip A Z).1 i) ((unzip A Z).2 i) (Z i) := by
  intro a
  by_cases h : i ∈ A <;> simp [unzip,mask,h]

lemma fuse_unzip (A : Finset I) (Z : Sheet I n) :
    fuse (unzip A Z).1 (unzip A Z).2 Z = 1 := by
  rw [fuse_sign (unzip_merge A Z), Finset.sum_eq_zero, sign_zero]
  intro i _
  by_cases h : i ∈ A <;> simp [unzip,mask,h]

lemma unzip_sum {A V : Finset I} (hd : Disjoint A V) {X Y : Sheet I n}
    (hx : Active A X) (hy : Active V Y) :
    unzip A (X+Y) = (X,Y) := by
  ext i a <;> by_cases h : i ∈ A
  all_goals first
    | simp [unzip,mask,h,hx.off h]
    | simp [unzip,mask,h,hy.off (Finset.disjoint_left.mp hd h)]

lemma unzip_phased {A V : Finset I} (hd : Disjoint A V) {X Y : Sheet I n}
    (h : phased (wave A) (wave V) (X,Y) ≠ 0) : unzip A (X+Y) = (X,Y) :=
  unzip_sum hd ((twist_wave_iff ..).mp ((phased_iff ..).mp h).1)
    ((twist_wave_iff ..).mp ((phased_iff ..).mp h).2)

lemma twist_unzip {A V : Finset I} (hd : Disjoint A V) (Z : Sheet I n) :
    twist n (wedge (wave A) (wave V)) Z =
      phased (wave A) (wave V) (unzip A Z) := by
  rw [twist_wedge (first_wave _) (first_wave _), Finset.sum_eq_single (unzip A Z),
    fuse_unzip, mul_one]
  · rintro ⟨X,Y⟩ _ hne
    by_contra h
    rw [← Ne.eq_def, mul_ne_zero_iff, fuse_iff] at h
    have e : X + Y = Z := funext fun i => (h.2 i).add
    exact hne (by rw [← e, unzip_phased hd h.1])
  · simp

lemma twist_push {A V : Finset I} (hd : Disjoint A V) (P : Sheet I n × Sheet I n) :
    phased (wave A) (wave V) P =
      ∑ Z, twist n (wedge (wave A) (wave V)) Z *
        (if unzip A Z = P then 1 else (0:ℂ)) := by
  obtain ⟨X,Y⟩ := P
  rw [Finset.sum_eq_single (X+Y)]
  · split
    · rename_i e
      rw [mul_one, twist_unzip hd, e]
    · rename_i h
      rw [mul_zero]
      by_contra he
      exact h (unzip_phased hd he)
  · intro Z _ h
    rw [ite_eq_right, mul_zero]
    intro e
    have m := unzip_merge A Z
    rw [e] at m
    exact h (funext fun i => (m i).add.symm)
  · simp

lemma wedge_disjoint_ne_zero {A V : Finset I} (hd : Disjoint A V)
    (hA : A.Nonempty) (hV : V.Nonempty) (n : ℕ) :
    twist n (wedge (wave A) (wave V)) ≠ 0 := by
  obtain ⟨X,hX⟩ := Function.ne_iff.mp (twist_ne_zero n (wave_ne_zero hA))
  obtain ⟨Y,hY⟩ := Function.ne_iff.mp (twist_ne_zero n (wave_ne_zero hV))
  have hp := (phased_iff ..).mpr ⟨hX,hY⟩
  exact Function.ne_iff.mpr ⟨X+Y, by rw [twist_unzip hd, unzip_phased hd hp]; exact hp⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Configuration
section

/-!
# Cost per mode of an exterior tensor

For a tight conic profile, every ultrafilter limit of the cost per mode satisfies the
configuration price laws. Uniqueness gives convergence, with an explicit logistic integral for
three sites.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

open Logistic

section General

variable (v : Profile)
variable {Y : Type} [Fintype Y] [Nonempty Y]
  {L : Layout Plane Y} {s : Y → ℝ} {T U : Y → ℂ}
  {B : Finset Plane}
  {K : Type} [Fintype K]

lemma fee_spot (hs : IsScore L s) (hne : T ≠ 0)
    (i : Y) (ht : ∀ y, T y ≠ 0 → y = i) :
    fee v L T s = s i := by
  have hp : L.Pure T := ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).congr (by
    intro y
    simp only [id_eq, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [h]
    · exact (not_ne_iff.mp fun hy => h (ht y hy)).symm)
  rw [fee_congr v hs (.const _ (s i)) (fun y hy => congrArg s (ht y hy)),
    fee_const _ _ hne, le_antisymm (v.le_one hp) (v.one_le L hne), log_one, zero_add]

lemma fee_lower (L : Layout Plane Y) (s : Y → ℝ)
    (y) (hy : T y ≠ 0) :
    s y ≤ fee v L T s := by
  simpa only [fee, log_exp] using log_le_log (exp_pos _) (entry_le_rate v L T s y hy)

lemma fee_upper (hs : IsScore L s) (hL : L.supp ⊆ B) (hne : T ≠ 0)
    {b : ℝ} (h : ∀ y, T y ≠ 0 → s y ≤ b) :
    fee v L T s ≤ b + v.overhead B * log (Fintype.card Y) := by
  let D (i y) := if i = y then T i else 0
  have e : ∑ i, D i = T := by ext y; simp [D]
  rw [← e]
  refine fee_sum hs hL D (e.symm ▸ hne) (fun i hi => ?_)
  rw [fee_spot v hs hi i (by simp [D])]
  exact h i fun hh => hi (by ext; simp [D,hh])

lemma fee_diag (hs : IsScore L s) (hL : L.supp ⊆ B) (hd : 0 < v.overhead B)
    (d : K → Y) (hi : Function.Injective d)
    (hr : ∀ y, T y ≠ 0 ↔ ∃ k, d k = y)
    (hb : ∀ a ∈ B, ∀ i j, L.rel a (d i) (d j) → i = j) :
    fee v L T s = v.overhead B * log (∑ i, exp (s (d i) / v.overhead B)) := by
  let D (i y) := if d i = y then T y else 0
  have e : ∑ i, D i = T := by
    ext y
    by_cases hy : T y = 0
    · simp [D,hy]
    obtain ⟨i,rfl⟩ := (hr y).mp hy
    simp [D,hi.eq_iff]
  have hspot (i y) (h : D i y ≠ 0) : y = d i := by simp [D] at h; exact h.1.symm
  have hn (i) : D i ≠ 0 := by
    intro h
    exact (hr _).mpr ⟨i,rfl⟩ (by simpa [D] using congrFun h (d i))
  rw [← e, fee_direct hs hL hd ?_ hn]
  · simp_rw [fee_spot v hs (hn _) _ (hspot _)]
  intro a ha i j x y hh hx hy
  exact hb a ha i j (by rwa [← hspot i x hx, ← hspot j y hy])

/-- Multiplying by an arbitrary lookup function of local reports is cheap if the
report alphabet is cheap (no extra powers). -/
lemma fee_lookup (hs : IsScore L s) (hL : L.supp ⊆ B)
    {D : Layout Plane K} {f : Y → K} (hf : L.Local D f) (g : K → ℂ)
    (he : ∀ y, U y = T y * g (f y)) (hu : U ≠ 0) :
    fee v L U s ≤ fee v L T s + v.overhead B * log (Fintype.card K) := by
  let w (i) (y) := g i * if i = f y then 1 else 0
  have e : ∑ i, T * w i = U := by ext y; simp [w, he]
  rw [← e]
  refine fee_sum hs hL _ (by rwa [e]) (fun i hi =>
    fee_of_rate_le hi (rate_mask v L T s ((L.pure_const (g i)).mul
      (Layout.pure_eq (L.local_const D i) hf))))

lemma fee_invol (L : Layout Plane Y) (s : Y → ℝ) {m : Y → ℂ}
    (hp : L.Pure m) (hi : ∀ y, m y * m y = 1) (h : ∀ y, T y = U y * m y) :
    fee v L T s = fee v L U s := by
  apply congrArg log
  rw [show T = U * m from funext h]
  exact le_antisymm (rate_mask v L U s hp) (by
    have he : U * m * m = U := by ext; simp [mul_assoc, hi]
    simpa only [he] using rate_mask v L (U * m) s hp)

end General

variable {n : ℕ} {I : Type} [Fintype I]

section

/-- Placing slots. -/
def slots (p : I → Pos) (Y : Type) : Layout Plane (I → Y) :=
  Layout.pi (fun i => Layout.atom (p i).1 Y)

abbrev placed (p : I → Pos) (n : ℕ) := slots p (Col n)

def deck (p : I → Pos) := Finset.univ.image (fun i => (p i).1)

def charges (p : I → Pos) (X : Sheet I n) := ∑ i, (p i).2 * (hammingWeight (X i) : ℝ)

lemma slots_supp (p : I → Pos) (Y) :
    (slots p Y).supp ⊆ deck p :=
  (Layout.supp_pi _).trans (iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (singleton_subset_iff.mpr (by simp [deck])))

lemma slot_score {S : Type} (p : I → Pos) (d : I → S) (n : ℕ) :
    IsScore (Layout.pi (fun i => Layout.atom (d i) (Col n))) (charges p) :=
  IsScore.pi (fun i => IsScore.atom _ (fun x => (p i).2 * (hammingWeight x : ℝ)))

lemma charge_score (p : I → Pos) (n : ℕ) : IsScore (placed p n) (charges p) :=
  slot_score p _ n

def report (X : Sheet I n) : Row I := fun i => parity (X i)

omit [Fintype I] in
lemma report_local (p : I → Pos) (n : ℕ) :
    (placed p n).Local (slots p Bit) report :=
  fun _ _ _ h i e => congrArg parity (h i e)

end

variable [LinearOrder I]

def sheetFee (v : Profile) (p : I → Pos) (A : Finset I) (n : ℕ) :=
  fee v (placed p n) (twist n (wave A)) (charges p)

lemma sheet_sublinear {v : Profile} (hv : Conic v) (p q : I → Pos) (A : Finset I) (n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sheetFee v (fun i => a • p i + b • q i) A n ≤
      a * sheetFee v p A n + b * sheetFee v q A n := by
  have e := hv.fee_joint (slot_score p id n) (slot_score q id n)
    (twist n (wave A)) (fun i => (p i).1) (fun i => (q i).1) ha hb
  simp only [Layout.map_pi, Layout.map_atom] at e
  have hc : charges (fun i => a • p i + b • q i) =
      (fun X : Sheet I n => a * charges p X + b * charges q X) := by
    ext
    simp [charges,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  rw [sheetFee, hc]
  exact e

lemma sheet_shift {v : Profile} (hv : Conic v) (p : I → Pos) {A : Finset I} (ha : A.Nonempty)
    (z : Pos) (n) :
    sheetFee v (fun i => p i + z) A n = sheetFee v p A n + z.2 * n := by
  have e := hv.fee_translate (slot_score p id n) (twist n (wave A)) (fun i => (p i).1) z.1
  simp only [Layout.map_pi,Layout.map_atom] at e
  change fee v (placed (fun i => p i + z) n) _ _ = sheetFee v p A n at e
  rw [← e, ← fee_shift _ _ (twist_ne_zero n (wave_ne_zero ha))]
  refine fee_congr _ (charge_score _ n) ((slot_score p _ n).add (.const _ _)) (fun X hx => ?_)
  have h := ((twist_wave_iff _ _).mp hx).sum_hammingWeight
  simp only [charges, Prod.snd_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, h]

lemma sheet_bounds (v : Profile) (p : I → Pos) {A : Finset I} (ha : A.Nonempty) :
    ∃ c d : ℝ, ∀ n : ℕ, sheetFee v p A n ∈ Icc (c*n) (d*n) := by
  obtain ⟨c,hc⟩ := (finite_range (fun i => (p i).2)).bddBelow
  obtain ⟨d,hd⟩ := (finite_range (fun i => (p i).2)).bddAbove
  refine ⟨c, d + v.overhead (deck p) * (Fintype.card I * log 2), fun n => ?_⟩
  have hx (X : Sheet I n) (h : twist n (wave A) X ≠ 0) (r : ℝ) :
      r*n = ∑ i, r * hammingWeight (X i) := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, ((twist_wave_iff _ _).mp h).sum_hammingWeight]
  have hn := twist_ne_zero n (wave_ne_zero ha)
  constructor
  · obtain ⟨X,hX⟩ := Function.ne_iff.mp hn
    rw [hx X hX]
    exact le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hc (mem_range_self i)) (by positivity))
        (fee_lower v _ (charges p) X hX)
  · refine (fee_upper v (charge_score p n) (slots_supp _ _) hn (b := d*n) (fun X h => ?_)).trans_eq ?_
    · rw [hx X h]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd (mem_range_self i))
        (by positivity)
    · simp [Col,Row,Bit,log_pow]; ring

section Routing

variable {J : Type} [Fintype J] [LinearOrder J]
  {p : I → Pos} {q : J → Pos} {A : Finset I} {B : Finset J} {f : I → J}

omit [Fintype I] [LinearOrder I] in
lemma mask_local (p : I → Pos) (A : Finset I) (n) :
    (placed p n).Local (placed p n) (mask A) := by
  intro a _ _ h i ha
  simp [mask,h i ha]

omit [LinearOrder I] [LinearOrder J] in
lemma Active.charges_route (he : ∀ i ∈ A, p i = q (f i)) {X : Sheet I n} (hx : Active A X) :
    charges p X = charges q (route f X) := by
  have e (j) : hammingWeight (route f X j) = ∑ i ∈ fiber f j, hammingWeight (X i) := by
    simp_rw [hammingWeight, ← hx.free f j _]
    rw [Finset.sum_comm]
  rw [charges,charges]
  simp_rw [e, Nat.cast_sum, Finset.mul_sum]
  rw [fiber_identity f (fun j i => (q j).2 * hammingWeight (X i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ A
  · rw [he i hi]
  · simp [hx.off hi]

lemma route_realize (he : ∀ i ∈ A, p i = q (f i)) (hf : ∀ i ∈ A, f i ∈ B)
    (v : Profile) (n : ℕ) :
    rate v (placed p n) (fun X => twist n (wave A) X * sign (reversal f (report X))) (charges p) ≤
      rate v (placed q n) (twist n (wave B)) (charges q) := by
  have sync {j : J} {X Y} (h : (placed p n).rel (q j).1 X Y) (i) (hi : f i = j) :
      mask A X i = mask A Y i := by
    unfold mask
    split_ifs with hi'
    · exact h i (by rw [he i hi', hi])
    · rfl
  have hl : (placed p n).Local (placed q n) (fun X => route f (mask A X)) := by
    rintro _ X Y h j rfl
    dsimp only
    rw [route_fiber,route_fiber]
    exact Finset.sum_congr rfl fun i hi => sync h i (mem_fiber.mp hi)
  have hp : (placed p n).Pure (fun X => ∏ j, if collisionFree f (mask A X) j then
      sign (internal f (mask A X) j) else 0) := by
    refine Layout.pure_prod (fun j _ => Layout.At.pure (s := (q j).1) ?_)
    intro X Y h
    have e (a) : ∑ i ∈ fiber f j, (mask A X i a).val = ∑ i ∈ fiber f j, (mask A Y i a).val :=
      Finset.sum_congr rfl fun i hi => by rw [sync h i (mem_fiber.mp hi)]
    unfold collisionFree
    simp only [internal_congr (sync h), e, hl _ h j rfl]
    split_ifs <;> rfl
  refine rate_pull_mul v (charge_score q n) hl
    ((Layout.pure_eq (mask_local p A n) (placed p n).local_id).mul hp) ?_ ?_
  · intro X
    simp only [id_eq]
    by_cases hx : Active A X
    · simp [mask_eq (fun _ => hx.off), hx.free, hx.twist_eq,
        (hx.route_active hf).twist_eq, ← sign_sum, ← sign_add, hx.braid_route]
      rfl
    rw [not_ne_iff.mp (mt (twist_wave_iff A X).mp hx), zero_mul]
    split_ifs with hm
    · rw [hm, one_mul]
      symm
      by_contra h
      obtain ⟨ht,h⟩ := mul_ne_zero_iff.mp h
      refine hx (active_of_route ?_ ?_ ((twist_wave_iff B _).mp ht))
      · intro i hi
        rw [← hm]
        simp [mask,hi]
      · simpa [Finset.prod_ne_zero_iff] using h
    · simp
  intro X h
  have hx := (twist_wave_iff _ _).mp (left_ne_zero_of_mul h)
  rw [mask_eq (fun _ => hx.off)]
  exact (hx.charges_route he).le

lemma sheet_mono (v : Profile) (ha : A.Nonempty) (h : A.image p ⊆ B.image q) :
    ∃ c : ℝ, ∀ n, sheetFee v p A n ≤ sheetFee v q B n + c := by
  have hh (i) (hi : i ∈ A) : ∃ j, p i = q j ∧ j ∈ B := by
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem p hi))
    exact ⟨j,e.symm,hj⟩
  have : Nonempty J := ⟨(hh _ ha.choose_spec).choose⟩
  choose! f he hf using hh
  refine ⟨v.overhead (deck p) * log (Fintype.card (Row I)), fun n => ?_⟩
  let T := twist n (wave A)
  let g := fun p => sign (reversal f p)
  let U := fun X => T X * g (report X)
  have e (X) : T X = U X * g (report X) := by simp [U,g,mul_assoc]
  have ht := twist_ne_zero n (wave_ne_zero ha)
  have hu : U ≠ 0 := fun hh => ht (funext fun X => (e X).trans (by rw [hh]; simp))
  exact (fee_lookup v (charge_score p n) (slots_supp _ _) (report_local p n) g e ht).trans
    (add_le_add (fee_of_rate_le hu (route_realize he hf v n)) le_rfl)

end Routing

section Wedge

variable (v : Profile) (p : I → Pos) (n : ℕ)
  {s t : Row I → ℂ} {A V B : Finset I}

omit [LinearOrder I] in
lemma charges_merge {n} {X Y Z : Sheet I n} (h : ∀ i, Merge (X i) (Y i) (Z i)) :
    charges p X + charges p Y = charges p Z := by
  rw [charges, charges, charges, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← (h i).hammingWeight_add,Nat.cast_add,mul_add]

lemma wedge_le (hs : First s) (ht : First t) :
    rate v (placed p n) (twist n (wedge s t)) (charges p) ≤
      rate v ((placed p n).prod (placed p n)) (phased s t)
        (fun P => charges p P.1 + charges p P.2) := by
  refine rate_kernel v ((charge_score p n).prod (charge_score p n))
    (K := fun x => fuse x.1.1 x.1.2 x.2) ?_ (twist_wedge hs ht)
    (fun _ _ _ h => (charges_merge p ((fuse_iff ..).mp h)).ge)
  unfold fuse
  refine Layout.pure_prod (fun i _ => Layout.At.pure (s := (p i).1) ?_)
  intro x y h
  simp [h.1.1 i rfl,h.1.2 i rfl,h.2 i rfl]

lemma le_wedge (hd : Disjoint A V) :
    rate v ((placed p n).prod (placed p n)) (phased (wave A) (wave V))
        (fun P => charges p P.1 + charges p P.2) ≤
      rate v (placed p n) (twist n (wedge (wave A) (wave V))) (charges p) :=
  rate_push v ((mask_local p A n).prod (mask_local p _ n)) (charge_score p n) (twist_push hd)
    (fun Z _ => (charges_merge p (unzip_merge A Z)).le)

lemma wedge_face (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V) :
    rate v (placed p n) (twist n (wedge (wave (A ∪ B)) (wave V))) (charges p) ≤
      rate v (placed p n)
        (twist n (wedge (wave A - wave V) (wave (V ∪ B)))) (charges p) := by
  have hd : IsScore (placed p n) (fun Z => mark V Z - (n : ℝ)) := by
    simp_rw [mark,Nat.cast_sum]
    exact (IsScore.finset_sum (L := placed p n) (t := fun i Z => hammingWeight (Z i)) (fun i _ => IsScore.of_at (a := (p i).1)
      (fun _ _ h => congrArg (fun x => (hammingWeight x : ℝ)) (h i rfl)))).sub (.const _ _)
  refine rate_face _ (charge_score p n) hd (fun Z h => sub_nonpos.mpr ?_) (fun Z => ?_)
  · exact_mod_cast (shear_face hAB hAV hBV Z).1 h
  · rw [(shear_face hAB hAV hBV Z).2]
    simp [sub_eq_zero]

def phaseFee (s t : Row I → ℂ) :=
  fee v ((placed p n).prod (placed p n)) (phased s t)
    (fun P => charges p P.1 + charges p P.2)

def phaseErr := v.overhead (deck p) * log (Fintype.card (Row I × Row I))

lemma phased_nonzero (hs : s ≠ 0) (ht : t ≠ 0) :
    (phased (n := n) s t) ≠ 0 ∧ tmul (twist n s) (twist n t) ≠ 0 := by
  obtain ⟨X,hX⟩ := Function.ne_iff.mp (twist_ne_zero n hs)
  obtain ⟨Y,hY⟩ := Function.ne_iff.mp (twist_ne_zero n ht)
  exact ⟨Function.ne_iff.mpr ⟨(X,Y),(phased_iff ..).mpr ⟨hX,hY⟩⟩,
    Function.ne_iff.mpr ⟨(X,Y),mul_ne_zero hX hY⟩⟩

lemma phase_compare (hs : s ≠ 0) (ht : t ≠ 0) :
    |phaseFee v p n s t - (fee v (placed p n) (twist n s) (charges p) +
      fee v (placed p n) (twist n t) (charges p))| ≤ phaseErr v p := by
  rw [← fee_mul v (charge_score p n) (charge_score p n) (twist_ne_zero n hs) (twist_ne_zero n ht)]
  let g (P : Row I × Row I) := sign (cross (1 : Col n) 1 + phaseBit P.1 P.2)
  let f (P : Sheet I n × Sheet I n) := (report P.1, report P.2)
  let L := placed p n
  have hf : (L.prod L).Local ((slots p Bit).prod (slots p Bit)) f :=
    fun a _ _ h => ⟨report_local p n a h.1, report_local p n a h.2⟩
  have hL : (L.prod L).supp ⊆ deck p := (L.supp_prod L).trans
    (union_subset (slots_supp _ _) (slots_supp _ _))
  have hq := (charge_score p n).prod (charge_score p n)
  have e (P) : phased s t P = tmul (twist n s) (twist n t) P * g (f P) := mul_comm _ _
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (fee_lookup v hq hL hf g e (phased_nonzero n hs ht).1),
    sub_le_iff_le_add'.mpr (fee_lookup v hq hL hf g (fun P => ?_) (phased_nonzero n hs ht).2)⟩
  rw [e]
  simp [mul_assoc,g]

lemma signed_compare (hd : Disjoint A V) :
    fee v (placed p n) (twist n (wave A - wave V)) (charges p) =
      sheetFee v p (A ∪ V) n := by
  have hp : (placed p n).Pure (fun Z => sign (mark V Z)) := by
    simp_rw [mark,Nat.cast_sum,sign_sum]
    exact Layout.pure_prod (fun i _ => Layout.At.pure (s := (p i).1)
      (fun _ _ h => congrArg (fun x => sign (hammingWeight x)) (h i rfl)))
  exact fee_invol _ _ _ hp (fun _ => sign_sign _) (fun X =>
    (signed_twist hd X).trans (mul_comm _ _))

lemma sheet_shear (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V)
    (ha : A.Nonempty) (hv : V.Nonempty) :
    ∃ c : ℝ, ∀ n, sheetFee v p (A ∪ B) n + sheetFee v p V n ≤
      sheetFee v p (A ∪ V) n + sheetFee v p (V ∪ B) n + c := by
  refine ⟨2 * phaseErr v p, fun n => ?_⟩
  have hu : wave A - wave V ≠ 0 := by
    obtain ⟨i,hi⟩ := ha
    exact Function.ne_iff.mpr ⟨blade i, by simp [wave,hi, Finset.disjoint_left.mp hAV hi]⟩
  have hr := abs_le.mp (phase_compare v p n hu
    (wave_ne_zero (hv.mono (Finset.subset_union_left (s₂ := B)))))
  have ha' := wave_ne_zero (ha.mono (Finset.subset_union_left (s₂ := B)))
  have hv' := wave_ne_zero hv
  have hm : phaseFee v p n (wave (A ∪ B)) (wave V) ≤
      phaseFee v p n (wave A - wave V) (wave (V ∪ B)) :=
    fee_of_rate_le (phased_nonzero n ha' hv').1 <|
      (le_wedge v p n (Finset.disjoint_union_left.mpr ⟨hAV,hBV⟩)).trans <|
        (wedge_face v p n hAB hAV hBV).trans <|
          wedge_le v p n (first_signed hAV) (first_wave _)
  rw [← signed_compare v p n hAV]
  unfold sheetFee
  linarith only [(abs_le.mp (phase_compare v p n ha' hv')).1, hm, hr.2]

end Wedge

section Pair

def duoSheet (x : Col n) : Sheet (Fin 2) n := ![x,1+x]

lemma duo_active (x : Col n) : Active Finset.univ (duoSheet x) := by
  intro a
  apply single_mk _ (by simp)
  simp [hammingWeight,Fin.sum_univ_two,row,duoSheet]
  rcases cases_bit (x a) with h|h <;> simp [h,bit_double]

lemma hammingWeight_le (x : Col n) : hammingWeight x ≤ n := by
  have h := (duo_active x).sum_hammingWeight
  simp [Fin.sum_univ_two,duoSheet] at h
  omega

lemma duo_range (X : Sheet (Fin 2) n) :
    twist n (wave Finset.univ) X ≠ 0 ↔ ∃ x, duoSheet x = X := by
  rw [twist_wave_iff]
  refine ⟨fun h => ⟨X 0, ?_⟩, by rintro ⟨x,rfl⟩; exact duo_active _⟩
  ext i a
  fin_cases i
  · rfl
  change 1 + X 0 a = X 1 a
  have e := congrFun h.sum_eq a
  simp [Fin.sum_univ_two] at e
  rw [← e, add_right_comm, bit_double, zero_add]

lemma duo_charge (p : Pos) (X : Sheet (Fin 2) n) :
    charges ![p,0] X = p.2 * hammingWeight (X 0) := by simp [charges,Fin.sum_univ_two]

lemma sum_bit {M : Type} [AddCommMonoid M] (f : Bit → M) :
    ∑ x, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset Bit) = {0,1} from by decide]
  simp

lemma sum_col_exp (n : ℕ) (s d : ℝ) :
    ∑ x : Col n, exp (s * hammingWeight x / d) = (1 + exp (s / d))^n := by
  simp_rw [hammingWeight,Nat.cast_sum,Finset.mul_sum,Finset.sum_div,exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Bit) => exp (s * x.val / d))]
  simp only [sum_bit,val_one]
  simp

lemma sheet_pair {v : Profile} (hv : v.Tight) (p : Pos) (n : ℕ) :
    sheetFee v ![p,0] Finset.univ n = duo p * n := by
  obtain ⟨x,s⟩ := p
  have hL : (placed ![(x,s),0] n).supp ⊆ ({x,0} : Finset Plane) := by
    refine (slots_supp _ _).trans (fun a ha => ?_)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    fin_cases i <;> simp
  have e : v.overhead {x,0} = ‖x‖ := by rw [hv,dist_zero_right]
  have hl (y : Col n) := fee_lower v (placed ![(x,s),0] n) (charges ![(x,s),0]) (duoSheet y)
    ((duo_range _).mpr ⟨y,rfl⟩)
  simp only [duo_charge] at hl
  unfold sheetFee
  by_cases hx : x = 0
  · subst x
    rw [duo_zero]
    apply le_antisymm
    · have hb := fee_upper v (charge_score _ n) hL
        (twist_ne_zero n (wave_ne_zero Finset.univ_nonempty)) (b := max 0 s * n)
        (fun X _ => by
          rw [duo_charge]
          exact mul_le_mul (le_max_right ..) (by exact_mod_cast hammingWeight_le _) (by positivity) (le_max_left ..))
      rwa [e,norm_zero,zero_mul,add_zero] at hb
    · cases le_total 0 s with
      | inl h => rw [max_eq_right h]; simpa [duoSheet] using hl 1
      | inr h => rw [max_eq_left h]; simpa [duoSheet] using hl 0
  have hinj : Function.Injective (duoSheet (n:=n)) := fun _ _ he => congrFun he 0
  rw [duo_nz hx, fee_diag v (charge_score _ n) hL
    (by rw [e]; exact norm_pos_iff.mpr hx) duoSheet hinj duo_range ?_, e]
  · simp [duo_charge,duoSheet,sum_col_exp,log_pow]
    ring
  · intro a ha i j hij
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hij 0 rfl
    · exact add_left_cancel (show 1+i = 1+j from hij 1 rfl)

end Pair

namespace Config

variable {v : Profile} {U : Ultrafilter ℕ}

def Slope (U : Ultrafilter ℕ) (g : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n => g n / n) U (𝓝 x)

namespace Slope

variable {f g : ℕ → ℝ} {x y : ℝ}

lemma add (hf : Slope U f x) (hg : Slope U g y) :
    Slope U (fun n => f n + g n) (x+y) := by
  simp_rw [Slope,add_div]
  exact Tendsto.add hf hg

lemma mul (hf : Slope U f x) (a : ℝ) :
    Slope U (fun n => a * f n) (a*x) := by
  simp_rw [Slope,mul_div_assoc]
  exact Tendsto.const_mul _ hf

lemma le (hf : Slope U f x) (hg : Slope U g y) (h : ∀ n, f n ≤ g n) : x ≤ y :=
  le_of_tendsto_of_tendsto' hf hg fun n => div_le_div_of_nonneg_right (h n) (by positivity)

lemma bounded (hf : Slope U f x) (hg : Slope U g y) (hU : (U : Filter ℕ) ≤ atTop)
    (h : ∃ c : ℝ, ∀ n, f n ≤ g n + c) : x ≤ y := by
  obtain ⟨c,h⟩ := h
  have hc : Slope U (fun _ => c) 0 :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.mono_left hU)
  simpa using hf.le (hg.add hc) h

lemma eq (hf : Slope U f x) (hg : Slope U g y) (h : ∀ n, f n = g n) : x = y :=
  tendsto_nhds_unique (funext h ▸ hf : Slope U g x) hg

lemma line (hU : (U : Filter ℕ) ≤ atTop) (c : ℝ) :
    Slope U (fun n => c * n) c := by
  apply tendsto_nhds_of_eventually_eq
  apply hU
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_right₀ _ (by positivity)

lemma exists_sheet (hU : (U : Filter ℕ) ≤ atTop) (v : Profile) (p : I → Pos)
    {A : Finset I} (ha : A.Nonempty) : ∃ x, Slope U (sheetFee v p A) x := by
  obtain ⟨c,d,h⟩ := sheet_bounds v p ha
  have hs : ∀ᶠ n in (U : Filter ℕ), sheetFee v p A n / n ∈ Icc c d := by
    apply hU
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : 0 < (n : ℝ) := by positivity
    exact ⟨(le_div_iff₀ hpos).mpr (h n).1,(div_le_iff₀ hpos).mpr (h n).2⟩
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := c) (b := d)).ultrafilter_le_nhds'
    (U.map (fun n => sheetFee v p A n / n)) hs
  exact ⟨x,hx⟩

end Slope

def Schedules (U : Ultrafilter ℕ) (v : Profile) (ν : Finset Pos → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [LinearOrder I] (p : I → Pos) {A : Finset I}
    (_ : A.Nonempty) {P}, A.image p = P → Slope U (sheetFee v p A) (ν P)

abbrev orderOn (Y : Type) [Fintype Y] := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective

lemma image_univ (P : Finset Pos) :
    Finset.univ.image (fun x : P => x.val) = P := by ext; simp

lemma schedules_exists (hU : (U : Filter ℕ) ≤ atTop) (v : Profile) :
    ∃ ν, Schedules U v ν := by
  have hx (P : Finset Pos) (hp : P.Nonempty) :
      letI := orderOn (↥P)
      ∃ x, Slope U (sheetFee v (fun i : P => i.val) Finset.univ) x := by
    let := orderOn (↥P)
    have := hp.to_subtype
    exact Slope.exists_sheet hU v _ Finset.univ_nonempty
  choose! ν hν using hx
  refine ⟨ν, ?_⟩
  intro I _ _ p A ha P e
  obtain ⟨x,hx⟩ := Slope.exists_sheet hU v p ha
  have hp : P.Nonempty := e ▸ ha.image p
  let := orderOn (↥P)
  have := hp.to_subtype
  have he := e.trans (image_univ P).symm
  have ex : x = ν P := le_antisymm
    (hx.bounded (hν P hp) hU (sheet_mono v ha he.subset))
    ((hν P hp).bounded hx hU (sheet_mono v Finset.univ_nonempty he.symm.subset))
  exact ex ▸ hx

lemma schedule_shear {ν} (h : Schedules U v ν) (hU : (U : Filter ℕ) ≤ atTop)
    (p : I → Pos) {A V B : Finset I}
    (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V)
    (ha : A.Nonempty) (hv : V.Nonempty) :
    ν (A.image p ∪ B.image p) + ν (V.image p) ≤
      ν (A.image p ∪ V.image p) + ν (V.image p ∪ B.image p) :=
  let hl := (h p (ha.mono Finset.subset_union_left) (Finset.image_union A B)).add (h p hv rfl)
  let hr := (h p (ha.mono Finset.subset_union_left) (Finset.image_union A V)).add
    (h p (hv.mono Finset.subset_union_left) (Finset.image_union V B))
  hl.bounded hr hU (sheet_shear v p hAB hAV hBV ha hv)

lemma lifted_shear {ν} (h : Schedules U v ν) (hU : (U : Filter ℕ) ≤ atTop)
    (P : Fin 3 → Finset Pos) (hp : ∀ i, (P i).Nonempty) :
    ν (P 0 ∪ P 1) + ν (P 2) ≤ ν (P 0 ∪ P 2) + ν (P 2 ∪ P 1) := by
  let K := (i : Fin 3) × (↥(P i))
  let := orderOn K
  let p (x : K) := x.2.val
  let A (i : Fin 3) := Finset.univ.filter (fun x : K => x.1 = i)
  have ha (i) : (A i).Nonempty := ⟨⟨i,(hp i).to_subtype.some⟩, by simp [A]⟩
  have e (i) : (A i).image p = P i := by
    ext y
    simp only [A,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl,rfl⟩; exact x.2.property
    · exact fun hy => ⟨⟨i,⟨y,hy⟩⟩,rfl,rfl⟩
  have hd {i j} (hne : i ≠ j) : Disjoint (A i) (A j) := Finset.disjoint_left.mpr (by simp [A]; grind)
  simpa only [e] using schedule_shear h hU p (B := A 1) (hd (by decide)) (hd (by decide))
    (hd (by decide)) (ha 0) (ha 2)

lemma schedule_price {ν} (h : Schedules U v ν) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : v.Tight) (hc : Conic v) : Price ν where
  mono {P Q} hp hq := by
    let := orderOn (↥P)
    let := orderOn (↥Q)
    have := hp.to_subtype
    have := (hp.mono hq).to_subtype
    exact (h _ Finset.univ_nonempty (image_univ P)).bounded (h _ Finset.univ_nonempty (image_univ Q))
      hU (sheet_mono v Finset.univ_nonempty (by rwa [image_univ,image_univ]))
  shift_eq {P} z hp := by
    let := orderOn (↥P)
    have := hp.to_subtype
    have e : Finset.univ.image (fun i : P => i.val + z) = shift P z := by ext; simp
    exact (h _ Finset.univ_nonempty e).eq
      ((h _ Finset.univ_nonempty (image_univ P)).add (Slope.line hU _))
      (sheet_shift hc _ Finset.univ_nonempty z)
  pair p := by
    have e : Finset.univ.image ![p,0] = {0,p} := by
      ext
      simp [Fin.exists_fin_two, or_comm,eq_comm]
    exact (h _ Finset.univ_nonempty e).eq (Slope.line hU _) (sheet_pair ht p)
  sublinear {P Q} hp hq {a b} ha hb := by
    let K := (↥P) × (↥Q)
    let := orderOn K
    have := hp.to_subtype
    have := hq.to_subtype
    let p (i : K) := i.1.val
    let q (i : K) := i.2.val
    have ep : Finset.univ.image p = P := by ext; simp [K,p]
    have eq : Finset.univ.image q = Q := by ext; simp [K,q]
    refine (h (fun i => a • p i + b • q i) Finset.univ_nonempty ?_).le
      (((h _ Finset.univ_nonempty ep).mul a).add ((h _ Finset.univ_nonempty eq).mul b))
      (fun n => sheet_sublinear hc p q _ n ha hb)
    ext
    simp [K,p,q,Finset.mem_image₂]
  shear {P V Q} hp hv hq := lifted_shear h hU ![P,Q,V] (by
    intro i; fin_cases i
    · exact hp
    · exact hq
    · exact hv)

end Config

theorem sheet_limit {v : Profile} (ht : v.Tight) (hc : Conic v)
    (p : I → Pos) {A : Finset I} (ha : A.Nonempty) (x : ℝ)
    (hx : ∀ ν, Config.Price ν → ν (A.image p) = x) :
    Tendsto (fun n => sheetFee v p A n / n) atTop (𝓝 x) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨ν,hν⟩ := Config.schedules_exists hU v
  rw [← hx ν (Config.schedule_price hν hU ht hc)]
  exact hν p ha rfl

theorem trio_limit {v : Profile} (ht : v.Tight) (hc : Conic v) (p q r : Pos) :
    Tendsto (fun n => sheetFee v ![p,q,r] Finset.univ n / n) atTop (𝓝 (trio p q r)) := by
  refine sheet_limit ht hc _ Finset.univ_nonempty _ (fun ν hν => ?_)
  have e : Finset.univ.image ![p,q,r] = {p,q,r} := by
    ext; simp [Fin.exists_fin_succ, eq_comm]
  rw [e, hν.trio_eq]

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end
