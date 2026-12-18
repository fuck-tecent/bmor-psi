import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleFock.Spec
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W : Type} [Fintype W]

def factorial (e : W →₀ ℕ) : ℕ := ∏ w, (e w).factorial

def inner (p q : MvPolynomial W ℝ) : ℝ :=
  ∑ e ∈ p.support, (factorial e : ℝ) * p.coeff e * q.coeff e

def linear (f : W → ℝ) : MvPolynomial W ℝ := ∑ w, C (f w) * X w

def direction (f : W → ℝ) (q : MvPolynomial W ℝ) :=
  ∑ w, C (f w) * pderiv w q

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Inner
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W : Type} [Fintype W]

lemma factorial_pos (e : W →₀ ℕ) : 0 < factorial e :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ => (Nat.factorial_pos _).ne')

@[simp] lemma factorial_zero : factorial (0 : W →₀ ℕ) = 1 := by
  simp [factorial]

lemma inner_sum_of_subset (p q : MvPolynomial W ℝ) {s : Finset (W →₀ ℕ)}
    (h : p.support ⊆ s) :
    inner p q = ∑ e ∈ s, (factorial e : ℝ) * p.coeff e * q.coeff e := by
  exact sum_subset h fun _ _ he => by simp [notMem_support_iff.mp he]

lemma inner_comm (p q : MvPolynomial W ℝ) : inner p q = inner q p := by
  rw [inner_sum_of_subset _ _ (subset_union_left (s₂ := q.support)),
    inner_sum_of_subset _ _ (subset_union_right (s₁ := p.support))]
  exact sum_congr rfl fun _ _ => by ring

lemma inner_nonneg (p : MvPolynomial W ℝ) : 0 ≤ inner p p := by
  refine sum_nonneg fun e _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

lemma inner_pos {p : MvPolynomial W ℝ} (hp : p ≠ 0) : 0 < inner p p := by
  refine sum_pos (fun e he => ?_) (support_nonempty.mpr hp)
  rw [mul_assoc]
  exact mul_pos (Nat.cast_pos.mpr (factorial_pos e))
    (mul_self_pos.mpr (mem_support_iff.mp he))

@[simp] lemma inner_zero (p : MvPolynomial W ℝ) : inner 0 p = 0 := by
  simp [inner]

@[simp] lemma inner_zero_right (p : MvPolynomial W ℝ) : inner p 0 = 0 := by
  rw [inner_comm,inner_zero]

lemma inner_eq_zero_iff {p : MvPolynomial W ℝ} : inner p p = 0 ↔ p = 0 := by
  constructor
  · exact fun h => by_contra fun hp => (inner_pos hp).ne' h
  intro h
  rw [h,inner_zero]

lemma inner_monomial (e : W →₀ ℕ) (r : ℝ) (p : MvPolynomial W ℝ) :
    inner (monomial e r) p = (factorial e : ℝ) * r * p.coeff e := by
  rw [inner_sum_of_subset _ _ support_monomial_subset,sum_singleton,coeff_monomial,ite_eq_left rfl]

lemma inner_C (r : ℝ) (p : MvPolynomial W ℝ) : inner (C r) p = r * p.coeff 0 := by
  rw [← monomial_zero',inner_monomial,factorial_zero,Nat.cast_one,one_mul]

@[simp] lemma inner_C_C (r s : ℝ) : inner (C r : MvPolynomial W ℝ) (C s) = r*s := by
  rw [inner_C,coeff_C,ite_eq_left rfl]

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Bilinear
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W I : Type} [Fintype W]

lemma inner_add_right (p q r : MvPolynomial W ℝ) :
    inner p (q+r) = inner p q + inner p r := by
  simp [inner,mul_add,sum_add_distrib]

lemma inner_add_left (p q r : MvPolynomial W ℝ) :
    inner (p+q) r = inner p r + inner q r := by
  rw [inner_comm,inner_add_right,inner_comm r p,inner_comm r q]

lemma inner_scale_right (r : ℝ) (p q : MvPolynomial W ℝ) :
    inner p (C r * q) = r * inner p q := by
  simp only [inner,coeff_C_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma inner_scale_left (r : ℝ) (p q : MvPolynomial W ℝ) :
    inner (C r * p) q = r * inner p q := by
  rw [inner_comm,inner_scale_right,inner_comm q p]

lemma inner_neg_right (p q : MvPolynomial W ℝ) : inner p (-q) = -inner p q := by
  simpa using inner_scale_right (-1) p q

lemma inner_neg_left (p q : MvPolynomial W ℝ) : inner (-p) q = -inner p q := by
  simpa using inner_scale_left (-1) p q

lemma inner_sub_right (p q r : MvPolynomial W ℝ) :
    inner p (q-r) = inner p q - inner p r := by
  rw [sub_eq_add_neg,inner_add_right,inner_neg_right,sub_eq_add_neg]

lemma inner_sub_left (p q r : MvPolynomial W ℝ) :
    inner (p-q) r = inner p r - inner q r := by
  rw [sub_eq_add_neg,inner_add_left,inner_neg_left,sub_eq_add_neg]

lemma inner_sum_left (s : Finset I) (p : I → MvPolynomial W ℝ) (q : MvPolynomial W ℝ) :
    inner (∑ i ∈ s, p i) q = ∑ i ∈ s, inner (p i) q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,inner_add_left,ih]

lemma inner_sum_right (s : Finset I) (p : MvPolynomial W ℝ) (q : I → MvPolynomial W ℝ) :
    inner p (∑ i ∈ s, q i) = ∑ i ∈ s, inner p (q i) := by
  rw [inner_comm,inner_sum_left]
  exact sum_congr rfl fun _ _ => inner_comm _ _

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Direction
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W I : Type} [Fintype W]

@[simp] lemma direction_C (f : W → ℝ) (r : ℝ) : direction f (C r) = 0 := by
  simp [direction]

@[simp] lemma direction_X (f : W → ℝ) (w : W) : direction f (X w) = C (f w) := by
  simp [direction,pderiv_X,Pi.single_apply,mul_ite]

@[simp] lemma direction_zero (f : W → ℝ) : direction f 0 = 0 := by
  simp [direction]

@[simp] lemma direction_one (f : W → ℝ) : direction f 1 = 0 := by
  simp [direction]

lemma direction_add (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    direction f (p + q) = direction f p + direction f q := by
  simp [direction,mul_add,sum_add_distrib]

lemma direction_sub (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    direction f (p - q) = direction f p - direction f q := by
  simp [direction,mul_sub,sum_sub_distrib]

lemma direction_sum (f : W → ℝ) (s : Finset I) (p : I → MvPolynomial W ℝ) :
    direction f (∑ i ∈ s, p i) = ∑ i ∈ s, direction f (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,direction_add,ih]

lemma direction_scale (f : W → ℝ) (r : ℝ) (p : MvPolynomial W ℝ) :
    direction f (C r * p) = C r * direction f p := by
  simp only [direction,pderiv_C_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma direction_mul (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    direction f (p*q) = direction f p * q + p * direction f q := by
  simp only [direction,pderiv_mul,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma direction_linear (f g : W → ℝ) : direction f (linear g) = C (f ⬝ᵥ g) := by
  rw [linear,direction_sum,dotProduct,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [direction_scale,direction_X,map_mul,mul_comm]

lemma direction_product [DecidableEq I] (f : W → ℝ) (s : Finset I)
    (p : I → MvPolynomial W ℝ) :
    direction f (∏ i ∈ s, p i) = ∑ i ∈ s, direction f (p i) * ∏ j ∈ s.erase i, p j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,direction_mul,ih,sum_insert hi,erase_insert hi,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [erase_insert_of_ne hne,prod_insert (fun h => hi (mem_of_mem_erase h)),mul_left_comm]

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Adjoint
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W : Type} [Fintype W]

lemma factorial_succ (e : W →₀ ℕ) (w : W) :
    factorial (e + Finsupp.single w 1) = (e w + 1) * factorial e := by
  rw [factorial,Fintype.prod_eq_mul_prod_compl w,factorial,Fintype.prod_eq_mul_prod_compl w]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorial_succ,mul_assoc]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  rw [Finsupp.single_eq_of_ne (show i ≠ w by simpa using hi),add_zero]

lemma inner_X_mul (w : W) (p q : MvPolynomial W ℝ) :
    inner (X w * p) q = inner p (pderiv w q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [mul_comm,X,monomial_mul_monomial,mul_one,inner_monomial,inner_monomial,
      factorial_succ,coeff_pderiv]
    push_cast
    ring
  | add p q hp hq =>
    rw [mul_add,inner_add_left,hp,hq,inner_add_left]

lemma inner_linear_mul (f : W → ℝ) (p q : MvPolynomial W ℝ) :
    inner (linear f * p) q = inner p (direction f q) := by
  rw [linear,Finset.sum_mul,inner_sum_left,direction,inner_sum_right]
  exact sum_congr rfl fun _ _ => by
    rw [mul_assoc,inner_scale_left,inner_X_mul,inner_scale_right]

end LogRank.ScaleFock
end

-- LogRank.ScaleFock.Independent
noncomputable section
namespace LogRank.ScaleFock
open MvPolynomial Finset Matrix
open scoped Classical Matrix

variable {W U : Type} [Fintype W] [Fintype U]

lemma factorial_inl (e : W →₀ ℕ) :
    factorial (Finsupp.mapDomain (Sum.inl : W → W ⊕ U) e) = factorial e := by
  have hr (u : U) : Finsupp.mapDomain (Sum.inl : W → W ⊕ U) e (.inr u) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [factorial,Fintype.prod_sum_type]
  simp only [hr,Finsupp.mapDomain_apply_of_injective Sum.inl_injective,Nat.factorial_zero,
    prod_const_one,mul_one,factorial]

lemma inner_rename_inl (p q : MvPolynomial W ℝ) :
    inner (rename (Sum.inl : W → W ⊕ U) p) (rename Sum.inl q) = inner p q := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [rename_monomial,inner_monomial,coeff_rename_mapDomain _ Sum.inl_injective,
      factorial_inl,inner_monomial]
  | add p q hp hq =>
    rw [map_add,inner_add_left,hp,hq,inner_add_left]

lemma direction_rename_inl (f : W → ℝ) (g : U → ℝ) (p : MvPolynomial W ℝ) :
    direction (Sum.elim f g) (rename Sum.inl p) =
      rename Sum.inl (direction f p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add,direction_add,hp,hq,direction_add,map_add]
  | mul_X p w hp =>
    rw [map_mul,rename_X,direction_mul,hp,direction_X,direction_mul,direction_X,
      map_add,map_mul,map_mul,rename_C,rename_X]
    rfl

lemma direction_inr_rename_inl (f : U → ℝ) (p : MvPolynomial W ℝ) :
    direction (Sum.elim (fun _ : W => 0) f) (rename Sum.inl p) = 0 := by
  rw [direction_rename_inl]
  simp [direction]

end LogRank.ScaleFock
end

-- LogRank.Probability
noncomputable section
open scoped Classical
open Finset

namespace LogRank

def IsLaw {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def iid {I A : Type} [Fintype I] (p : A → ℝ) (x : I → A) : ℝ := ∏ i, p (x i)

def NoFold {A : Type} [Fintype A] [AddCommGroup A]
    (p : A → ℝ) (S : Finset A) (K : ℝ) : Prop :=
  ∀ B : Finset A, (∀ b ∈ B, ∃ s ∈ S, ∃ t ∈ S, b = s - t) →
    ∃ F : Finset A, F ⊆ S ∧
      (∀ s ∈ F, ∀ t ∈ F, s - t ∈ AddSubgroup.closure (B : Set A) → s = t) ∧
      (∑ x ∈ S \ F, p x) ≤ (B.card : ℝ) / K

def ListsAt {A : Type} [Fintype A] [AddCommGroup A]
    (ν : A → ℝ) (n D : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n → ∀ i : I,
    ∃ L : A → Finset A, (∀ a, (L a).card ≤ (2 * n) ^ D) ∧
      (∑ x : I → A, if x i ∈ L (∑ j, x j) then (0 : ℝ) else iid ν x) ≤ 1 / 16

def ListTheorem : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ D : ℕ, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, 1 ≤ n →
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
    ∀ (A : Type) [Fintype A] [AddCommGroup A] (p : A → ℝ) (S : Finset A),
    IsLaw p → (∀ x, x ∈ S ↔ p x ≠ 0) → (S.card : ℝ) ≤ K ^ d → NoFold p S K →
    ∀ ν : A → ℝ, IsLaw ν → (∀ x, ν x ≤ C * p x) → ListsAt ν n D

end LogRank
end

-- LogRank.Entropy.Law
noncomputable section
namespace LogRank.Entropy

open Finset
open scoped Classical

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nn : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {A : Type} [Fintype A]

instance : CoeFun (Law A) (fun _ => A → ℝ) := ⟨Law.mass⟩

theorem ext {p q : Law A} (h : ∀ x, p x = q x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem isLaw (p : Law A) : IsLaw p := ⟨p.nn,p.total⟩

theorem le_one (p : Law A) (x : A) : p x ≤ 1 :=
  (single_le_sum (f := p) (fun y _ => p.nn y) (mem_univ x)).trans_eq p.total

theorem exists_pos (p : Law A) : ∃ x, 0 < p x := by
  by_contra! h
  have := sum_nonpos (s := univ) (fun x _ => h x)
  rw [p.total] at this
  norm_num at this

def E (p : Law A) (f : A → ℝ) : ℝ := ∑ x, p x * f x

variable (p : Law A)

theorem E_congr {f g : A → ℝ} (h : ∀ x, 0 < p x → f x = g x) :
    p.E f = p.E g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  rw [h x hx]

theorem E_mono {f g : A → ℝ} (h : ∀ x, 0 < p x → f x ≤ g x) :
    p.E f ≤ p.E g := by
  refine sum_le_sum fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem E_nonneg {f : A → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  sum_nonneg fun x _ => mul_nonneg (p.nn x) (h x)

theorem E_le_of_forall_le {f : A → ℝ} {b : ℝ} (h : ∀ x, 0 < p x → f x ≤ b) :
    p.E f ≤ b := by
  refine (p.E_mono (g := fun _ => b) h).trans_eq ?_
  simp [E,← sum_mul,p.total]

theorem le_E_of_forall_le {f : A → ℝ} {b : ℝ} (h : ∀ x, 0 < p x → b ≤ f x) :
    b ≤ p.E f := by
  refine le_trans ?_ (p.E_mono (f := fun _ => b) h)
  simp [E,← sum_mul,p.total]

@[simp] theorem E_const (c : ℝ) : p.E (fun _ => c) = c := by
  simp [E,← sum_mul,p.total]

theorem E_add (f g : A → ℝ) :
    p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp [E,mul_add,sum_add_distrib]

theorem E_sub (f g : A → ℝ) :
    p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp [E,mul_sub,sum_sub_distrib]

theorem E_mul_left (c : ℝ) (f : A → ℝ) :
    p.E (fun x => c * f x) = c * p.E f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem E_comm {B : Type} [Fintype B] (q : Law B) (f : A → B → ℝ) :
    p.E (fun x => q.E (f x)) = q.E (fun y => p.E (fun x => f x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def atom (a : A) : Law A where
  mass x := if x = a then 1 else 0
  nn x := by split <;> simp
  total := by simp

@[simp] theorem atom_E (a : A) (f : A → ℝ) : (atom a).E f = f a := by
  simp [E,atom]

theorem ext_E {p q : Law A} (h : ∀ f, p.E f = q.E f) : p = q := by
  apply Law.ext; intro x
  simpa [E] using h (fun y => if y = x then 1 else 0)

variable [AddCommGroup A]

theorem sum_shift (x : A) (f : A → ℝ) : ∑ y, f (x+y) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.addLeft x) f

theorem sum_unshift (x : A) (f : A → ℝ) : ∑ y, f (y-x) = ∑ y, f y := by
  simp only [sub_eq_add_neg]
  exact Equiv.sum_comp (Equiv.addRight (-x)) f

def conv (q : Law A) : Law A where
  mass z := p.E (fun x => q (z-x))
  nn z := p.E_nonneg fun x => q.nn _
  total := by
    simp only [E]
    rw [sum_comm]
    simp only [← mul_sum,sum_unshift,q.total,mul_one,p.total]

variable (q u : Law A)

theorem conv_apply (z : A) : (p.conv q) z = p.E (fun x => q (z-x)) := rfl

theorem E_conv (f : A → ℝ) :
    (p.conv q).E f = p.E fun x => q.E fun y => f (x+y) := by
  simp only [E,conv_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_shift x (fun z => p x * q (z - x) * f z)]
  simp [mul_assoc]

theorem conv_comm : p.conv q = q.conv p := by
  apply ext_E
  intro f
  rw [E_conv,E_conv,E_comm]
  simp [add_comm]

theorem conv_assoc : (p.conv q).conv u = p.conv (q.conv u) := by
  apply ext_E
  intro f
  simp only [E_conv,add_assoc]

@[simp] theorem conv_atom_zero : p.conv (atom 0) = p := by
  apply ext_E
  simp [E_conv]

@[simp] theorem atom_zero_conv : (atom 0).conv p = p := by
  rw [conv_comm,conv_atom_zero]

theorem mul_le_conv (x y : A) : p x * q y ≤ (p.conv q) (x+y) := by
  rw [conv_apply,E]
  simpa using (single_le_sum (f := fun t => p t * q (x+y-t))
    (fun t _ => mul_nonneg (p.nn t) (q.nn _)) (mem_univ x))

theorem conv_pos {x y : A} (hx : 0 < p x) (hy : 0 < q y) : 0 < (p.conv q) (x+y) :=
  (mul_pos hx hy).trans_le (p.mul_le_conv q x y)

def walk : ℕ → Law A
  | 0 => atom 0
  | n+1 => p.conv (walk n)

@[simp] theorem walk_zero : p.walk 0 = atom 0 := rfl

theorem walk_succ (n : ℕ) : p.walk (n+1) = p.conv (p.walk n) := rfl

@[simp] theorem walk_one : p.walk 1 = p := by
  rw [walk_succ,walk_zero,conv_atom_zero]

theorem walk_add (n m : ℕ) : p.walk (n+m) = (p.walk n).conv (p.walk m) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,walk_succ,walk_succ,ih,conv_assoc]

end Law
end LogRank.Entropy
end

-- LogRank.Entropy.Gibbs
noncomputable section
namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] (p : Law A)

def H : ℝ := -p.E (fun x => log (p x))

theorem E_log : p.E (fun x => log (p x)) = -p.H := by simp [H]

theorem H_nonneg : 0 ≤ p.H := by
  unfold H
  exact neg_nonneg.mpr (p.E_le_of_forall_le fun x hx => log_nonpos hx.le (p.le_one x))

@[simp] theorem H_atom (x : A) : (atom x).H = 0 := by
  rw [H,atom_E]
  simp [atom]

theorem log_ratio (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a → 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa
  have hh := log_le_sub_one_of_pos (div_pos (h ha) ha)
  rw [log_div (h ha).ne' ha.ne'] at hh
  refine (mul_le_mul_of_nonneg_left hh ha.le).trans_eq ?_
  field_simp

theorem gibbs (b : A → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hp : ∀ x, 0 < p x → 0 < b x) :
    p.E (fun x => log (b x) - log (p x)) ≤ (∑ x, b x) - 1 := by
  calc
    _ ≤ ∑ x, (b x - p x) :=
      sum_le_sum fun x _ => log_ratio _ _ (p.nn x) (hb x) (hp x)
    _ = _ := by rw [sum_sub_distrib,p.total]

theorem kl_nonneg (b : A → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hp : ∀ x, 0 < p x → 0 < b x) (hs : ∑ x, b x ≤ 1) :
    0 ≤ p.E (fun x => log (p x) - log (b x)) := by
  have h := p.gibbs b hb hp
  rw [E_sub] at h ⊢
  linarith

theorem log_sum (b : A → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hp : ∀ x, 0 < p x → 0 < b x) :
    p.E (fun x => log (b x) - log (p x)) ≤ log (∑ x, b x) := by
  let T := ∑ x, b x
  have hT : 0 < T := by
    obtain ⟨x,hx⟩ := p.exists_pos
    exact (hp x hx).trans_le (single_le_sum (f := b) (fun y _ => hb y) (mem_univ x))
  have h := p.gibbs (fun x => b x / T) (fun x => div_nonneg (hb x) hT.le)
    (fun x hx => div_pos (hp x hx) hT)
  rw [← sum_div, show (∑ x, b x) / T = 1 from div_self hT.ne',sub_self] at h
  have e := p.E_congr (f := fun x => log (b x / T) - log (p x))
    (g := fun x => (log (b x) - log (p x)) - log T) (fun x hx => by
      rw [log_div (hp x hx).ne' hT.ne']
      ring)
  rw [e,E_sub,E_const] at h
  exact sub_nonpos.mp h

theorem H_le_log_card (S : Finset A) (hs : ∀ x, 0 < p x → x ∈ S) :
    p.H ≤ log (S.card : ℝ) := by
  have h := p.log_sum (fun x => if x ∈ S then 1 else 0)
    (fun x => by split <;> simp) (fun x hx => by simp [hs x hx])
  have e := p.E_congr (f := fun x => log (if x ∈ S then (1:ℝ) else 0))
    (g := fun _ => 0) (fun x hx => by simp [hs x hx])
  rw [E_sub,e,E_const,zero_sub] at h
  simpa [H] using h

variable [AddCommGroup A] (w : Law A)

theorem H_conv_ge : w.H ≤ (p.conv w).H := by
  have h : 0 ≤ p.E (fun x => w.E (fun y => log (w y) - log ((p.conv w) (x+y)))) := by
    refine p.le_E_of_forall_le fun x hx => ?_
    apply w.kl_nonneg (fun y => (p.conv w) (x+y)) (fun _ => (p.conv w).nn _)
      (fun y hy => p.conv_pos w hx hy)
    rw [sum_shift,(p.conv w).total]
  simp only [E_sub,E_const] at h
  rw [← E_conv p w (fun z => log ((p.conv w) z))] at h
  simpa only [H,neg_le_neg_iff] using sub_nonneg.mp h

theorem H_conv_le : (p.conv w).H ≤ p.H + w.H := by
  have h : p.E (fun x => w.E (fun y => log (p x) + log (w y))) ≤
      p.E (fun x => w.E (fun y => log ((p.conv w) (x+y)))) := by
    refine p.E_mono fun x hx => w.E_mono fun y hy => ?_
    rw [← log_mul hx.ne' hy.ne']
    exact log_le_log (mul_pos hx hy) (p.mul_le_conv w x y)
  simp only [E_add,E_const] at h
  rw [← E_conv p w (fun z => log ((p.conv w) z))] at h
  unfold H
  linarith

theorem H_walk_le (n : ℕ) : (p.walk n).H ≤ n * p.H := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ,Nat.cast_succ]
    exact (p.H_conv_le (p.walk n)).trans (by linarith)

end LogRank.Entropy.Law
end

-- LogRank.GroupEntropy.Kernels
noncomputable section
namespace LogRank.Entropy.Law

open Finset Real
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem E_sum (p : Law A) (f : B → A → ℝ) :
    p.E (fun x => ∑ y, f y x) = ∑ y, p.E (f y) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem E_indicator (p : Law A) (x : A) : p.E (fun y => if y = x then 1 else 0) = p x := by
  simp [E]

theorem E_single_pos (p : Law A) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) {x : A}
    (hx : 0 < p x) (hfx : 0 < f x) : 0 < p.E f :=
  (mul_pos hx hfx).trans_le (single_le_sum (f := fun y => p y * f y)
    (fun y _ => mul_nonneg (p.nn y) (hf y)) (mem_univ x))

theorem exists_of_E_pos (p : Law A) {f : A → ℝ} (hf : 0 < p.E f) :
    ∃ x, 0 < p x ∧ 0 < f x := by
  by_contra! h
  exact hf.not_ge (p.E_le_of_forall_le h)

def bind (p : Law A) (K : A → Law B) : Law B where
  mass y := p.E fun x => K x y
  nn y := p.E_nonneg fun x => (K x).nn y
  total := by rw [← E_sum]; simp only [Law.total,E_const]

theorem bind_apply (p : Law A) (K : A → Law B) (y : B) :
    p.bind K y = p.E (fun x => K x y) := rfl

theorem E_bind (p : Law A) (K : A → Law B) (f : B → ℝ) :
    (p.bind K).E f = p.E (fun x => (K x).E f) := by
  simp only [E,bind_apply,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

@[simp] theorem atom_bind (x : A) (K : A → Law B) : (atom x).bind K = K x := by
  apply Law.ext; intro y
  rw [bind_apply,atom_E]

@[simp] theorem bind_const (p : Law A) (q : Law B) : p.bind (fun _ => q) = q := by
  apply Law.ext; intro y
  rw [bind_apply,E_const]

theorem bind_assoc (p : Law A) (K : A → Law B) (L : B → Law C) :
    (p.bind K).bind L = p.bind (fun x => (K x).bind L) := by
  apply ext_E
  intro f
  simp only [E_bind]

theorem bind_pos (p : Law A) (K : A → Law B) {x : A} {y : B}
    (hx : 0 < p x) (hy : 0 < K x y) : 0 < p.bind K y :=
  p.E_single_pos (f := fun z => K z y) (fun z => (K z).nn y) hx hy

theorem bind_pos_iff (p : Law A) (K : A → Law B) (y : B) :
    0 < p.bind K y ↔ ∃ x, 0 < p x ∧ 0 < K x y :=
  ⟨fun h => p.exists_of_E_pos (f := fun z => K z y) h,
    fun ⟨_,hx,hy⟩ => p.bind_pos K hx hy⟩

def joint (p : Law A) (K : A → Law B) : Law (A × B) where
  mass z := p z.1 * K z.1 z.2
  nn z := mul_nonneg (p.nn _) ((K _).nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Law.total,mul_one]

theorem joint_apply (p : Law A) (K : A → Law B) (z : A × B) :
    p.joint K z = p z.1 * K z.1 z.2 := rfl

theorem E_joint (p : Law A) (K : A → Law B) (f : A × B → ℝ) :
    (p.joint K).E f = p.E (fun x => (K x).E fun y => f (x,y)) := by
  rw [E,Fintype.sum_prod_type]
  simp only [E,joint_apply,mul_sum,mul_assoc]

def AC (p q : Law A) : Prop := ∀ x, 0 < p x → 0 < q x

theorem AC.refl (p : Law A) : p.AC p := fun _ h => h

theorem AC.trans {p q r : Law A} (h : p.AC q) (h' : q.AC r) : p.AC r :=
  fun x hx => h' x (h x hx)

theorem AC.bind {p q : Law A} (h : p.AC q) (K : A → Law B) :
    (p.bind K).AC (q.bind K) := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (p.bind_pos_iff K y).mp hy
  exact q.bind_pos K (h x hx) hxy

theorem ac_bind (p : Law A) (K : A → Law B) {x : A} (hx : 0 < p x) :
    (K x).AC (p.bind K) := fun _ hy => p.bind_pos K hx hy

def KL (p q : Law A) : ℝ := p.E fun x => log (p x) - log (q x)

theorem KL_nonneg {p q : Law A} (h : p.AC q) : 0 ≤ p.KL q :=
  p.kl_nonneg q q.nn h q.total.le

theorem KL_chain (p : Law A) (K : A → Law B) (r : Law B) :
    p.E (fun x => (K x).KL r) =
    p.E (fun x => (K x).KL (p.bind K)) + (p.bind K).KL r := by
  simp only [KL,E_bind,E_sub]
  ring

private theorem kl_sum {p q : A → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x, 0 < p x → 0 < q x) :
    (∑ x, p x) * (log (∑ x, p x) - log (∑ x, q x)) ≤
      ∑ x, p x * (log (p x) - log (q x)) := by
  let P := ∑ x, p x
  let Q := ∑ x, q x
  rcases (show 0 ≤ P from sum_nonneg fun x _ => hp x).eq_or_lt with he|hP
  · change P * _ ≤ _
    rw [← he,zero_mul]
    exact le_of_eq (sum_eq_zero fun x _ => by
      have hx : p x ≤ P := single_le_sum (f := p) (fun y _ => hp y) (mem_univ x)
      rw [le_antisymm (hx.trans_eq he.symm) (hp x),zero_mul]).symm
  have hQ : 0 < Q := by
    by_contra! hn
    apply hP.not_ge
    exact sum_nonpos fun x _ => le_of_not_gt fun hx =>
      (h x hx).not_ge ((single_le_sum (f := q) (fun y _ => hq y) (mem_univ x)).trans hn)
  have hpt (x : A) :
      p x * (log P - log Q) ≤ p x * (log (p x) - log (q x)) +
        (q x * P / Q - p x) := by
    rcases (hp x).eq_or_lt with hx|hx
    · simp only [← hx,zero_mul,zero_add,sub_zero]
      exact div_nonneg (mul_nonneg (hq x) hP.le) hQ.le
    have hh := log_ratio (p x) (q x * P / Q) hx.le
      (div_nonneg (mul_nonneg (hq x) hP.le) hQ.le)
      (fun _ => div_pos (mul_pos (h _ hx) hP) hQ)
    rw [log_div (mul_pos (h _ hx) hP).ne' hQ.ne',log_mul (h _ hx).ne' hP.ne'] at hh
    linarith
  have hh := sum_le_sum (s := univ) (fun x _ => hpt x)
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,
      show (∑ x, q x) * P / Q = P by exact mul_div_cancel_left₀ _ hQ.ne'] at hh
  simpa only [P,Q,sub_self,add_zero] using hh

private theorem kl_prod_left {p q r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : 0 < p → 0 < q) :
    r * p * (log (r * p) - log (r * q)) = r * (p * (log p - log q)) := by
  rcases hp.eq_or_lt with e|hp
  · simp [← e]
  rcases hr.eq_or_lt with e|hr
  · simp [← e]
  rw [log_mul hr.ne' hp.ne',log_mul hr.ne' (hq hp).ne']
  ring

theorem KL_convex (p : Law A) (K L : A → Law B)
    (h : ∀ x, 0 < p x → (K x).AC (L x)) :
    (p.bind K).KL (p.bind L) ≤ p.E (fun x => (K x).KL (L x)) := by
  simp only [KL,E,bind_apply,mul_sum]
  rw [sum_comm (f := fun x y => p x * (K x y * (log (K x y) - log (L x y))))]
  refine sum_le_sum fun y _ => ?_
  have hac (x : A) (hx : 0 < p x * K x y) : 0 < p x * L x y := by
    have hx' := pos_of_mul_pos_left hx ((K x).nn y); have hy := pos_of_mul_pos_right hx (p.nn x)
    exact mul_pos hx' (h _ hx' _ hy)
  refine (kl_sum (fun x => mul_nonneg (p.nn x) ((K x).nn y))
    (fun x => mul_nonneg (p.nn x) ((L x).nn y)) hac).trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nn x).eq_or_lt with hx|hx
  · simp [← hx]
  exact kl_prod_left ((K x).nn y) hx.le (fun hy => h x hx y hy)

theorem KL_bind_le {p q : Law A} (h : p.AC q) (K : A → Law B) :
    (p.bind K).KL (q.bind K) ≤ p.KL q := by
  simp only [KL,E,bind_apply]
  calc
    _ ≤ ∑ y, ∑ x, p x * K x y * (log (p x * K x y) - log (q x * K x y)) := by
      refine sum_le_sum fun y _ => kl_sum
        (fun x => mul_nonneg (p.nn x) ((K x).nn y))
        (fun x => mul_nonneg (q.nn x) ((K x).nn y)) ?_
      intro x hx
      have hx' := pos_of_mul_pos_left hx ((K x).nn y); have hy := pos_of_mul_pos_right hx (p.nn x)
      exact mul_pos (h x hx') hy
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      calc
        _ = ∑ y, K x y * (p x * (log (p x) - log (q x))) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_comm (p x),mul_comm (q x)]
          exact kl_prod_left (p.nn x) ((K x).nn y) (h x)
        _ = _ := by rw [← sum_mul,(K x).total,one_mul]

end LogRank.Entropy.Law
end

-- LogRank.Heat.Basic
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {A : Type} [Fintype A] (p q : Law A)

theorem E_neg (f : A → ℝ) : p.E (fun x => -f x) = -p.E f := by simp [E]

theorem E_mul_right (f : A → ℝ) (c : ℝ) :
    p.E (fun x => f x * c) = p.E f * c := by
  simpa only [mul_comm c] using p.E_mul_left c f

theorem E_sum_finset {B : Type} (S : Finset B) (f : B → A → ℝ) :
    p.E (fun x => ∑ b ∈ S, f b x) = ∑ b ∈ S, p.E (f b) := by
  simp only [E,mul_sum]
  exact sum_comm

theorem abs_E_le (f : A → ℝ) : |p.E f| ≤ p.E (fun x => |f x|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (p.nn i)]

theorem sq_E_le (f : A → ℝ) : (p.E f)^2 ≤ p.E (fun x => (f x)^2) := by
  have h := p.E_nonneg (f := fun x => (f x)^2 - 2 * p.E f * f x + (p.E f)^2)
    (fun x => by nlinarith [sq_nonneg (f x - p.E f)])
  rw [E_add,E_sub,E_mul_left,E_const] at h
  linarith

theorem E_sqrt_le {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    p.E (fun x => √(f x)) ≤ √(p.E f) := by
  apply le_sqrt_of_sq_le
  refine (p.sq_E_le (fun x => √(f x))).trans_eq ?_
  exact p.E_congr fun x _ => sq_sqrt (hf x)

theorem E_dom {c : ℝ} (hd : ∀ x, p x ≤ c * q x) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    p.E f ≤ c * q.E f := by
  unfold E
  rw [mul_sum]
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (hd x) (hf x)).trans_eq (mul_assoc _ _ _)

def uniform (B : Type) [Fintype B] [Nonempty B] : Law B where
  mass _ := 1 / Fintype.card B
  nn _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem uniform_E (B : Type) [Fintype B] [Nonempty B] (f : B → ℝ) :
    (uniform B).E f = (∑ x, f x) / Fintype.card B := by
  simp only [E,uniform,← mul_sum]
  ring

theorem uniform_apply (B : Type) [Fintype B] [Nonempty B] (x : B) :
    uniform B x = 1 / Fintype.card B := rfl

end Entropy.Law

namespace Heat
open Entropy Entropy.Law

variable {G : Type} [Fintype G] [AddCommGroup G]

structure Kernel (η : Law G) where
  step : Law G
  pos : ∀ q, 0 < step q
  stay : 1/4 ≤ step 0
  dom : ∀ x, η x ≤ 8 * step x
  control : ∀ q, (η.conv step) q ≤ 2 * step q
  entropy : step.H ≤ η.H + 6

namespace Kernel

variable {η : Law G} (W : Kernel η)

def p (t : ℕ) : Law G := W.step.walk t

def D (t : ℕ) (h : G) : ℝ :=
  (W.p t).E fun q => log (W.p t q) - log (W.p t (q+h))

@[simp] theorem p_one : W.p 1 = W.step := W.step.walk_one

theorem p_succ (t : ℕ) : W.p (t+1) = W.step.conv (W.p t) := W.step.walk_succ t

theorem p_add (t u : ℕ) : W.p (t+u) = (W.p t).conv (W.p u) := W.step.walk_add t u

theorem p_pos {t : ℕ} (ht : 1 ≤ t) (q : G) : 0 < W.p t q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [p_add,p_one,conv_comm,conv_apply]
  obtain ⟨x,hx⟩ := (W.p n).exists_pos
  exact (W.p n).E_single_pos (fun _ => W.step.nn _) hx (W.pos _)

theorem p_control {t : ℕ} (ht : 1 ≤ t) (q : G) :
    (η.conv (W.p t)) q ≤ 2 * W.p t q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [p_add,p_one,conv_comm W.step,← conv_assoc,conv_comm η,conv_assoc,
    conv_apply,conv_apply,← E_mul_left]
  exact (W.p n).E_mono fun _ _ => W.control _

theorem H_le (t : ℕ) : (W.p t).H ≤ t * (η.H + 6) :=
  (W.step.H_walk_le t).trans (mul_le_mul_of_nonneg_left W.entropy (Nat.cast_nonneg _))

theorem D_nonneg {t : ℕ} (ht : 1 ≤ t) (h : G) : 0 ≤ W.D t h := by
  apply (W.p t).kl_nonneg _ (fun _ => (W.p t).nn _) (fun _ _ => W.p_pos ht _)
  simp_rw [add_comm _ h]
  rw [sum_shift,(W.p t).total]

@[simp] theorem D_zero (t : ℕ) : W.D t 0 = 0 := by simp [D]

end Kernel

structure Grid where
  A : ℕ
  L : ℕ
  hA : 0 < A
  hL : 0 < L

namespace Grid
variable (T : Grid)

abbrev Index := Fin T.L × Fin T.A

instance : Nonempty T.Index := ⟨⟨⟨0,T.hL⟩,⟨0,T.hA⟩⟩⟩

def time (u : T.Index) : ℕ := 2^u.1.val * (T.A + u.2.val)

def law : Law T.Index := uniform _

theorem size : Fintype.card T.Index = T.L * T.A := by simp [Index]

end Grid
end Heat
end LogRank
end

-- LogRank.GroupEntropy.Products
noncomputable section
namespace LogRank

open Finset
open scoped Classical

namespace Entropy.Law

variable {A : Type} [Fintype A] (p : Law A)

def samples (I : Type) [Fintype I] [DecidableEq I] : Law (I → A) where
  mass := iid p
  nn x := prod_nonneg fun i _ => p.nn (x i)
  total := by
    unfold iid
    rw [← Fintype.prod_sum (fun (_ : I) (a : A) => p a)]
    simp [p.total]

theorem samples_apply {I : Type} [Fintype I] [DecidableEq I] (x : I → A) :
    p.samples I x = ∏ i, p (x i) := rfl

theorem E_samples_succ (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    (p.samples (Fin (n+1))).E f =
      p.E (fun x => (p.samples (Fin n)).E (fun y => f (Fin.cons x y))) := by
  rw [E,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))
    (fun y => p.samples _ y * f y),Fintype.sum_prod_type]
  simp only [E,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change p.samples _ (Fin.cons x y) * _ = _
  rw [samples_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,samples_apply,mul_assoc]
  rfl

theorem samples_cons_pos (n : ℕ) {x : A} {y : Fin n → A} (hx : 0 < p x)
    (hy : 0 < p.samples _ y) : 0 < p.samples (Fin (n+1)) (Fin.cons x y) := by
  rw [samples_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact mul_pos hx hy

end Entropy.Law

namespace GroupEntropy

open Entropy Entropy.Law

class Fusion (A : Type) [Fintype A] where
  unit : A
  kernel : A → A → Law A
  left_unit : ∀ x, kernel unit x = atom x
  symmetric : ∀ x y, kernel x y = kernel y x
  associative : ∀ x y z, (kernel x y).bind (fun a => kernel a z) =
    (kernel y z).bind (fun a => kernel x a)

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [Fusion A]

def join (p q : Law A) : Law A :=
  p.bind fun x => q.bind (Fusion.kernel x)

theorem join_unit (p : Law A) : join (atom Fusion.unit) p = p := by
  apply ext_E
  intro f
  simp only [join,E_bind,atom_E,Fusion.left_unit]

theorem join_comm (p q : Law A) : join p q = join q p := by
  apply ext_E
  intro f
  simp only [join,E_bind]
  rw [E_comm]
  exact q.E_congr fun y _ => p.E_congr fun x _ => by rw [Fusion.symmetric]

theorem join_assoc (p q r : Law A) :
    join (join p q) r = join p (join q r) := by
  apply ext_E
  intro f
  simp only [join,E_bind]
  refine p.E_congr fun x _ => q.E_congr fun y _ => ?_
  rw [E_comm]
  refine r.E_congr fun z _ => ?_
  simpa only [E_bind] using congrArg (fun v : Law A => v.E f) (Fusion.associative x y z)

scoped instance : CommMonoid (Law A) where
  one := atom Fusion.unit
  mul := join
  one_mul := join_unit
  mul_one p := (join_comm _ _).trans (join_unit p)
  mul_assoc := join_assoc
  mul_comm := join_comm

theorem one_eq_atom : (1 : Law A) = atom Fusion.unit := rfl

theorem E_mul (p q : Law A) (f : A → ℝ) :
    (p*q).E f = p.E (fun x => q.E (fun y => (Fusion.kernel x y).E f)) := by
  change (join p q).E f = _
  simp only [join,E_bind]

theorem mul_apply (p q : Law A) (z : A) :
    (p*q) z = p.E (fun x => q.E (fun y => Fusion.kernel x y z)) := rfl

theorem atom_mul (x : A) (p : Law A) : atom x * p = p.bind (Fusion.kernel x) :=
  atom_bind x (fun z => p.bind (Fusion.kernel z))

theorem atom_mul_atom (x y : A) : atom x * atom y = Fusion.kernel x y := by
  rw [atom_mul,atom_bind]

theorem mul_bind (p q : Law A) : p*q = p.bind (fun x => atom x * q) := by
  simp only [atom_mul]
  rfl

theorem bind_mul (p : Law B) (K : B → Law A) (q : Law A) :
    (p.bind K)*q = p.bind (fun x => K x * q) := by
  apply ext_E
  intro f
  simp only [E_mul,E_bind]

theorem ac_mul_right {p q : Law A} (h : p.AC q) (r : Law A) :
    (p*r).AC (q*r) := by
  rw [mul_bind p,mul_bind q]
  exact h.bind _

theorem ac_mul {p q u v : Law A} (h : p.AC q) (h' : u.AC v) :
    (p*u).AC (q*v) := by
  refine (ac_mul_right h u).trans ?_
  rw [mul_comm q,mul_comm q]
  exact ac_mul_right h' q

theorem KL_mul_le {p q : Law A} (h : p.AC q) (r : Law A) :
    (p*r).KL (q*r) ≤ p.KL q := by
  rw [mul_bind p,mul_bind q]
  exact KL_bind_le h _

omit [Fusion A] in
theorem ac_atom {p : Law A} {x : A} (hx : 0 < p x) : (atom x).AC p := by
  intro y hy
  by_cases h : y = x
  · exact h.symm ▸ hx
  simp [atom,h] at hy

theorem mul_atom_pos {p q : Law A} {x y : A} (hx : 0 < p x)
    (hy : 0 < q y) (z : A) (hz : 0 < Fusion.kernel x y z) : 0 < (p*q) z := by
  refine ac_mul (ac_atom hx) (ac_atom hy) z ?_
  rw [atom_mul_atom]
  exact hz

theorem mul_pos_iff (p q : Law A) (z : A) :
    0 < (p*q) z ↔ ∃ x y, 0 < p x ∧ 0 < q y ∧ 0 < Fusion.kernel x y z := by
  constructor
  · rw [mul_apply]
    intro h
    obtain ⟨x,hx,hx'⟩ := p.exists_of_E_pos h
    obtain ⟨y,hy,hz⟩ := q.exists_of_E_pos hx'
    exact ⟨x,y,hx,hy,hz⟩
  rintro ⟨x,y,hx,hy,hz⟩
  exact mul_atom_pos hx hy z hz

def product (x : I → A) : Law A := ∏ i, atom (x i)

theorem product_cons {n : ℕ} (x : A) (y : Fin n → A) :
    product (I := Fin (n+1)) (Fin.cons x y) = atom x * product y := by
  rw [product,Fin.prod_univ_succ]
  simp [product]

theorem samples_product (p : Law A) (n : ℕ) :
    (p.samples (Fin n)).bind product = p^n := by
  induction n with
  | zero =>
    apply ext_E
    intro f
    simp only [E_bind,pow_zero]
    have h (x : Fin 0 → A) : product x = 1 := by simp [product]
    simp only [h,E_const]
  | succ n ih =>
    apply ext_E
    intro f
    rw [E_bind,E_samples_succ,pow_succ',← ih,mul_bind,E_bind]
    refine p.E_congr fun x _ => ?_
    rw [mul_comm (atom x),bind_mul,E_bind]
    exact E_congr _ fun y _ => by rw [product_cons,mul_comm]

theorem samples_product_ac (p : Law A) {n : ℕ} (v : Law A) {y : Fin n → A}
    (hy : 0 < p.samples _ y) : (product y * v).AC (p^n * v) := by
  apply ac_mul_right
  rw [← samples_product]
  exact ac_bind _ _ hy

theorem bind_product_mul (p : Law A) (n : ℕ) (v : Law A) :
    (p.samples (Fin n)).bind (fun y => product y * v) = p^n * v := by
  rw [← bind_mul,samples_product]

theorem iid_product (p : Law A) [DecidableEq I] {n : ℕ} (hI : Fintype.card I = n)
    (f : Law A → ℝ) :
    (p.samples I).E (fun x => f (product x)) =
    (p.samples (Fin n)).E (fun y => f (product y)) := by
  let e := Fintype.equivFinOfCardEq hI
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl A)) _ _ fun x => ?_
  simp only [samples_apply,product,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply]
  rw [Equiv.prod_comp e.symm (fun i => p (x i)),
      Equiv.prod_comp e.symm (fun i => atom (x i))]

theorem iid_joint (p : Law A) [DecidableEq I] {n : ℕ} (hI : Fintype.card I = n)
    (i : I) (f : A → Law A → ℝ) :
    (p.samples I).E (fun x => f (x i) (product x)) =
    p.E (fun a => (p.samples (Fin (n-1))).E fun y => f a (atom a * product y)) := by
  let J := {j // j ≠ i}
  have hJ : Fintype.card J = n-1 := by
    dsimp [J]
    rw [Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq,hI]
  calc
    _ = p.E (fun a => (p.samples J).E fun y => f a (atom a * product y)) := by
      calc
        _ = ∑ z : A × (J → A), p z.1 *
            (p.samples J z.2 * f z.1 (atom z.1 * product z.2)) := by
          refine Fintype.sum_equiv (Equiv.funSplitAt i A) _ _ fun x => ?_
          dsimp only
          rw [samples_apply,Fintype.prod_eq_mul_prod_subtype_ne _ i,
              product,Fintype.prod_eq_mul_prod_subtype_ne _ i,mul_assoc]
          rfl
        _ = _ := by rw [Fintype.sum_prod_type]; simp only [E,mul_sum]
    _ = _ := p.E_congr fun a _ => iid_product p hJ (fun y => f a (atom a * y))

end GroupEntropy
end LogRank
end

-- LogRank.Heat.Laws
noncomputable section
namespace LogRank.Entropy.Law
open Finset Real
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (μ : Law A)

def push (f : A → B) : Law B := μ.bind fun x => atom (f x)

theorem push_apply (f : A → B) (b : B) :
    μ.push f b = μ.E (fun x => if f x = b then 1 else 0) := by
  simp only [push,bind_apply,atom,eq_comm]

theorem E_push (f : A → B) (g : B → ℝ) :
    (μ.push f).E g = μ.E (fun x => g (f x)) := by simp [push,E_bind]

theorem push_comp (f : A → B) (g : B → C) :
    (μ.push f).push g = μ.push (g ∘ f) := by
  apply ext_E
  intro h
  rw [E_push,E_push,E_push]
  rfl

theorem push_pos_iff (f : A → B) (b : B) :
    0 < μ.push f b ↔ ∃ x, 0 < μ x ∧ f x = b := by
  have hz (x) : (0 : ℝ) < (if b = f x then 1 else 0) ↔ f x = b := by
    by_cases h : b = f x <;> simp [h,eq_comm]
  simp only [push,bind_pos_iff,atom,hz]

theorem le_push (f : A → B) (x : A) : μ x ≤ μ.push f (f x) := by
  rw [push_apply]
  calc
    _ = μ x * (if f x = f x then 1 else 0) := by simp
    _ ≤ _ := single_le_sum (f := fun y => μ y * (if f y = f x then 1 else 0))
      (fun y _ => mul_nonneg (μ.nn _) (by split <;> simp)) (mem_univ _)

theorem AC.push {μ ν : Law A} (h : μ.AC ν) (f : A → B) :
    (μ.push f).AC (ν.push f) := h.bind _

theorem KL_push_le {μ ν : Law A} (h : μ.AC ν) (f : A → B) :
    (μ.push f).KL (ν.push f) ≤ μ.KL ν := KL_bind_le h _

theorem push_dom {μ ν : Law A} {c : ℝ} (hd : ∀ x, μ x ≤ c * ν x) (f : A → B)
    (b : B) : μ.push f b ≤ c * ν.push f b := by
  rw [push_apply,push_apply]
  exact μ.E_dom ν hd fun _ => by split <;> simp

theorem H_push_le (f : A → B) : (μ.push f).H ≤ μ.H := by
  rw [H,H,E_push,neg_le_neg_iff]
  exact μ.E_mono fun x hx => log_le_log hx (μ.le_push f x)

theorem KL_le_log {μ ν : Law A} {c : ℝ} (hc : 0 < c) (hd : ∀ x, μ x ≤ c * ν x) :
    μ.KL ν ≤ log c := by
  refine μ.E_le_of_forall_le fun x hx => ?_
  have hn := pos_of_mul_pos_right (hx.trans_le (hd x)) hc.le
  have hl := log_le_log hx (hd x)
  rw [log_mul hc.ne' hn.ne'] at hl
  linarith

section Product
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  (p : ∀ i, Law (X i))

def tensor : Law (∀ i, X i) where
  mass x := ∏ i, p i (x i)
  nn _ := prod_nonneg fun i _ => (p i).nn _
  total := by rw [← Fintype.prod_sum (fun i a => p i a)]; simp [Law.total]

theorem tensor_apply (x : ∀ i, X i) : tensor p x = ∏ i, p i (x i) := rfl

theorem tensor_const (μ : Law A) : tensor (fun _ : I => μ) = μ.samples I := rfl

theorem tensor_pos {x : ∀ i, X i} (hx : 0 < tensor p x) (i : I) : 0 < p i (x i) := by
  refine lt_of_le_of_ne ((p i).nn _) fun h => hx.ne' ?_
  exact prod_eq_zero (mem_univ i) h.symm

theorem tensor_pos_iff (x : ∀ i, X i) :
    0 < tensor p x ↔ ∀ i, 0 < p i (x i) :=
  ⟨fun h => tensor_pos p h,fun h => prod_pos (fun _ _ => h _)⟩

theorem E_tensor_split (i : I) (f : (∀ i, X i) → ℝ) :
    (tensor p).E f = (p i).E (fun a =>
      (tensor (fun j : {j // j ≠ i} => p j)).E fun y => f ((Equiv.piSplitAt i X).symm (a,y))) := by
  rw [E,← Equiv.sum_comp (Equiv.piSplitAt i X).symm _,Fintype.sum_prod_type]
  simp only [E,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [tensor_apply,Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [Equiv.piSplitAt_symm_apply,tensor_apply,mul_assoc]
  congr 2
  exact prod_congr rfl fun j _ => by simp only [dite_eq_right j.property]

theorem E_tensor_update (i : I) (f : (∀ i, X i) → ℝ) :
    (tensor p).E f =
      (tensor p).E (fun x => (p i).E fun a => f (Function.update x i a)) := by
  rw [E_tensor_split p i f,E_tensor_split p i (fun x => (p i).E _)]
  let v := tensor (fun j : {j // j ≠ i} => p j)
  have he (x a : X i) (y : ∀ j : {j // j ≠ i}, X j) :
      Function.update ((Equiv.piSplitAt i X).symm (x,y)) i a =
        (Equiv.piSplitAt i X).symm (a,y) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [Equiv.piSplitAt_symm_apply]
    rw [Function.update_of_ne hj]
    simp [Equiv.piSplitAt_symm_apply,hj]
  simp only [he,E_const]
  exact (p i).E_comm v _

theorem E_tensor_coord (i : I) (f : X i → ℝ) :
    (tensor p).E (fun x => f (x i)) = (p i).E f := by
  rw [E_tensor_update p i]
  simp

theorem push_tensor_coord (i : I) :
    (tensor p).push (fun x => x i) = p i := by
  apply ext_E
  intro f
  rw [E_push,E_tensor_coord]

theorem H_tensor : (tensor p).H = ∑ i, (p i).H := by
  have hh : (tensor p).E (fun x => log (tensor p x)) =
      (tensor p).E (fun x => ∑ i, log (p i (x i))) :=
    (tensor p).E_congr fun x hx => log_prod fun i _ => (tensor_pos p hx i).ne'
  rw [H,hh,E_sum]
  simp only [H,sum_neg_distrib]
  exact congrArg Neg.neg (sum_congr rfl fun i _ => E_tensor_coord p i (fun x => log (p i x)))

theorem KL_tensor (q : ∀ i, Law (X i)) (h : ∀ i, (p i).AC (q i)) :
    (tensor p).KL (tensor q) = ∑ i, (p i).KL (q i) := by
  have he : (tensor p).KL (tensor q) =
      (tensor p).E (fun x => ∑ i, (log (p i (x i)) - log (q i (x i)))) := by
    refine (tensor p).E_congr fun x hx => ?_
    rw [tensor_apply,tensor_apply,log_prod (fun i _ => (tensor_pos p hx i).ne'),
      log_prod (fun i _ => (h i _ (tensor_pos p hx i)).ne'),sum_sub_distrib]
  rw [he,E_sum]
  exact sum_congr rfl fun i _ =>
    E_tensor_coord p i (fun x => log (p i x) - log (q i x))

end Product

end LogRank.Entropy.Law
end

-- LogRank.Heat.Posterior
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (P : Ω → Prop)

def prob : ℝ := ∑ x, if P x then μ x else 0

theorem prob_E : μ.prob P = μ.E (fun x => if P x then 1 else 0) := by
  simp [prob,E,mul_ite]

theorem prob_nn : 0 ≤ μ.prob P :=
  sum_nonneg fun _ _ => by split; exact μ.nn _; exact le_rfl

theorem prob_le_one : μ.prob P ≤ 1 := by
  rw [prob_E]
  exact μ.E_le_of_forall_le fun _ _ => by split <;> simp

theorem prob_ge {x : Ω} (hx : P x) : μ x ≤ μ.prob P := by
  simpa only [prob,ite_eq_left hx] using
    single_le_sum (f := fun y => if P y then μ y else 0)
      (fun _ _ => by split; exact μ.nn _; exact le_rfl) (mem_univ x)

theorem prob_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : μ.prob P ≤ μ.prob Q := by
  refine sum_le_sum fun x _ => ?_
  by_cases hx : P x
  · rw [ite_eq_left hx,ite_eq_left (h _ hx)]
  rw [ite_eq_right hx]
  split; exact μ.nn _; exact le_rfl

theorem push_eq_prob {A : Type} [Fintype A] (Z : Ω → A) (a : A) :
    μ.push Z a = μ.prob (fun x => Z x = a) := by rw [prob_E,push_apply]

def condition : Law Ω := if h : 0 < μ.prob P then
    { mass := fun x => (if P x then μ x else 0) / μ.prob P
      nn := fun x => div_nonneg (by split; exact μ.nn _; exact le_rfl) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else μ

theorem condition_apply (h : 0 < μ.prob P) (x : Ω) :
    μ.condition P x = (if P x then μ x else 0) / μ.prob P := by
  rw [condition,dite_eq_left h]

theorem condition_pos_iff (h : 0 < μ.prob P) (x : Ω) :
    0 < μ.condition P x ↔ 0 < μ x ∧ P x := by
  rw [condition_apply _ _ h]
  by_cases hx : P x
  · rw [ite_eq_left hx,div_pos_iff_of_pos_right h,and_iff_left hx]
  simp [hx]

theorem E_condition (h : 0 < μ.prob P) (f : Ω → ℝ) :
    (μ.condition P).E f = μ.E (fun x => if P x then f x else 0) / μ.prob P := by
  simp only [E,condition_apply _ _ h,ite_mul,mul_ite,zero_mul,mul_zero,div_mul_eq_mul_div,
    ← sum_div]

theorem condition_dom (h : 0 < μ.prob P) (x : Ω) :
    μ.condition P x ≤ (μ.prob P)⁻¹ * μ x := by
  rw [condition_apply _ _ h,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.le)
  split; exact le_rfl; exact μ.nn _

end Entropy.Law

namespace Heat
open Entropy Entropy.Law
variable {Ω B A : Type} [Fintype Ω] (μ : Law Ω) (F : Ω → B)

def posterior (x : Ω) : Law Ω := μ.condition (fun y => F y = F x)

theorem fiber_pos {x : Ω} (hx : 0 < μ x) : 0 < μ.prob (fun y => F y = F x) :=
  hx.trans_le (μ.prob_ge _ rfl)

theorem posterior_apply {x : Ω} (hx : 0 < μ x) (y : Ω) :
    posterior μ F x y = (if F y = F x then μ y else 0) / μ.prob (fun z => F z = F x) :=
  μ.condition_apply _ (fiber_pos μ F hx) _

theorem posterior_eq {x y : Ω} (h : F x = F y) : posterior μ F x = posterior μ F y := by
  unfold posterior
  rw [h]

theorem posterior_pos_iff {x : Ω} (hx : 0 < μ x) (y : Ω) :
    0 < posterior μ F x y ↔ 0 < μ y ∧ F y = F x :=
  μ.condition_pos_iff _ (fiber_pos μ F hx) _

theorem posterior_self {x : Ω} (hx : 0 < μ x) : 0 < posterior μ F x x :=
  (posterior_pos_iff μ F hx x).mpr ⟨hx,rfl⟩

theorem balance (x y : Ω) : μ x * posterior μ F x y = μ y * posterior μ F y x := by
  rcases (μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
    rcases (μ.nn y).eq_or_lt with hy|hy
    · rw [← hy,zero_mul]
    rw [posterior_apply μ F hy,← hx,ite_self,zero_div,mul_zero]
  rw [posterior_apply μ F hx]
  rcases (μ.nn y).eq_or_lt with hy|hy
  · rw [← hy,ite_self,zero_div,mul_zero,zero_mul]
  rw [posterior_apply μ F hy]
  by_cases he : F x = F y
  · rw [ite_eq_left he.symm,ite_eq_left he,he,mul_div_assoc',mul_div_assoc',mul_comm (μ x)]
  simp [he,Ne.symm he]

theorem E_swap (f : Ω → Ω → ℝ) :
    μ.E (fun x => (posterior μ F x).E (f x)) =
      μ.E (fun y => (posterior μ F y).E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    rw [← mul_assoc,balance,mul_assoc]

theorem E_posterior (f : Ω → ℝ) :
    μ.E (fun x => (posterior μ F x).E f) = μ.E f := by
  rw [E_swap μ F (fun _ => f)]
  simp only [E_const]

theorem E_fiber (f : Ω → Ω → ℝ)
    (hf : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → f x y = f y y) :
    μ.E (fun x => (posterior μ F x).E (f x)) = μ.E (fun y => f y y) := by
  rw [← E_posterior μ F (fun y => f y y)]
  refine μ.E_congr fun x hx => (posterior μ F x).E_congr fun y hy => ?_
  obtain ⟨hy,he⟩ := (posterior_pos_iff μ F hx y).mp hy
  exact hf x y hx hy he.symm

variable [Fintype A] (Z : Ω → A)

def surprise (x : Ω) : ℝ := -log ((posterior μ F x).push Z (Z x))

def condH : ℝ := μ.E (surprise μ F Z)

def truncH (L : ℝ) : ℝ := μ.E (fun x => min (surprise μ F Z x) L)

theorem observation_pos {x : Ω} (hx : 0 < μ x) : 0 < (posterior μ F x).push Z (Z x) :=
  (posterior_self μ F hx).trans_le ((posterior μ F x).le_push Z x)

theorem surprise_nn (x : Ω) : 0 ≤ surprise μ F Z x :=
  neg_nonneg.mpr (log_nonpos (Law.nn _ _) (Law.le_one _ _))

theorem condH_nn : 0 ≤ condH μ F Z := μ.E_nonneg (surprise_nn μ F Z)

theorem condH_eq : condH μ F Z = μ.E (fun x => ((posterior μ F x).push Z).H) := by
  unfold condH surprise H
  simp_rw [E_push,← E_neg]
  exact (E_fiber μ F (fun x y => -log ((posterior μ F x).push Z (Z y)))
    (fun x y _ _ he => by rw [posterior_eq μ F he])).symm

end Heat
end LogRank
end

-- LogRank.PowersEntropy.Spec
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

abbrev Mat (ι : Type) := Matrix ι ι ℝ

variable {ι κ X J I : Type} [Fintype ι] [Fintype κ] [Fintype X] [Fintype J] [Fintype I]

structure State (ι : Type) [Fintype ι] where
  A : Mat ι
  psd : A.PosSemidef
  tr : A.trace = 1

def quad (F : Mat ι) (v : ι → ℝ) : ℝ := v ⬝ᵥ (F *ᵥ v)

def projector (v : ι → ℝ) : Mat ι := vecMulVec v v

def Contractive [DecidableEq ι] (F : Mat ι) : Prop :=
  F.PosSemidef ∧ (1 - F).PosSemidef

def ptr (T : Mat (ι × κ)) : Mat κ :=
  Matrix.of fun j k => ∑ i : ι, T (i,j) (i,k)

namespace State
variable (ρ σ : State ι)

def AC : Prop := ∀ v, quad σ.A v = 0 → quad ρ.A v = 0

variable [DecidableEq ι]

def eigen : ι → ℝ := ρ.psd.isHermitian.eigenvalues

def U : Mat ι := ρ.psd.isHermitian.eigenvectorUnitary

def logM : Mat ι := ρ.U * diagonal (fun i => log (ρ.eigen i)) * ρ.Uᵀ

def H : ℝ := -∑ i, ρ.eigen i * log (ρ.eigen i)

def rel : ℝ := (ρ.A * (ρ.logM - σ.logM)).trace

end State

structure Measurement (J ι : Type) [Fintype J] [Fintype ι] [DecidableEq ι] where
  F : J → Mat ι
  symm : ∀ j, (F j)ᵀ = F j
  idem : ∀ j, F j * F j = F j
  orth : ∀ j k, j ≠ k → F j * F k = 0
  total : ∑ j, F j = 1

def Measurement.mass [DecidableEq ι] (M : Measurement J ι) (ρ : State ι) (j : J) : ℝ :=
  (M.F j * ρ.A).trace

structure Ensemble (X ι : Type) [Fintype X] [Fintype ι] where
  μ : Law X
  s : X → ι → ℝ
  unit : ∀ x, 0 < μ x → s x ⬝ᵥ s x = 1

def tensorVec (v : I → ι → ℝ) : (I → ι) → ℝ := fun a => ∏ i, v i (a i)

def tensorMat (M : I → Mat ι) : Mat (I → ι) :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

lemma tensorVec_dot [DecidableEq I] (v w : I → ι → ℝ) :
    tensorVec v ⬝ᵥ tensorVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [tensorVec,dotProduct,← Finset.prod_mul_distrib,Fintype.prod_sum]

namespace Ensemble
variable (e : Ensemble X ι)

def state : State ι where
  A := ∑ x, e.μ x • projector (e.s x)
  psd := by
    refine posSemidef_sum _ fun x _ => PosSemidef.smul ?_ (e.μ.nn x)
    simpa only [projector,star_trivial] using posSemidef_vecMulVec_self_star (e.s x)
  tr := by
    rw [trace_sum,← e.μ.total]
    refine sum_congr rfl fun x _ => ?_
    rw [trace_smul,projector,trace_vecMulVec,smul_eq_mul]
    rcases (e.μ.nn x).eq_or_lt with h|h
    · rw [← h,zero_mul]
    rw [e.unit x h,mul_one]

def test (F : Mat ι) (x : X) : ℝ := quad F (e.s x)

def Isotropic (C : ℝ) : Prop := ∀ F : Mat ι, F.PosSemidef →
  e.μ.E (e.test F) ≤ C * F.trace / Fintype.card ι

def Cap [DecidableEq ι] (C c K : ℝ) : Prop :=
  ∀ F : Mat ι, Contractive F → ∀ h : ℝ, 0 < h →
    e.μ.prob (fun x => e.μ.E (e.test F) + h < e.test F x) ≤ C * exp (-c * K * h^2)

def copies (I : Type) [Fintype I] [DecidableEq I] : Ensemble X (I → ι) where
  μ := e.μ
  s := fun x => tensorVec fun _ => e.s x
  unit := by
    intro x hx
    rw [tensorVec_dot]
    simp only [e.unit x hx,prod_const_one]

def ρ (n : ℕ) := (e.copies (Fin n)).state

def H [DecidableEq ι] (n : ℕ) := (e.ρ n).H

end Ensemble
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Basic
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X]

lemma quad_trace (F : Mat ι) (v : ι → ℝ) : quad F v = (F * projector v).trace := by
  rw [projector,mul_vecMulVec,trace_vecMulVec,quad,dotProduct_comm]

lemma quad_nonneg {F : Mat ι} (hF : F.PosSemidef) (v : ι → ℝ) : 0 ≤ quad F v := by
  simpa only [quad,star_trivial] using hF.dotProduct_mulVec_nonneg v

lemma quad_sum {J : Type} (s : Finset J) (F : J → Mat ι) (v : ι → ℝ) :
    quad (∑ i ∈ s, F i) v = ∑ i ∈ s, quad (F i) v := by
  simp only [quad_trace,Finset.sum_mul,trace_sum]

lemma quad_smul (r : ℝ) (F : Mat ι) (v : ι → ℝ) :
    quad (r • F) v = r * quad F v := by
  simp only [quad_trace,Matrix.smul_mul,trace_smul,smul_eq_mul]

lemma quad_sub (F G : Mat ι) (v : ι → ℝ) :
    quad (F-G) v = quad F v - quad G v := by
  simp only [quad_trace,sub_mul,trace_sub]

lemma quad_one [DecidableEq ι] (v : ι → ℝ) : quad (1 : Mat ι) v = v ⬝ᵥ v := by
  rw [quad,one_mulVec]

lemma quad_projector (v w : ι → ℝ) : quad (projector v) w = (v ⬝ᵥ w)^2 := by
  rw [quad_trace,projector,projector,mul_vecMulVec,trace_vecMulVec,vecMulVec_mulVec]
  have he : MulOpposite.op (v ⬝ᵥ w) • v = (v ⬝ᵥ w) • v := by
    ext i
    simp [mul_comm]
  rw [he,smul_dotProduct,smul_eq_mul,sq]

lemma quad_compress (T : Matrix ι κ ℝ) (F : Mat ι) (v : κ → ℝ) :
    quad (Tᵀ * F * T) v = quad F (T *ᵥ v) := by
  rw [quad,quad,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose]

omit [Fintype ι] in
lemma posSemidef_projector (v : ι → ℝ) : (projector v).PosSemidef := by
  simpa only [projector,star_trivial] using posSemidef_vecMulVec_self_star v

lemma quad_state (e : Ensemble X ι) (v : ι → ℝ) :
    quad e.state.A v = e.μ.E (fun x => (e.s x ⬝ᵥ v)^2) := by
  simp only [Ensemble.state,quad_sum,quad_smul,quad_projector,Law.E]

lemma Ensemble.mean_test (e : Ensemble X ι) (F : Mat ι) :
    e.μ.E (e.test F) = (F * e.state.A).trace := by
  simp only [Law.E,test,quad_trace,state,Finset.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]

lemma Ensemble.iso_quad (e : Ensemble X ι) {C : ℝ} (h : e.Isotropic C) (v : ι → ℝ) :
    quad e.state.A v ≤ C * (v ⬝ᵥ v) / Fintype.card ι := by
  rw [quad_trace,trace_mul_comm,← e.mean_test]
  simpa only [projector,trace_vecMulVec] using h (projector v) (posSemidef_projector v)

namespace State

variable (ρ : State ι) [DecidableEq ι]

set_option maxRecDepth 4096 in
lemma U_left : ρ.Uᵀ * ρ.U = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_star_mul_self ρ.psd.isHermitian.eigenvectorUnitary

set_option maxRecDepth 4096 in
lemma U_right : ρ.U * ρ.Uᵀ = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_mul_star_self ρ.psd.isHermitian.eigenvectorUnitary

set_option maxRecDepth 4096 in
lemma spectral : ρ.U * diagonal ρ.eigen * ρ.Uᵀ = ρ.A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (ρ.psd.isHermitian.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

lemma eigen_nonneg (i : ι) : 0 ≤ ρ.eigen i := by
  rw [eigen,Matrix.IsHermitian.eigenvalues_eq]
  exact ρ.psd.dotProduct_mulVec_nonneg _

lemma eigen_sum : ∑ i, ρ.eigen i = 1 := by
  rw [← ρ.tr,← ρ.spectral,trace_mul_cycle,ρ.U_left,one_mul,trace_diagonal]

def spectrum : Law ι := ⟨ρ.eigen,ρ.eigen_nonneg,ρ.eigen_sum⟩

lemma H_spectrum : ρ.H = ρ.spectrum.H := rfl

lemma H_nonneg : 0 ≤ ρ.H := ρ.spectrum.H_nonneg

lemma trace_log_self : (ρ.A * ρ.logM).trace = -ρ.H := by
  rw [← ρ.spectral,logM,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ.U * diagonal ρ.eigen),ρ.U_left,Matrix.mul_one,
    Matrix.mul_assoc ρ.U,diagonal_mul_diagonal,trace_mul_cycle,
    ρ.U_left,one_mul,trace_diagonal,H,neg_neg]

lemma rel_eq (σ : State ι) : ρ.rel σ = -ρ.H - (ρ.A * σ.logM).trace := by
  rw [rel,mul_sub,trace_sub,trace_log_self]

end State
end LogRank.PowersEntropy
end

-- LogRank.SongZhang.Basic
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]

def hs2 (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

def second (p : Law X) (u : X → ι → ℝ) : Mat ι :=
  ∑ x, p x • projector (u x)

def White [DecidableEq ι] (p : Law X) (u : X → ι → ℝ) : Prop :=
  second p u = 1

def Quadratic (p : Law X) (u : X → ι → ℝ) (V : ℝ) : Prop :=
  ∀ F : Mat ι, p.E (fun x => (quad F (u x) - F.trace)^2) ≤ V * hs2 F

end LogRank.SongZhang
end

-- LogRank.SongZhang.Algebra
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma dot_nn (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg v

lemma dot_eq_zero {v : ι → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  simpa only [star_trivial] using dotProduct_star_self_eq_zero (v := v)

lemma dot_sq (v : ι → ℝ) : v ⬝ᵥ v = ∑ i, (v i)^2 := by simp only [dotProduct,sq]

lemma dot_cs (v w : ι → ℝ) : (v ⬝ᵥ w)^2 ≤ v ⬝ᵥ v * (w ⬝ᵥ w) := by
  rw [dot_sq,dot_sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma dot_scale (r : ℝ) (v : ι → ℝ) : (r • v) ⬝ᵥ (r • v) = r^2 * (v ⬝ᵥ v) := by
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]

lemma dot_sub_sq (v w : ι → ℝ) :
    (v-w) ⬝ᵥ (v-w) = v ⬝ᵥ v + w ⬝ᵥ w - 2 * (v ⬝ᵥ w) := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w v]
  ring

lemma quad_scale (A : Mat ι) (r : ℝ) (v : ι → ℝ) :
    quad A (r • v) = r^2 * quad A v := by
  simp only [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]

lemma quad_plus (A B : Mat ι) (v : ι → ℝ) : quad (A+B) v = quad A v + quad B v := by
  simp only [quad,add_mulVec,dotProduct_add]

lemma quad_gram (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    quad (Aᵀ * A) v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [quad,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

lemma mv_dot (A : Matrix ι κ ℝ) (v : ι → ℝ) (w : κ → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ v) ⬝ᵥ w := by rw [dotProduct_mulVec,mulVec_transpose]

omit [Fintype ι] [Fintype τ] in
lemma col_mul (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) (j : τ) :
    (A * B).col j = A *ᵥ B.col j := rfl

omit [Fintype κ] [Fintype τ] in
lemma gram_dot (A : Matrix ι κ ℝ) (B : Matrix ι τ ℝ) (i : κ) (j : τ) :
    (Aᵀ * B) i j = A.col i ⬝ᵥ B.col j := rfl

omit [Fintype κ] in
lemma gram_entry (A : Matrix ι κ ℝ) (F : Mat ι) (i : κ) :
    (Aᵀ * F * A) i i = quad F (A.col i) := by
  rw [Matrix.mul_assoc,gram_dot,col_mul,quad]

lemma hs2_nn (A : Matrix ι κ ℝ) : 0 ≤ hs2 A := by unfold hs2; positivity

lemma hs2_trace (A : Matrix ι κ ℝ) : hs2 A = (A * Aᵀ).trace := by
  simp only [hs2,trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

lemma hs2_tr (A : Matrix ι κ ℝ) : hs2 A = (Aᵀ * A).trace :=
  (hs2_trace A).trans (trace_mul_comm _ _)

lemma hs2_transpose (A : Matrix ι κ ℝ) : hs2 Aᵀ = hs2 A := by
  rw [hs2_trace,transpose_transpose,← hs2_tr]

lemma hs2_cols (A : Matrix ι κ ℝ) : hs2 A = ∑ j, A.col j ⬝ᵥ A.col j := by
  rw [hs2_tr]
  rfl

lemma hs2_scale (r : ℝ) (A : Matrix ι κ ℝ) : hs2 (r • A) = r^2 * hs2 A := by
  simp only [hs2,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma hs2_cs (A B : Matrix ι κ ℝ) :
    ((Aᵀ * B).trace)^2 ≤ hs2 A * hs2 B := by
  rw [← hs2_transpose A,← hs2_transpose B]
  simpa only [Fintype.sum_prod_type,trace,diag_apply,Matrix.mul_apply,hs2,transpose_apply] using
    sum_mul_sq_le_sq_mul_sq univ (fun ij : κ × ι => A ij.2 ij.1) (fun ij => B ij.2 ij.1)

lemma hs2_left {A : Matrix ι κ ℝ} [DecidableEq κ] (h : Aᵀ * A = 1) (B : Matrix κ τ ℝ) :
    hs2 (A * B) = hs2 B := by
  rw [hs2_tr,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,h,Matrix.one_mul,← hs2_tr]

lemma hs2_right {A : Matrix ι κ ℝ} [DecidableEq ι] (h : A * Aᵀ = 1) (B : Matrix τ ι ℝ) :
    hs2 (B * A) = hs2 B := by
  rw [hs2_trace,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A,h,Matrix.one_mul,← hs2_trace]

omit [Fintype ι] in
lemma symm_of_psd {A : Mat ι} (hA : A.PosSemidef) : Aᵀ = A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hA.isHermitian

omit [Fintype κ] in
lemma gram_psd (A : Matrix ι κ ℝ) : (Aᵀ * A).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self A

omit [Fintype κ] in
lemma psd_compress {F : Mat ι} (h : F.PosSemidef) (A : Matrix ι κ ℝ) :
    (Aᵀ * F * A).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.conjTranspose_mul_mul_same A

lemma psd_of_quad {F : Mat ι} (hs : Fᵀ = F) (h : ∀ v, 0 ≤ quad F v) : F.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨by rwa [IsHermitian,conjTranspose_eq_transpose_of_trivial],
    by simpa only [star_trivial,quad] using h⟩

def Dom (A B : Mat ι) : Prop := ∀ v, quad A v ≤ quad B v

lemma Dom.of_psd {A B : Mat ι} (h : (B-A).PosSemidef) : Dom A B := by
  intro v
  rw [← sub_nonneg,← quad_sub]
  exact quad_nonneg h v

lemma Dom.psd {A B : Mat ι} (h : Dom A B) (ha : Aᵀ = A) (hb : Bᵀ = B) :
    (B-A).PosSemidef :=
  psd_of_quad (by rw [transpose_sub,hb,ha]) fun v => by rw [quad_sub]; exact sub_nonneg.mpr (h v)

lemma Dom.trans {A B C : Mat ι} (h : Dom A B) (k : Dom B C) :
    Dom A C := fun v => le_trans (h v) (k v)

lemma Dom.refl (A : Mat ι) : Dom A A := fun _ => le_rfl

lemma Dom.scale {A B : Mat ι} (h : Dom A B) {r : ℝ} (hr : 0 ≤ r) :
    Dom (r • A) (r • B) := by
  intro v
  rw [quad_smul,quad_smul]
  exact mul_le_mul_of_nonneg_left (h v) hr

lemma Dom.plus {A B C D : Mat ι} (h : Dom A B) (k : Dom C D) :
    Dom (A+C) (B+D) := by
  intro v
  rw [quad_plus,quad_plus]
  exact add_le_add (h v) (k v)

lemma Dom.compress {A B : Mat ι} (h : Dom A B) (T : Matrix ι κ ℝ) :
    Dom (Tᵀ * A * T) (Tᵀ * B * T) := by
  intro v
  rw [quad_compress,quad_compress]
  exact h _

lemma Dom.entry {A B : Mat ι} (h : Dom A B) (i : ι) : A i i ≤ B i i := by
  simpa [quad,mulVec,dotProduct_single,single_dotProduct] using h (Pi.single i 1)

lemma Dom.trace_le {A B : Mat ι} (h : Dom A B) : A.trace ≤ B.trace :=
  sum_le_sum fun i _ => h.entry i

lemma Dom.sum {α : Type} (s : Finset α) {A B : α → Mat ι} (h : ∀ j ∈ s, Dom (A j) (B j)) :
    Dom (∑ j ∈ s, A j) (∑ j ∈ s, B j) := by
  intro v
  rw [quad_sum,quad_sum]
  exact sum_le_sum fun i hi => h i hi v

end LogRank.SongZhang.Gram
end

-- LogRank.SongZhang.Spectral
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

structure Frame (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Mat ι
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1

namespace Frame
variable (e : Frame ι)

def op (f : ι → ℝ) := e.U * diagonal f * e.Uᵀ

lemma op_symm (f : ι → ℝ) : (e.op f)ᵀ = e.op f := by
  rw [op,transpose_mul,transpose_transpose,transpose_mul,diagonal_transpose,Matrix.mul_assoc]

lemma op_mul (f g : ι → ℝ) : e.op f * e.op g = e.op (fun i => f i * g i) := by
  simp only [op,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ e.Uᵀ,e.left,Matrix.mul_one,Matrix.mul_assoc e.U,
    diagonal_mul_diagonal]

lemma op_sub (f g : ι → ℝ) : e.op f - e.op g = e.op (fun i => f i - g i) := by
  simp only [op,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]

lemma op_add (f g : ι → ℝ) : e.op f + e.op g = e.op (fun i => f i + g i) := by
  simp only [op,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]

lemma op_scale (a : ℝ) (f : ι → ℝ) : a • e.op f = e.op (fun i => a * f i) := by
  change _ = e.U * diagonal (a • f) * e.Uᵀ
  rw [op,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

lemma op_one : e.op (fun _ => 1) = 1 := by rw [op,diagonal_one,Matrix.mul_one,e.right]

lemma op_zero : e.op (fun _ => 0) = 0 := by simp [op]

lemma op_trace (f : ι → ℝ) : (e.op f).trace = ∑ i, f i := by
  rw [op,trace_mul_cycle,e.left,Matrix.one_mul,trace_diagonal]

lemma op_det (f : ι → ℝ) : (e.op f).det = ∏ i, f i := by
  have h := congrArg Matrix.det e.left
  rw [det_mul,det_one] at h
  rw [op,det_mul,det_mul,det_diagonal,mul_comm,← mul_assoc,h,one_mul]

lemma op_psd {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) : (e.op f).PosSemidef := by
  simpa only [op,transpose_transpose] using
    psd_compress (posSemidef_diagonal_iff.mpr hf) e.Uᵀ

lemma op_dom {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : Dom (e.op f) (e.op g) := by
  apply Dom.of_psd
  rw [op_sub]
  exact op_psd _ fun i => sub_nonneg.mpr (h i)

lemma op_act (f : ι → ℝ) : e.op f * e.U = e.U * diagonal f := by
  rw [op,Matrix.mul_assoc _ e.Uᵀ,e.left,Matrix.mul_one]

lemma act_op (f : ι → ℝ) : e.Uᵀ * e.op f = diagonal f * e.Uᵀ := by
  simp only [op,← Matrix.mul_assoc,e.left,Matrix.one_mul]

lemma op_basis (f : ι → ℝ) (i : ι) : quad (e.op f) (e.U.col i) = f i := by
  rw [← gram_entry,act_op,Matrix.mul_assoc,e.left,Matrix.mul_one,diagonal_apply_eq]

lemma op_nn {f : ι → ℝ} (h : (e.op f).PosSemidef) (i : ι) : 0 ≤ f i := by
  rw [← e.op_basis f i]
  exact quad_nonneg h _

lemma col_unit (i : ι) : e.U.col i ⬝ᵥ e.U.col i = 1 := by
  rw [← gram_dot,e.left,Matrix.one_apply_eq]

lemma op_pos {f : ι → ℝ} (h : (e.op f).PosDef) (i : ι) : 0 < f i := by
  have hu : e.U.col i ≠ 0 := fun h0 => by
    have := e.col_unit i
    rw [h0,zero_dotProduct] at this
    exact zero_ne_one this
  rw [← e.op_basis f i,quad,← star_trivial (e.U.col i)]
  simpa only [star_trivial] using h.dotProduct_mulVec_pos hu

lemma op_inverse {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    (e.op f)⁻¹ = e.op (fun i => (f i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [op_mul,← e.op_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (hf i).ne')

lemma op_PD {f : ι → ℝ} (hf : ∀ i, 0 < f i) : (e.op f).PosDef := by
  rw [(e.op_psd (fun i => (hf i).le)).posDef_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det,e.op_det,isUnit_iff_ne_zero]
  exact (prod_pos fun i _ => hf i).ne'

lemma trace_op (A : Mat ι) (f : ι → ℝ) :
    (A * e.op f).trace = ∑ i, f i * quad A (e.U.col i) := by
  rw [op,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  simp only [trace,diag_apply,Matrix.mul_diagonal,gram_entry,mul_comm]

end Frame

def frame {A : Mat ι} (h : A.IsHermitian) : Frame ι where
  U := h.eigenvectorUnitary
  left := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  right := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary

lemma spectral {A : Mat ι} (h : A.IsHermitian) :
    (frame h).op h.eigenvalues = A := by
  rw [Frame.op,← conjTranspose_eq_transpose_of_trivial]
  exact (h.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)).symm

lemma spectral_nn {A : Mat ι} (h : A.PosSemidef) (i : ι) :
    0 ≤ h.isHermitian.eigenvalues i :=
  (frame h.isHermitian).op_nn (by rw [spectral]; exact h) i

def root {A : Mat ι} (h : A.PosSemidef) : Mat ι :=
  (frame h.isHermitian).op fun i => √(h.isHermitian.eigenvalues i)

lemma root_psd {A : Mat ι} (h : A.PosSemidef) : (root h).PosSemidef :=
  Frame.op_psd _ fun _ => sqrt_nonneg _

lemma root_symm {A : Mat ι} (h : A.PosSemidef) : (root h)ᵀ = root h :=
  symm_of_psd (root_psd h)

lemma root_mul {A : Mat ι} (h : A.PosSemidef) : root h * root h = A := by
  unfold root
  rw [Frame.op_mul]
  simpa only [Real.mul_self_sqrt (spectral_nn h _)] using spectral h.isHermitian

lemma root_pd {A : Mat ι} (h : A.PosDef) : (root h.posSemidef).PosDef :=
  Frame.op_PD _ fun i => sqrt_pos.mpr
    ((frame h.isHermitian).op_pos (by rw [spectral]; exact h) i)

lemma root_gram {A : Mat ι} (h : A.PosSemidef) : (root h)ᵀ * root h = A := by
  rw [root_symm,root_mul]

lemma psd_pair {A B : Mat ι} (h : A.PosSemidef) (k : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  rw [← root_gram k,← Matrix.mul_assoc,trace_mul_cycle,root_symm]
  simpa only [root_symm] using (psd_compress h (root k)).trace_nonneg

lemma Dom.pair {A B C : Mat ι} (h : Dom A B) (k : C.PosSemidef) :
    (A * C).trace ≤ (B * C).trace := by
  have t := (h.compress (root k)).trace_le
  rwa [trace_mul_cycle,trace_mul_cycle (root k)ᵀ,root_symm,root_mul,
    trace_mul_comm,trace_mul_comm C B] at t

end LogRank.SongZhang.Gram
end

-- LogRank.SongZhang.Least
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def Small (A : Matrix ι κ ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ v

lemma Small.comp {A : Matrix ι κ ℝ} {B : Matrix κ τ ℝ}
    (ha : Small A) (hb : Small B) : Small (A * B) := by
  intro v
  rw [← mulVec_mulVec]
  exact le_trans (ha _) (hb _)

lemma Small.transpose {A : Matrix ι κ ℝ} (ha : Small A) : Small Aᵀ := by
  intro v
  let w := Aᵀ *ᵥ v
  have h : (w ⬝ᵥ w)^2 ≤ v ⬝ᵥ v * (w ⬝ᵥ w) := by
    have t := dot_cs v (A *ᵥ w)
    rw [mv_dot] at t
    exact t.trans (mul_le_mul_of_nonneg_left (ha w) (dot_nn _))
  change w ⬝ᵥ w ≤ v ⬝ᵥ v
  by_contra! ht
  nlinarith [dot_nn v]

lemma Small.hs_left {A : Matrix ι κ ℝ} (h : Small A) (B : Matrix κ τ ℝ) :
    hs2 (A * B) ≤ hs2 B := by
  rw [hs2_cols,hs2_cols]
  exact sum_le_sum fun j _ => h (B.col j)

lemma Small.hs_right {A : Matrix ι κ ℝ} (h : Small A) (B : Matrix τ ι ℝ) :
    hs2 (B * A) ≤ hs2 B := by
  rw [← hs2_transpose,transpose_mul,← hs2_transpose B]
  exact h.transpose.hs_left _

lemma small_of_projection {P : Mat ι} (hs : Pᵀ = P) (he : P * P = P) : Small P := by
  intro v
  have h : v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [← quad_gram,hs,he,quad]
  have t := dot_nn (v - P *ᵥ v)
  rw [dot_sub_sq,h] at t
  linarith

variable [DecidableEq ι]

def pinv {A : Mat ι} (h : A.PosSemidef) :=
  (frame h.isHermitian).op fun i => (h.isHermitian.eigenvalues i)⁻¹

lemma pinv_symm {A : Mat ι} (h : A.PosSemidef) : (pinv h)ᵀ = pinv h :=
  Frame.op_symm _ _

lemma pinv_comm {A : Mat ι} (h : A.PosSemidef) : A * pinv h = pinv h * A := by
  have e := spectral h.isHermitian
  exact calc
    _ = (frame h.isHermitian).op h.isHermitian.eigenvalues * pinv h := by rw [e]
    _ = pinv h * (frame h.isHermitian).op h.isHermitian.eigenvalues := by
      rw [pinv,Frame.op_mul,Frame.op_mul]
      congr 1
      ext i
      exact mul_comm _ _
    _ = _ := by rw [e]

lemma pinv_left {A : Mat ι} (h : A.PosSemidef) : pinv h * A * pinv h = pinv h := by
  calc
    _ = pinv h * (frame h.isHermitian).op h.isHermitian.eigenvalues * pinv h := by
      rw [spectral]
    _ = _ := by
      simp only [pinv,Frame.op_mul]
      congr 1
      ext i
      generalize h.isHermitian.eigenvalues i = x
      by_cases hx : x = 0 <;> simp [hx]

lemma pinv_right {A : Mat ι} (h : A.PosSemidef) : A * pinv h * A = A := by
  calc
    _ = (frame h.isHermitian).op h.isHermitian.eigenvalues * pinv h *
        (frame h.isHermitian).op h.isHermitian.eigenvalues := by rw [spectral]
    _ = (frame h.isHermitian).op h.isHermitian.eigenvalues := by
      rw [pinv,Frame.op_mul,Frame.op_mul]
      congr 1
      ext i
      generalize h.isHermitian.eigenvalues i = x
      by_cases hx : x = 0 <;> simp [hx]
    _ = _ := spectral _

omit [DecidableEq ι] [Fintype ι] in
lemma cogram_psd (B : Matrix ι κ ℝ) : (B * Bᵀ).PosSemidef := by
  simpa only [transpose_transpose] using gram_psd Bᵀ

def back (B : Matrix ι κ ℝ) : Matrix κ ι ℝ := Bᵀ * pinv (cogram_psd B)

lemma back_symm (B : Matrix ι κ ℝ) : (back B * B)ᵀ = back B * B := by
  simp only [back,transpose_mul,transpose_transpose,pinv_symm,Matrix.mul_assoc]

lemma range_symm (B : Matrix ι κ ℝ) : (B * back B)ᵀ = B * back B := by
  rw [back,← Matrix.mul_assoc,transpose_mul,pinv_symm,symm_of_psd (cogram_psd B),pinv_comm]

lemma back_left (B : Matrix ι κ ℝ) : back B * B * back B = back B := by
  unfold back
  have h := pinv_left (cogram_psd B)
  rw [Matrix.mul_assoc,← Matrix.mul_assoc B,← Matrix.mul_assoc,Matrix.mul_assoc Bᵀ,
    Matrix.mul_assoc Bᵀ,h]

lemma back_small (B : Matrix ι κ ℝ) : Small (back B * B) :=
  small_of_projection (back_symm B) (by rw [← Matrix.mul_assoc,back_left])

lemma range_small (B : Matrix ι κ ℝ) : Small (B * back B) :=
  small_of_projection (range_symm B) (by rw [Matrix.mul_assoc,← Matrix.mul_assoc (back B),back_left])

lemma back_norm (B : Matrix ι κ ℝ) (v : ι → ℝ) :
    (back B *ᵥ v) ⬝ᵥ (back B *ᵥ v) = quad (pinv (cogram_psd B)) v := by
  rw [← quad_gram,back,transpose_mul,transpose_transpose,pinv_symm,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ B,pinv_left]

lemma solve_bound (B : Matrix ι κ ℝ) {v : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z, (z ⬝ᵥ v)^2 ≤ r * ((Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z))) :
    B *ᵥ (back B *ᵥ v) = v ∧ (back B *ᵥ v) ⬝ᵥ (back B *ᵥ v) ≤ r := by
  let d := pinv (cogram_psd B)
  let w := d *ᵥ v
  let y := Bᵀ *ᵥ w
  have he : y ⬝ᵥ y = w ⬝ᵥ v := by
    change (Bᵀ *ᵥ d *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ d *ᵥ v) = w ⬝ᵥ v
    rw [mulVec_mulVec]
    change (back B *ᵥ v) ⬝ᵥ (back B *ᵥ v) = w ⬝ᵥ v
    rw [back_norm,quad,dotProduct_comm]
  have h₁ : Bᵀ *ᵥ (v - B *ᵥ y) = 0 := by
    apply dot_eq_zero.mp
    rw [← quad_gram,transpose_transpose,quad,mulVec_sub]
    have he' : (B * Bᵀ) *ᵥ B *ᵥ y = (B * Bᵀ) *ᵥ v := by
      change _ *ᵥ B *ᵥ Bᵀ *ᵥ d *ᵥ v = _
      rw [mulVec_mulVec (d *ᵥ v),mulVec_mulVec v]
      unfold d
      rw [pinv_comm,mulVec_mulVec,← Matrix.mul_assoc,pinv_right]
    rw [he',sub_self,dotProduct_zero]
  have h₂ := h (v - B *ᵥ y)
  rw [h₁,zero_dotProduct,mul_zero] at h₂
  have h₃ : (v - B *ᵥ y) ⬝ᵥ (v - B *ᵥ y) = 0 := by
    rw [dotProduct_sub,mv_dot,h₁,zero_dotProduct,sub_zero]
    nlinarith
  have h₄ := h w
  change _ ≤ r * (y ⬝ᵥ y) at h₄
  rw [← he] at h₄
  have h₅ : y ⬝ᵥ y ≤ r := by
    by_contra! ht
    nlinarith
  have hy : back B *ᵥ v = y := by rw [back,← mulVec_mulVec]
  rw [hy]
  exact ⟨(sub_eq_zero.mp (dot_eq_zero.mp h₃)).symm,h₅⟩

lemma factor {A : Matrix ι τ ℝ} {B : Matrix ι κ ℝ}
    (h : Dom (A * Aᵀ) (B * Bᵀ)) : B * (back B * A) = A ∧ Small (back B * A) := by
  have ht (v : τ → ℝ) : B *ᵥ ((back B * A) *ᵥ v) = A *ᵥ v ∧
      ((back B * A) *ᵥ v) ⬝ᵥ ((back B * A) *ᵥ v) ≤ v ⬝ᵥ v := by
    rw [← mulVec_mulVec]
    apply solve_bound B (dot_nn v)
    intro z
    rw [mv_dot,mul_comm]
    refine (dot_cs _ _).trans (mul_le_mul_of_nonneg_right ?_ (dot_nn _))
    rw [← quad_gram,← quad_gram,transpose_transpose,transpose_transpose]
    exact h z
  refine ⟨?_,fun v => (ht v).2⟩
  ext i j
  have e := (ht (Pi.single j 1)).1
  rw [mulVec_mulVec,mulVec_single,mulVec_single] at e
  simpa only [MulOpposite.op_one,one_smul,col_apply] using congrFun e i

lemma back_right (B : Matrix ι κ ℝ) : B * back B * B = B := by
  rw [Matrix.mul_assoc]
  exact (factor (Dom.refl (B * Bᵀ))).1

end LogRank.SongZhang.Gram
end

-- LogRank.CubeJets.Tensor
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

abbrev Two (E : Type) := E × E
abbrev Four (E : Type) := Two (Two E)

def prodVec (x : V → ℝ) (y : W → ℝ) : V × W → ℝ :=
  fun i => x i.1 * y i.2

def inject (s : V → ℝ) (H : Matrix W I ℝ) : Matrix (V × W) I ℝ :=
  Matrix.of fun p i => s p.1 * H p.2 i

def sym (A : Matrix (Two V) I ℝ) : Matrix (Two V) I ℝ :=
  Matrix.of fun p i => (A p i + A p.swap i)/2

lemma kron_trans (A : Matrix V I ℝ) (B : Matrix W J ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

lemma kron_entry (A : Matrix V I ℝ) (B : Matrix W J ℝ) (p : V × W) (q : I × J) :
    (A ⊗ₖ B) p q = A p.1 q.1 * B p.2 q.2 := rfl

lemma sym_sym (A : Matrix (Two V) I ℝ) : sym (sym A) = sym A := by
  ext ⟨i,j⟩ k
  simp only [sym,of_apply,Prod.swap_prod_mk]
  ring

lemma sym_add (A B : Matrix (Two V) I ℝ) : sym (A + B) = sym A + sym B := by
  ext i j
  simp only [sym,of_apply,Matrix.add_apply]
  ring

lemma sym_sub (A B : Matrix (Two V) I ℝ) : sym (A - B) = sym A - sym B := by
  ext i j
  simp only [sym,of_apply,Matrix.sub_apply]
  ring

section
variable [Fintype V] [Fintype W]

lemma prod_dot (x x' : V → ℝ) (y y' : W → ℝ) :
    prodVec x y ⬝ᵥ prodVec x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  simp only [dotProduct,prodVec,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma prod_vecMul (x : V → ℝ) (y : W → ℝ) (A : Matrix V I ℝ) (B : Matrix W J ℝ) :
    prodVec x y ᵥ* (A ⊗ₖ B) = prodVec (x ᵥ* A) (y ᵥ* B) := by
  funext p
  exact prod_dot x (A.col p.1) y (B.col p.2)

lemma kron_cost [Fintype I] [Fintype J] (A : Matrix V I ℝ) (B : Matrix W J ℝ) :
    hs2 (A ⊗ₖ B) = hs2 A * hs2 B := by
  rw [hs2_tr,kron_trans,← mul_kronecker_mul,trace_kronecker,← hs2_tr,← hs2_tr]

lemma inject_cost [Fintype I] (s : V → ℝ) (H : Matrix W I ℝ) :
    hs2 (inject s H) = (s ⬝ᵥ s) * hs2 H := by
  simp only [hs2,inject,of_apply,Fintype.sum_prod_type,dot_sq,mul_pow,sum_mul]
  simp only [mul_sum]

omit [Fintype W] in
lemma sym_mul (A : Matrix (Two I) V ℝ) (B : Matrix V J ℝ) : sym (A * B) = sym A * B := by
  ext i j
  simp only [sym,of_apply,Matrix.mul_apply,← sum_add_distrib,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] [Fintype W] in
lemma inject_mul [Fintype I] (x : V → ℝ) (A : Matrix W I ℝ) (B : Matrix I J ℝ) :
    inject x (A * B) = inject x A * B := by
  ext i j
  simp only [inject,of_apply,Matrix.mul_apply,mul_sum,mul_assoc]

end

end LogRank.CubeJets
end

-- LogRank.CubeJets.Kron
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

def asMat (x : E × F → ℝ) : Matrix E F ℝ := Matrix.of fun i j => x (i,j)

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

lemma asMat_cost (x : E × F → ℝ) : hs2 (asMat x) = x ⬝ᵥ x := by
  simp only [hs2,asMat,of_apply,dot_sq,Fintype.sum_prod_type]

omit [Fintype V] [Fintype W] in
lemma asMat_mul (A : Matrix V E ℝ) (B : Matrix W F ℝ) (x : E × F → ℝ) :
    asMat ((A ⊗ₖ B) *ᵥ x) = A * asMat x * Bᵀ := by
  ext i j
  simp only [asMat,of_apply,mulVec_apply,dotProduct,Fintype.sum_prod_type,
    Matrix.row_apply,kron_entry,Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma small_kron {A : Matrix V E ℝ} {B : Matrix W F ℝ}
    (ha : Small A) (hb : Small B) : Small (A ⊗ₖ B) := by
  intro x
  rw [← asMat_cost,← asMat_cost,asMat_mul]
  exact (hb.transpose.hs_right _).trans (ha.hs_left _)

def ip (A B : Matrix V E ℝ) := (Aᵀ * B).trace

lemma ip_sum (A B : Matrix V E ℝ) :
    ip A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [ip,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rw [sum_comm]

lemma ip_comm (A B : Matrix V E ℝ) : ip A B = ip B A := by
  rw [ip,ip,← trace_transpose,transpose_mul,transpose_transpose]

lemma ip_self (A : Matrix V E ℝ) : ip A A = hs2 A := (hs2_tr _).symm

lemma ip_add (A B C : Matrix V E ℝ) : ip (A+B) C = ip A C + ip B C := by
  rw [ip,ip,ip,transpose_add,Matrix.add_mul,trace_add]

lemma ip_sub (A B C : Matrix V E ℝ) : ip (A-B) C = ip A C - ip B C := by
  rw [ip,ip,ip,transpose_sub,Matrix.sub_mul,trace_sub]

lemma ip_sub_right (A B C : Matrix V E ℝ) : ip A (B-C) = ip A B - ip A C := by
  rw [ip,ip,ip,Matrix.mul_sub,trace_sub]

lemma ip_adjoint (A : Matrix V W ℝ) (B : Matrix W E ℝ) (C : Matrix V E ℝ) :
    ip (A * B) C = ip B (Aᵀ * C) := by
  rw [ip,ip,transpose_mul,Matrix.mul_assoc]

lemma ip_sym (A B : Matrix (Two V) E ℝ) :
    ip (sym A) B = ip A (sym B) := by
  rw [ip_sum,ip_sum]
  simp only [Fintype.sum_prod_type,sym,of_apply,Prod.swap_prod_mk, add_div,add_mul,mul_add,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma sym_cost (A : Matrix (Two V) E ℝ) :
    hs2 (sym A) ≤ hs2 A := by
  have h := hs2_cs (sym A) A
  change ip (sym A) A ^ 2 ≤ _ at h
  have he : ip (sym A) A = hs2 (sym A) := by
    rw [← ip_self,← ip_sym,sym_sym]
  rw [he] at h
  nlinarith [hs2_nn A]

lemma sym_kron_pair (A B : Matrix V E ℝ) :
    2 * ip (sym (A ⊗ₖ A)) (B ⊗ₖ B) =
      (Aᵀ * B).trace ^ 2 + ((Aᵀ * B) * (Aᵀ * B)).trace := by
  have hcol (i j : E) :
      2 * (sym (A ⊗ₖ A)).col (i,j) ⬝ᵥ (B ⊗ₖ B).col (i,j) =
        (Aᵀ * B) i i * (Aᵀ * B) j j + (Aᵀ * B) j i * (Aᵀ * B) i j := by
    rw [gram_dot,gram_dot,gram_dot,gram_dot,← prod_dot,← prod_dot]
    simp only [dotProduct,Matrix.col_apply,sym,of_apply,
      kron_entry,prodVec,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun ⟨_,_⟩ _ => ?_
    simp only [Prod.swap_prod_mk]
    ring
  rw [ip]
  simp only [trace,diag_apply,Fintype.sum_prod_type,gram_dot,sq]
  rw [sum_mul]
  simp only [mul_sum,Matrix.mul_apply,transpose_apply]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hcol,mul_comm ((Aᵀ * B) j i),← mul_sum]
  rfl

end LogRank.CubeJets
end

-- LogRank.CubeJets.Norm
noncomputable section
namespace LogRank.CubeJets
open SongZhang SongZhang.Gram PowersEntropy Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {V W E F I J : Type}

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

def fnorm (A : Matrix V E ℝ) : ℝ := √(hs2 A)
def vnorm (x : V → ℝ) : ℝ := √(x ⬝ᵥ x)

lemma fnorm_nn (A : Matrix V E ℝ) : 0 ≤ fnorm A := sqrt_nonneg _
lemma vnorm_nn (x : V → ℝ) : 0 ≤ vnorm x := sqrt_nonneg _

lemma fnorm_sq (A : Matrix V E ℝ) : fnorm A ^ 2 = hs2 A := sq_sqrt (hs2_nn _)
lemma vnorm_sq (x : V → ℝ) : vnorm x ^ 2 = x ⬝ᵥ x := sq_sqrt (dot_nn _)

lemma fnorm_iff {A : Matrix V E ℝ} {r : ℝ} (hr : 0 ≤ r) :
    fnorm A ≤ r ↔ hs2 A ≤ r^2 := by rw [fnorm,sqrt_le_iff,and_iff_right hr]

lemma vnorm_iff {x : V → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    vnorm x ≤ r ↔ x ⬝ᵥ x ≤ r^2 := by rw [vnorm,sqrt_le_iff,and_iff_right hr]

lemma fnorm_mono {A : Matrix V E ℝ} {B : Matrix W F ℝ} (h : hs2 A ≤ hs2 B) :
    fnorm A ≤ fnorm B := sqrt_le_sqrt h

lemma fnorm_scale (a : ℝ) (A : Matrix V E ℝ) :
    fnorm (a • A) = |a| * fnorm A := by
  rw [fnorm,hs2_scale,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  rfl

lemma vnorm_scale (a : ℝ) (x : V → ℝ) :
    vnorm (a • x) = |a| * vnorm x := by
  rw [vnorm,dot_scale,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  rfl

lemma fnorm_tr (A : Matrix V E ℝ) : fnorm Aᵀ = fnorm A := by
  rw [fnorm,hs2_transpose]
  rfl

lemma fnorm_kron (A : Matrix V E ℝ) (B : Matrix W F ℝ) :
    fnorm (A ⊗ₖ B) = fnorm A * fnorm B := by
  rw [fnorm,kron_cost,sqrt_mul (hs2_nn _)]
  rfl

lemma fnorm_inject (x : V → ℝ) (H : Matrix W E ℝ) :
    fnorm (inject x H) = vnorm x * fnorm H := by
  rw [fnorm,inject_cost,sqrt_mul (dot_nn _)]
  rfl

lemma vnorm_prod (x : V → ℝ) (y : W → ℝ) :
    vnorm (prodVec x y) = vnorm x * vnorm y := by
  rw [vnorm,prod_dot,sqrt_mul (dot_nn _)]
  rfl

lemma ip_bound (A B : Matrix V E ℝ) : |ip A B| ≤ fnorm A * fnorm B := by
  have h := sqrt_le_sqrt (hs2_cs A B)
  rwa [sqrt_sq_eq_abs,sqrt_mul (hs2_nn _)] at h

lemma dot_bound (x y : V → ℝ) : |x ⬝ᵥ y| ≤ vnorm x * vnorm y := by
  have h := sqrt_le_sqrt (dot_cs x y)
  rwa [sqrt_sq_eq_abs,sqrt_mul (dot_nn _)] at h

lemma fnorm_add (A B : Matrix V E ℝ) :
    fnorm (A+B) ≤ fnorm A + fnorm B := by
  rw [fnorm_iff (add_nonneg (fnorm_nn _) (fnorm_nn _)),← ip_self,ip_add,
    ip_comm A,ip_comm B,ip_add,ip_add,ip_self,ip_self,ip_comm B A, add_sq,fnorm_sq,fnorm_sq]
  linarith only [(le_abs_self _).trans (ip_bound A B)]

lemma fnorm_neg (A : Matrix V E ℝ) : fnorm (-A) = fnorm A := by
  simpa using fnorm_scale (-1) A

lemma fnorm_sub (A B : Matrix V E ℝ) :
    fnorm (A-B) ≤ fnorm A + fnorm B := by
  simpa [sub_eq_add_neg,fnorm_neg] using fnorm_add A (-B)

lemma fnorm_small_left {A : Matrix V E ℝ} (h : Small A) (B : Matrix E F ℝ) :
    fnorm (A*B) ≤ fnorm B := fnorm_mono (h.hs_left _)

lemma fnorm_small_right {A : Matrix V E ℝ} (h : Small A) (B : Matrix F V ℝ) :
    fnorm (B*A) ≤ fnorm B := fnorm_mono (h.hs_right _)

lemma fnorm_sym (A : Matrix (Two V) I ℝ) [Fintype I] :
    fnorm (sym A) ≤ fnorm A := fnorm_mono (sym_cost _)

end LogRank.CubeJets
end
