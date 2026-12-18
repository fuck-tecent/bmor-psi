import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical

namespace HiddenParity
noncomputable section

variable {d n : ℕ}
abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Low := Bool × Bool × Bool
def lo (x : Bits (n+3)) : Low := (x 0,x (Fin.succ 0),x (Fin.succ (Fin.succ 0)))

def pack (a : Low) (h : Bits n) : Bits (n+3) :=
  Fin.cons a.1 (Fin.cons a.2.1 (Fin.cons a.2.2 h))

@[simp] lemma lo_pack (a : Low) (h : Bits n) : lo (pack a h) = a := by
  rfl

def regroup (n : ℕ) : Low × Bits n ≃ Bits (n+3) where
  toFun z := pack z.1 z.2
  invFun x := (lo x,Fin.tail (Fin.tail (Fin.tail x)))
  left_inv := by rintro ⟨a,h⟩; exact Prod.ext (lo_pack a h) (by simp only [pack,Fin.tail_cons])
  right_inv x := by
    change Fin.cons (x 0) (Fin.cons (Fin.tail x 0)
      (Fin.cons (Fin.tail (Fin.tail x) 0) (Fin.tail (Fin.tail (Fin.tail x))))) = x
    rw [Fin.cons_self_tail,Fin.cons_self_tail,Fin.cons_self_tail]

lemma split_sum (f : Bits (n+3) → ℝ) :
    ∑ x, f x = ∑ h : Bits n, ∑ a : Low, f (pack a h) := by
  rw [← Equiv.sum_comp (regroup n) f, Fintype.sum_prod_type, sum_comm]
  rfl

def value (x : Bits d) : ℕ := ∑ i, if x i then 2^i.val else 0

def sign (x : Bits d) : ℝ := (-1:ℝ)^(∑ i, (x i).toNat)

lemma value_cons (b : Bool) (h : Bits n) :
    value (Fin.cons b h : Bits (n+1)) = b.toNat + 2 * value h := by
  rw [value,Fin.sum_univ_succ,value,mul_sum]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,Fin.val_succ,
    pow_succ',mul_ite,mul_zero]
  cases b <;> simp

lemma sign_cons (b : Bool) (h : Bits n) :
    sign (Fin.cons b h : Bits (n+1)) = (-1:ℝ)^b.toNat * sign h := by
  simp only [sign,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,pow_add]

lemma sign_sq (x : Bits d) : sign x * sign x = 1 := by
  rw [sign,← mul_pow]
  simp

lemma sign_abs (x : Bits d) : |sign x| = 1 := by simp [sign,abs_pow]

def m0 : Low := (false,false,false)
def m1 : Low := (true,false,false)
def m2 : Low := (false,true,false)
def m3 : Low := (true,true,false)
def m4 : Low := (false,false,true)

def knot (a b : Low) : ℝ :=
  (if a = m1 ∧ b = m2 then 1 else 0) -
  (if a = m0 ∧ b = m3 then 1 else 0) +
  (if a = m2 ∧ b = m3 then 1 else 0) +
  (if a = m1 ∧ b = m4 then 1 else 0)

lemma knot_bound (a b : Low) : |knot a b| ≤ 1 := by
  unfold knot
  split_ifs <;> simp_all [m0,m1,m2,m3,m4]

lemma knot_sum (f : Low → Low → ℝ) :
    ∑ a, ∑ b, knot a b * f a b =
      f m1 m2 - f m0 m3 + f m2 m3 + f m1 m4 := by
  simp only [knot,add_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_sub_distrib]
  simp [ite_and]

def wave (x y : Bits (n+3)) := sign x * sign y * knot (lo x) (lo y)

lemma wave_bound (x y : Bits (n+3)) : |wave x y| ≤ 1 := by
  simp only [wave,abs_mul,sign_abs,one_mul]
  exact knot_bound _ _

abbrev agrees (A : Finset (Fin d)) (u x : Bits d) := ∀ i ∈ A, x i = u i

def flipAt (i : Fin d) (x : Bits d) : Bits d := Function.update x i (!(x i))

lemma sign_flip (i : Fin d) (x : Bits d) : sign (flipAt i x) = -sign x := by
  have h : (∑ j ∈ univ.erase i, (flipAt i x j).toNat) =
      ∑ j ∈ univ.erase i, (x j).toNat := by
    refine sum_congr rfl fun j hj => ?_
    rw [flipAt,Function.update_of_ne (mem_erase.mp hj).1]
  unfold sign
  rw [← add_sum_erase _ _ (mem_univ i),h,← add_sum_erase univ
    (fun j => (x j).toNat) (mem_univ i),pow_add,pow_add,flipAt,Function.update_self]
  cases x i <;> simp

lemma cancel (A : Finset (Fin (n+3))) (u : Bits (n+3)) (ha : A.card < n)
    (f : Low → ℝ) :
    (∑ x, if agrees A u x then sign x * f (lo x) else 0) = 0 := by
  let S : Finset (Fin (n+3)) := insert 0 (insert (Fin.succ 0) (insert (Fin.succ (Fin.succ 0)) A))
  have hc : S.card < (univ : Finset (Fin (n+3))).card := by
    rw [card_univ,Fintype.card_fin]
    unfold S
    apply lt_of_le_of_lt (card_insert_le _ _)
    have h₁ := card_insert_le (Fin.succ 0) (insert (Fin.succ (Fin.succ 0)) A)
    have h₂ := card_insert_le (Fin.succ (Fin.succ 0)) A
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [S,mem_insert,not_or] at hi
  have hl (x : Bits (n+3)) : lo (flipAt i x) = lo x := by
    simp only [lo,flipAt,Function.update_of_ne (Ne.symm hi.1),
      Function.update_of_ne (Ne.symm hi.2.1),Function.update_of_ne (Ne.symm hi.2.2.1)]
  have he (x : Bits (n+3)) : agrees A u (flipAt i x) ↔ agrees A u x := by
    unfold agrees
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    have hji : j ≠ i := fun h => hi.2.2.2 (h ▸ hj)
    rw [flipAt,Function.update_of_ne hji]
  have inv : Function.Involutive (flipAt i) := by
    intro x
    simp [flipAt,Function.update_idem]
  let g := fun x => if agrees A u x then sign x * f (lo x) else 0
  have hg (x) : g (flipAt i x) = -g x := by
    simp only [g,he,hl,sign_flip,neg_mul]
    split <;> simp
  have hh : (∑ x, g (flipAt i x)) = ∑ x, g x := Equiv.sum_comp inv.toPerm g
  simp only [hg,sum_neg_distrib] at hh
  change ∑ x, g x = 0
  linarith

lemma mass (A : Finset (Fin d)) (u : Bits d) :
    (∑ x, if agrees A u x then (1:ℝ) else 0) = (2:ℝ)^d / 2^A.card := by
  let w := fun (i : Fin d) (b : Bool) => if i ∈ A then (if b = u i then (1:ℝ) else 0) else 1
  have hw (i : Fin d) : (∑ b, w i b) = 2 * (if i ∈ A then (2:ℝ)⁻¹ else 1) := by
    by_cases hi : i ∈ A <;> norm_num [w,hi,Fintype.sum_bool]
  have hp (x : Bits d) : (∏ i, w i (x i)) = if agrees A u x then (1:ℝ) else 0 := by
    unfold w agrees
    rw [Fintype.prod_ite_mem,Finset.prod_boole]
    congr 1
  simp_rw [← hp]
  rw [← Fintype.prod_sum]
  simp_rw [hw]
  rw [prod_mul_distrib,Fintype.prod_ite_mem,prod_const,prod_const,card_univ,Fintype.card_fin,
    inv_pow,div_eq_mul_inv]

lemma wave_sum (F : Bits (n+3) → Bits (n+3) → ℝ) :
    (∑ x, ∑ y, wave x y * F x y) =
      ∑ h : Bits n, ∑ k : Bits n, sign h * sign k *
        (F (pack m1 h) (pack m2 k) - F (pack m0 h) (pack m3 k) -
          F (pack m2 h) (pack m3 k) + F (pack m1 h) (pack m4 k)) := by
  rw [split_sum]
  refine sum_congr rfl fun h _ => ?_
  simp_rw [split_sum (n := n)]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  let f := fun a b => (sign (pack a h) * sign (pack b k)) * F (pack a h) (pack b k)
  calc
    _ = ∑ a, ∑ b, knot a b * f a b := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [wave,lo_pack,lo_pack]
      unfold f
      ring
    _ = _ := by
      rw [knot_sum]
      simp only [f,m0,m1,m2,m3,m4,pack,sign_cons,Bool.toNat_true,Bool.toNat_false,pow_one,pow_zero]
      ring

lemma wave_diff (n : ℕ) (F : ℤ → ℝ) :
    (∑ x : Bits (n+3), ∑ y, wave x y * F ((value x:ℤ) - value y)) = 0 := by
  rw [wave_sum (fun x y => F ((value x:ℤ) - value y))]
  refine sum_eq_zero fun h _ => sum_eq_zero fun k _ => ?_
  have ha : (value (pack m1 h):ℤ) - value (pack m2 k) =
      (value (pack m2 h):ℤ) - value (pack m3 k) := by
    simp only [m1,m2,m3,pack,value_cons,Bool.toNat_true,Bool.toNat_false]
    omega
  have hb : (value (pack m0 h):ℤ) - value (pack m3 k) =
      (value (pack m1 h):ℤ) - value (pack m4 k) := by
    simp only [m0,m1,m3,m4,pack,value_cons,Bool.toNat_true,Bool.toNat_false]
    omega
  rw [ha,hb]
  ring

lemma wave_add (n : ℕ) (F : ℕ → ℝ) :
    (∑ x : Bits (n+3), ∑ y, wave x y * F (value x + value y)) = 0 := by
  rw [wave_sum (fun x y => F (value x + value y))]
  refine sum_eq_zero fun h _ => sum_eq_zero fun k _ => ?_
  have ha : value (pack m1 h) + value (pack m2 k) =
      value (pack m0 h) + value (pack m3 k) := by
    simp only [m0,m1,m2,m3,pack,value_cons,Bool.toNat_true,Bool.toNat_false]
    omega
  have hb : value (pack m2 h) + value (pack m3 k) =
      value (pack m1 h) + value (pack m4 k) := by
    simp only [m1,m2,m3,m4,pack,value_cons,Bool.toNat_true,Bool.toNat_false]
    omega
  rw [ha,hb]
  ring

lemma wave_corr (n : ℕ) :
    (∑ x : Bits (n+3), ∑ y, wave x y * (sign x * sign y)) = 2*((2:ℝ)^n)^2 := by
  rw [wave_sum (fun x y => sign x * sign y)]
  calc
    _ = ∑ _h : Bits n, ∑ _k : Bits n, (2:ℝ) := by
      refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
      simp only [m0,m1,m2,m3,m4,pack,sign_cons,Bool.toNat_true,Bool.toNat_false,pow_one,pow_zero]
      linear_combination 2*(sign k)^2 * sign_sq h + 2 * sign_sq k
    _ = _ := by simp; ring

def law (n : ℕ) (t : ℝ) (x y : Bits (n+3)) :=
  (1 + t * wave x y) / ((2:ℝ)^(n+3))^2

lemma marginal (hn : 0 < n) (x : Bits (n+3)) :
    (∑ y, wave x y) = 0 ∧ (∑ y, wave y x) = 0 := by
  constructor
  · have h := cancel ∅ x (by simpa using hn) (fun b => knot (lo x) b)
    simp only [agrees,notMem_empty,IsEmpty.forall_iff,forall_const,ite_true] at h
    simp only [wave,mul_assoc,← mul_sum,h,mul_zero]
  · have h := cancel ∅ x (by simpa using hn) (fun a => knot a (lo x))
    simp [agrees] at h
    simp only [wave,mul_comm _ (sign x),mul_assoc,← mul_sum,h,mul_zero]

lemma rect (A B : Finset (Fin (n+3))) (u v : Bits (n+3)) (ha : A.card < n) :
    (∑ x, ∑ y, if agrees A u x ∧ agrees B v y then wave x y else 0) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  have h := cancel A u ha (fun a => knot a (lo y))
  by_cases hy : agrees B v y
  · calc
      _ = sign y * (∑ x, if agrees A u x then sign x * knot (lo x) (lo y) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : agrees A u x
        · rw [ite_eq_left (And.intro hx hy),ite_eq_left hx,wave]
          ring
        · rw [ite_eq_right (fun he => hx he.1),ite_eq_right hx,mul_zero]
      _ = 0 := by rw [h,mul_zero]
  · exact sum_eq_zero fun x _ => ite_eq_right fun he => hy he.2

lemma rect_one (A B : Finset (Fin d)) (u v : Bits d) :
    (∑ x, ∑ y, if agrees A u x ∧ agrees B v y then (1:ℝ) else 0) =
    ((2:ℝ)^d / 2^A.card) * ((2:ℝ)^d / 2^B.card) := by
  rw [← mass A u,← mass B v,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> first | norm_num1; done | grind

def good (r : ℕ) (P : Bits d → Bits d → ℝ) :=
  (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
  (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
  ∀ A B : Finset (Fin d), A.card+B.card ≤ 2*r → ∀ u v : Bits d,
    (∑ x, ∑ y, if agrees A u x ∧ agrees B v y then P x y else 0) =
      1/(2:ℝ)^(A.card+B.card)

lemma law_good {r : ℕ} (hn : 2*r < n) (t : ℝ) (ht : |t| ≤ 1) :
    good r (law n t) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    have hb : |t * wave x y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ht (wave_bound x y) (abs_nonneg _) zero_le_one).trans (by norm_num)
    obtain ⟨hl,hu⟩ := abs_le.mp hb
    exact ⟨div_nonneg (by linarith) (by positivity),div_le_div_of_nonneg_right
      (by linarith) (by positivity)⟩
  · intro x
    obtain ⟨ha,hb⟩ := marginal (by omega : 0 < n) x
    simp only [law,← sum_div,sum_add_distrib,← mul_sum,ha,hb,mul_zero,add_zero]
    simp
    field_simp
  · intro A B hab u v
    have he (x y : Bits (n+3)) :
        (if agrees A u x ∧ agrees B v y then law n t x y else 0) =
        ((if agrees A u x ∧ agrees B v y then 1 else 0) +
        t * (if agrees A u x ∧ agrees B v y then wave x y else 0)) / ((2:ℝ)^(n+3))^2 := by
      split <;> simp [law]
    simp only [he,← sum_div,sum_add_distrib,← mul_sum,rect_one,rect A B u v (by omega),
      mul_zero,add_zero,pow_add]
    field_simp

lemma compare_laws (F : Bits (n+3) → Bits (n+3) → ℝ) :
    (∑ x, ∑ y, law n 1 x y * F x y) - (∑ x, ∑ y, law n 0 x y * F x y) =
      (∑ x, ∑ y, wave x y * F x y) / ((2:ℝ)^(n+3))^2 := by
  simp only [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold law
  ring

lemma corr_diff (n : ℕ) :
    (∑ x, ∑ y, law n 1 x y * (sign x * sign y)) -
    (∑ x, ∑ y, law n 0 x y * (sign x * sign y)) = 1/32 := by
  rw [compare_laws,wave_corr,pow_add]
  field_simp
  ring

end
end HiddenParity
open HiddenParity

theorem Conjectures.TriangleLogSaving.X12 : (
open scoped Classical in
∀ r : ℕ, 1 ≤ r →
let d := 10*r
let val := fun x : Fin d → Bool => ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
let ok := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
 (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
 (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
 ∀ A B : Finset (Fin d), A.card+B.card ≤ 2*r → ∀ u v : Fin d → Bool,
 (∑ x, ∑ y, if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j) then P x y else 0) =
  1/(2:ℝ)^(A.card+B.card)
let D := fun (P : (Fin d → Bool) → (Fin d → Bool) → ℝ) (k : ℤ) =>
 ∑ x, ∑ y, if (val x:ℤ)-val y = k then P x y else 0
let wt := fun x : Fin d → Bool => (∑ i, (x i).toNat) % 2
let H := fun (P : (Fin d → Bool) → (Fin d → Bool) → ℝ) (k : ℕ) =>
 ∑ x, ∑ y, if val x+val y=k then P x y else 0
let corr := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ => ∑ x, ∑ y, P x y * (-1:ℝ)^(wt x+wt y)
∃ P Q, ok P ∧ ok Q ∧ (∀ k, D P k = D Q k) ∧ (∀ k, H P k = H Q k) ∧
 1/80 ≤ |corr P-corr Q|) := by
  intro r hr
  generalize hd : 10*r = m
  obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
  intro d val ok D wt H corr
  have hn : 2*r < n := by omega
  refine ⟨law n 1,law n 0,law_good hn 1 (by norm_num),law_good hn 0 (by norm_num),?_,?_,?_⟩
  · intro k
    have h := compare_laws (n := n) (fun x y => if (value x:ℤ) - value y = k then 1 else 0)
    rw [wave_diff n (fun a => if a = k then 1 else 0),zero_div,sub_eq_zero] at h
    simp only [mul_ite,mul_one,mul_zero] at h
    exact h
  · intro k
    have h := compare_laws (n := n) (fun x y => if value x + value y = k then 1 else 0)
    rw [wave_add n (fun a => if a = k then 1 else 0),zero_div,sub_eq_zero] at h
    simp only [mul_ite,mul_one,mul_zero] at h
    exact h
  · have hw (x : Bits (n+3)) : (-1:ℝ)^(wt x) = sign x :=
      (neg_one_pow_eq_pow_mod_two _).symm
    unfold corr
    simp only [pow_add,hw]
    rw [corr_diff]
    norm_num
