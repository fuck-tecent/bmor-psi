import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

namespace RelativePosition
noncomputable section
variable {m n k : ℕ}

def weight (P : Fin (m+1) → ℝ) (x : Fin n → Fin (m+1)) := ∏ i, P (x i)
def dev (x : Fin n → Fin (m+1)) := ∑ i, ((x i).val - (m:ℝ)/2)
def variance (P : Fin (m+1) → ℝ) := ∑ i, P i * ((i.val:ℝ)-(m:ℝ)/2)^2

def law (P : Fin (m+1) → ℝ) (b : ℕ) :=
  (∀ i, 0 ≤ P i ∧ (P i ≠ 0 → i.val % 2 = b)) ∧ (∑ i, P i) = 1 ∧
  (∑ i, P i * i.val) = (m:ℝ)/2 ∧ variance P ≤ m

lemma split_sample (f : (Fin (n+1) → Fin (m+1)) → ℝ) :
    ∑ x, f x = ∑ i, ∑ x : Fin n → Fin (m+1), f (Fin.cons i x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin (m+1))) f,
    Fintype.sum_prod_type]
  rfl

lemma moments (P : Fin (m+1) → ℝ) {b : ℕ} (h : law P b) (n : ℕ) :
    (∑ x : Fin n → Fin (m+1), weight P x) = 1 ∧
    (∑ x : Fin n → Fin (m+1), weight P x * dev x) = 0 ∧
    (∑ x : Fin n → Fin (m+1), weight P x * (dev x)^2) = (n:ℝ)*variance P := by
  induction n with
  | zero => simp [weight,dev]
  | succ n ih =>
    have hw (i : Fin (m+1)) (x : Fin n → Fin (m+1)) :
        weight P (Fin.cons i x) = P i * weight P x := by
      simp [weight,Fin.prod_univ_succ]
    have hd (i : Fin (m+1)) (x : Fin n → Fin (m+1)) :
        dev (Fin.cons i x) = ((i.val:ℝ)-m/2) + dev x := by
      simp [dev,Fin.sum_univ_succ]
      ring
    constructor
    · rw [split_sample]
      simp only [hw,← mul_sum,ih.1,mul_one,h.2.1]
    constructor
    · rw [split_sample]
      calc
        _ = ∑ i, P i * ((i.val:ℝ)-m/2) := by
          refine sum_congr rfl fun i _ => ?_
          simp only [hw,hd,mul_add,mul_assoc,← mul_sum,sum_add_distrib,← sum_mul,
            ih.1,ih.2.1,one_mul,mul_zero,add_zero]
        _ = _ := by rw [show (∑ i, P i * ((i.val:ℝ)-m/2)) =
            (∑ i, P i * i.val) - (∑ i, P i)*(m/2) by simp only [mul_sub,sum_sub_distrib,sum_mul],
            h.2.2.1,h.2.1,one_mul,sub_self]
    · rw [split_sample]
      calc
        _ = ∑ i, P i * ((i.val:ℝ)-m/2)^2 + ∑ i, P i * (n * variance P) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          calc
            _ = ∑ x : Fin n → Fin (m+1),
                (P i * (i.val-(m:ℝ)/2)^2 * weight P x +
                 2 * P i * (i.val-(m:ℝ)/2) * (weight P x * dev x) +
                 P i * (weight P x * (dev x)^2)) := by
              refine sum_congr rfl fun x _ => ?_
              rw [hw,hd]
              ring
            _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
              ih.1,ih.2.1,ih.2.2,mul_one,mul_zero,add_zero]
        _ = _ := by rw [← sum_mul,h.2.1,one_mul,Nat.cast_succ,add_mul,one_mul,add_comm]; rfl

def rel (x : Fin (k+1) → Fin (m+1)) (i : Fin (k+1)) : ℤ :=
  ((x i).val:ℤ)-(x 0).val

def obs (P : Fin (m+1) → ℝ) (A : Set (Fin (k+1) → ℤ)) :=
  ∑ x : Fin (k+1) → Fin (m+1), if rel x ∈ A then weight P x else 0

def test (m k : ℕ) : Set (Fin (k+1) → ℤ) :=
  {v | ∃ x : Fin (k+1) → Fin (m+1), rel x = v ∧ (x 0).val % 2 = 0 ∧
    4*(dev x)^2 < ((k:ℝ)+1)^2}

lemma test_correct (x : Fin (k+1) → Fin (m+1)) (h : 4*(dev x)^2 < ((k:ℝ)+1)^2) :
    rel x ∈ test m k ↔ (x 0).val % 2 = 0 := by
  refine ⟨?_,fun he => ⟨x,rfl,he,h⟩⟩
  rintro ⟨y,hy,hb,hh⟩
  have he : dev x - dev y = ((k:ℝ)+1)*((x 0).val-((y 0).val:ℝ)) := by
    unfold dev
    rw [← sum_sub_distrib]
    have hu (i) : ((x i).val - (m:ℝ)/2) - ((y i).val - (m:ℝ)/2) =
        ((x 0).val-((y 0).val:ℝ)) := by
      have hi : ((y i).val:ℝ)-(y 0).val = ((x i).val:ℝ)-(x 0).val := by
        have hz := congrFun hy i
        unfold rel at hz
        exact_mod_cast hz
      linarith
    simp only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  by_contra hn
  have hlo : 1 ≤ ((x 0).val-((y 0).val:ℝ))^2 := by
    rcases lt_or_gt_of_ne (show (x 0).val ≠ (y 0).val by omega) with h|h
    · have : ((x 0).val:ℝ)+1 ≤ (y 0).val := by exact_mod_cast h
      nlinarith
    · have : ((y 0).val:ℝ)+1 ≤ (x 0).val := by exact_mod_cast h
      nlinarith
  have hl := mul_le_mul_of_nonneg_left hlo (sq_nonneg ((k:ℝ)+1))
  rw [← mul_pow,← he] at hl
  nlinarith [sq_nonneg (dev x + dev y)]

lemma weight_nn {P : Fin (m+1) → ℝ} {b : ℕ} (hp : law P b) (x : Fin n → Fin (m+1)) :
    0 ≤ weight P x := prod_nonneg fun i _ => (hp.1 (x i)).1

lemma concentration {P : Fin (m+1) → ℝ} {b : ℕ} (hp : law P b) (k : ℕ) :
    ((k:ℝ)+1)^2 * |obs P (test m k) - (if b = 0 then 1 else 0)| ≤ 4*((k:ℝ)+1)*m := by
  let c : ℝ := if b = 0 then 1 else 0
  have hm := moments P hp (k+1)
  have hc : (∑ x : Fin (k+1) → Fin (m+1), c * weight P x) = c := by
    rw [← mul_sum,hm.1,mul_one]
  change ((k:ℝ)+1)^2 * |obs P (test m k) - c| ≤ _
  unfold obs
  rw [← hc,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  calc
    _ ≤ 4 * ∑ x : Fin (k+1) → Fin (m+1), weight P x * (dev x)^2 := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun x _ => ?_
      have hnn := weight_nn hp x
      by_cases hw : P (x 0) = 0
      · have hz : weight P x = 0 := prod_eq_zero (mem_univ 0) hw
        simp [hz]
      have hb := (hp.1 (x 0)).2 hw
      by_cases hg : 4*(dev x)^2 < ((k:ℝ)+1)^2
      · rw [test_correct x hg,hb]
        by_cases h : b = 0 <;> simp [h,c] <;> positivity
      · have hu := mul_le_mul_of_nonneg_right (le_of_not_gt hg) hnn
        by_cases ht : rel x ∈ test m k <;> by_cases h : b = 0 <;>
          simp [h,ht,c,abs_of_nonneg hnn] <;> nlinarith [mul_nonneg hnn (sq_nonneg (dev x))]
    _ ≤ _ := by
      rw [hm.2.2,Nat.cast_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hp.2.2.2 (by positivity)

lemma concentrated (hm : 4 ≤ m) (he : Even m) (b : ℕ) (hb : b < 2) :
    ∃ P : Fin (m+1) → ℝ, law P b ∧ ∃ i, 1-2/(m:ℝ) ≤ P i := by
  obtain ⟨u,rfl⟩ := he
  have hu : (2:ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast (show b ≤ 1 by omega)
  have hmu : ((↑(u+u:ℕ):ℝ)/2) = u := by push_cast; ring
  by_cases h : u % 2 = b
  · let i : Fin (u+u+1) := ⟨u,by omega⟩
    let P := fun j => if j = i then (1:ℝ) else 0
    refine ⟨P,⟨?_,?_,?_,?_⟩,i,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simp [P,i,h]
      · simp [P,hj]
    · simp [P]
    · rw [hmu]
      simp [P,ite_mul,i]
    · unfold variance
      rw [hmu]
      simp [P,ite_mul,i]
    · simp [P]
      positivity
  · let i : Fin (u+u+1) := ⟨u+1,by omega⟩
    let j : Fin (u+u+1) := ⟨b,by omega⟩
    have hne : i ≠ j := by
      intro e
      have he : u+1 = b := congrArg Fin.val e
      omega
    let a : ℝ := u - (b:ℝ)
    have ha : 0 < a := by unfold a; linarith
    let P := fun x => (if x = i then a/(a+1) else 0) + if x = j then 1/(a+1) else 0
    have av (f : Fin (u+u+1) → ℝ) : (∑ x, P x * f x) =
        a/(a+1) * f i + 1/(a+1) * f j := by
      simp [P,add_mul,ite_mul,sum_add_distrib]
    refine ⟨P,⟨?_,?_,?_,?_⟩,i,?_⟩
    · intro x
      refine ⟨by unfold P; split_ifs <;> positivity,?_⟩
      intro hx
      by_cases hi : x = i
      · rw [hi]
        change (u+1) % 2 = b
        omega
      by_cases hj : x = j
      · rw [hj]
        exact Nat.mod_eq_of_lt hb
      simp [P,hi,hj] at hx
    · simp only [P,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      field_simp
    · rw [av,hmu]
      simp only [i,j,Nat.cast_add,Nat.cast_one]
      field_simp
      unfold a
      ring
    · unfold variance
      rw [av,hmu]
      simp only [i,j,Nat.cast_add,Nat.cast_one]
      calc
        _ = a := by field_simp; unfold a; ring
        _ ≤ _ := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) b]
    · simp only [P,ite_true,ite_eq_right hne,add_zero,Nat.cast_add]
      have hu' : (0:ℝ) < u := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hb' hu'.le,show a = u - (b:ℝ) from rfl]


lemma close {P : Fin (m+1) → ℝ} {b : ℕ} (hp : law P b) (hm : 4 ≤ m)
    (hk : (k:ℝ)+1 < (1/8:ℝ)*m) (hi : ∃ i, 1-2/(m:ℝ) ≤ P i)
    (A : Set (Fin (k+1) → ℤ)) :
    |obs P A - (if (0 : Fin (k+1) → ℤ) ∈ A then (1:ℝ) else 0)| < 1/4 := by
  obtain ⟨i,hi⟩ := hi
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let y : Fin (k+1) → Fin (m+1) := fun _ => i
  have hy : rel y = 0 := by ext; simp [rel,y]
  have hw : 3/4 < weight P y := by
    have ha : -2 ≤ P i-1 := by linarith [(hp.1 i).1]
    have hh := one_add_mul_le_pow ha (k+1)
    rw [Nat.cast_succ,add_sub_cancel] at hh
    simp only [weight,y,prod_const,card_univ,Fintype.card_fin]
    apply lt_of_lt_of_le _ hh
    have hu : ((k:ℝ)+1)*(2/(m:ℝ)) < 1/4 := by
      rw [← mul_div_assoc,div_lt_iff₀ hm0]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ (k:ℝ)+1 by positivity)]
  let c : ℝ := if (0 : Fin (k+1) → ℤ) ∈ A then 1 else 0
  have htot := (moments P hp (k+1)).1
  have hc : (∑ x : Fin (k+1) → Fin (m+1), c * weight P x) = c := by rw [← mul_sum,htot,mul_one]
  change |obs P A - c| < _
  unfold obs
  rw [← hc,← sum_sub_distrib,← add_sum_erase _ _ (mem_univ y)]
  have he : (if rel y ∈ A then weight P y else 0) - c * weight P y = 0 := by
    rw [hy]
    unfold c
    split <;> simp
  rw [he,zero_add]
  rw [← add_sum_erase _ _ (mem_univ y)] at htot
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt _ (show ∑ x ∈ univ.erase y, weight P x < 1/4 by linarith)
  refine sum_le_sum fun x _ => ?_
  have hn := weight_nn hp x
  unfold c
  split_ifs <;> simp [abs_of_nonneg hn,hn]

end
end RelativePosition
open RelativePosition

theorem Conjectures.TriangleLogSaving.Mbr11 : (
open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → Even m →
let μ := (m:ℝ)/2
let ok := fun (P : Fin (m+1) → ℝ) (b : ℕ) =>
 (∀ i, 0 ≤ P i ∧ (P i ≠ 0 → i.val % 2 = b)) ∧ (∑ i, P i) = 1 ∧
 (∑ i, P i * i.val) = μ ∧ (∑ i, P i * ((i.val:ℝ)-μ)^2) ≤ m
let sep := fun k : ℕ =>
 let obs := fun (P : Fin (m+1) → ℝ) (A : Set (Fin (k+1) → ℤ)) =>
  ∑ x : Fin (k+1) → Fin (m+1), if (fun i => ((x i).val:ℤ)-(x 0).val) ∈ A
   then ∏ i, P (x i) else 0
 ∀ P Q, ok P 0 → ok Q 1 → ∃ A, |obs P A-obs Q A| ≥ 1/2
(∃ k, sep k ∧ (k:ℝ)+1 ≤ C*m) ∧ ∀ k, sep k → c*m ≤ (k:ℝ)+1) := by
  refine ⟨1/8,17,by norm_num,by norm_num,4,le_rfl,?_⟩
  intro m hm he μ ok sep
  constructor
  · refine ⟨16*m,?_,by push_cast; linarith [show (4:ℝ) ≤ m by exact_mod_cast hm]⟩
    intro P Q hp hq
    refine ⟨test m (16*m),?_⟩
    change 1/2 ≤ |obs P (test m (16*m)) - obs Q (test m (16*m))|
    have bound (R : Fin (m+1) → ℝ) (b : ℕ) (h : law R b) :
        |obs R (test m (16*m)) - (if b = 0 then 1 else 0)| ≤ 1/4 := by
      have hh := concentration h (16*m)
      apply le_of_mul_le_mul_left _ (show 0 < ((↑(16*m:ℕ):ℝ)+1)^2 by positivity)
      apply hh.trans
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hu := bound P 0 hp
    have hv := bound Q 1 hq
    norm_num at hu hv
    apply le_trans _ (le_abs_self _)
    linarith [(abs_le.mp hu).1,(abs_le.mp hv).2]
  · intro k hs
    by_contra! hk
    obtain ⟨P,hp,hi⟩ := concentrated hm he 0 (by decide)
    obtain ⟨Q,hq,hj⟩ := concentrated hm he 1 (by decide)
    obtain ⟨A,hA⟩ := hs P Q hp hq
    change 1/2 ≤ |obs P A - obs Q A| at hA
    have h1 := abs_lt.mp (close hp hm hk hi A)
    have h2 := abs_lt.mp (close hq hm hk hj A)
    apply (not_lt.mpr hA)
    rw [abs_lt]
    constructor <;> linarith
