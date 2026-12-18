import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
namespace BinaryProducts

lemma one_bit (a : ℕ) (z : ℂ) :
    2 * (if a % 2 = 1 then z else 1) =
      ∑ b : Bool, (-1:ℂ)^(a*b.toNat) * (1 + (-1:ℂ)^b.toNat * z) := by
  simp only [Fintype.sum_bool,Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero,pow_zero,pow_one]
  rw [neg_one_pow_eq_pow_mod_two a]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> norm_num <;> ring

lemma expand {n : ℕ} (a : Fin n → ℕ) (z : Fin n → ℂ) :
    (2:ℂ)^n * (∏ j, if a j % 2 = 1 then z j else 1) =
      ∑ v : Fin n → Bool, (-1:ℂ)^(∑ j, a j * (v j).toNat) *
        ∏ j, (1 + (-1:ℂ)^(v j).toNat * z j) := by
  rw [show (2:ℂ)^n = ∏ _j : Fin n, (2:ℂ) by simp,← prod_mul_distrib]
  simp_rw [one_bit]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]

lemma dual_bit (a : ℕ) (b : Bool) :
    (∑ x : Bool, (-1:ℂ)^((b.toNat + a)*x.toNat)) =
      if a % 2 = b.toNat then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero,pow_zero,pow_add]
  rw [neg_one_pow_eq_pow_mod_two a]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> cases b <;> norm_num [h]

lemma dual {m : ℕ} (a : Fin m → ℕ) (u : Fin m → Bool) :
    (∑ x : Fin m → Bool, (-1:ℂ)^(∑ i, ((u i).toNat + a i)*(x i).toNat)) =
      if ∀ i, a i % 2 = (u i).toNat then 2^m else 0 := by
  have h := Fintype.prod_sum (fun i : Fin m => fun b : Bool =>
    (-1:ℂ)^(((u i).toNat + a i)*b.toNat))
  simp only [prod_pow_eq_pow_sum,dual_bit] at h
  rw [← h]
  split
  · rename_i ha
    simp [ha]
  · rename_i ha
    obtain ⟨i,hi⟩ := not_forall.mp ha
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma transpose {m n : ℕ} (A : Fin n → Fin m → Bool) (u x : Fin m → Bool) (v : Fin n → Bool) :
    (∑ i, (u i).toNat*(x i).toNat) +
      (∑ j, (∑ i, (A j i).toNat*(x i).toNat)*(v j).toNat) =
    ∑ i, ((u i).toNat + ∑ j, (A j i).toNat*(v j).toNat)*(x i).toNat := by
  simp only [add_mul,sum_add_distrib,sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end BinaryProducts
open BinaryProducts

theorem Conjectures.TriangleLogSaving.X14 : (
open scoped Classical in
∀ m n : ℕ, ∀ (A : Fin n → Fin m → Bool) (u : Fin m → Bool) (z : Fin n → ℂ),
 (∑ x : Fin m → Bool, (-1:ℂ)^(∑ i, (u i).toNat*(x i).toNat) *
  ∏ j : Fin n, if (∑ i, (A j i).toNat*(x i).toNat) % 2=1 then z j else 1) =
 (2:ℂ)^m/(2:ℂ)^n * ∑ v : Fin n → Bool,
  if ∀ i, (∑ j, (A j i).toNat*(v j).toNat) % 2=(u i).toNat then
   ∏ j, (1+(-1:ℂ)^(v j).toNat*z j) else 0) := by
  intro m n A u z
  rw [div_mul_eq_mul_div,eq_div_iff (by norm_num),mul_comm _ ((2:ℂ)^n),mul_sum,mul_sum]
  let G := fun v : Fin n → Bool => ∏ j, (1 + (-1:ℂ)^(v j).toNat * z j)
  let a := fun (v : Fin n → Bool) (i : Fin m) => ∑ j, (A j i).toNat*(v j).toNat
  calc
    _ = ∑ x : Fin m → Bool, ∑ v : Fin n → Bool,
        (-1:ℂ)^(∑ i, ((u i).toNat + a v i)*(x i).toNat) * G v := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_left_comm,expand (fun j => ∑ i, (A j i).toNat*(x i).toNat) z,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← mul_assoc,← pow_add,BinaryProducts.transpose]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_mul,dual]
      unfold a G
      split <;> simp
