import Conjectures.Erdos.Ms19PortraitGap.Orbit
import Mathlib.Algebra.Ring.Periodic

/-! The divided difference along two distinct translates of a cycle. -/
namespace Portrait
open Finset

variable {R : Type} [CommRing R] {c z : R} {n d : ℕ}

def jump (x : ℕ → R) (d i : ℕ) :=
  ∏ j ∈ range i, (x (j+d)+x j)

lemma map_jump {S : Type} [CommRing S] (f : R →+* S) (x : ℕ → R) (d i : ℕ) :
    f (jump x d i) = jump (f ∘ x) d i := by simp [jump,map_prod]

lemma jump_succ (x : ℕ → R) (d i : ℕ) :
    jump x d (i+1) = jump x d i * (x (i+d)+x i) := by
  rw [jump,prod_range_succ]; rfl

lemma jump_diff (c z : R) (d i : ℕ) :
    it c z (i+d) - it c z i = (it c z d - z)*jump (it c z) d i := by
  have he (j : ℕ) : it c (it c z d) j = it c z (j+d) := (it_add ..).symm
  rw [it_add]
  simpa only [he,jump] using diff_prod c (it c z d) z i

lemma jump_eq_mult {x : ℕ → R} (h : Function.Periodic x d) (i : ℕ) :
    jump x d i = mult x i := by simp [jump,mult,h _,two_mul]

lemma jump_one [IsDomain R] (h : it c z n = z) (hd : it c z d ≠ z) :
    jump (it c z) d n = 1 := by
  have e := jump_diff c z d n
  rw [Nat.add_comm n d,periodic h d,h] at e
  exact mul_left_cancel₀ (sub_ne_zero.mpr hd) (e.symm.trans (mul_one _).symm)

lemma shift_unit [IsDomain R] (h : it c z n = z) (hd : it c z d ≠ z)
    (i : ℕ) (hi : i < n) : IsUnit (it c z (i+d)+it c z i) := by
  have e := jump_one h hd
  apply isUnit_of_dvd_one
  rw [← e]
  exact Finset.dvd_prod_of_mem (fun j => it c z (j+d)+it c z j) (Finset.mem_range.mpr hi)

lemma sum_stride {A : Type} [AddCommGroup A] (x : ℕ → A) (d k : ℕ) :
    ∑ j ∈ range k, (x (j*d+d)-x (j*d)) = x (k*d)-x 0 := by
  simpa only [Nat.succ_mul,zero_mul] using sum_range_sub (fun i => x (i*d)) k

lemma sum_periodic {A : Type} [AddCommMonoid A] {x : ℕ → A}
    (h : Function.Periodic x d) (k : ℕ) :
    ∑ i ∈ range (k*d), x i = k • ∑ i ∈ range d, x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm]
    exact h.nat_mul k i

end Portrait
