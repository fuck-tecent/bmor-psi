import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Frame
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Kernel

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Packets.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues

variable {s t : Finset Idl}

def entry (s : Finset Idl) (x : R) (p : Idl) (a : R) :=
  if p ∈ s then centred p x a else 1

theorem entry_prod (h : s ⊆ t) (x a : R) :
    (∏ p ∈ t, entry s x p a) = kernel s x a := by
  rw [← prod_subset h (f:=fun p => entry s x p a)
    (fun p _ hp => by simp [entry,hp])]
  exact prod_congr rfl fun p hp => by simp [entry,hp]

theorem entry_based (s : Finset Idl) (x : R) (p : Idl) : Based p (entry s x p) := by
  by_cases h : p ∈ s
  · intro a b e
    simpa only [entry,h,ite_true] using centred_based p x e
  intro a b _
  simp [entry,h]

theorem kernel_cross (hs : Primes s) (ht : Primes t) (hne : s ≠ t) (x y : R) :
    mean (md (s ∪ t)) (fun a => kernel s x a * kernel t y a) = 0 := by
  simp only [← entry_prod (subset_union_left (s₁:=s) (s₂:=t)),
    ← entry_prod (subset_union_right (s₁:=s) (s₂:=t)),← prod_mul_distrib]
  rw [prod_means (hs.union ht) _ (fun p _ => (entry_based _ _ p).mul (entry_based _ _ p))]
  by_cases h : s ⊆ t
  · obtain ⟨p,hp,hn⟩ := not_subset.mp (show ¬ t ⊆ s from fun hh => hne (Subset.antisymm h hh))
    apply prod_eq_zero (mem_union_right s hp)
    simpa only [entry,hp,hn,ite_true,ite_false,one_mul] using centred_mean (ht p hp) y
  obtain ⟨p,hp,hn⟩ := not_subset.mp h
  apply prod_eq_zero (mem_union_left t hp)
  simpa only [entry,hp,hn,ite_true,ite_false,mul_one] using centred_mean (hs p hp) x

variable {X Y : Type*} {A : Finset X} {B : Finset Y} {w : X → ℝ} {v : Y → ℝ}
    {x : X → R} {y : Y → R}

def packet (A : Finset X) (w : X → ℝ) (x : X → R) (s : Finset Idl) (a : R) : ℝ :=
  mass (md s) * ∑ i ∈ A, w i * kernel s (x i) a

def energy (A : Finset X) (w : X → ℝ) (x : X → R) (s : Finset Idl) : ℝ :=
  ∑ i ∈ A, w i * packet A w x s (x i)

theorem packet_based (A : Finset X) (w : X → ℝ) (x : X → R) (s : Finset Idl) :
    Based (md s) (packet A w x s) :=
  (Based.sum (s:=A) (fun i _ => (kernel_based s (x i)).scaled (w i))).scaled _

theorem packet_eval (A : Finset X) (w : X → ℝ) (x : X → R)
    (hs : Primes s) (hy : ∀ i ∈ B, Good s (y i)) (v : Y → ℝ) :
    mean (md s) (fun a => packet A w x s a * packet B v y s a) =
      ∑ i ∈ A, w i * packet B v y s (x i) := by
  have he (i : X) : mean (md s) (fun a => kernel s (x i) a * packet B v y s a)
      = invN (md s) * packet B v y s (x i) := by
    have ha (a : R) : kernel s (x i) a * packet B v y s a =
        mass (md s) * (∑ j ∈ B, v j * (kernel s (x i) a * kernel s (y j) a)) := by
      rw [packet,mul_left_comm,Finset.mul_sum _ _ (kernel _ _ _)]
      exact congrArg (_ * ·) (sum_congr rfl fun j _ => mul_left_comm ..)
    simp only [ha,(mean _).mul,(mean _).sum]
    rw [sum_congr rfl (show ∀ j ∈ B, v j * mean (md s)
        (fun a => kernel s (x i) a * kernel s (y j) a) =
        invN (md s) * (v j * kernel s (y j) (x i))
      from fun j hj => by rw [kernel_pair hs (hy j hj),mul_left_comm])]
    rw [← Finset.mul_sum,packet,mul_left_comm]
  have hb (a : R) : packet A w x s a * packet B v y s a =
      mass (md s) * ∑ i ∈ A, w i * (kernel s (x i) a * packet B v y s a) := by
    rw [packet,mul_assoc,Finset.sum_mul]
    simp only [mul_assoc]
  simp only [hb, (mean _).mul,(mean _).sum,he]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm _ (w i), invN, mul_inv_cancel_left₀ (mass_pos hs.nz).ne']

theorem packet_square (A : Finset X) (w : X → ℝ)
    (hs : Primes s) (hx : ∀ i ∈ A, Good s (x i)) :
    mean (md s) (fun a => packet A w x s a ^ 2) = energy A w x s := by
  simp only [sq,energy,packet_eval A w x hs hx]

theorem packet_cross (A : Finset X) (w : X → ℝ) (x : X → R)
    (hs : Primes s) (ht : Primes t) (hne : s ≠ t) :
    mean (md (s ∪ t)) (fun a => packet A w x s a * packet A w x t a) = 0 := by
  have he (a : R) : packet A w x s a * packet A w x t a =
      (mass (md s) * mass (md t)) *
       ∑ i ∈ A, w i * (∑ j ∈ A, w j * (kernel s (x i) a * kernel t (x j) a)) := by
    rw [packet,packet,mul_mul_mul_comm,Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,Finset.mul_sum _ _ (kernel s _ _)]
    exact congrArg (_ * ·) (sum_congr rfl fun j _ => mul_left_comm ..)
  simp only [he,(mean _).mul,(mean _).sum,kernel_cross hs ht hne,mul_zero,sum_const_zero]

end Residues
end Disc47
