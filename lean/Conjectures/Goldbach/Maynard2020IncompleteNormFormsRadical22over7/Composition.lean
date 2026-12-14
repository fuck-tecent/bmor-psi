import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def layer (m n : ℕ) := piAntidiag (univ : Finset (Fin m)) n

theorem mem_layer {x : Fin m → ℕ} {n : ℕ} : x ∈ layer m n ↔ ∑ i, x i = n := by
  simp [layer]

theorem layer_card (hm : 0<m) (n : ℕ) :
    (layer m n).card * (m-1).factorial ≤ (n+m)^(m-1) := by
  let e : ↥(layer m n) ≃ Sym (Fin m) n :=
    (Equiv.subtypeEquivRight (p:=fun x => x ∈ layer m n)
      (fun _ => mem_layer)).trans (Sym.equivNatSumOfFintype (Fin m) n).symm
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin] at h
  rw [h,Nat.choose_symm_of_eq_add (show m+n-1 = n+(m-1) by omega),mul_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (by omega) _)

theorem moment_eq (n : ℕ) (i j : Fin m) :
    (∑ x ∈ layer m n, x i) = ∑ x ∈ layer m n, x j := by
  let e := Equiv.swap i j
  have eq (x : Fin m → ℕ) (hx : x ∈ layer m n) : x ∘ e ∈ layer m n := by
    rw [mem_layer] at hx ⊢
    exact (Equiv.sum_comp e x).trans hx
  apply sum_nbij' (fun x => x ∘ e) (fun x => x ∘ e) eq eq
  · intro x _
    ext k
    simp [e]
  · intro x _
    ext k
    simp [e]
  · intro x _
    simp [e]

theorem moment (n : ℕ) (i : Fin m) :
    m * (∑ x ∈ layer m n, x i) = (layer m n).card*n := by
  calc
    _ = ∑ _ : Fin m, ∑ x ∈ layer m n, x i := by simp
    _ = ∑ j : Fin m, ∑ x ∈ layer m n, x j := sum_congr rfl fun j _ => moment_eq n i j
    _ = _ := by
      rw [sum_comm]
      exact (sum_congr rfl fun x hx => mem_layer.mp hx).trans (by simp)

theorem moment_bound (hm : 0<m) (n : ℕ) (c : Fin m → ℕ) :
    m.factorial * (∑ x ∈ layer m n, ∑ i, c i*x i) ≤ (n+m)^m * ∑ i, c i := by
  have hfac : m.factorial = (m-1).factorial * m := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.factorial_succ, mul_comm]
    rw [Nat.sub_add_cancel hm]
  rw [hfac, sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  calc
    _ = ((layer m n).card * (m-1).factorial * n)*c i := by
      rw [show (m-1).factorial*m*(c i*∑ x ∈ layer m n, x i) =
        ((m * ∑ x ∈ layer m n, x i) * (m-1).factorial) * c i by ring, moment]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      have h := Nat.mul_le_mul (layer_card hm n) (Nat.le_add_right n m)
      rwa [← pow_succ,Nat.sub_add_cancel hm] at h)

end
end RadicalSieve.Mesh
