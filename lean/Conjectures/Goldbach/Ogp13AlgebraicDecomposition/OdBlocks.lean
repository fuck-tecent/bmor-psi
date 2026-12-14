import Mathlib

namespace Od13
open Finset

def row (K C : ℕ) (s : ℤ) (a : ℕ → ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if j < K*C then
    if i / K + 1 < C then (if j = i+K then s else 0)
    else a (j / K) (j % K) (i % K)
  else 0

private theorem blocks (K C : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range (K*C), f j) = ∑ l ∈ range C, ∑ t ∈ range K, f (K*l+t) := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem row_sum (K C : ℕ) (hk : 0 < K) (_hc : 0 < C)
    (s : ℤ) (a : ℕ → ℕ → ℕ → ℤ) (w : ℕ → ℤ) (r i : ℕ)
    (_hr : r < C) (hi : i < K) :
    ∑ j ∈ range (K*C+1), row K C s a (K*r+i) j * w j =
      if r+1 < C then s*w (K*(r+1)+i)
      else ∑ l ∈ range C, ∑ t ∈ range K, a l t i * w (K*l+t) := by
  have hdiv : (K*r+i) / K = r := by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hmod : (K*r+i) % K = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  by_cases h : r+1 < C
  · have hpos : K*r+i+K < K*C := by
      have hle := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ, Nat.mul_succ] at hle
      omega
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem (K*r+i+K) (mem_range.mpr (by omega))]
    · rw [row, ite_eq_left hpos, hdiv, ite_eq_left h, ite_eq_left rfl, Nat.mul_succ, Nat.add_right_comm]
    · intro j _ hj
      simp [row, hdiv, h, hj]
  · rw [ite_eq_right h, sum_range_succ,
      show row K C s a (K*r+i) (K*C) = 0 by simp [row], zero_mul, add_zero, blocks]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun t ht => ?_
    have ht' := mem_range.mp ht
    have hj : K*l+t < K*C := by
      have hle := Nat.mul_le_mul_left K (Nat.succ_le_of_lt (mem_range.mp hl))
      rw [Nat.mul_succ] at hle
      omega
    rw [row, ite_eq_left hj, hdiv, ite_eq_right h, hmod, Nat.mul_add_div hk,
      Nat.div_eq_of_lt ht', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']

theorem pr_row {X : Type} [Primcodable X] {K C I J : X → ℕ} {s : X → ℤ}
    {a : X → ℕ → ℕ → ℕ → ℤ} (hk : Primrec K) (hc : Primrec C) (hs : Primrec s)
    (ha : ∀ f g h : X → ℕ, Primrec f → Primrec g → Primrec h →
      Primrec (fun x => a x (f x) (g x) (h x)))
    (hi : Primrec I) (hj : Primrec J) :
    Primrec (fun x => row (K x) (C x) (s x) (a x) (I x) (J x)) := by
  unfold row
  exact Primrec.ite (Primrec.nat_lt.comp hj (Primrec.nat_mul.comp hk hc))
    (Primrec.ite (Primrec.nat_lt.comp
      (Primrec.nat_add.comp (Primrec.nat_div.comp hi hk) (.const 1)) hc)
      (Primrec.ite (Primrec.eq.comp hj (Primrec.nat_add.comp hi hk)) hs (.const 0))
      (ha _ _ _ (Primrec.nat_div.comp hj hk)
        (Primrec.nat_mod.comp hj hk) (Primrec.nat_mod.comp hi hk)))
    (.const 0)

end Od13
