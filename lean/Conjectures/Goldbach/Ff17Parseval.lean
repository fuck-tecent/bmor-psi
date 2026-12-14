import Mathlib

namespace BinaryWalsh
open Finset
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ZMod 2
noncomputable def s (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
noncomputable def w (u x : Vec n) := s (∑ i, u i * x i)
noncomputable def T (f : Vec n → ℝ) (u : Vec n) := ∑ x, f x * w u x

lemma sm (a b : ZMod 2) : s (a+b) = s a * s b := by
  have cases2 (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;> norm_num [s, show (1:ZMod 2)+1=0 by decide] <;> decide

lemma wa (u x y : Vec n) : w u (x+y) = w u x * w u y := by
  simp only [w, Pi.add_apply, mul_add, sum_add_distrib, sm]

lemma wc (u x : Vec n) : w u x = w x u := by
  simp only [w, mul_comm]

lemma ort (x y : Vec n) :
    ∑ u, w u x * w u y = if x = y then (2:ℝ)^n else 0 := by
  split_ifs with h
  · subst y
    have q (u : Vec n) : w u x * w u x = 1 := by
      unfold w s
      split <;> norm_num
    simp [q, Vec, ZMod.card]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let e : Vec n := Pi.single i 1
  have he (z : Vec n) : w e z = s (z i) := by
    simp [w, e, Pi.single_apply, ite_mul]
  have neg : s (x i) * s (y i) = -1 := by
    revert hi
    generalize x i = a, y i = b
    have cases2 (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
    rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;> norm_num [s, show (1:ZMod 2)+1=0 by decide]
  have tr := Equiv.sum_comp (Equiv.addRight e) (fun u => w u x * w u y)
  have eq (u : Vec n) : w (u+e) x * w (u+e) y = -(w u x * w u y) := by
    rw [wc (u+e) x, wc (u+e) y, wa, wa, wc x e, wc y e, he, he, wc x u, wc y u]
    linear_combination w u x * w u y * neg
  simp only [Equiv.coe_addRight, eq, sum_neg_distrib] at tr
  linarith

lemma energy (f : Vec n → ℝ) : (2:ℝ)^n * (∑ x, f x ^ 2) = ∑ u, T f u ^ 2 := by
  symm
  simp only [T, sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have rearr (u y : Vec n) :
      f x * w u x * (f y * w u y) = f x * f y * (w u x * w u y) := by ring
  simp only [rearr, ← mul_sum, ort]
  simp [mul_ite, mul_comm]

lemma conv (f g h : Vec n → ℝ) (u : Vec n) :
    T (fun x => (∑ y, f y * g (x-y)) - h x) u = T f u * T g u - T h u := by
  simp only [T, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => f y * g (x-y) * w u x), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, wa]
  ring

lemma bound (F G M K a b : ℝ) (ha : |F-M| ≤ a) (hb : |G-K| ≤ b) :
    (F*G-M*K)^2 ≤ 2*(a^2*G^2+b^2*M^2) := by
  have p := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (ha.trans (le_abs_self a))) (sq_nonneg G)
  have q := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hb.trans (le_abs_self b))) (sq_nonneg M)
  linarith only [p, q, sq_nonneg ((F-M)*G-(G-K)*M)]

end BinaryWalsh
open BinaryWalsh Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Ff17Parseval : (by
  classical
  exact
    ∀ n : ℕ, let V := Fin n → ZMod 2
    let B := fun (f : V → ℝ) (u : V) =>
      ∑ x : V, f x * (if (∑ i, u i * x i) = 0 then 1 else -1)
    ∀ (f g h : V → ℝ) (M K : V → ℝ) (a b : ℝ),
      (∀ u, B h u = M u * K u) → (∀ u, |B f u - M u| ≤ a) → (∀ u, |B g u - K u| ≤ b) →
      (2 : ℝ)^n * (∑ x : V, ((∑ y : V, f y * g (x-y)) - h x)^2) ≤
      2 * (a^2 * (∑ u : V, (B g u)^2) + b^2 * (∑ u : V, (M u)^2))) := by
  classical
  intro n V B f g h M K a b hh hf hg
  change ∀ u, T h u = M u * K u at hh
  change 2^n * (∑ x, ((∑ y, f y * g (x-y)) - h x)^2) ≤
    2 * (a^2 * (∑ u, T g u ^ 2) + b^2 * (∑ u, M u ^ 2))
  rw [energy, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [conv, hh]
  exact bound _ _ _ _ _ _ (hf u) (hg u)
