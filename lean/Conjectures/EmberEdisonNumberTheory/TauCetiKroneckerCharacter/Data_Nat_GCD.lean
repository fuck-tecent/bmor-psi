import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Data/Nat/GCD.lean
-/

section

namespace Nat

 
instance neZero_lcm (m n : ℕ) [NeZero m] [NeZero n] : NeZero (lcm m n) :=
  ⟨lcm_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

 
theorem coprime_pow_sub_one {q N : ℕ} (hq : q ≠ 0) (hN : N ≠ 0) : q.Coprime (q ^ N - 1) :=
  .of_dvd_left (dvd_pow_self q hN) <|
    (coprime_self_sub_right (one_le_pow N q (Nat.pos_of_ne_zero hq))).2 (coprime_one_right _)



 
theorem Coprime.eq_one_of_exists_eq_zero {ι : Type*} [Fintype ι] {x y : ι → ℕ}
    (hc : Nat.Coprime (∏ i, x i) (∏ i, y i)) (hx : ∃ i, x i = 0) : y = 1 := by
  obtain ⟨i, hi⟩ := hx
  have hx0 : (∏ i, x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hy1 : (∏ i, y i) = 1 := (Nat.coprime_zero_left _).mp (hx0 ▸ hc)
  exact funext fun j ↦ Nat.dvd_one.mp (hy1 ▸ Finset.dvd_prod_of_mem y (Finset.mem_univ j))

end Nat
