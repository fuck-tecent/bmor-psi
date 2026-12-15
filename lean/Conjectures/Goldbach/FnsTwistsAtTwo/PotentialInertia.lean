import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination

/-
Copyright (c) 2025 Bryan Wang. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The monic equations in the valuation argument are adapted from
`Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean` by Bryan Wang.
-/

/-!
# Changes between models of good reduction

An admissible change between integral Weierstrass models of unit discriminant
has unit scale and integral shift coefficients. On `y² + y = x³` in characteristic
two, a change fixing three distinct affine points has identity coefficients.
-/

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve

section Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private lemma valuation_term_lt_monic (v : Valuation K Γ₀) {a x : K}
    (ha : v a ≤ 1) (hx : 1 < v x) {i j : ℕ} (hij : i < j) :
    v (a * x ^ i) < v (x ^ j) := by
  rw [map_mul, map_pow, map_pow]
  calc
    v a * v x ^ i ≤ v x ^ i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (zero_le : 0 ≤ v x ^ i)
    _ < v x ^ j := pow_lt_pow_right₀ hx hij

private lemma valuation_le_one_of_monic_quadratic (v : Valuation K Γ₀) {a b x : K}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (heq : x ^ 2 = a * x + b) : v x ≤ 1 := by
  refine le_of_not_gt fun hx => ?_
  have hax : v (a * x) < v (x ^ 2) := by
    simpa only [pow_one] using valuation_term_lt_monic v ha hx (by decide : 1 < 2)
  have hb' : v b < v (x ^ 2) := by
    simpa only [pow_zero, mul_one] using valuation_term_lt_monic v hb hx (by decide : 0 < 2)
  exact (v.map_add_lt hax hb').ne (congrArg v heq).symm

private lemma valuation_le_one_of_monic_quartic (v : Valuation K Γ₀) {a b c x : K}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (heq : x ^ 4 = a * x ^ 2 + b * x + c) : v x ≤ 1 := by
  refine le_of_not_gt fun hx => ?_
  have ha' := valuation_term_lt_monic v ha hx (by decide : 2 < 4)
  have hb' : v (b * x) < v (x ^ 4) := by
    simpa only [pow_one] using valuation_term_lt_monic v hb hx (by decide : 1 < 4)
  have hc' : v c < v (x ^ 4) := by
    simpa only [pow_zero, mul_one] using valuation_term_lt_monic v hc hx (by decide : 0 < 4)
  exact (v.map_add_lt (v.map_add_lt ha' hb') hc').ne (congrArg v heq).symm

/-- A change of variables between integral Weierstrass models with unit discriminants
has scale of valuation one and integral shift coefficients. -/
theorem integral_change_of_good_models (v : Valuation K Γ₀) (C : VariableChange K)
    {W W' : WeierstrassCurve K} (hC : C • W = W')
    (hW : v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1)
    (hW' : v W'.a₁ ≤ 1 ∧ v W'.a₂ ≤ 1 ∧ v W'.a₃ ≤ 1 ∧ v W'.a₄ ≤ 1 ∧ v W'.a₆ ≤ 1)
    (hΔ : v W.Δ = 1) (hΔ' : v W'.Δ = 1) :
    v (C.u : K) = 1 ∧ v C.r ≤ 1 ∧ v C.s ≤ 1 ∧ v C.t ≤ 1 := by
  have hu_pow : v (↑(C.u⁻¹) : K) ^ 12 = 1 := by
    simpa only [← hC, variableChange_Δ, map_mul, map_pow, hΔ, mul_one] using hΔ'
  have hu_inv := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hu_pow
  have hu : v (C.u : K) = 1 := by
    simpa only [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] using hu_inv
  have cancel_scale (n : ℕ) (z : K) : (C.u : K) ^ n * ((↑(C.u⁻¹) : K) ^ n * z) = z := by
    rw [← mul_assoc, ← mul_pow, C.u.mul_inv, one_pow, one_mul]

  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := hW
  obtain ⟨ha₁', ha₂', ha₃', ha₄', ha₆'⟩ := hW'
  let O := v.valuationSubring
  let W₀ : WeierstrassCurve O := ⟨⟨_, ha₁⟩, ⟨_, ha₂⟩, ⟨_, ha₃⟩, ⟨_, ha₄⟩, ⟨_, ha₆⟩⟩
  let W₀' : WeierstrassCurve O := ⟨⟨_, ha₁'⟩, ⟨_, ha₂'⟩, ⟨_, ha₃'⟩, ⟨_, ha₄'⟩, ⟨_, ha₆'⟩⟩
  let u₀ : O := ⟨C.u, hu.le⟩
  have hr_eq : C.r ^ 4 = W.b₄ * C.r ^ 2 +
      ((C.u : K) ^ 6 * W'.b₆ + 2 * W.b₆) * C.r + (W.b₈ - (C.u : K) ^ 8 * W'.b₈) := by
    simp only [← hC, variableChange_b₆, variableChange_b₈, cancel_scale]
    ring
  have hr : v C.r ≤ 1 := valuation_le_one_of_monic_quartic v W₀.b₄.property
    (u₀ ^ 6 * W₀'.b₆ + 2 * W₀.b₆).property (W₀.b₈ - u₀ ^ 8 * W₀'.b₈).property hr_eq
  let r₀ : O := ⟨C.r, hr⟩
  have hs_eq : C.s ^ 2 = -W.a₁ * C.s + (W.a₂ + 3 * C.r - (C.u : K) ^ 2 * W'.a₂) := by
    simp only [← hC, variableChange_a₂, cancel_scale]
    ring
  have hs : v C.s ≤ 1 := valuation_le_one_of_monic_quadratic v (-W₀.a₁).property
    (W₀.a₂ + 3 * r₀ - u₀ ^ 2 * W₀'.a₂).property hs_eq
  have ht_eq : C.t ^ 2 = -(W.a₃ + C.r * W.a₁) * C.t +
      (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - (C.u : K) ^ 6 * W'.a₆) := by
    simp only [← hC, variableChange_a₆, cancel_scale]
    ring
  have ht : v C.t ≤ 1 := valuation_le_one_of_monic_quadratic v (-(W₀.a₃ + r₀ * W₀.a₁)).property
    (W₀.a₆ + r₀ * W₀.a₄ + r₀ ^ 2 * W₀.a₂ + r₀ ^ 3 - u₀ ^ 6 * W₀'.a₆).property ht_eq
  exact ⟨hu, hr, hs, ht⟩

end Valuation

section FixedPoints

variable {F : Type*} [Field F]

private lemma y_eq_or_sum_eq_zero {x y z : F} (hy : y ^ 2 + y = x ^ 3)
    (hz : z ^ 2 + z = x ^ 3) : y = z ∨ y + z + 1 = 0 := by
  have h : (y - z) * (y + z + 1) = 0 := by linear_combination hy - hz
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp id

/-- At most two distinct points of `y² + y = x³` have a given x-coordinate. -/
theorem affine_eq_of_three_with_same_x {P Q R : F × F}
    (hP : P.2 ^ 2 + P.2 = P.1 ^ 3) (hQ : Q.2 ^ 2 + Q.2 = Q.1 ^ 3)
    (hR : R.2 ^ 2 + R.2 = R.1 ^ 3) (hxQ : P.1 = Q.1) (hxR : P.1 = R.1) :
    P = Q ∨ P = R ∨ Q = R := by
  rw [← hxQ] at hQ
  rw [← hxR] at hR
  rcases y_eq_or_sum_eq_zero hP hQ with hyQ | hyQ
  · exact Or.inl (Prod.ext hxQ hyQ)
  rcases y_eq_or_sum_eq_zero hP hR with hyR | hyR
  · exact Or.inr (Or.inl (Prod.ext hxR hyR))
  exact Or.inr (Or.inr (Prod.ext (hxQ.symm.trans hxR) (by linear_combination hyQ - hyR)))

private lemma change_eq_identity_of_two_fixed (h2 : (2 : F) = 0) {u r s t : F} {P Q : F × F}
    (hx : P.1 ≠ Q.1)
    (hfixP : u ^ 2 * P.1 + r = P.1 ∧ u ^ 3 * P.2 + u ^ 2 * s * P.1 + t = P.2)
    (hfixQ : u ^ 2 * Q.1 + r = Q.1 ∧ u ^ 3 * Q.2 + u ^ 2 * s * Q.1 + t = Q.2) :
    u = 1 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  have hu_mul : (u ^ 2 - 1) * (P.1 - Q.1) = 0 := by linear_combination hfixP.1 - hfixQ.1
  have hu_sq : u ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hu_mul).resolve_right (sub_ne_zero.mpr hx))
  have hu_sub_sq : (u - 1) ^ 2 = 0 := by linear_combination hu_sq + (1 - u) * h2
  have hu : u = 1 := by
    rw [pow_two, mul_eq_zero, or_self] at hu_sub_sq
    exact sub_eq_zero.mp hu_sub_sq
  subst u
  simp only [one_pow, one_mul] at hfixP hfixQ
  have hr : r = 0 := by linear_combination hfixP.1
  have hs_mul : s * (P.1 - Q.1) = 0 := by linear_combination hfixP.2 - hfixQ.2
  have hs : s = 0 := (mul_eq_zero.mp hs_mul).resolve_right (sub_ne_zero.mpr hx)
  have ht : t = 0 := by linear_combination hfixP.2 - P.1 * hs
  exact ⟨rfl, hr, hs, ht⟩

/-- Over a field of characteristic two, a change fixing three distinct affine points
of `y² + y = x³` has identity coefficients. -/
theorem change_eq_identity_of_three_fixed (h2 : (2 : F) = 0) {u r s t : F} {P Q R : F × F}
    (hP : P.2 ^ 2 + P.2 = P.1 ^ 3) (hQ : Q.2 ^ 2 + Q.2 = Q.1 ^ 3)
    (hR : R.2 ^ 2 + R.2 = R.1 ^ 3) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hfixP : u ^ 2 * P.1 + r = P.1 ∧ u ^ 3 * P.2 + u ^ 2 * s * P.1 + t = P.2)
    (hfixQ : u ^ 2 * Q.1 + r = Q.1 ∧ u ^ 3 * Q.2 + u ^ 2 * s * Q.1 + t = Q.2)
    (hfixR : u ^ 2 * R.1 + r = R.1 ∧ u ^ 3 * R.2 + u ^ 2 * s * R.1 + t = R.2) :
    u = 1 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  by_cases hxQ : P.1 = Q.1
  · by_cases hxR : P.1 = R.1
    · rcases affine_eq_of_three_with_same_x hP hQ hR hxQ hxR with h | h | h
      · exact (hPQ h).elim
      · exact (hPR h).elim
      · exact (hQR h).elim
    · exact change_eq_identity_of_two_fixed h2 hxR hfixP hfixR
  · exact change_eq_identity_of_two_fixed h2 hxQ hfixP hfixQ

end FixedPoints

end Conjectures.Goldbach.FnsTwistsAtTwoAux
