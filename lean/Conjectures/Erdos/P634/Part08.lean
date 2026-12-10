import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Data.Complex.Basic
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part01
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part06

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_08_01
open scoped Classical

namespace Erdos634.Row15Calculus

open Erdos634.Row15 (g)
open Erdos634.Row15Cases (h Y)

noncomputable def F (x : ℝ) : ℝ := g x * (Y x) ^ 2

noncomputable def D (x : ℝ) : ℝ := (1 - x) ^ 2 * (2 + x) ^ 2

theorem D_eq_h_sq (x : ℝ) : D x = h x ^ 2 := by
  unfold D Erdos634.Row15Cases.h; ring

theorem F_eq_g_div_D (x : ℝ) : F x = g x / D x := by
  have hY2 : Y x ^ 2 = (D x)⁻¹ := by
    unfold Erdos634.Row15Cases.Y
    rw [one_div, inv_pow, D_eq_h_sq]
  unfold F
  rw [hY2, div_eq_mul_inv]

theorem hasDerivAt_g (x : ℝ) :
    HasDerivAt g ((-(2 * x)) * (3 - x ^ 2) + (2 - x ^ 2) * (-(2 * x))) x := by
  have hA : HasDerivAt (fun y : ℝ => (2 : ℝ) - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub (2 : ℝ)
    simpa using this
  have hB : HasDerivAt (fun y : ℝ => (3 : ℝ) - y ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub (3 : ℝ)
    simpa using this
  exact hA.mul hB

theorem hasDerivAt_D (x : ℝ) :
    HasDerivAt D (2 * (1 - x) * (-1) * (2 + x) ^ 2 + (1 - x) ^ 2 * (2 * (2 + x) * 1)) x := by
  have hA0 : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := (hasDerivAt_id x).const_sub 1
  have hB0 : HasDerivAt (fun y : ℝ => 2 + y) (1 : ℝ) x := (hasDerivAt_id x).const_add 2
  have hA := hA0.pow 2
  have hB := hB0.pow 2
  have := hA.mul hB
  convert this using 1
  · funext y; simp [D]
  · norm_num

theorem hasDerivAt_F (x : ℝ) (hx1 : x ≠ 1) (hx2 : x ≠ -2) :
    HasDerivAt F (2 * (x ^ 4 + x ^ 3 - 2 * x - 6) / ((x - 1) ^ 3 * (x + 2) ^ 3)) x := by
  have hg := hasDerivAt_g x
  have hD := hasDerivAt_D x
  have hx1' : (1 : ℝ) - x ≠ 0 := by intro hc; apply hx1; linarith
  have hx2' : (2 : ℝ) + x ≠ 0 := by intro hc; apply hx2; linarith
  have hDx : D x ≠ 0 := by unfold D; exact mul_ne_zero (pow_ne_zero 2 hx1') (pow_ne_zero 2 hx2')
  have hraw := hg.div hD hDx
  have hkey :
      (((-(2 * x)) * (3 - x ^ 2) + (2 - x ^ 2) * (-(2 * x))) * D x - g x *
          (2 * (1 - x) * (-1) * (2 + x) ^ 2 + (1 - x) ^ 2 * (2 * (2 + x) * 1))) / D x ^ 2 =
        2 * (x ^ 4 + x ^ 3 - 2 * x - 6) / ((x - 1) ^ 3 * (x + 2) ^ 3) := by
    have hcube1 : (x - 1) ^ 3 ≠ 0 := by
      have : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      exact pow_ne_zero 3 this
    have hcube2 : (x + 2) ^ 3 ≠ 0 := by
      have : x + 2 ≠ 0 := by intro hc; apply hx2; linarith
      exact pow_ne_zero 3 this
    rw [div_eq_div_iff (pow_ne_zero 2 hDx) (mul_ne_zero hcube1 hcube2)]
    unfold Erdos634.Row15.g D
    ring
  have hFeq : F = fun y => g y / D y := funext F_eq_g_div_D
  rw [hFeq]
  rw [hkey] at hraw
  exact hraw

theorem quartic_neg_open_unit (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    x ^ 4 + x ^ 3 - 2 * x - 6 < 0 := by
  have hxsq : x ^ 2 < 1 := by nlinarith
  have hx4 : x ^ 4 < 1 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 - 1)]
  have hx3 : x ^ 3 < 1 := by nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x - 1)]
  linarith

theorem denom_neg_open_unit (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    (x - 1) ^ 3 * (x + 2) ^ 3 < 0 := by
  have h1 : x - 1 < 0 := by linarith
  have h2 : (0:ℝ) < x + 2 := by linarith
  have hsqpos : (0:ℝ) < (x - 1) ^ 2 := by
    have := mul_pos (neg_pos.mpr h1) (neg_pos.mpr h1)
    nlinarith [this]
  have h1' : (x - 1) ^ 3 < 0 := by
    have hcube : (x - 1) ^ 3 = (x - 1) * (x - 1) ^ 2 := by ring
    rw [hcube]; exact mul_neg_of_neg_of_pos h1 hsqpos
  have h2' : (0:ℝ) < (x + 2) ^ 3 := by positivity
  exact mul_neg_of_neg_of_pos h1' h2'

theorem deriv_F_pos_open_unit (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    0 < 2 * (x ^ 4 + x ^ 3 - 2 * x - 6) / ((x - 1) ^ 3 * (x + 2) ^ 3) := by
  have hnum : 2 * (x ^ 4 + x ^ 3 - 2 * x - 6) < 0 := by
    have := quartic_neg_open_unit x hx1 hx2; linarith
  have hden : (x - 1) ^ 3 * (x + 2) ^ 3 < 0 := denom_neg_open_unit x hx1 hx2
  exact div_pos_of_neg_of_neg hnum hden

theorem continuousOn_F : ContinuousOn F (Set.Ioo (-1 : ℝ) 1) := by
  intro x hx
  have hx1 : x ≠ 1 := ne_of_lt hx.2
  have hx2 : x ≠ -2 := by
    intro hc; rw [hc] at hx; linarith [hx.1]
  exact (hasDerivAt_F x hx1 hx2).continuousAt.continuousWithinAt

theorem deriv_F_eq (x : ℝ) (hx1 : x ≠ 1) (hx2 : x ≠ -2) :
    deriv F x = 2 * (x ^ 4 + x ^ 3 - 2 * x - 6) / ((x - 1) ^ 3 * (x + 2) ^ 3) :=
  (hasDerivAt_F x hx1 hx2).deriv

theorem strictMonoOn_F : StrictMonoOn F (Set.Ioo (-1 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) continuousOn_F
  intro x hx
  rw [interior_Ioo] at hx
  have hx1 : x ≠ 1 := ne_of_lt hx.2
  have hx2 : x ≠ -2 := by intro hc; rw [hc] at hx; linarith [hx.1]
  rw [deriv_F_eq x hx1 hx2]
  exact deriv_F_pos_open_unit x hx.1 hx.2

theorem row15_leaf7_not_in_open_unit (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hv1 : -1 < v) (hv2 : v < 1) (hvs : v ≠ s) (hEq : F s = F v) : False := by
  have hsMem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
  have hvMem : v ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hv1, hv2⟩
  have := strictMonoOn_F.injOn hsMem hvMem hEq
  exact hvs this.symm

theorem g_v_nonpos_leaf8 (v : ℝ) (hv1 : 2 ≤ v ^ 2) (hv2 : v ^ 2 ≤ 3) : g v ≤ 0 := by
  unfold Erdos634.Row15.g
  have h1 : 2 - v ^ 2 ≤ 0 := by linarith
  have h2 : 0 ≤ 3 - v ^ 2 := by linarith
  nlinarith

theorem F_v_nonpos_leaf8 (v : ℝ) (hv1 : 2 ≤ v ^ 2) (hv2 : v ^ 2 ≤ 3) : F v ≤ 0 := by
  have hg : g v ≤ 0 := g_v_nonpos_leaf8 v hv1 hv2
  have hYsq : 0 ≤ Y v ^ 2 := sq_nonneg _
  unfold F
  nlinarith

theorem F_s_pos (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : 0 < F s := by
  have hg : g s > 2 := Erdos634.Row15Cases.g_s_gt_two s hs0 hs1
  have hYpos : 0 < Y s := Erdos634.Row15Cases.Y_s_pos s hs0 hs1
  have hYsq : 0 < Y s ^ 2 := by positivity
  unfold F
  nlinarith

theorem row15_leaf8 (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hv1 : 2 ≤ v ^ 2) (hv2 : v ^ 2 ≤ 3) (hEq : F s = F v) : False := by
  have h1 : 0 < F s := F_s_pos s hs0 hs1
  have h2 : F v ≤ 0 := F_v_nonpos_leaf8 v hv1 hv2
  linarith [hEq ▸ h1]

theorem F_zero_eq : F 0 = 3 / 2 := by
  unfold F Erdos634.Row15.g Erdos634.Row15Cases.Y Erdos634.Row15Cases.h
  norm_num

theorem F_zero_lt_F_s (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : F 0 < F s := by
  have h0Mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsMem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
  exact strictMonoOn_F h0Mem hsMem hs0

theorem F_v_lt_three_half_ge (v : ℝ) (hv : (17 : ℝ) / 10 ≤ v) : F v < 3 / 2 := by
  have hv0 : (0:ℝ) < v := by linarith
  have hFv : F v = (2 - v ^ 2) * (3 - v ^ 2) / D v := by
    rw [F_eq_g_div_D]; rfl
  rw [hFv]
  unfold D
  have h1neg : (1:ℝ) - v < 0 := by linarith
  have h2pos : (0:ℝ) < 2 + v := by linarith
  have hsq1 : (0:ℝ) < (1 - v) ^ 2 := by nlinarith [mul_pos (neg_pos.mpr h1neg) (neg_pos.mpr h1neg)]
  have hsq2 : (0:ℝ) < (2 + v) ^ 2 := by positivity
  have hden_pos : (0:ℝ) < (1 - v) ^ 2 * (2 + v) ^ 2 := mul_pos hsq1 hsq2
  rw [div_lt_iff₀ hden_pos]
  have hv2 : (289:ℝ) / 100 ≤ v ^ 2 := by nlinarith
  have hv3 : (0:ℝ) < v ^ 3 := pow_pos hv0 3
  nlinarith [hv2, hv3, hv0]

theorem row15_leaf9 (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hv : (17 : ℝ) / 10 ≤ v)
    (hEq : F s = F v) : False := by
  have h1 : F v < 3 / 2 := F_v_lt_three_half_ge v hv
  have h2 : F (0 : ℝ) = 3 / 2 := F_zero_eq
  have h3 : F (0 : ℝ) < F s := F_zero_lt_F_s s hs0 hs1
  linarith [hEq ▸ h1]

end Erdos634.Row15Calculus
end PackMod_08_01

section PackMod_08_02
namespace Erdos634.FCStep2

theorem sq_dvd_prime_eq_one {a N : ℕ} (hN : N.Prime) (h : a ^ 2 ∣ N) : a = 1 := by
  have ha : a ∣ N := dvd_trans (dvd_pow_self a two_ne_zero) h
  rcases hN.eq_one_or_self_of_dvd a ha with h1 | h1
  · exact h1
  · rw [h1] at h
    have hle := Nat.le_of_dvd hN.pos h
    nlinarith [hN.two_le]

theorem int_sq_dvd_prime {m : ℤ} {N : ℕ} (hN : N.Prime) (h : m ^ 2 ∣ (N : ℤ)) : m ^ 2 = 1 := by
  have h0 : (m ^ 2).natAbs ∣ ((N : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h0
  have h1 : m.natAbs = 1 := sq_dvd_prime_eq_one hN h0
  rcases Int.natAbs_eq m with hm | hm <;> rw [hm, h1] <;> norm_num

theorem mul_eq_prime_mul_sq_of_raw {A B M R : ℤ} {N : ℕ} (hN : N.Prime) (hM : M ≠ 0)
    (h : (N : ℤ) * R ^ 2 = M ^ 2 * A * B) : ∃ w : ℤ, A * B = (N : ℤ) * w ^ 2 := by
  have hgpos : 0 < Int.gcd M R := Int.gcd_pos_iff.mpr (Or.inl hM)
  obtain ⟨g, m, r, hg0, hcop, hMe, hRe⟩ := Int.exists_gcd_one' hgpos
  have hgne : ((g : ℤ)) ≠ 0 := by exact_mod_cast hg0.ne'
  
  have hcancel : ((g : ℤ)) ^ 2 * ((N : ℤ) * r ^ 2) = ((g : ℤ)) ^ 2 * (m ^ 2 * (A * B)) := by
    rw [hMe, hRe] at h; ring_nf; ring_nf at h; linarith [h]
  have hkey : (N : ℤ) * r ^ 2 = m ^ 2 * (A * B) :=
    mul_left_cancel₀ (pow_ne_zero 2 hgne) hcancel
  
  have hcopI : IsCoprime m r := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcop2 : IsCoprime (m ^ 2) (r ^ 2) := hcopI.pow
  have hdvd : m ^ 2 ∣ (N : ℤ) * r ^ 2 := ⟨A * B, hkey⟩
  have hm1 : m ^ 2 = 1 := int_sq_dvd_prime hN (hcop2.dvd_of_dvd_mul_right hdvd)
  exact ⟨r, by rw [hm1, one_mul] at hkey; exact hkey.symm⟩

private theorem pos_of_sq_or_neg_sq {x a : ℤ} (hx : 0 < x) (h : x = a ^ 2 ∨ x = -a ^ 2) :
    x = a ^ 2 := by
  rcases h with h | h
  · exact h
  · exfalso; nlinarith [sq_nonneg a]

theorem split_of_mul_eq_prime_mul_sq {A B w : ℤ} {N : ℕ} (hN : N.Prime)
    (hAB : IsCoprime A B) (hA : 0 < A) (hB : 0 < B) (h : A * B = (N : ℤ) * w ^ 2) :
    (∃ u v : ℤ, A = (N : ℤ) * u ^ 2 ∧ B = v ^ 2) ∨
    (∃ u v : ℤ, A = u ^ 2 ∧ B = (N : ℤ) * v ^ 2) := by
  have hNp : Prime ((N : ℤ)) := Nat.prime_iff_prime_int.mp hN
  have hN0 : ((N : ℤ)) ≠ 0 := hNp.ne_zero
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN.pos
  have hdvd : ((N : ℤ)) ∣ A * B := ⟨w ^ 2, h⟩
  rcases (hNp.dvd_mul).mp hdvd with hdA | hdB
  · 
    obtain ⟨A₁, hA₁⟩ := hdA
    have hA₁pos : 0 < A₁ := by nlinarith [hA, hNpos]
    have hsq : A₁ * B = w ^ 2 := by
      have : (N : ℤ) * (A₁ * B) = (N : ℤ) * w ^ 2 := by rw [hA₁] at h; linarith [h]
      exact mul_left_cancel₀ hN0 this
    have hcop1 : IsCoprime A₁ B := hAB.of_isCoprime_of_dvd_left ⟨(N : ℤ), by rw [hA₁]; ring⟩
    obtain ⟨u, hu⟩ := Int.sq_of_isCoprime hcop1 hsq
    obtain ⟨v, hv⟩ := Int.sq_of_isCoprime hcop1.symm (by rw [mul_comm]; exact hsq)
    exact Or.inl ⟨u, v, by rw [hA₁, pos_of_sq_or_neg_sq hA₁pos hu], pos_of_sq_or_neg_sq hB hv⟩
  · 
    obtain ⟨B₁, hB₁⟩ := hdB
    have hB₁pos : 0 < B₁ := by nlinarith [hB, hNpos]
    have hsq : A * B₁ = w ^ 2 := by
      have : (N : ℤ) * (A * B₁) = (N : ℤ) * w ^ 2 := by rw [hB₁] at h; linarith [h]
      exact mul_left_cancel₀ hN0 this
    have hcop1 : IsCoprime A B₁ := hAB.of_isCoprime_of_dvd_right ⟨(N : ℤ), by rw [hB₁]; ring⟩
    obtain ⟨u, hu⟩ := Int.sq_of_isCoprime hcop1 hsq
    obtain ⟨v, hv⟩ := Int.sq_of_isCoprime hcop1.symm (by rw [mul_comm]; exact hsq)
    exact Or.inr ⟨u, v, pos_of_sq_or_neg_sq hA hu, by rw [hB₁, pos_of_sq_or_neg_sq hB₁pos hv]⟩

theorem split_of_raw {A B M R : ℤ} {N : ℕ} (hN : N.Prime) (hAB : IsCoprime A B)
    (hA : 0 < A) (hB : 0 < B) (hM : M ≠ 0) (h : (N : ℤ) * R ^ 2 = M ^ 2 * A * B) :
    (∃ u v : ℤ, A = (N : ℤ) * u ^ 2 ∧ B = v ^ 2) ∨
    (∃ u v : ℤ, A = u ^ 2 ∧ B = (N : ℤ) * v ^ 2) := by
  obtain ⟨w, hw⟩ := mul_eq_prime_mul_sq_of_raw hN hM h
  exact split_of_mul_eq_prime_mul_sq hN hAB hA hB hw

theorem A_pos {e f : ℤ} (he : 0 < e) (hef : e < f) : 0 < 2 * f ^ 2 - e ^ 2 := by nlinarith

theorem B_pos {e f : ℤ} (he : 0 < e) (hef : e < f) : 0 < 3 * f ^ 2 - e ^ 2 := by nlinarith

theorem fourcomp_prime_eq_two_raw {e f M R : ℤ} {N : ℕ}
    (hc : IsCoprime e f) (hN : N.Prime) (he : 0 < e) (hef : e < f)
    (hABcop : IsCoprime (2 * f ^ 2 - e ^ 2) (3 * f ^ 2 - e ^ 2)) (hM : M ≠ 0)
    (h : (N : ℤ) * R ^ 2 = M ^ 2 * (2 * f ^ 2 - e ^ 2) * (3 * f ^ 2 - e ^ 2)) : N = 2 :=
  Erdos634.FourCompCongruence.fourcomp_no_odd_prime hc hN
    (split_of_raw hN hABcop (A_pos he hef) (B_pos he hef) hM h)

section Witness

theorem witness_branch_one :
    (3 : ℕ).Prime ∧ IsCoprime (3 : ℤ) (4 : ℤ) ∧ (0 : ℤ) < 3 ∧ (0 : ℤ) < 4 ∧ (1 : ℤ) ≠ 0 ∧
      ((3 : ℕ) : ℤ) * (2 : ℤ) ^ 2 = (1 : ℤ) ^ 2 * (3 : ℤ) * (4 : ℤ) :=
  ⟨by norm_num, ⟨-1, 1, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : (∃ u v : ℤ, (3 : ℤ) = ((3 : ℕ) : ℤ) * u ^ 2 ∧ (4 : ℤ) = v ^ 2) ∨
    (∃ u v : ℤ, (3 : ℤ) = u ^ 2 ∧ (4 : ℤ) = ((3 : ℕ) : ℤ) * v ^ 2) :=
  split_of_raw (M := 1) (R := 2) (by norm_num) ⟨-1, 1, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem witness_branch_two :
    ((3 : ℕ) : ℤ) * (10 : ℤ) ^ 2 = (5 : ℤ) ^ 2 * (4 : ℤ) * (3 : ℤ) := by norm_num

example : (∃ u v : ℤ, (4 : ℤ) = ((3 : ℕ) : ℤ) * u ^ 2 ∧ (3 : ℤ) = v ^ 2) ∨
    (∃ u v : ℤ, (4 : ℤ) = u ^ 2 ∧ (3 : ℤ) = ((3 : ℕ) : ℤ) * v ^ 2) :=
  split_of_raw (M := 5) (R := 10) (by norm_num) ⟨1, -1, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem witness_647_2993_hyps :
    (2 * (2993 : ℤ) ^ 2 - (647 : ℤ) ^ 2 = 17497489) ∧
    (3 * (2993 : ℤ) ^ 2 - (647 : ℤ) ^ 2 = 26455538) ∧
    IsCoprime (17497489 : ℤ) (26455538 : ℤ) ∧
    (0 : ℤ) < 17497489 ∧ (0 : ℤ) < 26455538 ∧
    (17497489 : ℤ) * 26455538 = ((2 : ℕ) : ℤ) * (15213571 : ℤ) ^ 2 :=
  ⟨by norm_num, by norm_num, ⟨144093, -95302, by norm_num⟩,
   by norm_num, by norm_num, by norm_num⟩

example : (∃ u v : ℤ, (17497489 : ℤ) = ((2 : ℕ) : ℤ) * u ^ 2 ∧ (26455538 : ℤ) = v ^ 2) ∨
    (∃ u v : ℤ, (17497489 : ℤ) = u ^ 2 ∧ (26455538 : ℤ) = ((2 : ℕ) : ℤ) * v ^ 2) :=
  split_of_mul_eq_prime_mul_sq (w := 15213571) (by norm_num) ⟨144093, -95302, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num)

theorem witness_647_2993_is_branch_two :
    (17497489 : ℤ) = (4183 : ℤ) ^ 2 ∧ (26455538 : ℤ) = ((2 : ℕ) : ℤ) * (3637 : ℤ) ^ 2 := by
  norm_num

theorem witness_small_branches :
    ((3 : ℤ) = ((3 : ℕ) : ℤ) * (1 : ℤ) ^ 2 ∧ (4 : ℤ) = (2 : ℤ) ^ 2) ∧
    ((4 : ℤ) = (2 : ℤ) ^ 2 ∧ (3 : ℤ) = ((3 : ℕ) : ℤ) * (1 : ℤ) ^ 2) := by
  norm_num

end Witness

theorem chain_unconditional {e f M R : ℤ} {N : ℕ}
    (hc : IsCoprime e f) (hN : N.Prime) (he : 0 < e) (hef : e < f) (hM : M ≠ 0)
    (h : (N : ℤ) * R ^ 2 = M ^ 2 * (2 * f ^ 2 - e ^ 2) * (3 * f ^ 2 - e ^ 2)) : N = 2 :=
  fourcomp_prime_eq_two_raw hc hN he hef (Erdos634.FCStep1.gcd_A_B hc) hM h

end Erdos634.FCStep2
end PackMod_08_02

section PackMod_08_03
namespace Erdos634.EdgeDisjoint

open Erdos634.Geometry

theorem exists_pos_dir (T : Tri) (k : Fin 3) : ∃ v : Plane, 0 < (T.basis.coord k).linear v := by
  have h := T.coord_linear_ne_zero k
  obtain ⟨v, hv⟩ : ∃ v, (T.basis.coord k).linear v ≠ 0 := by
    by_contra hc
    exact h (LinearMap.ext (by intro x; by_contra hx; exact hc ⟨x, hx⟩))
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact ⟨-v, by simpa using hlt⟩
  · exact ⟨v, hgt⟩

theorem coord_add_smul (f : Plane →ᵃ[ℝ] ℝ) (x v : Plane) (t : ℝ) :
    f (x + t • v) = f x + t * f.linear v := by
  have h : x + t • v = (t • v) +ᵥ x := by simp [vadd_eq_add]; abel
  rw [h, f.map_vadd]
  simp [add_comm]

theorem interiors_meet_of_same_side (T S : Tri) (k l : Fin 3) (x : Plane)
    (hxT : x ∈ T.carrier) (hxS : x ∈ S.carrier)
    (hT1 : 0 < T.basis.coord (k + 1) x) (hT2 : 0 < T.basis.coord (k + 2) x)
    (hS1 : 0 < S.basis.coord (l + 1) x) (hS2 : 0 < S.basis.coord (l + 2) x)
    (hside : ∀ y : Plane, 0 < T.basis.coord k y ↔ 0 < S.basis.coord l y) :
    (interior T.carrier ∩ interior S.carrier).Nonempty := by
  classical
  
  have hfin : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  
  set W : Set Plane := {y | 0 < T.basis.coord (k + 1) y ∧ 0 < T.basis.coord (k + 2) y ∧
      0 < S.basis.coord (l + 1) y ∧ 0 < S.basis.coord (l + 2) y} with hW
  have hWopen : IsOpen W := by
    have c : ∀ (U : Tri) (j : Fin 3), Continuous (U.basis.coord j) := fun U j =>
      AffineMap.continuous_of_finiteDimensional _
    have h := ((isOpen_lt (continuous_const (y := (0 : ℝ))) (c T (k+1))).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) (c T (k+2))).inter
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) (c S (l+1))).inter
          (isOpen_lt (continuous_const (y := (0 : ℝ))) (c S (l+2))))))
    convert h using 1
    ext y
    simp [W, Set.mem_inter_iff]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen x ⟨hT1, hT2, hS1, hS2⟩
  
  obtain ⟨v, hv⟩ := exists_pos_dir T k
  have hvne : v ≠ 0 := by rintro rfl; simp at hv
  set t : ℝ := min (r / (2 * ‖v‖)) 1 with ht
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have htpos : 0 < t := lt_min (by positivity) one_pos
  set y : Plane := x + t • v with hy
  have hdist : dist y x < r := by
    have : dist y x = t * ‖v‖ := by
      simp [hy, dist_eq_norm, norm_smul, abs_of_pos htpos]
    rw [this]
    calc t * ‖v‖ ≤ (r / (2 * ‖v‖)) * ‖v‖ := by
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hvpos)
      _ = r / 2 := by field_simp
      _ < r := by linarith
  have hyW : y ∈ W := hball (Metric.mem_ball.mpr hdist)
  
  have hTk : 0 < T.basis.coord k y := by
    have hx0 : 0 ≤ T.basis.coord k x := by
      have := (T.carrier_eq_nonneg_coord ▸ hxT : x ∈ {y | ∀ i, 0 ≤ T.basis.coord i y})
      exact this k
    have := coord_add_smul (T.basis.coord k) x v t
    rw [hy, this]
    nlinarith
  have hSl : 0 < S.basis.coord l y := (hside y).mp hTk
  
  have hTall : ∀ i, 0 < T.basis.coord i y := by
    intro i
    rcases hfin k i with rfl | rfl | rfl
    · exact hTk
    · exact hyW.1
    · exact hyW.2.1
  have hSall : ∀ i, 0 < S.basis.coord i y := by
    intro i
    rcases hfin l i with rfl | rfl | rfl
    · exact hSl
    · exact hyW.2.2.1
    · exact hyW.2.2.2
  obtain ⟨rT, hrT, hsubT⟩ := T.ball_subset_of_pos hTall
  obtain ⟨rS, hrS, hsubS⟩ := S.ball_subset_of_pos hSall
  refine ⟨y, ?_, ?_⟩
  · exact mem_interior.mpr ⟨Metric.ball y rT, hsubT, Metric.isOpen_ball, Metric.mem_ball_self hrT⟩
  · exact mem_interior.mpr ⟨Metric.ball y rS, hsubS, Metric.isOpen_ball, Metric.mem_ball_self hrS⟩

theorem no_same_side_contact {N : ℕ} (D : Dissection N) (i j : Fin N) (hij : i ≠ j)
    (k l : Fin 3) (x : Plane)
    (hxT : x ∈ (D.tile i).carrier) (hxS : x ∈ (D.tile j).carrier)
    (hT1 : 0 < (D.tile i).basis.coord (k + 1) x) (hT2 : 0 < (D.tile i).basis.coord (k + 2) x)
    (hS1 : 0 < (D.tile j).basis.coord (l + 1) x) (hS2 : 0 < (D.tile j).basis.coord (l + 2) x)
    (hside : ∀ y : Plane, 0 < (D.tile i).basis.coord k y ↔ 0 < (D.tile j).basis.coord l y) :
    False := by
  obtain ⟨y, hy1, hy2⟩ :=
    interiors_meet_of_same_side (D.tile i) (D.tile j) k l x hxT hxS hT1 hT2 hS1 hS2 hside
  exact Set.disjoint_left.mp (D.interiors_disjoint hij) hy1 hy2

end Erdos634.EdgeDisjoint
end PackMod_08_03

section PackMod_08_04
open scoped Classical

namespace Erdos634.Row15Cases2

open Erdos634.Row15 (g)
open Erdos634.Row15Cases (h Y)

theorem quartic_sos (r : ℝ) :
    r ^ 4 + r ^ 3 - 4 * r ^ 2 - 2 * r + 5 =
      (r ^ 2 + r / 2 - 11 / 5) ^ 2 + (3 / 20) * (r + 2 / 3) ^ 2 + 7 / 75 := by
  ring

theorem quartic_pos (r : ℝ) : 0 < r ^ 4 + r ^ 3 - 4 * r ^ 2 - 2 * r + 5 := by
  rw [quartic_sos]
  have h1 : (0:ℝ) ≤ (r ^ 2 + r / 2 - 11 / 5) ^ 2 := sq_nonneg _
  have h2 : (0:ℝ) ≤ (3 / 20) * (r + 2 / 3) ^ 2 := by positivity
  linarith

theorem row15_deg3_impossible (M : ℤ) (r : ℝ) (hM : 1 ≤ M) (hr1 : r ≠ 1) (hr2 : r ≠ -2)
    (na : ℤ) (hna_nonneg : 0 ≤ na)
    (hna : (na : ℝ) = -(M : ℝ) * (r ^ 4 + r ^ 3 - 4 * r ^ 2 - 2 * r + 5) /
      ((r - 1) ^ 2 * (r + 2) ^ 2)) : False := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hquart : 0 < r ^ 4 + r ^ 3 - 4 * r ^ 2 - 2 * r + 5 := quartic_pos r
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hr2' : r + 2 ≠ 0 := by intro hcon; apply hr2; linarith
  have h1sq : (0:ℝ) < (r - 1) ^ 2 := by
    rcases lt_or_gt_of_ne hr1' with hlt1 | hlt1
    · nlinarith
    · nlinarith
  have h2sq : (0:ℝ) < (r + 2) ^ 2 := by
    rcases lt_or_gt_of_ne hr2' with hlt2 | hlt2
    · nlinarith
    · nlinarith
  have hden : (0:ℝ) < (r - 1) ^ 2 * (r + 2) ^ 2 := mul_pos h1sq h2sq
  have hnum : (0:ℝ) < (M : ℝ) * (r ^ 4 + r ^ 3 - 4 * r ^ 2 - 2 * r + 5) :=
    mul_pos (by linarith) hquart
  have hlt : (na : ℝ) < 0 := by
    rw [hna]
    exact div_neg_of_neg_of_pos (by linarith) hden
  have hge : (0 : ℝ) ≤ (na : ℝ) := by exact_mod_cast hna_nonneg
  linarith

theorem g_v_le_g_s_leaf6 (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hv1 : -1 < v) (hv2 : v ≤ -s) :
    g v ≤ g s := by
  unfold g
  have hvs : s ≤ -v := by linarith
  have hv0 : 0 ≤ -v := by linarith
  have hsqle : s ^ 2 ≤ v ^ 2 := by nlinarith [mul_le_mul hvs hvs hs0.le hv0]
  have hsum_lt2 : s ^ 2 + v ^ 2 < 2 := by nlinarith
  
  nlinarith [mul_nonneg (sub_nonneg.mpr hsqle) (by linarith : (0:ℝ) ≤ 5 - (v ^ 2 + s ^ 2))]

theorem h_v_pos_leaf6 (v : ℝ) (hv1 : -1 < v) (hv2 : v < 1) : 0 < h v := by
  unfold Erdos634.Row15Cases.h; nlinarith

theorem h_s_pos_leaf6 (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : 0 < h s := by
  unfold Erdos634.Row15Cases.h; nlinarith

theorem row15_leaf6_no_equality (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hv1 : -1 < v) (hv2 : v ≤ -s) (hYeq : Y s = Y v) : False := by
  have hs2 : v < 1 := by linarith
  have hhs : 0 < h s := h_s_pos_leaf6 s hs0 hs1
  have hhv : 0 < h v := h_v_pos_leaf6 v hv1 hs2
  have hYeq' : (1:ℝ) / h s = 1 / h v := by
    unfold Erdos634.Row15Cases.Y at hYeq; exact hYeq
  have hheq : h s = h v := by
    have hcross := (div_eq_div_iff hhs.ne' hhv.ne').mp hYeq'
    linarith [hcross]
  have hfact : (v - s) * (1 + v + s) = 0 := by
    have hid : (v - s) * (1 + v + s) = h s - h v := by unfold Erdos634.Row15Cases.h; ring
    rw [hid, hheq]; ring
  have hvs : v - s ≠ 0 := by
    intro hc
    have : v = s := by linarith
    rw [this] at hv2
    linarith
  have hsum : 1 + v + s = 0 := by
    rcases mul_eq_zero.mp hfact with h1 | h1
    · exact absurd h1 hvs
    · exact h1
  linarith

theorem row15_Pge0_v_in_neg1_negs (s v : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hv1 : -1 < v) (hv2 : v ≤ -s) (hYle : Y v ≤ Y s)
    (hEq : g s * Y s ^ 2 = g v * Y v ^ 2) : False := by
  have hs2 : v < 1 := by linarith
  have hYv0 : 0 < Y v := by
    unfold Erdos634.Row15Cases.Y; exact div_pos one_pos (h_v_pos_leaf6 v hv1 hs2)
  have hYs0 : 0 < Y s := by
    unfold Erdos634.Row15Cases.Y; exact div_pos one_pos (h_s_pos_leaf6 s hs0 hs1)
  have hg : g v ≤ g s := g_v_le_g_s_leaf6 s v hs0 hs1 hv1 hv2
  have hgs2 : g s > 2 := Erdos634.Row15Cases.g_s_gt_two s hs0 hs1
  rcases hYle.lt_or_eq with hlt | heq
  · 
    have hsq : Y v ^ 2 < Y s ^ 2 := by nlinarith
    have hchain1 : g s * Y v ^ 2 < g s * Y s ^ 2 := by nlinarith
    have hchain2 : g v * Y v ^ 2 ≤ g s * Y v ^ 2 := by nlinarith [mul_nonneg hYv0.le hYv0.le]
    nlinarith
  · 
    exact row15_leaf6_no_equality s v hs0 hs1 hv1 hv2 heq.symm

end Erdos634.Row15Cases2
end PackMod_08_04

section PackMod_08_05
namespace Erdos634.ConvexCover

open Erdos634.Geometry MeasureTheory

variable {N : ℕ}

theorem aedisjoint_of_interiors {t₁ t₂ : Tri}
    (h : Disjoint (interior t₁.carrier) (interior t₂.carrier)) :
    AEDisjoint volume t₁.carrier t₂.carrier := by
  have hsub : t₁.carrier ∩ t₂.carrier ⊆ frontier t₁.carrier ∪ frontier t₂.carrier := by
    rintro x ⟨hx₁, hx₂⟩
    by_cases h1 : x ∈ interior t₁.carrier
    · by_cases h2 : x ∈ interior t₂.carrier
      · exact absurd h2 (Set.disjoint_left.mp h h1)
      · exact Or.inr ⟨subset_closure hx₂, h2⟩
    · exact Or.inl ⟨subset_closure hx₁, h1⟩
  exact measure_mono_null hsub (measure_union_null t₁.volume_frontier t₂.volume_frontier)

theorem volume_pos_of_isOpen {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < volume U :=
  hU.measure_pos volume hne

theorem volume_iUnion_eq_sum (tile : Fin N → Tri)
    (hdisj : Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier)) :
    volume (⋃ i, (tile i).carrier) = ∑ i, volume (tile i).carrier := by
  rw [measure_iUnion₀ (fun i j hij => aedisjoint_of_interiors (hdisj hij))
    (fun i => (tile i).nullMeasurableSet), tsum_fintype]

theorem covers_of_volume (target : Tri) (tile : Fin N → Tri)
    (hsub : ∀ i, (tile i).carrier ⊆ target.carrier)
    (hdisj : Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier))
    (hvol : ∑ i, volume (tile i).carrier = volume target.carrier) :
    (⋃ i, (tile i).carrier) = target.carrier := by
  classical
  set U : Set Plane := ⋃ i, (tile i).carrier with hUdef
  have hUsub : U ⊆ target.carrier := Set.iUnion_subset hsub
  have hUvol : volume U = volume target.carrier := by
    rw [hUdef, volume_iUnion_eq_sum tile hdisj, hvol]
  
  have hUclosed : IsClosed U := by
    rw [hUdef]
    exact isClosed_iUnion_of_finite fun i => (tile i).isCompact.isClosed
  refine Set.Subset.antisymm hUsub ?_
  
  by_contra hcon
  obtain ⟨x, hxT, hxU⟩ : ∃ x, x ∈ target.carrier ∧ x ∉ U := by
    by_contra hall
    push_neg at hall
    exact hcon fun x hx => hall x hx
  
  have hVopen : IsOpen (Uᶜ) := hUclosed.isOpen_compl
  have hxcl : x ∈ closure (interior target.carrier) := by
    have hconv : Convex ℝ target.carrier := by
      rw [Erdos634.Geometry.Tri.carrier]; exact convex_convexHull ℝ _
    have hclosed : IsClosed target.carrier := target.isCompact.isClosed
    have := hconv.closure_interior_eq_closure_of_nonempty_interior target.interior_nonempty
    rw [this, hclosed.closure_eq]
    exact hxT
  
  obtain ⟨y, hyV, hyI⟩ : ∃ y, y ∈ Uᶜ ∧ y ∈ interior target.carrier :=
    mem_closure_iff.mp hxcl (Uᶜ) hVopen hxU
  
  set W : Set Plane := Uᶜ ∩ interior target.carrier with hWdef
  have hWopen : IsOpen W := hVopen.inter isOpen_interior
  have hWne : W.Nonempty := ⟨y, hyV, hyI⟩
  have hWpos : 0 < volume W := volume_pos_of_isOpen hWopen hWne
  have hWsub : W ⊆ target.carrier := fun z hz => interior_subset hz.2
  have hWdisj : Disjoint U W := Set.disjoint_right.mpr fun z hz => hz.1
  
  have hsum : volume U + volume W ≤ volume target.carrier := by
    have hunion : volume (U ∪ W) = volume U + volume W :=
      measure_union₀ hWopen.measurableSet.nullMeasurableSet hWdisj.aedisjoint
    rw [← hunion]
    exact measure_mono (Set.union_subset hUsub hWsub)
  rw [hUvol] at hsum
  have hfin : volume target.carrier ≠ ⊤ := target.volume_ne_top
  have : volume target.carrier + 0 < volume target.carrier + volume W :=
    ENNReal.add_lt_add_left hfin hWpos
  simp only [add_zero] at this
  exact absurd hsum (not_le.mpr this)

noncomputable def ofCertificate (target : Tri) (tile : Fin N → Tri)
    (hsub : ∀ i, (tile i).carrier ⊆ target.carrier)
    (hdisj : Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier))
    (hvol : ∑ i, volume (tile i).carrier = volume target.carrier) :
    Dissection N where
  target := target
  tile := tile
  covers := covers_of_volume target tile hsub hdisj hvol
  interiors_disjoint := hdisj

end Erdos634.ConvexCover
end PackMod_08_05

section PackMod_08_06
namespace Erdos634.WedgeExtremal

open InnerProductGeometry Complex Real

noncomputable def dir (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem dir_norm (θ : ℝ) : ‖dir θ‖ = 1 := by
  simp [dir, Complex.norm_exp]

theorem dir_ne_zero (θ : ℝ) : dir θ ≠ 0 := by
  intro h; have := dir_norm θ; rw [h] at this; simp at this

theorem inner_dir (θ φ : ℝ) : (inner ℝ (dir θ) (dir φ) : ℝ) = Real.cos (φ - θ) := by
  simp [dir, real_inner_eq_re_inner (𝕜 := ℂ), Complex.exp_mul_I, Real.cos_sub,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem angle_dir (θ φ : ℝ) (h : |φ - θ| ≤ Real.pi) :
    angle (dir θ) (dir φ) = |φ - θ| := by
  have : angle (dir θ) (dir φ) = Real.arccos (Real.cos (φ - θ)) := by
    rw [angle, inner_dir, dir_norm, dir_norm]; norm_num
  rw [this, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

theorem wedge_extremal {α φ ψ : ℝ} (hα : α < Real.pi)
    (hφ : φ ∈ Set.Icc (0:ℝ) α) (hψ : ψ ∈ Set.Icc (0:ℝ) α)
    (hsep : angle (dir φ) (dir ψ) = α) :
    (φ = 0 ∧ ψ = α) ∨ (φ = α ∧ ψ = 0) := by
  obtain ⟨hφ0, hφa⟩ := hφ
  obtain ⟨hψ0, hψa⟩ := hψ
  have hbound : |ψ - φ| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith
  rw [angle_dir φ ψ hbound] at hsep
  rcases abs_cases (ψ - φ) with ⟨he, _⟩ | ⟨he, _⟩
  · left; constructor <;> linarith [hsep ▸ he]
  · right; constructor <;> linarith [hsep ▸ he]

section Plane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]

open Orientation in

theorem wedge_extremal_plane (o : Orientation ℝ V (Fin 2)) {u P Q : V} {α φ ψ : ℝ}
    (hu : u ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hα : α < Real.pi)
    (hφ : (o.oangle u P).toReal = φ) (hψ : (o.oangle u Q).toReal = ψ)
    (hφm : φ ∈ Set.Icc (0:ℝ) α) (hψm : ψ ∈ Set.Icc (0:ℝ) α)
    (hsep : InnerProductGeometry.angle P Q = α) :
    (φ = 0 ∧ ψ = α) ∨ (φ = α ∧ ψ = 0) := by
  obtain ⟨hφ0, hφa⟩ := hφm
  obtain ⟨hψ0, hψa⟩ := hψm
  have hsub : o.oangle P Q = ((ψ - φ : ℝ) : Real.Angle) := by
    rw [← o.oangle_sub_left hu hP hQ, ← hφ, ← hψ, Real.Angle.coe_sub,
      Real.Angle.coe_toReal, Real.Angle.coe_toReal]
  have hrange : (o.oangle P Q).toReal = ψ - φ := by
    rw [hsub, Real.Angle.toReal_coe_eq_self_iff]
    constructor <;> linarith
  have habs : |ψ - φ| = α := by
    rw [← hrange, ← o.angle_eq_abs_oangle_toReal hP hQ, hsep]
  rcases abs_cases (ψ - φ) with ⟨he, _⟩ | ⟨he, _⟩
  · left; constructor <;> linarith [habs ▸ he]
  · right; constructor <;> linarith [habs ▸ he]

end Plane

namespace Dissection

open Erdos634.Geometry

instance : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩

theorem corner_on_wedge_sides (o : Orientation ℝ Plane (Fin 2)) {A P Q u : Plane} {α φ ψ : ℝ}
    (hu : u ≠ 0) (hP : P - A ≠ 0) (hQ : Q - A ≠ 0) (hα : α < Real.pi)
    (hφ : (o.oangle u (P - A)).toReal = φ) (hψ : (o.oangle u (Q - A)).toReal = ψ)
    (hφm : φ ∈ Set.Icc (0:ℝ) α) (hψm : ψ ∈ Set.Icc (0:ℝ) α)
    (hcorner : cornerAngle P A Q = α) :
    (φ = 0 ∧ ψ = α) ∨ (φ = α ∧ ψ = 0) := by
  have hang : InnerProductGeometry.angle (P - A) (Q - A) = α := by
    rw [← hcorner, cornerAngle, EuclideanGeometry.angle]; simp [vsub_eq_sub]
  exact wedge_extremal_plane o hu hP hQ hα hφ hψ hφm hψm hang

end Dissection

end Erdos634.WedgeExtremal
end PackMod_08_06

section PackMod_08_07
namespace Erdos634.DissectionMap

open Erdos634.Geometry

noncomputable def mapTri (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) : Tri where
  pts := e ∘ T.pts
  indep := T.indep.map' e.toAffineMap e.injective

theorem mapTri_carrier (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) :
    (mapTri e T).carrier = e '' T.carrier := by
  simp only [mapTri, Tri.carrier]
  rw [Set.range_comp]
  exact (AffineMap.image_convexHull (𝕜 := ℝ) e.toAffineMap (Set.range T.pts)).symm

noncomputable def mapDissection {N : ℕ} (e : Plane ≃ᵃ[ℝ] Plane) (D : Dissection N) :
    Dissection N where
  target := mapTri e D.target
  tile := fun i => mapTri e (D.tile i)
  covers := by
    simp only [mapTri_carrier]
    rw [← Set.image_iUnion, D.covers]
  interiors_disjoint := by
    intro i j hij
    have h := D.interiors_disjoint hij
    have hcont : Continuous e := AffineEquiv.continuous_of_finiteDimensional e
    have hcont' : Continuous e.symm := AffineEquiv.continuous_of_finiteDimensional e.symm
    let eh : Plane ≃ₜ Plane := ⟨e.toEquiv, hcont, hcont'⟩
    have himg : ∀ S : Set Plane, interior (e '' S) = e '' interior S := by
      intro S
      exact (eh.image_interior S).symm
    simp only [mapTri_carrier, himg]
    exact (Set.disjoint_image_iff e.injective).mpr h

theorem mapDissection_target {N : ℕ} (e : Plane ≃ᵃ[ℝ] Plane) (D : Dissection N) :
    (mapDissection e D).target = mapTri e D.target := rfl

theorem mapDissection_tile {N : ℕ} (e : Plane ≃ᵃ[ℝ] Plane) (D : Dissection N) (i : Fin N) :
    (mapDissection e D).tile i = mapTri e (D.tile i) := rfl

theorem mapTri_interiors_disjoint {T U : Tri} (e : Plane ≃ᵃ[ℝ] Plane)
    (h : Disjoint (interior T.carrier) (interior U.carrier)) :
    Disjoint (interior (mapTri e T).carrier) (interior (mapTri e U).carrier) := by
  have hcont : Continuous e := AffineEquiv.continuous_of_finiteDimensional e
  have hcont' : Continuous e.symm := AffineEquiv.continuous_of_finiteDimensional e.symm
  let eh : Plane ≃ₜ Plane := ⟨e.toEquiv, hcont, hcont'⟩
  have himg : ∀ S : Set Plane, interior (e '' S) = e '' interior S := by
    intro S
    exact (eh.image_interior S).symm
  simp only [mapTri_carrier, himg]
  exact (Set.disjoint_image_iff e.injective).mpr h

theorem mapTri_mapTri_interiors_disjoint {T U : Tri} (e f : Plane ≃ᵃ[ℝ] Plane)
    (h : Disjoint (interior T.carrier) (interior U.carrier)) :
    Disjoint (interior (mapTri f (mapTri e T)).carrier)
      (interior (mapTri f (mapTri e U)).carrier) :=
  mapTri_interiors_disjoint f (mapTri_interiors_disjoint e h)

end Erdos634.DissectionMap
end PackMod_08_07

section PackMod_08_08
namespace Erdos634.Geometry

open Metric

theorem exists_neg_near_of_affine_zero (g : Plane →ᵃ[ℝ] ℝ) (hg : g.linear ≠ 0)
    {x : Plane} (hx : g x = 0) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ball x r, g y < 0 := by
  obtain ⟨v, hv⟩ : ∃ v, g.linear v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hg (LinearMap.ext fun v => by simpa using hcon v)
  
  set w : Plane := if g.linear v < 0 then v else -v with hw
  have hwneg : g.linear w < 0 := by
    rw [hw]
    by_cases h : g.linear v < 0
    · simpa [h] using h
    · have : 0 < g.linear v := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hv)
      simpa [h] using by simpa using this
  have hwne : w ≠ 0 := by
    intro h
    rw [h] at hwneg
    simp at hwneg
  
  set t : ℝ := r / (2 * ‖w‖) with ht
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have htpos : 0 < t := by positivity
  refine ⟨x + t • w, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have : ‖x + t • w - x‖ = t * ‖w‖ := by
      simp [norm_smul, abs_of_pos htpos]
    rw [this, ht]
    rw [div_mul_eq_mul_div, mul_comm]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hnorm, hr]
  · have hval : g (x + t • w) = g x + t * g.linear w := by
      have h := g.map_vadd x (t • w)
      simp only [vadd_eq_add, map_smul, smul_eq_mul] at h
      rw [add_comm x (t • w), h]
      ring
    rw [hval, hx]
    have : t * g.linear w < 0 := mul_neg_of_pos_of_neg htpos hwneg
    linarith

theorem Tri.interior_iff_pos_coord (T : Tri) (x : Plane) :
    x ∈ interior T.carrier ↔ ∀ k, 0 < T.basis.coord k x := by
  constructor
  · intro hx
    have hxc : x ∈ T.carrier := interior_subset hx
    have hnn : ∀ k, 0 ≤ T.basis.coord k x := by
      rw [T.carrier_eq_nonneg_coord] at hxc; exact hxc
    intro k
    rcases lt_or_eq_of_le (hnn k) with h | h
    · exact h
    · 
      exfalso
      obtain ⟨r, hr, hball⟩ := mem_interior_iff_mem_nhds.mp hx |> Metric.mem_nhds_iff.mp
      obtain ⟨y, hy, hyneg⟩ :=
        exists_neg_near_of_affine_zero (T.basis.coord k) (T.coord_linear_ne_zero k) h.symm hr
      have hyc : y ∈ T.carrier := hball hy
      rw [T.carrier_eq_nonneg_coord] at hyc
      exact absurd (hyc k) (not_le.mpr hyneg)
  · intro hpos
    obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
    exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, hsub⟩)

end Erdos634.Geometry
end PackMod_08_08

section PackMod_08_09
namespace Erdos634.MarchStep

theorem polar_extremes {α φ ψ : ℝ}
    (hφ : φ ∈ Set.Icc (0:ℝ) α) (hψ : ψ ∈ Set.Icc (0:ℝ) α) (hsep : |φ - ψ| = α) :
    (φ = 0 ∧ ψ = α) ∨ (φ = α ∧ ψ = 0) := by
  obtain ⟨hφ0, hφa⟩ := hφ
  obtain ⟨hψ0, hψa⟩ := hψ
  rcases abs_cases (φ - ψ) with ⟨he, _⟩ | ⟨he, _⟩
  · right; constructor <;> linarith [hsep ▸ he]
  · left; constructor <;> linarith [hsep ▸ he]

theorem two_placements {b c s t : ℝ} (hbc : b ≠ c)
    (hs : s = b ∨ s = c) (ht : t = b ∨ t = c) (hst : s ≠ t) :
    (s = b ∧ t = c) ∨ (s = c ∧ t = b) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all

theorem lengths_distinct (f : ℕ) : ((f * f : ℝ) - 1) ≠ (f * f : ℝ) := by
  intro h; linarith

theorem march_dies (S : ℕ → Prop) (h0 : S 0) (h1 : S 1)
    (hstep : ∀ n, S n → S (n + 1) → S (n + 2)) : ∀ n, S n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | (k + 2) => exact hstep k (ih k (by omega)) (ih (k + 1) (by omega))

theorem tree_size_bound (T : ℕ → ℤ) (n : ℕ)
    (hb : T (n + 2) ≤ T (n + 1) + T n + 2) :
    T (n + 2) - T (n + 1) - T n ≤ 2 := by omega

theorem overshoot_le_one (L p s : ℕ) (hp : p < L) (hs : s = 1 ∨ s = 2) (hover : L ≤ p + s) :
    p + s ≤ L + 1 := by rcases hs with rfl | rfl <;> omega

theorem terminal_residue_cases (L p s : ℕ) (hp : p < L) (hs : s = 1 ∨ s = 2) (hover : L ≤ p + s) :
    p + s - L = 0 ∨ p + s - L = 1 := by
  have := overshoot_le_one L p s hp hs hover; omega

theorem offset_terminal_dies (f x y z : ℕ) (hf : 2 ≤ f) (L p s : ℕ)
    (hp : p < L) (hs : s = 1 ∨ s = 2) (hover : L ≤ p + s) (hres : p + s - L = 1)
    (hcover : x * f + y * (f ^ 2 - 1) + z * f ^ 2 = p + s - L) : False := by
  rw [hres] at hcover
  exact Erdos634.FanKill.one_is_gap f x y z hf hcover

theorem offset_terminal_witness :
    (4 : ℕ) < 5 ∧ ((2 : ℕ) = 1 ∨ (2 : ℕ) = 2) ∧ (5 : ℕ) ≤ 4 + 2 ∧ (4 + 2 - 5 : ℕ) = 1 := by
  refine ⟨by omega, Or.inr rfl, by omega, by omega⟩

end Erdos634.MarchStep
end PackMod_08_09

section PackMod_08_10
namespace Erdos634.AngleThreshold

open EuclideanGeometry Erdos634.Geometry

theorem cos_of_sides (p q r : Plane) (hp : dist p q ≠ 0) (hr : dist r q ≠ 0) :
    Real.cos (cornerAngle p q r)
      = (dist p q ^ 2 + dist r q ^ 2 - dist p r ^ 2) / (2 * dist p q * dist r q) := by
  have h := EuclideanGeometry.law_cos p q r
  rw [cornerAngle]
  field_simp
  linarith [h]

theorem cos_gamma_closed (p q r : Plane) (f : ℝ) (hf : 1 < f)
    (ha : dist p q = f) (hb : dist r q = f ^ 2 - 1) (hc : dist p r = f ^ 2) :
    Real.cos (cornerAngle p q r) = -1 / (2 * f) := by
  have hf0 : (0:ℝ) < f := lt_trans zero_lt_one hf
  have hb0 : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  rw [cos_of_sides p q r (by rw [ha]; positivity) (by rw [hb]; exact ne_of_gt hb0),
    ha, hb, hc]
  field_simp
  ring

theorem cos_beta_closed (p q r : Plane) (f : ℝ) (hf : 1 < f)
    (ha : dist p q = f) (hc : dist r q = f ^ 2) (hb : dist p r = f ^ 2 - 1) :
    Real.cos (cornerAngle p q r) = (3 * f ^ 2 - 1) / (2 * f ^ 3) := by
  have hf0 : (0:ℝ) < f := lt_trans zero_lt_one hf
  rw [cos_of_sides p q r (by rw [ha]; positivity) (by rw [hc]; positivity), ha, hc, hb]
  field_simp
  ring

theorem cos_alpha_closed (p q r : Plane) (f : ℝ) (hf : 1 < f)
    (hb : dist p q = f ^ 2 - 1) (hc : dist r q = f ^ 2) (ha : dist p r = f) :
    Real.cos (cornerAngle p q r) = (2 * f ^ 2 - 1) / (2 * f ^ 2) := by
  have hf0 : (0:ℝ) < f := lt_trans zero_lt_one hf
  have hb0 : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  rw [cos_of_sides p q r (by rw [hb]; exact ne_of_gt hb0) (by rw [hc]; positivity), hb, hc, ha]
  field_simp
  ring

theorem sides_form_a_triangle (f : ℝ) (hf : 1 < f) :
    f + (f ^ 2 - 1) > f ^ 2 ∧ (f ^ 2 - 1) + f ^ 2 > f ∧ f + f ^ 2 > f ^ 2 - 1 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Erdos634.AngleThreshold
end PackMod_08_10

section PackMod_08_11
namespace Erdos634.FanStep

theorem gamma_never_fits (a b : ℝ) (ha : 0 < a) (k : ℕ) :
    b - (k : ℝ) * a < 2 * a + b := by
  have hk : (0 : ℝ) ≤ (k : ℝ) * a := by positivity
  linarith

theorem through_never_fits (a b p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : p = 3 * a + 2 * b) (k : ℕ) : b - (k : ℝ) * a < p := by
  have hk : (0 : ℝ) ≤ (k : ℝ) * a := by positivity
  rw [hp]; linarith

theorem beta_only_at_start (a b : ℝ) (ha : 0 < a) (k : ℕ)
    (h : b ≤ b - (k : ℝ) * a) : k = 0 := by
  by_contra hk
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  nlinarith

theorem alpha_advances (a b : ℝ) (k : ℕ) :
    b - ((k : ℝ) + 1) * a = (b - (k : ℝ) * a) - a := by ring

theorem stub_is_gap (f x y z : ℕ) (hf : 2 ≤ f)
    (h : x * f + y * (f ^ 2 - 1) + z * f ^ 2 = f ^ 2 - (f ^ 2 - 1)) : False := by
  have h1 : f ^ 2 - (f ^ 2 - 1) = 1 := by
    have h2 : 1 ≤ f ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [h1] at h
  exact FanKill.one_is_gap f x y z hf h

theorem step_exhaustion (a b g p θ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hg : g = 2 * a + b) (hp : p = 3 * a + 2 * b) (k : ℕ) (hk : 1 ≤ k)
    (hfit : θ ≤ b - (k : ℝ) * a)
    (hcase : θ = a ∨ θ = b ∨ θ = g ∨ θ = p) : θ = a := by
  rcases hcase with h | h | h | h
  · exact h
  · exfalso
    have := beta_only_at_start a b ha k (h ▸ hfit)
    omega
  · exfalso
    have := gamma_never_fits a b ha k
    rw [h, hg] at hfit
    linarith
  · exfalso
    have := through_never_fits a b p ha hb hp k
    rw [h] at hfit
    linarith

end Erdos634.FanStep
end PackMod_08_11

