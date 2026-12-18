import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner001
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Bound
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

section

namespace Singmaster

open scoped Real
open Filter Finset

theorem norm_sum_Icc_le_of_bad {ι : Type*} (h : ℤ → ℂ) (hh : ∀ n, ‖h n‖ ≤ 1)
    (B : ι → ℤ → Prop) (D : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hD : ∀ i x y, B i x → B i y → y ≤ x + D) :
    ∀ (n : ℕ) (s : Finset ι) (p q : ℤ), s.card = n →
      (∀ p' q', p ≤ p' → q' ≤ q → (∀ m ∈ Icc p' q', ∀ i ∈ s, ¬ B i m) →
        ‖∑ m ∈ Icc p' q', h m‖ ≤ β) →
      ‖∑ m ∈ Icc p q, h m‖ ≤ n * (D + 1) + (n + 1) * β := by
  classical
  intro n
  induction n with
  | zero =>
    intro s p q hs hgood
    have hs0 : s = ∅ := Finset.card_eq_zero.1 hs
    subst hs0
    simpa using hgood p q le_rfl le_rfl (by simp)
  | succ n ih =>
    intro s p q hs hgood
    by_cases hbad : ∃ m ∈ Icc p q, ∃ i ∈ s, B i m
    · set T := (Icc p q).filter (fun m => ∃ i ∈ s, B i m) with hT
      have hTne : T.Nonempty := by
        obtain ⟨m, hm, hmi⟩ := hbad
        exact ⟨m, Finset.mem_filter.2 ⟨hm, hmi⟩⟩
      set n0 := T.min' hTne with hn0
      have hn0T : n0 ∈ T := Finset.min'_mem T hTne
      obtain ⟨hn0I, i0, hi0s, hBi0⟩ := Finset.mem_filter.1 hn0T
      have hn0I' := Finset.mem_Icc.1 hn0I
      have hmin : ∀ m ∈ Icc p q, m < n0 → ∀ i ∈ s, ¬ B i m := by
        intro m hm hlt i hi hB
        have : m ∈ T := Finset.mem_filter.2 ⟨hm, i, hi, hB⟩
        exact absurd (Finset.min'_le T m this) (not_le.2 hlt)

      have hsplit : ∑ m ∈ Icc p q, h m =
          ∑ m ∈ Icc p (n0 - 1), h m +
            ∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m +
              ∑ m ∈ Icc (n0 + D + 1) q, h m := by
        have e1 : (Icc p q).filter (fun m => m < n0) = Icc p (n0 - 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have e2 : (Icc p q).filter (fun m => ¬ m < n0) =
            (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D) ∪ Icc (n0 + D + 1) q := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
        have e3 : Disjoint ((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D))
            (Icc (n0 + D + 1) q) := by
          rw [Finset.disjoint_left]
          intro m hm hm'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm hm'
          omega
        rw [← Finset.sum_filter_add_sum_filter_not (Icc p q) (fun m => m < n0), e1, e2,
          Finset.sum_union e3]
        ring
      have hA : ‖∑ m ∈ Icc p (n0 - 1), h m‖ ≤ β :=
        hgood p (n0 - 1) le_rfl (by omega) (fun m hm i hi => hmin m
          (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hm).1, by have := (Finset.mem_Icc.1 hm).2; omega⟩)
          (by have := (Finset.mem_Icc.1 hm).2; omega) i hi)
      have hBm : ‖∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m‖ ≤ D + 1 := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 1 (fun m _ => hh m)).trans ?_
        have hsub : (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D) ⊆ Icc n0 (n0 + D) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact hm.2
        have := Finset.card_le_card hsub
        rw [Int.card_Icc] at this
        have h2 : ((n0 + D + 1 - n0).toNat : ℝ) = D + 1 := by
          have : (n0 + D + 1 - n0).toNat = D + 1 := by omega
          rw [this]; push_cast; ring
        calc ((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D)).card • (1 : ℝ)
            = (((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D)).card : ℝ) := by simp
          _ ≤ ((n0 + D + 1 - n0).toNat : ℝ) := by exact_mod_cast this
          _ = D + 1 := h2
      have hC : ‖∑ m ∈ Icc (n0 + D + 1) q, h m‖ ≤ n * (D + 1) + (n + 1) * β := by
        refine ih (s.erase i0) (n0 + D + 1) q (by rw [Finset.card_erase_of_mem hi0s, hs]; rfl) ?_
        intro p' q' hp' hq' hfree
        refine hgood p' q' (by omega) hq' ?_
        intro m hm i hi
        by_cases hii : i = i0
        · subst hii
          intro hB
          have := hD i n0 m hBi0 hB
          have := (Finset.mem_Icc.1 hm).1
          omega
        · exact hfree m hm i (Finset.mem_erase.2 ⟨hii, hi⟩)
      rw [hsplit]
      calc _ ≤ ‖∑ m ∈ Icc p (n0 - 1), h m‖ +
              ‖∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m‖ +
                ‖∑ m ∈ Icc (n0 + D + 1) q, h m‖ := norm_add₃_le
        _ ≤ β + (D + 1) + (n * (D + 1) + (n + 1) * β) := by gcongr
        _ = _ := by push_cast; ring
    · push Not at hbad
      have := hgood p q le_rfl le_rfl (fun m hm i hi => hbad m hm i hi)
      refine this.trans ?_
      have : (0 : ℝ) ≤ (n + 1 : ℕ) * (D + 1) := by positivity
      push_cast at this ⊢
      nlinarith

noncomputable def phase (N M : ℝ) (j : ℕ) (t : ℝ) : ℝ := N / t + M / t ^ j

theorem phase_eq_zpow (N M : ℝ) (j : ℕ) :
    phase N M j = fun t : ℝ => N * t ^ (-(1 : ℕ) : ℤ) + M * t ^ (-(j : ℤ)) := by
  funext t
  simp [phase, zpow_neg, div_eq_mul_inv]

theorem iteratedDeriv_zpow_neg (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun x : ℝ => x ^ (-(k : ℤ))) t =
      (-1) ^ r * (r.factorial * ((k - 1 + r).choose r : ℝ)) * t ^ (-(k : ℤ) - r) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
  have hprod : ∏ i ∈ Finset.range r, (((-(k : ℤ) : ℤ) : ℝ) - i) =
      (-1) ^ r * ((k.ascFactorial r : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    have h1 : ∏ i ∈ Finset.range r, (-(k : ℝ) - i) =
        ∏ i ∈ Finset.range r, ((-1) * ((k : ℝ) + i)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    rw [h1, Finset.prod_mul_distrib]
    simp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

theorem analyticAt_zpow_neg (k : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun x : ℝ => x ^ (-(k : ℤ))) t :=
  analyticAt_id.zpow ht.ne'

theorem phase_analyticAt (N M : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (phase N M j) t := by
  rw [phase_eq_zpow]
  exact (analyticAt_const.mul (analyticAt_zpow_neg 1 ht)).add
    (analyticAt_const.mul (analyticAt_zpow_neg j ht))

theorem phase_contDiffOn (N M : ℝ) (j : ℕ) {u v : ℝ} (hu : 0 < u) :
    ContDiffOn ℝ ⊤ (phase N M j) (Set.Ioo u v) := by
  have : AnalyticOnNhd ℝ (phase N M j) (Set.Ioo u v) := fun t ht =>
    phase_analyticAt N M j (hu.trans ht.1)
  exact this.contDiffOn isOpen_Ioo.uniqueDiffOn

theorem phase_deriv (N M : ℝ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial =
      |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j| := by
  have hcd1 : ContDiffAt ℝ r (fun x : ℝ => N * x ^ (-(1 : ℕ) : ℤ)) t :=
    (analyticAt_const.mul (analyticAt_zpow_neg 1 ht)).contDiffAt
  have hcd2 : ContDiffAt ℝ r (fun x : ℝ => M * x ^ (-(j : ℤ))) t :=
    (analyticAt_const.mul (analyticAt_zpow_neg j ht)).contDiffAt
  rw [phase_eq_zpow, iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_zpow_neg 1 le_rfl,
    iteratedDeriv_zpow_neg j hj]
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have e1 : t ^ (-((1 : ℕ) : ℤ) - r) = ((t ^ r)⁻¹) * t⁻¹ := by
    rw [show -((1 : ℕ) : ℤ) - r = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_succ]
    field_simp
  have e2 : t ^ (-(j : ℤ) - r) = ((t ^ r)⁻¹) * (t ^ j)⁻¹ := by
    rw [show -(j : ℤ) - r = -((r + j : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_add]
    field_simp
  have hc : (j - 1 + r) = r + j - 1 := by omega
  rw [e1, e2, hc]
  have hinner : N * ((-1) ^ r * (r.factorial * (((1 - 1 + r).choose r : ℕ) : ℝ)) *
        ((t ^ r)⁻¹ * t⁻¹)) +
      M * ((-1) ^ r * (r.factorial * (((r + j - 1).choose r : ℕ) : ℝ)) *
        ((t ^ r)⁻¹ * (t ^ j)⁻¹)) =
      ((-1) ^ r * r.factorial * (t ^ r)⁻¹) *
        (N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j) := by
    simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, Nat.cast_one]
    field_simp
  rw [hinner, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hr, abs_inv, abs_pow, abs_of_pos ht]
  have htr : (0 : ℝ) < t ^ r := pow_pos ht r
  field_simp

theorem pow_succ_sub_pow_succ_ge (p : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (p + 1) * x ^ p * (y - x) ≤ y ^ (p + 1) - x ^ (p + 1) := by
  have hs : -2 ≤ (y - x) / x := by
    have : 0 ≤ (y - x) / x := div_nonneg (by linarith) hx.le
    linarith
  have h := one_add_mul_le_pow hs (p + 1)
  have hy : y = x * (1 + (y - x) / x) := by field_simp; ring
  have h2 : y ^ (p + 1) = x ^ (p + 1) * (1 + (y - x) / x) ^ (p + 1) := by
    conv_lhs => rw [hy]
    rw [mul_pow]
  have hx1 : 0 < x ^ (p + 1) := pow_pos hx _
  have h3 : x ^ (p + 1) * (1 + ((p + 1 : ℕ) : ℝ) * ((y - x) / x)) ≤ y ^ (p + 1) := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h hx1.le
  have h4 : x ^ (p + 1) * (1 + ((p + 1 : ℕ) : ℝ) * ((y - x) / x)) =
      x ^ (p + 1) + (p + 1) * x ^ p * (y - x) := by
    push_cast; field_simp; ring
  linarith

theorem inv_pow_sub_inv_pow_ge (p : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ^ (p + 2) ≤ 1 / x ^ (p + 1) - 1 / y ^ (p + 1) := by
  have hy : 0 < y := hx.trans_le hxy
  have h1 := pow_succ_sub_pow_succ_ge p hx hxy
  have hxp : 0 < x ^ p := pow_pos hx p
  have hyp : 0 < y ^ (p + 1) := pow_pos hy _
  have e : 1 / x ^ (p + 1) - 1 / y ^ (p + 1) =
      (y ^ (p + 1) - x ^ (p + 1)) / (x ^ (p + 1) * y ^ (p + 1)) := by
    field_simp
  rw [e, div_le_div_iff₀ (pow_pos hy _) (by positivity)]
  have hyx : 0 ≤ y - x := by linarith
  have h2 : x ^ p * (y - x) ≤ (p + 1) * x ^ p * (y - x) := by
    have : (1 : ℝ) ≤ p + 1 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith [mul_nonneg hxp.le hyx]
  calc (y - x) * (x ^ (p + 1) * y ^ (p + 1)) = (x ^ p * (y - x)) * (x * y ^ (p + 1)) := by ring
    _ ≤ (x ^ p * (y - x)) * (y * y ^ (p + 1)) := by
        gcongr
    _ = (x ^ p * (y - x)) * y ^ (p + 2) := by ring
    _ ≤ ((p + 1) * x ^ p * (y - x)) * y ^ (p + 2) := by gcongr
    _ ≤ (y ^ (p + 1) - x ^ (p + 1)) * y ^ (p + 2) := by gcongr

theorem phase_upper {N M c X t : ℝ} {j : ℕ} (hc : 1 ≤ c) (hX : 0 < X) (hXt : X ≤ t) :
    |N / t + c * M / t ^ j| ≤ c * (|N| / X + |M| / X ^ j) := by
  have ht : 0 < t := hX.trans_le hXt
  have h1 : |N / t| ≤ |N| / X := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hX hXt
  have hpow : X ^ j ≤ t ^ j := pow_le_pow_left₀ hX.le hXt j
  have h2 : |c * M / t ^ j| ≤ c * (|M| / X ^ j) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c), abs_of_pos (pow_pos ht j),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hX j)
      hpow) (by linarith)
  have h3 : |N| / X ≤ c * (|N| / X) :=
    le_mul_of_one_le_left (div_nonneg (abs_nonneg _) hX.le) hc
  calc |N / t + c * M / t ^ j| ≤ |N / t| + |c * M / t ^ j| := abs_add_le _ _
    _ ≤ c * (|N| / X) + c * (|M| / X ^ j) := by linarith
    _ = _ := by ring

theorem phase_lower_caseA {N m X t F : ℝ} {j : ℕ} (hX : 0 < X) (hXt : X ≤ t) (ht2 : t ≤ 2 * X)
    (hA : 4 * (|m| / X ^ j) ≤ |N| / X) (hF : F ≤ |N| / X + |m| / X ^ j) :
    F / 5 ≤ |N / t + m / t ^ j| := by
  have ht : 0 < t := hX.trans_le hXt
  have hpow : X ^ j ≤ t ^ j := pow_le_pow_left₀ hX.le hXt j
  have h1 : |N| / (2 * X) ≤ |N / t| := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht ht2
  have h2 : |m / t ^ j| ≤ |m| / X ^ j := by
    rw [abs_div, abs_of_pos (pow_pos ht j)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hX j) hpow
  have h3 : |N / t| - |m / t ^ j| ≤ |N / t + m / t ^ j| := by
    have := abs_sub_abs_le_abs_sub (N / t) (-(m / t ^ j))
    rw [abs_neg, sub_neg_eq_add] at this
    exact this
  have e : |N| / (2 * X) = (|N| / X) / 2 := by field_simp
  linarith

theorem phase_diam_caseB {N m X F γ α : ℝ} {j : ℕ} (hj : 2 ≤ j) (hX : 0 < X) (hα : 0 < α)
    (hγ : γ ≤ F / α) (hB : |N| / X < 4 * (|m| / X ^ j)) (hF : F ≤ |N| / X + |m| / X ^ j)
    {t₁ t₂ : ℝ} (h1 : X ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 2 * X) (htj : t₂ ^ j ≤ 2 * X ^ j)
    (hu₁ : |N / t₁ + m / t₁ ^ j| < γ) (hu₂ : |N / t₂ + m / t₂ ^ j| < γ) :
    t₂ - t₁ ≤ 40 * X / α := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 2 := ⟨j - 2, by omega⟩
  have ht₁ : 0 < t₁ := hX.trans_le h1
  have ht₂ : 0 < t₂ := ht₁.trans_le h12
  have hγ0 : 0 < γ := lt_of_le_of_lt (abs_nonneg _) hu₁
  have hFα : 0 < F / α := lt_of_lt_of_le hγ0 hγ
  have hF0 : 0 < F := by
    by_contra h
    exact absurd hFα (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hα.le))
  have hP : F < 5 * (|m| / X ^ (p + 2)) := by linarith
  have hXq : 0 < X ^ (p + 2) := pow_pos hX _
  have key : ∀ t : ℝ, 0 < t → N + m / t ^ (p + 1) = t * (N / t + m / t ^ (p + 2)) := by
    intro t ht
    field_simp
    ring
  have hb₁ : |N + m / t₁ ^ (p + 1)| < 2 * X * γ := by
    rw [key t₁ ht₁, abs_mul, abs_of_pos ht₁]
    calc t₁ * |N / t₁ + m / t₁ ^ (p + 2)| < t₁ * γ := mul_lt_mul_of_pos_left hu₁ ht₁
      _ ≤ 2 * X * γ := mul_le_mul_of_nonneg_right (by linarith) hγ0.le
  have hb₂ : |N + m / t₂ ^ (p + 1)| < 2 * X * γ := by
    rw [key t₂ ht₂, abs_mul, abs_of_pos ht₂]
    calc t₂ * |N / t₂ + m / t₂ ^ (p + 2)| < t₂ * γ := mul_lt_mul_of_pos_left hu₂ ht₂
      _ ≤ 2 * X * γ := mul_le_mul_of_nonneg_right h2 hγ0.le
  have hinv := inv_pow_sub_inv_pow_ge p (hX.trans_le h1) h12
  have hd0 : 0 ≤ t₂ - t₁ := by linarith
  have hnn : 0 ≤ 1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1) :=
    le_trans (div_nonneg hd0 (pow_pos ht₂ _).le) hinv
  have hdiff : |m| * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1)) < 4 * X * γ := by
    have e : m * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1)) =
        (N + m / t₁ ^ (p + 1)) - (N + m / t₂ ^ (p + 1)) := by ring
    have : |m * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1))| < 4 * X * γ := by
      rw [e]
      calc _ ≤ |N + m / t₁ ^ (p + 1)| + |N + m / t₂ ^ (p + 1)| := abs_sub _ _
        _ < 2 * X * γ + 2 * X * γ := add_lt_add hb₁ hb₂
        _ = 4 * X * γ := by ring
    rwa [abs_mul, abs_of_nonneg hnn] at this
  have hlow : (t₂ - t₁) / (2 * X ^ (p + 2)) ≤ (t₂ - t₁) / t₂ ^ (p + 2) := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos ht₂ _)]
    exact mul_le_mul_of_nonneg_left htj hd0
  have hm1 : |m| * ((t₂ - t₁) / (2 * X ^ (p + 2))) < 4 * X * γ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hlow.trans hinv) (abs_nonneg m)) hdiff
  have hm2 : |m| * ((t₂ - t₁) / (2 * X ^ (p + 2))) = (|m| / X ^ (p + 2)) * (t₂ - t₁) / 2 := by
    field_simp
  have hm3 : F * (t₂ - t₁) / 10 ≤ (|m| / X ^ (p + 2)) * (t₂ - t₁) / 2 := by
    have := mul_le_mul_of_nonneg_right hP.le hd0
    nlinarith
  have hm4 : F * (t₂ - t₁) / 10 < 4 * X * (F / α) := by
    calc _ < 4 * X * γ := by linarith
      _ ≤ 4 * X * (F / α) := mul_le_mul_of_nonneg_left hγ (by linarith)
  rw [le_div_iff₀ hα]
  have hm5 : F * (t₂ - t₁) / 10 * α < 4 * X * F := by
    have e : 4 * X * (F / α) = 4 * X * F / α := by ring
    rw [e, lt_div_iff₀ hα] at hm4
    exact hm4
  by_contra hcon
  have : F * (40 * X) < F * ((t₂ - t₁) * α) := mul_lt_mul_of_pos_left (not_le.1 hcon) hF0
  nlinarith

theorem phase_bad_diam {N M c X α : ℝ} {j e : ℕ} (hj : 2 ≤ j) (he : 1 ≤ e) (hc : 1 ≤ c)
    (hX : 0 < X) (hα : 5 ≤ α) {t₁ t₂ : ℝ} (h1 : X ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 2 * X)
    (htj : t₂ ^ j ≤ 2 * X ^ j)
    (hu₁ : |N / t₁ + c * M / t₁ ^ j| < (α ^ e)⁻¹ * (|N| / X + |M| / X ^ j))
    (hu₂ : |N / t₂ + c * M / t₂ ^ j| < (α ^ e)⁻¹ * (|N| / X + |M| / X ^ j)) :
    t₂ - t₁ ≤ 40 * X / α := by
  set F := |N| / X + |M| / X ^ j with hFdef
  have hα0 : 0 < α := by linarith
  have hF0 : 0 ≤ F := by positivity
  have hαe : α ≤ α ^ e := by
    calc α = α ^ 1 := (pow_one α).symm
      _ ≤ α ^ e := pow_le_pow_right₀ (by linarith) he
  have hγ : (α ^ e)⁻¹ * F ≤ F / α := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hF0 hα0 hαe
  have hMm : |M| ≤ |c * M| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  have hFm : F ≤ |N| / X + |c * M| / X ^ j := by
    have : |M| / X ^ j ≤ |c * M| / X ^ j := by gcongr
    linarith
  by_cases hA : 4 * (|c * M| / X ^ j) ≤ |N| / X
  · exfalso
    have hl := phase_lower_caseA (t := t₁) hX h1 (by linarith) hA hFm
    have : (α ^ e)⁻¹ * F ≤ F / 5 := by
      refine hγ.trans ?_
      exact div_le_div_of_nonneg_left hF0 (by norm_num) hα
    have h' : F / 5 ≤ |N / t₁ + c * M / t₁ ^ j| := hl
    linarith
  · push Not at hA
    exact phase_diam_caseB hj hX hα0 hγ hA hFm h1 h12 h2 htj hu₁ hu₂

theorem choose_cast_ge_one {j : ℕ} (hj : 1 ≤ j) (r : ℕ) : (1 : ℝ) ≤ ((r + j - 1).choose r : ℝ) :=
  Nat.one_le_cast.2 (Nat.choose_pos (by omega))

theorem sum_phase_le_of_pieces {N M X a b α β : ℝ} {j R : ℕ} (hj : 2 ≤ j) (hX : 0 < X)
    (hα : 5 ≤ α) (hβ : 0 ≤ β) (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hpiece : ∀ p' q' : ℤ, a ≤ p' → (q' : ℝ) ≤ b → p' ≤ q' →
      (∀ t ∈ Set.Icc (p' : ℝ) q', ∀ r ∈ Finset.Icc 1 R,
        (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
          |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j|) →
      ‖∑ n ∈ Finset.Icc p' q', eC (phase N M j n)‖ ≤ β) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      R * (⌈40 * X / α + 2⌉₊ + 1) + (R + 1) * β := by
  classical
  set B : ℕ → ℤ → Prop := fun r m => r ∈ Finset.Icc 1 R ∧ ∃ t ∈ Set.Icc a b, |t - m| < 1 ∧
    |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j| <
      (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) with hB
  have hD : ∀ (r : ℕ) (x y : ℤ), B r x → B r y →
      y ≤ x + (⌈40 * X / α + 2⌉₊ : ℕ) := by
    rintro r x y ⟨hr, t₁, ht₁, hx1, hu₁⟩ ⟨-, t₂, ht₂, hy1, hu₂⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have he : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hc := choose_cast_ge_one (by omega : 1 ≤ j) r
    have hα0 : 0 < α := by linarith
    have hd : |t₂ - t₁| ≤ 40 * X / α := by
      rcases le_total t₁ t₂ with h | h
      · rw [abs_of_nonneg (by linarith)]
        obtain ⟨a1, -, -⟩ := htX t₁ ht₁
        obtain ⟨-, b2, c2⟩ := htX t₂ ht₂
        exact phase_bad_diam hj he hc hX hα a1 h b2 c2 hu₁ hu₂
      · rw [abs_of_nonpos (by linarith)]
        obtain ⟨a1, -, -⟩ := htX t₂ ht₂
        obtain ⟨-, b2, c2⟩ := htX t₁ ht₁
        have := phase_bad_diam hj he hc hX hα a1 h b2 c2 hu₂ hu₁
        linarith
    have hceil : 40 * X / α + 2 ≤ ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h1 := abs_lt.1 hx1
    have h2 := abs_lt.1 hy1
    have h3 := abs_le.1 hd
    have : ((y : ℝ)) < x + ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 := by linarith
    have : y < x + (⌈40 * X / α + 2⌉₊ : ℕ) + 1 := by exact_mod_cast this
    omega
  have hgood : ∀ p' q' : ℤ, ⌈a⌉ ≤ p' → q' ≤ ⌊b⌋ →
      (∀ m ∈ Finset.Icc p' q', ∀ r ∈ Finset.Icc 1 R, ¬ B r m) →
      ‖∑ m ∈ Finset.Icc p' q', eC (phase N M j m)‖ ≤ β := by
    intro p' q' hp hq hfree
    by_cases hpq : p' ≤ q'
    · refine hpiece p' q' ((Int.le_ceil a).trans (by exact_mod_cast hp))
        ((by exact_mod_cast hq : (q' : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)) hpq ?_
      intro t ht r hr
      by_contra hlt
      push Not at hlt
      have hm : ⌊t⌋ ∈ Finset.Icc p' q' := by
        refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ht.1, ?_⟩
        exact (Int.floor_mono ht.2).trans_eq (Int.floor_intCast q')
      refine hfree ⌊t⌋ hm r hr ⟨hr, t, ?_, ?_, hlt⟩
      · refine ⟨ht.1.trans' ?_, ht.2.trans ?_⟩
        · exact (Int.le_ceil a).trans (by exact_mod_cast hp)
        · exact (by exact_mod_cast hq : (q' : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)
      · rw [abs_lt]
        constructor
        · linarith [Int.floor_le t]
        · linarith [Int.lt_floor_add_one t]
    · push Not at hpq
      rw [Finset.Icc_eq_empty_of_lt hpq]
      simpa using hβ
  have key := norm_sum_Icc_le_of_bad (fun n : ℤ => eC (phase N M j n)) (fun n => (norm_eC _).le)
    (fun (r : ℕ) (m : ℤ) => B r m) ⌈40 * X / α + 2⌉₊ β hβ hD
    R (Finset.Icc 1 R) ⌈a⌉ ⌊b⌋ (by simp) hgood
  exact key

theorem choose_cast_le {j r : ℕ} {L α : ℝ} (hL : 1 ≤ L) (hαL : L ≤ α)
    (hrj : ((r + j - 1 : ℕ) : ℝ) ≤ L) :
    ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
  have h1 : ((r + j - 1).choose r : ℝ) ≤ ((r + j - 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow (r + j - 1) r
  have h2 : ((r + j - 1 : ℕ) : ℝ) ^ r ≤ α ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hrj.trans hαL) r
  have h3 : α ^ r ≤ α ^ (r ^ 3) :=
    pow_le_pow_right₀ (hL.trans hαL) (Nat.le_self_pow (by norm_num) r)
  exact h1.trans (h2.trans h3)

theorem rpow_cube_eq {α : ℝ} (hα : 0 ≤ α) (r : ℕ) :
    α ^ ((r : ℝ) ^ 3) = α ^ (r ^ 3) ∧ α ^ (-((r : ℝ) ^ 3)) = (α ^ (r ^ 3))⁻¹ := by
  have h : ((r : ℝ) ^ 3) = ((r ^ 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_neg hα, Real.rpow_natCast]
  exact ⟨rfl, rfl⟩

theorem phase_cond_nat {N M X α t : ℝ} {j r : ℕ} (hj : 2 ≤ j) (hX : 0 < X)
    (hXt : X ≤ t) (hcr : ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3))
    (hlow : (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
      |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j|) :
    (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
        t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial ∧
      t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial ≤
        α ^ (r ^ 3) * (|N| / X + |M| / X ^ j) := by
  rw [phase_deriv N M (by omega : 1 ≤ j) r (hX.trans_le hXt)]
  refine ⟨hlow, ?_⟩
  refine (phase_upper (choose_cast_ge_one (by omega : 1 ≤ j) r) hX hXt).trans ?_
  exact mul_le_mul_of_nonneg_right hcr (by positivity)

theorem htX_of {X a b Lp : ℝ} {j : ℕ} (hX : 2 ≤ X) (hLp : 1 ≤ Lp) (haX : X ≤ a)
    (hb : b ≤ X + X / Lp) (hjη : (j : ℝ) / Lp ≤ 1 / 2) :
    ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j := by
  intro t ht
  have hX0 : 0 < X := by linarith
  have hη : X / Lp ≤ X := div_le_self hX0.le hLp
  have hη' : 1 / Lp ≤ 1 := by rw [div_le_one (by linarith)]; exact hLp
  refine ⟨haX.trans ht.1, by linarith [ht.2], ?_⟩
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h1 : t ≤ X * (1 + 1 / Lp) := by
    have : X * (1 + 1 / Lp) = X + X / Lp := by ring
    linarith [ht.2]
  have h2 : 1 + 1 / Lp ≤ Real.exp (1 / Lp) := by linarith [Real.add_one_le_exp (1 / Lp)]
  have h3 : t ^ j ≤ (X * Real.exp (1 / Lp)) ^ j :=
    pow_le_pow_left₀ ht0 (h1.trans (mul_le_mul_of_nonneg_left h2 hX0.le)) j
  have h4 : (X * Real.exp (1 / Lp)) ^ j = X ^ j * Real.exp (j / Lp) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have h5 : Real.exp (j / Lp) ≤ 2 := by
    have h6 : Real.exp (j / Lp) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hjη
    have h7 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h8 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  calc t ^ j ≤ X ^ j * Real.exp (j / Lp) := h4 ▸ h3
    _ ≤ X ^ j * 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 * X ^ j := by ring

theorem sum_phase_le_vdc {c₀ C₀ : ℝ} (hC₀ : 0 < C₀)
    (hvdc : ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C₀ * α ^ C₀ * X * F ^ (-c₀))
    {N M X a b α : ℝ} {j : ℕ} (hj : 2 ≤ j) (hX : 2 ≤ X) (hα : 5 ≤ α) (haX : X ≤ a) (hab : a ≤ b)
    (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hF1 : 1 ≤ |N| / X + |M| / X ^ j) (hF4 : |N| / X + |M| / X ^ j ≤ X ^ 4)
    (hcr : ∀ r ∈ Finset.Icc 1 5, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3)) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      (5 : ℕ) * (⌈40 * X / α + 2⌉₊ + 1) +
        ((5 : ℕ) + 1) * (C₀ * (α ^ 125) ^ C₀ * X * (|N| / X + |M| / X ^ j) ^ (-c₀)) := by
  set F := |N| / X + |M| / X ^ j with hF
  have hX0 : 0 < X := by linarith
  have hα1 : 1 ≤ α := by linarith
  refine sum_phase_le_of_pieces hj hX0 hα ?_ htX ?_
  · have : 0 < F := by linarith
    positivity
  intro p' q' hp hq hpq hlow
  have hXp : X ≤ p' := haX.trans hp
  have hq2 : (q' : ℝ) ≤ 2 * X := hq.trans (htX b ⟨hab, le_rfl⟩).2.1
  have hu : (0 : ℝ) < p' - 1 := by linarith
  have hcd : ContDiffOn ℝ 5 (phase N M j) (Set.Ioo ((p' : ℝ) - 1) (q' + 1)) :=
    (phase_contDiffOn N M j hu).of_le le_top
  have hpq' : (p' : ℝ) ≤ q' := by exact_mod_cast hpq
  have := hvdc X (α ^ 125) F p' q' (phase N M j) hX (one_le_pow₀ hα1) hF1 hF4 hXp hpq' hq2 hcd ?_
  · simpa using this
  intro r hr t ht
  have hr' := Finset.mem_Icc.1 hr
  obtain ⟨h1, h2⟩ := phase_cond_nat hj hX0 (hXp.trans ht.1) (hcr r hr)
    (hlow t ht r hr)
  have hr3 : r ^ 3 ≤ 125 := by
    calc r ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left hr'.2 3
      _ = 125 := by norm_num
  have hle : α ^ (r ^ 3) ≤ α ^ 125 := pow_le_pow_right₀ hα1 hr3
  have hpos : 0 < α ^ (r ^ 3) := by positivity
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (by linarith)) h1,
    h2.trans (mul_le_mul_of_nonneg_right hle (by linarith))⟩

theorem sum_phase_le_hV {c δ C : ℝ} (hC : 0 < C)
    (hVin : ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
      X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
          α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
            t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
      Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
        C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2))
    {N M X a b α : ℝ} {j R : ℕ} (hj : 2 ≤ j) (hX : 2 ≤ X) (hα : 5 ≤ α) (haX : X ≤ a) (hab : a ≤ b)
    (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hF : X ^ 4 ≤ |N| / X + |M| / X ^ j)
    (hR : R = 10 * ⌈Real.log (|N| / X + |M| / X ^ j) / Real.log X⌉₊ + 1)
    (hcr : ∀ r ∈ Finset.Icc 1 R, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3))
    (hδ : Real.log α * Real.log (|N| / X + |M| / X ^ j) ^ 2 / Real.log X ^ 3 < δ) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      R * (⌈40 * X / α + 2⌉₊ + 1) + (R + 1) *
        (C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log (|N| / X + |M| / X ^ j) ^ 2)) := by
  set F := |N| / X + |M| / X ^ j with hFdef
  have hX0 : 0 < X := by linarith
  have hα1 : 1 ≤ α := by linarith
  refine sum_phase_le_of_pieces hj hX0 hα (by positivity) htX ?_
  intro p' q' hp hq hpq hlow
  have hXp : X ≤ p' := haX.trans hp
  have hq2 : (q' : ℝ) ≤ 2 * X := hq.trans (htX b ⟨hab, le_rfl⟩).2.1
  have hu : (0 : ℝ) < p' - 1 := by linarith
  have hcd : ContDiffOn ℝ ⊤ (phase N M j) (Set.Ioo ((p' : ℝ) - 1) (q' + 1)) :=
    phase_contDiffOn N M j hu
  have hpq' : (p' : ℝ) ≤ q' := by exact_mod_cast hpq
  have hX1 : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ (by linarith)
  have hlogF : 0 ≤ Real.log F := Real.log_nonneg (hX1.trans hF)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ Real.log F / Real.log X := div_nonneg hlogF hlogX
  have := hVin X F α p' q' (phase N M j) hX hF hα1 hXp hpq' hq2 hcd ?_ hδ
  · simpa [eC] using this
  intro r hr1 hr t ht
  have hrR : r ∈ Finset.Icc 1 R := by
    refine Finset.mem_Icc.2 ⟨hr1, ?_⟩
    have h1 : ((⌈Real.log F / Real.log X⌉₊ : ℕ) : ℝ) = ((⌈Real.log F / Real.log X⌉ : ℤ) : ℝ) :=
      natCast_ceil_eq_intCast_ceil hx0
    have h2 : (r : ℝ) ≤ R := by
      rw [hR]
      push_cast
      linarith
    exact_mod_cast h2
  obtain ⟨h1, h2⟩ := phase_cond_nat hj hX0 (hXp.trans ht.1) (hcr r hrR) (hlow t ht r hrR)
  obtain ⟨e1, e2⟩ := rpow_cube_eq (by linarith : 0 ≤ α) r
  rw [e1, e2]
  exact ⟨h1, h2⟩

theorem norm_sum_eC_le_length (g : ℤ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (g n)‖ ≤ b - a + 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have h1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have h2 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  rcases le_or_gt (⌈a⌉) (⌊b⌋ + 1) with h | h
  · have : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h3 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast this
    rw [h3]
    push_cast
    linarith
  · have : (⌊b⌋ + 1 - ⌈a⌉).toNat = 0 := by omega
    rw [this]
    simp only [Nat.cast_zero]
    linarith

theorem rpow_neg_le_two_mul {F c : ℝ} (hF : 1 ≤ F) (hc : 0 < c) (hc1 : c ≤ 1) :
    F ^ (-c) ≤ 2 * (1 + F) ^ (-c) := by
  have hF0 : 0 < F := by linarith
  have h1 : (1 + F) ^ c ≤ 2 * F ^ c := by
    calc (1 + F) ^ c ≤ (2 * F) ^ c :=
          Real.rpow_le_rpow (by linarith) (by linarith) hc.le
      _ = 2 ^ c * F ^ c := Real.mul_rpow (by norm_num) hF0.le
      _ ≤ 2 * F ^ c := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hF0.le _)
          calc (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
            _ = 2 := Real.rpow_one 2
  rw [Real.rpow_neg hF0.le, Real.rpow_neg (by linarith)]
  have hp : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) c
  have hq : 0 < F ^ c := Real.rpow_pos_of_pos hF0 c
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hq hp]
  linarith

theorem main_large {c₀ C₀ cV δ CV : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hCV : 0 < CV)
    (hcV : 0 < cV)
    (hvdc : ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C₀ * α ^ C₀ * X * F ^ (-c₀))
    (hVin : ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
      X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
          α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
            t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
      Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
        CV * α * X * Real.exp (-cV * Real.log X ^ 3 / Real.log F ^ 2))
    {ε A K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 1 ≤ A) (hK : 1 ≤ K)
    {X N M a b : ℝ} {j : ℕ} (hX : 2 ≤ X) (hj2 : 2 ≤ j)
    (hjK : (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ))
    (hN : |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)))
    (hM : |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)))
    (haX : X ≤ a) (hab : a ≤ b) (hbX : b ≤ X + X / Real.log X ^ (100 : ℝ))
    (hL2 : 2 ≤ Real.log X)
    (hjL : 21 * K * Real.log X ^ (1 / 2 : ℝ) + 11 ≤ Real.log X)
    (hXL : 20 * (Real.log X * Real.log X ^ A) ≤ X)
    (hexp : 2 * CV * (Real.log X * (Real.log X ^ A) ^ 9) ≤
      Real.exp (cV / (4 * K ^ 2) * Real.log X ^ (2 * ε)))
    (hδL : 32 * A * K ^ 2 * Real.log (Real.log X) < δ * Real.log X ^ (2 * ε)) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
      (220 + 12 * C₀) * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
        Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A) := by
  set L := Real.log X with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0.le _
  set P := L ^ A with hP
  have hP1 : L ≤ P := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ A := Real.rpow_le_rpow_of_exponent_le hL1 hA
  have hP2 : 2 ≤ P := hL2.trans hP1
  have hP0 : 0 < P := by linarith
  set α := P ^ 8 with hα
  have hα5 : 5 ≤ α := by
    have : (2 : ℝ) ^ 8 ≤ P ^ 8 := pow_le_pow_left₀ (by norm_num) hP2 8
    norm_num at this
    linarith
  have hPα : P ≤ α := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLα : L ≤ α := hP1.trans hPα
  have hLPα : L * P ≤ α := by
    calc L * P ≤ P * P := by gcongr
      _ = P ^ 2 := (sq P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hα0 : 0 < α := by linarith
  set c := min c₀ 1 with hc
  have hc0 : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  have hLB : L ^ (1000 * C₀ * A) = P ^ (1000 * C₀) := by
    rw [mul_comm (1000 * C₀) A, Real.rpow_mul hL0.le]
  rw [hLB]
  have hPB : 1 ≤ P ^ (1000 * C₀) := Real.one_le_rpow (by linarith) (by positivity)
  have hjs : (j : ℝ) ≤ K * s := hjK
  have hKs : 0 ≤ K * s := by positivity
  have hjL' : (j : ℝ) ≤ L / 21 := by linarith
  have htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j := by
    have hLp : 1 ≤ L ^ (100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    refine htX_of hX hLp haX hbX ?_
    have h1 : L ≤ L ^ (100 : ℝ) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : (j : ℝ) / L ^ (100 : ℝ) ≤ (j : ℝ) / L :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg j) hL0 h1
    have h3 : (j : ℝ) / L ≤ 1 / 21 := by
      rw [div_le_iff₀ hL0]; linarith
    linarith
  set F := |N| / X + |M| / X ^ j with hF
  have hF0 : 0 ≤ F := by positivity
  have hXP : 20 * L ≤ X / P := by
    rw [le_div_iff₀ hP0]; linarith
  have hXP' : 20 ≤ X / P := by linarith
  have hD : ∀ x : ℝ, 0 ≤ x → ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 ≤ 40 * X / α + 4 := by
    intro _ _
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 40 * X / α + 2)
    linarith
  have hXα : X / α ≤ X / P := div_le_div_of_nonneg_left hX0.le hP0 hPα
  by_cases hF1 : F < 1
  ·
    have h1 := norm_sum_eC_le_length (fun n : ℤ => N / n + M / (n : ℝ) ^ j) hab
    have h2 : b - a + 1 ≤ 2 * X := by
      have : X / L ^ (100 : ℝ) ≤ X := div_le_self hX0.le (Real.one_le_rpow hL1 (by norm_num))
      linarith
    have h3 : (1 + F) ^ (-c) ≥ 1 / 2 := by
      have h4 : (1 + F) ^ c ≤ 2 := by
        calc (1 + F) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by linarith) (by linarith) hc0.le
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
          _ = 2 := Real.rpow_one 2
      rw [Real.rpow_neg (by linarith)]
      have hp : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) c
      rw [ge_iff_le, one_div, inv_le_inv₀ (by norm_num) hp]
      exact h4
    have h5 : X / 2 ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by
      calc X / 2 = X * (1 / 2) * 1 := by ring
        _ ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by gcongr
    have h6 : 0 ≤ X / P := by positivity
    have h7 : 0 ≤ C₀ := hC₀.le
    calc _ ≤ b - a + 1 := h1
      _ ≤ 2 * X := h2
      _ ≤ 4 * (X / 2) := by linarith
      _ ≤ (220 + 12 * C₀) * (X / 2) := by gcongr; linarith
      _ ≤ (220 + 12 * C₀) * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  push Not at hF1
  have hG0 : 0 ≤ X / P := by positivity
  have hE0 : 0 ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by positivity
  have hC0 : 0 ≤ C₀ := hC₀.le
  have hlogα : Real.log α = 8 * A * Real.log L := by
    rw [hα, Real.log_pow, hP, Real.log_rpow hL0]
    push_cast
    ring
  by_cases hF4 : X ^ 4 ≤ F
  swap
  ·
    push Not at hF4
    have hcr : ∀ r ∈ Finset.Icc 1 5, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
      intro r hr
      refine choose_cast_le hL1 hLα ?_
      have hr5 : r ≤ 5 := (Finset.mem_Icc.1 hr).2
      have h1 : ((r + j - 1 : ℕ) : ℝ) ≤ (r : ℝ) + j := by
        have : r + j - 1 ≤ r + j := Nat.sub_le _ _
        exact_mod_cast this
      have h2 : (r : ℝ) ≤ 5 := by exact_mod_cast hr5
      linarith
    have key : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        ((5 : ℕ) : ℝ) * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) +
          (((5 : ℕ) : ℝ) + 1) * (C₀ * (α ^ 125) ^ C₀ * X * F ^ (-c₀)) :=
      sum_phase_le_vdc hC₀ hvdc hj2 hX hα5 haX hab htX hF1 hF4.le hcr
    have hα125 : (α ^ 125) ^ C₀ = P ^ (1000 * C₀) := by
      have h1 : P ^ (1000 : ℕ) = P ^ ((1000 : ℕ) : ℝ) := (Real.rpow_natCast P 1000).symm
      rw [hα, ← pow_mul, show 8 * 125 = 1000 by norm_num, h1, ← Real.rpow_mul hP0.le]
      norm_num
    have hFc : F ^ (-c₀) ≤ 2 * (1 + F) ^ (-c) :=
      (Real.rpow_le_rpow_of_exponent_le hF1 (neg_le_neg hcc₀)).trans
        (rpow_neg_le_two_mul hF1 hc0 hc1)
    have h1 : ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 ≤ 40 * (X / P) + 4 := by
      have := hD 0 le_rfl
      have h2 : 40 * X / α ≤ 40 * (X / P) := by
        have := mul_le_mul_of_nonneg_left hXα (by norm_num : (0 : ℝ) ≤ 40)
        calc 40 * X / α = 40 * (X / α) := by ring
          _ ≤ _ := this
      linarith
    have h3 : C₀ * P ^ (1000 * C₀) * X * F ^ (-c₀) ≤
        2 * C₀ * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by
      calc C₀ * P ^ (1000 * C₀) * X * F ^ (-c₀)
          = (C₀ * P ^ (1000 * C₀) * X) * F ^ (-c₀) := by ring
        _ ≤ (C₀ * P ^ (1000 * C₀) * X) * (2 * (1 + F) ^ (-c)) :=
            mul_le_mul_of_nonneg_left hFc (by positivity)
        _ = 2 * C₀ * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by ring
    rw [hα125] at key
    push_cast at key
    refine key.trans ?_
    linarith [mul_nonneg hC0 hG0]
  ·
    set Q := L ^ (3 / 2 - ε) with hQdef
    set y := L ^ (2 * ε) with hydef
    set lf := Real.log F with hlf
    have hQ1 : 1 ≤ Q := Real.one_le_rpow hL1 (by linarith)
    have hQ0 : 0 < Q := by linarith
    have hy0 : 0 < y := Real.rpow_pos_of_pos hL0 _
    have hyQ : y * Q ^ 2 = L ^ 3 := by
      have h1 : Q ^ 2 = L ^ (3 - 2 * ε) := by
        rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      rw [h1, hydef, ← Real.rpow_add hL0]
      rw [show 2 * ε + (3 - 2 * ε) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hX1 : (1 : ℝ) < X ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX 4
      norm_num at this
      linarith
    have hFpos : 0 < F := by linarith
    have hlf0 : 0 < lf := Real.log_pos (by linarith)
    have hF_le : F ≤ 2 * Real.exp (K * Q) := by
      have h1 : |N| / X ≤ |N| := div_le_self (abs_nonneg _) (by linarith)
      have h2 : |M| / X ^ j ≤ |M| :=
        div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))
      linarith
    have hlf_le : lf ≤ 2 * K * Q := by
      have h1 : lf ≤ Real.log (2 * Real.exp (K * Q)) := Real.log_le_log hFpos hF_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h3 : 1 ≤ K * Q := one_le_mul_of_one_le_of_one_le hK hQ1
      linarith
    have hQs : Q ≤ L * s := by
      have h1 : Q = L ^ (1 / 2 - ε) * L := by
        rw [hQdef, show (3 / 2 - ε) = (1 / 2 - ε) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
      rw [h1, mul_comm]
      gcongr
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    set R := 10 * ⌈lf / L⌉₊ + 1 with hRdef
    have hRle : (R : ℝ) ≤ 20 * K * s + 11 := by
      have h1 : (⌈lf / L⌉₊ : ℝ) < lf / L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : lf / L ≤ 2 * K * s := by
        rw [div_le_iff₀ hL0]
        calc lf ≤ 2 * K * Q := hlf_le
          _ ≤ 2 * K * (L * s) := mul_le_mul_of_nonneg_left hQs (by positivity)
          _ = 2 * K * s * L := by ring
      rw [hRdef]
      push_cast
      linarith
    have hRL : (R : ℝ) + j ≤ L := by linarith
    have hcr : ∀ r ∈ Finset.Icc 1 R, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
      intro r hr
      refine choose_cast_le hL1 hLα ?_
      have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
      have h1 : ((r + j - 1 : ℕ) : ℝ) ≤ (r : ℝ) + j := by
        have : r + j - 1 ≤ r + j := Nat.sub_le _ _
        exact_mod_cast this
      have h2 : (r : ℝ) ≤ R := by exact_mod_cast hrR
      linarith
    have hlfsq : y * lf ^ 2 ≤ L ^ 3 * (4 * K ^ 2) := by
      have h1 : lf ^ 2 ≤ (2 * K * Q) ^ 2 := pow_le_pow_left₀ hlf0.le hlf_le 2
      calc y * lf ^ 2 ≤ y * (2 * K * Q) ^ 2 := mul_le_mul_of_nonneg_left h1 hy0.le
        _ = (y * Q ^ 2) * (4 * K ^ 2) := by ring
        _ = L ^ 3 * (4 * K ^ 2) := by rw [hyQ]
    have hδ' : Real.log α * lf ^ 2 / L ^ 3 < δ := by
      have hL3 : 0 < L ^ 3 := by positivity
      have h1 : lf ^ 2 / L ^ 3 ≤ 4 * K ^ 2 / y := by
        rw [div_le_div_iff₀ hL3 hy0]
        linarith [hlfsq]
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h2 : Real.log α * lf ^ 2 / L ^ 3 ≤ Real.log α * (4 * K ^ 2 / y) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by rw [hlogα]; positivity)
      refine lt_of_le_of_lt h2 ?_
      rw [hlogα, show 8 * A * Real.log L * (4 * K ^ 2 / y) =
        (32 * A * K ^ 2 * Real.log L) / y by ring, div_lt_iff₀ hy0]
      linarith
    have key : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        R * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) +
          (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) :=
      sum_phase_le_hV hCV hVin hj2 hX hα5 haX hab htX hF4 hRdef hcr hδ'
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hRL' : (R : ℝ) ≤ L := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

    have h1 : R * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) ≤ 41 * (X / P) := by
      have h2 := hD 0 le_rfl
      have h3 : 40 * X / α ≤ 40 * (X / P) := by
        have := mul_le_mul_of_nonneg_left hXα (by norm_num : (0 : ℝ) ≤ 40)
        calc 40 * X / α = 40 * (X / α) := by ring
          _ ≤ _ := this
      have h4 : (R : ℝ) * (40 * X / α) ≤ 40 * (X / P) := by
        have h5 : L * (40 * X / α) ≤ 40 * (X / P) := by
          rw [mul_div_assoc', div_le_iff₀ hα0]
          have : X / P * α = X * (α / P) := by ring
          have h6 : (L * P) * X ≤ α * X := by gcongr
          have h7 : 40 * (X / P) * α = 40 * X * α / P := by ring
          rw [h7, le_div_iff₀ hP0]
          linarith
        calc (R : ℝ) * (40 * X / α) ≤ L * (40 * X / α) :=
              mul_le_mul_of_nonneg_right hRL' (by positivity)
          _ ≤ _ := h5
      calc (R : ℝ) * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1)
          ≤ R * (40 * X / α + 4) := mul_le_mul_of_nonneg_left h2 hR0
        _ = R * (40 * X / α) + 4 * R := by ring
        _ ≤ 40 * (X / P) + 4 * L := by linarith
        _ ≤ 41 * (X / P) := by linarith

    have h2 : (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) ≤ X / P := by
      have hEx : 0 < Real.exp (cV / (4 * K ^ 2) * y) := Real.exp_pos _
      have hq : y / (4 * K ^ 2) ≤ L ^ 3 / lf ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact hlfsq
      have hexpb : Real.exp (-cV * L ^ 3 / lf ^ 2) ≤ (Real.exp (cV / (4 * K ^ 2) * y))⁻¹ := by
        rw [← Real.exp_neg]
        refine Real.exp_le_exp.2 ?_
        have : cV * (y / (4 * K ^ 2)) ≤ cV * (L ^ 3 / lf ^ 2) :=
          mul_le_mul_of_nonneg_left hq hcV.le
        have e1 : cV / (4 * K ^ 2) * y = cV * (y / (4 * K ^ 2)) := by ring
        have e2 : -cV * L ^ 3 / lf ^ 2 = -(cV * (L ^ 3 / lf ^ 2)) := by ring
        rw [e1, e2]
        linarith
      have hR1 : (R : ℝ) + 1 ≤ 2 * L := by linarith
      have h3 : (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) ≤
          (2 * L) * (CV * α * X * (Real.exp (cV / (4 * K ^ 2) * y))⁻¹) := by
        gcongr
      refine h3.trans ?_
      have h4 : (2 * L) * (CV * α * X * (Real.exp (cV / (4 * K ^ 2) * y))⁻¹) =
          (2 * CV * L * P ^ 8 * X) / Real.exp (cV / (4 * K ^ 2) * y) := by
        rw [hα]; field_simp
      rw [h4, div_le_div_iff₀ hEx hP0]
      have h5 : 2 * CV * (L * P ^ 9) ≤ Real.exp (cV / (4 * K ^ 2) * y) := hexp
      have h6 := mul_le_mul_of_nonneg_left h5 hX0.le
      calc 2 * CV * L * P ^ 8 * X * P = X * (2 * CV * (L * P ^ 9)) := by ring
        _ ≤ X * Real.exp (cV / (4 * K ^ 2) * y) := h6
    refine le_trans key ?_
    calc _ ≤ 41 * (X / P) + X / P := add_le_add h1 h2
      _ ≤ (220 + 12 * C₀) * (X / P) := by
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * C₀ + 178) hG0
          linarith
      _ ≤ (220 + 12 * C₀) * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀) + X / P) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem eventually_large {cV δ CV : ℝ} (hCV : 0 < CV) (hcV : 0 < cV) (hδ0 : 0 < δ)
    {ε A K : ℝ} (hε0 : 0 < ε) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X ∧
      21 * K * Real.log X ^ (1 / 2 : ℝ) + 11 ≤ Real.log X ∧
      20 * (Real.log X * Real.log X ^ A) ≤ X ∧
      2 * CV * (Real.log X * (Real.log X ^ A) ^ 9) ≤
        Real.exp (cV / (4 * K ^ 2) * Real.log X ^ (2 * ε)) ∧
      32 * A * K ^ 2 * Real.log (Real.log X) < δ * Real.log X ^ (2 * ε) := by
  have hK0 : 0 < K := by linarith
  have h1 : ∀ᶠ L : ℝ in atTop, 2 ≤ L := eventually_ge_atTop 2
  have h2 : ∀ᶠ L : ℝ in atTop, 21 * K * L ^ (1 / 2 : ℝ) + 11 ≤ L := by
    filter_upwards [eventually_ge_atTop ((21 * K + 11) ^ 2)] with L hL
    have hL0 : 0 ≤ L := le_trans (sq_nonneg _) hL
    have hs : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
    rw [hs]
    have h3 : 21 * K + 11 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hL
    have h4 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
    nlinarith
  have h3 : ∀ᶠ L : ℝ in atTop, 20 * (L * L ^ A) ≤ Real.exp L := by
    have := (isLittleO_rpow_exp_atTop (A + 1)).bound (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [this, eventually_gt_atTop 0] with L hL hL0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.exp_pos L).le, Real.rpow_add hL0, Real.rpow_one] at hL
    nlinarith
  have h4 : ∀ᶠ L : ℝ in atTop, 2 * CV * (L * (L ^ A) ^ 9) ≤
      Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε)) := by
    have hc1 : 0 < cV / (4 * K ^ 2) := by positivity
    set σ : ℝ := (9 * A + 1) / (2 * ε) with hσ
    have hb := (isLittleO_rpow_exp_pos_mul_atTop σ hc1).bound
      (by positivity : (0 : ℝ) < 1 / (2 * CV))
    have hy : Tendsto (fun L : ℝ => L ^ (2 * ε)) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    filter_upwards [hy.eventually hb, eventually_gt_atTop 0] with L hL hL0
    have hy0 : 0 < L ^ (2 * ε) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le] at hL
    have e1 : (L ^ (2 * ε)) ^ σ = L * (L ^ A) ^ 9 := by
      rw [← Real.rpow_mul hL0.le]
      have : 2 * ε * σ = (9 * A + 1) := by rw [hσ]; field_simp
      rw [this, Real.rpow_add hL0, Real.rpow_one, mul_comm]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
      ring_nf
    rw [e1] at hL
    calc 2 * CV * (L * (L ^ A) ^ 9) ≤
          2 * CV * (1 / (2 * CV) * Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε))) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε)) := by field_simp
  have h5 : ∀ᶠ L : ℝ in atTop, 32 * A * K ^ 2 * Real.log L < δ * L ^ (2 * ε) := by
    have hκ : 0 < δ / (64 * A * K ^ 2) := by positivity
    have := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 2 * ε)).bound hκ
    filter_upwards [this, eventually_gt_atTop 0] with L hL hL0
    have hy0 : 0 < L ^ (2 * ε) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_of_nonneg hy0.le] at hL
    have hl := (le_abs_self _).trans hL
    have : 32 * A * K ^ 2 * Real.log L ≤
        32 * A * K ^ 2 * (δ / (64 * A * K ^ 2) * L ^ (2 * ε)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have e : 32 * A * K ^ 2 * (δ / (64 * A * K ^ 2) * L ^ (2 * ε)) = δ / 2 * L ^ (2 * ε) := by
      field_simp
      ring
    rw [e] at this
    nlinarith
  have hall := ((h1.and h2).and (h3.and (h4.and h5)))
  filter_upwards [Real.tendsto_log_atTop.eventually hall, eventually_gt_atTop 0] with X hX hX0
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hX
  rw [Real.exp_log hX0] at a3
  exact ⟨a1, a2, a3, a4, a5⟩

theorem norm_sum_eC_inv_pow_le (hV : VinogradovEstimate) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (X N M a b : ℝ) (j : ℕ), 2 ≤ X → 2 ≤ j →
      (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      X ≤ a → a ≤ b → b ≤ X + X / Real.log X ^ (100 : ℝ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log X ^ (B * A) +
          X / Real.log X ^ A) := by
  obtain ⟨cV, hcV, δ, hδ, CV, hCV, hVin⟩ := hV
  obtain ⟨c₀, hc₀, C₀, hC₀, hvdc⟩ := norm_sum_eC_le
  refine ⟨min c₀ 1, lt_min hc₀ one_pos, 1000 * C₀, by positivity, ?_⟩
  intro ε hε0 hε1 A hA K hK
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_large hCV hcV hδ hε0 hA hK)
  set Lm := max 1 (Real.log X₀) with hLm
  have hLm1 : 1 ≤ Lm := le_max_left _ _
  refine ⟨(220 + 12 * C₀) + (2 ^ 100 + 1) * Lm ^ A, ?_⟩
  intro X N M a b j hX hj2 hjK hN hM haX hab hbX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hT : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
      Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A := by positivity
  have hC₁ : 0 ≤ (2 ^ 100 + 1) * Lm ^ A := by positivity
  by_cases hbig : X₀ ≤ X
  · obtain ⟨hL2, hjL, hXL, hexp, hδL⟩ := hX₀ X hbig
    have := main_large hC₀ hc₀ hCV hcV hvdc hVin hε0 hε1 hA hK hX hj2 hjK hN hM haX hab hbX
      hL2 hjL hXL hexp hδL
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hT
  · push Not at hbig
    have hlog2 : 1 / 2 ≤ Real.log X := by
      have h1 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
      have := Real.log_two_gt_d9
      linarith
    have hLle : Real.log X ≤ Lm := (Real.log_le_log hX0 hbig.le).trans (le_max_right _ _)
    have h1 := norm_sum_eC_le_length (fun n : ℤ => N / n + M / (n : ℝ) ^ j) hab
    have h2 : X / Real.log X ^ (100 : ℝ) ≤ 2 ^ 100 * X := by
      have h3 : (1 / 2 : ℝ) ^ 100 ≤ Real.log X ^ (100 : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) hlog2 100
      rw [div_le_iff₀ (by positivity)]
      calc X = 2 ^ 100 * X * (1 / 2) ^ 100 := by
            rw [show (2 : ℝ) ^ 100 * X * (1 / 2) ^ 100 = X * (2 * (1 / 2)) ^ 100 by ring]
            norm_num
        _ ≤ 2 ^ 100 * X * Real.log X ^ (100 : ℝ) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : b - a + 1 ≤ (2 ^ 100 + 1) * X := by linarith
    have h5 : Real.log X ^ A ≤ Lm ^ A := Real.rpow_le_rpow hL0.le hLle (by linarith)
    have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL0 A
    have h6 : X / Real.log X ^ A ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
        Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A := by
      have : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
          Real.log X ^ (1000 * C₀ * A) := by positivity
      linarith
    have h7 : (2 ^ 100 + 1) * X ≤ (2 ^ 100 + 1) * Lm ^ A * (X / Real.log X ^ A) := by
      have : X = Real.log X ^ A * (X / Real.log X ^ A) := by field_simp
      calc (2 ^ 100 + 1) * X = (2 ^ 100 + 1) * (Real.log X ^ A * (X / Real.log X ^ A)) := by
            rw [← this]
        _ ≤ (2 ^ 100 + 1) * (Lm ^ A * (X / Real.log X ^ A)) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ b - a + 1 := h1
      _ ≤ (2 ^ 100 + 1) * Lm ^ A * (X / Real.log X ^ A) := h4.trans h7
      _ ≤ (2 ^ 100 + 1) * Lm ^ A * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
          Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_left h6 hC₁
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hT
        linarith
end Singmaster

end

section

namespace Singmaster

open Finset
open scoped Real

noncomputable def vinoE (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem norm_vinoE (x : ℝ) : ‖vinoE x‖ = 1 := by
  rw [vinoE, show 2 * (π : ℂ) * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_vinoE_sub_le (x y : ℝ) : ‖vinoE x - vinoE y‖ ≤ 2 * π * |x - y| := by
  have h : vinoE x - vinoE y = vinoE y * (Complex.exp (Complex.I * ((2 * π * (x - y) : ℝ) : ℂ))
      - 1) := by
    rw [mul_sub, mul_one, vinoE, vinoE, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, norm_vinoE, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem vinoE_add (x y : ℝ) : vinoE (x + y) = vinoE x * vinoE y := by
  rw [vinoE, vinoE, vinoE, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem vinoE_zero : vinoE 0 = 1 := by simp [vinoE]

theorem vinoE_neg (x : ℝ) : vinoE (-x) = (starRingEnd ℂ) (vinoE x) := by
  rw [vinoE, vinoE, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  push_cast
  ring

theorem vinoE_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    vinoE (∑ i ∈ s, f i) = ∏ i ∈ s, vinoE (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vinoE_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, vinoE_add, ih]

def vinoBox (ℓ P : ℕ) : Finset (Fin ℓ → ℕ) := Fintype.piFinset fun _ => Icc 1 P

def vinoPow (ℓ : ℕ) (y : Fin ℓ → ℕ) (j : ℕ) : ℕ := ∑ h, y h ^ j

open scoped Classical in

noncomputable def vinoCount (ℓ k P : ℕ) (σ : ℕ → ℤ) : ℕ :=
  ((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter fun p =>
    ∀ j ∈ Icc 1 k, (vinoPow ℓ p.1 j : ℤ) - vinoPow ℓ p.2 j = σ j).card

noncomputable def vinoJ (ℓ k P : ℕ) : ℕ := vinoCount ℓ k P fun _ => 0

noncomputable def vinoD (α : ℝ) (X : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(X : ℤ)) X, ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (α * s * t)‖

open scoped Classical in

noncomputable def vinoPadicSet (k p P : ℕ) (X : ℤ) : Finset (Fin (k + k) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (k + k) => Ioc X (X + P)).filter fun x =>
    (∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ x (Fin.castAdd k h₁) - x (Fin.castAdd k h₂)) ∧
    ∀ m ∈ Icc 1 k, (p : ℤ) ^ m ∣
      ∑ h : Fin k, (x (Fin.castAdd k h) ^ m - x (Fin.natAdd k h) ^ m)

def VinoPadic : Prop :=
  ∀ (k p P : ℕ) (X : ℤ), p.Prime → k < p →
    ((vinoPadicSet k p P X).card : ℝ) ≤
      (k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k / (p : ℝ) ^ (k * (k + 1) / 2)

def VinoMVT : Prop :=
  ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ ∀ k m ℓ P : ℕ, 2 ≤ k → 1 ≤ m → k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ C₁ ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

def VinoHolder : Prop :=
  ∀ (k ℓ P : ℕ) (α : ℕ → ℝ), 1 ≤ ℓ → 1 ≤ P →
    ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
        vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ^ (2 * ℓ ^ 2) ≤
      (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (vinoJ ℓ k P : ℝ) ^ 2 *
        ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h)

def VinoDBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (X : ℕ), α ≠ 0 → 1 ≤ X →
    vinoD α X ≤ 3 * (X : ℝ) ^ 2 ∧
      vinoD α X ≤ C * (|α| * (X : ℝ) ^ 2 + |α|⁻¹) * Real.log (3 * X)

def vinoPhi (ℓ k : ℕ) (y : Fin ℓ → ℕ) : Fin k → ℤ := fun j => (vinoPow ℓ y (j + 1) : ℤ)

open scoped Classical in

noncomputable def vinoNu (ℓ k P : ℕ) (μ : Fin k → ℤ) : ℕ :=
  ((vinoBox ℓ P).filter fun y => vinoPhi ℓ k y = μ).card

theorem vinoCount_eq_sum (ℓ k P : ℕ) (σ : ℕ → ℤ) :
    vinoCount ℓ k P σ = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k),
      vinoNu ℓ k P μ * vinoNu ℓ k P (μ - fun j : Fin k => σ (j + 1)) := by
  classical
  have hcond : ∀ y z : Fin ℓ → ℕ, (∀ j ∈ Icc 1 k, (vinoPow ℓ y j : ℤ) - vinoPow ℓ z j = σ j) ↔
      vinoPhi ℓ k z = vinoPhi ℓ k y - fun j : Fin k => σ (j + 1) := by
    intro y z
    constructor
    · intro h
      funext i
      have := h (i + 1) (by rw [Finset.mem_Icc]; omega)
      simp only [vinoPhi, Pi.sub_apply]
      omega
    · intro h j hj
      rw [Finset.mem_Icc] at hj
      have := congrFun h ⟨j - 1, by omega⟩
      simp only [vinoPhi, Pi.sub_apply] at this
      have e : j - 1 + 1 = j := by omega
      rw [e] at this
      omega
  unfold vinoCount
  rw [Finset.card_filter, Finset.sum_product]
  have h1 : ∀ y ∈ vinoBox ℓ P, (∑ z ∈ vinoBox ℓ P,
      if (∀ j ∈ Icc 1 k, (vinoPow ℓ (y, z).1 j : ℤ) - vinoPow ℓ (y, z).2 j = σ j) then 1 else 0)
      = vinoNu ℓ k P (vinoPhi ℓ k y - fun j : Fin k => σ (j + 1)) := by
    intro y _
    rw [vinoNu, Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hcond]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comp (s := vinoBox ℓ P) (fun μ => vinoNu ℓ k P (μ - fun j : Fin k => σ (j + 1)))
      (vinoPhi ℓ k)]
  simp only [smul_eq_mul]
  rfl

theorem vinoCount_le_vinoJ (ℓ k P : ℕ) (σ : ℕ → ℤ) : vinoCount ℓ k P σ ≤ vinoJ ℓ k P := by
  classical
  set T := (vinoBox ℓ P).image (vinoPhi ℓ k) with hT
  set τ : Fin k → ℤ := fun j => σ (j + 1) with hτ
  have hJ : vinoJ ℓ k P = ∑ μ ∈ T, vinoNu ℓ k P μ ^ 2 := by
    rw [vinoJ, vinoCount_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (μ - fun _ : Fin k => (0 : ℤ)) = μ := by funext; simp
    rw [this, sq]
  rw [hJ, vinoCount_eq_sum]
  set M := vinoNu ℓ k P with hM
  have hzero : ∀ ν, ν ∉ T → M ν = 0 := by
    intro ν hν
    rw [hM, vinoNu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy h
    exact hν (Finset.mem_image.2 ⟨y, hy, h⟩)
  have hb : ∑ μ ∈ T, M (μ - τ) ^ 2 ≤ ∑ μ ∈ T, M μ ^ 2 := by
    have : ∑ μ ∈ T, M (μ - τ) ^ 2 = ∑ ν ∈ T.image (fun μ => μ - τ), M ν ^ 2 :=
      (Finset.sum_image (f := fun ν => M ν ^ 2) (s := T) (g := fun μ => μ - τ)
        (fun a _ b _ h => by simpa using h)).symm
    rw [this]
    refine Finset.sum_le_sum_of_ne_zero fun ν _ hne => ?_
    by_contra hν
    exact hne (by rw [hzero ν hν]; rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T M (fun μ => M (μ - τ))
  have h2 : (∑ μ ∈ T, M μ * M (μ - τ)) ^ 2 ≤ (∑ μ ∈ T, M μ ^ 2) ^ 2 :=
    hcs.trans (by rw [sq (∑ μ ∈ T, M μ ^ 2)]; exact Nat.mul_le_mul_left _ hb)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2

end Singmaster

end

section

namespace Singmaster
namespace VinoPadic

open Finset

section Newton

variable {F : Type*} [Field F] {k : ℕ}

noncomputable def esy (x : Fin k → F) (n : ℕ) : F :=
  MvPolynomial.aeval x (MvPolynomial.esymm (Fin k) F n)

theorem esy_eq (x : Fin k → F) (n : ℕ) : esy x n = (univ.val.map x).esymm n :=
  MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin k) F n x

theorem newton_eval (x : Fin k → F) (n : ℕ) :
    (n : F) * esy x n = (-1) ^ (n + 1) *
      ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy x a.1 * ∑ r, x r ^ a.2 := by
  have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin k) F n)
  simpa [esy, MvPolynomial.psum, map_sum] using this

theorem esy_eq_of_psum {x y : Fin k → F} (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (h : ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = ∑ r, y r ^ m) :
    ∀ n, n ≤ k → esy x n = esy y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [esy]
    · have hm := hk n (by rw [mem_Icc]; omega)
      have hx := newton_eval x n
      have hy := newton_eval y n
      have hsum : ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy x a.1 * ∑ r, x r ^ a.2 =
          ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy y a.1 * ∑ r, y r ^ a.2 := by
        refine sum_congr rfl fun a ha => ?_
        rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
        have h1 : a.2 ∈ Icc 1 k := by rw [mem_Icc]; omega
        rw [ih a.1 ha.2 (by omega), h a.2 h1]
      have : (n : F) * esy x n = (n : F) * esy y n := by rw [hx, hy, hsum]
      exact mul_left_cancel₀ hm this

theorem multiset_eq_of_psum {x y : Fin k → F} (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (h : ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = ∑ r, y r ^ m) :
    univ.val.map x = univ.val.map y := by
  have hpoly : ((univ.val.map x).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((univ.val.map y).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine sum_congr rfl fun j hj => ?_
    rw [← esy_eq, ← esy_eq, esy_eq_of_psum hk h j (by rw [mem_range] at hj; omega)]
  have := congrArg Polynomial.roots hpoly
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

omit [Field F] in
theorem exists_perm_of_multiset_eq {F : Type*} {x y : Fin k → F}
    (hx : Function.Injective x) (h : univ.val.map x = univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin k), x = y ∘ σ := by
  classical
  have hmem : ∀ i, ∃ j, y j = x i := by
    intro i
    have : x i ∈ univ.val.map y := by rw [← h]; exact Multiset.mem_map_of_mem _ (mem_univ i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun a b hab => hx (by rw [← hg a, ← hg b, hab])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj),
    funext fun i => (hg i).symm⟩

theorem card_injective_psum_le (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (c : ℕ → F) (S : Finset (Fin k → F))
    (hS : ∀ x ∈ S, Function.Injective x ∧ ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = c m) :
    S.card ≤ k.factorial := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine le_trans (card_le_card (t := univ.image fun σ : Equiv.Perm (Fin k) => x₀ ∘ σ) ?_) ?_
    · intro x hx
      obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq (hS x hx).1
        (multiset_eq_of_psum (x := x) (y := x₀) hk fun m hm => by
          rw [(hS x hx).2 m hm, (hS x₀ hx₀).2 m hm])
      exact mem_image.2 ⟨σ, mem_univ _, hσ.symm⟩
    · refine (card_image_le).trans ?_
      simp [Fintype.card_perm]

end Newton

section Levels

variable {k : ℕ}

open scoped Classical in

noncomputable def level (k p : ℕ) (lam : ℕ → ℤ) (h : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k => Ico (0 : ℤ) ((p : ℤ) ^ h)).filter fun x =>
    (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s) ∧
    ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m

theorem mem_level {p : ℕ} {lam : ℕ → ℤ} {h : ℕ} {x : Fin k → ℤ} :
    x ∈ level k p lam h ↔ (∀ r, 0 ≤ x r ∧ x r < (p : ℤ) ^ h) ∧
      (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s) ∧
      ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m := by
  simp [level, Fintype.mem_piFinset]

theorem intCast_eq_of_dvd {p : ℕ} {a b : ℤ} (h : (p : ℤ) ∣ a - b) :
    (a : ZMod p) = (b : ZMod p) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

theorem dvd_of_intCast_eq {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    (p : ℤ) ∣ a - b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]

theorem eq_of_intCast_eq {p : ℕ} {a b : ℤ} (ha0 : 0 ≤ a) (ha : a < p) (hb0 : 0 ≤ b) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have h1 := dvd_of_intCast_eq h
  obtain ⟨c, hc⟩ := h1
  have hp : (0 : ℤ) < p := by omega
  have : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · nlinarith
    · nlinarith
  rw [this] at hc
  linarith

theorem level_one_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (lam : ℕ → ℤ) :
    (level k p lam 1).card ≤ k.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (Fin k → ℤ) → (Fin k → ZMod p) := fun x r => (x r : ZMod p)
  have hf : Set.InjOn f (level k p lam 1 : Set (Fin k → ℤ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_level] at hx hy
    funext r
    exact eq_of_intCast_eq (hx.1 r).1 (by simpa using (hx.1 r).2) (hy.1 r).1
      (by simpa using (hy.1 r).2) (congrFun hxy r)
  rw [← card_image_of_injOn hf]
  refine card_injective_psum_le (c := fun m => (lam m : ZMod p)) ?_ _ ?_
  · intro m hm hm0
    rw [mem_Icc] at hm
    rw [ZMod.natCast_eq_zero_iff] at hm0
    have := Nat.le_of_dvd (by omega) hm0
    omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_level] at hx
    refine ⟨fun r s hrs => ?_, fun m hm => ?_⟩
    · by_contra hne
      exact hx.2.1 r s (fun h => hne (by rw [h]))
        (by simpa using dvd_of_intCast_eq (p := p) hrs)
    · have := hx.2.2 m hm
      have hmin : min m 1 = 1 := by rw [mem_Icc] at hm; omega
      rw [hmin, pow_one] at this
      have := intCast_eq_of_dvd this
      push_cast at this
      exact this

end Levels

section Linear

variable {k : ℕ}

theorem eq_zero_of_vandermonde {F : Type*} [Field F] {ι : Type*} (J : Finset ι)
    (v : ι → F) (hv : Set.InjOn v J) (w : ι → F)
    (hw : ∀ i < J.card, ∑ r ∈ J, w r * v r ^ i = 0) : ∀ r ∈ J, w r = 0 := by
  classical
  intro r hr
  set q := Lagrange.basis J v r with hq
  have hdeg : q.natDegree < J.card := by
    rw [hq, Lagrange.natDegree_basis hv hr]
    have := card_pos.2 ⟨r, hr⟩
    omega
  have h1 : ∑ s ∈ J, w s * q.eval (v s) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    calc ∑ s ∈ J, w s * (q.coeff i * v s ^ i) = q.coeff i * ∑ s ∈ J, w s * v s ^ i := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [hw i (mem_range.1 hi), mul_zero]
  rw [sum_eq_single r] at h1
  · simpa [hq, Lagrange.eval_basis_self hv hr] using h1
  · intro s hs hsr
    rw [hq, Lagrange.eval_basis_of_ne hsr.symm hs, mul_zero]
  · intro h; exact absurd hr h

theorem sq_dvd_pow_error (p h : ℕ) (m : ℕ) (a u : ℤ) :
    (p : ℤ) ^ (2 * h) ∣ (a + p ^ h * u) ^ m - a ^ (m - 1) * (p ^ h * u) * m - a ^ m := by
  have := sq_dvd_add_pow_sub_sub ((p : ℤ) ^ h * u) a m
  refine dvd_trans ?_ this
  rw [mul_pow, ← pow_mul, mul_comm h 2]
  exact dvd_mul_right _ _

theorem key_dvd {k : ℕ} (p h : ℕ) (hp : 0 < p) (h1 : 1 ≤ h) (m : ℕ) (y t t' : Fin k → ℤ)
    (hdiv : (p : ℤ) ^ (h + 1) ∣
      ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m - ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m) :
    (p : ℤ) ∣ m * ∑ r, y r ^ (m - 1) * (t r - t' r) := by
  set g : ℤ → Fin k → ℤ := fun u r =>
    (y r + (p : ℤ) ^ h * u) ^ m - y r ^ (m - 1) * ((p : ℤ) ^ h * u) * m - y r ^ m with hg
  have hD : (p : ℤ) ^ (h + 1) ∣ ∑ r, (g (t r) r - g (t' r) r) := by
    refine dvd_sum fun r _ => ?_
    refine dvd_sub ?_ ?_ <;>
    exact dvd_trans (pow_dvd_pow _ (by omega)) (sq_dvd_pow_error p h m _ _)
  have heq : ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m - ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m =
      (p : ℤ) ^ h * (m * ∑ r, y r ^ (m - 1) * (t r - t' r)) + ∑ r, (g (t r) r - g (t' r) r) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [hg]
    ring
  rw [heq] at hdiv
  have h2 : (p : ℤ) ^ (h + 1) ∣ (p : ℤ) ^ h * (m * ∑ r, y r ^ (m - 1) * (t r - t' r)) := by
    have := dvd_sub hdiv hD
    simpa using this
  rw [pow_succ] at h2
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne'))).1 h2

theorem fiber_inj {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ}
    {y : Fin k → ℤ} (hy : y ∈ level k p lam h) (J : Finset (Fin k))
    (hJ : ∀ r ∈ J, ¬ (p : ℤ) ∣ y r) (hJk : h + J.card ≤ k) {x x' : Fin k → ℤ}
    (hx : x ∈ level k p lam (h + 1)) (hx' : x' ∈ level k p lam (h + 1))
    (hxy : ∀ r, x r % (p : ℤ) ^ h = y r) (hxy' : ∀ r, x' r % (p : ℤ) ^ h = y r)
    (hI : ∀ r, r ∉ J → x r / (p : ℤ) ^ h = x' r / (p : ℤ) ^ h) : x = x' := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos hp0 h
  rw [mem_level] at hx hx' hy
  have hxr : ∀ z : Fin k → ℤ, (∀ r, z r % (p : ℤ) ^ h = y r) →
      ∀ r, z r = y r + (p : ℤ) ^ h * (z r / (p : ℤ) ^ h) := by
    intro z hz r
    have := Int.emod_add_mul_ediv (z r) ((p : ℤ) ^ h)
    rw [hz r] at this
    exact this.symm
  have htb : ∀ z : Fin k → ℤ, (∀ r, 0 ≤ z r ∧ z r < (p : ℤ) ^ (h + 1)) →
      ∀ r, 0 ≤ z r / (p : ℤ) ^ h ∧ z r / (p : ℤ) ^ h < p := by
    intro z hz r
    refine ⟨Int.ediv_nonneg (hz r).1 hq.le, Int.ediv_lt_of_lt_mul hq ?_⟩
    have := (hz r).2
    rw [pow_succ] at this
    linarith
  set t : Fin k → ℤ := fun r => x r / (p : ℤ) ^ h with ht
  set t' : Fin k → ℤ := fun r => x' r / (p : ℤ) ^ h with ht'
  set δ : Fin k → ZMod p := fun r => (t r : ZMod p) - (t' r : ZMod p) with hδ
  have hδ0 : ∀ r, r ∉ J → δ r = 0 := fun r hr => by simp [hδ, ht, ht', hI r hr]
  have hmain : ∀ m ∈ Icc (h + 1) k, ∑ r, ((y r : ℤ) : ZMod p) ^ (m - 1) * δ r = 0 := by
    intro m hm
    rw [mem_Icc] at hm
    have hm1 : m ∈ Icc 1 k := by rw [mem_Icc]; omega
    have hdx := hx.2.2 m hm1
    have hdx' := hx'.2.2 m hm1
    rw [min_eq_right (by omega)] at hdx hdx'
    have hdiv : (p : ℤ) ^ (h + 1) ∣ ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m -
        ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m := by
      have e1 : ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m = ∑ r, x r ^ m :=
        sum_congr rfl fun r _ => by rw [← hxr x hxy r]
      have e2 : ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m = ∑ r, x' r ^ m :=
        sum_congr rfl fun r _ => by rw [← hxr x' hxy' r]
      rw [e1, e2]
      have := dvd_sub hdx hdx'
      simpa using this
    have hk := key_dvd p h hp.pos h1 m y t t' hdiv
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hk
    push_cast at hcast
    have hm0 : (m : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    exact (mul_eq_zero.1 hcast).resolve_left hm0
  have hw : ∀ i < J.card,
      ∑ r ∈ J, (((y r : ℤ) : ZMod p) ^ h * δ r) * ((y r : ℤ) : ZMod p) ^ i = 0 := by
    intro i hi
    have := hmain (h + 1 + i) (by rw [mem_Icc]; omega)
    rw [← sum_subset (subset_univ J) (fun r _ hr => by rw [hδ0 r hr, mul_zero])] at this
    rw [← this]
    refine sum_congr rfl fun r _ => ?_
    rw [show h + 1 + i - 1 = h + i by omega, pow_add]
    ring
  have hinj : Set.InjOn (fun r : Fin k => ((y r : ℤ) : ZMod p)) J := by
    intro r hr s hs hrs
    by_contra hne
    exact hy.2.1 r s hne (dvd_of_intCast_eq hrs)
  have hzero := eq_zero_of_vandermonde J _ hinj _ hw
  funext r
  by_cases hr : r ∈ J
  · have hyr : ((y r : ℤ) : ZMod p) ≠ 0 := fun h0 =>
      hJ r hr (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
    have := hzero r hr
    have hd : δ r = 0 := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hyr)
    have htr := htb x hx.1 r
    have htr' := htb x' hx'.1 r
    have : t r = t' r := eq_of_intCast_eq htr.1 (by simpa using htr.2) htr'.1
      (by simpa using htr'.2) (sub_eq_zero.1 hd)
    rw [hxr x hxy r, hxr x' hxy' r]
    change y r + (p : ℤ) ^ h * t r = y r + (p : ℤ) ^ h * t' r
    rw [this]
  · rw [hxr x hxy r, hxr x' hxy' r]
    change y r + (p : ℤ) ^ h * t r = y r + (p : ℤ) ^ h * t' r
    rw [show t r = t' r from hI r hr]

end Linear

section Step

variable {k : ℕ}

theorem sum_pow_emod_dvd {d q lam : ℤ} (hd : d ∣ q) (x : Fin k → ℤ) (m : ℕ)
    (h : d ∣ ∑ r, x r ^ m - lam) : d ∣ ∑ r, (x r % q) ^ m - lam := by
  have h1 : d ∣ ∑ r, (x r ^ m - (x r % q) ^ m) := by
    refine dvd_sum fun r _ => dvd_trans hd ?_
    exact ((Int.mod_modEq (x r) q).pow m).dvd
  have := dvd_sub h h1
  rw [sum_sub_distrib] at this
  convert this using 1
  ring

theorem emod_mem_level' {p : ℕ} (hp : 0 < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ} {x : Fin k → ℤ}
    (hd : ∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s)
    (hc : ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m) :
    (fun r => x r % (p : ℤ) ^ h) ∈ level k p lam h := by
  rw [mem_level]
  have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos (by exact_mod_cast hp) h
  have hpq : (p : ℤ) ∣ (p : ℤ) ^ h := dvd_pow_self _ (by omega)
  refine ⟨fun r => ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩, fun r s hrs hdd => ?_,
    fun m hm => ?_⟩
  · refine hd r s hrs ?_
    have h1 : (p : ℤ) ∣ x r - x r % (p : ℤ) ^ h :=
      hpq.trans ⟨x r / (p : ℤ) ^ h, by have := Int.emod_add_mul_ediv (x r) ((p : ℤ) ^ h); linarith⟩
    have h2 : (p : ℤ) ∣ x s - x s % (p : ℤ) ^ h :=
      hpq.trans ⟨x s / (p : ℤ) ^ h, by have := Int.emod_add_mul_ediv (x s) ((p : ℤ) ^ h); linarith⟩
    have := dvd_add (dvd_sub h1 h2) hdd
    convert this using 1
    ring
  · exact sum_pow_emod_dvd (q := (p : ℤ) ^ h) (pow_dvd_pow _ (min_le_right _ _)) x m (hc m hm)

theorem emod_mem_level {p : ℕ} (hp : 0 < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ} {x : Fin k → ℤ}
    (hx : x ∈ level k p lam (h + 1)) : (fun r => x r % (p : ℤ) ^ h) ∈ level k p lam h := by
  rw [mem_level] at hx
  exact emod_mem_level' hp h1 hx.2.1 fun m hm =>
    dvd_trans (pow_dvd_pow _ (min_le_min_left _ (Nat.le_succ h))) (hx.2.2 m hm)

theorem exists_free_set {p : ℕ} {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k) {lam : ℕ → ℤ}
    {y : Fin k → ℤ} (hy : y ∈ level k p lam h) :
    ∃ J : Finset (Fin k), (∀ r ∈ J, ¬ (p : ℤ) ∣ y r) ∧ J.card = k - h := by
  classical
  rw [mem_level] at hy
  set Z := univ.filter fun r : Fin k => (p : ℤ) ∣ y r with hZ
  have hZ1 : Z.card ≤ 1 := by
    refine card_le_one.2 fun r hr s hs => ?_
    rw [hZ, mem_filter] at hr hs
    by_contra hne
    exact hy.2.1 r s hne (dvd_sub hr.2 hs.2)
  have hN : (univ.filter fun r : Fin k => ¬ (p : ℤ) ∣ y r).card + Z.card = k := by
    rw [hZ, add_comm, Finset.card_filter_add_card_filter_not]
    simp
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := univ.filter fun r : Fin k =>
    ¬ (p : ℤ) ∣ y r) (n := k - h) (by omega)
  exact ⟨J, fun r hr => (mem_filter.1 (hJ hr)).2, hJc⟩

open scoped Classical in
theorem fiber_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k)
    {lam : ℕ → ℤ} {y : Fin k → ℤ} (hy : y ∈ level k p lam h) :
    ((level k p lam (h + 1)).filter fun x => (fun r => x r % (p : ℤ) ^ h) = y).card ≤ p ^ h := by
  obtain ⟨J, hJ, hJc⟩ := exists_free_set h1 hhk hy
  let φ : (Fin k → ℤ) → (Fin k → ℤ) := fun x r => if r ∈ J then 0 else x r / (p : ℤ) ^ h
  let T : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun r => if r ∈ J then {0} else Ico (0 : ℤ) p
  have hT : T.card = p ^ h := by
    rw [Fintype.card_piFinset]
    have : ∀ r : Fin k, (if r ∈ J then ({0} : Finset ℤ) else Ico (0 : ℤ) p).card =
        if r ∈ J then 1 else p := by
      intro r
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite]
    simp only [prod_const_one, one_mul, prod_const]
    rw [filter_not, card_sdiff_of_subset (subset_univ _), filter_mem_eq_inter, univ_inter]
    simp [hJc]
    congr 1
    omega
  rw [← hT]
  refine card_le_card_of_injOn φ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_filter] at hx
    have hx1 := hx.1
    rw [mem_level] at hx1
    have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos (by exact_mod_cast hp.pos) h
    simp only [T, φ, Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    split_ifs with hr
    · simp
    · have h0 := (hx1.1 r)
      rw [mem_Ico]
      refine ⟨Int.ediv_nonneg h0.1 hq.le, Int.ediv_lt_of_lt_mul hq ?_⟩
      have := h0.2
      rw [pow_succ] at this
      linarith
  · intro x hx x' hx' hφ
    rw [Finset.mem_coe, mem_filter] at hx hx'
    refine fiber_inj hp hkp h1 hy J hJ (by omega) hx.1 hx'.1 (fun r => ?_) (fun r => ?_)
      (fun r hr => ?_)
    · exact congrFun hx.2 r
    · exact congrFun hx'.2 r
    · have := congrFun hφ r
      simpa [φ, hr] using this

theorem level_succ_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k)
    (lam : ℕ → ℤ) :
    (level k p lam (h + 1)).card ≤ p ^ h * (level k p lam h).card := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := fun x r => x r % (p : ℤ) ^ h) ?_ _ ?_
  · intro x hx
    exact emod_mem_level hp.pos h1 hx
  · intro y hy
    convert fiber_card_le hp hkp h1 hhk hy

end Step

section Final

variable {k : ℕ}

theorem level_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (lam : ℕ → ℤ) {h : ℕ} (h1 : 1 ≤ h)
    (hhk : h ≤ k) : (level k p lam h).card ≤ k.factorial * p ^ (∑ i ∈ range h, i) := by
  induction h, h1 using Nat.le_induction with
  | base => simpa using level_one_card_le hp hkp lam
  | succ h h1 ih =>
    have := level_succ_card_le hp hkp h1 (by omega) lam
    have ih' := ih (by omega)
    calc (level k p lam (h + 1)).card ≤ p ^ h * (level k p lam h).card := this
      _ ≤ p ^ h * (k.factorial * p ^ (∑ i ∈ range h, i)) := Nat.mul_le_mul_left _ ih'
      _ = k.factorial * p ^ (∑ i ∈ range (h + 1), i) := by
        rw [sum_range_succ, pow_add]; ring

theorem card_le_card_mul_real {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) {n : ℝ}
    (hn : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ n) :
    (s.card : ℝ) ≤ t.card * n := by
  rw [card_eq_sum_card_fiberwise hf]
  push_cast
  calc ∑ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ ∑ _b ∈ t, n := sum_le_sum hn
    _ = t.card * n := by simp

theorem card_filter_modEq_le (X : ℤ) (P : ℕ) {q : ℤ} (hq : 0 < q) (v : ℤ) :
    (((Ioc X (X + P)).filter fun u => u ≡ v [ZMOD q]).card : ℝ) ≤ (P : ℝ) / q + 1 := by
  have h := Int.Ioc_filter_modEq_card (a := X) (b := X + P) hq v
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have h1 := Int.floor_le (((X + P : ℤ) - v : ℚ) / q)
  have h2 := Int.lt_floor_add_one (((X : ℤ) - v : ℚ) / q)
  have h3 : ((X + P : ℤ) - v : ℚ) / q = ((X : ℤ) - v : ℚ) / q + (P : ℚ) / q := by
    push_cast; ring
  have h4 : ((max (⌊(((X + P : ℤ) : ℚ) - v) / (q : ℚ)⌋ -
      ⌊(((X : ℤ) : ℚ) - v) / (q : ℚ)⌋) 0 : ℤ) : ℚ) ≤ (P : ℚ) / q + 1 := by
    rcases max_cases (⌊(((X + P : ℤ) : ℚ) - v) / (q : ℚ)⌋ -
      ⌊(((X : ℤ) : ℚ) - v) / (q : ℚ)⌋) 0 with ⟨h5, _⟩ | ⟨h5, _⟩
    · rw [h5]; push_cast; push_cast at h1 h3; linarith
    · rw [h5]; push_cast; positivity
  rw [← h] at h4
  have h6 : (((Ioc X (X + P)).filter fun u => u ≡ v [ZMOD q]).card : ℚ) ≤ (P : ℚ) / q + 1 := by
    exact_mod_cast h4
  have h7 := (Rat.cast_le (K := ℝ)).2 h6
  push_cast at h7
  exact h7

end Final

section Main

variable {k : ℕ}

theorem card_padicSet_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (hk1 : 1 ≤ k) (P : ℕ) (X : ℤ) :
    ((vinoPadicSet k p P X).card : ℝ) ≤ (P : ℝ) ^ k *
      ((k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) := by
  classical
  have hq : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  let B : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Ioc X (X + P)
  let ψ1 : (Fin (k + k) → ℤ) → (Fin k → ℤ) := fun x r => x (Fin.castAdd k r)
  let ψ2 : (Fin (k + k) → ℤ) → (Fin k → ℤ) := fun x r => x (Fin.natAdd k r)
  have hmemS : ∀ x ∈ vinoPadicSet k p P X, (∀ i, x i ∈ Ioc X (X + P)) ∧
      (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ ψ1 x r - ψ1 x s) ∧
      ∀ m ∈ Icc 1 k, (p : ℤ) ^ m ∣ ∑ r, ψ1 x r ^ m - ∑ r, ψ2 x r ^ m := by
    intro x hx
    simp only [vinoPadicSet, mem_filter, Fintype.mem_piFinset] at hx
    refine ⟨hx.1, hx.2.1, fun m hm => ?_⟩
    have := hx.2.2 m hm
    rwa [sum_sub_distrib] at this
  have hB : B.card = P ^ k := by simp [B, Fintype.card_piFinset]
  have hbound : ((k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) *
      ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) ≥ 0 := by positivity
  have h1 : ((vinoPadicSet k p P X).card : ℝ) ≤ B.card * ((k.factorial : ℝ) *
      (p : ℝ) ^ (∑ i ∈ range k, i) * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) := by
    refine card_le_card_mul_real (f := ψ2) (t := B) ?_ ?_
    · intro x hx
      simp only [B, Fintype.mem_piFinset]
      intro r
      exact (hmemS x hx).1 _
    · intro v hv
      have hlev : ((((vinoPadicSet k p P X).filter fun x => ψ2 x = v).card : ℕ) : ℝ) ≤
          (level k p (fun m => ∑ r, v r ^ m) k).card * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by
        refine card_le_card_mul_real (f := fun x r => ψ1 x r % (p : ℤ) ^ k)
          (t := level k p (fun m => ∑ r, v r ^ m) k) ?_ ?_
        · intro x hx
          rw [mem_filter] at hx
          have hm := hmemS x hx.1
          refine emod_mem_level' hp.pos (by omega) hm.2.1 fun m hm' => ?_
          have := hm.2.2 m hm'
          have hv' : ψ2 x = v := hx.2
          rw [hv'] at this
          rw [mem_Icc] at hm'
          rwa [min_eq_left hm'.2]
        · intro c hc
          have hinj : ((((vinoPadicSet k p P X).filter fun x => ψ2 x = v).filter
              fun x => (fun r => ψ1 x r % (p : ℤ) ^ k) = c).card : ℕ) ≤
              (Fintype.piFinset fun r : Fin k =>
                (Ioc X (X + P)).filter fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card := by
            refine card_le_card_of_injOn ψ1 ?_ ?_
            · intro x hx
              rw [Finset.mem_coe, mem_filter, mem_filter] at hx
              rw [Finset.mem_coe, Fintype.mem_piFinset]
              intro r
              rw [mem_filter]
              refine ⟨(hmemS x hx.1.1).1 _, ?_⟩
              have := congrFun hx.2 r
              rw [← this]
              exact (Int.mod_modEq _ _).symm
            · intro x hx y hy hxy
              rw [Finset.mem_coe, mem_filter, mem_filter] at hx hy
              have hx2 : ψ2 x = ψ2 y := hx.1.2.trans hy.1.2.symm
              funext i
              induction i using Fin.addCases with
              | left r => exact congrFun hxy r
              | right r => exact congrFun hx2 r
          have hprod : ((Fintype.piFinset fun r : Fin k =>
              (Ioc X (X + P)).filter fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card : ℝ) ≤
              ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by
            rw [Fintype.card_piFinset]
            push_cast
            calc ∏ r : Fin k, (((Ioc X (X + P)).filter
                  fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card : ℝ)
                ≤ ∏ _r : Fin k, ((P : ℝ) / (p : ℝ) ^ k + 1) := by
                  refine prod_le_prod₀ (fun _ _ => by positivity) fun r _ => ?_
                  have := card_filter_modEq_le X P hq (c r)
                  push_cast at this
                  exact this
              _ = ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by simp
          exact (Nat.cast_le.2 hinj).trans hprod
      have hlc : ((level k p (fun m => ∑ r, v r ^ m) k).card : ℝ) ≤
          (k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) := by
        exact_mod_cast level_card_le hp hkp _ hk1 le_rfl
      calc _ ≤ _ := hlev
        _ ≤ _ := mul_le_mul_of_nonneg_right hlc (by positivity)
  rw [hB] at h1
  simpa using h1

theorem exponent_identity {k : ℕ} (hk1 : 1 ≤ k) :
    (∑ i ∈ range k, i) + k * (k + 1) / 2 = k * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := Finset.sum_range_id_mul_two (j + 1)
  have h2 : (j + 1) * (j + 1 + 1) / 2 = ∑ i ∈ range (j + 1), i + (j + 1) := by
    rw [Finset.sum_range_id]
    have : (j + 1) * (j + 1 - 1) = (j + 1) * j := rfl
    rw [this]
    have h3 : (j + 1) * (j + 1 + 1) = (j + 1) * j + 2 * (j + 1) := by ring
    rw [h3, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  rw [h2]
  simp only [Nat.add_sub_cancel] at h1
  nlinarith

end Main
end VinoPadic

theorem vino_padic : VinoPadic := by
  intro k p P X hp hkp
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have : (vinoPadicSet 0 p P X).card ≤ 1 := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      simp
    have h' : ((vinoPadicSet 0 p P X).card : ℝ) ≤ 1 := by exact_mod_cast this
    simpa using h'
  · refine (VinoPadic.card_padicSet_le hp hkp hk1 P X).trans (le_of_eq ?_)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hident := VinoPadic.exponent_identity hk1
    have hpow : (p : ℝ) ^ (k * k) =
        (p : ℝ) ^ (∑ i ∈ Finset.range k, i) * (p : ℝ) ^ (k * (k + 1) / 2) := by
      rw [← hident, pow_add]
    have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
    have h4 : ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k = ((p : ℝ) ^ k + P) ^ k / (p : ℝ) ^ (k * k) := by
      rw [pow_mul, ← div_pow, div_add_one hpk.ne', add_comm]
    rw [h4, hpow]
    field_simp

end Singmaster

end
