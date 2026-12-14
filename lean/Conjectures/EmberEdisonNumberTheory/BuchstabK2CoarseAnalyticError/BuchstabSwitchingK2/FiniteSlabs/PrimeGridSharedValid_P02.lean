import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridTailCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSharedValid_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PrimeGridSharedValid (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open BuchstabSwitchingK2.SmoothExplicitFormula

open BuchstabSwitchingK2.TailPureGRH

set_option maxHeartbeats 600000 in
private lemma sum_primesIoc_inv_le_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {A B : ℕ}
    (hA : 178000000 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
        (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
        (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
    simp only [primesIoc, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty,
      div_self hlogA.ne', Real.log_one, zero_add]
    positivity
  set A1 : ℕ := A + 1
  have hA1_le_B : A1 ≤ B := by lia
  set H1 : ℕ := Nat.floor ((11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ))
  set H2 : ℕ := Nat.floor ((11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ))
  have hA_ge : (178000000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hA1_ge : (178000001 : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast (show 178000001 ≤ A1 by lia)
  have hB_ge : (178000001 : ℝ) ≤ (B : ℝ) := hA1_ge.trans (by exact_mod_cast hA1_le_B)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hA1_pos : (0 : ℝ) < (A1 : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hH1_bounds : (109 / 100 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ) ≤ (H1 : ℝ) ∧
      (H1 : ℝ) ≤ (11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (A1 : ℝ))
    exact ⟨by dsimp [H1]; linarith, by dsimp [H1]; exact hfl⟩
  have hH2_bounds : (109 / 100 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) ≤ (H2 : ℝ) ∧
      (H2 : ℝ) ≤ (11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (B : ℝ))
    exact ⟨by dsimp [H2]; linarith, by dsimp [H2]; exact hfl⟩
  have hH1_pos : 1 ≤ H1 := by
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (A1 : ℝ))
    exact_mod_cast (show (1 : ℝ) ≤ (H1 : ℝ) by linarith [hH1_bounds.1])
  have hH2_pos : 1 ≤ H2 := by
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (B : ℝ))
    exact_mod_cast (show (1 : ℝ) ≤ (H2 : ℝ) by linarith [hH2_bounds.1])
  have hH1_le_frac : (H1 : ℝ) ≤ (1 / 100 : ℝ) * (A1 : ℝ) := by
    linarith [hH1_bounds.2, rpow_three_quarters_le_frac (by linarith : (178000000 : ℝ) ≤ (A1 : ℝ))]
  have hH2_le_frac : (H2 : ℝ) ≤ (1 / 100 : ℝ) * (B : ℝ) := by
    linarith [hH2_bounds.2, rpow_three_quarters_le_frac (by linarith : (178000000 : ℝ) ≤ (B : ℝ))]
  have hH1_lt : H1 < A1 := by exact_mod_cast (show (H1 : ℝ) < (A1 : ℝ) by linarith)
  set A₀ : ℕ := A1 - H1
  set B₁ : ℕ := B + H2
  have hA0_lt : A₀ < A1 := by dsimp [A₀]; lia
  have hB_lt : B < B₁ := by dsimp [B₁]; lia
  have hA0_sub : A1 - A₀ = H1 := by dsimp [A₀]; lia
  have hB1_sub : B₁ - B = H2 := by dsimp [B₁]; lia
  have hA0_ge99 : (99 / 100 : ℝ) * (A1 : ℝ) ≤ (A₀ : ℝ) := by
    dsimp [A₀]; rw [Nat.cast_sub hH1_lt.le]; linarith
  have hA0_ge17e7 : (175000000 : ℝ) ≤ (A₀ : ℝ) := by linarith
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := by linarith
  have hA0_ge10 : 10 ≤ A₀ := by exact_mod_cast (show (10 : ℝ) ≤ (A₀ : ℝ) by linarith)
  have hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ) := by
    have he11 := exp_11_le_60000
    rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith only [he11, hA0_ge17e7]

  let τ := trapezoidWeight A₀ A1 B B₁
  have hprime_le_trap : ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) ≤
      ∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    have hsub : primesIoc A B ⊆ Finset.Icc A₀ B₁ := by
      intro p hp; rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩
    calc ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)
        = ∑ p ∈ primesIoc A B, τ p * (ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ))) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
          rcases Finset.mem_Ioc.mp hI with ⟨hpA, hpB⟩
          have hτ1 : τ p = 1 := trapezoidWeight_eq_one hA0_lt (by lia) hpB
          rw [hτ1, one_mul, ArithmeticFunction.vonMangoldt_apply_prime hpr]
          have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
          field_simp [hlp, hp0]
      _ ≤ ∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; lia)
          exact mul_nonneg (trapezoidWeight_bounds hA0_lt hA1_le_B hB_lt m).1
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))

  have hmain_le : ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
        ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
        ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) +
        1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by
    have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
    have hlogA0m1_pos : 0 < Real.log ((A₀ - 1 : ℕ) : ℝ) :=
      Real.log_pos (by rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith)

    have hpart : ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
        (∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ))) +
        (∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))) +
        (∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))) := by
      have h1' : Finset.Icc A₀ B₁ = {A₀} ∪ (Finset.Ioo A₀ A1 ∪ (Finset.Ioc A B ∪ (Finset.Ioo B B₁ ∪ {B₁}))) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo, Finset.mem_Ioc,
          Finset.mem_singleton]; lia
      rw [h1']
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_singleton] at hm; subst hm; simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc, Finset.mem_singleton]; lia)]
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_Ioo] at hm; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioo, Finset.mem_singleton]; lia)]
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_Ioc] at hm; simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_singleton]; lia)]
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_Ioo] at hm; simp only [Finset.mem_singleton]; lia)]
      have h0A : τ A₀ / ((A₀ : ℝ) * Real.log (A₀ : ℝ)) = 0 := by dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_div]
      have h0B : τ B₁ / ((B₁ : ℝ) * Real.log (B₁ : ℝ)) = 0 := by dsimp [τ]; rw [trapezoidWeight_zero_of_ge hA0_lt hA1_le_B hB_lt le_rfl, zero_div]
      have hmid : ∑ m ∈ Finset.Ioc A B, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
          ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        dsimp [τ]
        rw [trapezoidWeight_eq_one hA0_lt (by have := (Finset.mem_Ioc.mp hm).1; lia) (Finset.mem_Ioc.mp hm).2]
      simp only [Finset.sum_singleton, h0A, h0B, zero_add, add_zero, hmid]
      ring
    rw [hpart]

    have hmid_ub : ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
      sum_Ioc_invNLogSh_le_log_log (by lia) hAB

    have hL_ub : ∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
        ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      have h1' : ∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
          (1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) * ∑ m ∈ Finset.Ioo A₀ A1, τ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmA0 : A₀ < m := (Finset.mem_Ioo.mp hm).1
        have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds hA0_lt hA1_le_B hB_lt m).1
        have hinv : 1 / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hA0_pos hlogA0m1_pos)
            (mul_le_mul (by exact_mod_cast hmA0.le)
              (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
                (by exact_mod_cast (show A₀ - 1 ≤ m by lia))) hlogA0m1_pos.le (by positivity))
        calc τ m / ((m : ℝ) * Real.log (m : ℝ))
            = (1 / ((m : ℝ) * Real.log (m : ℝ))) * τ m := by ring
          _ ≤ (1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) * τ m :=
              mul_le_mul_of_nonneg_right hinv hτ_nn
      have hsum_τ : ∑ m ∈ Finset.Ioo A₀ A1, τ m ≤ (H1 : ℝ) / 2 := by
        have hbij : ∑ m ∈ Finset.Ioo A₀ A1, τ m = ∑ j ∈ Finset.range H1, ((j : ℝ) / (H1 : ℝ)) := by
          have h1'' : ∑ j ∈ Finset.range H1, ((j : ℝ) / (H1 : ℝ)) =
              ∑ j ∈ Finset.Ioo 0 H1, ((j : ℝ) / (H1 : ℝ)) := by
            have hsub : Finset.Ioo 0 H1 ⊆ Finset.range H1 := fun j hj => Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
            refine (Finset.sum_subset_zero_on_sdiff hsub (fun j hj => ?_) (fun _ _ => rfl)).symm
            rcases Finset.mem_sdiff.mp hj with ⟨h1j, h2j⟩
            have hj0 : j = 0 := by by_contra hne; exact h2j (Finset.mem_Ioo.mpr ⟨by lia, Finset.mem_range.mp h1j⟩)
            subst hj0; simp
          rw [h1'']
          refine Finset.sum_bij (fun m _ => m - A₀) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩; exact Finset.mem_Ioo.mpr ⟨by lia, by lia⟩
          · intro m₁ hm₁ m₂ hm₂ heq; have h1m := (Finset.mem_Ioo.mp hm₁).1; have h2m := (Finset.mem_Ioo.mp hm₂).1; lia
          · intro j hj; rcases Finset.mem_Ioo.mp hj with ⟨h1j, h2j⟩; exact ⟨A₀ + j, Finset.mem_Ioo.mpr ⟨by lia, by lia⟩, by lia⟩
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩
            dsimp [τ]; unfold trapezoidWeight
            simp only [show ¬ m ≤ A₀ by lia, h2m, ↓reduceIte, hA0_sub]
        rw [hbij]; exact sum_range_div_le_half hH1_pos
      calc ∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ))
          ≤ (1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) * ((H1 : ℝ) / 2) :=
            h1'.trans (mul_le_mul_of_nonneg_left hsum_τ (by positivity))
        _ = ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) := by ring

    have hR_ub : ∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
        ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) := by
      have h1' : ∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
          (1 / ((B : ℝ) * Real.log (B : ℝ))) * ∑ m ∈ Finset.Ioo B B₁, τ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmB : B < m := (Finset.mem_Ioo.mp hm).1
        have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds hA0_lt hA1_le_B hB_lt m).1
        have hinv : 1 / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((B : ℝ) * Real.log (B : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hB_pos hlogB_pos)
            (mul_le_mul (by exact_mod_cast hmB.le)
              (Real.log_le_log hB_pos (by exact_mod_cast hmB.le)) hlogB_pos.le (by positivity))
        calc τ m / ((m : ℝ) * Real.log (m : ℝ))
            = (1 / ((m : ℝ) * Real.log (m : ℝ))) * τ m := by ring
          _ ≤ (1 / ((B : ℝ) * Real.log (B : ℝ))) * τ m :=
              mul_le_mul_of_nonneg_right hinv hτ_nn
      have hsum_τ : ∑ m ∈ Finset.Ioo B B₁, τ m ≤ (H2 : ℝ) / 2 := by
        have hbij : ∑ m ∈ Finset.Ioo B B₁, τ m = ∑ j ∈ Finset.range H2, ((j : ℝ) / (H2 : ℝ)) := by
          have h1'' : ∑ j ∈ Finset.range H2, ((j : ℝ) / (H2 : ℝ)) =
              ∑ j ∈ Finset.Ioo 0 H2, ((j : ℝ) / (H2 : ℝ)) := by
            have hsub : Finset.Ioo 0 H2 ⊆ Finset.range H2 := fun j hj => Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
            refine (Finset.sum_subset_zero_on_sdiff hsub (fun j hj => ?_) (fun _ _ => rfl)).symm
            rcases Finset.mem_sdiff.mp hj with ⟨h1j, h2j⟩
            have hj0 : j = 0 := by by_contra hne; exact h2j (Finset.mem_Ioo.mpr ⟨by lia, Finset.mem_range.mp h1j⟩)
            subst hj0; simp
          rw [h1'']
          refine Finset.sum_bij (fun m _ => B₁ - m) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩; exact Finset.mem_Ioo.mpr ⟨by lia, by lia⟩
          · intro m₁ hm₁ m₂ hm₂ heq; have h1m := (Finset.mem_Ioo.mp hm₁).2; have h2m := (Finset.mem_Ioo.mp hm₂).2; lia
          · intro j hj; rcases Finset.mem_Ioo.mp hj with ⟨h1j, h2j⟩; exact ⟨B₁ - j, Finset.mem_Ioo.mpr ⟨by lia, by lia⟩, by lia⟩
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩
            dsimp [τ]; unfold trapezoidWeight
            simp only [show ¬ m ≤ A₀ by lia, show ¬ m < A1 by lia, show ¬ m ≤ B by lia, h2m, ↓reduceIte, hB1_sub]
        rw [hbij]; exact sum_range_div_le_half hH2_pos
      calc ∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))
          ≤ (1 / ((B : ℝ) * Real.log (B : ℝ))) * ((H2 : ℝ) / 2) :=
            h1'.trans (mul_le_mul_of_nonneg_left hsum_τ (by positivity))
        _ = ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) := by ring
    have hpos_extra : 0 ≤ 1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by positivity
    linarith

  have htrap := (abs_le.mp (abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh hGRH hA0_lt hA1_le_B hB_lt hexp11)).2
  have hlogA_ge18 : (18 : ℝ) ≤ Real.log (A : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 18) (exp_18_le_178000000.trans hA_ge)
  have hlogB_ge18 : (18 : ℝ) ≤ Real.log (B : ℝ) := hlogA_ge18.trans (Real.log_le_log hA_pos (by exact_mod_cast hAB))
  have hlogA0m1_ge : (998 / 1000 : ℝ) * Real.log (A : ℝ) ≤ Real.log ((A₀ - 1 : ℕ) : ℝ) := by
    have hratio : (98 / 100 : ℝ) * (A : ℝ) ≤ ((A₀ - 1 : ℕ) : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith
    have hl := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) hA_pos.ne'] at hl
    have hlog98 : -(21 / 1000 : ℝ) ≤ Real.log (98 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 98 by norm_num)
      have hneg : Real.log (98 / 100 : ℝ) = -Real.log (100 / 98 : ℝ) := by rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hL0_pos : 0 < Real.log ((A₀ - 1 : ℕ) : ℝ) := by linarith
  have hA1_rpow : (A1 : ℝ) ^ (3 / 4 : ℝ) ≤ (1001 / 1000 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
    have h1' : (A1 : ℝ) ≤ (1001 / 1000 : ℝ) * (A : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      linarith
    have h2' := Real.rpow_le_rpow hA1_pos.le h1' (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.mul_rpow (by norm_num) hA_pos.le] at h2'
    have h3' : (1001 / 1000 : ℝ) ^ (3 / 4 : ℝ) ≤ 1001 / 1000 := by
      refine rpow_le_of_pow_le_sh (n := 4) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast ((1001 / 1000 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h2'.trans (mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg hA_pos.le _))
  have hE0_le : (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ)) ≤
      (304 / 1000 : ℝ) / Real.sqrt (A : ℝ) := by
    have h1' := grh_E_rel_le hA0_ge17e7
    have hs_ratio : (994 / 1000 : ℝ) * Real.sqrt (A : ℝ) ≤ Real.sqrt (A₀ : ℝ) := by
      have h99 : (99 / 100 : ℝ) * (A : ℝ) ≤ (A₀ : ℝ) := by
        have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
        linarith
      have hsq := Real.sqrt_le_sqrt h99
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (994 / 1000 : ℝ) ≤ Real.sqrt (99 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    calc (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
        ≤ (302 / 1000 : ℝ) / Real.sqrt (A₀ : ℝ) := h1'
      _ ≤ (302 / 1000 : ℝ) / ((994 / 1000 : ℝ) * Real.sqrt (A : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ratio
      _ ≤ (304 / 1000 : ℝ) / Real.sqrt (A : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hA_pos)]
          linarith only [Real.sqrt_pos.mpr hA_pos]
  have hEB_le : (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ)) ≤
      (302 / 1000 : ℝ) / Real.sqrt (B : ℝ) := grh_E_rel_le (by linarith)
  have hAq_mul : (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) = (A : ℝ) := by
    rw [← Real.rpow_add hA_pos]; norm_num
  have hBq_mul : (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) = (B : ℝ) := by
    rw [← Real.rpow_add hB_pos]; norm_num
  have hAq_sqrt : (A : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (A : ℝ) = (A : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
  have hBq_sqrt : (B : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
  set DA : ℝ := (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)
  set DB : ℝ := (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)
  have hDA_pos : 0 < DA := mul_pos (Real.rpow_pos_of_pos hA_pos _) (by linarith)
  have hDB_pos : 0 < DB := mul_pos (Real.rpow_pos_of_pos hB_pos _) (by linarith)

  have ht1 : ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) ≤ (56 / 100 : ℝ) / DA := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]
    have hnum : (H1 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) ≤ (1102 / 1000 : ℝ) * (A : ℝ) := by
      have h1' : (H1 : ℝ) ≤ (11 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) :=
        hH1_bounds.2.trans (mul_le_mul_of_nonneg_left hA1_rpow (by norm_num))
      have h2' := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hA_pos.le (1 / 4 : ℝ))
      have hcomm : (11 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) * (A : ℝ) ^ (1 / 4 : ℝ) =
          (11011 / 10000 : ℝ) * ((A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) := by ring
      rw [hcomm, hAq_mul] at h2'; linarith
    have hden : (99 / 100 : ℝ) * (A : ℝ) ≤ (A₀ : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      linarith
    have hprod_den : (99 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) * Real.log (A : ℝ)) ≤
        (A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul hden hlogA0m1_ge (by positivity) hA0_pos.le
      linarith
    dsimp [DA]
    have hmulL : (H1 : ℝ) * ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) =
        ((H1 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ)) * Real.log (A : ℝ) := by ring
    rw [hmulL]
    have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
    nlinarith only [hnum, hprod_den, hlogA_pos']
  have ht2 : ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) ≤ (55 / 100 : ℝ) / DB := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDB_pos]
    dsimp [DB]
    have h1' := mul_le_mul_of_nonneg_right hH2_bounds.2 (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
    have hcomm : (11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) =
        (11 / 10 : ℝ) * ((B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ)) := by ring
    rw [hcomm, hBq_mul] at h1'
    have hlogB_pos' : (0 : ℝ) < Real.log (B : ℝ) := by linarith only [hlogB_ge18]
    nlinarith only [h1', hlogB_pos']
  have ht3 : 1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) ≤ (1 / 100 : ℝ) / DA := by
    rw [div_le_div_iff₀ (by positivity) hDA_pos]
    have hq_le : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (A : ℝ) := by
      have h34 := rpow_three_quarters_ge_1500000 hA_ge
      nlinarith only [h34, hAq_mul, Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)]
    have hden : (99 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) * Real.log (A : ℝ)) ≤
        (A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      have h99 : (99 / 100 : ℝ) * (A : ℝ) ≤ (A₀ : ℝ) := by
        have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
        linarith
      linarith [mul_le_mul h99 hlogA0m1_ge (by positivity) hA0_pos.le]
    have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
    dsimp [DA]; nlinarith only [hq_le, hden, hlogA_pos']
  have ht4 : ((3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))) *
      (((A₀ : ℝ) + (A1 : ℝ)) / (((A1 - A₀ : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) ≤ (57 / 100 : ℝ) / DA := by
    rw [hA0_sub]
    have hsumA : (A₀ : ℝ) + (A1 : ℝ) ≤ (2001 / 1000 : ℝ) * (A : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      have hA0_le : (A₀ : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast hA0_lt.le
      linarith
    have hH1_loA : (109 / 100 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) ≤ (H1 : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast (show A ≤ A1 by lia)) (by norm_num))
        (by norm_num)).trans hH1_bounds.1
    have hprod_ge : (109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)) ≤
        (H1 : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hH1_loA hlogA0m1_ge (by positivity) (Nat.cast_nonneg H1)]
    have hfrac : ((A₀ : ℝ) + (A1 : ℝ)) / ((H1 : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) ≤
        ((2001 / 1000 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ))) :=
      div_le_div₀ (by positivity) hsumA (by positivity) hprod_ge
    calc _ ≤ ((304 / 1000 : ℝ) / Real.sqrt (A : ℝ)) *
            (((2001 / 1000 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)))) :=
          mul_le_mul hE0_le hfrac (by positivity) (by positivity)
      _ = ((304 / 1000 : ℝ) * (2001 / 1000 : ℝ) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ))) / DA := by
          dsimp [DA]
          have hA_mul : (A : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (A : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hA_pos.le (by norm_num), ← Real.rpow_add hA_pos]; norm_num
          have hs_ne : Real.sqrt (A : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          have hq_ne : (A : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
          have h3_ne : (A : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
          have hl_ne : Real.log (A : ℝ) ≠ 0 := by linarith
          field_simp [hs_ne, hq_ne, h3_ne, hl_ne]
          exact hA_mul
      _ ≤ (57 / 100 : ℝ) / DA := div_le_div_of_nonneg_right (by norm_num) hDA_pos.le
  have ht5 : ((3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ))) *
      (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) ≤ (57 / 100 : ℝ) / DB := by
    rw [hB1_sub]
    have hsumB : (B : ℝ) + (B₁ : ℝ) ≤ (201 / 100 : ℝ) * (B : ℝ) := by
      have hB1_eq : (B₁ : ℝ) = (B : ℝ) + (H2 : ℝ) := by dsimp [B₁]; push_cast; ring
      linarith
    have hfrac : ((B : ℝ) + (B₁ : ℝ)) / ((H2 : ℝ) * Real.log (B : ℝ)) ≤
        ((201 / 100 : ℝ) * (B : ℝ)) / ((109 / 100 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) * Real.log (B : ℝ)) :=
      div_le_div₀ (by positivity) hsumB (by positivity)
        (mul_le_mul_of_nonneg_right hH2_bounds.1 (by linarith))
    calc _ ≤ ((302 / 1000 : ℝ) / Real.sqrt (B : ℝ)) *
            (((201 / 100 : ℝ) * (B : ℝ)) / ((109 / 100 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) * Real.log (B : ℝ))) :=
          mul_le_mul hEB_le hfrac (by positivity) (by positivity)
      _ = ((302 / 1000 : ℝ) * (201 / 100 : ℝ) / (109 / 100 : ℝ)) / DB := by
          dsimp [DB]
          have hB_mul : (B : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (B : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hB_pos.le (by norm_num), ← Real.rpow_add hB_pos]; norm_num
          have hs_ne : Real.sqrt (B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          have hq_ne : (B : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
          have h3_ne : (B : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
          have hl_ne : Real.log (B : ℝ) ≠ 0 := by linarith
          field_simp [hs_ne, hq_ne, h3_ne, hl_ne]
          exact hB_mul
      _ ≤ (57 / 100 : ℝ) / DB := div_le_div_of_nonneg_right (by norm_num) hDB_pos.le
  have ht6 : (4 * ((A1 : ℝ) / (A₀ : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ)))) /
      Real.log ((A₀ - 1 : ℕ) : ℝ) ≤ (2 / 100 : ℝ) / DA := by
    have hrat : (A1 : ℝ) / (A₀ : ℝ) ≤ 102 / 100 := by rw [div_le_iff₀ hA0_pos]; linarith
    have hqA := rpow_quarter_ge_115 hA_ge
    have hsqA : Real.sqrt (A : ℝ) = (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
    have hnum : 4 * ((A1 : ℝ) / (A₀ : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((304 / 1000 : ℝ) / Real.sqrt (A : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hE0_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (304 / 1000) : ℝ) / Real.sqrt (A : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (A : ℝ)) / ((998 / 1000 : ℝ) * Real.log (A : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogA0m1_ge
      _ ≤ (2 / 100 : ℝ) / DA := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]
          have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos'
          dsimp [DA]; rw [hsqA]
          nlinarith only [hqA, hql]
  have ht7 : (4 * ((B₁ : ℝ) / (B : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ)))) /
      Real.log (B : ℝ) ≤ (2 / 100 : ℝ) / DB := by
    have hrat : (B₁ : ℝ) / (B : ℝ) ≤ 102 / 100 := by
      have hB1_eq : (B₁ : ℝ) = (B : ℝ) + (H2 : ℝ) := by dsimp [B₁]; push_cast; ring
      rw [div_le_iff₀ hB_pos]; linarith
    have hqB := rpow_quarter_ge_115 (by linarith : (178000000 : ℝ) ≤ (B : ℝ))
    have hsqB : Real.sqrt (B : ℝ) = (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
    have hnum : 4 * ((B₁ : ℝ) / (B : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (B : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((302 / 1000 : ℝ) / Real.sqrt (B : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hEB_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (302 / 1000) : ℝ) / Real.sqrt (B : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (B : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (B : ℝ)) / Real.log (B : ℝ) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ (2 / 100 : ℝ) / DB := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDB_pos]
          have hlogB_pos' : (0 : ℝ) < Real.log (B : ℝ) := by linarith only [hlogB_ge18]
          have hql : (0 : ℝ) < (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)) hlogB_pos'
          dsimp [DB]; rw [hsqB]
          nlinarith only [hqB, hql]
  have ht8 : (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
      (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) ≤ (4 / 100 : ℝ) / DA := by
    have hC_le : 6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ)) ≤ 182 / 100 := by
      have hs : (13200 : ℝ) ≤ Real.sqrt (A₀ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hA0_pos.le]; linarith only [hA0_ge17e7]
      have h1' : 25 / Real.sqrt (A₀ : ℝ) ≤ 2 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2' : 24 / (A₀ : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hA0_pos]; linarith
      linarith
    have hs2_ge : (98 / 100 : ℝ) * Real.sqrt (A : ℝ) ≤ Real.sqrt ((A₀ - 2 : ℕ) : ℝ) := by
      have h97 : (97 / 100 : ℝ) * (A : ℝ) ≤ ((A₀ - 2 : ℕ) : ℝ) := by
        have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
        rw [Nat.cast_sub (by lia)]; push_cast; linarith
      have hsq := Real.sqrt_le_sqrt h97
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (98 / 100 : ℝ) ≤ Real.sqrt (97 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    have hqA := rpow_quarter_ge_115 hA_ge
    have hsqA : Real.sqrt (A : ℝ) = (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
    have hden_ge : (98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) ≤
        Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hs2_ge hlogA0m1_ge (by positivity) (Real.sqrt_nonneg _)]
    calc _ ≤ (182 / 100 : ℝ) / ((98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ))) :=
          div_le_div₀ (by norm_num) hC_le (by positivity) hden_ge
      _ ≤ (4 / 100 : ℝ) / DA := by
          rw [div_le_div_iff₀ (by positivity) hDA_pos]
          have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos'
          dsimp [DA]; rw [hsqA]
          nlinarith only [hqA, hql]
  have hsumA_tot : (56 / 100 : ℝ) / DA + (1 / 100 : ℝ) / DA + (57 / 100 : ℝ) / DA +
      (2 / 100 : ℝ) / DA + (4 / 100 : ℝ) / DA = (12 / 10 : ℝ) / DA := by ring
  have hsumB_tot : (55 / 100 : ℝ) / DB + (57 / 100 : ℝ) / DB + (2 / 100 : ℝ) / DB ≤ (12 / 10 : ℝ) / DB := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hDB_pos.le
  linarith only [hprime_le_trap, hmain_le, htrap, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, hsumA_tot, hsumB_tot]

set_option maxHeartbeats 600000 in
private lemma sum_primesIoc_inv_ge_wide_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {A C : ℕ}
    (hA : 178000000 ≤ A) (hAC : 2 * A ≤ C) :
    Real.log (Real.log (C : ℝ) / Real.log (A : ℝ)) -
        (29 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) -
        (18 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) ≤
      ∑ p ∈ primesIoc A C, (1 : ℝ) / (p : ℝ) := by
  set H1 : ℕ := Nat.floor ((11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ))
  set H2 : ℕ := Nat.floor ((11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ))
  have hA_ge : (178000000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hC_ge : (356000000 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 356000000 ≤ C by lia)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  have hH1_bounds : (109 / 100 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) ≤ (H1 : ℝ) ∧
      (H1 : ℝ) ≤ (11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 hA_ge
    exact ⟨by dsimp [H1]; linarith, by dsimp [H1]; exact hfl⟩
  have hH2_bounds : (109 / 100 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) ≤ (H2 : ℝ) ∧
      (H2 : ℝ) ≤ (11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (C : ℝ))
    exact ⟨by dsimp [H2]; linarith, by dsimp [H2]; exact hfl⟩
  have hH1_pos : 1 ≤ H1 := by
    have h34 := rpow_three_quarters_ge_1500000 hA_ge
    exact_mod_cast (show (1 : ℝ) ≤ (H1 : ℝ) by linarith [hH1_bounds.1])
  have hH2_pos : 1 ≤ H2 := by
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (C : ℝ))
    exact_mod_cast (show (1 : ℝ) ≤ (H2 : ℝ) by linarith [hH2_bounds.1])
  have hH1_le_frac : (H1 : ℝ) ≤ (1 / 100 : ℝ) * (A : ℝ) := by linarith [hH1_bounds.2, rpow_three_quarters_le_frac hA_ge]
  have hH2_le_frac : (H2 : ℝ) ≤ (1 / 100 : ℝ) * (C : ℝ) := by linarith [hH2_bounds.2, rpow_three_quarters_le_frac (by linarith : (178000000 : ℝ) ≤ (C : ℝ))]
  set A₁ : ℕ := A + H1
  set C₀ : ℕ := C - H2
  have h1 : A < A₁ := by dsimp [A₁]; lia
  have h3 : C₀ < C := by
    have : (H2 : ℝ) < (C : ℝ) := by linarith
    have : H2 < C := by exact_mod_cast this
    dsimp [C₀]; lia
  have hC0_ge99 : (99 / 100 : ℝ) * (C : ℝ) ≤ (C₀ : ℝ) := by
    dsimp [C₀]; rw [Nat.cast_sub (by exact_mod_cast (show (H2 : ℝ) ≤ (C : ℝ) by linarith))]; linarith
  have hC0_pos : (0 : ℝ) < (C₀ : ℝ) := by linarith
  have h2 : A₁ ≤ C₀ := by
    have hAC_R : 2 * (A : ℝ) ≤ (C : ℝ) := by exact_mod_cast hAC
    have hA1_R : (A₁ : ℝ) ≤ (101 / 100 : ℝ) * (A : ℝ) := by dsimp [A₁]; push_cast; linarith
    exact_mod_cast (show (A₁ : ℝ) ≤ (C₀ : ℝ) by linarith)
  have hexp11 : Real.exp 11 ≤ ((A - 1 : ℕ) : ℝ) := by
    have he11 := exp_11_le_60000
    rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith only [he11, hA_ge]
  let τ := trapezoidWeight A A₁ C₀ C
  have htrap_le_prime : ∑ p ∈ (Finset.Icc A C).filter Nat.Prime, τ p / (p : ℝ) ≤
      ∑ p ∈ primesIoc A C, (1 : ℝ) / (p : ℝ) := by
    have h1' : ∑ p ∈ (Finset.Icc A C).filter Nat.Prime, τ p / (p : ℝ) =
        ∑ p ∈ primesIoc A C, τ p / (p : ℝ) := by
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hI).1.le, (Finset.mem_Ioc.mp hI).2⟩, hpr⟩
      · intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hI, hpr⟩
        have hpA : p = A := by
          by_contra hne
          exact hp2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; lia, (Finset.mem_Icc.mp hI).2⟩, hpr⟩)
        subst hpA; dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_div]
    rw [h1']
    refine Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (trapezoidWeight_bounds h1 h2 h3 p).2 (Nat.cast_nonneg p)
  have hlogA_ge18 : (18 : ℝ) ≤ Real.log (A : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 18) (exp_18_le_178000000.trans hA_ge)
  have hlogC_ge18 : (18 : ℝ) ≤ Real.log (C : ℝ) := hlogA_ge18.trans (Real.log_le_log hA_pos (by exact_mod_cast (show A ≤ C by lia)))
  have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
  have hlogC_pos : 0 < Real.log (C : ℝ) := by linarith
  have hlogAm1_ge : (998 / 1000 : ℝ) * Real.log (A : ℝ) ≤ Real.log ((A - 1 : ℕ) : ℝ) := by
    have hratio : (98 / 100 : ℝ) * (A : ℝ) ≤ ((A - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith
    have hl := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) hA_pos.ne'] at hl
    have hlog98 : -(21 / 1000 : ℝ) ≤ Real.log (98 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 98 by norm_num)
      have hneg : Real.log (98 / 100 : ℝ) = -Real.log (100 / 98 : ℝ) := by rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hlogC0_ge : (998 / 1000 : ℝ) * Real.log (C : ℝ) ≤ Real.log (C₀ : ℝ) := by
    have hl := Real.log_le_log (by positivity) hC0_ge99
    rw [Real.log_mul (by norm_num) hC_pos.ne'] at hl
    have hlog99 : -(11 / 1000 : ℝ) ≤ Real.log (99 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 99 by norm_num)
      have hneg : Real.log (99 / 100 : ℝ) = -Real.log (100 / 99 : ℝ) := by rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hlogC0_pos : 0 < Real.log (C₀ : ℝ) := by linarith
  have hmain_ge : Real.log (Real.log (C : ℝ) / Real.log (A : ℝ)) -
      ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) -
      ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) -
      1 / ((A : ℝ) * Real.log (A : ℝ)) ≤
      ∑ m ∈ Finset.Icc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) := by
    have hge_ioc := sum_Ioc_invNLogSh_ge_log_log (by lia : 3 ≤ A) (by lia : A ≤ C)
    have htau_eq_ioc : ∑ m ∈ Finset.Icc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ioc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) := by
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
      · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1m, h2m⟩; exact Finset.mem_Icc.mpr ⟨h1m.le, h2m⟩
      · intro m hm; rcases Finset.mem_sdiff.mp hm with ⟨h1m, h2m⟩
        have hmA : m = A := by
          by_contra hne; exact h2m (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp h1m).1; lia, (Finset.mem_Icc.mp h1m).2⟩)
        subst hmA; dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_div]
    rw [htau_eq_ioc]
    have hgap : ∑ m ∈ Finset.Ioc A C, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) -
        ∑ m ∈ Finset.Ioc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
        ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) + ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ m ∈ Finset.Ioc A C,
          (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) - τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
          (if m ≤ A₁ then 1 / ((A : ℝ) * Real.log (A : ℝ)) else 0) +
          (if C₀ < m then 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) else 0) := by
        intro m hm
        rcases Finset.mem_Ioc.mp hm with ⟨hmA, hmC⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
        have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds h1 h2 h3 m).1
        by_cases cL : m ≤ A₁
        · have h1' : (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) := by
            calc (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ))
                ≤ 1 / ((m : ℝ) * Real.log (m : ℝ)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) :=
                  one_div_le_one_div_of_le (mul_pos hA_pos hlogA_pos)
                    (mul_le_mul (by exact_mod_cast hmA.le) (Real.log_le_log hA_pos (by exact_mod_cast hmA.le)) hlogA_pos.le hm_pos.le)
          rw [← sub_div]; simp only [cL, ↓reduceIte]
          have : 0 ≤ (if C₀ < m then (1 : ℝ) / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) else 0) := by split_ifs <;> positivity
          linarith
        · by_cases cR : C₀ < m
          · have h1' : (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) := by
              calc (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ))
                  ≤ 1 / ((m : ℝ) * Real.log (m : ℝ)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
                _ ≤ 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) :=
                    one_div_le_one_div_of_le (mul_pos hC0_pos hlogC0_pos)
                      (mul_le_mul (by exact_mod_cast cR.le) (Real.log_le_log hC0_pos (by exact_mod_cast cR.le)) hlogC0_pos.le hm_pos.le)
            rw [← sub_div]; simp only [cL, cR, ↓reduceIte, zero_add]; exact h1'
          · have hτ1 : τ m = 1 := trapezoidWeight_eq_one h1 (by lia) (by lia)
            rw [hτ1, sub_self]; simp only [cL, cR, ↓reduceIte, add_zero, le_rfl]
      calc ∑ m ∈ Finset.Ioc A C, ((1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) - τ m / ((m : ℝ) * Real.log (m : ℝ)))
          ≤ ∑ m ∈ Finset.Ioc A C, ((if m ≤ A₁ then 1 / ((A : ℝ) * Real.log (A : ℝ)) else 0) +
              (if C₀ < m then 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) else 0)) := Finset.sum_le_sum hterm
        _ = (∑ m ∈ (Finset.Ioc A C).filter (· ≤ A₁), (1 : ℝ) / ((A : ℝ) * Real.log (A : ℝ))) +
            (∑ m ∈ (Finset.Ioc A C).filter (C₀ < ·), (1 : ℝ) / ((C₀ : ℝ) * Real.log (C₀ : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        _ ≤ ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) + ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) := by
            have hL_f : (Finset.Ioc A C).filter (· ≤ A₁) = Finset.Ioc A A₁ := by
              ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]; lia
            have hR_f : (Finset.Ioc A C).filter (C₀ < ·) = Finset.Ioc C₀ C := by
              ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]; lia
            rw [hL_f, hR_f, Finset.sum_const, Finset.sum_const, Nat.card_Ioc, Nat.card_Ioc]
            have hs1 : A₁ - A = H1 := by dsimp [A₁]; lia
            have hs2 : C - C₀ = H2 := by dsimp [C₀]; lia
            rw [hs1, hs2, nsmul_eq_mul, nsmul_eq_mul]; ring_nf; exact le_rfl
    linarith
  have herr := (abs_le.mp (abs_sum_trapezoid_prime_inv_sub_main_le_of_grh hGRH h1 h2 h3 hexp11)).1
  have hEA_le := grh_E_rel_le (by linarith : (175000000 : ℝ) ≤ (A : ℝ))
  have hEC0_le : (3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ)) ≤
      (304 / 1000 : ℝ) / Real.sqrt (C : ℝ) := by
    have h1' := grh_E_rel_le (by linarith : (175000000 : ℝ) ≤ (C₀ : ℝ))
    have hs_ratio : (994 / 1000 : ℝ) * Real.sqrt (C : ℝ) ≤ Real.sqrt (C₀ : ℝ) := by
      have hsq := Real.sqrt_le_sqrt hC0_ge99
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (994 / 1000 : ℝ) ≤ Real.sqrt (99 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    calc _ ≤ (302 / 1000 : ℝ) / Real.sqrt (C₀ : ℝ) := h1'
      _ ≤ (302 / 1000 : ℝ) / ((994 / 1000 : ℝ) * Real.sqrt (C : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ratio
      _ ≤ (304 / 1000 : ℝ) / Real.sqrt (C : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hC_pos)]
          linarith only [Real.sqrt_pos.mpr hC_pos]
  set DA : ℝ := (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)
  set DC : ℝ := (C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)
  have hDA_pos : 0 < DA := mul_pos (Real.rpow_pos_of_pos hA_pos _) hlogA_pos
  have hDC_pos : 0 < DC := mul_pos (Real.rpow_pos_of_pos hC_pos _) hlogC_pos
  have hAq_mul : (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) = (A : ℝ) := by rw [← Real.rpow_add hA_pos]; norm_num
  have hCq_mul : (C : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) = (C : ℝ) := by rw [← Real.rpow_add hC_pos]; norm_num
  have hsqA : Real.sqrt (A : ℝ) = (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
  have hsqC : Real.sqrt (C : ℝ) = (C : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hC_pos]; norm_num
  have hqA := rpow_quarter_ge_115 hA_ge
  have hqC := rpow_quarter_ge_115 (by linarith : (178000000 : ℝ) ≤ (C : ℝ))

  have hl1 : ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) ≤ (11 / 10 : ℝ) / DA := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]
    dsimp [DA]
    have h1' := mul_le_mul_of_nonneg_right hH1_bounds.2 (Real.rpow_nonneg hA_pos.le (1 / 4 : ℝ))
    have hc : (11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = (11 / 10 : ℝ) * ((A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) := by ring
    rw [hc, hAq_mul] at h1'; nlinarith only [h1', hlogA_pos]
  have hl2 : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ (1 / 100 : ℝ) / DA := by
    rw [div_le_div_iff₀ (by positivity) hDA_pos]
    have hq_le : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (A : ℝ) := by
      have h34 := rpow_three_quarters_ge_1500000 hA_ge
      nlinarith only [h34, hAq_mul, Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)]
    dsimp [DA]; nlinarith only [hq_le, hlogA_pos]
  have hl3 : ((3 / 10 : ℝ) / Real.sqrt (A : ℝ) + 25 / (A : ℝ) + 24 / ((A : ℝ) * Real.sqrt (A : ℝ))) *
      (((A : ℝ) + (A₁ : ℝ)) / (((A₁ - A : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ))) ≤ (57 / 100 : ℝ) / DA := by
    rw [show A₁ - A = H1 by dsimp [A₁]; lia]
    have hsumA : (A : ℝ) + (A₁ : ℝ) ≤ (201 / 100 : ℝ) * (A : ℝ) := by dsimp [A₁]; push_cast; linarith
    have hprod : (109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)) ≤
        (H1 : ℝ) * Real.log ((A - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hH1_bounds.1 hlogAm1_ge (by positivity) (Nat.cast_nonneg H1)]
    have hfrac : ((A : ℝ) + (A₁ : ℝ)) / ((H1 : ℝ) * Real.log ((A - 1 : ℕ) : ℝ)) ≤
        ((201 / 100 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ))) :=
      div_le_div₀ (by positivity) hsumA (by positivity) hprod
    calc _ ≤ ((302 / 1000 : ℝ) / Real.sqrt (A : ℝ)) *
            (((201 / 100 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)))) :=
          mul_le_mul hEA_le hfrac (by positivity) (by positivity)
      _ = ((302 / 1000 : ℝ) * (201 / 100 : ℝ) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ))) / DA := by
          dsimp [DA]
          have hA_mul : (A : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (A : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hA_pos.le (by norm_num), ← Real.rpow_add hA_pos]; norm_num
          field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)).ne',
            (Real.rpow_pos_of_pos hA_pos (3 / 4 : ℝ)).ne', hlogA_pos.ne']
          exact hA_mul
      _ ≤ (57 / 100 : ℝ) / DA := div_le_div_of_nonneg_right (by norm_num) hDA_pos.le
  have hl4 : (4 * ((A₁ : ℝ) / (A : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (A : ℝ) + 25 / (A : ℝ) + 24 / ((A : ℝ) * Real.sqrt (A : ℝ)))) /
      Real.log ((A - 1 : ℕ) : ℝ) ≤ (2 / 100 : ℝ) / DA := by
    have hrat : (A₁ : ℝ) / (A : ℝ) ≤ 102 / 100 := by dsimp [A₁]; push_cast; rw [div_le_iff₀ hA_pos]; linarith
    have hnum : 4 * ((A₁ : ℝ) / (A : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (A : ℝ) + 25 / (A : ℝ) + 24 / ((A : ℝ) * Real.sqrt (A : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((302 / 1000 : ℝ) / Real.sqrt (A : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hEA_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (302 / 1000) : ℝ) / Real.sqrt (A : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (A : ℝ)) / ((998 / 1000 : ℝ) * Real.log (A : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogAm1_ge
      _ ≤ (2 / 100 : ℝ) / DA := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]; dsimp [DA]; rw [hsqA]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos
          nlinarith only [hqA, hql]
  have hl5 : (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A : ℝ) + 24 / (A : ℝ))) /
      (Real.sqrt ((A - 2 : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ)) ≤ (4 / 100 : ℝ) / DA := by
    have hC_le : 6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A : ℝ) + 24 / (A : ℝ)) ≤ 182 / 100 := by
      have hs : (13200 : ℝ) ≤ Real.sqrt (A : ℝ) := by rw [Real.le_sqrt (by norm_num) hA_pos.le]; linarith only [hA_ge]
      have h1' : 25 / Real.sqrt (A : ℝ) ≤ 2 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2' : 24 / (A : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hA_pos]; linarith
      linarith
    have hs2 : (98 / 100 : ℝ) * Real.sqrt (A : ℝ) ≤ Real.sqrt ((A - 2 : ℕ) : ℝ) := by
      have h97 : (97 / 100 : ℝ) * (A : ℝ) ≤ ((A - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by lia)]; push_cast; linarith
      have hsq := Real.sqrt_le_sqrt h97; rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (98 / 100 : ℝ) ≤ Real.sqrt (97 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    have hden_ge : (98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) ≤
        Real.sqrt ((A - 2 : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hs2 hlogAm1_ge (by positivity) (Real.sqrt_nonneg _)]
    calc _ ≤ (182 / 100 : ℝ) / ((98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ))) :=
          div_le_div₀ (by norm_num) hC_le (by positivity) hden_ge
      _ ≤ (4 / 100 : ℝ) / DA := by
          rw [div_le_div_iff₀ (by positivity) hDA_pos]; dsimp [DA]; rw [hsqA]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos
          nlinarith only [hqA, hql]
  have hl6 : 126 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) ≤ (116 / 100 : ℝ) / DA := by
    rw [div_le_div_iff₀ (by positivity) hDA_pos]; dsimp [DA]; rw [hsqA]
    have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos
    nlinarith only [hqA, hql]

  have hr1 : ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) ≤ (115 / 100 : ℝ) / DC := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDC_pos]
    have hprod_den : (99 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) * Real.log (C : ℝ)) ≤
        (C₀ : ℝ) * Real.log (C₀ : ℝ) := by linarith [mul_le_mul hC0_ge99 hlogC0_ge (by positivity) hC0_pos.le]
    have h1' := mul_le_mul_of_nonneg_right hH2_bounds.2 (Real.rpow_nonneg hC_pos.le (1 / 4 : ℝ))
    have hc : (11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ) =
        (11 / 10 : ℝ) * ((C : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ)) := by ring
    rw [hc, hCq_mul] at h1'
    dsimp [DC]
    have hmulL : (H2 : ℝ) * ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) =
        ((H2 : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ)) * Real.log (C : ℝ) := by ring
    rw [hmulL]; nlinarith only [h1', hprod_den, hlogC_pos]
  have hr2 : ((3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ))) *
      (((C₀ : ℝ) + (C : ℝ)) / (((C - C₀ : ℕ) : ℝ) * Real.log (C₀ : ℝ))) ≤ (60 / 100 : ℝ) / DC := by
    rw [show C - C₀ = H2 by dsimp [C₀]; lia]
    have hsumC : (C₀ : ℝ) + (C : ℝ) ≤ 2 * (C : ℝ) := by
      have : (C₀ : ℝ) ≤ (C : ℝ) := by exact_mod_cast h3.le
      linarith
    have hprod : (109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) ^ (3 / 4 : ℝ) * Real.log (C : ℝ)) ≤
        (H2 : ℝ) * Real.log (C₀ : ℝ) := by
      linarith [mul_le_mul hH2_bounds.1 hlogC0_ge (by positivity) (Nat.cast_nonneg H2)]
    have hfrac : ((C₀ : ℝ) + (C : ℝ)) / ((H2 : ℝ) * Real.log (C₀ : ℝ)) ≤
        (2 * (C : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) ^ (3 / 4 : ℝ) * Real.log (C : ℝ))) :=
      div_le_div₀ (by positivity) hsumC (by positivity) hprod
    calc _ ≤ ((304 / 1000 : ℝ) / Real.sqrt (C : ℝ)) *
            ((2 * (C : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) ^ (3 / 4 : ℝ) * Real.log (C : ℝ)))) :=
          mul_le_mul hEC0_le hfrac (by positivity) (by positivity)
      _ = ((304 / 1000 : ℝ) * 2 / ((109 / 100 : ℝ) * (998 / 1000 : ℝ))) / DC := by
          dsimp [DC]
          have hC_mul : (C : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (C : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hC_pos.le (by norm_num), ← Real.rpow_add hC_pos]; norm_num
          field_simp [(Real.sqrt_pos.mpr hC_pos).ne', (Real.rpow_pos_of_pos hC_pos (1 / 4 : ℝ)).ne',
            (Real.rpow_pos_of_pos hC_pos (3 / 4 : ℝ)).ne', hlogC_pos.ne']
          exact hC_mul
      _ ≤ (60 / 100 : ℝ) / DC := div_le_div_of_nonneg_right (by norm_num) hDC_pos.le
  have hr3 : (4 * ((C : ℝ) / (C₀ : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ)))) /
      Real.log (C₀ : ℝ) ≤ (5 / 100 : ℝ) / DC := by
    have hrat : (C : ℝ) / (C₀ : ℝ) ≤ 102 / 100 := by rw [div_le_iff₀ hC0_pos]; linarith
    have hnum : 4 * ((C : ℝ) / (C₀ : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (C : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((304 / 1000 : ℝ) / Real.sqrt (C : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hEC0_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (304 / 1000) : ℝ) / Real.sqrt (C : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (C : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (C : ℝ)) / ((998 / 1000 : ℝ) * Real.log (C : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogC0_ge
      _ ≤ (5 / 100 : ℝ) / DC := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDC_pos]; dsimp [DC]; rw [hsqC]
          have hql : (0 : ℝ) < (C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hC_pos (1 / 4 : ℝ)) hlogC_pos
          nlinarith only [hqC, hql]
  have hsumL : (11 / 10 : ℝ) / DA + (1 / 100 : ℝ) / DA + (57 / 100 : ℝ) / DA +
      (2 / 100 : ℝ) / DA + (4 / 100 : ℝ) / DA + (116 / 100 : ℝ) / DA = (29 / 10 : ℝ) / DA := by ring
  have hsumR : (115 / 100 : ℝ) / DC + (60 / 100 : ℝ) / DC + (5 / 100 : ℝ) / DC = (18 / 10 : ℝ) / DC := by ring
  linarith only [htrap_le_prime, hmain_ge, herr, hl1, hl2, hl3, hl4, hl5, hl6, hr1, hr2, hr3, hsumL, hsumR]

theorem oddPrimeBinMass_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤ oddPrimeBinInvMass u v ∧
      oddPrimeBinInvMass u v ≤ Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) ∧
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤ oddPrimeBinMass u v ∧
      oddPrimeBinMass u v ≤ Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) := by
  set A : ℕ := Nat.floor (Real.exp u)
  set B : ℕ := Nat.floor (Real.exp v)
  have heu_gt : (178482300 : ℝ) < Real.exp u := lt_of_lt_of_le exp_19_gt_178482300 (Real.exp_le_exp.mpr hu)
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hA_ge : 178000000 ≤ A := by exact_mod_cast (show (178000000 : ℝ) ≤ (A : ℝ) by linarith)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hB_ge : 178000000 ≤ B := hA_ge.trans hAB
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by lia))
  have hinv_eq : oddPrimeBinInvMass u v = ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) := by
    unfold oddPrimeBinInvMass; rw [oddPrimesInBin_eq_primesInBin_of_ge_one (by linarith)]; rfl

  have hDA_ge : (99 / 100 : ℝ) * (u * Real.exp (u / 4)) ≤ (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) := by
    have hA99 : (999 / 1000 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
    have hlog_ge : (995 / 1000 : ℝ) * u ≤ Real.log (A : ℝ) := by
      have hl := Real.log_le_log (by positivity) hA99
      rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at hl
      have h999 : -(1 / 100 : ℝ) ≤ Real.log (999 / 1000 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 999 by norm_num)
        have hneg : Real.log (999 / 1000 : ℝ) = -Real.log (1000 / 999 : ℝ) := by rw [← Real.log_inv]; norm_num
        linarith
      linarith
    have hq_ge : (999 / 1000 : ℝ) * Real.exp (u / 4) ≤ (A : ℝ) ^ (1 / 4 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hA99 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos u).le, ← Real.exp_mul,
        show u * (1 / 4 : ℝ) = u / 4 by ring] at hr
      have hc : (999 / 1000 : ℝ) ≤ (999 / 1000 : ℝ) ^ (1 / 4 : ℝ) := by
        refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
        rw [← Real.rpow_natCast ((999 / 1000 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans hr
    have hm := mul_le_mul hq_ge hlog_ge (by positivity) (Real.rpow_nonneg hA_pos.le _)
    nlinarith only [hm, hu, Real.exp_pos (u / 4)]
  have hDB_ge_DA : (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ) :=
    mul_le_mul (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB) (by norm_num))
      (Real.log_le_log hA_pos (by exact_mod_cast hAB)) hlogA_pos.le (Real.rpow_nonneg hB_pos.le _)

  have hll_round : |Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - Real.log (v / u)| ≤
      (1 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
    have hfl_u : |Real.log (Real.log (A : ℝ)) - Real.log u| ≤ 2 / (u * Real.exp u) :=
      log_log_floor_sub_le hu
    have hfl_v : |Real.log (Real.log (B : ℝ)) - Real.log v| ≤ 2 / (v * Real.exp v) :=
      log_log_floor_sub_le (hu.trans huv)
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne', Real.log_div (by linarith) (by linarith)]
    have heq : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) - (Real.log v - Real.log u) =
        (Real.log (Real.log (B : ℝ)) - Real.log v) - (Real.log (Real.log (A : ℝ)) - Real.log u) := by ring
    rw [heq]
    have htri := abs_sub (Real.log (Real.log (B : ℝ)) - Real.log v) (Real.log (Real.log (A : ℝ)) - Real.log u)
    have hvu : 2 / (v * Real.exp v) ≤ 2 / (u * Real.exp u) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul huv (Real.exp_le_exp.mpr huv) (Real.exp_pos u).le (by linarith))
    have hexp34 : (1000 : ℝ) * Real.exp (u / 4) ≤ Real.exp u := by
      have hmul : Real.exp ((3 / 4 : ℝ) * u) * Real.exp (u / 4) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
      have h34 : (1000 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * u) := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        have he10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        exact h10.trans (((pow_le_pow_left₀ (by norm_num) he 10).trans_eq he10).trans (Real.exp_le_exp.mpr (by linarith)))
      nlinarith only [hmul, h34, Real.exp_pos (u / 4)]
    have h4 : 4 / (u * Real.exp u) ≤ (1 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4' : 4 * Real.exp (u / 4) ≤ (1 / 100 : ℝ) * Real.exp u := by
        linarith only [hexp34, Real.exp_pos (u / 4)]
      have hm := mul_le_mul_of_nonneg_left h4' (show (0 : ℝ) ≤ u by linarith only [hu])
      linarith only [hm]
    linarith [show 2 / (u * Real.exp u) + 2 / (u * Real.exp u) = 4 / (u * Real.exp u) by ring]

  have hinv_ub : oddPrimeBinInvMass u v ≤ Real.log (v / u) + (245 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
    rw [hinv_eq]
    have hub := sum_primesIoc_inv_le_sharp_of_grh hGRH hA_ge hAB
    have h1' : (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
        (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) ≤
        (244 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
      have hA_b : (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) ≤
          (122 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
        calc _ ≤ (12 / 10 : ℝ) / ((99 / 100 : ℝ) * (u * Real.exp (u / 4))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hDA_ge
          _ ≤ (122 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith only [mul_pos (show 0 < u by linarith only [hu]) (Real.exp_pos (u / 4))]
      have hB_b : (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) ≤
          (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hDB_ge_DA
      linarith [show (122 / 100 : ℝ) / (u * Real.exp (u / 4)) + (122 / 100 : ℝ) / (u * Real.exp (u / 4)) =
        (244 / 100 : ℝ) / (u * Real.exp (u / 4)) by ring]
    have hll := (abs_le.mp hll_round).2
    have hsum : (244 / 100 : ℝ) / (u * Real.exp (u / 4)) + (1 / 100 : ℝ) / (u * Real.exp (u / 4)) =
        (245 / 100 : ℝ) / (u * Real.exp (u / 4)) := by ring
    linarith

  have hinv_lb : Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤ oddPrimeBinInvMass u v := by
    rw [hinv_eq]
    set C : ℕ := B * B
    have hBC : B ≤ C := Nat.le_mul_self B
    have h2A_C : 2 * A ≤ C := by
      have : 2 * B ≤ B * B := Nat.mul_le_mul_right B (by lia)
      lia
    have hsplit : ∑ p ∈ primesIoc A C, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ primesIoc B C, (1 : ℝ) / (p : ℝ) := by
      have hdisj : Disjoint (primesIoc A B) (primesIoc B C) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        lia
      have hunion : primesIoc A B ∪ primesIoc B C = primesIoc A C := by
        ext p; simp only [primesIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, h2.trans hBC⟩, hp⟩
          · exact ⟨⟨by lia, h2⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hle : p ≤ B
          · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
          · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
      rw [← hunion, Finset.sum_union hdisj]
    have hlo_AC := sum_primesIoc_inv_ge_wide_of_grh hGRH hA_ge h2A_C
    have hhi_BC := sum_primesIoc_inv_le_sharp_of_grh hGRH hB_ge hBC
    have hlogC_pos : 0 < Real.log (C : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < C by lia))
    have hlog_sub : Real.log (Real.log (C : ℝ) / Real.log (A : ℝ)) - Real.log (Real.log (C : ℝ) / Real.log (B : ℝ)) =
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      rw [Real.log_div hlogC_pos.ne' hlogA_pos.ne', Real.log_div hlogC_pos.ne' hlogB_pos.ne',
        Real.log_div hlogB_pos.ne' hlogA_pos.ne']; ring

    have hDC_ge : 100 * ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) ≤ (C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ) := by
      have hC_eq : (C : ℝ) = (B : ℝ) * (B : ℝ) := by dsimp [C]; push_cast; ring
      have hCq : (C : ℝ) ^ (1 / 4 : ℝ) = (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hC_eq, Real.mul_rpow hB_pos.le hB_pos.le]
      have hBq : (115 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
        rpow_quarter_ge_115 (by exact_mod_cast hB_ge)
      have hC_q_ge : 100 * (A : ℝ) ^ (1 / 4 : ℝ) ≤ (C : ℝ) ^ (1 / 4 : ℝ) := by
        have hABq : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB) (by norm_num)
        rw [hCq]; nlinarith only [hBq, hABq, Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)]
      have hlogAC : Real.log (A : ℝ) ≤ Real.log (C : ℝ) := Real.log_le_log hA_pos (by exact_mod_cast (show A ≤ C by lia))
      have hm := mul_le_mul hC_q_ge hlogAC hlogA_pos.le (Real.rpow_nonneg (Nat.cast_nonneg C) _)
      linarith
    have htot_err : (29 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
        (18 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) +
        (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) +
        (12 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) ≤
        (445 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
      have hB_le : (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) ≤
          (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hDB_ge_DA
      have hC_le : (3 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) ≤
          (3 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by
        calc (3 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ))
            ≤ (3 : ℝ) / (100 * ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hDC_ge
          _ = (3 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by ring
      have hC_sum : (18 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) +
          (12 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) =
          (3 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) := by ring
      have hA_sum : (29 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
          (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
          (3 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) =
          (413 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by ring
      have hA_conv : (413 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) ≤
          (445 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
        calc _ ≤ (413 / 100 : ℝ) / ((99 / 100 : ℝ) * (u * Real.exp (u / 4))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hDA_ge
          _ ≤ (445 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith only [mul_pos (show 0 < u by linarith only [hu]) (Real.exp_pos (u / 4))]
      linarith
    have hll := (abs_le.mp hll_round).1
    have h45 : (445 / 100 : ℝ) / (u * Real.exp (u / 4)) + (1 / 100 : ℝ) / (u * Real.exp (u / 4)) ≤
        (9 / 2 : ℝ) / (u * Real.exp (u / 4)) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

  have hsq_le : oddPrimeBinSquareMass u v ≤ (5 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
    have h1 := oddPrimeBinSquareMass_le_inv_floor (by linarith) huv
    have h2 : 1 / (A : ℝ) - 1 / (B : ℝ) ≤ 1 / (A : ℝ) := by
      have : 0 ≤ 1 / (B : ℝ) := by positivity
      linarith
    have hden : 20 * (u * Real.exp (u / 4)) ≤ (A : ℝ) := by
      have hu_le : u ≤ 4 * Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have heu2 : 100 * Real.exp (u / 2) ≤ (99 / 100 : ℝ) * Real.exp u := by
        have he95 : (1000 : ℝ) ≤ Real.exp (u / 2) := by
          have he3 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h9p : (1000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (9 : ℕ) := by norm_num
          have he9 : (Real.exp 1) ^ (9 : ℕ) = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
          exact h9p.trans (((pow_le_pow_left₀ (by norm_num) he3 9).trans_eq he9).trans (Real.exp_le_exp.mpr (by linarith only [hu])))
        have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
        nlinarith only [he95, hsq, Real.exp_pos (u / 2)]
      have hsq4 : Real.exp (u / 4) * Real.exp (u / 4) = Real.exp (u / 2) := by rw [← Real.exp_add]; congr 1; ring
      have hA99 : (99 / 100 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith only [hA_gt, heu_gt]
      nlinarith only [hu_le, heu2, hsq4, hA99, Real.exp_pos (u / 4)]
    calc oddPrimeBinSquareMass u v ≤ 1 / (A : ℝ) := h1.trans h2
      _ ≤ 1 / (20 * (u * Real.exp (u / 4))) := one_div_le_one_div_of_le (by positivity) hden
      _ = (5 / 100 : ℝ) / (u * Real.exp (u / 4)) := by ring
  have hmass_eq : oddPrimeBinMass u v = oddPrimeBinInvMass u v + oddPrimeBinSquareMass u v := by
    linarith [oddPrimeBinMass_sub_invMass_eq_squareMass u v]
  have hsq_nn := oddPrimeBinSquareMass_nonneg u v
  have h245 : (245 / 100 : ℝ) / (u * Real.exp (u / 4)) + (5 / 100 : ℝ) / (u * Real.exp (u / 4)) =
      (5 / 2 : ℝ) / (u * Real.exp (u / 4)) := by ring
  refine ⟨⟨hinv_lb, ?_⟩, ⟨by linarith, by linarith⟩⟩
  have : (245 / 100 : ℝ) / (u * Real.exp (u / 4)) ≤ (5 / 2 : ℝ) / (u * Real.exp (u / 4)) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

theorem oddPrimeBinSurvival_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    let errHi := (5 / 2 : ℝ) / (u * Real.exp (u / 4))
    let errLo := (9 / 2 : ℝ) / (u * Real.exp (u / 4))
    let m := 1 / (Real.exp u - 1)
    Real.exp (-((Real.log (v / u) + errHi) / (1 - m))) ≤ oddPrimeBinSurvival u v ∧
      oddPrimeBinSurvival u v ≤ Real.exp (-(Real.log (v / u) - errLo)) := by
  intro errHi errLo m
  have hmass := (oddPrimeBinMass_bounds_sharp_of_grh hGRH hu huv).2
  have hexp_u : (2 : ℝ) < Real.exp u :=
    lt_of_lt_of_le (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr (by linarith))
  have h1m_pos : 0 < 1 - m := by
    dsimp [m]; have : 1 / (Real.exp u - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  constructor
  · have hlo := oddPrimeBinSurvival_ge_of_exp_lo (hi := v) (by linarith : 1 ≤ u)
    have hdiv : oddPrimeBinMass u v / (1 - m) ≤ (Real.log (v / u) + errHi) / (1 - m) :=
      div_le_div_of_nonneg_right hmass.2 h1m_pos.le
    exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans hlo
  · exact (oddPrimeBinSurvival_le_exp_neg_mass u v).trans (Real.exp_le_exp.mpr (by linarith [hmass.1]))

private lemma oddPrimesInBin_union_eq {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    oddPrimesInBin a b ∪ oddPrimesInBin b c = oddPrimesInBin a c ∧
      Disjoint (oddPrimesInBin a b) (oddPrimesInBin b c) := by
  have hdisj : Disjoint (oddPrimesInBin a b) (oddPrimesInBin b c) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (mem_oddPrimesInBin_iff.mp hp1).2.1
    have h2 := (mem_oddPrimesInBin_iff.mp hp2).1
    linarith
  refine ⟨?_, hdisj⟩
  ext p; simp only [Finset.mem_union, mem_oddPrimesInBin_iff]
  constructor
  · rintro (⟨h1, h2, hpr, hp2⟩ | ⟨h1, h2, hpr, hp2⟩)
    · exact ⟨h1, h2.trans (Real.exp_le_exp.mpr hbc), hpr, hp2⟩
    · exact ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr hab) h1, h2, hpr, hp2⟩
  · rintro ⟨h1, h2, hpr, hp2⟩
    by_cases hle : (p : ℝ) ≤ Real.exp b
    · exact Or.inl ⟨h1, hle, hpr, hp2⟩
    · exact Or.inr ⟨lt_of_not_ge hle, h2, hpr, hp2⟩

theorem sum_oddPrimeBinInvMass_Icc_eq {stepInv j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinInvMass (binLo stepInv j) (binHi stepInv j) =
      oddPrimeBinInvMass (binLo stepInv j₁) (binHi stepInv j₂) := by
  induction j₂, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by lia), ih, binLo_succ]
    have hab : binLo stepInv j₁ ≤ binHi stepInv k := by
      unfold binLo binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _)
    have hbc : binHi stepInv k ≤ binHi stepInv (k + 1) := by
      unfold binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _)
    rcases oddPrimesInBin_union_eq hab hbc with ⟨hu, hd⟩
    unfold oddPrimeBinInvMass
    rw [← hu, Finset.sum_union hd]

theorem sum_oddPrimeBinMass_Icc_eq {stepInv j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) =
      oddPrimeBinMass (binLo stepInv j₁) (binHi stepInv j₂) := by
  induction j₂, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by lia), ih, binLo_succ]
    have hab : binLo stepInv j₁ ≤ binHi stepInv k := by
      unfold binLo binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _)
    have hbc : binHi stepInv k ≤ binHi stepInv (k + 1) := by
      unfold binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _)
    rcases oddPrimesInBin_union_eq hab hbc with ⟨hu, hd⟩
    unfold oddPrimeBinMass
    rw [← hu, Finset.sum_union hd]

theorem prod_oddPrimeBinSurvival_Icc_eq {stepInv j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    ∏ j ∈ Finset.Icc j₁ j₂, oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) =
      oddPrimeBinSurvival (binLo stepInv j₁) (binHi stepInv j₂) := by
  induction j₂, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by lia), ih, binLo_succ]
    have hab : binLo stepInv j₁ ≤ binHi stepInv k := by
      unfold binLo binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _)
    have hbc : binHi stepInv k ≤ binHi stepInv (k + 1) := by
      unfold binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _)
    rcases oddPrimesInBin_union_eq hab hbc with ⟨hu, hd⟩
    unfold oddPrimeBinSurvival
    rw [← hu, Finset.prod_union hd]

theorem sum_oddPrimeBinMass_Icc_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {stepInv j₁ j₂ : ℕ}
    (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) (hlo : 19 ≤ binLo stepInv j₁) :
    let u := binLo stepInv j₁
    let v := binHi stepInv j₂
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤
        ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinInvMass (binLo stepInv j) (binHi stepInv j) ∧
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinInvMass (binLo stepInv j) (binHi stepInv j) ≤
        Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) ∧
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤
        ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ∧
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
        Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) := by
  rw [sum_oddPrimeBinInvMass_Icc_eq hj1 hle, sum_oddPrimeBinMass_Icc_eq hj1 hle]
  have huv : binLo stepInv j₁ ≤ binHi stepInv j₂ := by
    unfold binLo binHi
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ j₂ by lia)) (Nat.cast_nonneg _)
  exact oddPrimeBinMass_bounds_sharp_of_grh hGRH hlo huv

theorem primeBinValid_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j : ℕ} {box : PrimeBinData}
    (hlo : 19 ≤ binLo stepInv j)
    (hcnt0 : 0 ≤ box.countSci.mant)
    (hcnt : (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j ≤ box.countSci.val)
    (hmass : Real.log (binHi stepInv j / binLo stepInv j) +
        (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (box.massHi : ℝ) / (SCALE : ℝ))
    (hsq : ((box.massHi : ℝ) / (SCALE : ℝ)) * Real.exp (-binLo stepInv j) ≤
        (box.squareMassHi : ℝ) / (SCALE : ℝ))
    (hs0 : 0 ≤ box.survivalLo)
    (hsLo : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))))
    (hsHi : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)))) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ)) :
    PrimeBinValid stepInv j box := by
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hcnt_ok : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci :=
    ⟨hcnt0, (oddPrimeBinCount_bounds_sharp_of_grh hGRH hlo hle).2.trans hcnt⟩
  have hm_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinMass_bounds_sharp_of_grh hGRH hlo hle).2.2.trans hmass
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinSquareMass_le_mass_mul_exp_neg _ _).trans
      ((mul_le_mul_of_nonneg_right hm_ok (Real.exp_pos _).le).trans hsq)
  have hsurv := oddPrimeBinSurvival_bounds_sharp_of_grh hGRH hlo hle
  refine ⟨hcnt_ok, hm_ok, hsq_ok, hs0, ⟨hsLo.trans hsurv.1, hsurv.2.trans hsHi⟩⟩

private lemma nat_div_real_le (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma le_ceilDivN_real (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((ceilDivN a b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceilDivN
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hmod
    lia
  exact_mod_cast h1

private theorem primeBinValid_of_checkGrhTailBox
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j mant qErr omHi : ℕ} {e10 : ℤ} {box : PrimeBinData}
    (hs : 0 < stepInv) (hlo : 110 ≤ binLo stepInv j)
    (hExp : Real.exp (binHi stepInv j) ≤ (mant : ℝ) * (10 : ℝ) ^ e10)
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hQ : (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ (qErr : ℝ) / (M20 : ℝ))
    (hchk : checkGrhTailBox stepInv j mant qErr omHi e10 box = true) :
    PrimeBinValid stepInv j box := by
  unfold checkGrhTailBox at hchk
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hokCnt, hokMass⟩, ⟨hokSq1, hokSq2⟩⟩, hokS0⟩, hokSLo⟩, hokSHi⟩
  have hj_gt1 : 1 < j := by
    have h1 : (110 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ) := hlo
    have h2 : (110 : ℝ) * (stepInv : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hs)).mp h1
    have h3 : (110 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (stepInv : ℝ) := by exact_mod_cast hs
      nlinarith only [h2, this]
    have h4 : 110 ≤ j - 1 := by exact_mod_cast h3
    lia
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  have hlo_pos : 0 < binLo stepInv j := by linarith
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binLo binHi; rw [← sub_div, Nat.cast_sub (by lia), Nat.cast_one]; ring

  have hexp_q : (870000000000 : ℝ) ≤ Real.exp (binLo stepInv j / 4) := by
    have he275 : (870000000000 : ℝ) ≤ Real.exp (110 / 4 : ℝ) := by
      have he1 : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (7388 / 1000 : ℝ) ≤ Real.exp 2 := by
        have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 2)
      have he4 : (5458 / 100 : ℝ) ≤ Real.exp 4 := by
        have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he2 2)
      have he8 : (2978 : ℝ) ≤ Real.exp 8 := by
        have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he4 2)
      have he16 : (8868000 : ℝ) ≤ Real.exp 16 := by
        have h : Real.exp 16 = Real.exp 8 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he8 2)
      have he24 : (26408904000 : ℝ) ≤ Real.exp 24 := by
        have h : Real.exp 24 = Real.exp 16 * Real.exp 8 := by rw [← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (mul_le_mul he16 he8 (by norm_num) (Real.exp_pos _).le)
      have he26 : (195108982752 : ℝ) ≤ Real.exp 26 := by
        have h : Real.exp 26 = Real.exp 24 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (mul_le_mul he24 he2 (by norm_num) (Real.exp_pos _).le)
      have he27 : (530300000000 : ℝ) ≤ Real.exp 27 := by
        have h : Real.exp 27 = Real.exp 26 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (mul_le_mul he26 he1 (by norm_num) (Real.exp_pos _).le)
      have hehalf : (1648 / 1000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
        le_trans (by unfold M20; norm_num) exp_half_bounds.1
      have hsplit : Real.exp (110 / 4 : ℝ) = Real.exp 27 * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      exact le_trans (by norm_num) (mul_le_mul he27 hehalf (by norm_num) (Real.exp_pos _).le)
    exact he275.trans (Real.exp_le_exp.mpr (by linarith))
  have herr_hi_le : (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (3 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (110 : ℝ) * 870000000000 ≤ binLo stepInv j * Real.exp (binLo stepInv j / 4) :=
      mul_le_mul hlo hexp_q (by norm_num) (by linarith)
    linarith
  have herr_lo_le : (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (5 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (110 : ℝ) * 870000000000 ≤ binLo stepInv j * Real.exp (binLo stepInv j / 4) :=
      mul_le_mul hlo hexp_q (by norm_num) (by linarith)
    linarith
  have hexp_110 : (10 : ℝ) ^ (40 : ℕ) ≤ Real.exp (binLo stepInv j) := by
    have h2 : (870000000000 : ℝ) ^ (4 : ℕ) ≤ Real.exp (binLo stepInv j) := by
      have hq4 : Real.exp (binLo stepInv j) = Real.exp (binLo stepInv j / 4) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hq4]; exact pow_le_pow_left₀ (by norm_num) hexp_q 4
    exact le_trans (by norm_num) h2

  have hcnt0 : 0 ≤ box.countSci.mant := by
    by_cases hb0 : 0 ≤ box.countSci.mant
    · exact hb0
    · simp [hb0] at hokCnt
  have hcnt_ok : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci := by
    refine ⟨hcnt0, (oddPrimeBinCount_le_sharp_110_of_grh hGRH hlo hle).trans ?_⟩
    simp only [hcnt0, ↓reduceIte] at hokCnt

    have hnum_le : Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j) ≤
        Real.exp (binHi stepInv j) * ((1 - Real.exp (-(1 / (stepInv : ℝ)))) +
          (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4))) := by
      have hsub1 : Real.exp (binLo stepInv j) = Real.exp (binHi stepInv j) * Real.exp (-(1 / (stepInv : ℝ))) := by
        rw [← Real.exp_add]; congr 1; linarith [hhi_sub_lo]
      have h34_hi : Real.exp ((3 / 4 : ℝ) * binHi stepInv j) =
          Real.exp (binHi stepInv j) * Real.exp (-(binHi stepInv j / 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h34_lo : Real.exp ((3 / 4 : ℝ) * binLo stepInv j) ≤ Real.exp ((3 / 4 : ℝ) * binHi stepInv j) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [hsub1, h34_hi] at *; linarith
    have hfac_le : (1 - Real.exp (-(1 / (stepInv : ℝ)))) +
        (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ ((omHi + qErr : ℕ) : ℝ) / (M20 : ℝ) := by
      push_cast; rw [add_div]; linarith
    have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hmant_eq : (box.countSci.mant.toNat : ℝ) = (box.countSci.mant : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hcnt0
    have hcheckR : ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10 ≤
        (box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) * (10 : ℝ) ^ box.countSci.exp10 := by
      split_ifs at hokCnt with hle_e
      · rw [Nat.ble_eq] at hokCnt
        have hR : ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) ≤
            (box.countSci.mant.toNat : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (box.countSci.exp10 - e10).toNat := by
          exact_mod_cast hokCnt
        rw [hmant_eq] at hR
        have hmul := mul_le_mul_of_nonneg_right hR (zpow_pos h10_pos e10).le
        have hpow : (10 : ℝ) ^ (box.countSci.exp10 - e10).toNat * (10 : ℝ) ^ e10 = (10 : ℝ) ^ box.countSci.exp10 := by
          rw [← zpow_natCast, ← zpow_add₀ h10_pos.ne', Int.toNat_of_nonneg (sub_nonneg.mpr hle_e), sub_add_cancel]
        calc ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10
            ≤ ((box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) *
                (10 : ℝ) ^ (box.countSci.exp10 - e10).toNat) * (10 : ℝ) ^ e10 := hmul
          _ = (box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) *
                ((10 : ℝ) ^ (box.countSci.exp10 - e10).toNat * (10 : ℝ) ^ e10) := by ring
          _ = _ := by rw [hpow]
      · rw [Nat.ble_eq] at hokCnt
        have hR : ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ (e10 - box.countSci.exp10).toNat ≤
            (box.countSci.mant.toNat : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) := by
          exact_mod_cast hokCnt
        rw [hmant_eq] at hR
        have hmul := mul_le_mul_of_nonneg_right hR (zpow_pos h10_pos box.countSci.exp10).le
        have hge : box.countSci.exp10 ≤ e10 := by lia
        have hpow : (10 : ℝ) ^ (e10 - box.countSci.exp10).toNat * (10 : ℝ) ^ box.countSci.exp10 = (10 : ℝ) ^ e10 := by
          rw [← zpow_natCast, ← zpow_add₀ h10_pos.ne', Int.toNat_of_nonneg (sub_nonneg.mpr hge), sub_add_cancel]
        calc ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10
            = ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) *
                ((10 : ℝ) ^ (e10 - box.countSci.exp10).toNat * (10 : ℝ) ^ box.countSci.exp10) := by rw [hpow]
          _ = (((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ (e10 - box.countSci.exp10).toNat) *
                (10 : ℝ) ^ box.countSci.exp10 := by ring
          _ ≤ _ := hmul
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    calc (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
            (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
            (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j
        ≤ (Real.exp (binHi stepInv j) * (((omHi + qErr : ℕ) : ℝ) / (M20 : ℝ))) / binLo stepInv j := by
          refine div_le_div_of_nonneg_right ?_ hlo_pos.le
          exact hnum_le.trans (mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos _).le)
      _ ≤ (((mant : ℝ) * (10 : ℝ) ^ e10) * (((omHi + qErr : ℕ) : ℝ) / (M20 : ℝ))) / binLo stepInv j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (by positivity)) hlo_pos.le
      _ = (((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10) / ((M20 : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
          unfold binLo; push_cast; field_simp [hsR.ne', hM20_pos.ne', hj1_pos.ne']
      _ ≤ ((box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) * (10 : ℝ) ^ box.countSci.exp10) /
            ((M20 : ℝ) * ((j - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hcheckR (by positivity)
      _ = box.countSci.val := by unfold SciHi.val; field_simp [hM20_pos.ne', hj1_pos.ne']

  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / ((j - 1 : ℕ) : ℝ) := by
    unfold binHi binLo
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; field_simp [hj1_pos.ne']
  have hmass_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) := by
    have hm_sh := (oddPrimeBinMass_bounds_sharp_of_grh hGRH (by linarith : 19 ≤ binLo stepInv j) hle).2.2
    have hlog_ub : Real.log (binHi stepInv j / binLo stepInv j) ≤
        let M18 : ℕ := 1000000000000000000
        let k : ℕ := j - 1
        (((ceilDivN M18 k : ℤ) - (M18 / (2 * k * k) : ℕ) + (ceilDivN M18 (3 * k * k * k) : ℤ) -
          (M18 / (4 * k * k * k * k) : ℕ) + (ceilDivN M18 (5 * k * k * k * k * k) : ℤ) : ℤ) : ℝ) / (M18 : ℝ) := by
      set k : ℕ := j - 1
      set M18 : ℕ := 1000000000000000000
      have hk_pos : 0 < k := by dsimp [k]; lia
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hM18_pos : (0 : ℝ) < (M18 : ℝ) := by dsimp [M18]; norm_num
      rw [hlog_eq]
      have ht := log_one_add_le_deg5 (t := 1 / (k : ℝ)) (by positivity)
      have h1 := le_ceilDivN_real M18 k hk_pos
      have h2 := nat_div_real_le M18 (2 * k * k) (by positivity)
      have h3 := le_ceilDivN_real M18 (3 * k * k * k) (by positivity)
      have h4 := nat_div_real_le M18 (4 * k * k * k * k) (by positivity)
      have h5 := le_ceilDivN_real M18 (5 * k * k * k * k * k) (by positivity)
      rw [le_div_iff₀ hM18_pos]
      have hpow : (1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 -
          (1 / (k : ℝ)) ^ 4 / 4 + (1 / (k : ℝ)) ^ 5 / 5) * (M18 : ℝ) =
          (M18 : ℝ) / (k : ℝ) - (M18 : ℝ) / ((2 * k * k : ℕ) : ℝ) +
          (M18 : ℝ) / ((3 * k * k * k : ℕ) : ℝ) - (M18 : ℝ) / ((4 * k * k * k * k : ℕ) : ℝ) +
          (M18 : ℝ) / ((5 * k * k * k * k * k : ℕ) : ℝ) := by
        push_cast; field_simp [hkR.ne']
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
      have hmul := mul_le_mul_of_nonneg_right ht hM18_pos.le
      linarith only [hmul, hpow, h1, h2, h3, h4, h5]
    set M18 : ℕ := 1000000000000000000
    set k : ℕ := j - 1
    set mHi18 : ℤ := (ceilDivN M18 k : ℤ) - (M18 / (2 * k * k) : ℕ) +
      (ceilDivN M18 (3 * k * k * k) : ℤ) - (M18 / (4 * k * k * k * k) : ℕ) +
      (ceilDivN M18 (5 * k * k * k * k * k) : ℤ) + 30000
    have hM18_eq : (M18 : ℝ) = (SCALE : ℝ) * (100000000 : ℝ) := by unfold SCALE; norm_num [M18]
    have h30k : (3 : ℝ) / (10 : ℝ) ^ (14 : ℕ) = (30000 : ℝ) / (M18 : ℝ) := by norm_num [M18]
    have hcomb : Real.log (binHi stepInv j / binLo stepInv j) + (3 : ℝ) / (10 : ℝ) ^ (14 : ℕ) ≤
        (mHi18 : ℝ) / (M18 : ℝ) := by
      have : (mHi18 : ℝ) / (M18 : ℝ) =
          (((ceilDivN M18 k : ℤ) - (M18 / (2 * k * k) : ℕ) + (ceilDivN M18 (3 * k * k * k) : ℤ) -
            (M18 / (4 * k * k * k * k) : ℕ) + (ceilDivN M18 (5 * k * k * k * k * k) : ℤ) : ℤ) : ℝ) / (M18 : ℝ) +
          (30000 : ℝ) / (M18 : ℝ) := by dsimp [mHi18]; push_cast; ring
      linarith
    have hcd := le_ceilDiv_real mHi18 (show (0 : ℤ) < 100000000 by decide)
    have hbox : ((ceilDiv mHi18 100000000 : ℤ) : ℝ) ≤ (box.massHi : ℝ) := by exact_mod_cast hokMass
    have hdiv : (mHi18 : ℝ) / (M18 : ℝ) ≤ (box.massHi : ℝ) / (SCALE : ℝ) := by
      rw [hM18_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right (hcd.trans hbox) hS_pos.le
    linarith

  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) := by
    have h1 := oddPrimeBinSquareMass_le_mass_mul_exp_neg (binLo stepInv j) (binHi stepInv j)
    have h2 : (box.massHi : ℝ) / (SCALE : ℝ) ≤ 1 := by
      rw [div_le_one hS_pos]; unfold SCALE; exact_mod_cast hokSq2
    have h3 : Real.exp (-binLo stepInv j) ≤ 1 / (SCALE : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le hS_pos ?_
      have : (SCALE : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := by unfold SCALE; norm_num
      exact this.trans hexp_110
    have h4 : (1 : ℝ) / (SCALE : ℝ) ≤ (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hokSq1) hS_pos.le
    have h5 : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) * Real.exp (-binLo stepInv j) ≤
        1 * (1 / (SCALE : ℝ)) :=
      mul_le_mul (hmass_ok.trans h2) h3 (Real.exp_pos _).le zero_le_one
    linarith

  have hsurv := oddPrimeBinSurvival_bounds_sharp_of_grh hGRH (by linarith : 19 ≤ binLo stepInv j) hle
  have hexp_log : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) =
      ((j - 1 : ℕ) : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hlo_pos), inv_div]
    unfold binLo binHi; rw [div_div_div_cancel_right₀ hsR.ne']
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsLo_ok : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    have h1 : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) := by
      have hR : (box.survivalLo : ℝ) * (j : ℝ) * (100000000000000 : ℝ) ≤
          ((j - 1 : ℕ) : ℝ) * (99999999999996 : ℝ) * (SCALE : ℝ) := by exact_mod_cast hokSLo
      rw [div_le_iff₀ hS_pos]
      have heq : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) * (SCALE : ℝ) =
          (((j - 1 : ℕ) : ℝ) * (99999999999996 : ℝ) * (SCALE : ℝ)) / ((j : ℝ) * (100000000000000 : ℝ)) := by
        field_simp [hj_pos.ne']; ring
      rw [heq, le_div_iff₀ (by positivity)]
      linarith

    have hm_le : 1 / (Real.exp (binLo stepInv j) - 1) ≤ (1 : ℝ) / (10 : ℝ) ^ (30 : ℕ) := by
      refine one_div_le_one_div_of_le (by positivity) ?_; linarith only [hexp_110]
    have hm_nn : 0 ≤ 1 / (Real.exp (binLo stepInv j) - 1) :=
      div_nonneg zero_le_one (by linarith only [hexp_110])
    have hlog_le1 : Real.log (binHi stepInv j / binLo stepInv j) ≤ 1 := by
      rw [hlog_eq]
      have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((j - 1 : ℕ) : ℝ) by positivity)
      have : 1 / ((j - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by lia))).mpr (by exact_mod_cast (show 1 ≤ j - 1 by lia))
      linarith only [h1', this]
    have hdiv_le : (Real.log (binHi stepInv j / binLo stepInv j) +
        (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))) /
        (1 - 1 / (Real.exp (binLo stepInv j) - 1)) ≤
        Real.log (binHi stepInv j / binLo stepInv j) + (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
      have h1m : 0 < 1 - 1 / (Real.exp (binLo stepInv j) - 1) := by linarith only [hm_le]
      rw [div_le_iff₀ h1m]
      have hlog_nn : 0 ≤ Real.log (binHi stepInv j / binLo stepInv j) :=
        Real.log_nonneg ((one_le_div hlo_pos).mpr hle)
      nlinarith only [herr_hi_le, hm_le, hm_nn, hlog_le1, hlog_nn]
    have hexp_step : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))) := by
      have h2 : 1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ) ≤ Real.exp (-((4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))) := by
        linarith [Real.add_one_le_exp (-((4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)))]
      calc (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))
          ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) *
              Real.exp (-((4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))) := by
            rw [hexp_log]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) + (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hdiv_le)
    exact (h1.trans hexp_step).trans hsurv.1
  have hsHi_ok : oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) ≤ (box.survivalHi : ℝ) / (SCALE : ℝ) := by
    have h1 : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ) := by
      have hR : ((j - 1 : ℕ) : ℝ) * (100000000000006 : ℝ) * (SCALE : ℝ) ≤
          (box.survivalHi : ℝ) * (j : ℝ) * (100000000000000 : ℝ) := by exact_mod_cast hokSHi
      rw [le_div_iff₀ hS_pos]
      have heq : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) * (SCALE : ℝ) =
          (((j - 1 : ℕ) : ℝ) * (100000000000006 : ℝ) * (SCALE : ℝ)) / ((j : ℝ) * (100000000000000 : ℝ)) := by
        field_simp [hj_pos.ne']; ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    have hexp5 : Real.exp ((5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) ≤ 1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
      have h := exp_le_sum_pow_div_fact_add (x := (5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) (by positivity) (by norm_num) 2
      norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith
    have hexp_step : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)))) ≤
        (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) := by
      calc Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
              (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))))
          ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j) + (5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) :=
            Real.exp_le_exp.mpr (by linarith [herr_lo_le])
        _ = Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) * Real.exp ((5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) :=
            Real.exp_add _ _
        _ ≤ (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) := by
            rw [hexp_log]; exact mul_le_mul_of_nonneg_left hexp5 (by positivity)
    exact (hsurv.2.trans hexp_step).trans h1
  exact ⟨hcnt_ok, hmass_ok, hsq_ok, hokS0, ⟨hsLo_ok, hsHi_ok⟩⟩

private lemma normSci20_ge (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((normSci20 m e).1 : ℝ) * (10 : ℝ) ^ (normSci20 m e).2 := by
  unfold normSci20
  split_ifs
  · have hcd := le_ceilDivN_real m 10 (by decide)
    have h10 : (10 : ℝ) ^ (e + 1) = (10 : ℝ) * (10 : ℝ) ^ e := by
      rw [zpow_add_one₀ (by norm_num), mul_comm]
    dsimp only
    rw [h10]
    have hmul := mul_le_mul_of_nonneg_right hcd (by positivity : 0 ≤ (10 : ℝ) * (10 : ℝ) ^ e)
    have hsimp : ((m : ℝ) / (10 : ℝ)) * ((10 : ℝ) * (10 : ℝ) ^ e) = (m : ℝ) * (10 : ℝ) ^ e := by ring
    linarith
  · exact le_rfl

private lemma checkGrhTailChunk_valid
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv jStart eHi omHi em4Hi : ℕ} {bins : BinTab}
    (hs : 0 < stepInv)
    (h110 : 110 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hem4 : Real.exp (-(1 / (4 * (stepInv : ℝ)))) ≤ (em4Hi : ℝ) / (M20 : ℝ))
    (fuel j mant : ℕ) (e10 : ℤ) (qErr : ℕ) (res : ℕ × ℤ × ℕ)
    (hj1 : 1 ≤ j)
    (hExp : Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (mant : ℝ) * (10 : ℝ) ^ e10)
    (hQ : (12 / 5 : ℝ) * Real.exp (-(((j - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ)))) ≤ (qErr : ℝ) / (M20 : ℝ))
    (hchk : checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins fuel j mant e10 qErr = some res)
    (k : ℕ) (hkStart : jStart ≤ k) (hjk : j ≤ k) (hlt : k < j + fuel) :
    ∃ box : PrimeBinData, bins.get k = some box ∧ PrimeBinValid stepInv k box := by
  induction fuel generalizing j mant e10 qErr with
  | zero => lia
  | succ fuel ih =>
    rcases checkGrhTailChunk_succ hchk with ⟨m', e', q', hstep, hrest⟩
    rcases checkGrhTailStep_eq_some hstep with ⟨hns, hq_eq, hbox_of_ge⟩
    have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
    have hM20_nat : 0 < M20 := by decide
    have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
    set rawM : ℕ := ceilDivN (mant * eHi) M20
    have hExp_raw : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (rawM : ℝ) * (10 : ℝ) ^ e10 := by
      have h1 : Real.exp ((j : ℝ) / (stepInv : ℝ)) =
          Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) * Real.exp (1 / (stepInv : ℝ)) := by
        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      have h2 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ ((mant : ℝ) * (10 : ℝ) ^ e10) * ((eHi : ℝ) / (M20 : ℝ)) := by
        rw [h1]; exact mul_le_mul hExp heHi (Real.exp_pos _).le (by positivity)
      have h3 := le_ceilDivN_real (mant * eHi) M20 hM20_nat
      push_cast at h3
      have h4 : ((mant : ℝ) * (10 : ℝ) ^ e10) * ((eHi : ℝ) / (M20 : ℝ)) =
          (((mant : ℝ) * (eHi : ℝ)) / (M20 : ℝ)) * (10 : ℝ) ^ e10 := by ring
      rw [h4] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (zpow_pos (by norm_num : (0 : ℝ) < 10) _).le)
    have hExp' : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (m' : ℝ) * (10 : ℝ) ^ e' := by
      have hge := normSci20_ge rawM e10
      have hm1 : (normSci20 rawM e10).1 = m' := congrArg Prod.fst hns
      have he1 : (normSci20 rawM e10).2 = e' := congrArg Prod.snd hns
      rw [hm1, he1] at hge
      exact hExp_raw.trans hge
    have hQ' : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) ≤ (q' : ℝ) / (M20 : ℝ) := by
      rw [← hq_eq]
      have h1 : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) =
          ((12 / 5 : ℝ) * Real.exp (-(((j - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ))))) *
            Real.exp (-(1 / (4 * (stepInv : ℝ)))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      have h2 : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) ≤
          ((qErr : ℝ) / (M20 : ℝ)) * ((em4Hi : ℝ) / (M20 : ℝ)) := by
        rw [h1]; exact mul_le_mul hQ hem4 (Real.exp_pos _).le (by positivity)
      have h3 := le_ceilDivN_real (qErr * em4Hi) M20 hM20_nat
      push_cast at h3
      have h4 : ((qErr : ℝ) / (M20 : ℝ)) * ((em4Hi : ℝ) / (M20 : ℝ)) =
          (((qErr : ℝ) * (em4Hi : ℝ)) / (M20 : ℝ)) / (M20 : ℝ) := by ring
      rw [h4] at h2
      exact h2.trans (div_le_div_of_nonneg_right h3 hM20_pos.le)
    rcases eq_or_lt_of_le hjk with rfl | hlt_jk
    · rcases hbox_of_ge hkStart with ⟨box, hget, hokBox⟩
      have hlo_j : 110 ≤ binLo stepInv j := by
        unfold binLo; rw [le_div_iff₀ hsR]
        have : 110 * stepInv ≤ j - 1 := by lia
        exact_mod_cast this
      have hQ_bin : (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ (q' : ℝ) / (M20 : ℝ) := by
        refine Eq.trans_le ?_ hQ'
        unfold binHi; congr 2; ring
      exact ⟨box, hget, primeBinValid_of_checkGrhTailBox hGRH hs hlo_j hExp' hOm hQ_bin hokBox⟩
    · exact ih (j + 1) m' e' q' (by lia) (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
        hrest (by lia) (by lia)

theorem primeGridValidOn_of_checkGrhTailRange
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grid : SharedPrimeGrid} {stepInv jStart jEnd eHi omHi em4Hi : ℕ}
    (hstep : grid.stepInv = stepInv)
    (hs : 0 < stepInv)
    (h110 : 110 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hem4 : Real.exp (-(1 / (4 * (stepInv : ℝ)))) ≤ (em4Hi : ℝ) / (M20 : ℝ))
    (hchk : checkGrhTailRange stepInv jStart jEnd eHi omHi em4Hi grid.bins = true) :
    PrimeGridValidOn grid jStart jEnd := by
  refine ⟨by rwa [hstep], fun j hj1 hj2 => ?_⟩
  unfold checkGrhTailRange at hchk
  rcases Option.isSome_iff_exists.mp hchk with ⟨res, hres⟩
  have h0_exp : Real.exp (((1 - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (M20 : ℝ) * (10 : ℝ) ^ (-20 : ℤ) := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.exp_zero]
    unfold M20; norm_num
  have h0_q : (12 / 5 : ℝ) * Real.exp (-(((1 - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ)))) ≤
      ((24 * 10000000000000000000 : ℕ) : ℝ) / (M20 : ℝ) := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    unfold M20; norm_num
  have hres' := checkGrhTailChunk_valid hGRH hs h110 heHi hOm hem4 jEnd 1 M20 (-20)
    (24 * 10000000000000000000) res le_rfl h0_exp h0_q hres j hj1 (by lia) (by lia)
  rwa [hstep]

theorem sharedGrid1_tail_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValidOn SharedDataInternal.sharedGrid1 111 303 :=
  primeGridValidOn_of_checkGrhTailRange hGRH
    (stepInv := 1) (eHi := E1_HI) (omHi := ONE_M_EM1_HI) (em4Hi := EM4_1_HI)
    rfl (by decide) (by decide)
    (by simpa using exp_one_le_E1_HI)
    (by simpa using one_sub_exp_neg_one_le)
    (by simpa using exp_neg_quarter_le)
    check_sharedGrid1_tail

theorem sharedGridExt1_tail_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValidOn sharedGridExt1 111 1201 :=
  primeGridValidOn_of_checkGrhTailRange hGRH
    (stepInv := 1) (eHi := E1_HI) (omHi := ONE_M_EM1_HI) (em4Hi := EM4_1_HI)
    rfl (by decide) (by decide)
    (by simpa using exp_one_le_E1_HI)
    (by simpa using one_sub_exp_neg_one_le)
    (by simpa using exp_neg_quarter_le)
    check_sharedGridExt1_tail

theorem sharedGrid2_tail_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValidOn SharedDataInternal.sharedGrid2 237 590 :=
  primeGridValidOn_of_checkGrhTailRange hGRH
    (stepInv := 2) (eHi := E2_HI) (omHi := ONE_M_EM2_HI) (em4Hi := EM4_2_HI)
    rfl (by decide) (by decide)
    (by simpa using exp_half_le_E2_HI)
    (by simpa using one_sub_exp_neg_half_le)
    (by rw [show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num]; exact exp_neg_eighth_le)
    check_sharedGrid2_tail

end BuchstabSwitchingK2.FiniteSlabs
