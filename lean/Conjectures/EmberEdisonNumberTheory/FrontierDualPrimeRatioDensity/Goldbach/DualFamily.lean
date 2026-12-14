import Conjectures.EmberEdisonNumberTheory.FrontierDualPrimeRatios
import Conjectures.EmberEdisonNumberTheory.FrontierDualPrimeRatioDensity.Goldbach.DualFamilyAux1
import Conjectures.EmberEdisonNumberTheory.FrontierDualPrimeRatioDensity.Goldbach.DualFamilyAux2
import Conjectures.EmberEdisonNumberTheory.FrontierDualPrimeRatioDensity.Goldbach.MajorArcGRH

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DualFamily (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DualFamily
open Finset

theorem corr_nuF_eq_zero (N : ℕ) [NeZero N] (c : (ZMod N)ˣ) (hc : c ∉ ratioSet N) :
    corr (nuF N) (c : ZMod N) = 0 := by
  unfold corr
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  have h1 : nuF N (y : ZMod N) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : nuF N ((c : ZMod N) * (y : ZMod N)) ≠ 0 := right_ne_zero_of_mul hne
  have hy : y ∈ primeUnits N := by
    unfold primeUnits
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hp
    exact h1 (by simp [nuF, hp])
  have hcy : c * y ∈ primeUnits N := by
    unfold primeUnits
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hp
    rw [Units.val_mul] at hp
    exact h2 (by simp [nuF, hp])
  apply hc
  refine Finset.mem_image.mpr ⟨(c * y, y), Finset.mem_product.mpr ⟨hcy, hy⟩, ?_⟩
  show c * y * y⁻¹ = c
  rw [mul_inv_cancel_right]

theorem one_le_log_nat (N : ℕ) (hN : 3 ≤ N) : (1 : ℝ) ≤ Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le hN0]
  have := Real.exp_one_lt_d9
  linarith

theorem sumNu_between {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hsmall : (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 + 1 ≤ (N : ℝ) / 4) :
    3 * (N : ℝ) / 4 ≤ ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) ∧
      ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) ≤ 5 * (N : ℝ) / 4 := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hSabs := sumNu_sub_le hK0 hK hN
  rw [hcast] at hSabs
  have h1 := (abs_le.mp hSabs).1
  have h2 := (abs_le.mp hSabs).2
  constructor <;> linarith

theorem mean_ge_half {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hsmall : (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 + 1 ≤ (N : ℝ) / 4) :
    (N : ℝ) / 2 ≤ (∑ y : (ZMod N)ˣ, nuF N (y : ZMod N)) ^ 2 / (N.totient : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hS3, -⟩ := sumNu_between hK0 hK N hN hsmall
  have hφ : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hφN : (N.totient : ℝ) ≤ N := by exact_mod_cast Nat.totient_le N
  rw [le_div_iff₀ hφ]
  have e1 : (N : ℝ) / 2 * (N.totient : ℝ) ≤ (N : ℝ) / 2 * N :=
    mul_le_mul_of_nonneg_left hφN (by positivity)
  have e2 : (3 * (N : ℝ) / 4) ^ 2 ≤
      (∑ y : (ZMod N)ˣ, nuF N (y : ZMod N)) ^ 2 := pow_le_pow_left₀ (by positivity) hS3 2
  nlinarith [sq_nonneg (N : ℝ)]

theorem large_bound {K : ℝ} (hK0 : 0 ≤ K) (hK : CharSumBound K) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hsmall : (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 + 1 ≤ (N : ℝ) / 4) :
    ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) ≤
      5 * (9 * K + 2) ^ 2 * Real.log N ^ 5 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog1 := one_le_log_nat N hN
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (9 * K + 2) * Real.sqrt N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hS4 := (sumNu_between hK0 hK N hN hsmall).2
  have hm := mean_ge_half hK0 hK N hN hsmall
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) := ⟨_, rfl⟩
  rw [← hS] at hS4 hm
  have hA : ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖gcoef (fun a => (nuF N a : ℂ)) χ‖ ^ 2 ≤ E ^ 2 := fun χ hχ => by
    rw [hE]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gcoef_nuF_le hK0 hK hN χ hχ) 2
  have hcount := card_mul_sq_le (nuF N) (E ^ 2) (by positivity) hA
    (Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N))
    (fun c hc => corr_nuF_eq_zero N c (Finset.mem_filter.mp hc).2)
  rw [← hS] at hcount
  have hsq := sum_nuF_sq_le (N := N)
  rw [← hS] at hsq
  have hE2 : E ^ 2 = (9 * K + 2) ^ 2 * N * Real.log N ^ 4 := by
    rw [hE, mul_pow, mul_pow, Real.sq_sqrt hN0.le]
    ring
  have h1 : ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
      ((N : ℝ) / 2) ^ 2 ≤ E ^ 2 * (Real.log N * (5 * N / 4)) := by
    calc ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
          ((N : ℝ) / 2) ^ 2
        ≤ ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
            (S ^ 2 / (N.totient : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (Nat.cast_nonneg _)
      _ ≤ E ^ 2 * ∑ y : (ZMod N)ˣ, nuF N (y : ZMod N) ^ 2 := hcount
      _ ≤ E ^ 2 * (Real.log N * S) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ E ^ 2 * (Real.log N * (5 * N / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS4 (by linarith))
            (by positivity)
  have h2 : ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
      ((N : ℝ) ^ 2 / 4) ≤
      (5 * (9 * K + 2) ^ 2 * Real.log N ^ 5) * ((N : ℝ) ^ 2 / 4) := by
    calc ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
          ((N : ℝ) ^ 2 / 4)
        = ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) *
            ((N : ℝ) / 2) ^ 2 := by ring
      _ ≤ E ^ 2 * (Real.log N * (5 * N / 4)) := h1
      _ = (5 * (9 * K + 2) ^ 2 * Real.log N ^ 5) * ((N : ℝ) ^ 2 / 4) := by
          rw [hE2]; ring
  exact le_of_mul_le_mul_right h2 (by positivity)

theorem dual_family_exceptional (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) ≤
        C * (Real.log N) ^ 5 := by
  obtain ⟨K, hK0, hK⟩ := charSumBound_of_GRH H
  obtain ⟨N₀, hN₀⟩ := exists_N0 (9 * K + 2) (by positivity)
  refine ⟨5 * (9 * K + 2) ^ 2 + N₀ + 1, by positivity, ?_⟩
  intro N _ hN
  have hlog1 := one_le_log_nat N hN
  have hlog5 : (1 : ℝ) ≤ Real.log N ^ 5 := one_le_pow₀ hlog1
  by_cases hbig : N₀ ≤ N
  · have h := large_bound hK0.le hK N hN (hN₀ N hbig)
    calc _ ≤ 5 * (9 * K + 2) ^ 2 * Real.log N ^ 5 := h
      _ ≤ (5 * (9 * K + 2) ^ 2 + N₀ + 1) * Real.log N ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
          linarith
  · have hcard : ((Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card : ℝ) ≤
        (N₀ : ℝ) := by
      have h1 : (Finset.univ.filter (fun c : (ZMod N)ˣ => c ∉ ratioSet N)).card ≤ N := by
        calc _ ≤ (Finset.univ : Finset (ZMod N)ˣ).card := Finset.card_filter_le _ _
          _ = N.totient := by rw [Finset.card_univ, ZMod.card_units_eq_totient]
          _ ≤ N := Nat.totient_le N
      have h2 : N ≤ N₀ := (not_le.mp hbig).le
      exact_mod_cast h1.trans h2
    calc _ ≤ (N₀ : ℝ) := hcard
      _ ≤ (N₀ : ℝ) * Real.log N ^ 5 := by
          have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
          nlinarith
      _ ≤ (5 * (9 * K + 2) ^ 2 + N₀ + 1) * Real.log N ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (0 : ℝ) ≤ 5 * (9 * K + 2) ^ 2 := by positivity
          linarith

end Goldbach.DualFamily
