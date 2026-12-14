import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ModelCountAux3 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.ModelCount

open Finset

lemma step_ineq_odd (x : ℝ) (hx : 0 ≤ x) :
    3 / 2 * ((4 * x + 5) / (4 * x + 6)) * (1 + (4 * (x + 2) ^ 2)⁻¹)
      ≤ 3 / 2 * ((4 * (x + 1) + 5) / (4 * (x + 1) + 6)) := by
  have h1 : (4 * x + 6) ≠ 0 := by positivity
  have h2 : (4 * (x + 1) + 6) ≠ 0 := by positivity
  have h3 : (x + 2) ≠ 0 := by positivity
  have e : 3 / 2 * ((4 * (x + 1) + 5) / (4 * (x + 1) + 6))
      - 3 / 2 * ((4 * x + 5) / (4 * x + 6)) * (1 + (4 * (x + 2) ^ 2)⁻¹)
      = 3 / 2 * (4 * x + 14) / ((4 * (x + 1) + 6) * (4 * x + 6) * (4 * (x + 2) ^ 2)) := by
    field_simp
    ring
  have hnn : 0 ≤ 3 / 2 * (4 * x + 14) /
      ((4 * (x + 1) + 6) * (4 * x + 6) * (4 * (x + 2) ^ 2)) := by positivity
  linarith

lemma prod_one_add_inv_four_sq_le (K : ℕ) :
    ∏ k ∈ Icc 1 K, (1 + (4 * (k : ℝ) ^ 2)⁻¹) ≤ 3 / 2 := by
  have key : ∀ n : ℕ, ∏ k ∈ Icc 1 (n + 1), (1 + (4 * (k : ℝ) ^ 2)⁻¹)
      ≤ 3 / 2 * ((4 * (n : ℝ) + 5) / (4 * (n : ℝ) + 6)) := by
    intro n
    induction n with
    | zero => norm_num [Finset.Icc_self]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
      have hc : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hc, hc2]
      have hpos : (0 : ℝ) ≤ 1 + (4 * ((n : ℝ) + 2) ^ 2)⁻¹ := by positivity
      exact (mul_le_mul_of_nonneg_right ih hpos).trans (step_ineq_odd n (Nat.cast_nonneg n))
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    refine (key n).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (4 * (n : ℝ) + 5) / (4 * (n : ℝ) + 6) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith

theorem sum_inv_totient_sq_odd_le (y : ℕ) :
    ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ ≤ 3 / 2 := by
  have hterm : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ = ∏ p ∈ r.primeFactors, ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro r hr
    have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.1
    rw [totient_eq_prod_of_squarefree r hsq, Nat.cast_prod, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib]
  have hsub : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      r.primeFactors ⊆ (Icc 3 y).filter (fun p => ¬ 2 ∣ p) := by
    intro r hr p hp
    have hr' := Finset.mem_filter.mp hr
    have hr1 := Finset.mem_Icc.mp hr'.1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ r := Nat.le_of_dvd (by omega) hpd
    have hp2 : ¬ 2 ∣ p := fun h => hr'.2.2 (h.trans hpd)
    have hp2' := hpp.two_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple.trans hr1.2⟩, hp2⟩
  have h1 : ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
        (((Nat.totient r : ℝ)) ^ 2)⁻¹
      ≤ ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹) := by
    rw [Finset.sum_congr rfl hterm]
    exact sum_prod_primeFactors_le _ _ (fun p => ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
      (fun r hr => (Finset.mem_filter.mp hr).2.1) hsub (fun p _ => by positivity)
  have h2 : ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
      ≤ ∏ k ∈ Icc 1 y, (1 + (4 * (k : ℝ) ^ 2)⁻¹) := by
    have hfp : ∀ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p),
        1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹ = 1 + (4 * ((p / 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp3 := (Finset.mem_Icc.mp hp'.1).1
      have hp2 := hp'.2
      have hnat : p - 1 = 2 * (p / 2) := by omega
      have hcast : (((p - 1 : ℕ) : ℝ)) ^ 2 = 4 * ((p / 2 : ℕ) : ℝ) ^ 2 := by
        rw [hnat, Nat.cast_mul, mul_pow]
        norm_num
      rw [hcast]
    have hinj : Set.InjOn (fun p : ℕ => p / 2)
        (((Icc 3 y).filter (fun p => ¬ 2 ∣ p) : Finset ℕ) : Set ℕ) := by
      intro p hp p' hp' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
      have h' : p / 2 = p' / 2 := h
      omega
    calc ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
        = ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + (4 * ((p / 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
          Finset.prod_congr rfl hfp
      _ = ∏ k ∈ ((Icc 3 y).filter (fun p => ¬ 2 ∣ p)).image (fun p : ℕ => p / 2),
            (1 + (4 * (k : ℝ) ^ 2)⁻¹) :=
          (Finset.prod_image (f := fun k : ℕ => (1 + (4 * (k : ℝ) ^ 2)⁻¹)) hinj).symm
      _ ≤ ∏ k ∈ Icc 1 y, (1 + (4 * (k : ℝ) ^ 2)⁻¹) := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀
          · intro k hk
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
            have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k _
            exact add_nonneg zero_le_one (by positivity)
          · intro k hk hks
            have hrec : 0 ≤ (4 * (k : ℝ) ^ 2)⁻¹ := by positivity
            linarith
  exact h1.trans (h2.trans (prod_one_add_inv_four_sq_le y))

end Goldbach.ModelCount
