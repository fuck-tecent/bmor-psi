import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright Visio-Vanitas. Extracted the prime-power estimates and adapted imports.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/SmoothMovingHeckeShift.lean
-/

namespace SieveParity.SmoothMovingHeckeShift

open scoped BigOperators

 

 
private lemma hecke_geom_sum_mul (α β : ℂ) :
    ∀ r : ℕ, (∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)) * (α - β) =
      α ^ (r + 1) - β ^ (r + 1)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ]
    have hpull :
        ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r + 1 - j) =
          β * ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : r + 1 - j = (r - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hpull, Nat.sub_self, pow_zero, mul_one, add_mul, mul_assoc, hecke_geom_sum_mul α β r]
    ring

 
theorem hecke_satake_ne {p σ : ℝ} {α β : ℂ}
    (hp : 2 ≤ p) (hσ : 0 < σ) (hα : ‖α‖ = p ^ σ) (hβ : ‖β‖ = p ^ (-σ)) :
    α ≠ β := by
  intro heq
  have hp1 : 1 < p := by linarith
  have h1 : 1 < p ^ σ := Real.one_lt_rpow hp1 hσ
  have h2 : p ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hnorm : ‖α‖ = ‖β‖ := congrArg norm heq
  linarith

 
theorem hecke_geom_sum_eq {p σ : ℝ} {α β : ℂ} (r : ℕ)
    (hp : 2 ≤ p) (hσ : 0 < σ) (hα : ‖α‖ = p ^ σ) (hβ : ‖β‖ = p ^ (-σ)) :
    (α ^ (r + 1) - β ^ (r + 1)) / (α - β) =
      ∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j) := by
  have hsub_ne : α - β ≠ 0 := sub_ne_zero.mpr (hecke_satake_ne hp hσ hα hβ)
  symm
  exact (eq_div_iff hsub_ne).mpr (hecke_geom_sum_mul α β r)


 
theorem hecke_prime_power_lower_bound {p σ : ℝ} {α β : ℂ} (r : ℕ)
    (hp : 2 ≤ p) (hσ : 0 < σ) (hα : ‖α‖ = p ^ σ) (hβ : ‖β‖ = p ^ (-σ)) :
    p ^ ((r : ℝ) * σ) * (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) / (1 + p ^ (-2 * σ)) ≤
      ‖(α ^ (r + 1) - β ^ (r + 1)) / (α - β)‖ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hne : α ≠ β := hecke_satake_ne hp hσ hα hβ
  have hsub_pos : 0 < ‖α - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpow_α : ‖α ^ (r + 1)‖ = p ^ (((r : ℝ) + 1) * σ) := by
    rw [norm_pow, hα, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; push_cast; congr 1; ring
  have hpow_β : ‖β ^ (r + 1)‖ = p ^ (-(((r : ℝ) + 1) * σ)) := by
    rw [norm_pow, hβ, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; push_cast; congr 1; ring
  have hnum_eq :
      p ^ (((r : ℝ) + 1) * σ) * (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) =
        p ^ (((r : ℝ) + 1) * σ) - p ^ (-(((r : ℝ) + 1) * σ)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hp0]; congr 2; ring
  have hnum_ge :
      p ^ (((r : ℝ) + 1) * σ) * (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) ≤
        ‖α ^ (r + 1) - β ^ (r + 1)‖ := by
    rw [hnum_eq, ← hpow_α, ← hpow_β]
    exact norm_sub_norm_le _ _
  have hden_eq : p ^ σ * (1 + p ^ (-2 * σ)) = p ^ σ + p ^ (-σ) := by
    rw [mul_add, mul_one, ← Real.rpow_add hp0]; congr 2; ring
  have hden_le : ‖α - β‖ ≤ p ^ σ * (1 + p ^ (-2 * σ)) := by
    rw [hden_eq, ← hα, ← hβ]
    exact norm_sub_le α β
  have hden_pos : 0 < p ^ σ * (1 + p ^ (-2 * σ)) := by positivity
  have hlhs_eq :
      p ^ ((r : ℝ) * σ) * (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) / (1 + p ^ (-2 * σ)) =
        p ^ (((r : ℝ) + 1) * σ) * (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) /
          (p ^ σ * (1 + p ^ (-2 * σ))) := by
    have hsplit : p ^ (((r : ℝ) + 1) * σ) = p ^ ((r : ℝ) * σ) * p ^ σ := by
      rw [← Real.rpow_add hp0]
      congr 1
      ring
    have hps_ne : p ^ σ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp0 σ)
    rw [hsplit]
    field_simp [hps_ne]
  rw [hlhs_eq, norm_div]
  calc
    p ^ (((r : ℝ) + 1) * σ) * (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) /
        (p ^ σ * (1 + p ^ (-2 * σ)))
      ≤ ‖α ^ (r + 1) - β ^ (r + 1)‖ / (p ^ σ * (1 + p ^ (-2 * σ))) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le
    _ ≤ ‖α ^ (r + 1) - β ^ (r + 1)‖ / ‖α - β‖ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hsub_pos hden_le


 
theorem hecke_prime_power_lower_bound_three_eighths {p σ : ℝ} {α β : ℂ} (r : ℕ)
    (hp : 2 ≤ p) (hσ : 0 < σ) (hα : ‖α‖ = p ^ σ) (hβ : ‖β‖ = p ^ (-σ))
    (hsize : 2 ≤ p ^ (((r : ℝ) + 1) * σ)) :
    (3 / 8 : ℝ) * p ^ ((r : ℝ) * σ) ≤
      ‖∑ j ∈ Finset.range (r + 1), α ^ j * β ^ (r - j)‖ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  rw [← hecke_geom_sum_eq r hp hσ hα hβ]
  have hmain := hecke_prime_power_lower_bound r hp hσ hα hβ
  set A : ℝ := p ^ (((r : ℝ) + 1) * σ)
  have hA_sq : (4 : ℝ) ≤ A ^ (2 : ℕ) := by nlinarith only [hsize]
  have hnum_inv : p ^ (-2 * ((r : ℝ) + 1) * σ) = (A ^ (2 : ℕ))⁻¹ := by
    have hmul : -2 * ((r : ℝ) + 1) * σ = (((r : ℝ) + 1) * σ) * (-((2 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hmul, Real.rpow_mul hp0.le, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hnum_le : p ^ (-2 * ((r : ℝ) + 1) * σ) ≤ 1 / 4 := by
    rw [hnum_inv, one_div]
    exact inv_anti₀ (by norm_num) hA_sq
  have hnum_ge : (3 / 4 : ℝ) ≤ 1 - p ^ (-2 * ((r : ℝ) + 1) * σ) := by linarith
  have hden_lt : p ^ (-2 * σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hden_le : 1 + p ^ (-2 * σ) ≤ 2 := by linarith
  have hden_pos : 0 < 1 + p ^ (-2 * σ) := by positivity
  have hfrac :
      (3 / 8 : ℝ) ≤ (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) / (1 + p ^ (-2 * σ)) := by
    calc
      (3 / 8 : ℝ) = (3 / 4 : ℝ) / 2 := by norm_num
      _ ≤ (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) / 2 :=
        div_le_div_of_nonneg_right hnum_ge (by norm_num)
      _ ≤ (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) / (1 + p ^ (-2 * σ)) :=
        div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  have hscale :
      (3 / 8 : ℝ) * p ^ ((r : ℝ) * σ) ≤
        p ^ ((r : ℝ) * σ) * (1 - p ^ (-2 * ((r : ℝ) + 1) * σ)) / (1 + p ^ (-2 * σ)) := by
    rw [mul_div_assoc, mul_comm (3 / 8 : ℝ)]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  exact le_trans hscale hmain

end SieveParity.SmoothMovingHeckeShift
