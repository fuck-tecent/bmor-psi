import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source ShortPrimeIntervals (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace GoldbachBridge.RoughReflection

open Finset Filter
open scoped Topology

theorem pnt_theta_div_tendsto : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Goldbach.Semiprime.eventually_theta_error LFunction_eq_zero_re
    (show 0 < ε / 2 by positivity), eventually_ge_atTop (1 : ℝ)] with u hu hu₁
  have hpos : 0 < u := zero_lt_one.trans_le hu₁
  rw [Real.dist_eq, ← div_self hpos.ne', ← sub_div, abs_div, abs_of_pos hpos]
  exact ((div_le_iff₀ hpos).2 hu).trans_lt (by linarith)

private theorem scaled_theta_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℕ => Chebyshev.theta (c*(X : ℝ))/X) atTop (𝓝 c) := by
  have hs : Tendsto (fun X : ℕ => c*(X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h := (pnt_theta_div_tendsto.comp hs).mul_const c
  rw [one_mul] at h
  refine h.congr (fun X => ?_)
  change Chebyshev.theta (c*(X : ℝ))/(c*X)*c = _
  rw [mul_comm c (X : ℝ), div_mul_eq_div_div, div_mul_cancel₀ _ hc.ne']

theorem prime_proportional_interval_count_lower_four {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ((b-a)/4)*(X : ℝ) ≤
      ((Nat.primesLE ⌊b*(X : ℝ)⌋₊ \ Nat.primesLE ⌊a*(X : ℝ)⌋₊).card : ℝ)*Real.log X := by
  have hlim := (scaled_theta_div (ha.trans hab)).sub (scaled_theta_div ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_const_lt (show (b-a)/2 < b-a by linarith))
  refine ⟨max N 2,?_⟩
  intro X hX
  have htwo : (2 : ℝ) ≤ X := by exact_mod_cast ((le_max_right N 2).trans hX)
  have hxp : (0 : ℝ) < X := by linarith
  have hgap := hN X ((le_max_left N 2).trans hX)
  change (b-a)/2 < Chebyshev.theta (b*X)/X-Chebyshev.theta (a*X)/X at hgap
  rw [← sub_div, lt_div_iff₀ hxp] at hgap
  let S := Nat.primesLE ⌊b*(X : ℝ)⌋₊ \ Nat.primesLE ⌊a*(X : ℝ)⌋₊
  have hsub := Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le hxp.le))
  have hdiff : Chebyshev.theta (b*X)-Chebyshev.theta (a*X) = ∑ p ∈ S, Real.log p := by
    simp only [Chebyshev.theta_eq_sum_primesLE]
    exact (sum_sdiff_eq_sub hsub).symm
  have hw : (∑ p ∈ S, Real.log p) ≤ (S.card : ℝ)*(2*Real.log X) := by
    calc
      _ ≤ ∑ _p ∈ S, 2*Real.log X := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpF,hprime⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
        have hpf := (Nat.le_floor_iff (mul_nonneg (ha.trans hab).le hxp.le)).mp hpF
        have hpsq : (p : ℝ) ≤ (X : ℝ)^2 := hpf.trans
          ((mul_le_mul_of_nonneg_right hb hxp.le).trans (by nlinarith only [mul_le_mul_of_nonneg_right htwo hxp.le]))
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hpsq
      _ = _ := by simp
  rw [hdiff] at hgap
  change (b-a)/4*(X : ℝ) ≤ (S.card : ℝ)*Real.log X
  linarith only [hgap,hw]

theorem prime_proportional_interval_count_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ((b-a)/8)*(X : ℝ) ≤
      ((Nat.primesLE ⌊b*(X : ℝ)⌋₊ \ Nat.primesLE ⌊a*(X : ℝ)⌋₊).card : ℝ)*Real.log X := by
  obtain ⟨T,hT⟩ := prime_proportional_interval_count_lower_four ha hab hb
  exact ⟨T,fun X hX => (mul_le_mul_of_nonneg_right (by linarith : (b-a)/8 ≤ (b-a)/4)
    (Nat.cast_nonneg X)).trans (hT X hX)⟩

end GoldbachBridge.RoughReflection
