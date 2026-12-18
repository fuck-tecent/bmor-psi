import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter
open scoped Topology

namespace MX6Asymptotic

theorem squared_log_ratio_tendsto (K v : ℝ) :
    Tendsto (fun x : ℝ => v * (1 + 2 * K * Real.log x) ^ 2 / x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [id_eq] using
      (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have hh := (h0.add ((h1.const_mul (4 * K)).add (h2.const_mul (4 * K ^ 2)))).const_mul v
  have he : (fun x : ℝ => v * (1 + 2 * K * Real.log x) ^ 2 / x) =
      (fun x : ℝ => v * ((1 / x) + (4 * K * (Real.log x / x) +
        4 * K ^ 2 * (Real.log x ^ 2 / x)))) := by
    funext x
    ring
  rw [he]
  simpa only [Pi.add_apply, mul_zero, add_zero] using hh

theorem eventually_peak_distortion_lt (K u v : ℝ) (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop,
      v * (1 + 2 * K * Real.log (Real.log (N : ℝ))) ^ 2 < u * Real.log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ =>
      v * (1 + 2 * K * Real.log (Real.log (N : ℝ))) ^ 2 / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (squared_log_ratio_tendsto K v).comp hlog
  filter_upwards [ht.eventually (gt_mem_nhds hu), hlog.eventually (eventually_gt_atTop 0)]
    with N hN hpos
  exact (div_lt_iff₀ hpos).mp hN

theorem not_unbounded_log_comparison (K u v : ℝ) (hu : 0 < u) :
    ¬ (∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
      u * Real.log (N : ℝ) ≤ v * (1 + 2 * K * Real.log (Real.log (N : ℝ))) ^ 2) := by
  intro h
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (eventually_peak_distortion_lt K u v hu)
  obtain ⟨N, hNX, hbad⟩ := h N0
  exact (not_le_of_gt (hN0 N hNX)) hbad

end MX6Asymptotic
