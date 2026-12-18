import Mathlib

open Complex Metric Finset

private lemma rim (R : ℝ) (a z : ℂ) (ha : ‖a‖ < R) (hz : ‖z‖ = R) :
    ‖(R:ℂ) * (z - a) / ((R:ℂ)^2 - starRingEnd ℂ a * z)‖ = 1 := by
  have hp : 0 < R := (norm_nonneg _).trans_lt ha
  have hn : z - a ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hz; linarith)
  have he : (R:ℂ)^2 - starRingEnd ℂ a * z = starRingEnd ℂ (z-a) * z := by
    rw [map_sub, sub_mul, mul_comm (starRingEnd ℂ z) z, mul_conj, normSq_eq_norm_sq, hz, ofReal_pow]
  rw [he, norm_div, norm_mul, norm_mul, norm_conj, hz, norm_real,
    Real.norm_eq_abs, abs_of_pos hp, mul_comm R, div_self (by positivity)]

theorem Conjectures.TriangleLogSaving.R03b : (∀ (z0 : ℂ) (r R c0 M : ℝ) (m : ℕ) (ρ : Fin m → ℂ) (H g : ℂ → ℂ),
  0 < r → r < R → 0 < c0 → c0 ≤ M →
  (∀ k : Fin m, ‖ρ k - z0‖ ≤ r) →
  DifferentiableOn ℂ g (Metric.closedBall z0 R) →
  (∀ z ∈ Metric.closedBall z0 R,
    H z = (∏ k : Fin m, ((R : ℂ) * (z - ρ k) /
            ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ k - z0) * (z - z0)))) * g z) →
  c0 ≤ ‖H z0‖ →
  (∀ z ∈ Metric.sphere z0 R, ‖H z‖ ≤ M) →
  (m : ℝ) ≤ Real.log (M / c0) / Real.log (R / r)) := by
  intro z r R c M m ρ H g hr hR hc hm hρ hg he hl hM
  have hp := hr.trans hR
  let f := fun w (j : Fin m) => (R:ℂ) * (w - ρ j) /
    ((R:ℂ)^2 - starRingEnd ℂ (ρ j-z) * (w-z))
  have htop : ‖g z‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (Set.Subset.refl _)) _
      (subset_closure (mem_ball_self hp))
    rw [frontier_ball z hp.ne']
    intro w hw
    have hnorm (j) : ‖f w j‖ = 1 := by
      have hh := rim R (ρ j-z) (w-z) ((hρ j).trans_lt hR)
        (by rw [← dist_eq_norm]; exact hw)
      rwa [sub_sub_sub_cancel_right] at hh
    have ht := hM w hw
    rw [he w (sphere_subset_closedBall hw), norm_mul, norm_prod] at ht
    change (∏ j, ‖f w j‖) * ‖g w‖ ≤ M at ht
    simpa [hnorm] using ht
  have hbase (j) : ‖f z j‖ ≤ r/R := by
    unfold f
    rw [sub_self, mul_zero, sub_zero, norm_div, norm_pow, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos hp, norm_sub_rev, div_le_div_iff₀ (by positivity) hp]
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (mul_le_mul_of_nonneg_right (hρ j) (sq_nonneg R))
  rw [he z (mem_closedBall_self hp.le), norm_mul, norm_prod] at hl
  change c ≤ (∏ j, ‖f z j‖) * ‖g z‖ at hl
  have he' : c ≤ (r/R)^m * M := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using hl.trans (mul_le_mul (Finset.prod_le_prod₀
      (fun j _ => norm_nonneg (f z j)) (fun j _ => hbase j)) htop (norm_nonneg _) (by positivity))
  have hu : (R/r)^m ≤ M/c := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hc]
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at he'
    linarith
  rw [le_div_iff₀ (Real.log_pos ((one_lt_div hr).mpr hR)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) hu
