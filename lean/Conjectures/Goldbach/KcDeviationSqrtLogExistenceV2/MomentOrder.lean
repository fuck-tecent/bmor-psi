import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PrimeMinorMoment

open Filter Real MeasureTheory

namespace KcSqrtLogArcs

theorem moment_order (d : ℕ) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∃ s : ℕ, 32 ≤ s ∧ 4*(d:ℝ) < c*s ∧ 3 < θ*s := by
  obtain ⟨s, hs⟩ := exists_nat_gt (max 32 (max (4*(d:ℝ)/c) (3/θ)))
  have h32 : (32:ℝ) < s := (le_max_left _ _).trans_lt hs
  have h := (le_max_right _ _).trans_lt hs
  refine ⟨s, by exact_mod_cast h32.le, ?_, ?_⟩
  · simpa only [mul_comm] using (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt h)
  · simpa only [mul_comm] using (div_lt_iff₀ hθ).mp ((le_max_right _ _).trans_lt h)

theorem moment_budget {d s : ℕ} {c θ ρ : ℝ}
    (hc : (d:ℝ) < c*s) (hθ : 3 < θ*s) (hρ : 0 < ρ) :
    ∀ᶠ P : ℝ in atTop, ∀ᶠ Y : ℝ in atTop,
      P*Y^d*((Y^(-c))^s + 512*P^(2-θ*s)/Y^d) ≤ ρ := by
  have hp := tendsto_rpow_neg_atTop (show 0 < θ*s-3 by linarith)
  filter_upwards [hp.eventually_lt_const (show 0 < ρ/1024 by positivity), eventually_gt_atTop (0:ℝ)]
    with P hP hp0
  have hy := tendsto_rpow_neg_atTop (show 0 < c*s-d by linarith)
  filter_upwards [hy.eventually_lt_const (show 0 < ρ/(2*P) by positivity), eventually_gt_atTop (0:ℝ)]
    with Y hY hy0
  change P^(-(θ*s-3)) < _ at hP
  change Y^(-(c*s-d)) < _ at hY
  have he1 : Y^d*(Y^(-c))^s = Y^(-(c*s-d)) := by
    rw [← Real.rpow_natCast Y, ← Real.rpow_natCast (Y^(-c)), ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]
    congr 1
    ring
  have he2 : P*P^(2-θ*s) = P^(-(θ*s-3)) := by
    conv_lhs => lhs; rw [← Real.rpow_one P]
    rw [← Real.rpow_add hp0]
    congr 1
    ring
  have hyb := (lt_div_iff₀ (by positivity : 0 < 2*P)).mp hY
  calc
    _ = P*(Y^d*(Y^(-c))^s) + 512*(P*P^(2-θ*s)) := by field_simp <;> ring
    _ ≤ ρ := by rw [he1,he2]; linarith

end KcSqrtLogArcs
