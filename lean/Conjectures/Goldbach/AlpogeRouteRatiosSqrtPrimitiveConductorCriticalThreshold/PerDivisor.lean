import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Analytic

namespace RatiosThreshold.Analytic

theorem uniform_divisor {D loss C₀ v s b : ℝ} {q N : ℕ}
    (hq : 0 < q) (hqn : q ≤ N) (hD : 0 ≤ D) (hc : 0 ≤ C₀) (hb : 0 ≤ b)
    {f : ℝ}
    (bound : f ≤ D*C₀^loss*((64*(q:ℝ)^(-v)+1/8)*(q:ℝ)^s)*
      (1+100*Real.log (2*(q:ℝ)))^b*((1+height q)^5-1)) :
    f ≤ D*C₀^loss*(1+100*Real.log (2*(N:ℝ)))^b*((1+height N)^5-1)*
      (64*(q:ℝ)^(s-v)+(1/8)*(q:ℝ)^s) := by
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have qone : (1:ℝ) ≤ q := by exact_mod_cast hq
  have nle : (q:ℝ) ≤ N := by exact_mod_cast hqn
  have lq : 0 ≤ Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  have cmp : Real.log (2*(q:ℝ)) ≤ Real.log (2*(N:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hh : 0 ≤ height q := by dsimp [height]; linarith
  have ln : 0 ≤ Real.log (2*(N:ℝ)) := lq.trans cmp
  have hhn : height q ≤ height N := by dsimp [height]; linarith
  have z : (64*(q:ℝ)^(-v)+1/8)*(q:ℝ)^s = 64*(q:ℝ)^(s-v)+(1/8)*(q:ℝ)^s := by
    rw [sub_eq_add_neg,Real.rpow_add qpos]; ring
  rw [z] at bound
  apply bound.trans
  calc
    _ ≤ D*C₀^loss*(64*(q:ℝ)^(s-v)+(1/8)*(q:ℝ)^s)*
        (1+100*Real.log (2*(N:ℝ)))^b*((1+height N)^5-1) := by
      have zp : 0 ≤ (1+height q)^5-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
      gcongr <;> positivity
    _ = _ := by ring

end RatiosThreshold.Analytic
