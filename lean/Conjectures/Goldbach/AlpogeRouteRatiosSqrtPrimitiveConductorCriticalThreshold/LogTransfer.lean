import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Threshold
import Mathlib.Tactic.Positivity

namespace RatiosThreshold

theorem log_transfer (N X b γ : ℝ) (hx : 1 ≤ X) (hN : X ≤ N)
    (hb : 0 ≤ b) (hg : 0 < γ)
    (maximum : ∀ (γ m u₀ : ℝ), 0 < γ → 0 ≤ m → 0 < u₀ →
      ∀ x : ℝ, u₀ ≤ x →
      x^m*Real.exp (-γ*x) ≤ (max u₀ (m/γ))^m*Real.exp (-γ*max u₀ (m/γ))) :
    let a : ℝ := 61/30
    let u := max (Real.log (2*X)+a) ((b+5)/γ)
    N^(-γ)*(1+100*Real.log (2*N))^b*((1+(30*Real.log (2*N)+60))^5-1) ≤
      100^b*30^5*Real.exp (γ*(Real.log 2+a-u))*u^(b+5) := by
  intro a u
  let x := Real.log (2*N)+a
  have hX : 0 < X := by linarith
  have hn : 0 < N := by linarith
  have hL : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
  have hL' : 0 ≤ Real.log (2*N) := Real.log_nonneg (by linarith)
  have leq : Real.log (2*X)+a ≤ x := by
    dsimp [x]
    exact add_le_add_left (Real.log_le_log (by positivity) (by linarith)) _
  have xpos : 0 < x := by dsimp [x,a]; linarith
  have hmax := maximum γ (b+5) (Real.log (2*X)+a) hg (by linarith)
    (by dsimp [a]; linarith) x leq
  change x^(b+5)*Real.exp (-γ*x) ≤ u^(b+5)*Real.exp (-γ*u) at hmax
  have base : (1+100*Real.log (2*N))^b ≤ (100*x)^b := by
    apply Real.rpow_le_rpow (by positivity) _ hb
    dsimp [x,a]; linarith
  have height : 1+(30*Real.log (2*N)+60) = 30*x := by dsimp [x,a]; ring
  have fac : N^(-γ) = Real.exp (γ*(Real.log 2+a))*Real.exp (-γ*x) := by
    rw [Real.rpow_def_of_pos hn,← Real.exp_add]
    congr 1
    dsimp [x]; rw [Real.log_mul (by norm_num) hn.ne']; ring
  have hpow : 1 ≤ (1+(30*Real.log (2*N)+60))^5 := one_le_pow₀ (by linarith)
  have pre := mul_le_mul base (show (1+(30*Real.log (2*N)+60))^5-1 ≤ (30*x)^5 by
    rw [height]; linarith) (sub_nonneg.mpr hpow) (Real.rpow_nonneg (by positivity) b)
  have lead := mul_le_mul_of_nonneg_left pre (Real.rpow_nonneg hn.le (-γ))
  calc
    _ = N^(-γ)*((1+100*Real.log (2*N))^b*((1+(30*Real.log (2*N)+60))^5-1)) := by ring
    _ ≤ _ := lead
    _ = ((100:ℝ)^b*30^5*Real.exp (γ*(Real.log 2+a)))*(x^(b+5)*Real.exp (-γ*x)) := by
      rw [fac, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 100) xpos.le,
          Real.rpow_add xpos, Real.rpow_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = _ := by
      rw [show γ*(Real.log 2+a-u) = γ*(Real.log 2+a)+(-γ*u) by ring,Real.exp_add]
      ring

end RatiosThreshold
