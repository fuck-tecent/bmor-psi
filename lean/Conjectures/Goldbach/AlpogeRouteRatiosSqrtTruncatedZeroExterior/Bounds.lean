import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.Poisson
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.GBLinnikWeilDigammaSharp
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.GBLinnikMajorAnalyticContourDigammaDiff
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.Euler

namespace TruncatedExterior
open Complex
open scoped Classical
noncomputable section

private theorem parity_cases {q : ℕ} (χ : DirichletCharacter ℂ q) :
    parity χ = 0 ∨ parity χ = 1 := by unfold parity; split <;> simp_all

theorem arch_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (a y : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1/16) :
    ‖(digamma ((pt (5/2) y + parity χ)/2) - digamma ((pt a y + parity χ)/2))/2‖ ≤ 12 := by
  let s := (pt a y + parity χ)/2
  let d := (5/2-a)/2
  have hs : 1/4 ≤ s.re := by
    rcases parity_cases χ with h|h <;> simp [s,pt,h,Complex.add_re] <;> linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd' : d ≤ 5/4 := by dsimp [d]; linarith
  have he : (pt (5/2) y + parity χ)/2 = s+(d:ℂ) := by
    dsimp [s,d,pt]; push_cast; ring
  have h := GBLinnikMajorAnalyticContourDigammaDiff.digamma_increment_bound
    (a := 1/4) (by norm_num) hs hd
  have hp : 1/((1/4:ℝ)*(1/4+d)) ≤ 16 := by
    apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hpi : Real.pi^2/6 ≤ 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [he,norm_div]; change ‖digamma (s+(d:ℂ))-digamma s‖/‖(2:ℂ)‖ ≤ _
  rw [show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  linarith only [h, (mul_le_mul_of_nonneg_left (add_le_add hp hpi) hd),hd']

set_option maxHeartbeats 1200000 in
theorem mass_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ) :
    mass q χ y ≤ 3+Real.log (2*(q:ℝ))/2+|y|/4 := by
  let z := (pt (5/2) y+parity χ)/2
  have hr : 1/2 ≤ z.re ∧ z.re ≤ 2 := by
    rcases parity_cases χ with h|h <;> norm_num [z,pt,h,Complex.add_re]
  have hi : z.im = y/2 := by
    rcases parity_cases χ with h|h <;> simp [z,pt,h,Complex.add_im,Complex.mul_im]
  have hlog : Real.log (z.re^2+z.im^2)/2 ≤ 1+|y|/2 := by
    have hpos : 0 < z.re^2+z.im^2 := by nlinarith [sq_nonneg z.im,hr.1,sq_nonneg (z.re-1/2)]
    have hb : z.re^2+z.im^2 ≤ (2+|y|/2)^2 := by
      rw [hi]; nlinarith [sq_abs y,abs_nonneg y,mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 2+z.re by linarith [hr.1])]
    have hbase : 0 < 2+|y|/2 := by positivity
    have h := Real.log_le_log hpos hb
    rw [Real.log_pow] at h
    linarith [Real.log_le_sub_one_of_pos hbase]
  have hD := GBLinnikWeilDigammaSharp.digamma_re_le hr.1
  have hE := AnchorExterior.anchorEuler χ y
  have hpt : pt (5/2) y = (3:ℂ)+(y:ℂ)*I := by norm_num [pt]
  have hE' := (Complex.re_le_norm _).trans hE
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqlog : Real.log ((q:ℝ)/Real.pi) ≤ Real.log (2*(q:ℝ)) := by
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr Real.pi_gt_three.le)]
  unfold mass
  change _ + _ + (digamma z).re/2 ≤ _
  rw [← hpt,logDeriv_apply] at hE'
  linarith
end
end TruncatedExterior
