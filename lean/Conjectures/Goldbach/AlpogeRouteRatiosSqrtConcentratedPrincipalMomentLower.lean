import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalMomentLower.Sinc
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments.Moment
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments
open Set MeasureTheory ConcentratedMoments ConcLower
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalMomentLower : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => (((x^64)*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)

    (19/30 : ℝ) ≤ (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)) := by
  intro sinc w
  let k : ℝ := (22/7)^2/3
  let f (u : ℝ) := u^2*(w u).re
  let L (u : ℝ) := mon 66 u-k*(mon 68 u-2*mon 67 u+mon 66 u)
  have hi : IntegrableOn f (Ioi 0) := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments.2.2.2.2.2.2.2.1
  have hV : IntegrableOn (fun u => mon 68 u-2*mon 67 u+mon 66 u) (Ioi 0) :=
    ((moment 68).1.sub ((moment 67).1.const_mul 2)).add (moment 66).1
  have hL : IntegrableOn L (Ioi 0) := (moment 66).1.sub (hV.const_mul k)
  have hle : (∫ u in Ioi (0:ℝ), L u) ≤ ∫ u in Ioi (0:ℝ), f u := by
    apply setIntegral_mono_on hL hi measurableSet_Ioi
    intro u hu
    have hs : sinc u = Real.sinc (Real.pi*(u-1)) := by
      by_cases h : u=1
      · simp [h,sinc]
      · simp [sinc,h,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr h))]
    have hpi : Real.pi^2 ≤ (22/7:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d20]) 2
    have hsin := lower_sinc (Real.pi*(u-1))
    have hh : 1-k*(u-1)^2 ≤ (sinc u)^2 := by
      rw [hs]; dsimp only [k]
      nlinarith only [hsin,mul_le_mul_of_nonneg_right hpi (sq_nonneg (u-1))]
    have hz := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ u^66*Real.exp (84*(1-u)))
    dsimp only [L,mon,f,w,Complex.ofReal_re]
    convert hz using 1 <;> ring
  have hv : (∫ u in Ioi (0:ℝ), L u) =
      Real.exp 84*(value 66-k*(value 68-2*value 67+value 66)) := by
    have hdiff : IntegrableOn (fun u => mon 68 u-2*mon 67 u) (Ioi (0:ℝ)) := (moment 68).1.sub ((moment 67).1.const_mul 2)
    unfold L
    rw [integral_sub (moment 66).1 (hV.const_mul k),integral_const_mul,
      integral_add hdiff (moment 66).1,
      integral_sub (moment 68).1 ((moment 67).1.const_mul 2),integral_const_mul,
      (moment 66).2,(moment 67).2,(moment 68).2]
    ring
  let v := value 66-k*(value 68-2*value 67+value 66)
  have hv0 : 0 ≤ v := by norm_num [v,k,value,Nat.factorial]
  have he : (2718281/1000000:ℝ)^84 ≤ Real.exp 84 := by
    rw [show Real.exp 84 = Real.exp 1 ^ (84:ℕ) by norm_num [← Real.exp_nat_mul]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  change (19/30:ℝ) ≤ Real.pi/8*(∫ u in Ioi (0:ℝ), f u)
  rw [hv] at hle
  calc
    _ ≤ (157/50/8:ℝ) * ((2718281/1000000)^84*v) := by norm_num [v,k,value,Nat.factorial]
    _ ≤ _ := mul_le_mul (by linarith [Real.pi_gt_d20])
      ((mul_le_mul_of_nonneg_right he hv0).trans hle) (by positivity) (by positivity)
