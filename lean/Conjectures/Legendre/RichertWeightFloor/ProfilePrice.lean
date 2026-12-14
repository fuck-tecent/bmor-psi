import Conjectures.Legendre.RichertWeightFloor.ProfileSigned

section ProfilePriceBasePart

open Set MeasureTheory

namespace LegendreFloor.Sieve
noncomputable section

/-- The one-dimensional price before any support losses. -/
def priceIntegrand (θ v : ℝ) : ℝ := upperMain (θ-v) (1/8) * ((1-2*v)/v)

def profilePrice (θ : ℝ) : ℝ := ∫ v in (1/8 : ℝ)..(1/2), priceIntegrand θ v

theorem priceIntegrand_continuousOn {θ : ℝ} (h : 1/2 < θ) :
    ContinuousOn (priceIntegrand θ) (Icc (1/8 : ℝ) (1/2)) := by
  intro v hv
  have hv₀ : 0 < v := by linarith [hv.1]
  have hd : 0 < θ-v := by linarith [hv.2]
  have hm : ContinuousAt (fun t => upperMain (θ-t) (1/8)) v :=
    upperMain_continuousAt (continuousAt_const.sub continuousAt_id)
      continuousAt_const hd (by norm_num)
  have hw : ContinuousAt (fun t => (1-2*t)/t) v :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div continuousAt_id hv₀.ne'
  exact (hm.mul hw).continuousWithinAt

/-- Taylor majorant of log(1+x)/(2+x) at 2/3 with its centre value rounded up. -/
def profilePolyDeriv (x : ℝ) : ℝ :=
    (1572637977 / 9175040000000) +
    (1304963600697 / 2621440000000) * x +
    (-2555452881333 / 5242880000000) * x^2 +
    (3921652051101 / 10485760000000) * x^3 +
    (-4983889918851 / 20971520000000) * x^4 +
    (4826223445419 / 41943040000000) * x^5 +
    (-3056823063783 / 83886080000000) * x^6 +
    (6476191313337 / 1174405120000000) * x^7

/-- The corresponding polynomial upper envelope of the normalized sieve function. -/
def profilePoly (x : ℝ) : ℝ :=
    1 +
    (1572637977 / 9175040000000) * x +
    (1304963600697 / 5242880000000) * x^2 +
    (-851817627111 / 5242880000000) * x^3 +
    (3921652051101 / 41943040000000) * x^4 +
    (-4983889918851 / 104857600000000) * x^5 +
    (1608741148473 / 83886080000000) * x^6 +
    (-3056823063783 / 587202560000000) * x^7 +
    (6476191313337 / 9395240960000000) * x^8

end
end LegendreFloor.Sieve

end ProfilePriceBasePart

section ProfileTaylorPart

namespace LegendreFloor.Sieve

open MeasureTheory
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable section

theorem leafUpperProfile_eq_integral {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    leafUpperProfile (3 + x) = 1 + ∫ u in (0 : ℝ)..x, Real.log (1 + u) / (2 + u) := by
  have h3 : (3 : ℝ) ≤ 3 + x := by linarith
  have h5 : 3 + x ≤ 5 := by linarith
  have hs : 1 < 3 + x := by linarith
  have hAmp : suzukiLowerSieveAmplitude = jr1965DelayConstant :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract
  have hC : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  have hFormula := suzukiContinuousUpperFactor_eq_second_source_formula
    jr1965Section13HatSourceContract h3 h5
  have hshift :
      (∫ u in (0 : ℝ)..x, Real.log (1 + u) / (2 + u)) =
        ∫ t in (2 : ℝ)..(3 + x - 1), Real.log (t - 1) / t := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := x)
      (fun t : ℝ => Real.log (t - 1) / t) 2
    rw [zero_add, show x + 2 = 3 + x - 1 by ring] at h
    calc
      _ = ∫ u in (0 : ℝ)..x, Real.log (u + 2 - 1) / (u + 2) := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp only
        rw [show 1 + u = u + 2 - 1 by ring, add_comm (2 : ℝ) u]
      _ = _ := h
  rw [leafUpperProfile, ← leaf_suzuki_canonical.1 (3 + x) hs, hFormula, hAmp, ← hshift]
  field_simp [hC.ne', (by linarith : 3 + x ≠ 0)]

private lemma profilePoly_hasDerivAt (x : ℝ) : HasDerivAt profilePoly (profilePolyDeriv x) x := by
  have hpow (n : ℕ) (a : ℝ) :
      HasDerivAt (fun t : ℝ => a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x :=
    (hasDerivAt_pow n x).const_mul a
  have h₀ : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have h₁ := (hasDerivAt_id x).const_mul (1572637977 / 9175040000000)
  have h := h₀.add h₁
    |>.add (hpow 2 (1304963600697 / 5242880000000))
    |>.add (hpow 3 (-851817627111 / 5242880000000))
    |>.add (hpow 4 (3921652051101 / 41943040000000))
    |>.add (hpow 5 (-4983889918851 / 104857600000000))
    |>.add (hpow 6 (1608741148473 / 83886080000000))
    |>.add (hpow 7 (-3056823063783 / 587202560000000))
    |>.add (hpow 8 (6476191313337 / 9395240960000000))
  exact h.congr_deriv (by norm_num [profilePolyDeriv, id_eq]; ring)

private lemma continuous_profilePolyDeriv : Continuous profilePolyDeriv := by
  unfold profilePolyDeriv
  fun_prop

theorem profilePoly_eq_integral (x : ℝ) :
    profilePoly x = 1 + ∫ u in (0 : ℝ)..x, profilePolyDeriv u := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => profilePoly_hasDerivAt u) (continuous_profilePolyDeriv.intervalIntegrable 0 x)]
  have h₀ : profilePoly 0 = 1 := by norm_num [profilePoly]
  rw [h₀]
  ring

theorem leafUpperProfile_poly_of_major
    (hmajor : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x) / (2 + x) ≤ profilePolyDeriv x)
    {s : ℝ} (hs : 3 ≤ s) (hs' : s ≤ 5) : leafUpperProfile s ≤ profilePoly (s - 3) := by
  let x := s - 3
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : x ≤ 2 := by dsimp [x]; linarith
  have hleft : leafUpperProfile s = 1 + ∫ u in (0 : ℝ)..x, Real.log (1 + u) / (2 + u) := by
    simpa only [show 3 + x = s by dsimp [x]; ring] using leafUpperProfile_eq_integral hx hx'
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (1 + u) / (2 + u)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hnum : ContinuousAt (fun t : ℝ => Real.log (1 + t)) u :=
      (Real.continuousAt_log (show 1 + u ≠ 0 by linarith [hu.1])).comp
        (continuousAt_const.add continuousAt_id)
    have hden : ContinuousAt (fun t : ℝ => 2 + t) u := continuousAt_const.add continuousAt_id
    exact (hnum.div hden (by linarith [hu.1])).continuousWithinAt
  rw [hleft, profilePoly_eq_integral]
  exact add_le_add le_rfl (intervalIntegral.integral_mono_on hx hint
    (continuous_profilePolyDeriv.intervalIntegrable 0 x) (fun u hu => hmajor u hu.1))

end

end LegendreFloor.Sieve

end ProfileTaylorPart
