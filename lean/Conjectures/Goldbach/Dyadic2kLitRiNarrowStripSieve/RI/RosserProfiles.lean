import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NumericalMargin

namespace Dyadic2k.RI
noncomputable section

open MeasureTheory Set
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def rosserUpperProfile (s : ℝ) : ℝ := (1 + profilePrimitive (max 0 (s - 3))) / s

def rosserLowerProfile (s : ℝ) : ℝ :=
  (Real.log (s - 1) + ∫ t in (0 : ℝ)..(s - 4), profilePrimitive t / (3 + t)) / s

private theorem profilePrimitive_shift (t : ℝ) :
    profilePrimitive t = ∫ u in (2 : ℝ)..(t + 2), Real.log (u - 1) / u := by
  have h := intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := t) (fun u => Real.log (u - 1) / u) 2
  rw [zero_add] at h
  calc
    _ = ∫ u in (0 : ℝ)..t, Real.log (u + 2 - 1) / (u + 2) := by
      unfold profilePrimitive profileDensity
      apply intervalIntegral.integral_congr
      intro u _
      change Real.log (1 + u) / (2 + u) = Real.log (u + 2 - 1) / (u + 2)
      rw [show u + 2 - 1 = 1 + u by ring, add_comm u 2]
    _ = _ := h

theorem suzukiUpperFactor_eq_rosserUpperProfile {s : ℝ} (hs : 1 < s) (hs' : s ≤ 4) :
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude * rosserUpperProfile s := by
  by_cases h : s ≤ 3
  · have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub jr1965Section13HatSourceContract hs h
    rw [rosserUpperProfile, max_eq_left (by linarith : s - 3 ≤ 0),
      show profilePrimitive 0 = 0 by simp [profilePrimitive], add_zero, suzukiContinuousUpperFactor]
    field_simp [show s ≠ 0 by linarith]
    linarith
  · rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract
      (by linarith : 3 ≤ s) (by linarith : s ≤ 5), rosserUpperProfile,
      max_eq_right (by linarith : 0 ≤ s - 3), profilePrimitive_shift,
      show s - 3 + 2 = s - 1 by ring]
    ring

set_option maxHeartbeats 500000 in
theorem suzukiLowerFactor_eq_rosserLowerProfile {s : ℝ} (hs : 4 ≤ s) (hs' : s ≤ 6) :
    suzukiContinuousLowerFactor s = suzukiLowerSieveAmplitude * rosserLowerProfile s := by
  have hprim (x : ℝ) : (∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t) = profilePrimitive (x - 4) := by
    rw [profilePrimitive_shift, show x - 4 + 2 = x - 2 by ring]
  have hbaseC : ContinuousOn (fun x : ℝ => (x - 1)⁻¹) (Set.Icc 4 s) := by
    have hc : Continuous (fun x : ℝ => x - 1) := by fun_prop
    exact hc.continuousOn.inv₀ (fun x hx => by linarith [hx.1])
  have hdelayC : ContinuousOn (fun x : ℝ => profilePrimitive (x - 4)) (Set.Icc 4 s) := by
    intro x hx
    have hp : ContinuousAt profilePrimitive (x - 4) :=
      (profilePrimitive_hasDerivAt (by linarith [hx.1])).continuousAt
    have hc : ContinuousAt (fun t : ℝ => t - 4) x := by fun_prop
    exact (ContinuousAt.comp (f := fun t : ℝ => t - 4) (g := profilePrimitive) hp hc).continuousWithinAt
  have hbaseI := hbaseC.intervalIntegrable_of_Icc hs (μ := volume)
  have hdelayI : IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹ * profilePrimitive (x - 4)) volume 4 s :=
    (hbaseC.mul hdelayC).intervalIntegrable_of_Icc hs
  have hbase : (∫ x in (4 : ℝ)..s, (x - 1)⁻¹) = Real.log (s - 1) - Real.log 3 := by
    have hder (x : ℝ) (hx : x ∈ Set.uIcc 4 s) :
        HasDerivAt (fun t : ℝ => Real.log (t - 1)) (x - 1)⁻¹ x := by
      rw [Set.uIcc_of_le hs] at hx
      simpa using ((hasDerivAt_id x).sub_const 1).log (by linarith [hx.1] : x - 1 ≠ 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hbaseI]
    norm_num
  have hdelay : (∫ x in (4 : ℝ)..s, (x - 1)⁻¹ * profilePrimitive (x - 4)) =
      ∫ t in (0 : ℝ)..(s - 4), profilePrimitive t / (3 + t) := by
    have hx := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := s - 4)
      (fun x => (x - 1)⁻¹ * profilePrimitive (x - 4)) 4
    rw [zero_add, sub_add_cancel] at hx
    rw [← hx]
    apply intervalIntegral.integral_congr
    intro t _
    change (t + 4 - 1)⁻¹ * profilePrimitive (t + 4 - 4) = profilePrimitive t / (3 + t)
    rw [add_sub_cancel_right, show t + 4 - 1 = 3 + t by ring, div_eq_mul_inv, mul_comm]
  rw [suzukiContinuousLowerFactor_eq_second_source_formula jr1965Section13HatSourceContract hs hs',
    rosserLowerProfile]
  simp_rw [hprim, mul_add, mul_one]
  rw [intervalIntegral.integral_add hbaseI hdelayI, hbase, hdelay]
  ring

end
end Dyadic2k.RI
