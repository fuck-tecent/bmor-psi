import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NumericalMargin

/-! Exact integral identities for the lower and switched linear sieve profiles. -/

open MeasureTheory

namespace Dyadic2k.RI

theorem integral_one_div_mul_sub {l u c : ℝ} (hl : 0 < l) (hlu : l ≤ u) (huc : u < c) :
    (∫ t in l..u, (1 : ℝ) / (t * (c - t))) =
      Real.log (u * (c - l) / (l * (c - u))) / c := by
  have hc : 0 < c := hl.trans (hlu.trans_lt huc)
  have hu : 0 < u := hl.trans_le hlu
  have hcl : 0 < c - l := sub_pos.mpr (hlu.trans_lt huc)
  have hcu : 0 < c - u := sub_pos.mpr huc
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc l u) : 0 < t ∧ 0 < c - t := by
    rw [Set.uIcc_of_le hlu] at ht
    exact ⟨hl.trans_le ht.1, sub_pos.mpr (ht.2.trans_lt huc)⟩
  let F (t : ℝ) := (Real.log t - Real.log (c - t)) / c
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc l u) :
      HasDerivAt F ((1 : ℝ) / (t * (c - t))) t := by
    obtain ⟨ht₀, ht₁⟩ := hpos t ht
    have hsub : HasDerivAt (fun x : ℝ => c - x) (0 - 1) t :=
      (hasDerivAt_const t c).sub (hasDerivAt_id t)
    convert ((Real.hasDerivAt_log ht₀.ne').sub (hsub.log ht₁.ne')).div_const c using 1
    field_simp [ht₀.ne', ht₁.ne', hc.ne']
    ring
  have hcont : Continuous (fun t : ℝ => t * (c - t)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hi : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * (c - t))) volume l u :=
    (continuousOn_const.div hcont.continuousOn fun t ht =>
      (mul_pos (hpos t ht).1 (hpos t ht).2).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi,
    Real.log_div (mul_pos hu hcl).ne' (mul_pos hl hcu).ne', Real.log_mul hu.ne' hcl.ne',
    Real.log_mul hl.ne' hcu.ne']
  dsimp only [F]
  ring

noncomputable def wideArg (t : ℝ) : ℝ := (design - t) / a - 3

noncomputable def extendedProfileDensity (x : ℝ) : ℝ := profileDensity (max 0 x)

theorem extendedProfileDensity_continuous : Continuous extendedProfileDensity := by
  have hm : Continuous (fun x : ℝ => max 0 x) := continuous_const.max continuous_id
  have h₁ (x : ℝ) : (1 : ℝ) + max 0 x ≠ 0 := by linarith [le_max_left (0 : ℝ) x]
  have h₂ (x : ℝ) : (2 : ℝ) + max 0 x ≠ 0 := by linarith [le_max_left (0 : ℝ) x]
  unfold extendedProfileDensity profileDensity
  exact ((continuous_const.add hm).log h₁).div (continuous_const.add hm) h₂

theorem profilePrimitive_max_eq (x : ℝ) :
    profilePrimitive (max 0 x) = ∫ u in (0 : ℝ)..x, extendedProfileDensity u := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
    unfold profilePrimitive
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hx]
    intro u hu
    dsimp only [extendedProfileDensity]
    rw [max_eq_right hu.1]
  · rw [max_eq_left (le_of_not_ge hx)]
    unfold profilePrimitive
    rw [intervalIntegral.integral_same]
    symm
    calc
      _ = ∫ u in (0 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_ge (le_of_not_ge hx)]
        intro u hu
        simp [extendedProfileDensity, profileDensity, max_eq_left hu.2]
      _ = 0 := intervalIntegral.integral_zero

theorem profilePrimitive_max_hasDerivAt (x : ℝ) :
    HasDerivAt (fun u => profilePrimitive (max 0 u)) (extendedProfileDensity x) x := by
  have heq : (fun u => profilePrimitive (max 0 u)) =
      (fun u => ∫ t in (0 : ℝ)..u, extendedProfileDensity t) := funext profilePrimitive_max_eq
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (extendedProfileDensity_continuous.intervalIntegrable _ _)
    extendedProfileDensity_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    extendedProfileDensity_continuous.continuousAt

theorem profilePrimitive_max_continuous : Continuous (fun u => profilePrimitive (max 0 u)) :=
  continuous_iff_continuousAt.mpr fun x => (profilePrimitive_max_hasDerivAt x).continuousAt

noncomputable def firstSwitchShape (t : ℝ) : ℝ :=
  (1 + profilePrimitive (max 0 (wideArg t))) / (design - t)

noncomputable def firstSwitchShapeDeriv (t : ℝ) : ℝ :=
  ((-(1 / a) * extendedProfileDensity (wideArg t)) * (design - t) +
    (1 + profilePrimitive (max 0 (wideArg t)))) / (design - t) ^ 2

theorem firstSwitchShape_hasDerivAt (t : ℝ) (ht : t ∈ Set.uIcc a middle) :
    HasDerivAt firstSwitchShape (firstSwitchShapeDeriv t) t := by
  have ham : a ≤ middle := by norm_num [a, middle, b]
  rw [Set.uIcc_of_le ham] at ht
  have hden : 0 < design - t := (by norm_num [design, middle, b] : 0 < design - middle).trans_le
    (sub_le_sub_left ht.2 _)
  have hlin : HasDerivAt (fun u : ℝ => design - u) (0 - 1) t :=
    (hasDerivAt_const t design).sub (hasDerivAt_id t)
  have hwide : HasDerivAt wideArg (-(1 / a)) t := by
    convert (hlin.div_const a).sub_const 3 using 1
    · funext x
      rfl
    · simp [neg_div]
  have hprim := (profilePrimitive_max_hasDerivAt (wideArg t)).comp t hwide
  have hnum := (hasDerivAt_const t (1 : ℝ)).add hprim
  have h := hnum.div hlin hden.ne'
  convert h using 1
  · funext x
    rfl
  · simp only [firstSwitchShapeDeriv, Pi.add_apply, Function.comp_apply]
    ring

theorem firstSwitchShapeDeriv_continuousOn : ContinuousOn firstSwitchShapeDeriv (Set.Icc a middle) := by
  have hwide : Continuous wideArg := by unfold wideArg; fun_prop
  have hnum : Continuous (fun t : ℝ => (-(1 / a) * extendedProfileDensity (wideArg t)) * (design - t) +
      (1 + profilePrimitive (max 0 (wideArg t)))) := by
    exact ((continuous_const.mul (extendedProfileDensity_continuous.comp hwide)).mul
      (continuous_const.sub continuous_id)).add
        (continuous_const.add (profilePrimitive_max_continuous.comp hwide))
  exact hnum.continuousOn.div ((continuous_const.sub continuous_id).pow 2).continuousOn fun t ht =>
    pow_ne_zero _ ((by norm_num [design, middle, b] : 0 < design - middle).trans_le
      (sub_le_sub_left ht.2 _)).ne'

private noncomputable def wideCorrection (t : ℝ) : ℝ :=
  profilePrimitive (max 0 (wideArg t)) / (t * (design - t))

private noncomputable def wideKernel (u : ℝ) : ℝ :=
  profilePrimitive u * (1 / (3 + u) + 1 / (1 + width - u))

theorem firstSwitchShape_integral_eq :
    (∫ t in a..middle, firstSwitchShape t / t) =
      Real.log (middle * (design - a) / (a * (design - middle))) / design +
        (∫ u in (0 : ℝ)..width, profilePrimitive u * (1 / (3 + u) + 1 / (1 + width - u))) / design := by
  let s := design - 3 * a
  have ha : 0 < a := by norm_num [a]
  have hD : 0 < design := by norm_num [design]
  have ham : a ≤ middle := by norm_num [a, middle, b]
  have has : a ≤ s := by norm_num [s, design, a]
  have hsm : s ≤ middle := by norm_num [s, design, a, middle, b]
  have hmD : middle < design := by norm_num [design, middle, b]
  have hwide : Continuous wideArg := by unfold wideArg; fun_prop
  have hden : Continuous (fun t : ℝ => t * (design - t)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hden₀ (t : ℝ) (ht : t ∈ Set.Icc a middle) : 0 < t * (design - t) :=
    mul_pos (ha.trans_le ht.1) (sub_pos.mpr (ht.2.trans_lt hmD))
  have hCorrC : ContinuousOn wideCorrection (Set.Icc a middle) :=
    (profilePrimitive_max_continuous.comp hwide).continuousOn.div hden.continuousOn fun t ht =>
      (hden₀ t ht).ne'
  have hCorrI := hCorrC.intervalIntegrable_of_Icc (μ := volume) ham
  have hBaseC : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * (design - t))) (Set.Icc a middle) :=
    continuousOn_const.div hden.continuousOn fun t ht => (hden₀ t ht).ne'
  have hBaseI := hBaseC.intervalIntegrable_of_Icc (μ := volume) ham
  have hleft : IntervalIntegrable wideCorrection volume a s :=
    (hCorrC.mono (Set.Icc_subset_Icc_right hsm)).intervalIntegrable_of_Icc has
  have hright : IntervalIntegrable wideCorrection volume s middle :=
    (hCorrC.mono (Set.Icc_subset_Icc_left has)).intervalIntegrable_of_Icc hsm
  have hzero : (∫ t in s..middle, wideCorrection t) = 0 := by
    calc
      _ = ∫ t in s..middle, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hsm]
        intro t ht
        have hw : wideArg t ≤ 0 := by
          unfold wideArg
          have h : (design - t) / a ≤ 3 := (div_le_iff₀ ha).mpr (by
            have hs := ht.1
            dsimp [s] at hs
            linarith)
          linarith
        simp [wideCorrection, max_eq_left hw, profilePrimitive]
      _ = 0 := intervalIntegral.integral_zero
  have hleft' : (∫ t in a..s, wideCorrection t) = (∫ u in (0 : ℝ)..width, wideKernel u) / design := by
    calc
      _ = ∫ t in a..s, (1 / (design * a)) * wideKernel (design / a - 3 - t / a) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le has]
        intro t ht
        have harg : design / a - 3 - t / a = wideArg t := by unfold wideArg; ring
        have hw : 0 ≤ wideArg t := by
          unfold wideArg
          have h : 3 ≤ (design - t) / a := (le_div_iff₀ ha).mpr (by
            have hs := ht.2
            dsimp [s] at hs
            linarith)
          linarith
        have ht₀ : 0 < t := ha.trans_le ht.1
        have hdt : 0 < design - t := sub_pos.mpr (ht.2.trans_lt (hsm.trans_lt hmD))
        have hd : 3 + wideArg t = (design - t) / a := by unfold wideArg; ring
        have hq : 1 + width - wideArg t = t / a := by unfold width wideArg; ring
        change wideCorrection t = 1 / (design * a) * wideKernel (design / a - 3 - t / a)
        rw [harg]
        simp only [wideCorrection, max_eq_right hw, wideKernel, hd, hq]
        field_simp [ha.ne', hD.ne', ht₀.ne', hdt.ne']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_div wideKernel ha.ne' (design / a - 3)]
        rw [show design / a - 3 - s / a = 0 by norm_num [s, design, a],
          show design / a - 3 - a / a = width by norm_num [width, design, a], smul_eq_mul]
        field_simp [ha.ne', hD.ne']
  have hCorr : (∫ t in a..middle, wideCorrection t) = (∫ u in (0 : ℝ)..width, wideKernel u) / design := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hleft', hzero, add_zero]
  calc
    _ = ∫ t in a..middle, (1 : ℝ) / (t * (design - t)) + wideCorrection t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ham]
      intro t ht
      have ht₀ : 0 < t := ha.trans_le ht.1
      have hdt : 0 < design - t := sub_pos.mpr (ht.2.trans_lt hmD)
      dsimp only [firstSwitchShape, wideCorrection]
      field_simp [ht₀.ne', hdt.ne']
    _ = _ := by
      rw [intervalIntegral.integral_add hBaseI hCorrI, integral_one_div_mul_sub ha ham hmD, hCorr]
      rfl

noncomputable def lowerRichertShape : ℝ :=
  (Real.log ((design - a) / a) + (∫ u in (0 : ℝ)..width, profilePrimitive u / (3 + u))) / design

set_option maxHeartbeats 400000 in
theorem richertShape_identity :
    2 * lowerRichertShape - (∫ t in a..middle, firstSwitchShape t / t) -
      (∫ t in middle..b, (1 : ℝ) / (t * (low - t))) = normalizedRichertProfile := by
  have hw : 0 ≤ width := by norm_num [width, design, a]
  have hP : ContinuousOn profilePrimitive (Set.Icc 0 width) := by
    refine profilePrimitive_max_continuous.continuousOn.congr ?_
    intro u hu
    change profilePrimitive u = profilePrimitive (max 0 u)
    rw [max_eq_right hu.1]
  have h3den : Continuous (fun u : ℝ => 3 + u) := continuous_const.add continuous_id
  have h1den : Continuous (fun u : ℝ => 1 + width - u) := continuous_const.sub continuous_id
  have h3 : ContinuousOn (fun u : ℝ => 1 / (3 + u)) (Set.Icc 0 width) := by
    refine ContinuousOn.div (f := fun _ : ℝ => (1 : ℝ)) (g := fun u => 3 + u)
      continuousOn_const h3den.continuousOn ?_
    intro u hu
    linarith [hu.1]
  have h1 : ContinuousOn (fun u : ℝ => 1 / (1 + width - u)) (Set.Icc 0 width) := by
    refine ContinuousOn.div (f := fun _ : ℝ => (1 : ℝ)) (g := fun u => 1 + width - u)
      continuousOn_const h1den.continuousOn ?_
    intro u hu
    linarith [hu.2]
  have hI₃ : IntervalIntegrable (fun u => profilePrimitive u * (1 / (3 + u))) volume 0 width :=
    (hP.mul h3).intervalIntegrable_of_Icc hw
  have hI₁ : IntervalIntegrable (fun u => profilePrimitive u * (1 / (1 + width - u))) volume 0 width :=
    (hP.mul h1).intervalIntegrable_of_Icc hw
  have hK : (∫ u in (0 : ℝ)..width, profilePrimitive u * (1 / (3 + u) + 1 / (1 + width - u))) =
      (∫ u in (0 : ℝ)..width, profilePrimitive u * (1 / (3 + u))) +
        ∫ u in (0 : ℝ)..width, profilePrimitive u * (1 / (1 + width - u)) := by
    simp only [mul_add, intervalIntegral.integral_add hI₃ hI₁]
  have hJ : (∫ u in (0 : ℝ)..width, profileIntegrand u) =
      (∫ u in (0 : ℝ)..width, profilePrimitive u * (1 / (3 + u))) -
        ∫ u in (0 : ℝ)..width, profilePrimitive u * (1 / (1 + width - u)) := by
    rw [profileIntegral_eq_primitive]
    simp only [mul_sub, intervalIntegral.integral_sub hI₃ hI₁]
  have hlog : 2 * Real.log ((design - a) / a) -
      Real.log (middle * (design - a) / (a * (design - middle))) = Real.log profileLogRatio := by
    unfold profileLogRatio
    have h₀ : a ≠ 0 := by norm_num [a]
    have h₁ : middle ≠ 0 := by norm_num [middle, b]
    have h₂ : design - a ≠ 0 := by norm_num [design, a]
    have h₃ : design - middle ≠ 0 := by norm_num [design, middle, b]
    rw [Real.log_div h₂ h₀, Real.log_div (mul_ne_zero h₁ h₂) (mul_ne_zero h₀ h₃),
      Real.log_div (mul_ne_zero h₂ h₃) (mul_ne_zero h₀ h₁), Real.log_mul h₁ h₂,
      Real.log_mul h₀ h₃, Real.log_mul h₂ h₃, Real.log_mul h₀ h₁]
    ring
  have hnarrow :
      (∫ t in middle..b, (1 : ℝ) / (t * (low - t))) = Real.log upperStripLogRatio / low :=
    integral_one_div_mul_sub (l := middle) (u := b) (c := low)
      (by norm_num [middle, b]) (by norm_num [middle]) (by norm_num [b, low])
  rw [firstSwitchShape_integral_eq, hnarrow, hK, lowerRichertShape, normalizedRichertProfile, hJ, ← hlog]
  simp only [div_eq_mul_inv, one_div, ← mul_inv_rev]
  ring

end Dyadic2k.RI
