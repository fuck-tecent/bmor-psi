import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealBase

/-
Apache-2.0. Wu and Chen upper sieve estimates.
Based on RoughFifthMass and PortWangSieveS2SecondCutoffBaseLower.Integral
in the Goldbach community library. The Suzuki layers there credit
subfish-zhou/goldbach-lean and Nous Research.
-/

noncomputable section
namespace WuChen.Ideal

open MeasureTheory Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private theorem lower_tail_nonneg {s : ℝ} (hs : 2 ≤ s) :
    0 ≤ suzukiProposition118SourceTMinus s :=
  tsum_nonneg (suzukiLayer_one_two_even_nonneg hs)

private theorem upper_tail_nonneg {s : ℝ} (hs : 1 < s) :
    0 ≤ suzukiProposition118SourceTPlus s :=
  tsum_nonneg (suzukiLayer_one_two_odd_nonneg hs)

private theorem lower_tail_anti {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    suzukiProposition118SourceTMinus y ≤ suzukiProposition118SourceTMinus x := by
  have hi : 0 ≤ ∫ t in x..y, suzukiProposition118SourceTPlus (t-1) := by
    rw [intervalIntegral.integral_of_le hxy]
    exact setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      upper_tail_nonneg (by linarith only [ht.1, hx]))
  have hm := mul_le_mul_of_nonneg_right hxy (lower_tail_nonneg (hx.trans hxy))
  apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
  linarith only [hm, suzukiProposition118SourceTMinus_weighted_sub
    jr1965Section13HatSourceContract hx hxy, hi]

private theorem upper_tail_anti {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    suzukiProposition118SourceTPlus y ≤ suzukiProposition118SourceTPlus x := by
  have hi : 0 ≤ ∫ t in x..y, suzukiProposition118SourceTMinus (t-1) :=
    intervalIntegral.integral_nonneg hxy (fun t ht =>
      lower_tail_nonneg (by linarith only [ht.1, hx]))
  have hm := mul_le_mul_of_nonneg_right hxy (upper_tail_nonneg (s := y) (by linarith))
  apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
  linarith only [hm, suzukiProposition118SourceTPlus_weighted_sub
    jr1965Section13HatSourceContract hx hxy, hi]

def upper (s : ℝ) : ℝ :=
  if s ≤ 3 then suzukiLowerSieveAmplitude / s else suzukiContinuousUpperFactor s

theorem upper_eq {s : ℝ} (hs : 1 < s) :
    upper s = suzukiContinuousUpperFactor s := by
  rcases le_or_gt s 3 with h | h
  · exact (ite_eq_left h).trans (plus_first hs h).symm
  · exact ite_eq_right (not_le.mpr h)

theorem upper_antitone {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    upper y ≤ upper x := by
  have he : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 3 → upper b ≤ upper a := by
    intro a b ha hab hb
    rw [upper, upper, ite_eq_left hb, ite_eq_left (hab.trans hb)]
    exact div_le_div_of_nonneg_left amp_pos.le (by linarith) hab
  have hf : ∀ a b : ℝ, 3 ≤ a → a ≤ b → upper b ≤ upper a := by
    intro a b ha hab
    rw [upper_eq (by linarith), upper_eq (by linarith)]
    exact add_le_add_right (upper_tail_anti ha hab) _
  rcases le_or_gt y 3 with h | h
  · exact he x y hx hxy h
  rcases le_or_gt 3 x with h' | h'
  · exact hf x y h' hxy
  exact (hf 3 y le_rfl h.le).trans (he x 3 hx h'.le le_rfl)

theorem plus_as_upper {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    plus R z = 4 / suzukiLowerSieveAmplitude / z * upper (R / z) := by
  unfold plus upper
  simp only [div_le_iff₀ hz]
  split
  · field_simp [amp_pos.ne']
  · rfl

theorem upper_weighted_sub {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * upper y - x * upper x =
      -(∫ t in x..y, -suzukiContinuousLowerFactor (t - 1)) := by
  have hi : IntervalIntegrable (fun t => suzukiProposition118SourceTMinus (t - 1))
      volume x y := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    intro a ha b _ hab
    exact lower_tail_anti (by linarith [ha.1]) (by linarith)
  have hs := suzukiProposition118SourceTPlus_weighted_sub
    jr1965Section13HatSourceContract hx hxy
  rw [upper_eq (by linarith), upper_eq (by linarith)]
  unfold suzukiContinuousUpperFactor suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [intervalIntegral.integral_neg, neg_neg,
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith only [hs]

theorem lower_weighted_sub {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * (-suzukiContinuousLowerFactor y) - x * (-suzukiContinuousLowerFactor x) =
      -(∫ t in x..y, upper (t - 1)) := by
  have hi : IntervalIntegrable (fun t => upper (t - 1)) volume x y := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    intro a ha b _ hab
    exact upper_antitone (by linarith [ha.1]) (by linarith)
  have he : (∫ t in x..y, upper (t - 1) - 1) =
      ∫ t in x..y, suzukiProposition118SourceTPlus (t - 1) := by
    rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [upper_eq (by linarith only [ht.1, hx]), suzukiContinuousUpperFactor]
    ring
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at he
  have hs := suzukiProposition118SourceTMinus_weighted_sub
    jr1965Section13HatSourceContract hx hxy
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  linarith only [hs, he]


private theorem pullback (R h z : ℝ) (hR : 0 < R) (hh : 0 < h) (hz : h ≤ z)
    (G : ℝ → ℝ) :
    (∫ u in h..z, G (R / u - 1) * (-R / u^2)) =
      ∫ t in R / h..R / z, G (t - 1) := by
  refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := fun u => R / u) (f' := fun u => -R / u^2)
    (g := fun t => G (t - 1)) ?_ ?_ ?_
  · apply continuousOn_const.div continuousOn_id
    rw [Set.uIcc_of_le hz]
    exact fun _ hu => (hh.trans_le hu.1).ne'
  · rw [min_eq_left hz, max_eq_right hz]
    intro u hu
    have hu' : 0 < u := hh.trans hu.1
    convert (hasDerivAt_const u R).div (hasDerivAt_id' u) hu'.ne' using 1
    ring
  · exact fun _ _ => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (sq_nonneg _)

private theorem telescope (c R h z : ℝ) (hR : 0 < R) (hh : 0 < h) (hz : h ≤ z)
    (F G : ℝ → ℝ)
    (hs : R / h * F (R / h) - R / z * F (R / z) =
      -(∫ t in R / z..R / h, G (t - 1))) :
    c / z * F (R / z) = c / h * F (R / h) +
      ∫ u in h..z, c / u * G ((R - u) / u) / u := by
  have hj : (∫ u in h..z, c / u * G ((R - u) / u) / u) =
      -(c / R) * (∫ t in R / h..R / z, G (t - 1)) := by
    rw [← pullback R h z hR hh hz G, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hz]
    intro u hu
    have hu' : 0 < u := hh.trans_le hu.1
    dsimp only
    rw [show (R - u) / u = R / u - 1 by field_simp]
    field_simp
  have hscale : ∀ u, c / u * F (R / u) = c / R * (R / u * F (R / u)) := by
    intro u
    field_simp
  rw [hj, hscale, hscale, intervalIntegral.integral_symm]
  linear_combination -(c/R) * hs

theorem plus_step {R z h : ℝ} (hh : 0 < h) (hz : h ≤ min z (R / 3)) :
    plus R z = plus R h + ∫ u in h..min z (R / 3), minus (R-u) u / u := by
  have h₃ := hz.trans (min_le_right _ _)
  have hR : 0 < R := by linarith
  have hm : 0 < min z (R / 3) := hh.trans_le hz
  have he : plus R z = plus R (min z (R / 3)) := by
    rcases le_or_gt z (R / 3) with h | h
    · rw [min_eq_left h]
    rw [min_eq_right h.le, plus_small (by linarith), plus_small (by linarith)]
  have hx : 3 ≤ R / min z (R / 3) :=
    (le_div_iff₀ hm).mpr (by linarith [min_le_right z (R / 3)])
  have hy : R / min z (R / 3) ≤ R / h := div_le_div_of_nonneg_left hR.le hh hz
  rw [he, plus_as_upper hR hm, plus_as_upper hR hh]
  simpa only [minus, mul_neg] using
    telescope (4 / suzukiLowerSieveAmplitude) R h _ hR hh hz upper
      (fun s => -suzukiContinuousLowerFactor s) (upper_weighted_sub hx hy)

theorem minus_step {R z h : ℝ} (hh : 0 < h) (hz : h ≤ z) (h₂ : 2 * z ≤ R) :
    minus R z = minus R h + ∫ u in h..z, plus (R-u) u / u := by
  have hR : 0 < R := by linarith
  have hx : 2 ≤ R / z := (le_div_iff₀ (hh.trans_le hz)).mpr h₂
  have hy : R / z ≤ R / h := div_le_div_of_nonneg_left hR.le hh hz
  have he : (∫ u in h..z, plus (R-u) u / u) =
      ∫ u in h..z, 4 / suzukiLowerSieveAmplitude / u * upper ((R-u)/u) / u := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hz]
    intro u hu
    dsimp only
    rw [plus_as_upper (by linarith [hu.2]) (hh.trans_le hu.1)]
  rw [he]
  simpa only [minus, mul_neg] using
    telescope (4 / suzukiLowerSieveAmplitude) R h z hR hh hz
      (fun s => -suzukiContinuousLowerFactor s) upper (lower_weighted_sub hx hy)

end WuChen.Ideal
end
