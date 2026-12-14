import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Scalar

/-!
Uniform Rosser lower estimate at a fixed cell level.
Adapted from PortWangSieveSbbSameBandPairLowerPremise.MainPrice (MainGrid)
and PortWangSieveSbbSameBandPairLowerPremise.MarkFixPrice (MainRosser), our
#3110 sources, with the first-interval delay normalization as in
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LayerMass (adapted from
Conjectures.Goldbach.RoughSemiprimeJointTenth.SieveWeights, Goldbach-Proofs
535756d182695a46dcc52db63def774131db933d, Apache-2.0).
-/

noncomputable section
namespace PM.Cell
open WangSieve Dyadic2k.RI Filter
open MathlibNt.SieveTheory (suzukiContinuousLowerFactor)

theorem rate_nonneg {x : ℝ} (h : 0.18 ≤ x) : 0 ≤ rate x :=
  div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)

theorem rate_strict {x y : ℝ} (hx : 0.18 ≤ x) (hy : y ≤ 0.36) (h : x < y) :
    rate x < rate y := by
  let a := x / (9/100) - 1
  let b := y / (9/100) - 1
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < b := by unfold b; linarith
  have h₁ := Real.log_lt_sub_one_of_pos (div_pos ha hb)
    ((div_lt_one hb).mpr (show a < b by unfold a b; linarith)).ne
  rw [Real.log_div ha.ne' hb.ne'] at h₁
  have hlog3 : Real.log 3 < 4/3 := by
    have h43 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
    have h81 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 81/64)
    have h3 : Real.log 3 = 3 * Real.log (4/3) + Real.log (81/64) := by
      rw [show (3:ℝ) = (4/3)^3 * (81/64) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    linarith
  have h₂ : Real.log a ≤ x / (y - 9/100) := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos ha (by norm_num : (0:ℝ) < 3))
    rw [Real.log_div ha.ne' (by norm_num)] at hdiv
    have h₀ : Real.log a ≤ x / (0.36 - 9/100) := by
      have ha' : a / 3 + 1/3 = x / (0.36 - 9/100) := by unfold a; ring
      linarith
    exact h₀.trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h.le)
  have he : (y - x) * (x / (y - 9/100)) = x * (1 - a/b) := by
    have h₄ : y - 9/100 ≠ 0 := by linarith
    rw [show 1 - a/b = (y - x) / (y - 9/100) by
      rw [show 1 - a/b = (b - a) / b by rw [sub_div b a, div_self hb.ne'],
        div_eq_div_iff hb.ne' h₄]
      unfold a b
      ring]
    ring
  rw [he] at h₃
  change 4 * Real.log a / x < 4 * Real.log b / y
  rw [div_lt_div_iff₀ (by linarith : 0 < x) (by linarith : 0 < y)]
  linarith only [h₃, mul_lt_mul_of_pos_left h₁ (by linarith : 0 < x)]

theorem rate_mono {x y : ℝ} (hx : 0.18 ≤ x) (hy : y ≤ 0.36) (h : x ≤ y) :
    rate x ≤ rate y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (rate_strict hx hy h).le

private lemma factor {x : ℝ} (hx : 0.18 ≤ x) (hy : x ≤ 0.36) :
    densityLimit (9/100) * suzukiContinuousLowerFactor (x / (9/100)) = rate x := by
  have h : x / (9/100) * suzukiContinuousLowerFactor (x / (9/100)) =
      2 * Real.exp Real.eulerMascheroniConstant * Real.log (x/(9/100)-1) := by
    have he := suzuki_delay.minus_first (x/(9/100)) (by linarith) (by linarith)
    rw [rosserSieveAmplitude_eq] at he
    exact he
  have xp : 0 < x := by linarith
  unfold densityLimit rate
  rw [Real.exp_neg]
  field_simp at h ⊢
  linarith only [h]

theorem raw_main {c : Cell} (hc : c.Valid) (hu : 0.18 ≤ c.u) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      rate c.u * rosserDensityProduct (band η (9/100) N) ≤
        densityLimit (9/100) * oddTotientMass (c.level N)
          (rosserArithmeticWeight (band η (9/100) N) (c.level N) false) := by
  let s := (c.u + 0.00005) / (9/100)
  let e := suzukiContinuousLowerFactor s - rate c.u / densityLimit (9/100)
  have hu_hi : c.u ≤ 0.3598 := min_le_left _ _
  have hu_d : c.u + 0.00009 ≤ c.d := by
    have hmin : c.u ≤ c.d - 0.00009 := min_le_right _ _
    linarith
  have hs : 2 ≤ s := by unfold s; linarith
  have hs' : 0 < s := by linarith
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have he : 0 < e := by
    unfold e s
    rw [sub_pos, div_lt_iff₀ hd, mul_comm _ (densityLimit _),
      factor (by linarith) (by linarith)]
    exact rate_strict hu (by linarith) (by linarith)
  have hcut := band_cut (b := c.d) (by norm_num : (0:ℝ) ≤ 9/100) hs' (by unfold s; linarith)
  have hD := (floor_power_tendsto ((by norm_num : (0:ℝ) < 0.18).trans hc.dpos)).eventually
    (rosser_lower_density hs he)
  filter_upwards [hcut, hD] with N hcut' hD' η
  have hr := hD' (band η (9/100) N) (fun _ hp => band_gt hp) (hcut' η)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hd.le)
  unfold e
  rw [sub_sub_cancel, mul_left_comm, mul_div_cancel₀ _ hd.ne', mul_comm]

end PM.Cell
end
