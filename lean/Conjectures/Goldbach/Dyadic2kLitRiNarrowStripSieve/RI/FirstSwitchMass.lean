import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.AsymptoticReduction
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.ProfileIdentities
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SwitchTotient
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1

/-! Integrate a uniform first-switch estimate over the full prime band. -/

open Filter Finset MeasureTheory

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinConstant twinConstant_pos)

def firstSwitchProfile (t : ℝ) : ℝ := 4 * twinConstant * firstSwitchShape t

private theorem firstSwitchProfile_nonneg {t : ℝ} (ht : t ∈ Set.Icc a middle) :
    0 ≤ firstSwitchProfile t := by
  have hgap : 0 < design - middle := by norm_num [design, middle, b]
  have hden : 0 ≤ design - t := hgap.le.trans (sub_le_sub_left ht.2 _)
  have hP := profilePrimitive_nonneg (le_max_left 0 (wideArg t))
  unfold firstSwitchProfile firstSwitchShape
  exact mul_nonneg (mul_nonneg (by norm_num) twinConstant_pos.le) (div_nonneg (by linarith) hden)

private theorem firstSwitchProfile_hasDerivAt (t : ℝ) (ht : t ∈ Set.uIcc a middle) :
    HasDerivAt firstSwitchProfile (4 * twinConstant * firstSwitchShapeDeriv t) t :=
  (firstSwitchShape_hasDerivAt t ht).const_mul (4 * twinConstant)

theorem firstSwitch_integrate (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ upper : ℕ → ℕ → ℕ → ℝ,
      (∀ᶠ k : ℕ in atTop, ∀ q d, inBand (cutoffLo k) (cutoffMid k) q →
        upper k q d ≠ 0 → q.Coprime d) →
      (∀ᶠ k : ℕ in atTop, ∀ q ∈ switchPrimeBand ((2 ^ k : ℕ) : ℝ) a middle,
        Real.log ((2 ^ k : ℕ) : ℝ) *
          (∑ d ∈ oddModuli (sieveLevel k / q), upper k q d / (d.totient : ℝ)) ≤
            firstSwitchProfile (Real.log q / Real.log ((2 ^ k : ℕ) : ℝ)) + δ) →
      ∀ᶠ k : ℕ in atTop,
        normalizedTotientMass k (switchCoeff (cutoffLo k) (cutoffMid k) (upper k)) ≤
          4 * twinConstant * (∫ t in a..middle, firstSwitchShape t / t) + ε := by
  classical
  let H (k : ℕ) : ℝ := ((2 ^ k : ℕ) : ℝ)
  have ha : 0 < a := by norm_num [a]
  have ham : a ≤ middle := by norm_num [a, middle, b]
  have hH : Tendsto H atTop atTop := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  let M := Real.log middle - Real.log a
  have hM : 0 ≤ M := sub_nonneg.mpr (Real.log_le_log ha ham)
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : δ * M ≤ ε / 2 := by
    dsimp [δ]
    calc
      ε / (2 * (M + 1)) * M ≤ ε / (2 * (M + 1)) * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  refine ⟨δ, hδ, ?_⟩
  intro upper hcop hu
  let w (k p : ℕ) := Real.log (H k) *
    (∑ d ∈ oddModuli (sieveLevel k / p), upper k p d / (d.totient : ℝ))
  let g (t : ℝ) := firstSwitchProfile t + δ
  have hG (t : ℝ) (ht : t ∈ Set.uIcc a middle) :
      HasDerivAt g (4 * twinConstant * firstSwitchShapeDeriv t) t :=
    (firstSwitchProfile_hasDerivAt t ht).add_const δ
  have hD : ContinuousOn (fun t => 4 * twinConstant * firstSwitchShapeDeriv t) (Set.Icc a middle) :=
    firstSwitchShapeDeriv_continuousOn.const_mul (4 * twinConstant)
  have hC : ContinuousOn g (Set.Icc a middle) := by
    intro t ht
    exact (hG t (Set.uIcc_of_le ham ▸ ht)).continuousAt.continuousWithinAt
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.image_of_continuousOn hC).bddAbove
  let K := max 0 K₀
  have hg (t : ℝ) (ht : t ∈ Set.Icc a middle) : 0 ≤ g t ∧ g t ≤ K :=
    ⟨add_nonneg (firstSwitchProfile_nonneg ht) hδ.le, (hK₀ ⟨t, ht, rfl⟩).trans (le_max_right _ _)⟩
  have hw (e : ℝ) (he : 0 < e) : ∀ᶠ k in atTop, ∀ p ∈ switchPrimeBand (H k) a middle,
      w k p ≤ g (Real.log p / Real.log (H k)) + e :=
    hu.mono fun _ hk p hp => (hk p hp).trans (le_add_of_nonneg_right he.le)
  have hmain := switchTotient_eventually_le hH ha ham (le_max_left 0 K₀) hG hD hg w hw
    (ε / 2) (by positivity)
  have hbaseI (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a middle)) :
      IntervalIntegrable (fun t => f t / t) volume a middle :=
    (hf.div continuousOn_id fun t ht => (ha.trans_le ht.1).ne').intervalIntegrable_of_Icc ham
  have hf : ContinuousOn firstSwitchProfile (Set.Icc a middle) := by
    intro t ht
    exact (firstSwitchProfile_hasDerivAt t (Set.uIcc_of_le ham ▸ ht)).continuousAt.continuousWithinAt
  have hint : (∫ t in a..middle, g t / t) =
      4 * twinConstant * (∫ t in a..middle, firstSwitchShape t / t) + δ * M := by
    have hinv : (∫ t in a..middle, (1 : ℝ) / t) = M := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
      · intro t ht
        rw [Set.uIcc_of_le ham] at ht
        simpa [one_div] using Real.hasDerivAt_log (ha.trans_le ht.1).ne'
      · exact hbaseI _ continuousOn_const
    have hδdiv : (fun t : ℝ => δ / t) = (fun t => δ * (1 / t)) := by
      funext t
      rw [mul_one_div]
    simp only [g, add_div]
    rw [intervalIntegral.integral_add (hbaseI _ hf) (hbaseI _ continuousOn_const), hδdiv,
      intervalIntegral.integral_const_mul, hinv]
    simp only [firstSwitchProfile, mul_div_assoc, intervalIntegral.integral_const_mul]
  filter_upwards [hmain, hH.eventually_gt_atTop 1, eventually_ge_atTop (64 : ℕ), hcop]
    with k hk hk₀ hk64 hc
  have hz₀ : 3 ≤ ⌈H k ^ a⌉₊ := (dyadic_level_data hk64).2.1
  have hz₁ : ⌈H k ^ middle⌉₊ ≤ sieveLevel k + 1 := by
    apply Nat.ceil_le.mpr
    have hpow : H k ^ middle ≤ H k ^ (14 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk₀.le (by norm_num [middle, b])
    refine hpow.trans ?_
    simpa only [sieveLevel, H, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (H k ^ (14 / 25 : ℝ))).le
  have hband := switchPrimeBand_eq_filtered_oddModuli hz₀ hz₁
  have heq : normalizedTotientMass k
      (switchCoeff (cutoffLo k) (cutoffMid k) (upper k)) =
      ∑ q ∈ switchPrimeBand (H k) a middle, w k q / (q.totient : ℝ) := by
    unfold normalizedTotientMass
    rw [hband]
    have hs : (∑ d ∈ oddModuli (sieveLevel k),
        switchCoeff (cutoffLo k) (cutoffMid k) (upper k) d / (d.totient : ℝ)) =
        ∑ q ∈ (oddModuli (sieveLevel k)).filter (inBand (cutoffLo k) (cutoffMid k)),
          (1 / (q.totient : ℝ)) *
            ∑ d ∈ oddModuli (sieveLevel k / q), upper k q d / (d.totient : ℝ) := by
      have h := switchCoeff_totient_sum (cutoffLo k) (cutoffMid k) (sieveLevel k) (upper k) hc
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using h
    rw [hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold w
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  rw [hint] at hk
  linarith only [hk, hδM]

end
end Dyadic2k.RI
