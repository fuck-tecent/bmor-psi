import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringRaw
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringTuple
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.Centering

/-!
Fixed-shift centering for pairs of moving weights.
Adapted from OpenAI Math Family 007 (commit 231fff3d, Apache License 2.0)
via DyadicChowlaOai007H1BaseBridge.StridedCentering.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset Filter
open scoped Classical

theorem smooth_centering_assembly (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (W : ℝ) (hW : 1 ≤ W) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ _hL : 1 ≤ L,
      ∀ X : ℝ, Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ η : ℝ, 0 < η → η < Real.log 2 →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g →
      Dilation f g L → WindowBound f B X L →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
      ‖(∑ j ∈ paddingBinIndices L η, canonicalRawBin f g h E W L η X j) -
          (S₀ : ℂ) * smoothMean f g h X‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * paddingTiltNormalizer Q *
          (∏ i, primeHarmonicMass (P i)) + S₀ * (2 * η + 1 / X) := by
  obtain ⟨C, hC, hb⟩ := quantitative_canonical_centering_bins hP hM h hh E W hW B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro hL X hX η hη hηlog f g hf hg hdil hwin
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let S₀ := totalPaddingBinMass D Q L η
  let bins := paddingBinIndices L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let F := smoothMean f g h X
  let raw := fun j => canonicalRawBin f g h E W L η X j
  let full := fun j => fullNumericalBin D R L η j f g h (T j)
  let err := fun j => tupleNonrawBin f g P R actualPaddingCoefficient
    (numericalBinEligible L η j) h (T j)
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := centeredPrimeBands_disjoint _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hq : ∀ p ∈ Q, p.Prime := fun _ hp => paddingPrimeSupply_prime hp
  have hR : ∀ q ∈ R, 0 < q := fun q hq' =>
    retainedPrimeDivisor_pos Q hq (mem_filter.mp hq').1
  have hD : ∀ d ∈ D, 0 < d := by
    intro d hd'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hd'
    exact prod_pos fun i _ => (hp i _ (x i).property).pos
  have hident (j : ℤ) : raw j - full j = err j :=
    weighted_uncut_sub_full_bin P hp hd R hR L η j h f g hh (T j)
  have hsum : (∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j) = ∑ j ∈ bins, err j := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => hident j)
  have he := hb X hX η hη hηlog f g hf hg hdil hwin
  have hηone : η ≤ 1 :=
    hηlog.le.trans ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans
      (by norm_num))
  have hfull : ‖(∑ j ∈ bins, full j) - (S₀ : ℂ) * F‖ ≤ S₀ * (2 * η + 1 / X) :=
    fullNumericalBins_error D Q hD hq L η X hL
      ((Real.exp_pos _).trans_le hX) hη hηone f g h hf hg hdil
  change ‖(∑ j ∈ bins, raw j) - (S₀ : ℂ) * F‖ ≤ _
  have ht := norm_add_le ((∑ j ∈ bins, raw j) - (∑ j ∈ bins, full j))
    ((∑ j ∈ bins, full j) - (S₀ : ℂ) * F)
  rw [sub_add_sub_cancel, hsum] at ht
  exact ht.trans (add_le_add ((norm_sum_le _ _).trans he) hfull)

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
