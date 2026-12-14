import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringBin
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringRaw

/-!
The fixed-shift centering estimate, uniform over both moving weights.
Adapted from OpenAI math Family 007, commit 231fff3d, Apache License 2.0,
via DyadicChowlaOai007H1BaseBridge.StridedCentering.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset Filter
open scoped Classical

theorem quantitative_canonical_nonraw_bin (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (W : ℝ) (hW : 1 ≤ W) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ (j : ℤ), j ∈ paddingBinIndices L η →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g → Dilation f g L → WindowBound f B X L →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → actualPaddingBin η (Real.log d) j q) →
      ‖tupleNonrawBin f g P R actualPaddingCoefficient eligible h
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * L ^ (-21 / 20 : ℝ) * (2 : ℝ) ^ J * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hquant⟩ := partial_tuple_bin hM h hh B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [hquant, hP.eventually_canonical_tuple_slices E W hW,
    hP.eventually_actual_pool_masses E W hW,
    eventually_ge_atTop (1000 : ℝ)] with L hquant hs hm hL
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  have hLp : 0 < L := by linarith
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg hLp.le _) (by linarith)
  have hmass : ∀ i, 1 ≤ primeHarmonicMass (P i) := fun i => (hm.2.1 i).1
  intro X hX η hη hηlog j hj f g hf hg hdil hwindow eligible helig
  let T := X * Real.exp ((j : ℝ) * η)
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hXone : 1 ≤ X := (Real.one_le_exp (by positivity)).trans hX
  have hTone : 1 ≤ T := hXone.trans (bin_cutoff_ge L η X hη hXpos.le j hj)
  have hqprime (q : ℕ) (hq : q ∈ R) : q ∈ retainedPrimeDivisors Q := (mem_filter.mp hq).1
  have hqb (q : ℕ) (hq : q ∈ R) : 0 < q :=
    retainedPrimeDivisor_pos Q (fun _ hp => paddingPrimeSupply_prime hp) (hqprime q hq)
  have hbound (q : ℕ) (hq : q ∈ R)
      (I : Finset (Fin J)) (hI : I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty) :
      ‖positivePrefix (tuplePartialProfile f g P I q eligible h) ⌊T⌋₊ /
          (⌊T⌋₊ : ℂ)‖ ≤
        (C * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
    apply hquant J P hp hd I q X T η j (hqb q hq) hX hη hηlog hj rfl
      f g hf hg hdil hwindow eligible helig
    intro y z hz he
    have htp : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hzp := primeTupleSlice_pos P I hp hz
    have hwin := partial_bin_window q _ z (hqb q hq) htp hzp η j (helig _ _ he)
    have hr := hs.2 I (mem_filter.mp hI).2 z hz
    exact ⟨by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.1,
      by simpa only [Nat.cast_mul, Nat.cast_prod] using hwin.2, hr.1, hr.2.1, hr.2.2⟩
  have hb := partial_centering_sum_bound f g P hp hd hmass R actualPaddingCoefficient
    (fun _ _ => by unfold actualPaddingCoefficient; positivity)
    (fun q hq i p hp => paddingPrimeDivisor_coprime_centered E _ W L J (hqprime q hq) i hp)
    eligible h ⌊T⌋₊ (C * L ^ (-21 / 20 : ℝ)) (by positivity) hbound
  have hS : (∑ q ∈ R, actualPaddingCoefficient q / (q : ℝ)) ≤ paddingTiltNormalizer Q := by
    rw [paddingTiltNormalizer_eq_divisor_sum Q (fun _ hp => paddingPrimeSupply_prime hp)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
      unfold actualPaddingCoefficient; positivity)
  apply (tupleNonrawBin_real_denominator f g P R actualPaddingCoefficient eligible h T hTone).trans
  apply hb.trans
  gcongr
  exact prod_nonneg fun i _ => zero_le_one.trans (hmass i)

theorem quantitative_canonical_centering_bins (hP : ModFiveThetaInput)
    (hM : PrimeReciprocalInput) (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (W : ℝ) (hW : 1 ≤ W) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ (X : ℝ), Real.exp (L ^ (1000 : ℝ)) ≤ X →
      ∀ (η : ℝ), 0 < η → η < Real.log 2 →
      ∀ f g : ℕ → ℂ, OneBounded f → OneBounded g →
        Dilation f g L → WindowBound f B X L →
      ∑ j ∈ paddingBinIndices L η,
        ‖tupleNonrawBin f g P R actualPaddingCoefficient (numericalBinEligible L η j) h
          (X * Real.exp ((j : ℝ) * η))‖ ≤
        C * η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) * paddingTiltNormalizer Q *
          ∏ i, primeHarmonicMass (P i) := by
  obtain ⟨C, hC, hb⟩ := quantitative_canonical_nonraw_bin hP hM h hh E W hW B hB
  refine ⟨101 * C, mul_pos (by norm_num) hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  dsimp only
  intro X hX η hη hηlog f g hf hg hdil hwindow
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)]
  have hηone : η ≤ 1 := hηlog.le.trans hlog.le
  apply bin_partial_error_sum_bound L η C _ _ _ hL hη hηone hC.le
    (paddingTiltNormalizer_pos _).le (prod_nonneg fun i _ => by unfold primeHarmonicMass; positivity)
  intro j hj
  exact hb X hX η hη hηlog j hj f g hf hg hdil hwindow
    (numericalBinEligible L η j) (numericalBinEligible_bin L η j)

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
