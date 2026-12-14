import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Ordinary
section
namespace Erdos287.ClassicalDI.IntervalMean.Ordinary

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

open SpectralProbe ExchangeBudget

open scoped Topology ComplexConjugate

set_option maxHeartbeats 2000000 in
def spectralError {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact regularPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 -
    holomorphicPairing g (N : ℕ) I a b

set_option maxHeartbeats 2000000 in
lemma norm_spectralError_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) {P A : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hA : 0 ≤ A) (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖spectralError g hY N U I a b (fun n hnI => (hn n hnI).ne')‖ ≤
      2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / (N : ℕ)) * A := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  have hN0 : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hl : 1 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have he : (400 : ℝ) ≤ Real.exp 301200 := by linarith [Real.add_one_le_exp (301200 : ℝ)]
  have hh := norm_holomorphicPairing_le g (N : ℕ) I a b hP hn hnP hA ha hb
  have hr := norm_regularPairing_le g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n))
    hP (fun n hnI => (hn n hnI).ne') hnP hA
    ((coefficientMass_conj I a).trans ha) ((coefficientMass_conj I b).trans hb)
  have hD := derivativeBudget_nonneg g
  change ‖regularPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) _ -
    holomorphicPairing g (N : ℕ) I a b‖ ≤ _
  apply (norm_sub_le _ _).trans
  apply (add_le_add hr hh).trans
  have hb : 400 * derivativeBudget g * (1 + P / (N : ℕ)) * A ≤
      Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / (N : ℕ)) * A := by
    gcongr
    exact he.trans (le_mul_of_one_le_right (Real.exp_pos _).le hl)
  linarith

set_option maxHeartbeats 2000000 in
def sourceSpectralError {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    spectralError (Tests.logTest Y hY) hY l U I a a hn0

set_option maxHeartbeats 2000000 in
def exchangeSpectralIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    spectralError ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) hn0

set_option maxHeartbeats 2000000 in
lemma norm_sourceSpectralError_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖sourceSpectralError hY L U I a (fun n hnI => (hn n hnI).ne')‖ ≤
      1000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (L + P) * coefficientMass I a := by
  classical
  let A := coefficientMass I a
  let B := 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 * A
  have hA : 0 ≤ A := coefficientMass_nonneg I a
  have hl : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (l : ℕ+) :
      ‖spectralError (Tests.logTest Y hY) hY l U I a a (fun n hnI => (hn n hnI).ne')‖ ≤
        B * (1 + P / (l : ℝ)) := by
    have hh := norm_spectralError_le (Tests.logTest Y hY) hY l U I a a hP hn hnP hA rfl rfl
    have hD := Tests.logTest_derivativeBudget Y hY
    have hl0 : (0 : ℝ) < l := by exact_mod_cast l.pos
    apply hh.trans
    change _ ≤ B * (1 + P / (l : ℕ))
    dsimp [B]
    calc
      _ ≤ 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
          (1 + P / (l : ℕ)) * A := by gcongr
      _ = _ := by ring
  unfold sourceSpectralError
  calc
    _ ≤ ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        ‖Tests.levelWeight (Real.log ((l : ℝ) / L)) *
          spectralError (Tests.logTest Y hY) hY l U I a a _‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        B * (‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ))) := by
      apply Finset.sum_le_sum
      intro l hlI
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hp l) (norm_nonneg _)).trans_eq (by ring)
    _ = B * ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        ‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ B * (27 * (L + P)) := mul_le_mul_of_nonneg_left (source_level_factor_sum_le hL hP.le) hB
    _ ≤ _ := by
      have hbase : 0 ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) * (L + P) * A := by positivity
      dsimp [B, A] at *
      nlinarith

set_option maxHeartbeats 2000000 in
lemma norm_exchangeSpectralIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (s : ℝ) :
    ‖exchangeSpectralIntegrand hY L P U I a (fun n hnI => (hn n hnI).ne') s‖ ≤
      (10000000000000000000000 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
        (P * Y / L + P) * coefficientMass I a) * ((1 + |s|) ^ 6 * ‖Tests.levelFourierDensity s‖) := by
  classical
  let A := coefficientMass I a
  let B := 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
    10000000000000000 * (1 + |s|) ^ 6 * A
  have hA : 0 ≤ A := coefficientMass_nonneg I a
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hl : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (c : ℕ+) : ‖spectralError ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) (fun n hnI => (hn n hnI).ne')‖ ≤
        B * (1 + P / (c : ℝ)) := by
    have hh := norm_spectralError_le ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) hP hn hnP hA
      (coefficientMass_twist I a _) (coefficientMass_twist I a _)
    have hD := Tests.logTest_twist_budget Y hY s
    have hc0 : (0 : ℝ) < c := by exact_mod_cast c.pos
    apply hh.trans
    change _ ≤ B * (1 + P / (c : ℕ))
    dsimp [B]
    calc
      _ ≤ 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) *
          (10000000000000000 * (1 + |s|) ^ 6) * (1 + P / (c : ℕ)) * A := by gcongr
      _ = _ := by ring
  unfold exchangeSpectralIntegrand
  rw [norm_mul]
  calc
    _ ≤ ‖Tests.levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y,
        ‖levelMellinPhase Y L c s * spectralError ((Tests.logTest Y hY).mellinTwist s) hY c U I
          (spectralTwist a (-s / 2)) (spectralTwist a (s / 2)) _‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖Tests.levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y, B * (1 + P / (c : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro c hc
      simpa only [norm_mul, levelMellinPhase_norm, one_mul] using hp c
    _ = ‖Tests.levelFourierDensity s‖ * (B * ∑ c ∈ sourceExchangeLevels L P Y, (1 + P / (c : ℝ))) := by
      simp only [Finset.mul_sum]
    _ ≤ ‖Tests.levelFourierDensity s‖ * (B * (100000 * (P * Y / L + P))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exchange_level_factor_sum_le hL hP hY0) hB) (norm_nonneg _)
    _ ≤ _ := by
      dsimp [B, A]
      have hbase : 0 ≤ Real.exp 301200 * (1 + Real.log (2 * Y)) *
          (P * Y / L + P) * coefficientMass I a * ((1 + |s|) ^ 6 * ‖Tests.levelFourierDensity s‖) := by positivity
      nlinarith

end

end Erdos287.ClassicalDI.IntervalMean.Ordinary
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Support
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option maxHeartbeats 2600000 in
theorem bandCoefficientVector_scalar_support {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ᵐ e : spectrum ℝ (bandLaplacian hN U) ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        (e : ℝ)∈Icc (3/16) U :=
  Selberg.bandCoefficientVector_selberg_support hN U I a hn0

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Partition
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ExchangeBudget

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1400000 in
def positiveBandPairing {Y : ℝ} (g : LogTest Y) {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (fun r => sameSignPositiveMultiplier g (r : ℝ))
    (bandCoefficientVector hN U I a hn0) (bandCoefficientVector hN U I b hn0)

set_option maxHeartbeats 1400000 in
def exceptionalPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  inner ℂ (CorrectedBound.exceptionalColumn hN U I a hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CorrectedBound.sameSignExceptionalProfile hN U g hY)
      (CorrectedBound.exceptionalColumn hN U I b hn0))

set_option maxHeartbeats 1400000 in
theorem positiveMultiplier_partition_pointwise {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    {N : ℕ} (hN : 0 < N) (U : ℝ) (r : spectrum ℝ (bandLaplacian hN U))
    (hr : (r : ℝ) ∈ Icc (3 / 16) U) :
    sameSignPositiveMultiplier g (r : ℝ) =
      (Subtype.val ⁻¹' Icc (1 / 4) U).indicator (sameSignRegularProfile hN U g hY) r +
      (Subtype.val ⁻¹' exceptionalBand).indicator
        (CorrectedBound.sameSignExceptionalProfile hN U g hY) r := by
  by_cases hreg : 1 / 4 ≤ (r : ℝ)
  · have hR : r ∈ Subtype.val ⁻¹' Icc (1 / 4) U := ⟨hreg, hr.2⟩
    have hE : r ∉ Subtype.val ⁻¹' exceptionalBand := by
      intro he
      exact (not_lt_of_ge hreg) he.2
    rw [indicator_of_mem hR, indicator_of_notMem hE, add_zero,
      sameSignPositiveMultiplier, if_pos hreg]
    rfl
  · have hR : r ∉ Subtype.val ⁻¹' Icc (1 / 4) U := fun hh => hreg hh.1
    have hE : r ∈ Subtype.val ⁻¹' exceptionalBand := ⟨hr.1, lt_of_not_ge hreg⟩
    rw [indicator_of_notMem hR, indicator_of_mem hE, zero_add,
      CorrectedBound.sameSignExceptionalProfile_apply hN U g hY r ⟨hr.1, (lt_of_not_ge hreg).le⟩,
      sameSignPositiveMultiplier, if_neg hreg]

set_option maxHeartbeats 1400000 in
theorem matrixIntegral_two_terms {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F G : spectrum ℝ M → ℂ) (u v : H)
    (hF : ∀ w ∈ polarizationVectors u v, Integrable F (scalarMeasure M hM w))
    (hG : ∀ w ∈ polarizationVectors u v, Integrable G (scalarMeasure M hM w)) :
    spectrumMatrixSpectralIntegral M hM (fun r => F r + G r) u v =
      spectrumMatrixSpectralIntegral M hM F u v + spectrumMatrixSpectralIntegral M hM G u v := by
  have h := SingleExchange.matrixIntegral_three_terms M hM F G (fun _ => 0) u v hF hG
    (fun _ _ => integrable_const (0 : ℂ))
  have hz : spectrumMatrixSpectralIntegral M hM (fun _ => 0) u v = 0 := by
    simp only [spectrumMatrixSpectralIntegral, Complex.zero_re, Complex.zero_im,
      integral_zero, polarizedValue]
    ring
  simpa only [sub_zero, hz] using h

set_option maxHeartbeats 1400000 in
theorem positiveBandPairing_partition {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    positiveBandPairing g hN U I a b hn0 =
      regularPairing g hY hN U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 +
      exceptionalPairing g hY hN U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := bandCoefficientVector hN U I a hn0
  let v := bandCoefficientVector hN U I b hn0
  let R : Set (spectrum ℝ M) := Subtype.val ⁻¹' Icc (1 / 4) U
  let E : Set (spectrum ℝ M) := Subtype.val ⁻¹' exceptionalBand
  let fR := sameSignRegularProfile hN U g hY
  let fE := CorrectedBound.sameSignExceptionalProfile hN U g hY
  have hR : MeasurableSet R := measurableSet_Icc.preimage measurable_subtype_coe
  have hE : MeasurableSet E := measurableSet_exceptionalBand.preimage measurable_subtype_coe
  have hpt (c : ℤ → ℂ) :
      (fun r : spectrum ℝ M => sameSignPositiveMultiplier g (r : ℝ)) =ᵐ[
        scalarMeasure M hM (bandCoefficientVector hN U I c hn0)]
      (fun r => R.indicator fR r + E.indicator fE r) := by
    filter_upwards [bandCoefficientVector_scalar_support hN U I c hn0] with r hr
    exact positiveMultiplier_partition_pointwise g hY hN U r hr
  have hproj (B : Set ℝ) (hB : MeasurableSet B) (c : ℤ → ℂ) :
      spectralProjection M hM (Subtype.val ⁻¹' B) (hB.preimage measurable_subtype_coe)
        (bandCoefficientVector hN U I c hn0) = surfaceSpectralProjection hN B hB
          (bandCoefficientVector hN U I c hn0) :=
    surfaceBand_realProjection_eq hN U hM B hB _ (bandCoefficientVector_projection hN U I c hn0)
  have he : positiveBandPairing g hN U I a b hn0 =
      inner ℂ (surfaceSpectralProjection hN (Icc (1 / 4) U) measurableSet_Icc u)
        (complexContinuousCalculus M hM fR (surfaceSpectralProjection hN (Icc (1 / 4) U) measurableSet_Icc v)) +
      inner ℂ (surfaceSpectralProjection hN exceptionalBand measurableSet_exceptionalBand u)
        (complexContinuousCalculus M hM fE (surfaceSpectralProjection hN exceptionalBand measurableSet_exceptionalBand v)) := by
    calc
      _ = spectrumMatrixSpectralIntegral M hM
          (fun r => R.indicator fR r + E.indicator fE r) u v :=
        spectrumMatrixSpectralIntegral_congr_ae_pair M hM _ _ u v (hpt a) (hpt b)
      _ = _ := by
        refine (matrixIntegral_two_terms M hM (R.indicator fR) (E.indicator fE) u v
          (fun w _ => SingleExchange.integrable_indicator_continuous M hM fR R hR w)
          (fun w _ => SingleExchange.integrable_indicator_continuous M hM fE E hE w)).trans ?_
        refine (congrArg₂ (· + ·)
          (SingleExchange.matrixIntegral_indicator M hM R hR fR u v)
          (SingleExchange.matrixIntegral_indicator M hM E hE fE u v)).trans ?_
        exact congrArg₂ (· + ·)
          (congrArg₂ (fun x y => inner ℂ x (complexContinuousCalculus M hM fR y))
            (hproj (Icc (1 / 4) U) measurableSet_Icc a) (hproj (Icc (1 / 4) U) measurableSet_Icc b))
          (congrArg₂ (fun x y => inner ℂ x (complexContinuousCalculus M hM fE y))
            (hproj exceptionalBand measurableSet_exceptionalBand a)
            (hproj exceptionalBand measurableSet_exceptionalBand b))
  simpa only [u, v, M, hM, fR, fE, regularPairing, exceptionalPairing, regularCoefficientVector,
    CorrectedBound.exceptionalColumn, subbandCoefficientVector, star_star, starRingEnd_apply] using! he

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Coercivity
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

set_option maxHeartbeats 1800000 in
theorem exceptionalProfile_source_coercive {N : ℕ} (hN : 0 < N) (U Y : ℝ) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ∈ exceptionalBand) :
    Y ^ (2 * Real.sqrt (1 / 4 - r.val)) / 16 ≤
      -(CorrectedBound.sameSignExceptionalProfile hN U (Tests.logTest Y hY) hY r).re := by
  rw [CorrectedBound.sameSignExceptionalProfile_apply hN U _ hY r ⟨hr.1, hr.2.le⟩]
  have hs := exceptionalBand_parameter hr
  exact Tests.logTest_exceptional_coercive hY hs.1 hs.2

set_option maxHeartbeats 1800000 in
theorem surfaceMass_le_source_pairing {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Y : ℝ) (hY : 1 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceMass hN Y I a hn0 ≤ -16 * (exceptionalPairing (Tests.logTest Y hY) hY hN U I a a hn0).re := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := CorrectedBound.exceptionalColumn hN U I a hn0
  let f := CorrectedBound.sameSignExceptionalProfile hN U (Tests.logTest Y hY) hY
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => 16 * -(f r).re, by fun_prop⟩
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have he : (∫ r, exceptionalGrowthProfile M Y hY0 r ∂scalarMeasure M hM z) = surfaceMass hN Y I a hn0 :=
    CorrectedBound.spectral_growth_mass_eq hN U hU hY0 I a hn0
  have hright : -16 * (exceptionalPairing (Tests.logTest Y hY) hY hN U I a a hn0).re =
      ∫ r, F r ∂scalarMeasure M hM z := by
    refine (congrArg (fun x : ℝ => -16 * x) (complexContinuousCalculus_re_inner M hM f z)).trans ?_
    refine (integral_const_mul (-16 : ℝ) (fun r => (f r).re) (μ := scalarMeasure M hM z)).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with r
    change -16 * (f r).re = 16 * -(f r).re
    ring
  rw [← he, hright]
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM z
    (CorrectedBound.exceptionalColumn_band hN U hU I a hn0) exceptionalBand measurableSet_exceptionalBand
    (surfaceSpectralProjection_idempotent hN _ _ _)
  apply integral_mono_ae
    (continuous_integrable_scalar_local M hM z (exceptionalGrowthProfile M Y hY0))
    (continuous_integrable_scalar_local M hM z F)
  filter_upwards [hmem] with r hr
  have hp := exceptionalProfile_source_coercive hN U Y hY r hr
  change Y ^ (2 * Real.sqrt (1 / 4 - r.val)) ≤ 16 * -(f r).re
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hp

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Exchange.Pairing
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

set_option maxHeartbeats 1800000 in
lemma exceptionalPairing_norm_le {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1/4 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n∈I,n≠0) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val∈exceptionalBand →
      ‖CorrectedBound.sameSignExceptionalProfile hN U g hY r‖ ≤ C*Y^(2*Real.sqrt (1/4-r.val))) :
    ‖exceptionalPairing g hY hN U I a b hn0‖ ≤
      C*Real.sqrt (surfaceMass hN Y I a hn0)*Real.sqrt (surfaceMass hN Y I b hn0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := CorrectedBound.exceptionalColumn hN U I a hn0
  let v := CorrectedBound.exceptionalColumn hN U I b hn0
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  let W := exceptionalHalfGrowthProfile M Y hY0
  let f := CorrectedBound.sameSignExceptionalProfile hN U g hY
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (CorrectedBound.exceptionalColumn_band hN U hU I b hn0) exceptionalBand measurableSet_exceptionalBand
    (surfaceSpectralProjection_idempotent hN _ _ _)
  have hpt : ∀ᵐ r ∂scalarMeasure M hM v, ‖f r‖ ≤ C*W r*W r := by
    filter_upwards [hmem] with r hr
    have hh := hpoint r hr
    rw [← exceptionalHalfGrowthProfile_sq M Y hY0 r] at hh
    simpa only [W,pow_two,mul_assoc] using hh
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f W W
    (fun r => Real.rpow_pos_of_pos hY0 _) u v hpt
  simp_rw [show ∀ r, W r^2=exceptionalGrowthProfile M Y hY0 r from exceptionalHalfGrowthProfile_sq M Y hY0] at hcs
  have haEq : (∫ r, exceptionalGrowthProfile M Y hY0 r ∂scalarMeasure M hM u) = surfaceMass hN Y I a hn0 :=
    CorrectedBound.spectral_growth_mass_eq hN U hU hY0 I a hn0
  have hbEq : (∫ r, exceptionalGrowthProfile M Y hY0 r ∂scalarMeasure M hM v) = surfaceMass hN Y I b hn0 :=
    CorrectedBound.spectral_growth_mass_eq hN U hU hY0 I b hn0
  rw [haEq,hbEq] at hcs
  have ha := surfaceMass_nonneg hN hY0.le I a hn0
  have hb := surfaceMass_nonneg hN hY0.le I b hn0
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  convert hcs using 1 <;>
    simp only [exceptionalPairing,u,v,M,hM,f,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb] <;> ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.NativeSource
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000 in
def bandTracePairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact ExchangeBudget.holomorphicPairing g (N : ℕ) I a b -
    positiveBandPairing g N.pos U I a b hn0

set_option maxHeartbeats 1800000 in
theorem bandTracePairing_partition {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+)
    (U : ℝ) (hU : 1 / 4 ≤ U) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    bandTracePairing g hY N U I a b hn0 =
      -ExchangeBudget.Signed.spectralError g hY N U I a b hn0 -
        exceptionalPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  unfold bandTracePairing
  rw [positiveBandPairing_partition g hY N.pos U hU I a b hn0]
  unfold ExchangeBudget.Signed.spectralError
  ring

set_option maxHeartbeats 1800000 in
theorem bandTracePairing_tendsto {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn : ∀ n ∈ I, 0 < n) (hn0 : ∀ n ∈ I, n ≠ 0) :
    Tendsto (fun j : ℕ => bandTracePairing g hY N (j : ℝ) I a b hn0) atTop
      (𝓝 (physicalBilinear g (zero_lt_one.trans_le hY) N I a b hn0)) := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  simpa only [bandTracePairing, positiveBandPairing, physicalBilinear] using
    band_sameSign_ordinary_bilinear_trace N.pos I a b hn hn0 g hY

set_option maxHeartbeats 1800000 in
def sourceEnvelope {Y : ℝ} (hY : 1 ≤ Y) (L : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℝ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeightReal (Real.log ((l : ℝ) / L)) *
    surfaceMass l.pos Y I a hn0

set_option maxHeartbeats 1800000 in
def sourceNativeTrace {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    bandTracePairing (Tests.logTest Y hY) hY l U I (fun n => conj (a n)) (fun n => conj (a n)) hn0

set_option maxHeartbeats 1800000 in
def sourceSpectralError {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ) (I : Finset ℤ)
    (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, Tests.levelWeight (Real.log ((l : ℝ) / L)) *
    ExchangeBudget.Signed.spectralError (Tests.logTest Y hY) hY l U I
      (fun n => conj (a n)) (fun n => conj (a n)) hn0

set_option maxHeartbeats 1800000 in
theorem mean_le_sourceEnvelope {L Y : ℝ} (hL : 0 < L) (hY : 1 ≤ Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L Y I a hn0 ≤ sourceEnvelope hY L I a hn0 := by
  classical
  let F : ℕ+ → ℝ := fun l => Tests.levelWeightReal (Real.log ((l : ℝ) / L)) * surfaceMass l.pos Y I a hn0
  let emb : levelWindow L ↪ ℕ+ :=
    ⟨fun N => ⟨N.val, levelWindow_pos N.property⟩, fun a b h => Subtype.ext (congrArg PNat.val h)⟩
  let W := (levelWindow L).attach.map emb
  have hs : W ⊆ positiveLevelRange ⌊9 * L⌋₊ := by
    intro l hl
    obtain ⟨N, hN, rfl⟩ := Finset.mem_map.mp hl
    apply (mem_positiveLevelRange_floor _ _).mpr
    exact (levelWindow_upper N.property).le.trans (by linarith)
  have he : mean L Y I a hn0 = ∑ l ∈ W, F l := by
    rw [Finset.sum_map]
    unfold mean
    rw [← Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intro N hN
    have hw := Tests.levelWeight_dyadic_one hL (levelWindow_lower N.property) (levelWindow_upper N.property).le
    have hwR : Tests.levelWeightReal (Real.log ((N.val : ℝ) / L)) = 1 := Complex.ofReal_injective hw
    dsimp only [F,emb,Function.Embedding.coeFn_mk]
    change surfaceMass (levelWindow_pos N.property) Y I a hn0 =
      Tests.levelWeightReal (Real.log ((N.val : ℝ)/L))*surfaceMass (levelWindow_pos N.property) Y I a hn0
    rw [hwR,one_mul]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun l _ _ =>
    mul_nonneg (Tests.levelWeightReal_bounds _).1 (surfaceMass_nonneg l.pos (by linarith) I a hn0))

set_option maxHeartbeats 1800000 in
theorem sourceEnvelope_le_bandTrace {L Y : ℝ} (hY : 1 ≤ Y) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    sourceEnvelope hY L I a hn0 ≤
      16 * ((sourceSpectralError hY L U I a hn0).re + (sourceNativeTrace hY L U I a hn0).re) := by
  classical
  have hp (l : ℕ+) : surfaceMass l.pos Y I a hn0 ≤
      16 * ((ExchangeBudget.Signed.spectralError (Tests.logTest Y hY) hY l U I
        (fun n => conj (a n)) (fun n => conj (a n)) hn0).re +
        (bandTracePairing (Tests.logTest Y hY) hY l U I
          (fun n => conj (a n)) (fun n => conj (a n)) hn0).re) := by
    have hc := surfaceMass_le_source_pairing l.pos U hU Y hY I a hn0
    rw [bandTracePairing_partition _ hY l U hU]
    simp only [Complex.sub_re,Complex.neg_re,Complex.conj_conj] at hc ⊢
    convert hc using 1 <;> ring
  unfold sourceEnvelope sourceSpectralError sourceNativeTrace
  simp only [Complex.re_sum, Complex.mul_re, Tests.levelWeight, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have h := mul_le_mul_of_nonneg_left (hp l)
    (Tests.levelWeightReal_bounds (Real.log ((l : ℝ)/L))).1
  convert h using 1 <;> ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Exchange.Exceptional
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000 in
lemma conj_spectralTwist_one (t : ℝ) :
    (fun n => conj (spectralTwist (fun _=>1) t n))=spectralTwist (fun _=>1) (-t) := by
  funext n
  simp only [spectralTwist,one_mul,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1800000 in
lemma exceptionalPairing_norm_le_half_mass {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1/4 ≤ U)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (I : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n∈I,n≠0) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val∈exceptionalBand →
      ‖CorrectedBound.sameSignExceptionalProfile hN U g hY r‖ ≤ C*Y^(2*Real.sqrt (1/4-r.val))) :
    ‖exceptionalPairing g hY hN U I a b hn0‖ ≤
      (C/2)*(surfaceMass hN Y I a hn0+surfaceMass hN Y I b hn0) := by
  have hh := exceptionalPairing_norm_le hN U hU g hY I a b hn0 hC hpoint
  have ha := surfaceMass_nonneg hN (by linarith : 0 ≤ Y) I a hn0
  have hb := surfaceMass_nonneg hN (by linarith : 0 ≤ Y) I b hn0
  have ham : Real.sqrt (surfaceMass hN Y I a hn0)*Real.sqrt (surfaceMass hN Y I b hn0) ≤
      (surfaceMass hN Y I a hn0+surfaceMass hN Y I b hn0)/2 := by
    nlinarith [sq_nonneg (Real.sqrt (surfaceMass hN Y I a hn0)-Real.sqrt (surfaceMass hN Y I b hn0)),
      Real.sq_sqrt ha,Real.sq_sqrt hb]
  have h := mul_le_mul_of_nonneg_left ham hC
  exact hh.trans (by convert h using 1 <;> ring)

set_option maxHeartbeats 1800000 in
def exceptionalExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c∈sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
      (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
      (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0

set_option maxHeartbeats 1800000 in
lemma half_twist_factor_le (s : ℝ) :
    (1+|s/2| * Real.log 2)^2 ≤ (1+|s|)^2 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  have hl0 := Real.log_nonneg (by norm_num : (1 : ℝ)≤2)
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have hb : 1+|s|/2*Real.log 2 ≤ 1+|s| := by nlinarith [abs_nonneg s]
  exact pow_le_pow_left₀ (by positivity) hb 2

set_option maxHeartbeats 1800000 in
lemma norm_exceptionalExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (U : ℝ) (hU : 1/4 ≤ U) {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) :
    ‖exceptionalExchangeIntegrand hY L P U I hn0 s‖ ≤
      (36*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*
        exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) *
          ((1+|s|)^8*‖Tests.levelFourierDensity s‖) := by
  classical
  have hY0 := zero_lt_one.trans_le hY
  let X := exchangeIntervalSup (P*Y/L) Y P hY0
  let C := 2*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*(1+|s|)^6
  have hX : 0 ≤ X := exchangeIntervalSup_nonneg _ _ _ hY0
  have hlog : 0 ≤ 1+Real.log (2*Y) := by have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y); linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpair (c : ℕ+) :
      ‖exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
        (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
        (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0‖ ≤
      (C/2)*(surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0+
        surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0) := by
    have hp := exceptionalPairing_norm_le_half_mass c.pos U hU
      ((Tests.logTest Y hY).mellinTwist s) hY I
      (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
      (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0 hC (fun r hr => ?_)
    · simpa only [conj_spectralTwist_one,neg_neg,neg_div] using hp
    · have h := CorrectedBound.sameSignExceptionalProfile_upper c.pos U
        ((Tests.logTest Y hY).mellinTwist s) hY r ⟨hr.1,hr.2.le⟩
      apply h.trans
      dsimp only [C]
      have hb := Tests.logTest_twist_budget Y hY s
      calc
        _ ≤ 2*(Real.exp 200*(1+Real.log (2*Y))*(10000000000000000*(1+|s|)^6))*
            Y^(2*Real.sqrt (1/4-r.val)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.exp_pos _).le hlog)) (by norm_num)
        _ = _ := by ring
  have hma := sum_sourceExchangeLevels_twist_le hL hP hY0 hI hIP (s/2) hn0
  have hmb := sum_sourceExchangeLevels_twist_le hL hP hY0 hI hIP (-s/2) hn0
  have hA : (∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0) ≤
      18*(1+|s|)^2*X := hma.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (half_twist_factor_le s) (by norm_num)) hX)
  have hB : (∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0) ≤
      18*(1+|s|)^2*X := by
    have hh := half_twist_factor_le (-s)
    simp only [abs_neg] at hh
    exact hmb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hX)
  unfold exceptionalExchangeIntegrand
  rw [norm_mul]
  calc
    _ ≤ ‖Tests.levelFourierDensity s‖*∑ c∈sourceExchangeLevels L P Y,
        ‖levelMellinPhase Y L c s*exceptionalPairing ((Tests.logTest Y hY).mellinTwist s) hY c.pos U I
          (fun n => conj (spectralTwist (fun _=>1) (-s/2) n))
          (fun n => conj (spectralTwist (fun _=>1) (s/2) n)) hn0‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖Tests.levelFourierDensity s‖*∑ c∈sourceExchangeLevels L P Y,
        (C/2)*(surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0+
          surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro c hc
      simpa only [norm_mul,levelMellinPhase_norm,one_mul] using hpair c
    _ = ‖Tests.levelFourierDensity s‖*((C/2)*
        ((∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (s/2)) hn0)+
          ∑ c∈sourceExchangeLevels L P Y,surfaceMass c.pos Y I (spectralTwist (fun _=>1) (-s/2)) hn0)) := by
      simp only [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    _ ≤ ‖Tests.levelFourierDensity s‖*((C/2)*(18*(1+|s|)^2*X+18*(1+|s|)^2*X)) := by
      gcongr
    _ = _ := by
      dsimp [C,X]
      rw [show (8 : ℕ)=6+2 by norm_num,pow_add]
      ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Exchange.Source
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform ExchangeBudget

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1600000 in
lemma sourceNativeTrace_one_tendsto {Y : ℝ} (hY : 1 ≤ Y) (L : ℝ)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (hn0 : ∀ n∈I,n≠0) :
    Tendsto (fun j : ℕ => sourceNativeTrace hY L (j : ℝ) I (fun _=>1) hn0) atTop
      (𝓝 (sourceGeometry hY L I (fun _=>1) hn0)) := by
  unfold sourceNativeTrace sourceGeometry
  apply tendsto_finsetSum
  intro l hl
  simpa only [map_one] using
    (bandTracePairing_tendsto (Tests.logTest Y hY) hY l I (fun _=>1) (fun _=>1) hn hn0).const_mul
      (Tests.levelWeight (Real.log ((l : ℝ)/L)))

set_option maxHeartbeats 1600000 in
lemma sourceSpectralError_one_eq {Y : ℝ} (hY : 1 ≤ Y) (L U : ℝ)
    (I : Finset ℤ) (hn0 : ∀ n∈I,n≠0) :
    sourceSpectralError hY L U I (fun _=>1) hn0 =
      Ordinary.sourceSpectralError hY L U I (fun _=>1) hn0 := by
  simp only [sourceSpectralError,Ordinary.sourceSpectralError,ExchangeBudget.Signed.spectralError,
    Ordinary.spectralError,map_one]

set_option maxHeartbeats 1600000 in
theorem mean_le_source_geometry {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) :
    mean L Y I (fun _=>1) (fun n hnI => (hn n hnI).ne') ≤
      16*(1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*coefficientMass I (fun _=>1)+
        ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖) := by
  let hn0 : ∀ n∈I,n≠0 := fun n hnI => (hn n hnI).ne'
  let B := 1000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(L+P)*coefficientMass I (fun _=>1)
  let G := sourceGeometry hY L I (fun _=>1) hn0
  have ht := sourceNativeTrace_one_tendsto hY L I hn hn0
  have hlim : Tendsto (fun j : ℕ => 16*(B+(sourceNativeTrace hY L (j : ℝ) I (fun _=>1) hn0).re))
      atTop (𝓝 (16*(B+G.re))) :=
    (tendsto_const_nhds.add ((Complex.continuous_re.tendsto _).comp ht)).const_mul 16
  have hm : mean L Y I (fun _=>1) hn0 ≤ 16*(B+G.re) := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hjR : (1 : ℝ)≤j := by exact_mod_cast hj
    have henv := sourceEnvelope_le_bandTrace (L:=L) hY (j : ℝ) (by linarith) I (fun _=>1) hn0
    have hmean := mean_le_sourceEnvelope hL hY I (fun _=>1) hn0
    have herror := Ordinary.norm_sourceSpectralError_le hL hP hY (j : ℝ) I (fun _=>1) hn hnP
    rw [← sourceSpectralError_one_eq] at herror
    have hre := (Complex.re_le_norm (sourceSpectralError hY L (j : ℝ) I (fun _=>1) hn0)).trans herror
    dsimp only [B] at *
    linarith
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Complex.re_le_norm G) B) (by norm_num))

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.InitialEstimate
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Finset SpectralProbe BesselTransform

set_option maxHeartbeats 1800000 in
theorem interval_mean_initial_bound {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) :
    mean L Y I (fun _=>1) (nonzero_of_inWindow (zero_lt_one.trans_le hP) hIP) ≤
      initialConstant*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  let A := ExchangeBudget.coefficientMass I (fun _=>1)
  let R := (2*L*P*Y)^epsilon
  let F := 1+Real.log (2*Y)
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := zero_lt_one.trans_le hY
  have he := epsilon_pos
  have hC := initialConstant_pos
  have hR : 0≤R := by dsimp [R]; positivity
  have hA : 0≤A := ExchangeBudget.coefficientMass_nonneg I _
  have hAm : A≤2*P := interval_coefficientMass_le hP hI hIP
  have hF : 0≤F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hn (n : ℤ) (hnI : n∈I) : 0<n := by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n∈I) : (n.natAbs : ℝ)≤2*P := by
    rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hm := mean_le_source_geometry hL0 hP0 hY I hn hnP
  have hg := norm_sourceGeometry_initial hL hP hY hI hIP hn
  have ho : 16*(1000000000000000*Real.exp 301200*F*(L+P)*A) ≤
      (initialConstant/2)*R*P*(L+P+Y) := initial_ordinary_budget_absorption hL hP hY hA hAm
  have hgeo : 16*‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (initialConstant/2)*R*P*(L+P+Y) := by
    calc
      _ ≤ 16*((initialConstant/32)*R*P*(P+Y)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = (initialConstant/2)*R*P*(P+Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*F*(L+P)*A+
        ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖) := hm
    _ = 16*(1000000000000000*Real.exp 301200*F*(L+P)*A)+
        16*‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ := mul_add _ _ _
    _ ≤ (initialConstant/2)*R*P*(L+P+Y)+(initialConstant/2)*R*P*(L+P+Y) := add_le_add ho hgeo
    _ = _ := by dsimp [R]; ring

set_option maxHeartbeats 1800000 in
theorem interval_initial_bound {L P Y : ℝ} (hL : 1≤L) (hP : 1≤P) (hY : 1≤Y) :
    intervalSup L Y P (zero_lt_one.trans_le hY) ≤
      initialConstant*(2*L*P*Y)^epsilon*P*(L+P+Y) := by
  apply intervalSup_le L Y (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP)
  intro I hI hIP
  exact interval_mean_initial_bound hL hP hY hI hIP

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Exchange.Pointwise
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000 in
def bandExchangeIntegrand {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (I : Finset ℤ)
    (hn0 : ∀ n∈I,n≠0) (s : ℝ) : ℂ :=
  Tests.levelFourierDensity s * ∑ c∈sourceExchangeLevels L P Y, levelMellinPhase Y L c s *
    bandTracePairing ((Tests.logTest Y hY).mellinTwist s) hY c U I
      (spectralTwist (fun _=>1) (-s/2)) (spectralTwist (fun _=>1) (s/2)) hn0

set_option maxHeartbeats 1800000 in
theorem bandExchangeIntegrand_tendsto {Y : ℝ} (hY : 1 ≤ Y) (L P : ℝ)
    (I : Finset ℤ) (hn : ∀ n∈I,0<n) (s : ℝ) :
    Tendsto (fun j : ℕ => bandExchangeIntegrand hY L P j I (fun n hnI => (hn n hnI).ne') s)
      atTop (𝓝 (geometryExchangeIntegrand hY L P I (fun _=>1) (fun n hnI => (hn n hnI).ne') s)) := by
  unfold bandExchangeIntegrand geometryExchangeIntegrand
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro c hc
  exact (bandTracePairing_tendsto ((Tests.logTest Y hY).mellinTwist s) hY c I
    (spectralTwist (fun _=>1) (-s/2)) (spectralTwist (fun _=>1) (s/2)) hn _).const_mul _

set_option maxHeartbeats 1800000 in
theorem bandExchangeIntegrand_partition {Y : ℝ} (hY : 1 ≤ Y) (L P U : ℝ) (hU : 1/4 ≤ U)
    (I : Finset ℤ) (hn0 : ∀ n∈I,n≠0) (s : ℝ) :
    bandExchangeIntegrand hY L P U I hn0 s =
      -Ordinary.exchangeSpectralIntegrand hY L P U I (fun _=>1) hn0 s -
        exceptionalExchangeIntegrand hY L P U I hn0 s := by
  classical
  unfold bandExchangeIntegrand Ordinary.exchangeSpectralIntegrand exceptionalExchangeIntegrand
  simp only [bandTracePairing_partition _ hY _ U hU,ExchangeBudget.Signed.spectralError,
    Ordinary.spectralError,Finset.mul_sum,Finset.sum_sub_distrib,mul_sub,mul_neg,Finset.sum_neg_distrib]

set_option maxHeartbeats 1800000 in
theorem norm_geometryExchangeIntegrand_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n)
    (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) (s : ℝ) :
    ‖geometryExchangeIntegrand hY L P I (fun _=>1) (fun n hnI => (hn n hnI).ne') s‖ ≤
      (10000000000000000000000*Real.exp 301200*(1+Real.log (2*Y))*(P*Y/L+P)*
        ExchangeBudget.coefficientMass I (fun _=>1))*((1+|s|)^6*‖Tests.levelFourierDensity s‖)+
      (36*Real.exp 200*(1+Real.log (2*Y))*10000000000000000*
        exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY))*
          ((1+|s|)^8*‖Tests.levelFourierDensity s‖) := by
  apply le_of_tendsto (bandExchangeIntegrand_tendsto hY L P I hn s).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ)≤j := by exact_mod_cast hj
  rw [bandExchangeIntegrand_partition hY L P j (by linarith) I _ s]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add (Ordinary.norm_exchangeSpectralIntegrand_le hL hP hY j I (fun _=>1) hn hnP s)
    (norm_exceptionalExchangeIntegrand_le hL hP hY j (by linarith) hI hIP _ s)

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Exchange.GeometryBound
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform

open scoped Topology

set_option maxHeartbeats 1800000 in
lemma sixthEighthBound {f : ℝ → ℂ} (hi : Integrable f)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hpoint : ∀ s : ℝ, ‖f s‖ ≤ B*((1+|s|)^6*‖Tests.levelFourierDensity s‖)+
        D*((1+|s|)^8*‖Tests.levelFourierDensity s‖)) :
    ‖∫ s : ℝ, f s‖ ≤ B*(10 : ℝ)^30+D*(10 : ℝ)^35 := by
  have hb := Tests.levelFourierDensity_sixth_integrable.const_mul B
  have hd := Tests.levelFourierDensity_eighth_integrable.const_mul D
  have hs := Tests.levelFourierDensity_sixth_moment_le.trans
    (by norm_num : (1000000000000000000000000000000 : ℝ) ≤ 10 ^ 30)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hi.norm (hb.add hd) hpoint).trans ?_
  exact (integral_add hb hd).le.trans (add_le_add
    ((integral_const_mul _ _).le.trans (mul_le_mul_of_nonneg_left hs hB))
    ((integral_const_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left Tests.levelFourierDensity_eighth_moment_le hD)))

set_option maxHeartbeats 1800000 in
lemma sixthEighthConstants {F R A X : ℝ} (hF : 0 ≤ F) (hR : 0 ≤ R) (hA : 0 ≤ A) (hX : 0 ≤ X) :
    10000000000000000000000 * Real.exp 301200 * F * R * A * (10 : ℝ)^30 +
      36 * Real.exp 200 * F * 10000000000000000 * X * (10 : ℝ)^35 ≤
    Real.exp 600000 * F * (R * A + X) := by
  rw [mul_add]
  apply add_le_add
  · calc
      _ = (10:ℝ)^52 * Real.exp 301200 * F * (R * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right numerical_ordinary_coefficient hF) (mul_nonneg hR hA)
  · calc
      _ = (36 * Real.exp 200 * (10:ℝ)^16 * (10:ℝ)^35) * F * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right numerical_exceptional_coefficient hF) hX

set_option maxHeartbeats 1800000 in
theorem norm_sourceGeometry_le_exchange {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n)
    (hnP : ∀ n∈I,(n.natAbs : ℝ)≤2*P) :
    ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      Real.exp 600000*(1+Real.log (2*Y))*
        ((P*Y/L+P)*ExchangeBudget.coefficientMass I (fun _=>1)+
          exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  let A := ExchangeBudget.coefficientMass I (fun _=>1)
  let X := exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)
  let F := 1+Real.log (2*Y)
  let B := 10000000000000000000000*Real.exp 301200*F*(P*Y/L+P)*A
  let D := 36*Real.exp 200*F*10000000000000000*X
  have hA : 0 ≤ A := ExchangeBudget.coefficientMass_nonneg I _
  have hX : 0 ≤ X := exchangeIntervalSup_nonneg _ _ _ _
  have hF : 0 ≤ F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hCY : 0 < P*Y/L := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hi := geometryExchangeIntegrand_integrable (P:=P) hL hY I (fun _=>1) hn
  have h := sixthEighthBound hi hB hD (norm_geometryExchangeIntegrand_le hL hP hY hI hIP hn hnP)
  have he := sourceGeometry_eq_mellin hL hP hY I (fun _=>1) hn
    (fun n hnI => (hIP n hnI).1) (fun n hnI => (hIP n hnI).2)
  exact (congrArg norm he).le.trans
    (h.trans (sixthEighthConstants hF (add_nonneg hCY.le hP.le) hA hX))

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.OnceExchange
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform

open scoped Topology

set_option maxHeartbeats 1800000 in
theorem interval_mean_once_exchange {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) :
    mean L Y I (fun _=>1) (nonzero_of_inWindow (zero_lt_one.trans_le hP) hIP) ≤
      exchangeConstant*(1+Real.log (2*Y))*
        ((L+P+P*Y/L)*P+exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  let A := ExchangeBudget.coefficientMass I (fun _=>1)
  let C := P*Y/L
  let X := exchangeIntervalSup C Y P (zero_lt_one.trans_le hY)
  let F := 1+Real.log (2*Y)
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := zero_lt_one.trans_le hY
  have hC : 0 < C := by dsimp [C]; positivity
  have hX : 0 ≤ X := exchangeIntervalSup_nonneg _ _ _ _
  have hA : 0 ≤ A := ExchangeBudget.coefficientMass_nonneg I _
  have hAm : A≤2*P := interval_coefficientMass_le hP hI hIP
  have hF : 0 ≤ F := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ)≤2*Y)
    dsimp [F]; linarith
  have hn (n : ℤ) (hnI : n∈I) : 0<n := by exact_mod_cast hP0.trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n∈I) : (n.natAbs : ℝ)≤2*P := by
    rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hm := mean_le_source_geometry hL0 hP0 hY I hn hnP
  have hg := norm_sourceGeometry_le_exchange hL0 hP0 hY hI hIP hn hnP
  have hsrc : 1000000000000000*Real.exp 301200*F*(L+P)*A ≤
      Real.exp 600000*F*(L+P)*A := by
    apply mul_le_mul_of_nonneg_right _ hA
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hF
    convert numerical_source_coefficient using 1 <;> norm_num
  have hpoly : (L+P)*A+((C+P)*A+X) ≤4*((L+P+C)*P+X) := by
    calc
      _ = (L+2*P+C)*A+X := by ring
      _ ≤ (2*(L+P+C))*(2*P)+X := by
        gcongr
        linarith
      _ ≤ _ := by nlinarith
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*F*(L+P)*A+
        ‖sourceGeometry hY L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖) := hm
    _ ≤ 16*(Real.exp 600000*F*(L+P)*A+Real.exp 600000*F*((C+P)*A+X)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hsrc hg) (by norm_num)
    _ = (16*Real.exp 600000*F)*((L+P)*A+((C+P)*A+X)) := by ring
    _ ≤ (16*Real.exp 600000*F)*(4*((L+P+C)*P+X)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (64*Real.exp 600000)*F*((L+P+C)*P+X) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right numerical_once_exchange_coefficient hF

set_option maxHeartbeats 1800000 in
theorem interval_once_exchange {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    intervalSup L Y P (zero_lt_one.trans_le hY) ≤
      exchangeConstant*(1+Real.log (2*Y))*
        ((L+P+P*Y/L)*P+exchangeIntervalSup (P*Y/L) Y P (zero_lt_one.trans_le hY)) := by
  apply intervalSup_le L Y (zero_lt_one.trans_le hY) (zero_lt_one.trans_le hP)
  intro I hI hIP
  exact interval_mean_once_exchange hL hP hY hI hIP

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RecursionStep
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 1200000 in
theorem recursion_exchange_step {L P : ℝ} (hL : recursionThreshold ≤ L)
    (hP : 1 ≤ P) (hPL : P ≤ L) (hlow : P ≤ L ^ (1 - 2 * d))
    (hsmaller : ∀ i : Fin 18,
      intervalSup (exchangedLevel L i) (recursionWeight (exchangedLevel L i) P) P
          (recursionWeight_pos (zero_lt_one.trans_le (exchangedLevel_ge_frequency
            (recursionThreshold_pos.trans_le hL) hP hlow i).1) (zero_lt_one.trans_le hP)) ≤
        averageConstant * (exchangedLevel L i) ^ (1 + 4 * d) * P) :
    intervalSup L (recursionWeight L P) P
        (recursionWeight_pos (recursionThreshold_pos.trans_le hL) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 4 * d) * P := by
  have hL2 : 2 ≤ L := recursionThreshold_ge_two.trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY1 := recursionWeight_ge_one hL1 hP0 hPL
  have hY0 := recursionWeight_pos hL0 hP0
  have hB := averageConstant_pos
  have hC := exchangeConstant_pos
  have hA : 0 < exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hX : exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 ≤
      (averageConstant * L ^ (1 + 4 * d) * P) *
        (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ)))) := by
    apply exchangeIntervalSup_le
    intro i
    have hi := exchangedLevel_ge_frequency hL0 hP hlow i
    have hi0 := zero_lt_one.trans_le hi.1
    have hshrink := recursion_level_shrinks hL i
    have hiL : exchangedLevel L i ≤ L := by linarith
    have hYi0 := recursionWeight_pos hi0 hP0
    have hYiY := recursionWeight_mono hi0 hiL hP0
    calc
      _ ≤ (recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^ (1 / 2 : ℝ) *
          intervalSup (exchangedLevel L i) (recursionWeight (exchangedLevel L i) P) P hYi0 :=
        intervalSup_scale_of_le _ hP0 hYi0 hYiY
      _ ≤ (recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^ (1 / 2 : ℝ) *
          (averageConstant * (exchangedLevel L i) ^ (1 + 4 * d) * P) :=
        mul_le_mul_of_nonneg_left (hsmaller i) (Real.rpow_nonneg (by positivity) _)
      _ = averageConstant * ((recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^
          (1 / 2 : ℝ) * (exchangedLevel L i) ^ (1 + 4 * d)) * P := by ring
      _ = averageConstant * (L ^ (1 + 4 * d) * (exchangedLevel L i / L) ^ (5 * d)) * P := by
        rw [recursion_ratio_identity hL0 hi0 hP0]
      _ ≤ averageConstant * (L ^ (1 + 4 * d) *
          (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) * P := by
        gcongr
        exact exchangedLevel_ratio_power hL0 i
      _ = _ := by ring
  have hF : 0 ≤ 1 + Real.log (2 * recursionWeight L P) := by
    have := Real.log_nonneg (show 1 ≤ 2 * recursionWeight L P by linarith)
    linarith
  have hrecursive : exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
      exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 ≤
        (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
    calc
      _ ≤ exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
          ((averageConstant * L ^ (1 + 4 * d) * P) *
            (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hC.le hF)
      _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          ((averageConstant * L ^ (1 + 4 * d) * P) *
            (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (recursion_logarithmic_bound hL1 hP) hC.le)
        positivity
      _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ)))) *
            (averageConstant * L ^ (1 + 4 * d) * P) := by ring
      _ ≤ (1 / 2 : ℝ) * (averageConstant * L ^ (1 + 4 * d) * P) :=
        mul_le_mul_of_nonneg_right (recursion_contraction hL) (by positivity)
      _ = _ := by ring
  have honce := interval_once_exchange hL1 hP hY1
  rw [recursion_center_identity hL0 hP0] at honce
  calc
    _ ≤ exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        (((L + P + L ^ (1 - 2 * d)) * P) +
          exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0) := honce
    _ = exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        ((L + P + L ^ (1 - 2 * d)) * P) +
        exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
          exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 := by ring
    _ ≤ (averageConstant / 2) * L ^ (1 + 4 * d) * P +
        (averageConstant / 2) * L ^ (1 + 4 * d) * P := add_le_add (recursion_additive_payment hL1 hP hPL) hrecursive
    _ = _ := by ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.RecursionSolve
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 1200000 in
theorem interval_preliminary_bound_of_initial
    (hinitial : ∀ {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y),
      intervalSup L Y P (zero_lt_one.trans_le hY) ≤
        initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y))
    {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    intervalSup L (recursionWeight L P) P
        (recursionWeight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 4 * d) * P := by
  have aux : ∀ n : ℕ, ∀ (L P : ℝ), ⌈L⌉₊ = n → ∀ (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (recursionWeight L P) P
          (recursionWeight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
        averageConstant * L ^ (1 + 4 * d) * P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L P hn hL hP hPL
      have hL0 := zero_lt_one.trans_le hL
      have hP0 := zero_lt_one.trans_le hP
      have hY0 := recursionWeight_pos hL0 hP0
      have hY1 := recursionWeight_ge_one hL hP0 hPL
      have hhalf : (averageConstant / 2) * L ^ (1 + 4 * d) * P ≤
          averageConstant * L ^ (1 + 4 * d) * P := by
        gcongr
        have := averageConstant_pos
        linarith
      by_cases hsmall : L ≤ recursionThreshold
      · exact (hinitial hL hP hY1).trans
          ((initial_small_scale_payment hL hP hPL hY0.le
            (recursionWeight_le_square hL hP) hsmall).trans hhalf)
      have hlarge := le_of_not_ge hsmall
      by_cases hhigh : L ^ (1 - 2 * d) ≤ P
      · exact (hinitial hL hP hY1).trans
          ((initial_high_frequency_payment hL hP hPL hY0.le
            (recursionWeight_le_level_of_high hL0 hP0 hhigh)).trans hhalf)
      have hlow : P ≤ L ^ (1 - 2 * d) := (lt_of_not_ge hhigh).le
      apply recursion_exchange_step hlarge hP hPL hlow
      intro i
      have hi := exchangedLevel_ge_frequency hL0 hP hlow i
      have hL2 : 2 ≤ L := recursionThreshold_ge_two.trans hlarge
      have hdec : ⌈exchangedLevel L i⌉₊ < n := by
        rw [← hn]
        exact ceil_rank_decreases hL2 (by linarith) (recursion_level_shrinks hlarge i)
      exact ih _ hdec _ _ rfl hi.1 hP hi.2
  exact aux ⌈L⌉₊ L P rfl hL hP hPL

set_option maxHeartbeats 1200000 in
theorem interval_average_bound_of_initial
    (hinitial : ∀ {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y),
      intervalSup L Y P (zero_lt_one.trans_le hY) ≤
        initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y))
    {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    intervalSup L (L ^ (2 : ℕ) / P) P (by positivity) ≤
      averageConstant * L ^ (1 + 5 * d) * P := by
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := recursionWeight_pos hL0 hP0
  have hYle : recursionWeight L P ≤ L ^ (2 : ℕ) / P := by
    apply div_le_div_of_nonneg_right _ hP0.le
    have hp := Real.rpow_le_rpow_of_exponent_le hL (show 2 - 2 * d ≤ (2 : ℝ) by
      have := d_pos
      linarith)
    simpa only [Real.rpow_two] using hp
  have hratio : (L ^ (2 : ℕ) / P) / recursionWeight L P = L ^ (2 * d) := by
    have hpow : L ^ (2 : ℕ) = L ^ (2 - 2 * d) * L ^ (2 * d) := by
      calc
        _ = L ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = L ^ ((2 - 2 * d) + 2 * d) := by congr 1; ring
        _ = _ := Real.rpow_add hL0 _ _
    unfold recursionWeight
    rw [hpow]
    field_simp
  have hsqrt : ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) = L ^ d := by
    rw [hratio, ← Real.rpow_mul hL0.le, show (2 * d) * (1 / 2 : ℝ) = d by ring]
  calc
    _ ≤ ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) *
        intervalSup L (recursionWeight L P) P hY0 :=
      intervalSup_scale_of_le L hP0 hY0 hYle
    _ ≤ ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) *
        (averageConstant * L ^ (1 + 4 * d) * P) :=
      mul_le_mul_of_nonneg_left (interval_preliminary_bound_of_initial hinitial hL hP hPL)
        (Real.rpow_nonneg (by positivity) _)
    _ = averageConstant * (L ^ d * L ^ (1 + 4 * d)) * P := by rw [hsqrt]; ring
    _ = averageConstant * L ^ (d + (1 + 4 * d)) * P := by rw [← Real.rpow_add hL0]
    _ = _ := by congr 2; ring

end

end Erdos287.ClassicalDI.IntervalMean
end

-- Adapted from Erdos287.ClassicalDI.IntervalMean.Final
section
namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

set_option maxHeartbeats 2600000 in
theorem interval_average_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    intervalSup L (L ^ 2 / P) P
      (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 5 * d) * P := by
  exact interval_average_bound_of_initial
    (fun hL hP hY => interval_initial_bound hL hP hY) hL hP hPL

end

end Erdos287.ClassicalDI.IntervalMean
end
