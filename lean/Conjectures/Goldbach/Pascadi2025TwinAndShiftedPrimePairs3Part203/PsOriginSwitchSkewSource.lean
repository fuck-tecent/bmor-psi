import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound01
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSwitchMellin
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean03

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors and yiffyi, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchSkewSource
-- Revision 2c186563df257c6465cdc194c067fee8eccb94c5. Module relocated to this proof.
-- Fixed-residue adaptation of SkewSource.
/- Two independently weighted columns of the mixed spectral pairing.
Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. The second column now uses a free height. -/

/- Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. Independently prescribed second spectral height. -/

/- Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. Independently prescribed second spectral height. -/

/- Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. Independently prescribed second spectral height. -/

/- Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. Independently prescribed second spectral height. -/

/- Adapted from the classical DI argument of the Erdos287 contributors,
github.com/Galuisss/erdos-287-lean at 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
Apache-2.0, see LICENSE. Independently prescribed second spectral height. -/

section PartGain

 

open MeasureTheory Set
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.BesselTransform Erdos287.SpectralResolution Erdos287.SpectralProbe
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open scoped ComplexConjugate

namespace DistributionSwitch

noncomputable section

theorem height_balance {A B Y G r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hY : 0 < Y) (hG : 1 ≤ G) (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (h : Y ^ 2 ≤ G ^ 4 * (A * B)) : Y ^ (2 * r) ≤ G * A ^ r * B ^ r := by
  have hq : max 1 (Y ^ 2 / (A * B)) ≤ G ^ 4 :=
    max_le (one_le_pow₀ hG) ((div_le_iff₀ (mul_pos hA hB)).mpr h)
  have h' : (max 1 (Y ^ 2 / (A * B))) ^ (1/4:ℝ) ≤ G := by
    refine (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) hq
      (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hG)]
    norm_num
  exact (SpectralProbe.exceptional_growth_balance hY hA hB hr hr').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h'
      (Real.rpow_nonneg hA.le _)) (Real.rpow_nonneg hB.le _))

set_option maxHeartbeats 1200000 in
theorem two_weight_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →L[ℂ] H)
    {A B G Y C : ℝ} (hA : 0 < A) (hB : 0 < B) (hY : 0 < Y) (hG : 1 ≤ G)
    (hscale : Y ^ 2 ≤ G ^ 4 * (A * B)) (hC : 0 ≤ C)
    (f : C(spectrum ℝ M, ℂ)) (r : spectrum ℝ M) (hr : (3 / 16 : ℝ) ≤ r.val)
    (hreg : 1 / 4 ≤ r.val → ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖f r‖ ≤ (C * G) * growthRootWeight M A hA r * growthRootWeight M B hB r := by
  by_cases hregular : 1 / 4 ≤ r.val
  · have hs (Z : ℝ) (hz : 0 < Z) :
        growthRootWeight M Z hz r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    rw [hs A hA, hs B hB, mul_assoc, Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
    exact (hreg hregular).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC hG) (decayingRegularSurfaceWeight_nonneg _))
  · have hrE : r.val ∈ IntervalMean.exceptionalBand := ⟨hr, lt_of_not_ge hregular⟩
    have hpar := IntervalMean.exceptionalBand_parameter hrE
    have hh := (hexc hrE).trans (mul_le_mul_of_nonneg_left
      (height_balance hA hB hY hG hpar.1 hpar.2 hscale) hC)
    have hd : decayingRegularSurfaceWeight r.val = 1 := by
      simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
        Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith [hrE.2]),
        mul_zero, Real.cosh_zero, add_zero, one_pow, div_one]
    simp only [growthRootWeight, ContinuousMap.coe_mk, hd, Real.sqrt_one, mul_one]
    convert hh using 1
    ring

end

end DistributionSwitch

end PartGain

section PartPair

 

open Erdos287
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open BesselTransform SpectralResolution SpectralProbe DIBilinear DIAverage
open ClassicalDI ClassicalDI.CorrectedBound
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

set_option maxHeartbeats 1200000 in
theorem weighted_spectral_pairing {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    {L R G : ℝ} (hL : 0 < L) (hR : 0 < R) (hG : 1 ≤ G)
    (hscale : Y ^ 2 ≤ G ^ 4 * (L ^ 2 / P * R))
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        r.val ∈ Icc (3 / 16) U)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0),
        r.val ∈ Icc (3 / 16) U)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ r : spectrum ℝ (bandLaplacian hN U), 1 / 4 ≤ r.val →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ x (complexContinuousCalculus (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) f y)‖ ^ 2 ≤
      (C * G) ^ 2 *
        (Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
          IntervalMean.surfaceMass hN (L ^ 2 / P) I (fun n => conj (a n)) hn0) *
        (Real.exp 301000 * (1 + Q / N) * (∑ n ∈ J, ‖b n‖ ^ 2) +
        IntervalMean.surfaceMass hN R J (fun n => conj (b n)) hm0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  change scalarMeasure M hM x =
    scalarMeasure M hM (bandCoefficientVector hN U I a hn0) at hmu
  change scalarMeasure M hM y =
    scalarMeasure M hM (bandCoefficientVector hN U J b hm0) at hnu
  let Z := L ^ 2 / P
  have hZ : 0 < Z := div_pos (sq_pos_of_pos hL) hP
  let s := growthRootWeight M Z hZ
  let t := growthRootWeight M R hR
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc (3 / 16 : ℝ) U := by
    rw [hnu]
    exact hsupportJ
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    exact two_weight_bound M hZ hR hY hG hscale hC f r hr.1
      (hreg r) (hexc r)
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (growthRootWeight_pos M Z hZ) x y hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := by
    rw [hmu]
    exact growthRootWeight_column_mass hN U hU Z hZ I a hP hn0 hnP hsupportI
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      Real.exp 301000 * (1 + Q / N) * (∑ n ∈ J, ‖b n‖ ^ 2) +
        IntervalMean.surfaceMass hN R J (fun n => conj (b n)) hm0 := by
    rw [hnu]
    exact growthRootWeight_column_mass hN U hU R hR J b hQ hm0 hmQ hsupportJ
  have hmass : 0 ≤ Real.exp 301000 * (1 + P / N) * (∑ n ∈ I, ‖a n‖ ^ 2) +
      IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN hZ.le I _ hn0)
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) hmass
  apply hcs.trans
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (C * G)) using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem mixed_weighted_pairing {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L R G : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L)
    (hR : 0 < R) (hG : 1 ≤ G)
    (hscale : Y ^ 2 ≤ G ^ 4 * (L ^ 2 / P * R)) (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T I (fun n => conj (a n)) hn0),
          r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
        (bandCoefficientVector (Nat.mul_pos hu hv) T J b hm0),
          r.val ∈ Icc (3 / 16) T)
    (same : Bool) :
    ‖mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        G) *
      Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) *
        (∑ n ∈ I, ‖a n‖ ^ 2) +
          IntervalMean.surfaceMass (Nat.mul_pos hu hv) (L ^ 2 / P) I a hn0) *
      Real.sqrt (Real.exp 301000 * (1 + Q / (u * v : ℕ)) *
        (∑ n ∈ J, ‖b n‖ ^ 2) +
        IntervalMean.surfaceMass (Nat.mul_pos hu hv) R J (fun n => conj (b n)) hm0) := by
  let hN := Nat.mul_pos hu hv
  let f := bandProfile hN T g hY same
  have hbase := diRegularBudget_nonneg g hY
  have hc : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) :=
    mul_nonneg (by norm_num) hbase
  have hreg (r : spectrum ℝ (bandLaplacian hN T)) (hr : 1 / 4 ≤ r.val) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          decayingRegularSurfaceWeight r.val := by
    cases same
    · exact (oppositeRegularProfile_upper hN T g hY r hr).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_regular hN T g hY r hr]
      exact (sameSignRegularProfile_upper hN T g hY r).trans
        (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
          (decayingRegularSurfaceWeight_nonneg _))
  have hexc (r : spectrum ℝ (bandLaplacian hN T))
      (hr : r.val ∈ IntervalMean.exceptionalBand) :
      ‖f r‖ ≤
        (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)) *
          Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
    have hr' : r.val ∈ Selberg.exceptionalSpectralBand := ⟨hr.1, hr.2.le⟩
    cases same
    · exact CorrectedBound.oppositeRegularProfile_exceptional_upper hN T g hY r hr'
    · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
      rw [completeSameSignProfile_exceptional hN T g hY r hr.2.le]
      exact sameSignExceptionalProfile_upper hN T g hY r hr'
  have hh := weighted_spectral_pairing hN T hT I J (fun n => conj (a n)) b
    hP hQ (zero_lt_one.trans_le hY) hL hR hG hscale hn0 hm0 hnP hmQ
    hsupportI hsupportJ
    (CuspTransport.unitary w hu
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0))
    (bandCoefficientVector hN T J b hm0)
    (band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T) _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0)) rfl
    f hc hreg hexc
  simp only [Complex.norm_conj, Complex.conj_conj] at hh
  have hA : 0 ≤ Real.exp 301000 * (1 + P / (u * v : ℕ)) *
      (∑ n ∈ I, ‖a n‖ ^ 2) +
        IntervalMean.surfaceMass hN (L ^ 2 / P) I a hn0 := add_nonneg (by positivity)
      (IntervalMean.surfaceMass_nonneg hN (by positivity) I a hn0)
  have hB : 0 ≤ Real.exp 301000 * (1 + Q / (u * v : ℕ)) *
      (∑ n ∈ J, ‖b n‖ ^ 2) +
        IntervalMean.surfaceMass (Nat.mul_pos hu hv) R J (fun n => conj (b n)) hm0 :=
    by exact add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg _ hR.le J _ hm0)
  have hK := mul_nonneg hc (zero_le_one.trans hG)
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  simpa only [mixedBandPairing, f] using hh

end

end DistributionSwitch

end PartPair

section PartFamily

 

open Erdos287
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open BesselTransform SpectralResolution SpectralProbe DIBilinear DIAverage
open ClassicalDI ClassicalDI.CorrectedBound
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

def rightEnergy {U V : ℝ} (Q R : ℝ) (J : Finset ℤ)
    (b : coprimeDyadicPairs U V → ℤ → ℂ) (hm0 : ∀ n ∈ J, n ≠ 0)
    (q : coprimeDyadicPairs U V) : ℝ :=
  Real.exp 301000 * (1 + Q / (q.val.val.1 * q.val.val.2 : ℕ)) *
    (∑ n ∈ J, ‖b q n‖ ^ 2) +
  IntervalMean.surfaceMass
    (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) R J
    (fun n => conj (b q n)) hm0

theorem rightEnergy_nonneg {U V Q R : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (J : Finset ℤ) (b : coprimeDyadicPairs U V → ℤ → ℂ) (hm0 : ∀ n ∈ J, n ≠ 0)
    (q : coprimeDyadicPairs U V) : 0 ≤ rightEnergy Q R J b hm0 q :=
  by exact add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg _ hR J _ hm0)

set_option maxHeartbeats 1200000 in
theorem family_weighted_of_support {U V P Q R G D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hR : 0 < R) (hG : 1 ≤ G)
    (hscale : Y ^ 2 ≤ G ^ 4 * ((U * V) ^ 2 / P * R))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T)
    (hsupportI : ∀ q : coprimeDyadicPairs U V,
      ∀ᵐ r ∂scalarMeasure
        (bandLaplacian (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandLaplacian_isSelfAdjoint
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandCoefficientVector
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T
          I (fun n => conj (a n)) hn0), r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ q : coprimeDyadicPairs U V,
      ∀ᵐ r ∂scalarMeasure
        (bandLaplacian (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandLaplacian_isSelfAdjoint
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T)
        (bandCoefficientVector
          (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0),
          r.val ∈ Icc (3 / 16) T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
        G) *
      Real.sqrt (2 * D ^ 2 * U *
        ∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a hn0 q) *
      Real.sqrt (∑ q : coprimeDyadicPairs U V, rightEnergy Q R J b hm0 q) := by
  let A := firstFamilyEnergy (U := U) (V := V) P ((U * V) ^ 2 / P) I a hn0
  let B := rightEnergy Q R J b hm0
  let weights := fun q : coprimeDyadicPairs U V => D * Real.sqrt (q.val.val.1 : ℝ)
  let K := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
    G
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hA : ∀ q, 0 ≤ A q := by
    intro q
    exact add_nonneg (by positivity)
      (IntervalMean.surfaceMass_nonneg _ (by positivity) I a hn0)
  have hB : ∀ q, 0 ≤ B q := rightEnergy_nonneg hQ.le hR.le J b hm0
  have hK : 0 ≤ K := mul_nonneg (by positivity) (zero_le_one.trans hG)
  have hpoint (q : coprimeDyadicPairs U V) :
      ‖CorrectedBound.mixedBandPairing (coprimeNormalizer q)
        (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
        I J a (b q) hn0 hm0 same‖ ≤ K * Real.sqrt (A q) * Real.sqrt (B q) := by
    have hh := mixed_weighted_pairing (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T hT I J a (b q)
      hP hQ (mul_pos hU hV) hR hG hscale (g q) hY hn0 hm0 hnP hmQ
      (hsupportI q) (hsupportJ q) same
    apply hh.trans
    have hderiv := mul_le_mul_of_nonneg_left (hg q)
      (show 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y))) by positivity)
    have hderiv' : 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) *
        derivativeBudget (g q)) ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) := by
      convert hderiv using 1 <;> ring
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hderiv' (zero_le_one.trans hG))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hh := norm_weighted_sum_le weights A B
    (fun q => CorrectedBound.mixedBandPairing (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
      I J a (b q) hn0 hm0 same)
    hK (fun q => by dsimp [weights]; positivity) hA hB hpoint
  have hfirst : (∑ q : coprimeDyadicPairs U V, weights q ^ 2 * A q) ≤
      2 * D ^ 2 * U * ∑ q : coprimeDyadicPairs U V, A q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hu := (dyadicPairWindow_bounds hU.le hV.le q.val).1.2
    have hp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (hA q)
    dsimp only [weights]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    convert hp using 1; ring
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK) (Real.sqrt_nonneg _))

set_option maxHeartbeats 1200000 in
theorem family_weighted {U V P Q R G D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hR : 0 < R) (hG : 1 ≤ G)
    (hscale : Y ^ 2 ≤ G ^ 4 * ((U * V) ^ 2 / P * R))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
        G) *
      Real.sqrt (2 * D ^ 2 * U *
        ∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a hn0 q) *
      Real.sqrt (∑ q : coprimeDyadicPairs U V, rightEnergy Q R J b hm0 q) :=
  family_weighted_of_support hU hV hP hQ hD hd I J a b hn0 hm0 g hY hg hR hG hscale hnP hmQ
    same T hT
    (fun q => Selberg.bandCoefficientVector_selberg_support
      (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q))
      T I (fun n => conj (a n)) hn0)
    (fun q => Selberg.bandCoefficientVector_selberg_support
      (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0)

end

end DistributionSwitch

end PartFamily

section PartRight

open Erdos287 MeasureTheory
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open scoped ComplexConjugate

namespace DistributionSwitch

noncomputable section

def rightMass {U V : ℝ} (Q R : ℝ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (q : coprimeDyadicPairs U V) : ℝ :=
  IntervalMean.surfaceMass
    (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) R
    (natCarrier (frequencyWindow Q)) (fun n => conj (natCoefficient (b q) n))
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))

def WeightedColumn {U V : ℝ} (Q R E : ℝ) (b : coprimeDyadicPairs U V → ℕ → ℂ) : Prop :=
  ∀ (C P Y : ℝ) (ξ : ℂ),
    (∑ q : coprimeDyadicPairs U V, rightMass Q R (typeISecondCBColumn C P Q Y b ξ) q) ≤
      (MellinBudget.distributionTwistCost ξ)^2 * E

def WeightedBlock (U V Q R E : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) : Prop :=
  WeightedColumn (U := U) (V := V) Q R E (sharedShortJointSignedCoefficient negative B)

theorem one_le_twist (ξ : ℂ) : 1 ≤ MellinBudget.distributionTwistCost ξ :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))

set_option maxHeartbeats 1400000 in
theorem rightEnergy_twist {U V Q R E : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hQ : 0 < Q) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hb : columnEnergy Q b ≤ E) (hw : WeightedColumn Q R E b)
    (C P Y : ℝ) (ξ : ℂ) :
    (∑ q : coprimeDyadicPairs U V,
      rightEnergy Q R (natCarrier (frequencyWindow Q))
        (fun q => natCoefficient (typeISecondCBColumn C P Q Y b ξ q))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) q) ≤
      (MellinBudget.distributionTwistCost ξ)^2 *
        ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E) := by
  have he := (columnEnergy_nonneg Q b).trans hb
  let K := Real.exp 301000 * (1 + Q / (U * V))
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have ha : (∑ q : coprimeDyadicPairs U V,
      Real.exp 301000 * (1 + Q / (q.val.val.1 * q.val.val.2 : ℕ)) *
        (∑ n ∈ frequencyWindow Q, ‖b q n‖ ^ 2)) ≤ K * E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hk)
    unfold columnEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hd := dyadicPairWindow_bounds hU.le hV.le q.val
    have hl : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hd.1.1 hd.2.1 hV.le (hU.trans_le hd.1.1).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_left hQ.le (mul_pos hU hV) hl)) (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [rightEnergy, Finset.sum_add_distrib, natCoefficient_energy, typeISecondCBColumn_norm]
  refine (add_le_add ha (hw C P Y ξ)).trans ?_
  have ht : 1 ≤ MellinBudget.distributionTwistCost ξ ^ 2 := one_le_pow₀ (one_le_twist ξ)
  calc
    _ ≤ MellinBudget.distributionTwistCost ξ ^ 2 * (K * E) + MellinBudget.distributionTwistCost ξ ^ 2 * E :=
      by exact add_le_add (le_mul_of_one_le_left (mul_nonneg hk he) ht) le_rfl
    _ ≤ _ := by
      rw [← mul_add, ← add_one_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ he
      unfold K
      linarith [div_pos hQ (mul_pos hU hV)]

end

end DistributionSwitch

end PartRight

section PartGeometry

 

open Erdos287
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open BesselTransform SpectralResolution SpectralProbe DIBilinear DIAverage
open ClassicalDI ClassicalDI.CorrectedBound
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

set_option maxHeartbeats 1200000 in
theorem weighted_budget {U V P Q Cgeo D Y d R W E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R)) (hW : 1 ≤ W)
    (_hE : 0 ≤ E) (hmass : (∑ q : coprimeDyadicPairs U V, rightEnergy Q R J b hm0 q) ≤
      W ^ 2 * ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      spectralFamilyBudget U V Q Cgeo D Y (W * d)
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a hn0 q) E := by
  let K := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
        classicalGain (U * V) V Cgeo
  have hk : 0 ≤ K := by
    have hlog : 0 ≤ 1 + Real.log (2 * Y) :=
      by exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
    exact mul_nonneg (by positivity) (classicalGain_nonneg _ _ _)
  have hs := family_weighted hU hV hP hQ hD hd I J a b hn0 hm0 g hY hg hR
    (le_max_left _ _) hscale hnP hmQ same T hT
  refine hs.trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass)
    (mul_nonneg hk (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_le_one.trans hW)]
  unfold spectralFamilyBudget K
  ring

set_option maxHeartbeats 1200000 in
theorem sameSign_coprime_weighted_geometry {U V P Q Cgeo D Y d R W E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R)) (hW : 1 ≤ W)
    (hE : 0 ≤ E) (hmass : (∑ q : coprimeDyadicPairs U V, rightEnergy Q R (natCarrier J)
        (fun q => natCoefficient (b q)) (natCarrier_nonzero J hn) q) ≤
      W ^ 2 * ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E))
    (hcol : (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) ≤ E)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P) :
    ‖sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn
      g (zero_lt_one.trans_le hY)‖ ≤
      1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt E +
      spectralFamilyBudget U V Q Cgeo D Y (W * d)
        (∑ q : coprimeDyadicPairs U V,
          firstFamilyEnergy P ((U * V) ^ 2 / P) (natCarrier I) (natCoefficient a)
            (natCarrier_nonzero I hm) q)
        E := by
  have hholo := sameSignHolomorphicFamily_bound hU hV hP hQ hD hd
    (coprimeDyadicPairs U V) coprimeNormalizer I J a b hm hn g hg hmP hnQ hA
  apply le_of_tendsto (sameSign_coprime_trace hU hV I J a b hm hn g hY).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 / 4 : ℝ) ≤ j := by
    have hh : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hs := weighted_budget (zero_lt_one.trans hU) hV hP hQ hD hd
    (natCarrier I) (natCarrier J) (natCoefficient a) (fun q => natCoefficient (b q))
    (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY hg hR hscale hW hE hmass
    (natCarrier_length I hmP) (natCarrier_length J hnQ) true (j : ℝ) hjR
  have hh := hholo.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcol) (by positivity))
  exact (norm_sub_le _ _).trans (add_le_add hh hs)

set_option maxHeartbeats 1200000 in
theorem opposite_coprime_weighted_geometry {U V P Q Cgeo D Y d R W E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R)) (hW : 1 ≤ W)
    (hE : 0 ≤ E) (hmass : (∑ q : coprimeDyadicPairs U V, rightEnergy Q R J b (fun n hnJ => ne_of_gt (hn n hnJ)) q) ≤
      W ^ 2 * ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) :
    ‖∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q‖ ≤
      spectralFamilyBudget U V Q Cgeo D Y (W * d)
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        E := by
  apply le_of_tendsto (opposite_coprime_trace hU hV I J a b hm hn g hY).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact weighted_budget (zero_lt_one.trans hU) hV hP hQ hD hd I J a b
    (fun m hmI => ne_of_lt (hm m hmI)) (fun n hnJ => ne_of_gt (hn n hnJ))
    g hY hg hR hscale hW hE hmass hnP hmQ false (j : ℝ) (by linarith)

set_option maxHeartbeats 1200000 in
theorem opposite_coprime_raw_weighted_geometry {U V P Q Cgeo D Y d R W E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R)) (hW : 1 ≤ W)
    (hE : 0 ≤ E) (hmass : (∑ q : coprimeDyadicPairs U V, rightEnergy Q R J b (fun n hnJ => ne_of_gt (hn n hnJ)) q) ≤
      W ^ 2 * ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) :
    ‖∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q‖ ≤
      2 * spectralFamilyBudget U V Q Cgeo D Y (W * d)
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        E := by
  let z : ℂ := ∑ q : coprimeDyadicPairs U V,
    ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q
  have hr : (∑ q : coprimeDyadicPairs U V,
      ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
          g (zero_lt_one.trans_le hY) q) = (Real.pi / 2 : ℝ) • z := by
    unfold subfamilyOppositeRawGeometry z subfamilyOppositeGeometry
    simp_rw [mixedOppositeRawGeometry_eq]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Complex.real_smul]
    ring
  rw [hr, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : Real.pi / 2 ≤ 2)
    (norm_nonneg z)).trans (mul_le_mul_of_nonneg_left
      (opposite_coprime_weighted_geometry hU hV hP hQ hD hd I J a b hm hn g hY hg
        hR hscale hW hE hmass hnP hmQ) (by norm_num))

end

end DistributionSwitch

end PartGeometry

section PartPointwise

 

open Erdos287
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open BesselTransform SpectralResolution SpectralProbe DIBilinear DIAverage
open ClassicalDI ClassicalDI.CorrectedBound
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

open Finset PairPrimeMoment DIMellin

set_option maxHeartbeats 1200000 in
theorem sameSign_twisted_pointwise {U V Cgeo D C P Q P₀ Y F R E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R))
    (hB : columnEnergy Q B ≤ E) (hW : WeightedColumn Q R E B) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        sourceGeometryBudget U V P Q Cgeo D Y F E (by positivity) := by
  have ht := one_le_twist ξ
  have hdT := zero_le_one.trans ht
  have hE := (columnEnergy_nonneg Q B).trans hB
  have heq := rightEnergy_twist (zero_lt_one.trans hU) hV hQ B hB hW C P Y ξ
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hc : (∑ n ∈ frequencyWindow P, ‖typeISecondCHColumn P ξ n‖ ^ 2) ≤ 2 * P := by
    simpa only [typeISecondCHColumn_norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
      using frequencyWindow_card hP.le
  have hb := sameSign_coprime_weighted_geometry hU hV hP hQ hD hd
    (frequencyWindow P) (frequencyWindow Q) (typeISecondCHColumn P ξ)
    (typeISecondCBColumn C P Q Y B ξ) (fun _ hn => frequencyWindow_pos hn)
    (fun _ hn => frequencyWindow_pos hn)
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hR hscale ht hE heq
    (by simpa only [typeISecondCBColumn_norm, columnEnergy] using hB)
    (fun _ hn => (frequencyWindow_bounds hP.le hn).2)
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2) hc
  have he := source_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := E) (zero_lt_one.trans hU).le hY1 (mul_nonneg hdT hd)
    (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
  have hholo :
      1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt E ≤
      (MellinBudget.abelCost ξ * MellinBudget.distributionTwistCost ξ * d) * holomorphicSourceBudget U V P Q D E := by
    have hh := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (one_le_abelCost ξ) ht)
      (show 0 ≤ d * holomorphicSourceBudget U V P Q D E by
        unfold holomorphicSourceBudget; positivity)
    convert hh using 1 <;> unfold holomorphicSourceBudget <;> ring
  have hgeom : ‖typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * MellinBudget.distributionTwistCost ξ * d) *
        sourceGeometryBudget U V P Q Cgeo D Y F E hZ := by
    apply hb.trans
    convert add_le_add hholo hs using 1
    dsimp only [sourceGeometryBudget]
    ring
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.distributionSourceTest_abel_twist_fixed_budget hP hP₀ hY negative ξ)
    (sourceGeometryBudget_nonneg (zero_lt_one.trans hU) hV hP hQ hD hY1 hF
      hE hZ))

set_option maxHeartbeats 1200000 in
theorem opposite_twisted_pointwise {U V Cgeo D C P Q P₀ Y F R E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R))
    (hB : columnEnergy Q B ≤ E) (hW : WeightedColumn Q R E B) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        (2 * sourceGeometryBudget U V P Q Cgeo D Y F E (by positivity)) := by
  have ht := one_le_twist ξ
  have hdT := zero_le_one.trans ht
  have hE := (columnEnergy_nonneg Q B).trans hB
  have heq := rightEnergy_twist (zero_lt_one.trans hU) hV hQ B hB hW C P Y ξ
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hb := opposite_coprime_raw_weighted_geometry hU hV hP hQ hD hd
    (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q))
    (typeISecondCHColumnInt P ξ)
    (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
    (fun _ hn => negativeFrequencyWindow_neg hn)
    (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hR hscale ht hE heq (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
    (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
  have he := source_negative_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := E) (zero_lt_one.trans hU).le hY1 (mul_nonneg hdT hd)
    (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
  have hholo : 0 ≤ holomorphicSourceBudget U V P Q D E := by
    unfold holomorphicSourceBudget
    positivity
  have hgeom : ‖typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * MellinBudget.distributionTwistCost ξ * d) *
        (2 * sourceGeometryBudget U V P Q Cgeo D Y F E hZ) := by
    apply hb.trans
    apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans
    dsimp only [sourceGeometryBudget]
    have hh := mul_nonneg (mul_nonneg (mul_nonneg (MellinBudget.abelCost_nonneg ξ) hdT) hd) hholo
    linarith only [hh]
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.distributionSourceTest_abel_twist_fixed_budget hP hP₀ hY negative ξ)
    (mul_nonneg (by norm_num) (sourceGeometryBudget_nonneg
      (zero_lt_one.trans hU) hV hP hQ hD hY1 hF hE hZ)))

set_option maxHeartbeats 1200000 in
theorem sameSign_twisted_integral {U V Cgeo D C P Q P₀ Y F R E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R))
    (hB : columnEnergy Q B ≤ E) (hW : WeightedColumn Q R E B) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget U V P Q Cgeo D Y F E (by positivity) := by
  have hp := sameSign_twisted_pointwise (C := C) hU hV hD hP hQ hP₀ hY negative B hR hscale hB hW hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      sourceGeometryBudget U V P Q Cgeo D Y F E (by positivity))
    (typeISecondCSameSignIntegrand_continuous hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1; ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

set_option maxHeartbeats 1200000 in
theorem opposite_twisted_integral {U V Cgeo D C P Q P₀ Y F R E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hR : 0 < R) (hscale : Y ^ 2 ≤ classicalGain (U * V) V Cgeo ^ 4 *
      ((U * V) ^ 2 / P * R))
    (hB : columnEnergy Q B ≤ E) (hW : WeightedColumn Q R E B) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        2 * Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget U V P Q Cgeo D Y F E (by positivity) := by
  have hp := opposite_twisted_pointwise (C := C) hU hV hD hP hQ hP₀ hY negative B hR hscale hB hW hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      (2 * sourceGeometryBudget U V P Q Cgeo D Y F E (by positivity)))
    (typeISecondCOppositeIntegrand_continuous hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1; ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

end

end DistributionSwitch

end PartPointwise

section PartSwitch

 

open Erdos287
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open BesselTransform SpectralResolution SpectralProbe DIBilinear DIAverage
open ClassicalDI ClassicalDI.CorrectedBound
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

open Finset PairPrimeMoment DIMellin

theorem skew_balance {U V P Q Y R C Z : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R) :
    Y ^ 2 ≤ classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 4 *
      ((U * V) ^ 2 / P * R) := by
  let A := (Z / (2 * Real.pi))^2 * V / (U * V)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs : A ≤ classicalGain (U * V) V (Z / (2 * Real.pi)) ^ 4 := by
    have ht : (A ^ (1/4:ℝ)) ^ (4:ℕ) = A := by
      rw [← Real.rpow_mul_natCast hA]
      norm_num
    exact ht.ge.trans (pow_le_pow_left₀ (Real.rpow_nonneg hA _)
      (le_max_right _ _) 4)
  calc
    _ = (C^2 * (U * V)) * (V / ((2 * Real.pi)^2 * (P * Q))) := by
      rw [hscale, div_pow, mul_pow, mul_pow, Real.sq_sqrt hU.le, mul_pow, Real.sq_sqrt (mul_pos hP hQ).le]
      ring
    _ ≤ (Z^2 * Q * R) * (V / ((2 * Real.pi)^2 * (P * Q))) :=
      mul_le_mul_of_nonneg_right hZ (by positivity)
    _ = A * ((U * V)^2 / P * R) := by
      unfold A
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

set_option maxHeartbeats 1200000 in
theorem sameSign_twisted_full {U V D C P Q Y F R Z E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : columnEnergy Q B ≤ E) (hW : WeightedColumn Q R E B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCSameSignFullSource D C P Q negative B‖ ≤
      Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity) := by
  rw [typeISecondCSameSignFullSource_eq_integral hU hV hD hC hP hQ hY hscale]
  apply (sameSign_twisted_integral hU hV hD.le hP hQ (by positivity) hY
    negative B hR (skew_balance (zero_lt_one.trans hU) hV hP hQ hR hscale hZ) hB hW hF hdiv).2

set_option maxHeartbeats 1200000 in
theorem opposite_twisted_full {U V D C P Q Y F R Z E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : columnEnergy Q B ≤ E) (hW : WeightedColumn Q R E B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCOppositeFullSource D C P Q negative B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity) := by
  rw [typeISecondCOppositeFullSource_eq_raw hU hV hC hP hQ hY hscale,
    typeISecondCOppositeRawSource_eq_integral hU hV hD hC hP hQ hY hscale]
  apply (opposite_twisted_integral hU hV hD.le hP hQ (by positivity) hY
    negative B hR (skew_balance (zero_lt_one.trans hU) hV hP hQ hR hscale hZ) hB hW hF hdiv).2

set_option maxHeartbeats 1200000 in
theorem fullSwitch_twisted_bound {U V D C P Q Y F R Z E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative opposite : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : columnEnergy Q B ≤ E) (hW : WeightedColumn Q R E B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCFullSwitch D C P Q negative opposite B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity) := by
  unfold typeISecondCFullSwitch
  split_ifs
  · exact opposite_twisted_full hU hV hD hC hP hQ hY hscale negative B hF hR hZ hB hW hdiv
  · have hh := sameSign_twisted_full hU hV hD hC hP hQ hY hscale negative B hF hR hZ hB hW hdiv
    have hp : 0 ≤ Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (fixedSourceCost_nonneg _ _ _))
        (sourceGeometryBudget_nonneg (zero_lt_one.trans hU) hV hP hQ hD.le
          (typeISecondCSource_window_one hY) hF ((columnEnergy_nonneg Q B).trans hB) (by positivity))
    linarith

set_option maxHeartbeats 1200000 in
theorem physical_weighted_bound {U V D C P Q Y F R Z E : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (Z / (2 * Real.pi)) D Y F E (by positivity) := by
  rw [sharedShort_joint_signed_dictionary]
  exact fullSwitch_twisted_bound hU hV hD hC hP hQ hY hscale negativeH
    (Bool.xor negativeH negativeW) _ hF hR hZ
    ((jointSignedCoefficient_energy_le U V Q negativeW B).trans hB) hW hdiv

end

end DistributionSwitch

end PartSwitch

section PartColumn

open MeasureTheory Set Filter
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open scoped Topology ComplexConjugate

namespace DistributionSwitch

noncomputable section

set_option maxHeartbeats 1800000 in

 
theorem fixed_mass_le_physical {P Y : ℝ} (hP : 0 < P) (hY : 1 ≤ Y)
    (l : ℕ+) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    surfaceMass l.pos Y I a (fun n hnI => (hn n hnI).ne') ≤
      16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + P / (l : ℕ)) * coefficientMass I a +
        ‖physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) l I
          (fun n => conj (a n)) (fun n => conj (a n)) (fun n hnI => (hn n hnI).ne')‖) := by
  let hn0 : ∀ n ∈ I, n ≠ 0 := fun n hnI => (hn n hnI).ne'
  let g := Tests.logTest Y hY
  let b : ℤ → ℂ := fun n => conj (a n)
  let B := 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
    (1 + P / (l : ℕ)) * coefficientMass I a
  have ht := bandTracePairing_tendsto g hY l I b b hn hn0
  refine ge_of_tendsto ((tendsto_const_nhds (x := B) |>.add ht.norm).const_mul 16) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj' : (1:ℝ) / 4 ≤ j := by linarith
  have hA := coefficientMass_nonneg I a
  have he : ‖Signed.spectralError g hY l j I b b hn0‖ ≤ B := by
    have hD := Tests.logTest_derivativeBudget Y hY
    have hlog : 0 ≤ 1 + Real.log (2*Y) :=
      by exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
    have hl0 : (0 : ℝ) < (l : ℕ) := by exact_mod_cast l.pos
    refine (Ordinary.norm_spectralError_le g hY l j I b b hP hn hnP hA
      (coefficientMass_conj I a) (coefficientMass_conj I a)).trans ?_
    dsimp only [B, g]
    gcongr
  have hv : surfaceMass l.pos Y I a hn0 ≤ 16 *
      ((Signed.spectralError g hY l j I b b hn0).re +
      (bandTracePairing g hY l j I b b hn0).re) := by
    have hc := surfaceMass_le_source_pairing l.pos j hj' Y hY I a hn0
    rw [bandTracePairing_partition _ hY l j hj']
    simp only [b, g, Complex.sub_re, Complex.neg_re, Complex.conj_conj] at hc ⊢
    convert hc using 1; ring
  exact hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((Complex.re_le_norm _).trans he) (Complex.re_le_norm _)) (by norm_num))

end

end DistributionSwitch

end PartColumn
