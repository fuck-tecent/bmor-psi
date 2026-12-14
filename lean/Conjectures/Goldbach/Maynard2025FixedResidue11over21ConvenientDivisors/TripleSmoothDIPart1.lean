import Mathlib
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.Spectral
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.VendorSwitchSkewSource
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorSmooth






















namespace Conjectures.Goldbach.Maynard11over21.TripleSmooth

open Finset MeasureTheory Set Filter
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.SpectralProbe.ExchangeBudget
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment
open Erdos287.DICutoff
open DistributionSwitch
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform ContDiff Classical

noncomputable section





def largePGain (V P C : ℝ) : ℝ :=
  max 1 ((C ^ 2 * V / P ^ 2) ^ (1 / 4 : ℝ))

lemma largePGain_ge_one (V P C : ℝ) : 1 ≤ largePGain V P C :=
  le_max_left _ _

lemma largePGain_nonneg (V P C : ℝ) : 0 ≤ largePGain V P C :=
  zero_le_one.trans (largePGain_ge_one V P C)

lemma largePGain_sq_le {V P C : ℝ} (hV : 0 < V) (hP : 0 < P) (hC : 0 < C) :
    largePGain V P C ^ 2 ≤ 1 + C * Real.sqrt V / P := by
  have h1 : ((C ^ 2 * V / P ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = C * Real.sqrt V / P := by
    have hnn : 0 ≤ C ^ 2 * V / P ^ 2 := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC.le, Real.sqrt_sq hP.le]
  unfold largePGain
  rcases le_total ((C ^ 2 * V / P ^ 2) ^ (1 / 4 : ℝ)) 1 with hle | hge
  · rw [max_eq_left hle, one_pow]
    have : 0 ≤ C * Real.sqrt V / P := by positivity
    linarith only [this]
  · rw [max_eq_right hge, h1]
    linarith only

lemma largePGain_pow4_ge {V P C : ℝ} (hV : 0 < V) (hP : 0 < P) (_hC : 0 ≤ C) :
    C ^ 2 * V / P ^ 2 ≤ largePGain V P C ^ 4 := by
  have hnn : 0 ≤ C ^ 2 * V / P ^ 2 := by positivity
  have h4 : ((C ^ 2 * V / P ^ 2) ^ (1 / 4 : ℝ)) ^ 4 = C ^ 2 * V / P ^ 2 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn]
    norm_num
  rw [← h4]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hnn _) (le_max_right _ _) 4


theorem h5TripleSmoothDI_mixed_band_bound_largeP {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y L V Cgeo : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hV : 0 < V) (hCgeo : 0 ≤ Cgeo)
    (hlevel : L ≤ (u * v : ℕ))
    (hscale : Y ^ 2 * P * Q = Cgeo ^ 2 * V * L) (g : LogTest Y) (hY : 1 ≤ Y)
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
    ‖CorrectedBound.mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
        largePGain V P Cgeo) *
      Real.sqrt (Real.exp 301000 * (1 + P / (u * v : ℕ)) * (∑ n ∈ I, ‖a n‖ ^ 2) +
        IntervalMean.surfaceMass (Nat.mul_pos hu hv) P I a hn0) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) *
        (∑ n ∈ J, ‖b n‖ ^ 2)) := by
  let R : ℝ := max 1 ((u * v : ℕ) / Q)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG : 1 ≤ largePGain V P Cgeo := largePGain_ge_one V P Cgeo
  have hLP_eq : P ^ 2 / P = P := by field_simp [hP.ne']
  have hscale_Y : Y ^ 2 ≤ largePGain V P Cgeo ^ 4 * (P ^ 2 / P * R) := by
    rw [hLP_eq]
    have hYeq : Y ^ 2 = (Cgeo ^ 2 * V / P ^ 2) * (P * (L / Q)) := by
      have hPQ : P * Q ≠ 0 := (mul_pos hP hQ).ne'
      have h1 : Y ^ 2 = Cgeo ^ 2 * V * L / (P * Q) := by
        rw [eq_div_iff hPQ]; linarith only [hscale]
      rw [h1]; field_simp [hP.ne', hQ.ne']
    have hLQ_le_R : L / Q ≤ R :=
      (div_le_div_of_nonneg_right hlevel hQ.le).trans (le_max_right _ _)
    rw [hYeq]
    exact mul_le_mul (largePGain_pow4_ge hV hP hCgeo)
      (mul_le_mul_of_nonneg_left hLQ_le_R hP.le) (by positivity) (by positivity)
  have hpair := mixed_weighted_pairing w hu hv T hT I J a b hP hQ hP hR hG hscale_Y
    g hY hn0 hm0 hnP hmQ hsupportI hsupportJ same
  rw [hLP_eq] at hpair
  apply hpair.trans
  have hfix := fixed_surface_mass_bound (Nat.mul_pos hu hv) J (fun n => conj (b n)) hQ hm0 hmQ
  have hconj_e : (∑ n ∈ J, ‖conj (b n)‖ ^ 2) = ∑ n ∈ J, ‖b n‖ ^ 2 := by
    refine sum_congr rfl fun n _ => ?_; rw [Complex.norm_conj]
  rw [hconj_e] at hfix
  have h2 :
      Real.exp 301000 * (1 + Q / (u * v : ℕ)) * (∑ n ∈ J, ‖b n‖ ^ 2) +
        IntervalMean.surfaceMass (Nat.mul_pos hu hv) R J (fun n => conj (b n)) hm0 ≤
      (Real.exp 301000 + 100000000) * (1 + Q / (u * v : ℕ)) * (∑ n ∈ J, ‖b n‖ ^ 2) :=
    (add_le_add le_rfl hfix).trans_eq (by ring)
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith only [hY])]
  have hpre_nn : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) *
      largePGain V P Cgeo :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Real.exp_pos _).le hlog)
      (derivativeBudget_nonneg g))) (largePGain_nonneg V P Cgeo)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (mul_nonneg hpre_nn (Real.sqrt_nonneg _))


end
end Conjectures.Goldbach.Maynard11over21.TripleSmooth
