import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles

open Finset BigOperators MeasureTheory
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Exact continuous Rosser-Iwaniec profiles and Suzuki bridges -/

/-- Normalized linear-sieve upper profile `e^{-γ} F(s) = 2 * rosserUpperProfile s`. -/
def Fnorm (s : ℝ) : ℝ := 2 * Dyadic2k.RI.rosserUpperProfile s

/-- Normalized linear-sieve lower profile `e^{-γ} f(s) = 2 * rosserLowerProfile s`. -/
def fnorm (s : ℝ) : ℝ := 2 * Dyadic2k.RI.rosserLowerProfile s

private lemma profilePrimitive_shift' (t : ℝ) :
    Dyadic2k.RI.profilePrimitive t = ∫ u in (2 : ℝ)..(t + 2), Real.log (u - 1) / u := by
  have h := intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := t) (fun u => Real.log (u - 1) / u) 2
  rw [zero_add] at h
  calc
    Dyadic2k.RI.profilePrimitive t
        = ∫ u in (0 : ℝ)..t, Real.log (u + 2 - 1) / (u + 2) := by
          unfold Dyadic2k.RI.profilePrimitive Dyadic2k.RI.profileDensity
          refine intervalIntegral.integral_congr fun u _ => ?_
          change Real.log (1 + u) / (2 + u) = Real.log (u + 2 - 1) / (u + 2)
          rw [show u + 2 - 1 = 1 + u by ring, add_comm u 2]
    _ = ∫ u in (2 : ℝ)..(t + 2), Real.log (u - 1) / u := h

theorem suzukiUpperFactor_eq_rosserUpperProfile_five {s : ℝ} (hs : 1 < s) (hs' : s ≤ 5) :
    suzukiContinuousUpperFactor s =
      suzukiLowerSieveAmplitude * Dyadic2k.RI.rosserUpperProfile s := by
  by_cases h : s ≤ 3
  · exact Dyadic2k.RI.suzukiUpperFactor_eq_rosserUpperProfile hs (by linarith)
  · rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract
        (by linarith : (3 : ℝ) ≤ s) hs',
      Dyadic2k.RI.rosserUpperProfile, max_eq_right (by linarith : (0 : ℝ) ≤ s - 3),
      profilePrimitive_shift', show s - 3 + 2 = s - 1 by ring]
    ring

theorem suzukiUpperFactor_eq_half_amplitude_mul_Fnorm {s : ℝ} (hs : 1 < s) (hs' : s ≤ 5) :
    suzukiContinuousUpperFactor s = (suzukiLowerSieveAmplitude / 2) * Fnorm s := by
  rw [suzukiUpperFactor_eq_rosserUpperProfile_five hs hs', Fnorm]
  ring

theorem suzukiLowerFactor_eq_half_amplitude_mul_fnorm {s : ℝ} (hs : 4 ≤ s) (hs' : s ≤ 6) :
    suzukiContinuousLowerFactor s = (suzukiLowerSieveAmplitude / 2) * fnorm s := by
  rw [Dyadic2k.RI.suzukiLowerFactor_eq_rosserLowerProfile hs hs', fnorm]
  ring

lemma Fnorm_eq_split (s : ℝ) :
    Fnorm s = 2 / s + 2 * Dyadic2k.RI.profilePrimitive (max 0 (s - 3)) / s := by
  unfold Fnorm Dyadic2k.RI.rosserUpperProfile
  ring

lemma Fnorm_eq_two_div {s : ℝ} (hs : s ≤ 3) : Fnorm s = 2 / s := by
  rw [Fnorm_eq_split, max_eq_left (by linarith : s - 3 ≤ 0)]
  simp [Dyadic2k.RI.profilePrimitive]

lemma Fnorm_eq_of_ge_three {s : ℝ} (hs : 3 ≤ s) :
    Fnorm s = 2 / s + 2 * Dyadic2k.RI.profilePrimitive (s - 3) / s := by
  rw [Fnorm_eq_split, max_eq_right (by linarith : (0 : ℝ) ≤ s - 3)]

lemma Fnorm_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ Fnorm s := by
  rw [Fnorm_eq_split]
  have hp : 0 ≤ Dyadic2k.RI.profilePrimitive (max 0 (s - 3)) :=
    Dyadic2k.RI.profilePrimitive_nonneg (le_max_left _ _)
  positivity

lemma continuous_profilePrimitive_nonneg :
    ContinuousOn Dyadic2k.RI.profilePrimitive (Set.Ici 0) :=
  fun _ ht => (Dyadic2k.RI.profilePrimitive_hasDerivAt ht).continuousAt.continuousWithinAt

lemma continuous_profilePrimitive_max :
    Continuous (fun s : ℝ => Dyadic2k.RI.profilePrimitive (max 0 (s - 3))) :=
  continuous_profilePrimitive_nonneg.comp_continuous
    (continuous_const.max (continuous_id.sub continuous_const)) fun s => le_max_left 0 (s - 3)

lemma continuousOn_Fnorm {a b : ℝ} (ha : 0 < a) :
    ContinuousOn Fnorm (Set.Icc a b) := by
  have h1 : ContinuousOn (fun s : ℝ => 2 * (1 + Dyadic2k.RI.profilePrimitive (max 0 (s - 3))))
      (Set.Icc a b) :=
    (continuous_const.mul (continuous_const.add continuous_profilePrimitive_max)).continuousOn
  have hdiv : ContinuousOn (fun s : ℝ => 2 * (1 + Dyadic2k.RI.profilePrimitive (max 0 (s - 3))) / s)
      (Set.Icc a b) :=
    h1.div continuousOn_id (fun s hs => (lt_of_lt_of_le ha hs.1).ne')
  refine hdiv.congr fun s _ => ?_
  unfold Fnorm Dyadic2k.RI.rosserUpperProfile
  ring

/-! ### 2. Exact main-term functionals (Iwaniec-Laborde 1981, Eq. (3) and pp. 53-54) -/

def idealJ1 (b : ℝ) : ℝ :=
  ∫ t in (1 / 6 : ℝ)..(b / 6), Fnorm (6 - 6 * t) / t

def idealI1 (b c : ℝ) : ℝ :=
  (c - b) * idealJ1 b

def idealI2 (b : ℝ) : ℝ :=
  ∫ s in (1 / 6 : ℝ)..((b + 1) / 12),
    (∫ t in s..((b + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s

def idealI3 (b : ℝ) : ℝ :=
  ∫ t in (1 / 6 : ℝ)..((b + 1) / 12),
    ((b + 1) / 6 - 2 * t) * Fnorm ((1 - t) / t) / (t ^ 2)

def idealI4 (b c tCut : ℝ) : ℝ :=
  ∫ t in (b / 6)..tCut, (c - 6 * t) * Fnorm (6 - 6 * t) / t

def idealW1 (b c tCut : ℝ) : ℝ :=
  (2 * c - b - 1) * fnorm 6 - idealI1 b c - idealI2 b - idealI3 b - idealI4 b c tCut

def idealW2 (c tCut d1Ratio : ℝ) : ℝ :=
  (2 * (c / 6 - tCut) / d1Ratio) ^ 2

/-! ### 3. Exact main/delay decompositions -/

lemma fnorm_six_eq :
    fnorm 6 = Real.log 5 / 3 +
      (∫ u in (0 : ℝ)..2, Dyadic2k.RI.profilePrimitive u / (3 + u)) / 3 := by
  unfold fnorm Dyadic2k.RI.rosserLowerProfile
  norm_num
  ring

private lemma integral_inv_mul_one_sub {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) :
    (∫ t in u..v, 1 / (t * (1 - t))) = Real.log (v / u) - Real.log ((1 - v) / (1 - u)) := by
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t * (1 - t))) volume u v := by
    refine ContinuousOn.intervalIntegrable_of_Icc huv ?_
    have hden : ContinuousOn (fun t : ℝ => t * (1 - t)) (Set.Icc u v) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    refine continuousOn_const.div hden fun t ht => ?_
    exact mul_ne_zero (show t ≠ 0 by linarith [ht.1]) (show 1 - t ≠ 0 by linarith [ht.2])
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun x : ℝ => Real.log x - Real.log (1 - x)) (1 / (t * (1 - t))) t := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => Real.log x) t⁻¹ t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - t)⁻¹) t := by
      convert ((hasDerivAt_id' t).const_sub (1 : ℝ)).log ht1 using 1
      ring
    convert h1.sub h2 using 1
    field_simp [ht0, ht1]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div (by linarith) hu0.ne',
    Real.log_div (by linarith) (by linarith)]
  ring

lemma idealJ1_eq {b : ℝ} (hb3 : 3 ≤ b) (hb6 : b < 6) :
    idealJ1 b = Real.log (5 * b / (6 - b)) / 3 +
      (∫ u in (0 : ℝ)..2, Dyadic2k.RI.profilePrimitive u * (1 / (3 + u) + 1 / (3 - u))) / 3 := by
  unfold idealJ1
  have hle : (1 / 6 : ℝ) ≤ b / 6 := by linarith
  have h6c : ContinuousOn (fun t : ℝ => (6 : ℝ) - 6 * t) (Set.Icc (1 / 6) (b / 6)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hmain_int : IntervalIntegrable (fun t : ℝ => 2 / (6 - 6 * t) / t) volume (1 / 6) (b / 6) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    refine (continuousOn_const.div h6c fun t ht =>
      show (6 : ℝ) - 6 * t ≠ 0 by linarith [ht.2]).div continuousOn_id fun t ht =>
      show t ≠ 0 by linarith [ht.1]
  have hdel_int : IntervalIntegrable
      (fun t : ℝ => 2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t)
      volume (1 / 6) (b / 6) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    have hcomp : Continuous (fun t : ℝ => Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3))) :=
      continuous_profilePrimitive_max.comp
        (continuous_const.sub (continuous_const.mul continuous_id))
    refine ((continuousOn_const.mul hcomp.continuousOn).div h6c fun t ht =>
      show (6 : ℝ) - 6 * t ≠ 0 by linarith [ht.2]).div continuousOn_id fun t ht =>
      show t ≠ 0 by linarith [ht.1]
  have hsplit : (∫ t in (1 / 6 : ℝ)..(b / 6), Fnorm (6 - 6 * t) / t) =
      (∫ t in (1 / 6 : ℝ)..(b / 6), 2 / (6 - 6 * t) / t) +
      (∫ t in (1 / 6 : ℝ)..(b / 6),
        2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t) := by
    rw [← intervalIntegral.integral_add hmain_int hdel_int]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Fnorm_eq_split]; ring
  rw [hsplit]
  have hmain : (∫ t in (1 / 6 : ℝ)..(b / 6), 2 / (6 - 6 * t) / t) =
      Real.log (5 * b / (6 - b)) / 3 := by
    have hcongr : (∫ t in (1 / 6 : ℝ)..(b / 6), 2 / (6 - 6 * t) / t) =
        (1 / 3 : ℝ) * ∫ t in (1 / 6 : ℝ)..(b / 6), 1 / (t * (1 - t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hle] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have h6t : 6 - 6 * t ≠ 0 := by linarith [ht.2]
      field_simp [ht0, h1t, h6t]
      ring
    rw [hcongr, integral_inv_mul_one_sub (by norm_num) hle (by linarith)]
    have hpos1 : (0 : ℝ) < b / 6 / (1 / 6) := by positivity
    have hpos2 : (0 : ℝ) < (1 - b / 6) / (1 - 1 / 6) := div_pos (by linarith) (by norm_num)
    rw [← Real.log_div hpos1.ne' hpos2.ne']
    have harg : b / 6 / (1 / 6) / ((1 - b / 6) / (1 - 1 / 6)) = 5 * b / (6 - b) := by
      have h6b : 6 - b ≠ 0 := by linarith
      field_simp [h6b]; ring
    rw [harg]; ring
  have hdel : (∫ t in (1 / 6 : ℝ)..(b / 6),
        2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t) =
      (∫ u in (0 : ℝ)..2, Dyadic2k.RI.profilePrimitive u * (1 / (3 + u) + 1 / (3 - u))) / 3 := by
    have h1 : IntervalIntegrable
        (fun t : ℝ => 2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t)
        volume (1 / 6) (1 / 2) :=
      hdel_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hle]; exact ⟨by norm_num, by linarith⟩))
    have h2 : IntervalIntegrable
        (fun t : ℝ => 2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t)
        volume (1 / 2) (b / 6) :=
      hdel_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hle]; exact ⟨by norm_num, by linarith⟩) Set.right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hzero : (∫ t in (1 / 2 : ℝ)..(b / 6),
        2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t) = 0 := by
      have hcongr : (∫ t in (1 / 2 : ℝ)..(b / 6),
          2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t) =
          ∫ _ in (1 / 2 : ℝ)..(b / 6), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ b / 6)] at ht
        rw [max_eq_left (by linarith [ht.1] : 6 - 6 * t - 3 ≤ 0)]
        simp [Dyadic2k.RI.profilePrimitive]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero, add_zero]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun y : ℝ => Dyadic2k.RI.profilePrimitive y * (1 / (3 + y) + 1 / (3 - y)))
      (a := (1 : ℝ)) (b := (3 : ℝ)) (3 : ℝ)
    have hmul := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => Dyadic2k.RI.profilePrimitive (3 - y) *
        (1 / (3 + (3 - y)) + 1 / (3 - (3 - y))))
      (a := (1 / 6 : ℝ)) (b := (1 / 2 : ℝ)) (show (6 : ℝ) ≠ 0 by norm_num)
    have h3sub : (3 : ℝ) - 3 = 0 := by norm_num
    have h3sub1 : (3 : ℝ) - 1 = 2 := by norm_num
    have h6a : (6 : ℝ) * (1 / 6) = 1 := by norm_num
    have h6b : (6 : ℝ) * (1 / 2) = 3 := by norm_num
    rw [h3sub, h3sub1] at hsub
    rw [h6a, h6b] at hmul
    have hrew : (∫ t in (1 / 6 : ℝ)..(1 / 2),
        2 * Dyadic2k.RI.profilePrimitive (max 0 (6 - 6 * t - 3)) / (6 - 6 * t) / t) =
        2 * ∫ t in (1 / 6 : ℝ)..(1 / 2),
          Dyadic2k.RI.profilePrimitive (3 - 6 * t) *
            (1 / (3 + (3 - 6 * t)) + 1 / (3 - (3 - 6 * t))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2)] at ht
      rw [max_eq_right (by linarith [ht.2] : (0 : ℝ) ≤ 6 - 6 * t - 3),
        show 6 - 6 * t - 3 = 3 - 6 * t by ring]
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      have h1t : 6 - 6 * t ≠ 0 := by linarith [ht.2]
      have h3p : 3 + (3 - 6 * t) ≠ 0 := by linarith [ht.2]
      have h3m : 3 - (3 - 6 * t) ≠ 0 := by linarith [ht.1]
      field_simp [ht0, h1mt, h1t, h3p, h3m]
      ring
    rw [hrew, hmul, smul_eq_mul, hsub]
    ring
  rw [hmain, hdel]

lemma idealI4_eq {b c tCut : ℝ} (hb3 : 3 ≤ b) (hbt : b / 6 ≤ tCut) (ht1 : tCut < 1) :
    idealI4 b c tCut =
      (c / 3) * Real.log (6 * tCut / b) +
      ((6 - c) / 3) * Real.log (6 * (1 - tCut) / (6 - b)) := by
  unfold idealI4
  have hcongr : (∫ t in (b / 6)..tCut, (c - 6 * t) * Fnorm (6 - 6 * t) / t) =
      ∫ t in (b / 6)..tCut, ((c / 3) / t - ((6 - c) / 3) / (1 - t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hbt] at ht
    rw [Fnorm_eq_two_div (by linarith [ht.1] : 6 - 6 * t ≤ 3)]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h6t : 6 - 6 * t ≠ 0 := by linarith [ht.2]
    field_simp [ht0, h1t, h6t]
    ring
  rw [hcongr]
  have hint : IntervalIntegrable
      (fun t : ℝ => (c / 3) / t - ((6 - c) / 3) / (1 - t)) volume (b / 6) tCut := by
    refine ContinuousOn.intervalIntegrable_of_Icc hbt ?_
    have h1mc : ContinuousOn (fun t : ℝ => (1 : ℝ) - t) (Set.Icc (b / 6) tCut) :=
      (continuous_const.sub continuous_id).continuousOn
    exact (continuousOn_const.div continuousOn_id fun t ht => show t ≠ 0 by linarith [ht.1]).sub
      (continuousOn_const.div h1mc fun t ht => show (1 : ℝ) - t ≠ 0 by linarith [ht.2])
  have hderiv : ∀ t ∈ Set.uIcc (b / 6) tCut,
      HasDerivAt (fun x : ℝ => (c / 3) * Real.log x + ((6 - c) / 3) * Real.log (1 - x))
        ((c / 3) / t - ((6 - c) / 3) / (1 - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hbt] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 := (Real.hasDerivAt_log ht0).const_mul (c / 3)
    have h2 : HasDerivAt (fun x : ℝ => ((6 - c) / 3) * Real.log (1 - x))
        (((6 - c) / 3) * (-(1 - t)⁻¹)) t := by
      convert (((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t).const_mul ((6 - c) / 3) using 1
      ring
    convert h1.add h2 using 1
    field_simp [ht0, h1t]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlog1 : Real.log tCut - Real.log (b / 6) = Real.log (6 * tCut / b) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1; field_simp
  have hlog2 : Real.log (1 - tCut) - Real.log (1 - b / 6) =
      Real.log (6 * (1 - tCut) / (6 - b)) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1; field_simp
  calc
    (c / 3 * Real.log tCut + (6 - c) / 3 * Real.log (1 - tCut)) -
        (c / 3 * Real.log (b / 6) + (6 - c) / 3 * Real.log (1 - b / 6))
      = (c / 3) * (Real.log tCut - Real.log (b / 6)) +
          ((6 - c) / 3) * (Real.log (1 - tCut) - Real.log (1 - b / 6)) := by ring
    _ = _ := by rw [hlog1, hlog2]

lemma idealI3_eq {b : ℝ} (hb3 : 3 ≤ b) (hb5 : b < 5) :
    let B1 := (b + 1) / 6
    idealI3 b =
      2 * B1 * Real.log (3 * B1) + (4 - 2 * B1) * Real.log ((6 - 3 * B1) / 5) +
      2 * ∫ u in (0 : ℝ)..2, (B1 - 2 / (u + 4)) * Dyadic2k.RI.profilePrimitive u / (u + 3) := by
  intro B1
  unfold idealI3
  have hB1_eq : (b + 1) / 12 = B1 / 2 := by dsimp [B1]; ring
  have hB1_lo : 2 / 3 ≤ B1 := by dsimp [B1]; linarith
  have hB1_hi : B1 < 1 := by dsimp [B1]; linarith
  have hle : (1 / 6 : ℝ) ≤ B1 / 2 := by linarith
  rw [hB1_eq]
  have h1mc : ContinuousOn (fun t : ℝ => (1 : ℝ) - t) (Set.Icc (1 / 6) (B1 / 2)) :=
    (continuous_const.sub continuous_id).continuousOn
  have hden : ContinuousOn (fun t : ℝ => (1 - t) / t) (Set.Icc (1 / 6) (B1 / 2)) :=
    h1mc.div continuousOn_id fun t ht => show t ≠ 0 by linarith [ht.1]
  have hB1c : ContinuousOn (fun t : ℝ => B1 - 2 * t) (Set.Icc (1 / 6) (B1 / 2)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hsqc : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc (1 / 6) (B1 / 2)) :=
    (continuous_id.pow 2).continuousOn
  have hmain_int : IntervalIntegrable
      (fun t : ℝ => (B1 - 2 * t) * (2 / ((1 - t) / t)) / t ^ 2) volume (1 / 6) (B1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    refine (hB1c.mul (continuousOn_const.div hden fun t ht =>
      div_ne_zero (show 1 - t ≠ 0 by linarith [ht.2]) (show t ≠ 0 by linarith [ht.1]))).div
      hsqc fun t ht => pow_ne_zero 2 (show t ≠ 0 by linarith [ht.1])
  have hdel_cont : ContinuousOn
      (fun t : ℝ => (B1 - 2 * t) *
        (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2)
      (Set.Icc (1 / 6) (B1 / 2)) := by
    have hcomp : ContinuousOn
        (fun t : ℝ => Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)))
        (Set.Icc (1 / 6) (B1 / 2)) :=
      continuous_profilePrimitive_max.continuousOn.comp hden (fun _ _ => Set.mem_univ _)
    exact (hB1c.mul ((continuousOn_const.mul hcomp).div hden fun t ht =>
      div_ne_zero (show 1 - t ≠ 0 by linarith [ht.2]) (show t ≠ 0 by linarith [ht.1]))).div
      hsqc fun t ht => pow_ne_zero 2 (show t ≠ 0 by linarith [ht.1])
  have hdel_int : IntervalIntegrable
      (fun t : ℝ => (B1 - 2 * t) *
        (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2)
      volume (1 / 6) (B1 / 2) :=
    hdel_cont.intervalIntegrable_of_Icc hle
  have hsplit : (∫ t in (1 / 6 : ℝ)..(B1 / 2),
        ((b + 1) / 6 - 2 * t) * Fnorm ((1 - t) / t) / t ^ 2) =
      (∫ t in (1 / 6 : ℝ)..(B1 / 2), (B1 - 2 * t) * (2 / ((1 - t) / t)) / t ^ 2) +
      (∫ t in (1 / 6 : ℝ)..(B1 / 2), (B1 - 2 * t) *
        (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2) := by
    rw [← intervalIntegral.integral_add hmain_int hdel_int]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Fnorm_eq_split]; dsimp [B1]; ring
  rw [hsplit]
  have hmain : (∫ t in (1 / 6 : ℝ)..(B1 / 2), (B1 - 2 * t) * (2 / ((1 - t) / t)) / t ^ 2) =
      2 * B1 * Real.log (3 * B1) + (4 - 2 * B1) * Real.log ((6 - 3 * B1) / 5) := by
    have hcongr : (∫ t in (1 / 6 : ℝ)..(B1 / 2), (B1 - 2 * t) * (2 / ((1 - t) / t)) / t ^ 2) =
        ∫ t in (1 / 6 : ℝ)..(B1 / 2), (2 * B1 / t - (4 - 2 * B1) / (1 - t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hle] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp [ht0, h1t]
      ring
    rw [hcongr]
    have hint : IntervalIntegrable
        (fun t : ℝ => 2 * B1 / t - (4 - 2 * B1) / (1 - t)) volume (1 / 6) (B1 / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      exact (continuousOn_const.div continuousOn_id fun t ht => show t ≠ 0 by linarith [ht.1]).sub
        (continuousOn_const.div h1mc fun t ht => show (1 : ℝ) - t ≠ 0 by linarith [ht.2])
    have hderiv : ∀ t ∈ Set.uIcc (1 / 6) (B1 / 2),
        HasDerivAt (fun x : ℝ => 2 * B1 * Real.log x + (4 - 2 * B1) * Real.log (1 - x))
          (2 * B1 / t - (4 - 2 * B1) / (1 - t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 := (Real.hasDerivAt_log ht0).const_mul (2 * B1)
      have h2 : HasDerivAt (fun x : ℝ => (4 - 2 * B1) * Real.log (1 - x))
          ((4 - 2 * B1) * (-(1 - t)⁻¹)) t := by
        convert (((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t).const_mul (4 - 2 * B1) using 1
        ring
      convert h1.add h2 using 1
      field_simp [ht0, h1t]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hlog1 : Real.log (B1 / 2) - Real.log (1 / 6) = Real.log (3 * B1) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      congr 1; ring
    have hlog2 : Real.log (1 - B1 / 2) - Real.log (1 - 1 / 6) =
        Real.log ((6 - 3 * B1) / 5) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      congr 1; ring
    calc
      (2 * B1 * Real.log (B1 / 2) + (4 - 2 * B1) * Real.log (1 - B1 / 2)) -
          (2 * B1 * Real.log (1 / 6) + (4 - 2 * B1) * Real.log (1 - 1 / 6))
        = 2 * B1 * (Real.log (B1 / 2) - Real.log (1 / 6)) +
            (4 - 2 * B1) * (Real.log (1 - B1 / 2) - Real.log (1 - 1 / 6)) := by ring
      _ = _ := by rw [hlog1, hlog2]
  have hdel : (∫ t in (1 / 6 : ℝ)..(B1 / 2), (B1 - 2 * t) *
        (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2) =
      2 * ∫ u in (0 : ℝ)..2, (B1 - 2 / (u + 4)) * Dyadic2k.RI.profilePrimitive u / (u + 3) := by
    have h1 : IntervalIntegrable
        (fun t : ℝ => (B1 - 2 * t) *
          (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2)
        volume (1 / 6) (1 / 4) :=
      hdel_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hle]; exact ⟨by norm_num, by linarith⟩))
    have h2 : IntervalIntegrable
        (fun t : ℝ => (B1 - 2 * t) *
          (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2)
        volume (1 / 4) (B1 / 2) :=
      hdel_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hle]; exact ⟨by norm_num, by linarith⟩) Set.right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hzero : (∫ t in (1 / 4 : ℝ)..(B1 / 2), (B1 - 2 * t) *
        (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2) = 0 := by
      have hcongr : (∫ t in (1 / 4 : ℝ)..(B1 / 2), (B1 - 2 * t) *
          (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2) =
          ∫ _ in (1 / 4 : ℝ)..(B1 / 2), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith : (1 / 4 : ℝ) ≤ B1 / 2)] at ht
        have hle0 : (1 - t) / t - 3 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ (by linarith [ht.1])]; linarith [ht.1]
        rw [max_eq_left hle0]
        simp [Dyadic2k.RI.profilePrimitive]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero, add_zero]
    let g : ℝ → ℝ := fun u => (u + 4)⁻¹
    let g' : ℝ → ℝ := fun u => -((u + 4) ^ 2)⁻¹
    let F : ℝ → ℝ := fun t => (B1 - 2 * t) *
      (2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / t - 3)) / ((1 - t) / t)) / t ^ 2
    have hg_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt g (g' u) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
      have hu4 : u + 4 ≠ 0 := by linarith [hu.1]
      convert ((hasDerivAt_id' u).add_const (4 : ℝ)).inv hu4 using 1
      dsimp [g']; ring
    have hg'_cont : ContinuousOn g' (Set.uIcc (0 : ℝ) 2) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      have h4sq : ContinuousOn (fun u : ℝ => (u + 4) ^ 2) (Set.Icc (0 : ℝ) 2) :=
        ((continuous_id.add continuous_const).pow 2).continuousOn
      exact (h4sq.inv₀ fun u hu =>
        pow_ne_zero 2 (show u + 4 ≠ 0 by linarith [hu.1])).neg
    have hF_cont : ContinuousOn F (g '' Set.uIcc (0 : ℝ) 2) := by
      have hsub : g '' Set.uIcc (0 : ℝ) 2 ⊆ Set.Icc (1 / 6 : ℝ) (B1 / 2) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
        constructor
        · dsimp [g]; rw [one_div, inv_le_inv₀ (by norm_num) (by linarith [hu.1])]; linarith [hu.2]
        · dsimp [g]
          have : (u + 4)⁻¹ ≤ 1 / 4 := by
            rw [one_div, inv_le_inv₀ (by linarith [hu.1]) (by norm_num)]; linarith [hu.1]
          linarith
      exact hdel_cont.mono hsub
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hF_cont
    have hg0 : g 0 = 1 / 4 := by dsimp [g]; norm_num
    have hg2 : g 2 = 1 / 6 := by dsimp [g]; norm_num
    rw [hg0, hg2, intervalIntegral.integral_symm (1 / 6) (1 / 4)] at hcomp
    have hmatch : (∫ u in (0 : ℝ)..2, F (g u) * g' u) =
        -(2 * ∫ u in (0 : ℝ)..2, (B1 - 2 / (u + 4)) * Dyadic2k.RI.profilePrimitive u / (u + 3)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
      have hu4 : u + 4 ≠ 0 := by linarith [hu.1]
      have hu3 : u + 3 ≠ 0 := by linarith [hu.1]
      dsimp [F, g, g']
      have harg : (1 - (u + 4)⁻¹) / (u + 4)⁻¹ - 3 = u := by
        field_simp [hu4]; ring
      have h1m : (1 - (u + 4)⁻¹) / (u + 4)⁻¹ = u + 3 := by
        field_simp [hu4]; ring
      rw [harg, max_eq_right hu.1, h1m]
      field_simp [hu4, hu3]
    dsimp only [Function.comp_def] at hcomp
    change (∫ t in (1 / 6 : ℝ)..(1 / 4), F t) = _
    linarith [hcomp, hmatch]
  rw [hmain, hdel]

private def idealI2Kernel (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ (p.2 + 4)⁻¹ then
    2 * Dyadic2k.RI.profilePrimitive (max 0 p.2) / ((p.2 + 3) * (1 - p.1 * (p.2 + 3)))
  else 0

private lemma idealI2Kernel_integrable :
    Integrable idealI2Kernel
      ((volume.restrict (Set.Ioc (1 / 6 : ℝ) (1 / 4))).prod (volume.restrict (Set.Ioc (0 : ℝ) 2))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (1 / 6 : ℝ) (1 / 4))) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 2)) := ⟨by simp⟩
  have hK2_meas : Measurable idealI2Kernel := by
    unfold idealI2Kernel
    refine Measurable.ite (measurableSet_le measurable_fst ((measurable_snd.add measurable_const).inv))
      ?_ measurable_const
    have hp_meas : Measurable (fun p : ℝ × ℝ => Dyadic2k.RI.profilePrimitive (max 0 p.2)) :=
      (continuous_profilePrimitive_nonneg.comp_continuous (continuous_const.max continuous_snd)
        fun p => le_max_left 0 p.2).measurable
    exact (measurable_const.mul hp_meas).div
      ((measurable_snd.add measurable_const).mul
        (measurable_const.sub (measurable_fst.mul (measurable_snd.add measurable_const))))
  refine (integrable_const (100 : ℝ)).mono' hK2_meas.aestronglyMeasurable ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (1 / 6 : ℝ) (1 / 4))).prod
      (volume.restrict (Set.Ioc (0 : ℝ) 2))),
      p.1 ∈ Set.Ioc (1 / 6 : ℝ) (1 / 4) ∧ p.2 ∈ Set.Ioc (0 : ℝ) 2 := by
    have h1 : ∀ᵐ s ∂(volume.restrict (Set.Ioc (1 / 6 : ℝ) (1 / 4))), s ∈ Set.Ioc (1 / 6 : ℝ) (1 / 4) :=
      ae_restrict_mem measurableSet_Ioc
    have h2 : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 2)), u ∈ Set.Ioc (0 : ℝ) 2 :=
      ae_restrict_mem measurableSet_Ioc
    exact (Measure.ae_prod_iff_ae_ae
      (p := fun p : ℝ × ℝ => p.1 ∈ Set.Ioc (1 / 6 : ℝ) (1 / 4) ∧ p.2 ∈ Set.Ioc (0 : ℝ) 2)
      (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (by filter_upwards [h1] with s hs; filter_upwards [h2] with u hu; exact ⟨hs, hu⟩)
  filter_upwards [hae] with p ⟨hs, hu⟩
  rw [Real.norm_eq_abs]
  unfold idealI2Kernel
  split_ifs with hcond
  · rw [max_eq_right hu.1.le]
    have hp_nn : 0 ≤ Dyadic2k.RI.profilePrimitive p.2 :=
      Dyadic2k.RI.profilePrimitive_nonneg hu.1.le
    have hp_le : Dyadic2k.RI.profilePrimitive p.2 ≤ 2 := by
      unfold Dyadic2k.RI.profilePrimitive
      have hpd_int : IntervalIntegrable Dyadic2k.RI.profileDensity volume 0 p.2 := by
        refine ContinuousOn.intervalIntegrable_of_Icc hu.1.le ?_
        unfold Dyadic2k.RI.profileDensity
        have hc1 : ContinuousOn (fun v : ℝ => (1 : ℝ) + v) (Set.Icc 0 p.2) :=
          (continuous_const.add continuous_id).continuousOn
        have hc2 : ContinuousOn (fun v : ℝ => (2 : ℝ) + v) (Set.Icc 0 p.2) :=
          (continuous_const.add continuous_id).continuousOn
        exact (hc1.log fun v hv => show (1 : ℝ) + v ≠ 0 by linarith [hv.1]).div
          hc2 fun v hv => show (2 : ℝ) + v ≠ 0 by linarith [hv.1]
      calc ∫ v in (0 : ℝ)..p.2, Dyadic2k.RI.profileDensity v
          ≤ ∫ _ in (0 : ℝ)..p.2, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on hu.1.le hpd_int
              intervalIntegrable_const fun v hv => ?_
            unfold Dyadic2k.RI.profileDensity
            rw [div_le_one (by linarith [hv.1])]
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + v by linarith [hv.1])
            linarith
        _ = p.2 := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
        _ ≤ 2 := hu.2
    have hden_pos : (1 / 2 : ℝ) ≤ (p.2 + 3) * (1 - p.1 * (p.2 + 3)) := by
      have hp1 : p.1 * (p.2 + 4) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hcond (show (0 : ℝ) ≤ p.2 + 4 by linarith [hu.1])
        rwa [inv_mul_cancel₀ (by linarith [hu.1])] at this
      have h1mp : 1 / 6 ≤ 1 - p.1 * (p.2 + 3) := by
        have : 1 - p.1 * (p.2 + 3) = (1 - p.1 * (p.2 + 4)) + p.1 := by ring
        linarith [hs.1]
      nlinarith [hu.1]
    rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  · norm_num

private lemma idealI2_inner_delay_eq {B1 s : ℝ} (hB1_lo : 2 / 3 ≤ B1) (hB1_hi : B1 < 1)
    (hs : s ∈ Set.Icc (1 / 6 : ℝ) (B1 / 2)) :
    (∫ t in s..(B1 - s),
      2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t))) =
    if s ≤ 1 / 4 then ∫ u in Set.Ioc (0 : ℝ) 2, idealI2Kernel (s, u) else 0 := by
  have hs0 : (0 : ℝ) < s := by linarith [hs.1]
  have hst : s ≤ B1 - s := by linarith [hs.2]
  split_ifs with hs4
  · have h13s_lo : s ≤ 1 - 3 * s := by linarith
    have h13s_hi : 1 - 3 * s ≤ B1 - s := by linarith [hs.1, hB1_lo]
    have hcont_t : ContinuousOn
        (fun t : ℝ => 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t)))
        (Set.Icc s (B1 - s)) := by
      have hcomp : Continuous (fun t : ℝ => Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3))) :=
        continuous_profilePrimitive_max.comp
          ((continuous_const.sub continuous_id).div_const s)
      have hden : ContinuousOn (fun t : ℝ => t * (1 - t)) (Set.Icc s (B1 - s)) :=
        (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
      exact (continuousOn_const.mul hcomp.continuousOn).div hden
        fun t ht => mul_ne_zero (show t ≠ 0 by linarith [ht.1]) (show 1 - t ≠ 0 by linarith [ht.2])
    have hi1 : IntervalIntegrable
        (fun t : ℝ => 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t)))
        volume s (1 - 3 * s) :=
      (hcont_t.intervalIntegrable_of_Icc hst).mono_set
        (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (by rw [Set.uIcc_of_le hst]; exact ⟨h13s_lo, h13s_hi⟩))
    have hi2 : IntervalIntegrable
        (fun t : ℝ => 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t)))
        volume (1 - 3 * s) (B1 - s) :=
      (hcont_t.intervalIntegrable_of_Icc hst).mono_set
        (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hst]; exact ⟨h13s_lo, h13s_hi⟩) Set.right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hzero : (∫ t in (1 - 3 * s)..(B1 - s),
        2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t))) = 0 := by
      have hc : (∫ t in (1 - 3 * s)..(B1 - s),
          2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t))) =
          ∫ _ in (1 - 3 * s)..(B1 - s), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le h13s_hi] at ht
        have hle0 : (1 - t) / s - 3 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hs0]; linarith [ht.1]
        rw [max_eq_left hle0]
        simp [Dyadic2k.RI.profilePrimitive]
      rw [hc, intervalIntegral.integral_zero]
    rw [hzero, add_zero]
    have h0le : (0 : ℝ) ≤ 1 / s - 4 := by
      rw [sub_nonneg, le_div_iff₀ hs0]; linarith
    have hsub_u : (∫ t in s..(1 - 3 * s),
          2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t))) =
        ∫ u in (0 : ℝ)..(1 / s - 4),
          2 * Dyadic2k.RI.profilePrimitive (max 0 u) / ((u + 3) * (1 - s * (u + 3))) := by
      let φ : ℝ → ℝ := fun u => 1 - s * (u + 3)
      let G : ℝ → ℝ := fun t =>
        2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t))
      have hφ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / s - 4), HasDerivAt φ (-s) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => s * (x + 3)) s u := by
          simpa using ((hasDerivAt_id' u).add_const (3 : ℝ)).const_mul s
        exact h1.const_sub (1 : ℝ)
      have hG_cont : ContinuousOn G (φ '' Set.uIcc (0 : ℝ) (1 / s - 4)) := by
        refine hcont_t.mono ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le h0le] at hu
        dsimp [φ]
        have hsu : s * (u + 3) ≤ 1 - s := by
          have hmul := mul_le_mul_of_nonneg_left hu.2 hs0.le
          rw [mul_sub, mul_one_div_cancel hs0.ne'] at hmul
          linarith
        constructor <;> nlinarith [hu.1, hs.1]
      have hcomp := intervalIntegral.integral_comp_mul_deriv' hφ_deriv continuousOn_const hG_cont
      have hφ0 : φ 0 = 1 - 3 * s := by dsimp [φ]; ring
      have hφ1 : φ (1 / s - 4) = s := by
        dsimp [φ]; field_simp [hs0.ne']; ring
      rw [hφ0, hφ1, intervalIntegral.integral_symm s (1 - 3 * s)] at hcomp
      have hmatch : (∫ u in (0 : ℝ)..(1 / s - 4), G (φ u) * (-s)) =
          -(∫ u in (0 : ℝ)..(1 / s - 4),
            2 * Dyadic2k.RI.profilePrimitive (max 0 u) / ((u + 3) * (1 - s * (u + 3)))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le h0le] at hu
        dsimp [G, φ]
        have harg : (1 - (1 - s * (u + 3))) / s - 3 = u := by
          field_simp [hs0.ne']; ring
        rw [harg, show 1 - (1 - s * (u + 3)) = s * (u + 3) by ring]
        have hden1 : 1 - s * (u + 3) ≠ 0 := by
          have hu' := mul_le_mul_of_nonneg_left hu.2 hs0.le
          rw [mul_sub, mul_one_div_cancel hs0.ne'] at hu'
          linarith
        have hu3 : u + 3 ≠ 0 := by linarith [hu.1]
        field_simp [hs0.ne', hden1, hu3]
      dsimp only [Function.comp_def] at hcomp
      change (∫ t in s..(1 - 3 * s), G t) = _
      linarith [hcomp, hmatch]
    rw [hsub_u, intervalIntegral.integral_of_le h0le]
    have hle2 : 1 / s - 4 ≤ 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hs0]; linarith [hs.1]
    have hind : Set.Ioc (0 : ℝ) (1 / s - 4) =
        Set.Ioc (0 : ℝ) 2 ∩ {u : ℝ | s ≤ (u + 4)⁻¹} := by
      ext u
      simp only [Set.mem_Ioc, Set.mem_inter_iff]
      constructor
      · rintro ⟨hu0, hu1⟩
        refine ⟨⟨hu0, hu1.trans hle2⟩, ?_⟩
        show s ≤ (u + 4)⁻¹
        rw [le_inv_comm₀ hs0 (by linarith)]
        rw [one_div] at hu1
        linarith
      · rintro ⟨⟨hu0, _⟩, hsu⟩
        refine ⟨hu0, ?_⟩
        change s ≤ (u + 4)⁻¹ at hsu
        rw [le_inv_comm₀ hs0 (by linarith)] at hsu
        rw [one_div]
        linarith
    have hms : MeasurableSet {u : ℝ | s ≤ (u + 4)⁻¹} :=
      measurableSet_le measurable_const ((measurable_id.add measurable_const).inv)
    rw [hind, ← MeasureTheory.setIntegral_indicator hms]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rfl
  · push Not at hs4
    have hc : (∫ t in s..(B1 - s),
        2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t))) =
        ∫ _ in s..(B1 - s), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hst] at ht
      have hle0 : (1 - t) / s - 3 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hs0]; linarith [ht.1]
      rw [max_eq_left hle0]
      simp [Dyadic2k.RI.profilePrimitive]
    rw [hc, intervalIntegral.integral_zero]

private lemma idealI2_kernel_fubini_eval :
    (∫ s in Set.Ioc (1 / 6 : ℝ) (1 / 4), ∫ u in Set.Ioc (0 : ℝ) 2, idealI2Kernel (s, u)) =
    2 * ∫ u in (0 : ℝ)..2,
      Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2 * Real.log ((3 - u) * (u + 4) / 6) := by
  rw [MeasureTheory.integral_integral_swap (f := fun s u => idealI2Kernel (s, u))
      idealI2Kernel_integrable,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu4 : (0 : ℝ) < u + 4 := by linarith [hu.1]
  have hu3 : (0 : ℝ) < u + 3 := by linarith [hu.1]
  have hinv_lo : (1 / 6 : ℝ) ≤ (u + 4)⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) hu4]; linarith [hu.2]
  have hinv_hi : (u + 4)⁻¹ ≤ 1 / 4 := by
    rw [one_div, inv_le_inv₀ hu4 (by norm_num)]; linarith [hu.1]
  have hcut : (∫ s in Set.Ioc (1 / 6 : ℝ) (1 / 4), idealI2Kernel (s, u)) =
      ∫ s in (1 / 6 : ℝ)..(u + 4)⁻¹,
        2 * Dyadic2k.RI.profilePrimitive u / ((u + 3) * (1 - s * (u + 3))) := by
    have hind : (∫ s in Set.Ioc (1 / 6 : ℝ) (1 / 4), idealI2Kernel (s, u)) =
        ∫ s in Set.Ioc (1 / 6 : ℝ) (1 / 4),
          Set.indicator (Set.Ioc (1 / 6 : ℝ) (u + 4)⁻¹)
            (fun s => 2 * Dyadic2k.RI.profilePrimitive u / ((u + 3) * (1 - s * (u + 3)))) s := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      unfold idealI2Kernel
      dsimp only [Set.indicator]
      rw [max_eq_right hu.1.le]
      split_ifs with hsu hmem hmem2
      · rfl
      · exact False.elim (hmem ⟨hs.1, hsu⟩)
      · exact False.elim (hsu hmem2.2)
      · rfl
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hinv_hi),
      ← intervalIntegral.integral_of_le hinv_lo]
  rw [hcut]
  have hs_pos_den : ∀ s ∈ Set.Icc (1 / 6 : ℝ) (u + 4)⁻¹, 0 < 1 - s * (u + 3) := by
    intro s hs
    have h1 : s * (u + 4) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hs.2 hu4.le
      rwa [inv_mul_cancel₀ hu4.ne'] at this
    have : 1 - s * (u + 3) = (1 - s * (u + 4)) + s := by ring
    linarith [hs.1]
  have hint_s : IntervalIntegrable
      (fun s : ℝ => 2 * Dyadic2k.RI.profilePrimitive u / ((u + 3) * (1 - s * (u + 3))))
      volume (1 / 6) (u + 4)⁻¹ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hinv_lo ?_
    have hden_s : ContinuousOn (fun s : ℝ => (u + 3) * (1 - s * (u + 3)))
        (Set.Icc (1 / 6) (u + 4)⁻¹) :=
      (continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn
    exact continuousOn_const.div hden_s fun s hs => mul_ne_zero hu3.ne' (hs_pos_den s hs).ne'
  have hderiv_s : ∀ s ∈ Set.uIcc (1 / 6 : ℝ) (u + 4)⁻¹,
      HasDerivAt
        (fun x : ℝ => -(2 * Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2) *
          Real.log (1 - x * (u + 3)))
        (2 * Dyadic2k.RI.profilePrimitive u / ((u + 3) * (1 - s * (u + 3)))) s := by
    intro s hs
    rw [Set.uIcc_of_le hinv_lo] at hs
    have hden := (hs_pos_den s hs).ne'
    have hlin : HasDerivAt (fun x : ℝ => 1 - x * (u + 3)) (-(u + 3)) s := by
      have hm : HasDerivAt (fun x : ℝ => x * (u + 3)) (u + 3) s := by
        simpa using (hasDerivAt_id' s).mul_const (u + 3)
      exact hm.const_sub (1 : ℝ)
    convert (hlin.log hden).const_mul (-(2 * Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2)) using 1
    field_simp [hu3.ne', hden]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_s]
  have hval1 : 1 - (u + 4)⁻¹ * (u + 3) = (u + 4)⁻¹ := by
    field_simp [hu4.ne']; ring
  have hval2 : 1 - (1 / 6 : ℝ) * (u + 3) = (3 - u) / 6 := by ring
  rw [hval1, hval2]
  have hlog_eq : Real.log ((3 - u) / 6) - Real.log (u + 4)⁻¹ =
      Real.log ((3 - u) * (u + 4) / 6) := by
    rw [← Real.log_div (by linarith [hu.2]) (inv_ne_zero hu4.ne')]
    congr 1; field_simp [hu4.ne']
  calc
    -(2 * Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2) * Real.log (u + 4)⁻¹ -
        -(2 * Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2) * Real.log ((3 - u) / 6)
      = 2 * (Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2 *
          (Real.log ((3 - u) / 6) - Real.log (u + 4)⁻¹)) := by ring
    _ = _ := by rw [hlog_eq]

private lemma idealI2_main_eval {B1 : ℝ} (hB1_lo : 2 / 3 ≤ B1) (hB1_hi : B1 < 1) :
    (∫ s in (1 / 6 : ℝ)..(B1 / 2),
      2 * (Real.log (B1 - s) + Real.log (1 - s) - Real.log s - Real.log (1 - B1 + s))) =
    2 * (-B1 * Real.log (B1 / 2) - (2 - B1) * Real.log (1 - B1 / 2)
      + (B1 - 1 / 6) * Real.log (B1 - 1 / 6) + (5 / 6) * Real.log (5 / 6)
      + (1 / 6) * Real.log (1 / 6) + (7 / 6 - B1) * Real.log (7 / 6 - B1)) := by
  have hle : (1 / 6 : ℝ) ≤ B1 / 2 := by linarith
  have hmain_outer_int : IntervalIntegrable
      (fun s : ℝ => 2 * (Real.log (B1 - s) + Real.log (1 - s) - Real.log s - Real.log (1 - B1 + s)))
      volume (1 / 6) (B1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    have hc1 : ContinuousOn (fun s : ℝ => Real.log (B1 - s)) (Set.Icc (1 / 6) (B1 / 2)) :=
      (continuous_const.sub continuous_id).continuousOn.log fun s hs => show B1 - s ≠ 0 by linarith [hs.2]
    have hc2 : ContinuousOn (fun s : ℝ => Real.log (1 - s)) (Set.Icc (1 / 6) (B1 / 2)) :=
      (continuous_const.sub continuous_id).continuousOn.log fun s hs => show (1 : ℝ) - s ≠ 0 by linarith [hs.2]
    have hc3 : ContinuousOn (fun s : ℝ => Real.log s) (Set.Icc (1 / 6) (B1 / 2)) :=
      continuousOn_id.log fun s hs => show s ≠ 0 by linarith [hs.1]
    have hc4 : ContinuousOn (fun s : ℝ => Real.log (1 - B1 + s)) (Set.Icc (1 / 6) (B1 / 2)) :=
      (continuous_const.add continuous_id).continuousOn.log
        fun s hs => show 1 - B1 + s ≠ 0 by linarith [hs.1]
    exact continuousOn_const.mul (((hc1.add hc2).sub hc3).sub hc4)
  let F : ℝ → ℝ := fun s =>
    2 * (-(B1 - s) * Real.log (B1 - s) - (1 - s) * Real.log (1 - s)
      - s * Real.log s - (1 - B1 + s) * Real.log (1 - B1 + s))
  have hderiv : ∀ s ∈ Set.uIcc (1 / 6 : ℝ) (B1 / 2),
      HasDerivAt F
        (2 * (Real.log (B1 - s) + Real.log (1 - s) - Real.log s - Real.log (1 - B1 + s))) s := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    have h1 : HasDerivAt (fun x : ℝ => (B1 - x) * Real.log (B1 - x))
        (-(Real.log (B1 - s) + 1)) s := by
      have hsub : HasDerivAt (fun x : ℝ => B1 - x) (-1) s := (hasDerivAt_id' s).const_sub B1
      convert hsub.mul (hsub.log (by linarith [hs.2])) using 1
      field_simp [show B1 - s ≠ 0 by linarith [hs.2]]; ring
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
        (-(Real.log (1 - s) + 1)) s := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := (hasDerivAt_id' s).const_sub (1 : ℝ)
      convert hsub.mul (hsub.log (by linarith [hs.2])) using 1
      field_simp [show 1 - s ≠ 0 by linarith [hs.2]]; ring
    have h3 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log s + 1) s := by
      convert (hasDerivAt_id' s).mul (Real.hasDerivAt_log (by linarith [hs.1])) using 1
      field_simp [show s ≠ 0 by linarith [hs.1]]
    have h4 : HasDerivAt (fun x : ℝ => (1 - B1 + x) * Real.log (1 - B1 + x))
        (Real.log (1 - B1 + s) + 1) s := by
      have hadd : HasDerivAt (fun x : ℝ => 1 - B1 + x) 1 s := (hasDerivAt_id' s).const_add (1 - B1)
      convert hadd.mul (hadd.log (by linarith [hs.1])) using 1
      field_simp [show 1 - B1 + s ≠ 0 by linarith [hs.1]]
    have hcomb := (((h1.neg.sub h2).sub h3).sub h4).const_mul 2
    convert hcomb using 1
    · funext x; dsimp [F]; ring
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hmain_outer_int]
  dsimp [F]
  rw [show B1 - B1 / 2 = B1 / 2 by ring,
    show 1 - B1 + B1 / 2 = 1 - B1 / 2 by ring,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show 1 - B1 + 1 / 6 = 7 / 6 - B1 by ring]
  ring

lemma idealI2_eq {b : ℝ} (hb3 : 3 ≤ b) (hb5 : b < 5) :
    let B1 := (b + 1) / 6
    idealI2 b =
      2 * (-B1 * Real.log (B1 / 2) - (2 - B1) * Real.log (1 - B1 / 2)
        + (B1 - 1 / 6) * Real.log (B1 - 1 / 6) + (5 / 6) * Real.log (5 / 6)
        + (1 / 6) * Real.log (1 / 6) + (7 / 6 - B1) * Real.log (7 / 6 - B1)) +
      2 * ∫ u in (0 : ℝ)..2,
        Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2 * Real.log ((3 - u) * (u + 4) / 6) := by
  intro B1
  unfold idealI2
  have hB1_eq : (b + 1) / 12 = B1 / 2 := by dsimp [B1]; ring
  have hB1_lo : 2 / 3 ≤ B1 := by dsimp [B1]; linarith
  have hB1_hi : B1 < 1 := by dsimp [B1]; linarith
  have hle : (1 / 6 : ℝ) ≤ B1 / 2 := by linarith
  rw [hB1_eq]
  have hinner_split : ∀ s ∈ Set.uIcc (1 / 6 : ℝ) (B1 / 2),
      (∫ t in s..(B1 - s), Fnorm ((1 - t) / s) / t) / s =
        2 * (Real.log (B1 - s) + Real.log (1 - s) - Real.log s - Real.log (1 - B1 + s)) +
        ∫ t in s..(B1 - s),
          2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t)) := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    have hs0 : (0 : ℝ) < s := by linarith [hs.1]
    have hst : s ≤ B1 - s := by linarith [hs.2]
    have hB1s : B1 - s < 1 := by linarith [hs.1]
    have hden_s : ContinuousOn (fun t : ℝ => (1 - t) / s) (Set.Icc s (B1 - s)) :=
      (continuous_const.sub continuous_id).continuousOn.div_const s
    have h1 : IntervalIntegrable (fun t : ℝ => 2 / ((1 - t) / s) / t) volume s (B1 - s) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hst ?_
      refine (continuousOn_const.div hden_s fun t ht =>
        div_ne_zero (show 1 - t ≠ 0 by linarith [ht.2]) hs0.ne').div
        continuousOn_id fun t ht => show t ≠ 0 by linarith [ht.1]
    have h2 : IntervalIntegrable
        (fun t : ℝ => 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) /
          ((1 - t) / s) / t) volume s (B1 - s) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hst ?_
      have hcomp : Continuous (fun t : ℝ => Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3))) :=
        continuous_profilePrimitive_max.comp ((continuous_const.sub continuous_id).div_const s)
      refine ((continuousOn_const.mul hcomp.continuousOn).div hden_s fun t ht =>
        div_ne_zero (show 1 - t ≠ 0 by linarith [ht.2]) hs0.ne').div
        continuousOn_id fun t ht => show t ≠ 0 by linarith [ht.1]
    have hsp : (∫ t in s..(B1 - s), Fnorm ((1 - t) / s) / t) =
        (∫ t in s..(B1 - s), 2 / ((1 - t) / s) / t) +
        (∫ t in s..(B1 - s), 2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) /
          ((1 - t) / s) / t) := by
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Fnorm_eq_split]; ring
    rw [hsp, add_div]
    have hpart1 : (∫ t in s..(B1 - s), 2 / ((1 - t) / s) / t) / s =
        2 * (Real.log (B1 - s) + Real.log (1 - s) - Real.log s - Real.log (1 - B1 + s)) := by
      have hc1 : (∫ t in s..(B1 - s), 2 / ((1 - t) / s) / t) =
          (2 * s) * ∫ t in s..(B1 - s), 1 / (t * (1 - t)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hst] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have h1t : 1 - t ≠ 0 := by linarith [ht.2]
        field_simp [hs0.ne', ht0, h1t]
      rw [hc1, integral_inv_mul_one_sub hs0 hst hB1s,
        Real.log_div (by linarith) hs0.ne',
        Real.log_div (by linarith) (by linarith),
        show 1 - (B1 - s) = 1 - B1 + s by ring]
      field_simp [hs0.ne']
      ring
    have hpart2 : (∫ t in s..(B1 - s),
          2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / ((1 - t) / s) / t) / s =
        ∫ t in s..(B1 - s),
          2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t)) := by
      rw [div_eq_mul_inv, mul_comm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hst] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp [hs0.ne', ht0, h1t]
    rw [hpart1, hpart2]
  have hcongr_outer : (∫ s in (1 / 6 : ℝ)..(B1 / 2),
        (∫ t in s..((b + 1) / 6 - s), Fnorm ((1 - t) / s) / t) / s) =
      ∫ s in (1 / 6 : ℝ)..(B1 / 2),
        (2 * (Real.log (B1 - s) + Real.log (1 - s) - Real.log s - Real.log (1 - B1 + s)) +
        ∫ t in s..(B1 - s),
          2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t))) :=
    intervalIntegral.integral_congr fun s hs => hinner_split s hs
  rw [hcongr_outer]
  have hmain_outer_int : IntervalIntegrable
      (fun s : ℝ => 2 * (Real.log (B1 - s) + Real.log (1 - s) - Real.log s - Real.log (1 - B1 + s)))
      volume (1 / 6) (B1 / 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    have hc1 : ContinuousOn (fun s : ℝ => Real.log (B1 - s)) (Set.Icc (1 / 6) (B1 / 2)) :=
      (continuous_const.sub continuous_id).continuousOn.log fun s hs => show B1 - s ≠ 0 by linarith [hs.2]
    have hc2 : ContinuousOn (fun s : ℝ => Real.log (1 - s)) (Set.Icc (1 / 6) (B1 / 2)) :=
      (continuous_const.sub continuous_id).continuousOn.log fun s hs => show (1 : ℝ) - s ≠ 0 by linarith [hs.2]
    have hc3 : ContinuousOn (fun s : ℝ => Real.log s) (Set.Icc (1 / 6) (B1 / 2)) :=
      continuousOn_id.log fun s hs => show s ≠ 0 by linarith [hs.1]
    have hc4 : ContinuousOn (fun s : ℝ => Real.log (1 - B1 + s)) (Set.Icc (1 / 6) (B1 / 2)) :=
      (continuous_const.add continuous_id).continuousOn.log
        fun s hs => show 1 - B1 + s ≠ 0 by linarith [hs.1]
    exact continuousOn_const.mul (((hc1.add hc2).sub hc3).sub hc4)
  have hcongr_ind : Set.EqOn
      (fun s : ℝ => ∫ t in s..(B1 - s),
        2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t)))
      (Set.indicator (Set.Ioc (1 / 6 : ℝ) (1 / 4))
        (fun s => ∫ u in Set.Ioc (0 : ℝ) 2, idealI2Kernel (s, u)))
      (Set.Ioc (1 / 6 : ℝ) (B1 / 2)) := by
    intro s hs
    dsimp only [Set.indicator]
    rw [idealI2_inner_delay_eq hB1_lo hB1_hi ⟨hs.1.le, hs.2⟩]
    split_ifs with hs4 hmem hmem2
    · rfl
    · exact False.elim (hmem ⟨hs.1, hs4⟩)
    · exact False.elim (hs4 hmem2.2)
    · rfl
  have hdel_outer_int : IntervalIntegrable
      (fun s : ℝ => ∫ t in s..(B1 - s),
        2 * Dyadic2k.RI.profilePrimitive (max 0 ((1 - t) / s - 3)) / (t * (1 - t)))
      volume (1 / 6) (B1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine IntegrableOn.congr_fun ?_ hcongr_ind.symm measurableSet_Ioc
    have hpart : IntegrableOn (fun s => ∫ u in Set.Ioc (0 : ℝ) 2, idealI2Kernel (s, u))
        (Set.Ioc (1 / 6 : ℝ) (1 / 4)) volume := idealI2Kernel_integrable.integral_prod_left
    exact (hpart.integrable_indicator measurableSet_Ioc).integrableOn
  rw [intervalIntegral.integral_add hmain_outer_int hdel_outer_int,
    idealI2_main_eval hB1_lo hB1_hi]
  congr 1
  rw [intervalIntegral.integral_of_le hle,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr_ind,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by linarith))]
  exact idealI2_kernel_fubini_eval

end

end IwaniecLaborde
