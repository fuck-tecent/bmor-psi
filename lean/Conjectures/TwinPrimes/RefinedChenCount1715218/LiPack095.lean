import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack094
import Conjectures.TwinPrimes.RefinedChenCount1715218.LiPack067

section PartLiFirst

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00, DIMellin01, DIBound01,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.IntervalMean (averageConstant averageConstant_pos d)
open Erdos287.SpectralProbe Erdos287.PairPrimeMoment Erdos287.DIAverage
open Erdos287.DIBilinear Erdos287.DIMellin Erdos287.ClassicalDI.CorrectedBound
open scoped Classical

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

open Erdos287.ClassicalDI.MellinBudget

theorem mean_phase_eq_twist (L : ℝ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (I : Finset ℤ) (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℝ) :
    IntervalMean.mean L Y I (fun n => row.coeff n *
      geometricMellinPhase ξ ((n.natAbs : ℝ) / P)) hn0 =
      IntervalMean.mean L Y I (spectralTwist row.coeff (2 * Real.pi * ξ)) hn0 := by
  refine (mean_congr L hY I _ _ hn0 ?_).trans
    (mean_unit_mul L hY I _ hn0 (geometricMellinPhase (-ξ) P)
      (geometricMellinPhase_norm _ _))
  intro n hn
  rw [phase_as_twist hP ξ (hn0 n hn)]
  simp only [spectralTwist, one_mul]
  ring
set_option maxHeartbeats 1200000 in
theorem phase_interval_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (t : ℝ) :
    IntervalMean.mean L Y I
      (fun n => row.coeff n * geometricMellinPhase t ((n.natAbs : ℝ) / P)) hn0 ≤
        (1 + |2 * Real.pi * t| * Real.log 2) ^ 2 *
          periodicIntervalSup row L Y P hY := by
  rw [mean_phase_eq_twist row L hP hY I hn0 t]
  exact periodicInterval_twist_bound row L Y hY hP hI hIP (2 * Real.pi * t) hn0

set_option maxHeartbeats 1200000 in
theorem source_firstColumn_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℂ) :
    IntervalMean.mean L Y I
      (fun n => row.coeff n * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)) hn0 ≤
        abelCost ξ * periodicIntervalSup row L Y P hY := by
  have hh := phase_interval_mean_bound row L Y hY hP hI hIP hn0 ((ξ.re + ξ.im) / 2)
  simpa only [abelCost,
    show 2 * Real.pi * ((ξ.re + ξ.im) / 2) = Real.pi * (ξ.re + ξ.im) by ring] using hh

set_option maxHeartbeats 1200000 in
theorem negative_phase_interval_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (t : ℝ) :
    IntervalMean.mean L Y (I.image (fun n => -n))
      (fun n => row.coeff (-n) * geometricMellinPhase t ((n.natAbs : ℝ) / P))
      (SpectralProbe.Conjugation.negate_nonzero I hn0) ≤
        (1 + |2 * Real.pi * t| * Real.log 2) ^ 2 *
          periodicIntervalSup row.adj L Y P hY := by
  have he := mean_negate L Y I
    (fun n => row.adj.coeff n * geometricMellinPhase (-t) ((n.natAbs : ℝ) / P)) hn0
  simp only [adj, star_mul', star_star, Int.natAbs_neg, geometricMellinPhase_star, neg_neg] at he
  rw [← he]
  have hh := phase_interval_mean_bound row.adj L Y hY hP hI hIP hn0 (-t)
  simpa only [mul_neg, abs_neg, adj] using hh

set_option maxHeartbeats 1200000 in
theorem source_negative_firstColumn_mean_bound (L Y : ℝ) (hY : 0 < Y)
    {I : Finset ℤ} {P : ℝ} (hP : 0 < P)
    (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℂ) :
    IntervalMean.mean L Y (I.image (fun n => -n))
      (fun n => row.coeff (-n) * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
      (SpectralProbe.Conjugation.negate_nonzero I hn0) ≤
        abelCost ξ * periodicIntervalSup row.adj L Y P hY := by
  have hh := negative_phase_interval_mean_bound row L Y hY hP hI hIP hn0
    ((ξ.re + ξ.im) / 2)
  simpa only [abelCost,
    show 2 * Real.pi * ((ξ.re + ξ.im) / 2) = Real.pi * (ξ.re + ξ.im) by ring] using hh

theorem phase_norm_le (m n : ℤ) (t P : ℝ) :
    ‖row.coeff m * geometricMellinPhase t ((n.natAbs : ℝ) / P)‖ ≤ 1 := by
  rw [norm_mul,geometricMellinPhase_norm,mul_one]
  exact row.norm_le m

set_option maxHeartbeats 1200000 in
theorem phase_firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z I
        (fun n => row.coeff n * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        hn0 q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * MellinBudget.abelCost ξ *
        (periodicIntervalSup row (U * V) Z P hZ +
          periodicIntervalSup row (2 * (U * V)) Z P hZ +
            periodicIntervalSup row (4 * (U * V)) Z P hZ) := by
  have hA :
      (∑ n ∈ I,
        ‖row.coeff n * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)‖ ^ 2) ≤
      2 * P := by
    apply le_trans _ hcard
    exact (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _)
      (phase_norm_le row n n _ _) 2).trans (by simp)
  have hh := firstFamilyEnergy_sum_le hU hV hP hZ hF I _ hn0 hA hdiv
  have h₁ := source_firstColumn_mean_bound row (U * V) Z hZ hP hI hIP hn0 ξ
  have h₂ := source_firstColumn_mean_bound row (2 * (U * V)) Z hZ hP hI hIP hn0 ξ
  have h₃ := source_firstColumn_mean_bound row (4 * (U * V)) Z hZ hP hI hIP hn0 ξ
  apply hh.trans
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hF
  convert add_le_add_left hsum
    (8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P) using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem negative_phase_firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (I.image (fun n => -n))
        (fun n => row.coeff (-n) * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * MellinBudget.abelCost ξ *
        (periodicIntervalSup row.adj (U * V) Z P hZ +
          periodicIntervalSup row.adj (2 * (U * V)) Z P hZ +
            periodicIntervalSup row.adj (4 * (U * V)) Z P hZ) := by
  have hcardNeg : ((I.image (fun n => -n)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (I.image (fun n => -n)).card ≤ I.card)).trans hcard
  have hA :
      (∑ n ∈ I.image (fun n => -n),
        ‖row.coeff (-n) * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)‖ ^ 2) ≤
      2 * P := by
    apply le_trans _ hcardNeg
    exact (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _)
      (phase_norm_le row (-n) n _ _) 2).trans (by simp)
  have hh := firstFamilyEnergy_sum_le hU hV hP hZ hF (I.image (fun n => -n)) _
    (SpectralProbe.Conjugation.negate_nonzero I hn0) hA hdiv
  have h₁ := source_negative_firstColumn_mean_bound row
    (U * V) Z hZ hP hI hIP hn0 ξ
  have h₂ := source_negative_firstColumn_mean_bound row
    (2 * (U * V)) Z hZ hP hI hIP hn0 ξ
  have h₃ := source_negative_firstColumn_mean_bound row
    (4 * (U * V)) Z hZ hP hI hIP hn0 ξ
  apply hh.trans
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hF
  convert add_le_add_left hsum
    (8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P) using 1 <;> ring

def firstMassBudget (U V P Z F : ℝ) (hZ : 0 < Z) : ℝ :=
  8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
    F * (periodicIntervalSup row (U * V) Z P hZ +
      periodicIntervalSup row (2 * (U * V)) Z P hZ +
        periodicIntervalSup row (4 * (U * V)) Z P hZ)

set_option maxHeartbeats 1200000 in
theorem phase_firstFamilyEnergy_mass {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z I
        (fun n => row.coeff n * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)) hn0 q) ≤
      MellinBudget.abelCost ξ * firstMassBudget row U V P Z F hZ := by
  apply (phase_firstFamilyEnergy_sum_le row hU hV hP hZ hF I hI hIP hn0 hcard ξ hdiv).trans
  have hr : 0 ≤ 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by positivity
  have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ) hr
  dsimp only [firstMassBudget]
  nlinarith

set_option maxHeartbeats 1200000 in
theorem negative_phase_firstFamilyEnergy_mass {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (I.image (fun n => -n))
        (fun n => row.coeff (-n) * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget row.adj U V P Z F hZ := by
  apply (negative_phase_firstFamilyEnergy_sum_le row hU hV hP hZ hF
    I hI hIP hn0 hcard ξ hdiv).trans
  have hr : 0 ≤ 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by positivity
  have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ) hr
  dsimp only [firstMassBudget]
  nlinarith

set_option maxHeartbeats 1200000 in
theorem intervalSup_mono_height (L : ℝ) {Y Z P : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hP : 0 < P) (hYZ : Y ≤ Z) :
    periodicIntervalSup row L Y P hY ≤ periodicIntervalSup row L Z P hZ := by
  have hh := periodicIntervalSup_scale row L hP hZ hY
  simpa only [max_eq_left ((div_le_one hZ).mpr hYZ), Real.one_rpow, one_mul] using hh

set_option maxHeartbeats 1200000 in
theorem firstMassBudget_of_three_intervals {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 0 < P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F)
    (hZ : 0 < (U * V) ^ 2 / P)
    (h₁ : periodicIntervalSup row (U * V) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (U * V) ^ (1 + 5 * d) * P)
    (h₂ : periodicIntervalSup row (2 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (2 * (U * V)) ^ (1 + 5 * d) * P)
    (h₃ : periodicIntervalSup row (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (4 * (U * V)) ^ (1 + 5 * d) * P) :
    firstMassBudget row U V P ((U * V) ^ 2 / P) F hZ ≤
      averagedMassConstant * F * (U * V) ^ (1 + 5 * d) * P := by
  have hc := averageConstant_pos
  have hLP : U * V ≤ (U * V) ^ (1 + 5 * d) := by
    calc
      _ = (U * V) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num [d])
  have hreg : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤
      16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * d) * P := by
    have hr := (div_le_one (mul_pos hU hV)).mpr hPL
    calc
      _ ≤ 16 * Real.exp 301000 * (U * V) * P := by
        have hh := mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (1 : ℝ)) hr)
          (show 0 ≤ 8 * Real.exp 301000 * (U * V) * P by positivity)
        convert hh using 1 <;> ring
      _ ≤ 16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * d) * P := by
        have hh := mul_le_mul hF hLP (mul_pos hU hV).le (by linarith : 0 ≤ F)
        simp only [one_mul] at hh
        nlinarith [mul_nonneg (show 0 ≤ 16 * Real.exp 301000 by positivity) hP.le,
          mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * Real.exp 301000 * P by positivity)]
  have htwo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 2))
      averageConstant_pos.le) hP.le
  have hfour := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 4))
      averageConstant_pos.le) hP.le
  have hsum : periodicIntervalSup row (U * V) ((U * V) ^ 2 / P) P hZ +
      periodicIntervalSup row (2 * (U * V)) ((U * V) ^ 2 / P) P hZ +
      periodicIntervalSup row (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
        32 * averageConstant * (U * V) ^ (1 + 5 * d) * P := by
    have hh := add_le_add (add_le_add h₁ (h₂.trans htwo)) (h₃.trans hfour)
    have hn : 0 ≤ averageConstant * (U * V) ^ (1 + 5 * d) * P := by positivity
    norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num,
      show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] at hh
    nlinarith
  have hh := add_le_add hreg (mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ F))
  convert hh using 1 <;> simp only [firstMassBudget, averagedMassConstant]; ring

set_option maxHeartbeats 1200000 in
theorem averaged_firstMassBudget {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget row U V P ((U * V) ^ 2 / P) F hZ ≤
      averagedMassConstant * F * (U * V) ^ (1 + 5 * d) * P := by
  have hP0 := zero_lt_one.trans_le hP
  have hZ₂ : 0 < (2 * (U * V)) ^ 2 / P := by positivity
  have hZ₄ : 0 < (4 * (U * V)) ^ 2 / P := by positivity
  have hs₂ : (U * V) ^ 2 / P ≤ (2 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  have hs₄ : (U * V) ^ 2 / P ≤ (4 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  apply firstMassBudget_of_three_intervals row hU hV hL hP0 hPL hF hZ
  · exact periodicInterval_average_bound row hL hP hPL
  · exact (intervalSup_mono_height row (2 * (U * V)) hZ hZ₂ hP0 hs₂).trans
      (periodicInterval_average_bound row (by linarith) hP (by linarith))
  · exact (intervalSup_mono_height row (4 * (U * V)) hZ hZ₄ hP0 hs₄).trans
      (periodicInterval_average_bound row (by linarith) hP (by linarith))

set_option maxHeartbeats 1200000 in
theorem averaged_firstMassBudget_factored {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget row U V P ((U * V) ^ 2 / P) F hZ ≤
      (averagedMassConstant * F * (U * V) ^ (5 * d)) * (U * V) * P := by
  apply (averaged_firstMassBudget row hU hV hL hP hPL hF hZ).trans_eq
  rw [Real.rpow_add (mul_pos hU hV), Real.rpow_one]
  ring

def hColumn (P : ℝ) (ξ : ℂ) (m : ℕ) := row.coeff m * typeISecondCHColumn P ξ m

def hColumnInt (P : ℝ) (ξ : ℂ) (m : ℤ) := row.coeff (-m) * typeISecondCHColumnInt P ξ m

theorem hColumn_norm (P : ℝ) (ξ : ℂ) (m : ℕ) : ‖hColumn row P ξ m‖ ≤ 1 := by
  rw [hColumn,norm_mul,typeISecondCHColumn_norm,mul_one]
  exact row.norm_le _

set_option maxHeartbeats 1200000 in
theorem source_positive_column_eq {P : ℝ} (ξ : ℂ) {n : ℤ}
    (hn : n ∈ natCarrier (frequencyWindow P)) :
    natCoefficient (hColumn row P ξ) n =
      row.coeff n * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P) := by
  obtain ⟨m, _, rfl⟩ := mem_image.mp hn
  simp only [natCoefficient, hColumn, typeISecondCHColumn, Int.ofNat_eq_natCast,
    Int.toNat_natCast, Int.natAbs_natCast]

set_option maxHeartbeats 1200000 in
theorem source_firstFamilyEnergy_bound {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (natCarrier (frequencyWindow P))
        (natCoefficient (hColumn row P ξ))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget row U V P Z F hZ := by
  have hc : ((natCarrier (frequencyWindow P)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (natCarrier (frequencyWindow P)).card ≤
      (frequencyWindow P).card)).trans (frequencyWindow_card hP.le)
  have hh := phase_firstFamilyEnergy_mass row hU hV hP hZ hF
    (natCarrier (frequencyWindow P)) (MellinBudget.frequencyWindow_isInterval hP)
    (MellinBudget.frequencyWindow_inWindow hP)
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) hc ξ hdiv
  convert hh using 1
  apply sum_congr rfl
  intro q _
  exact firstFamilyEnergy_congr hZ _ _ _ _ (fun n hn => source_positive_column_eq row ξ hn) q

set_option maxHeartbeats 1200000 in
theorem source_negative_firstFamilyEnergy_bound {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (negativeFrequencyWindow P) (hColumnInt row P ξ)
        (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget row.adj U V P Z F hZ := by
  have hc : ((natCarrier (frequencyWindow P)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (natCarrier (frequencyWindow P)).card ≤
      (frequencyWindow P).card)).trans (frequencyWindow_card hP.le)
  have hh := negative_phase_firstFamilyEnergy_mass row hU hV hP hZ hF
    (natCarrier (frequencyWindow P)) (MellinBudget.frequencyWindow_isInterval hP)
    (MellinBudget.frequencyWindow_inWindow hP)
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) hc ξ hdiv
  change (∑ q : coprimeDyadicPairs U V,
    firstFamilyEnergy P Z (negativeFrequencyWindow P)
      (fun n => row.coeff (-n) * geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
      (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)) q) ≤ _
  simpa only [negativeFrequencyWindow_eq_image] using hh

end
end Chen1715.Li.Row

end PartLiFirst

section PartLiProfile

/-
Adapted for periodic coefficients from TwinPrimes.RedTeamSplitSwitchUpper.DICProfile00,
derived from github.com/Galuisss/erdos-287-lean (5c8d4de04cfcc78f4fe458a526186930c3f3a6ef).
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
-/

open Finset MeasureTheory Erdos287 Erdos287.ClassicalDI
open Erdos287.ClassicalDI.IntervalMean (d)
open Erdos287.SpectralProbe Erdos287.PairPrimeMoment Erdos287.DIAverage
open Erdos287.DIBilinear Erdos287.DIMellin Erdos287.ClassicalDI.CorrectedBound
open Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.BesselTransform
open Erdos287.DoubleHeight
open scoped Classical SchwartzMap FourierTransform ComplexConjugate

namespace Chen1715.Li.Row

noncomputable section

variable (row : Row)

 
def signed (negative : Bool) : Row where
  e := row.e
  pos := row.pos
  coeff n := row.coeff (if negative then -n else n)
  period n := by
    cases negative
    · simpa using row.period n
    · have h := row.period (-(n + row.e))
      rw [show -(n + (row.e:ℤ)) + row.e = -n by omega] at h
      simpa using h.symm
  small _ := row.small _

theorem signed_coeff (negative : Bool) (n : ℕ) :
    (row.signed negative).coeff n = row.coeff (typeIFirstSignedFrequency negative n) := rfl

def typeISecondCSameSignIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D
    (frequencyWindow P) (frequencyWindow Q) (hColumn (row.signed negative) P ξ) (typeISecondCBColumn C P Q Y B ξ)
    (fun _ hn ↦ frequencyWindow_pos hn) (fun _ hn ↦ frequencyWindow_pos hn)
    (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    (zero_lt_one.trans_le (typeISecondCSource_window_one hY))

set_option maxHeartbeats 1200000 in
theorem typeISecondCSameSignIntegrand_continuous {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (typeISecondCSameSignIntegrand row hU hV D C P P₀ Q Y hY negative B) := by
  unfold typeISecondCSameSignIntegrand sameSignSubfamilyGeometry sameSignSubfamilyPhysicalTerm sameSignMixedGeometry
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  apply continuous_finsetSum
  intro m hm
  apply continuous_finsetSum
  intro n hn
  apply Continuous.mul
  · unfold hColumn typeISecondCHColumn typeISecondCBColumn geometricMellinPhase
    fun_prop
  · exact typeISecondCSourceGeometry_continuous _ _ _ _ _ hY

def typeISecondCSameSignRawSource {U V : ℝ} (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ p : TypeISecondCIndex U V P Q Y hY, ((row.signed negative).coeff p.2.1 * typeISecondCIndexCoefficient D hY B p) *
    (DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)))

set_option maxHeartbeats 1200000 in
theorem typeISecondCSameSignIntegrand_eq_sum {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    typeISecondCSameSignIntegrand row hU hV D C P (2 * V * C / D) Q Y hY negative B ξ =
      ∑ p : TypeISecondCIndex U V P Q Y hY,
        ((row.signed negative).coeff p.2.1 * typeISecondCIndexCoefficient D hY B p) * typeISecondCIndexPoint C D hY negative p ξ := by
  classical
  simp only [Fintype.sum_sigma, typeISecondCSameSignIntegrand, sameSignSubfamilyGeometry,
    sameSignSubfamilyPhysicalTerm, sameSignMixedGeometry, hColumn, typeISecondCHColumn, typeISecondCBColumn,
    starRingEnd_apply, star_star, mixedPhysicalGeometricSum, mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  symm
  apply typeISecond_sum_subtype_eq
  intro x
  simp only [typeISecondCIndexCoefficient, typeISecondCIndexPoint, typeISecondCIndexArgument,
    typeISecondPhysicalArgument_nat, star_mixedKloostermanSum, Complex.real_smul, mixedRealModulus, Nat.cast_mul]
  rw [typeISecond_mixedKloosterman_comm x.val (m : ℤ) (n : ℤ)]
  have hu : (Real.sqrt (q.val.val.1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast coprimePair_left_pos q)).ne'
  have huc : ((Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
  push_cast
  field_simp [hu, huc]

set_option maxHeartbeats 1200000 in
theorem typeISecondCSameSignRawSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignRawSource row D C P Q Y hY negative B =
      ∫ ξ : ℂ, typeISecondCSameSignIntegrand row hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  classical
  unfold typeISecondCSameSignRawSource
  simp_rw [typeISecondCIndexPoint_inverse hU hV hD hC hP hQ hY hscale negative, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun p _ ↦ (typeISecondCIndexPoint_integrable C D hY negative p).const_mul _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ (typeISecondCSameSignIntegrand_eq_sum row hU hV D C P Q Y hY negative B ξ).symm

def typeISecondCSameSignFullSource {U V : ℝ} (D C P Q : ℝ) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli q.val.val.1 q.val.val.2 C,
      (row.signed negative).coeff m * ((B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
        mixedKloostermanSum c (n : ℤ) (m : ℤ)) *
          typeISecondCPrimitiveKernel D C ((unitRegularSign negative : ℤ) : ℝ) m c)

set_option maxHeartbeats 1200000 in
theorem typeISecondCSameSignFullSource_eq_raw {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignFullSource row D C P Q negative B =
      typeISecondCSameSignRawSource row D C P Q Y hY negative B := by
  classical
  unfold typeISecondCSameSignFullSource typeISecondCSameSignRawSource
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  have hqUV := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le q.val
  have hh := typeISecondCPrimitive_complete (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
    (coprimePair_left_pos q) (coprimePair_right_pos q)
    (frequencyWindow_pos m.property) (frequencyWindow_pos n.property) (zero_lt_one.trans hU) hV hC hP hQ
    hY hqUV.1 hqUV.2 (frequencyWindow_bounds hP.le m.property) (frequencyWindow_bounds hQ.le n.property)
    hscale (fun c ↦ B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
      mixedKloostermanSum c (n : ℤ) (m : ℤ))
  rw [← mul_sum]
  rw [hh]
  rw [mul_sum]
  symm
  apply typeISecond_sum_subtype_eq
  intro c
  rw [mul_assoc]
  rfl

def typeISecondCOppositeIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V)
      (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q)) (hColumnInt (row.signed negative) P ξ)
      (fun q ↦ natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
      (fun _ hn ↦ negativeFrequencyWindow_neg hn)
      (natCarrier_positive _ (fun _ hn ↦ frequencyWindow_pos hn))
      (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
      (zero_lt_one.trans_le (typeISecondCSource_window_one hY)) q

set_option maxHeartbeats 1200000 in
theorem typeISecondCOppositeIntegrand_continuous {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (typeISecondCOppositeIntegrand row hU hV D C P P₀ Q Y hY negative B) := by
  unfold typeISecondCOppositeIntegrand subfamilyOppositeRawGeometry mixedOppositeRawGeometry
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  apply continuous_finsetSum
  intro m hm
  apply continuous_finsetSum
  intro n hn
  apply Continuous.mul
  · unfold hColumnInt typeISecondCHColumnInt typeISecondCBColumn natCoefficient geometricMellinPhase
    fun_prop
  · exact typeISecondCSourceGeometry_continuous _ _ _ _ _ hY

def typeISecondCOppositeRawSource {U V : ℝ} (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ p : TypeISecondCIndex U V P Q Y hY, ((row.signed negative).coeff p.2.1 * typeISecondCOppositeIndexCoefficient D hY B p) *
    (DICutoff.schwartzPhi DICutoff.order ((p.2.2.2.val.val : ℝ) / C) *
      (𝓕 (DICutoff.schwartzPhi DICutoff.order))
        (((unitRegularSign negative : ℤ) : ℝ) * D * p.2.1 /
          ((p.1.val.val.2 : ℝ) * p.2.2.2.val.val)))

set_option maxHeartbeats 1200000 in
theorem typeISecondCOppositeIntegrand_eq_sum {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :
    typeISecondCOppositeIntegrand row hU hV D C P (2 * V * C / D) Q Y hY negative B ξ =
      ∑ p : TypeISecondCIndex U V P Q Y hY,
        ((row.signed negative).coeff p.2.1 * typeISecondCOppositeIndexCoefficient D hY B p) * typeISecondCIndexPoint C D hY negative p ξ := by
  classical
  simp only [typeISecondCOppositeIntegrand, Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  unfold subfamilyOppositeRawGeometry mixedOppositeRawGeometry
  simp only [mul_sum]
  rw [← Equiv.sum_comp (typeISecondNegativeWindowEquiv P)]
  apply sum_congr rfl
  intro m hm
  rw [← Equiv.sum_comp (typeISecondNatWindowEquiv Q)]
  apply sum_congr rfl
  intro n hn
  simp only [typeISecondNegativeWindowEquiv_val, typeISecondNatWindowEquiv_val,
    hColumnInt, neg_neg, typeISecondCHColumnInt, Int.natAbs_neg, Int.natAbs_natCast, natCoefficient, Int.toNat_natCast,
    typeISecondCBColumn, starRingEnd_apply, star_star]
  unfold mixedPhysicalGeometricSum
  rw [typeISecond_mixedPhysicalModuli_neg_m _ _ (frequencyWindow_pos m.property) (frequencyWindow_pos n.property)]
  simp only [mul_sum]
  symm
  apply typeISecond_sum_subtype_eq
  intro x
  simp only [typeISecondCOppositeIndexCoefficient, typeISecondCIndexPoint, typeISecondCIndexArgument,
    typeISecondPhysicalArgument_nat, star_mixedKloostermanSum, Complex.real_smul,
    mixedPhysicalArgument, Int.natAbs_neg, Int.natAbs_natCast, mixedRealModulus, Nat.cast_mul]
  rw [typeISecond_mixedKloosterman_comm x.val (-(m : ℤ)) (n : ℤ)]
  have hu : Real.sqrt (q.val.val.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast coprimePair_left_pos q)).ne'
  have huc : ((Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
  push_cast
  field_simp [hu, huc]

set_option maxHeartbeats 1200000 in
theorem typeISecondCOppositeRawSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCOppositeRawSource row D C P Q Y hY negative B =
      ∫ ξ : ℂ, typeISecondCOppositeIntegrand row hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  classical
  unfold typeISecondCOppositeRawSource
  simp_rw [typeISecondCIndexPoint_inverse hU hV hD hC hP hQ hY hscale negative, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun p _ ↦ (typeISecondCIndexPoint_integrable C D hY negative p).const_mul _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ (typeISecondCOppositeIntegrand_eq_sum row hU hV D C P Q Y hY negative B ξ).symm

def typeISecondCOppositeFullSource {U V : ℝ} (D C P Q : ℝ) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli q.val.val.1 q.val.val.2 C,
      (row.signed negative).coeff m * ((B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
        mixedKloostermanSum c (n : ℤ) (-(m : ℤ))) *
          typeISecondCPrimitiveKernel D C ((unitRegularSign negative : ℤ) : ℝ) m c)

set_option maxHeartbeats 1200000 in
theorem typeISecondCOppositeFullSource_eq_raw {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCOppositeFullSource row D C P Q negative B =
      typeISecondCOppositeRawSource row D C P Q Y hY negative B := by
  classical
  unfold typeISecondCOppositeFullSource typeISecondCOppositeRawSource
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  have hqUV := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le q.val
  have hh := typeISecondCPrimitive_complete (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
    (coprimePair_left_pos q) (coprimePair_right_pos q)
    (frequencyWindow_pos m.property) (frequencyWindow_pos n.property) (zero_lt_one.trans hU) hV hC hP hQ
    hY hqUV.1 hqUV.2 (frequencyWindow_bounds hP.le m.property) (frequencyWindow_bounds hQ.le n.property)
    hscale (fun c ↦ B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
      mixedKloostermanSum c (n : ℤ) (-(m : ℤ)))
  rw [← mul_sum]
  rw [hh]
  rw [mul_sum]
  symm
  apply typeISecond_sum_subtype_eq
  intro c
  rw [mul_assoc]
  rfl

def typeISecondCFullSwitch {U V : ℝ} (D C P Q : ℝ) (negativeH opposite : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  if opposite then typeISecondCOppositeFullSource row D C P Q negativeH B
  else typeISecondCSameSignFullSource row D C P Q negativeH B

end
end Chen1715.Li.Row

end PartLiProfile
