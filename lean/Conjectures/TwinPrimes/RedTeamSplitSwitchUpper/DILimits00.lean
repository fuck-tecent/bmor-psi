import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBasic00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.Parameters
section
namespace Erdos287.ClassicalDI

set_option maxHeartbeats 2600000 in
def groupCount : ℕ := 145

set_option maxHeartbeats 2600000 in
noncomputable def symbolicTwoPower (e : ℕ) :
    {v : ℕ // v = 2 ^ e ∧ 0 < v ∧ ∀ m, m ≤ e → 2 ^ m ≤ v} :=
  Classical.choice ⟨⟨2 ^ e, rfl, Nat.two_pow_pos e,
    fun _ hm => Nat.pow_le_pow_right (by decide : 0 < 2) hm⟩⟩

set_option maxHeartbeats 2600000 in
noncomputable def blockSize : ℕ := (symbolicTwoPower 400000000000).val

set_option maxHeartbeats 2600000 in
noncomputable def sieveDimension : ℕ := groupCount * blockSize

set_option maxHeartbeats 2600000 in
noncomputable def M0 : ℕ := 2 ^ (2 ^ (4096 * sieveDimension ^ 10))

set_option maxHeartbeats 2600000 in
theorem blockSize_pos : 0 < blockSize :=
  (symbolicTwoPower 400000000000).property.2.1

set_option maxHeartbeats 2600000 in
theorem sieveDimension_pos : 0 < sieveDimension := by
  unfold sieveDimension
  exact Nat.mul_pos (by decide : 0 < groupCount) blockSize_pos

noncomputable section

set_option maxHeartbeats 2600000 in
abbrev spectralLoss : ℝ := 1 / 1000000000000000

end

end Erdos287.ClassicalDI
end

-- Adapted from Erdos287.ClassicalDI.Threshold.Basic
section
namespace Erdos287.ClassicalDI.Threshold

set_option maxHeartbeats 2600000 in
theorem dimension_ge_legacy : Erdos287.sieveDimension ≤ ClassicalDI.sieveDimension := by
  have hp : (2 : ℕ) ^ 16000000 ≤ ClassicalDI.blockSize := by
    unfold ClassicalDI.blockSize
    exact (ClassicalDI.symbolicTwoPower 400000000000).property.2.2 16000000 (by decide)
  unfold Erdos287.sieveDimension ClassicalDI.sieveDimension ClassicalDI.groupCount
  exact Nat.mul_le_mul (by decide) hp

set_option maxHeartbeats 2600000 in
theorem dimension_threshold_exponent_le :
    1024 * ClassicalDI.sieveDimension ^ 8 ≤ 4096 * ClassicalDI.sieveDimension ^ 10 := by
  have hp := Nat.pow_le_pow_right ClassicalDI.sieveDimension_pos (by decide : 8 ≤ 10)
  omega

set_option maxHeartbeats 2600000 in
theorem dimension_threshold_le_M0 :
    thresholdForDimension ClassicalDI.sieveDimension ≤ ClassicalDI.M0 := by
  unfold thresholdForDimension ClassicalDI.M0
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) dimension_threshold_exponent_le)

set_option maxHeartbeats 2600000 in
private theorem dimension_threshold_mono {k l : ℕ} (h : k ≤ l) :
    thresholdForDimension k ≤ thresholdForDimension l := by
  unfold thresholdForDimension
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))

set_option maxHeartbeats 2600000 in
theorem legacy_M26_le_M0 : Erdos287.M26 ≤ ClassicalDI.M0 := by
  unfold Erdos287.M26
  exact (dimension_threshold_mono dimension_ge_legacy).trans dimension_threshold_le_M0

set_option maxHeartbeats 2600000 in
theorem legacy_quarter_le {t : ℝ} (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (Erdos287.M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t := by
  apply le_trans _ ht
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast legacy_M26_le_M0) (by norm_num)

set_option maxHeartbeats 2600000 in
theorem pos_of_quarter_le {t : ℝ} (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    0 < t := Erdos287.pos_of_M26_quarter_le (legacy_quarter_le ht)

set_option maxHeartbeats 2600000 in
theorem one_le_log_of_quarter_le {t : ℝ}
    (ht : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ t) : 1 ≤ Real.log t :=
  Erdos287.one_le_log_of_M26_quarter_le (legacy_quarter_le ht)

set_option maxHeartbeats 2600000 in
noncomputable def spectralConstant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (10 ^ 24 : ℕ))

set_option maxHeartbeats 2600000 in
theorem spectralConstant_pos : 0 < spectralConstant := by
  unfold spectralConstant
  exact Real.rpow_pos_of_pos (by norm_num) _

set_option maxHeartbeats 2600000 in
theorem log_spectralConstant : Real.log spectralConstant =
    (2 : ℝ) ^ (10 ^ 24) * Real.log 2 := by
  unfold spectralConstant
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

end Erdos287.ClassicalDI.Threshold
end

-- Adapted from Erdos287.ClassicalDI.Threshold.IntervalConstants
section
namespace Erdos287.ClassicalDI.Threshold

open ClassicalDI.IntervalMean

set_option maxHeartbeats 2600000 in
theorem log_initialConstantMajorant : Real.log initialConstantMajorant =
    (2 : ℝ) ^ initialExponent * Real.log 2 := by
  unfold initialConstantMajorant
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 2600000 in
theorem log_averageConstant : Real.log averageConstant =
    (2 : ℝ) ^ averageExponent * Real.log 2 := by
  unfold averageConstant
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

set_option maxHeartbeats 2600000 in
theorem initialConstant_lt_majorant : initialConstant < initialConstantMajorant := by
  have hvp := ClassicalDI.IntervalMean.v_pos
  let R : ℝ := (2 : ℝ) ^ (1 / v + 1)
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by dsimp [v]; positivity)
  have hR0 : 0 ≤ R := by linarith
  have hlog₁ : Real.log ((10 : ℝ) ^ 8 / v) ≤ (10 : ℝ) ^ 26 := by
    have h := Real.log_le_self (by positivity : (0 : ℝ) ≤ 10 ^ 8 / v)
    norm_num [v] at h ⊢
    exact h
  have hlog₂ : Real.log (2 / v) ≤ (2 : ℝ) ^ 105 := by
    have h := Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 / v)
    norm_num [v] at h ⊢
    linarith
  have hfirst : (10 : ℝ) ^ 9 + 20 * Real.log ((10 : ℝ) ^ 8 / v) ≤ (2 : ℝ) ^ 105 := by
    norm_num at hlog₁ ⊢
    linarith
  have heq : Real.log initialConstant = (10 : ℝ) ^ 9 +
      20 * Real.log ((10 : ℝ) ^ 8 / v) + R * Real.log (2 / v) := by
    unfold initialConstant
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_rpow (by positivity : (0 : ℝ) < 2 / v)]
    rfl
  have hbound : Real.log initialConstant ≤ (2 : ℝ) ^ ((10 : ℝ) ^ 18 + 107) := by
    have hm := mul_le_mul_of_nonneg_left hlog₂ hR0
    have hb := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 2 ^ 105)
    have hle : Real.log initialConstant ≤ 2 * (2 : ℝ) ^ 105 * R := by
      rw [heq]
      nlinarith only [hfirst, hm, hb]
    apply hle.trans_eq
    calc
      2 * (2 : ℝ) ^ 105 * R = (2 : ℝ) ^ (106 : ℕ) * R := by norm_num
      _ = (2 : ℝ) ^ ((106 : ℕ) : ℝ) * (2 : ℝ) ^ (1 / v + 1) := by
        rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((106 : ℝ) + (1 / v + 1)) :=
        (Real.rpow_add (by norm_num) _ _).symm
      _ = _ := by congr 1; norm_num [v]
  have hstrict : (2 : ℝ) ^ ((10 : ℝ) ^ 18 + 107) <
      (2 : ℝ) ^ ((initialExponent : ℝ) - 1) := by
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num [initialExponent_value])
  have hhalf : (2 : ℝ) ^ ((initialExponent : ℝ) - 1) ≤
      (2 : ℝ) ^ initialExponent * Real.log 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 ^ initialExponent)
    linarith
  apply (Real.log_lt_log_iff initialConstant_pos (by unfold initialConstantMajorant; positivity)).mp
  rw [log_initialConstantMajorant]
  apply lt_of_lt_of_le _ hhalf
  exact lt_of_le_of_lt hbound hstrict

set_option maxHeartbeats 2600000 in
theorem initial_recursion_base_payment :
    10 * initialConstant * recursionThreshold ^ 4 ≤ averageConstant / 2 := by
  have hAp : 0 < initialConstantMajorant := by
    unfold initialConstantMajorant
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hRp := recursionThreshold_pos
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h20 : Real.log (20 : ℝ) ≤ 5 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 20) (by norm_num : (20 : ℝ) ≤ 2 ^ 5)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hsmall : (5 : ℝ) + 4 * recursionExponent ≤ (2 : ℝ) ^ initialExponent := by
    calc
      _ ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num [recursionExponent]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num [initialExponent_value])
  have hcoeff : (5 : ℝ) + (2 : ℝ) ^ initialExponent + 4 * recursionExponent ≤
      (2 : ℝ) ^ averageExponent := by
    calc
      _ ≤ (2 : ℝ) ^ initialExponent * 2 := by linarith only [hsmall]
      _ = (2 : ℝ) ^ (initialExponent + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num [initialExponent_value, averageExponent_value])
  have hbound : 20 * initialConstantMajorant * recursionThreshold ^ 4 ≤ averageConstant := by
    apply (Real.log_le_log_iff (by unfold initialConstantMajorant; positivity)
      averageConstant_pos).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, log_initialConstantMajorant, log_averageConstant]
    have hlogR : Real.log recursionThreshold = (recursionExponent : ℝ) * Real.log 2 := by
      unfold recursionThreshold
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [hlogR]
    have hm := mul_le_mul_of_nonneg_right hcoeff hlog2
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h20, hm]
  have hA := mul_le_mul_of_nonneg_right (le_of_lt initialConstant_lt_majorant)
    (by positivity : (0 : ℝ) ≤ 20 * recursionThreshold ^ 4)
  nlinarith only [hbound, hA]

set_option maxHeartbeats 2600000 in
theorem initial_high_P_payment : 6 * initialConstant ≤ averageConstant / 2 := by
  have hR : 1 ≤ recursionThreshold := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_nonneg recursionExponent)
  have hR4 : 1 ≤ recursionThreshold ^ 4 := one_le_pow₀ hR
  have hm := mul_le_mul_of_nonneg_left hR4 (by linarith [initialConstant_pos] : (0 : ℝ) ≤ 10 * initialConstant)
  linarith [initial_recursion_base_payment, initialConstant_pos]

set_option maxHeartbeats 2600000 in
theorem log_averageConstant_ge : (10 : ℝ) ^ 25 ≤ Real.log averageConstant := by
  rw [log_averageConstant]
  have hp : (2 : ℝ) * 10 ^ 25 ≤ (2 : ℝ) ^ averageExponent :=
    (by norm_num : (2 : ℝ) * 10 ^ 25 ≤ 2 ^ 100).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num [averageExponent_value]))
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 ^ averageExponent)
  nlinarith only [hp, hm]

set_option maxHeartbeats 2600000 in
theorem exchange_additive_payment : 10 * exchangeConstant / d ≤ averageConstant / 2 := by
  have hEp := exchangeConstant_pos
  have hdp := d_pos
  have hlog : Real.log (20 * exchangeConstant / d) ≤ (10 : ℝ) ^ 25 := by
    rw [Real.log_div (by positivity) (ne_of_gt d_pos),
      Real.log_mul (by norm_num) (ne_of_gt exchangeConstant_pos)]
    unfold exchangeConstant
    rw [Real.log_exp]
    have h20 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 20)
    have hd : -Real.log d ≤ (10 : ℝ) ^ 15 := by
      rw [← Real.log_inv]
      have h := Real.log_le_self (by positivity : (0 : ℝ) ≤ d⁻¹)
      norm_num [d] at h ⊢
      exact h
    norm_num at h20 hd ⊢
    linarith
  have hb : 20 * exchangeConstant / d ≤ averageConstant :=
    (Real.log_le_log_iff (by positivity) averageConstant_pos).mp (hlog.trans log_averageConstant_ge)
  have heq : 20 * exchangeConstant / d = 2 * (10 * exchangeConstant / d) := by ring
  rw [heq] at hb
  linarith

end Erdos287.ClassicalDI.Threshold
end

-- Adapted from Erdos287.ClassicalDI.Threshold.LegacyPayments
section
namespace Erdos287.ClassicalDI.Threshold

set_option maxHeartbeats 2600000 in
theorem cutoff_constant_le_inner_scale {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) {j : ℕ} (hj : j ≤ 10 ^ 20) :
    (10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j ≤ x :=
  Erdos287.DIThreshold.cutoff_constant_le_M26 (legacy_quarter_le hx) hj

set_option maxHeartbeats 2600000 in
theorem cutoff_cubic_tail_payment {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) {j : ℕ}
    (hj : j ≤ 10 ^ 20) (hj' : 10 ^ 20 ≤ j) :
    ((10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j) *
      x ^ (18 - ClassicalDI.spectralLoss * (j : ℝ)) ≤ x ^ (-90 : ℝ) := by
  have hx0 := pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by
    have hv := one_le_log_of_quarter_le hx
    exact hv.trans (Real.log_le_self hx0.le)
  calc
    _ ≤ x * x ^ (18 - ClassicalDI.spectralLoss * (j : ℝ)) :=
      mul_le_mul_of_nonneg_right (cutoff_constant_le_inner_scale hx hj) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 + (18 - ClassicalDI.spectralLoss * (j : ℝ))) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have hjR : (100000000000000000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'
      norm_num only [ClassicalDI.spectralLoss]
      linarith only [hjR]

set_option maxHeartbeats 2600000 in
theorem log_spectralConstant_ge : (10 : ℝ) ^ 25 ≤ Real.log spectralConstant := by
  rw [log_spectralConstant]
  have hp : (2 : ℝ) * 10 ^ 25 ≤ (2 : ℝ) ^ (10 ^ 24) := by
    exact (by norm_num : (2 : ℝ) * 10 ^ 25 ≤ 2 ^ 100).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 10 ^ 24))
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 ^ (10 ^ 24))
  generalize (2 : ℝ) ^ (10 ^ 24 : ℕ) = P at hp hm ⊢
  nlinarith only [hp, hm]

set_option maxHeartbeats 2600000 in
theorem exp_fixed_le_spectralConstant {a : ℝ} (ha : a ≤ (10 : ℝ) ^ 25) :
    Real.exp a ≤ spectralConstant := by
  rw [← Real.exp_log spectralConstant_pos]
  exact Real.exp_le_exp.mpr (ha.trans log_spectralConstant_ge)

set_option maxHeartbeats 2600000 in
theorem exp_oneMillion_le_spectralConstant : Real.exp (1000000 : ℝ) ≤ spectralConstant :=
  exp_fixed_le_spectralConstant (by norm_num)

end Erdos287.ClassicalDI.Threshold
end

-- Adapted from Erdos287.ClassicalDI.Threshold.SpectralConstants
section
namespace Erdos287.ClassicalDI.Threshold

open ClassicalDI.IntervalMean

set_option maxHeartbeats 2600000 in
theorem initial_majorant_le_average : initialConstantMajorant ≤ averageConstant := by
  unfold initialConstantMajorant averageConstant
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact pow_le_pow_right₀ (by norm_num) (by norm_num [initialExponent_value, averageExponent_value])

set_option maxHeartbeats 2600000 in
theorem one_le_averageConstant : 1 ≤ averageConstant := by
  unfold averageConstant
  exact Real.one_le_rpow (by norm_num) (by positivity)

set_option maxHeartbeats 2600000 in
theorem spectral_input_constants_payment :
    Real.exp ((10 : ℝ) ^ 25) * (1 + initialConstantMajorant + averageConstant) ^ 4 ≤
      spectralConstant := by
  have hA0 : 0 < initialConstantMajorant := by unfold initialConstantMajorant; positivity
  have hB0 := averageConstant_pos
  have hsum : 1 + initialConstantMajorant + averageConstant ≤ 4 * averageConstant := by
    linarith [initial_majorant_le_average, one_le_averageConstant]
  have hlogsum : Real.log (1 + initialConstantMajorant + averageConstant) ≤
      Real.log 4 + Real.log averageConstant := by
    have h := Real.log_le_log (by positivity : 0 < 1 + initialConstantMajorant + averageConstant) hsum
    rwa [Real.log_mul (by norm_num) hB0.ne'] at h
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbig : (2 : ℝ) * 10 ^ 25 + 16 ≤ (2 : ℝ) ^ averageExponent := by
    exact (by norm_num : (2 : ℝ) * 10 ^ 25 + 16 ≤ 2 ^ 100).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num [averageExponent_value]))
  have hm := mul_le_mul_of_nonneg_left hlog2lo (by positivity : (0 : ℝ) ≤ 2 ^ averageExponent)
  have hfirst : (10 : ℝ) ^ 25 + 8 * Real.log 2 ≤ (2 : ℝ) ^ averageExponent * Real.log 2 := by
    nlinarith only [hbig, hm, hlog2hi]
  have hcoeff : 5 * (2 : ℝ) ^ averageExponent ≤ (2 : ℝ) ^ (10 ^ 24) := by
    calc
      _ ≤ 8 * (2 : ℝ) ^ averageExponent := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) averageExponent]
      _ = (2 : ℝ) ^ (averageExponent + 3) := by
        rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num [averageExponent_value])
  apply (Real.log_le_log_iff (by positivity) spectralConstant_pos).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, log_spectralConstant]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [log_averageConstant, hlog4] at hlogsum
  have hlast := mul_le_mul_of_nonneg_right hcoeff (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  norm_num only [Nat.cast_ofNat]
  generalize (2 : ℝ) ^ (10 ^ 24 : ℕ) = P at hlast ⊢
  nlinarith only [hlogsum, hfirst, hlast]

end Erdos287.ClassicalDI.Threshold
end
