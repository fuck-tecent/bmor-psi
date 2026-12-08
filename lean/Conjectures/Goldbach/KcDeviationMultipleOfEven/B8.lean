import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationMultipleOfEven.P0
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B1
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B2
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B4
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B3d
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B5
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B6
import Conjectures.Goldbach.KcDeviationMultipleOfEven.B7

namespace KCDevMult

open Real Finset Filter MeasureTheory
open scoped BigOperators Classical Interval

theorem dyadic_primes_lower :
    ∃ Rmin : ℕ, 2 ≤ Rmin ∧ ∀ R0 : ℕ, Rmin ≤ R0 →
      (R0 : ℝ) / (2 * Real.log (2 * (R0 : ℝ))) ≤
        (((Finset.Icc R0 (2 * R0)).filter Nat.Prime).card : ℝ) := by
  have hPi := Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re
  dsimp only at hPi
  let li2 : ℝ :=
    Real.eulerMascheroniConstant + Real.log (Real.log 2) +
      ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  refine ⟨2 ^ 31, by norm_num, ?_⟩
  intro R0 hR0
  have hR0_pos : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast (show 0 < R0 by omega)
  have h2R0_ge : (2 ^ 32 : ℝ) ≤ 2 * (R0 : ℝ) := by
    have h1 : (2 ^ 31 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hR0
    linarith
  have hR0_sub_ge : (2657 : ℝ) ≤ ((R0 - 1 : ℕ) : ℝ) := by
    have h1 : 2657 ≤ R0 - 1 := by omega
    exact_mod_cast h1
  have h2R0_ge2657 : (2657 : ℝ) ≤ 2 * (R0 : ℝ) := by linarith
  have hx : (2 * (R0 : ℝ)) = ((2 * R0 : ℕ) : ℝ) := by push_cast; ring
  have hhi := hPi (2 * (R0 : ℝ)) h2R0_ge2657
  have hlo := hPi ((R0 - 1 : ℕ) : ℝ) hR0_sub_ge
  have hfl_hi : Nat.floor (2 * (R0 : ℝ)) = 2 * R0 := by
    rw [hx]; exact Nat.floor_natCast (2 * R0)
  have hfl_lo : Nat.floor ((R0 - 1 : ℕ) : ℝ) = R0 - 1 := Nat.floor_natCast (R0 - 1)
  rw [hfl_hi] at hhi
  rw [hfl_lo] at hlo
  have hR0_pred : R0 - 1 + 1 = R0 := by omega
  rw [hR0_pred] at hlo
  have hcard_eq :
      (((Finset.Icc R0 (2 * R0)).filter Nat.Prime).card : ℝ) =
        (((Finset.range (2 * R0 + 1)).filter Nat.Prime).card : ℝ) -
          (((Finset.range R0).filter Nat.Prime).card : ℝ) := by
    have hsub : (Finset.range R0).filter Nat.Prime ⊆ (Finset.range (2 * R0 + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpr, hpP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hpr; omega), hpP⟩
    have hsdiff :
        (Finset.Icc R0 (2 * R0)).filter Nat.Prime =
          ((Finset.range (2 * R0 + 1)).filter Nat.Prime) \ ((Finset.range R0).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, hP⟩
        exact ⟨⟨by omega, hP⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, hP⟩, h2⟩
        refine ⟨⟨?_, by omega⟩, hP⟩
        by_contra hlt
        exact h2 ⟨by omega, hP⟩
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hIntCont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.Icc (2 : ℝ) (2 * (R0 : ℝ))) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hlogne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    exact ((continuousAt_const).div (Real.continuousAt_log (by linarith)) hlogne).continuousWithinAt
  have hInt1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume (2 : ℝ) ((R0 - 1 : ℕ) : ℝ) :=
    (hIntCont.mono (Set.Icc_subset_Icc_right (by
      have : (R0 - 1 : ℕ) ≤ 2 * R0 := by omega
      have hR : ((R0 - 1 : ℕ) : ℝ) ≤ (2 * R0 : ℕ) := by exact_mod_cast this
      linarith [hx]))).intervalIntegrable_of_Icc (by linarith)
  have hInt2 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume ((R0 - 1 : ℕ) : ℝ) (2 * (R0 : ℝ)) :=
    (hIntCont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by
      have : (R0 - 1 : ℕ) ≤ 2 * R0 := by omega
      have hR : ((R0 - 1 : ℕ) : ℝ) ≤ (2 * R0 : ℕ) := by exact_mod_cast this
      linarith [hx])
  have hIntSplit :
      (∫ t in (2 : ℝ)..(2 * (R0 : ℝ)), 1 / Real.log t) -
        (∫ t in (2 : ℝ)..((R0 - 1 : ℕ) : ℝ), 1 / Real.log t) =
      ∫ t in ((R0 - 1 : ℕ) : ℝ)..(2 * (R0 : ℝ)), 1 / Real.log t := by
    have := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    linarith
  have hlog2R0_pos : 0 < Real.log (2 * (R0 : ℝ)) := Real.log_pos (by linarith)
  have hIntLower :
      (R0 : ℝ) / Real.log (2 * (R0 : ℝ)) ≤
        ∫ t in ((R0 - 1 : ℕ) : ℝ)..(2 * (R0 : ℝ)), 1 / Real.log t := by
    have hle : ((R0 - 1 : ℕ) : ℝ) ≤ 2 * (R0 : ℝ) := by
      have : (R0 - 1 : ℕ) ≤ 2 * R0 := by omega
      have hR : ((R0 - 1 : ℕ) : ℝ) ≤ (2 * R0 : ℕ) := by exact_mod_cast this
      linarith [hx]
    have hmono := intervalIntegral.integral_mono_on hle
      intervalIntegrable_const hInt2 (fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        exact one_div_le_one_div_of_le hlt_pos (Real.log_le_log ht_pos ht.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsubR : 2 * (R0 : ℝ) - ((R0 - 1 : ℕ) : ℝ) = (R0 : ℝ) + 1 := by
      have : ((R0 - 1 : ℕ) : ℝ) = (R0 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ R0), Nat.cast_one]
      linarith
    rw [hsubR] at hmono
    have hge : (R0 : ℝ) / Real.log (2 * (R0 : ℝ)) ≤ ((R0 : ℝ) + 1) * (1 / Real.log (2 * (R0 : ℝ))) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hlog2R0_pos.le
    exact hge.trans hmono
  have hErrMono :
      Real.sqrt ((R0 - 1 : ℕ) : ℝ) * Real.log ((R0 - 1 : ℕ) : ℝ) / (8 * Real.pi) ≤
        Real.sqrt (2 * (R0 : ℝ)) * Real.log (2 * (R0 : ℝ)) / (8 * Real.pi) := by
    have hle : ((R0 - 1 : ℕ) : ℝ) ≤ 2 * (R0 : ℝ) := by
      have : (R0 - 1 : ℕ) ≤ 2 * R0 := by omega
      have hR : ((R0 - 1 : ℕ) : ℝ) ≤ (2 * R0 : ℕ) := by exact_mod_cast this
      linarith [hx]
    have hlog_le : Real.log ((R0 - 1 : ℕ) : ℝ) ≤ Real.log (2 * (R0 : ℝ)) :=
      Real.log_le_log (by linarith) hle
    have hsq_le : Real.sqrt ((R0 - 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * (R0 : ℝ)) :=
      Real.sqrt_le_sqrt hle
    have hlog_nn : 0 ≤ Real.log ((R0 - 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    gcongr
  have hErrSmall :
      Real.sqrt (2 * (R0 : ℝ)) * Real.log (2 * (R0 : ℝ)) / (4 * Real.pi) ≤
        (R0 : ℝ) / (2 * Real.log (2 * (R0 : ℝ))) := by
    let X : ℝ := 2 * (R0 : ℝ)
    have hXpos : 0 < X := by dsimp [X]; linarith
    have hXge : (2 ^ 32 : ℝ) ≤ X := h2R0_ge
    have hlogX : Real.log X ≤ 8 * X ^ (1 / 8 : ℝ) := by
      have h := Real.log_le_rpow_div hXpos.le (show (0 : ℝ) < 1 / 8 by norm_num)
      linarith
    have hlogX2 : (Real.log X) ^ 2 ≤ 64 * X ^ (1 / 4 : ℝ) := by
      have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      have h := pow_le_pow_left₀ hlog_nn hlogX 2
      rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hXpos.le] at h
      norm_num at h
      exact h
    have hX14 : (256 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
      have h1 : ((2 ^ 32 : ℝ) ^ (1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hXge (by norm_num)
      have h2 : (2 ^ 32 : ℝ) ^ (1 / 4 : ℝ) = 256 := by
        rw [show (2 ^ 32 : ℝ) = (256 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast (256 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hX34_mul : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hX34 : X ^ (3 / 4 : ℝ) ≤ X / 256 := by
      have h1 : X ^ (3 / 4 : ℝ) * 256 ≤ X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hX14 (Real.rpow_nonneg hXpos.le _)
      rw [hX34_mul] at h1
      linarith
    have hprod : Real.sqrt X * (Real.log X) ^ 2 ≤ X / 4 := by
      have h1 : Real.sqrt X * (Real.log X) ^ 2 ≤ Real.sqrt X * (64 * X ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogX2 (Real.sqrt_nonneg X)
      have h2 : Real.sqrt X * X ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; norm_num
      linarith [h1, h2, hX34]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hXeq : X = 2 * (R0 : ℝ) := rfl
    have hlhs : Real.sqrt X * Real.log X * (2 * Real.log X) = 2 * (Real.sqrt X * (Real.log X) ^ 2) := by
      ring
    change Real.sqrt X * Real.log X * (2 * Real.log X) ≤ (R0 : ℝ) * (4 * Real.pi)
    rw [hlhs]
    nlinarith [hprod, hXeq, hpi]
  have hhi_lo := (abs_le.mp hhi).1
  have hlo_hi := (abs_le.mp hlo).2
  have h48 :
      Real.sqrt (2 * (R0 : ℝ)) * Real.log (2 * (R0 : ℝ)) / (8 * Real.pi) +
        Real.sqrt (2 * (R0 : ℝ)) * Real.log (2 * (R0 : ℝ)) / (8 * Real.pi) =
      Real.sqrt (2 * (R0 : ℝ)) * Real.log (2 * (R0 : ℝ)) / (4 * Real.pi) := by ring
  rw [hcard_eq]
  have hmain :
      (R0 : ℝ) / Real.log (2 * (R0 : ℝ)) -
        Real.sqrt (2 * (R0 : ℝ)) * Real.log (2 * (R0 : ℝ)) / (4 * Real.pi) ≤
      (((Finset.range (2 * R0 + 1)).filter Nat.Prime).card : ℝ) -
        (((Finset.range R0).filter Nat.Prime).card : ℝ) := by
    linarith [hhi_lo, hlo_hi, hIntSplit, hIntLower, hErrMono, h48]
  have hhalf :
      (R0 : ℝ) / (2 * Real.log (2 * (R0 : ℝ))) =
        (R0 : ℝ) / Real.log (2 * (R0 : ℝ)) - (R0 : ℝ) / (2 * Real.log (2 * (R0 : ℝ))) := by
    ring
  linarith [hmain, hErrSmall, hhalf]

end KCDevMult
