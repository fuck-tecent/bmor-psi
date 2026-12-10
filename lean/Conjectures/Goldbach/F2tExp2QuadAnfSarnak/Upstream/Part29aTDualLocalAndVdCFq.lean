import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29aTDualLocalAndVdCFqSlice1
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part27b1MultiFibreVdCFq
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Char2Chowla.Part29a

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem prop_multifibre_vdc_tdual_pow_succ_Fq (data : TDualFibreSplitDataK K) :
    (|(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ (3 * data.t + 2)) ≤
      2 * data.E_ind ^ 2 + 2 * (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hbase := prop_multifibre_vdc_tdual_Fq data
  have hSnn : 0 ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
    unfold TDualFibreSplitDataK.diagTerm TDualFibreSplitDataK.divTerm
      TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
    exact add_nonneg (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _)
      (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hqpos.le _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _))
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)))
      (mul_nonneg (pow_nonneg (by positivity) _) (zpow_nonneg hqpos.le _))
  have hpow : (2 : ℕ) ^ (3 * data.t + 2) = 2 ^ data.kSteps * 2 := by
    unfold TDualFibreSplitDataK.kSteps; rw [pow_succ]
  rw [hpow, pow_mul]
  calc ((|(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)) ^ 2
      ≤ (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase 2
    _ ≤ 2 * data.E_ind ^ 2 + 2 * (Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^ 2 := by
        nlinarith [sq_nonneg (data.E_ind - Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm))]
    _ = 2 * data.E_ind ^ 2 + 2 * (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
        rw [Real.sq_sqrt hSnn]

theorem subBoxSumK_tdual_avg_le (data : TDualFibreSplitDataK K) :
    |(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
  have hvdc := prop_multifibre_vdc_tdual_Fq data
  have hle := Real.rpow_le_rpow (by positivity) hvdc
    (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
  exact hle

end Char2Chowla.Part29a
