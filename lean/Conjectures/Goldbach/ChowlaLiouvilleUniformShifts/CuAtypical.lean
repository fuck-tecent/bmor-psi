import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuAtypicalBlocks
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
SPDX-License-Identifier: Apache-2.0

Prime pool estimates and the deduction of the zero hypothesis from New.grh
are from Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation.
Counting missed blocks gives a density estimate independent of the shift.
-/

namespace CU
open Finset Filter ChowlaPoolTypeI
open scoped Classical

private theorem pool_count_tendsto : Tendsto (poolB (1/2)) atTop atTop := by
  have hlog : Tendsto (fun H : ℕ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nat_floor_atTop.comp
    ((hlog.const_mul_atTop (by norm_num : (0:ℝ) < 1/2 - (1/2)/4)).atTop_div_const
      (Real.log_pos (show (1:ℝ) < 2 by norm_num)))

theorem atypical (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, (((Ioo 0 H).filter (fun n => ¬ 3*k ≤
      ((range (poolB (1/2) H)).filter (fun j => hitH (1/2) H j n)).card)).card:ℝ) ≤ δ * H := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  have hε : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨H₀, h₀, hm⟩ := poolH_mertens hGRH hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (((3*k : ℕ):ℝ) * 24 / δ)
  have hj : (0:ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop H₀, pool_count_tendsto.eventually (eventually_ge_atTop
    (3*k*J)), hlog.eventually (eventually_ge_atTop 1)] with H hH hB hL
  have h16 : 16 ≤ H := h₀.trans hH
  have hp : ∀ j < poolB (1/2) H, ∀ p ∈ poolH (1/2) H j, p.Prime ∧ p ≤ H := by
    intro j hjB p hpj
    obtain ⟨hpr, _, _, hu⟩ := poolH_mem_bounds hε (by norm_num) h16 hjB hpj
    refine ⟨hpr, Nat.cast_le (α := ℝ) |>.mp (hu.trans ?_)⟩
    have hpow := Real.rpow_le_rpow_of_exponent_le hL
      (by norm_num : (1:ℝ)/2 - (1/2)/8 ≤ 1)
    rw [Real.rpow_one] at hpow
    exact (Real.exp_le_exp.mpr hpow).trans_eq (Real.exp_log (by exact_mod_cast
      (show 0 < H by omega)))
  have bound := Atypical.by_blocks (Nat.cast_pos.mp hj) hB (poolH (1/2) H) (hitH (1/2) H)
    (hitH_iff_exists_poolH (1/2) H) hp (fun _ _ h => poolH_disjoint (by omega) h)
    (fun j => (hm H hH j).1)
  refine le_of_mul_le_mul_left (bound.trans ?_) hj
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hJ).le (Nat.cast_nonneg _)

end CU
