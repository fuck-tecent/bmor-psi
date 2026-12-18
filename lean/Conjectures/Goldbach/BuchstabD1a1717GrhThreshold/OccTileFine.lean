import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTile
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccVolumeBasic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileFine.lean.
The last cut has moved to one third.
-/

/-! A logarithmic row has small relative diameter. The reserve in the
lower prime exponent absorbs the subtraction at its left endpoint. -/

open Filter Finset
open scoped Classical
noncomputable section
namespace OC.Tile

private theorem log_ratio {a b n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hscale : 2 ≤ 1 + (n:ℝ) * 0.000001)
    (he : Nat.log 2 (b^n) = Nat.log 2 (a^n)) :
    (b:ℝ) ≤ 1.000001 * (a:ℝ) := by
  have hh : b^n < 2 * a^n := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b^n)
    rw [he, pow_succ'] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (pow_ne_zero _ ha.ne')))
  have hb : (2:ℝ) ≤ 1.000001 ^ n := by
    rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
    exact hscale.trans (one_add_mul_le_pow (by norm_num) n)
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow]
  exact (show (b:ℝ)^n < 2*(a:ℝ)^n by exact_mod_cast hh).le.trans
    (mul_le_mul_of_nonneg_right hb (by positivity))

private theorem row_bounds {H L j t : ℕ} (hH : H ≤ 2*L) (hL : 1 ≤ L)
    (hlarge : 2000000 ≤ (L:ℝ)^(0.01:ℝ)) (hj : j ≤ 4)
    (hne : (row j L t).Nonempty) :
    (H:ℝ)^(0.08:ℝ) ≤ bottom (row j L t) ∧
      bottom (row j L t) ≤ top (row j L t) ∧
      (top (row j L t):ℝ) ≤ 1.000002 * (bottom (row j L t):ℝ) ∧
      top (row j L t) ≤ L := by
  let S := row j L t
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ row j L t := min'_mem S hne
  have hb : b ∈ row j L t := max'_mem S hne
  obtain ⟨ha',hai⟩ := mem_filter.mp ha
  obtain ⟨hb',hbi⟩ := mem_filter.mp hb
  obtain ⟨hap,_,hal,_⟩ := (mem_filter.mp ha').2
  have hbu := (mem_filter.mp hb').2.2.2.2
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0:ℝ) < L := zero_lt_one.trans_le h1
  have hgap : 2000000 * (L:ℝ)^(0.08:ℝ) ≤ (a:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ (L:ℝ)^(0.08:ℝ))).trans ?_
    rw [← Real.rpow_add h0, show (0.01:ℝ) + 0.08 = 0.09 by norm_num]
    exact (Real.rpow_le_rpow_of_exponent_le h1 (edge_bounds hj).1).trans hal
  have hbase := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 0.08)
  have hpow : (H:ℝ)^(0.08:ℝ) ≤ 2 * (L:ℝ)^(0.08:ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) (show (H:ℝ) ≤ 2*L by exact_mod_cast hH)
      (by norm_num : (0:ℝ) ≤ 0.08)).trans ?_
    rw [Real.mul_rpow (by norm_num) h0.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (0.08:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hrat : (b:ℝ) ≤ 1.000001 * (a:ℝ) :=
    log_ratio hap.pos (by decide : 0 < 1000000) (by norm_num) (hbi.trans hai.symm)
  rw [bottom, top, dite_eq_left hne, dite_eq_left hne]
  change (H:ℝ)^(0.08:ℝ) ≤ ((a-1:ℕ):ℝ) ∧ a-1 ≤ b ∧
    (b:ℝ) ≤ 1.000002 * ((a-1:ℕ):ℝ) ∧ b ≤ L
  rw [Nat.cast_sub hap.pos, Nat.cast_one]
  refine ⟨by linarith only [hbase,hgap,hpow], (Nat.sub_le _ _).trans (min'_le S _ hb),
    by linarith only [hbase,hgap,hrat], ?_⟩
  exact Nat.cast_le (α := ℝ) |>.mp (hbu.le.trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (edge_bounds hj).2.2).trans_eq (Real.rpow_one _)))

theorem tile_fine : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ {r : ℕ} {g : Fin r → ℕ}, (∀ j, g j ≤ 4) → ∀ {t : Fin r → ℕ},
      ((tile g L t).points L).Nonempty → Fine (tile g L t) (2^k) := by
  have hlarge : ∀ᶠ L : ℕ in atTop, 2000000 ≤ (L:ℝ)^(0.01:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2000000
  filter_upwards [WangSieve.eventually_on_block hlarge] with k hk L hL r g hg t hne
  obtain ⟨q,hq⟩ := hne
  have hrow (i : Fin r) : (row (g i) L (t i)).Nonempty := by
    have hi : q i ∈ EXBrick.segment L (bottom (row (g i) L (t i))) (top (row (g i) L (t i))) :=
      Fintype.mem_piFinset.mp hq i
    by_contra h
    have hz := mem_Ioc.mp (mem_filter.mp hi).1
    rw [bottom, top, dite_eq_right h, dite_eq_right h] at hz
    exact hz.1.not_ge hz.2
  have hb (i : Fin r) := row_bounds hL.low (le_trans (by decide : 1 ≤ 8) hL.big)
    (hk L hL.low) (hg i) (hrow i)
  exact ⟨fun i => (hb i).1, fun i => (hb i).2.1, fun i => (hb i).2.2.1,
    fun i => (hb i).2.2.2.trans hL.high⟩

end OC.Tile
end
