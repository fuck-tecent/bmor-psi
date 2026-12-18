import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCore
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Harmonic.lean.
The last cut has moved to one third.
-/

/-! Prime reciprocals on half-open intervals. The Mertens limit argument is adapted
from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise.MainMertens. -/

namespace OC
open Finset Filter ChenMertens
open scoped Topology

private theorem lower_sum_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => primeRecipSumLt ((N:ℝ)^a) -
      (Real.log (Real.log N) + mertensM))
      atTop (𝓝 (Real.log a)) := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (tendsto_const_nhds (x:=mertensC + 1)).div_atTop
    (Real.tendsto_log_atTop.comp ht)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht.eventually_ge_atTop 2,eventually_gt_atTop 1] with N hn hN
  have h : 1 < (N:ℝ) := by exact_mod_cast hN
  have he := mertens_reciprocal_sum_lt (x:=(N:ℝ)^a) hn
  rw [Real.log_rpow (by linarith : 0 < (N:ℝ)),
    Real.log_mul ha.ne' (Real.log_pos h).ne'] at he
  rw [Real.norm_eq_abs,sub_sub,add_comm _ (Real.log a),← add_assoc]
  simp only [Function.comp_apply,Real.log_rpow (by linarith : 0 < (N:ℝ))]
  exact he

private lemma interval_le {N : ℕ} {a b : ℝ} (hN : 1 < N) (hab : a < b) (hb : b ≤ 1) :
    (∑ p ∈ primes N a b, 1 / (p:ℝ)) ≤
      primeRecipSumLt ((N:ℝ)^b) - primeRecipSumLt ((N:ℝ)^a) := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  let S (t : ℝ) : Finset ℕ := (range ⌈(N:ℝ)^t⌉₊).filter Nat.Prime
  have hm {p : ℕ} {t : ℝ} : p ∈ S t ↔ (p:ℝ) < (N:ℝ)^t ∧ p.Prime := by
    simp only [S, mem_filter, mem_range, Nat.lt_ceil]
  have hsub : S a ⊆ S b := fun _ hp =>
    hm.mpr ⟨(hm.mp hp).1.trans_le (Real.rpow_le_rpow_of_exponent_le h₁ hab.le), (hm.mp hp).2⟩
  have heq : primes N a b = (S b \ S a).filter (fun p => ¬ p ∣ N) := by
    ext p
    rw [primes, mem_filter, mem_range, mem_filter, Finset.mem_sdiff, hm, hm]
    constructor
    · rintro ⟨_,hp,hpN,hlo,hhi⟩
      exact ⟨⟨⟨hhi,hp⟩,fun h => hlo.not_gt h.1⟩,hpN⟩
    · rintro ⟨⟨⟨hhi,hp⟩,hlo⟩,hpN⟩
      have hlt : (p:ℝ) < N :=
        hhi.trans_le ((Real.rpow_le_rpow_of_exponent_le h₁ hb).trans_eq (Real.rpow_one _))
      have : p < N := by exact_mod_cast hlt
      exact ⟨by omega,hp,hpN,le_of_not_gt (fun h => hlo ⟨h,hp⟩),hhi⟩
  change _ ≤ (∑ p ∈ S b, 1 / (p:ℝ)) - (∑ p ∈ S a, 1 / (p:ℝ))
  rw [heq, ← sum_sdiff_eq_sub hsub]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem harmonic_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ primes N a b, 1 / (p:ℝ)) ≤ (b-a) / a + e := by
  have hpos := ha.trans hab
  have hlog : Real.log b - Real.log a < (b-a) / a + e := by
    rw [← Real.log_div hpos.ne' ha.ne', sub_div, div_self ha.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hpos ha)).trans_lt (lt_add_of_pos_right _ he)
  have ht := (lower_sum_limit hpos).sub (lower_sum_limit ha)
  filter_upwards [ht.eventually_le_const hlog, eventually_gt_atTop 1] with N h hN
  exact (interval_le hN hab hb).trans (by simpa only [sub_sub_sub_cancel_right] using h)

end OC
