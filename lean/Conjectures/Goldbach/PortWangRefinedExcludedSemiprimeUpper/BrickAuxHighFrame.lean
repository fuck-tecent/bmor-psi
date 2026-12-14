import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortFrame

/- BrickAuxHighFrame -/
section

/-! Dyadic frame, roughness and level bounds for the high band, adapted from
Goldbach-Proofs contributors, PortWangSieveSbbSameBandPairLowerPremise
and WeakChenLi2026S2SieveLower.CutReady (Apache-2.0), based on
PortWangSieveS1BaseCountLowerPremise (Density and Expansion) and
logtrusoul, RoughSemiprimeJointTenth.SieveWeights (Apache-2.0). -/

open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open WangS1.Split (block_half rough_cut)
noncomputable section
namespace EXBrick.High

theorem frame {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ L : ℕ, BB.Blocks.Site k L →
      EXBrick.Sort.Frame 0.5949 k (level L) (ps η L) ∧
      (∀ p ∈ ps η L, p ∉ Goldbach.Dyadic2k.HighModulus.r3Primes (2^k)) ∧
      (∀ p ∈ ps η L, p < level L) ∧
      WangSieve.smallLevel L * level L ≤ 2^k := by
  filter_upwards [rough_cut (half_pos hη),
    eventually_on_block ((floor_power_tendsto (by unfold θ; norm_num : (0:ℝ) < θ)).eventually_ge_atTop 2),
    eventually_on_block (cut_level (by unfold z; norm_num : (0:ℝ) ≤ z) zero_lt_one
      (by unfold z θ; norm_num : z * 1 < θ))] with k hr hlev hcut L s
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast s.high
  have ht : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hD : (level L : ℝ) ≤ (2^k:ℝ)^θ :=
    (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^θ)).trans
      (Real.rpow_le_rpow (by positivity) hm (by unfold θ; norm_num))
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have hp (p : ℕ) (h : p ∈ ps η L) : (p:ℝ) ≤ (2^k:ℝ)^(201/1000 : ℝ) :=
    ((band_mem.mp h).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) hm (by unfold z; norm_num))).trans
      (Real.rpow_le_rpow_of_exponent_le ht (by unfold z; norm_num))
  refine ⟨⟨hlev L s.low,
    hD.trans (Real.rpow_le_rpow_of_exponent_le ht (by unfold θ; norm_num)),
    Nat.cast_le.mp (hD.trans (hs (by unfold θ; norm_num))),
    fun _ h => (band_mem.mp h).1,
    hp,
    fun p h => Nat.cast_le.mp ((hp p h).trans (hs (by norm_num)))⟩, ?_, ?_, ?_⟩
  · intro p h he
    have h2 : 2 ≤ L := le_trans (by decide) s.big
    have hx := (block_half h2 s.low hη.le).trans_lt (band_mem.mp h).2.2.2.1
    exact (hr.trans_lt hx).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro p h
    have hu := hcut L s.low
    rw [div_one, Real.rpow_one] at hu
    exact (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp h).2.2.2.2.trans_lt hu)
  · have h1 : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 8) s.big)
    have h0 : (0:ℝ) < (L:ℝ) := zero_lt_one.trans_le h1
    have hmul : ((WangSieve.smallLevel L * level L : ℕ) : ℝ) ≤ (L:ℝ) := by
      rw [Nat.cast_mul]
      calc (WangSieve.smallLevel L : ℝ) * (level L : ℝ)
        _ ≤ (L:ℝ)^(1/100000 : ℝ) * (L:ℝ)^θ :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
        _ = (L:ℝ)^((1/100000 : ℝ) + θ) := (Real.rpow_add h0 _ _).symm
        _ ≤ (L:ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold θ; norm_num)
        _ = (L:ℝ) := Real.rpow_one _
    exact (Nat.cast_le.mp hmul).trans s.high

end EXBrick.High
end

end
