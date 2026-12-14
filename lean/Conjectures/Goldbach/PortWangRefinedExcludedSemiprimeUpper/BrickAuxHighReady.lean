import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighPoint
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighPrice
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighFrame
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortExpand
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxLowCertTest
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates

/- BrickAuxHighReady -/
section

/-! Combining the upper point estimate and the price of a pruned sieve
at each frequency. The choice of a pair of seed weights follows the
Goldbach-Proofs contributors in WeakChenLi2026S2SieveLower/Certificates.lean,
based on logtrusoul's RoughSemiprimeJointTenth.SieveWeights (Apache-2.0). -/

open Filter WangSieve
open Wang2.Pack (Weight Capped)
open private Wang2.Layer.tiny_seed_pair from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates

namespace EXBrick.High

private theorem sum_data {k L : ℕ} {hi lo : Weight}
    (hu : Wang2.Pack.Unit L hi) (hb : Capped (2^k) 0.595 hi)
    (hu' : Wang2.Pack.Unit L lo) (hb' : Capped (2^k) 0.49501 lo) :
    Wang2.Pack.Unit L (hi+lo) ∧ Capped (2^k) 0.595 (hi+lo) := by
  have he (d : ℕ) (hd : (hi+lo) d ≠ 0) : hi d ≠ 0 ∨ lo d ≠ 0 := by
    by_contra! h
    exact hd (by rw [add_apply,h.1,h.2,add_zero])
  constructor
  · intro d hd
    exact (he d hd).elim (hu d) (hu' d)
  intro d hd
  rcases he d hd with h|h
  · exact hb d h
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) (n:=k)
  exact ⟨by positivity,(hb' d h).le.trans
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))⟩

theorem ready (h : Feasible) : centralReady := by
  obtain ⟨η,hη,hη',hseed⟩ :=
    Wang2.Layer.tiny_seed_pair (show (0:ℝ) < 1/10^7 by norm_num)
  obtain ⟨J,_,hsort⟩ := Sort.both_ready hη
  refine ⟨J,?_⟩
  filter_upwards [hsort,frame hη,h η hη hη',point_hit,
    eventually_on_block hseed,eventually_on_block price] with
    k hsort' hf ht hh hs hc L s ν hν hν'
  obtain ⟨f,hrough,hp,hlevel⟩ := hf L s
  obtain ⟨test,hpack,hfee⟩ := ht L s ν hν hν'
  obtain ⟨aL,aU,hpair⟩ := hs L s.low
  obtain ⟨hu,_,hb,he,hu',htiny,hb'⟩ :=
    hsort' L (le_trans (by decide) s.big) s.low s.high
      (by norm_num : (0.51:ℝ) ≤ 0.5949) (by norm_num) f hrough
      (fun _ hp => (band_mem.mp hp).2.2.2.1.le) (fun _ hp => (band_mem.mp hp).2.2.1)
      hpack hpair.upper
  have ⟨hunit,hcap⟩ := sum_data hu hb hu' hb'
  refine ⟨_,_,?_,hu,he,hu',htiny,hb'⟩
  rw [Sort.line_eq] at hunit hcap ⊢
  obtain ⟨hdiv,h1,hsmall⟩ := upper_point s hη hη' f hp hpair test
  obtain ⟨hpoint,hhit⟩ := hh L s _ hcap hdiv h1
  exact ⟨hunit,hsmall,hpoint,hhit,hc L s.low hη hη' hlevel hpair hfee⟩

end EXBrick.High

end
