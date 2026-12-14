import Conjectures.Goldbach.Anon01Shift.Inputs
import Conjectures.Goldbach.Anon06Mobius

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
/- SPDX-License-Identifier: Apache-2.0
Adapted from Anon06Mobius.cover_sum by Goldbach-Proofs contributors.
Use the uncovered sets of primes to control the absolute value on atypical indices. -/
open ASingle ASingle.Atypical Ogp ChowlaPoolTypeI ChowlaCore
namespace DeltaShift

lemma smooth_typical {n H k z : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (ht : Typical ε H k (smoothPart z n)) : Typical ε H k n := by
  have hd : smoothPart z n ∣ n := ⟨roughPart z n,(smoothPart_mul_roughPart z n hn).symm⟩
  unfold Typical at *
  refine ht.trans (card_le_card ?_)
  intro j hj
  obtain ⟨hj, hhit⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,?_⟩
  rw [hitH_iff_exists_poolH]
  obtain ⟨p,hp,hpn⟩ := (hitH_iff_exists_poolH ε H j _).mp hhit
  exact ⟨p,hp,hpn.trans hd⟩

theorem typical_factors {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) (k : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      Factors H (ceiling (ε/8) H) (TI.Cut ε H) (Typical ε H k)
        (smoothPart (bigZ ε H)) (roughPart (bigZ ε H)) := by
  filter_upwards [Ogp.smooth_tail he he1 (show (0:ℝ) < 4 by norm_num),
    Ogp.log_up.eventually (tiny_power (show 0 < ε/16 by positivity) 4 (by norm_num))]
    with H ht hs
  refine ⟨?_, fun n hn => smooth_typical hn, ?_, ?_⟩
  · intro n hn
    have ha := smoothPart_isSmooth (bigZ ε H) n
    have hb := roughPart_isRough (bigZ ε H) n
    exact ⟨ha.1,hb,smoothPart_mul_roughPart _ _ hn,coprime_of_isSmooth_isRough ha hb⟩
  · exact (Nat.floor_le (Real.exp_nonneg _)).trans (Real.exp_le_exp.mpr hs)
  · simpa only [Real.rpow_ofNat] using ht H

theorem typical_family {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, family ε H (rareSet H (Typical ε H k)) := by
  have hpool := ASingle.Atypical.pool_bounds (B := 1) he he1 k
    (ASingle.mertens_sharp (η := ε/16) he he1 (by positivity))
  filter_upwards [hpool, eventually_ge_atTop 16] with H hp hH
  obtain ⟨hl,ho,hgood⟩ := hp
  refine ⟨options ε H k,remaining ε H,?_,?_,?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) (options ε H k).card]
  · intro S hS
    exact ⟨DeltaTransfer.rem_small he he1 hH hl S,
      (hgood 1 le_rfl (by simpa using hl) S hS).2.2.1⟩
  · intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    let S := (range (poolB ε H)).filter fun j => hitH ε H j n
    refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),lt_of_not_ge h⟩,
      mem_filter.mpr ⟨hn,?_⟩⟩
    intro p hp hpn
    obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hp
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact hj' (mem_filter.mpr ⟨hj,(hitH_iff_exists_poolH ε H j n).mpr ⟨p,hjp,hpn⟩⟩)

theorem inputs_from_core {ε : ℝ} {k : ℕ} (he : 0 < ε) (he1 : ε < 1)
    (hc : ∀ᶠ H : ℕ in atTop, CoreEstimate ε (40+3) k H) : TypicalInput ε (ε/8) := by
  filter_upwards [typical_factors he he1 k, typical_family he he1 k, get_cancellation hc]
    with H hF hf hC X h hh _ ha
  exact ⟨_,_,_,_, hF,hf,hC X h hh ha⟩

end DeltaShift
end

open Finset Filter DeltaMean
namespace DeltaShift

theorem close_gap {ε : ℝ} (he : 0 < ε) : goal a ε := by
  obtain ⟨η,hη,hη',hsize,hcost⟩ := parameters
  obtain ⟨k,_,hk⟩ := move_core hη hη' (show (0:ℝ) < 40 + 3 by norm_num)
  exact synthesis DTauPack.allPrimes DeltaTransfer.mertens_upper hcost (by positivity) hsize
    (inputs_from_core hη hη' hk) he

end DeltaShift
