import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19.Sound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS0A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS0B
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS0C
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS0D
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS1A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS1B
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS1C
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47.SlicesS1D

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

open HeadProfSwar

private lemma cover_union {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ k, a ≤ k → k ≤ b → P k)
    (h2 : ∀ k, b + 1 ≤ k → k ≤ c → P k) :
    ∀ k, a ≤ k → k ≤ c → P k := by
  intro k ha hc
  by_cases hkb : k ≤ b
  · exact h1 k ha hkb
  · exact h2 k (by lia) hc

private lemma h3_16_47 : ∀ q ∈ blk_16_47, 3 ≤ q.1 := by decide
private lemma hden_16_47 : denom47 = (blk_16_47.map (fun q => q.1 - 1)).prod := by decide
private lemma hprod_16_47 : (blk_16_47.map Prod.fst).prod < HALF_BIAS := by decide
private lemma hdot_16_47 : 2 ^ blk_16_47.length * HALF_BIAS * (denom47 * max 1 (blk_16_47.map Prod.snd).sum) < 2 ^ B := by decide

private theorem cov_16_47_s0 :
    ∀ k, 0 ≤ k → k ≤ 687 →
      (headProf18 16 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 false k ∧
      (headProf18 16 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 688 →
      checkSlice blk_16_47 denom47 0 lo hi (headProf18 16 47 false).2.1 (headProf18 16 47 true).2.1 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 16 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 false k ∧
        (headProf18 16 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_16_47 0 true k :=
    fun h1 h2 hc => checkSlice_sound blk_16_47 denom47 0 _ _ _ _ h3_16_47 hden_16_47 hprod_16_47 hdot_16_47
      h1 (by rw [hp18_16_47_s0_len.1]; exact h2) (by rw [hp18_16_47_s0_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_16_47_s0_0_163
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_164_192)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_193_216)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_217_240)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_241_264)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_265_288)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_289_312)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_313_336)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_337_360)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_361_384)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_385_408)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_409_432)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_433_456)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_457_480)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_481_504)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_505_528)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_529_552)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_553_576)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_577_603)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s0_604_654)
  exact cover_union c (mk (by decide) (by decide) slice_16_47_s0_655_687)

private theorem cov_16_47_s1 :
    ∀ k, 0 ≤ k → k ≤ 689 →
      (headProf18 16 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 false k ∧
      (headProf18 16 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 690 →
      checkSlice blk_16_47 denom47 1 lo hi (headProf18 16 47 false).2.2 (headProf18 16 47 true).2.2 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 16 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 false k ∧
        (headProf18 16 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_16_47 1 true k :=
    fun h1 h2 hc => checkSlice_sound blk_16_47 denom47 1 _ _ _ _ h3_16_47 hden_16_47 hprod_16_47 hdot_16_47
      h1 (by rw [hp18_16_47_s1_len.1]; exact h2) (by rw [hp18_16_47_s1_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_16_47_s1_0_110
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_111_157)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_158_184)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_185_208)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_209_232)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_233_256)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_257_280)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_281_304)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_305_328)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_329_352)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_353_376)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_377_400)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_401_424)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_425_448)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_449_472)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_473_496)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_497_520)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_521_544)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_545_568)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_569_593)
  have c := cover_union c (mk (by decide) (by decide) slice_16_47_s1_594_625)
  exact cover_union c (mk (by decide) (by decide) slice_16_47_s1_626_689)

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47 :
    (∀ k : Nat, 0 ≤ k → k ≤ 687 →
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 false).2.1.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 16 47).2 0 false k ∧
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.1.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 16 47).2 0 true k) ∧
    (∀ k : Nat, 0 ≤ k → k ≤ 689 →
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 false).2.2.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 16 47).2 1 false k ∧
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 true).2.2.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 16 47).2 1 true k) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.cov_16_47_s0, BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.cov_16_47_s1⟩
