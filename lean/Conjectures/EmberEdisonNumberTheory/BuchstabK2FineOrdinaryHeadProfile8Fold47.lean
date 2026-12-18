import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold19.Sound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47.SlicesS0A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47.SlicesS0A2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47.SlicesS0B
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47.SlicesS1A
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47.SlicesS1B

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

private lemma h3_8_47 : ∀ q ∈ blk_8_47, 3 ≤ q.1 := by decide
private lemma hden_8_47 : denom47 = (blk_8_47.map (fun q => q.1 - 1)).prod := by decide
private lemma hprod_8_47 : (blk_8_47.map Prod.fst).prod < HALF_BIAS := by decide
private lemma hdot_8_47 : 2 ^ blk_8_47.length * HALF_BIAS * (denom47 * max 1 (blk_8_47.map Prod.snd).sum) < 2 ^ B := by decide

private theorem cov_8_47_s0 :
    ∀ k, 0 ≤ k → k ≤ 346 →
      (headProf18 8 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 false k ∧
      (headProf18 8 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 347 →
      checkSlice blk_8_47 denom47 0 lo hi (headProf18 8 47 false).2.1 (headProf18 8 47 true).2.1 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 8 47 false).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 false k ∧
        (headProf18 8 47 true).2.1.getD k (0, 0) = evalHeadProfileAt blk_8_47 0 true k :=
    fun h1 h2 hc => checkSlice_sound blk_8_47 denom47 0 _ _ _ _ h3_8_47 hden_8_47 hprod_8_47 hdot_8_47
      h1 (by rw [hp18_8_47_s0_len.1]; exact h2) (by rw [hp18_8_47_s0_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_8_47_s0_0_86
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_87_110)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_111_134)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_135_158)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_159_170)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_171_182)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_183_194)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_195_206)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_207_230)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_231_254)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_255_278)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_279_302)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s0_303_345)
  exact cover_union c (mk (by decide) (by decide) slice_8_47_s0_346_346)

private theorem cov_8_47_s1 :
    ∀ k, 0 ≤ k → k ≤ 347 →
      (headProf18 8 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 false k ∧
      (headProf18 8 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 true k := by
  have mk : ∀ {lo hi : ℕ}, lo ≤ hi → hi < 348 →
      checkSlice blk_8_47 denom47 1 lo hi (headProf18 8 47 false).2.2 (headProf18 8 47 true).2.2 = true →
      ∀ k, lo ≤ k → k ≤ hi →
        (headProf18 8 47 false).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 false k ∧
        (headProf18 8 47 true).2.2.getD k (0, 0) = evalHeadProfileAt blk_8_47 1 true k :=
    fun h1 h2 hc => checkSlice_sound blk_8_47 denom47 1 _ _ _ _ h3_8_47 hden_8_47 hprod_8_47 hdot_8_47
      h1 (by rw [hp18_8_47_s1_len.1]; exact h2) (by rw [hp18_8_47_s1_len.2]; exact h2) hc
  have c := mk (by decide) (by decide) slice_8_47_s1_0_57
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_58_84)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_85_108)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_109_132)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_133_156)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_157_180)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_181_204)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_205_228)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_229_252)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_253_276)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_277_300)
  have c := cover_union c (mk (by decide) (by decide) slice_8_47_s1_301_346)
  exact cover_union c (mk (by decide) (by decide) slice_8_47_s1_347_347)

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile8Fold47 :
    (∀ k : Nat, 0 ≤ k → k ≤ 346 →
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.1.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 47).2 0 false k ∧
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.1.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 47).2 0 true k) ∧
    (∀ k : Nat, 0 ≤ k → k ≤ 347 →
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 false).2.2.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 47).2 1 false k ∧
      (BuchstabSwitchingK2.FiniteSlabs.headProf18 8 47 true).2.2.getD k (0, 0) =
        BuchstabSwitchingK2.FiniteSlabs.evalHeadProfileAt (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 8 47).2 1 true k) :=
  ⟨BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.cov_8_47_s0, BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarProof.cov_8_47_s1⟩
