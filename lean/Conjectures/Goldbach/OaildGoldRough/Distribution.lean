import Conjectures.Goldbach.OaildGoldRough.Cells
import Conjectures.Goldbach.OaildGoldRough.FI.APClosure

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, FouvryIwaniec1983GoldbachUpperBound34over9
and logtrusoul's Dyadic2kLitHighModulusGhClosure and Dyadic2kLitRiNarrowStripSieve.
The residue is L and the summation endpoint may be smaller. -/

noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

open ArithmeticFunction
open private FIGold.mass_saving FIGold.above_eq from Conjectures.Goldbach.OaildGoldRough.FI.APClosure
variable (e : Edge)
private lemma progression_eq_tuples {H L r : ℕ} (hLH : L ≤ H) (hr : Nat.Coprime L r) :
    err (e.atN L) L r = 2 * pairSum e H L r - quadSum e H L r + hbMass (e.atN L) r := by
  have he : err (e.atN L) L r = centered e L r vonMangoldt + hbMass (e.atN L) r := by
    unfold err centered apKernel hbKernel hbMass
    simp only [ite_eq_left hr, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← sum_filter, filter_filter, ← sum_mul, div_eq_mul_inv]
    ring
  rw [he]
  congr 1
  unfold pairSum quadSum centered
  dsimp only
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hnH := (mem_Ico.mp (mem_filter.mp hn).1).2.le.trans ((e.le L).trans hLH)
  rw [vonMangoldt_eq_hbTwo_sqrt hnH]
  simp only [hbTwo, sub_apply, add_apply]
  ring

private lemma center_zero {L r : ℕ} {F : ArithmeticFunction ℝ} (hr : ¬ Nat.Coprime L r) :
    centered e L r F = 0 := by
  unfold centered
  refine sum_eq_zero fun n _ => ?_
  rw [apKernel, ite_eq_right hr, mul_zero]

private lemma weighted_eq_tuples {H L : ℕ} (hLH : L ≤ H) (T : Finset ℕ) (c : ℕ → ℝ) :
    weightedError (T.filter (fun r => Nat.Coprime L r)) c (err (e.atN L) L) =
      2 * weightedError T c (pairSum e H L) - weightedError T c (quadSum e H L) +
        weightedError (T.filter (fun r => Nat.Coprime L r)) c (hbMass (e.atN L)) := by
  unfold weightedError
  rw [sum_filter, sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : Nat.Coprime L r
  · rw [ite_eq_left h, ite_eq_left h, progression_eq_tuples e hLH h]
    ring
  · have hp : pairSum e H L r = 0 := center_zero e h
    have hq : quadSum e H L r = 0 := center_zero e h
    rw [ite_eq_right h, ite_eq_right h, hp, hq]
    ring


theorem high_bound (hc : APCommon) : DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        APSplit J k c →
      |weightedError (largeMods k L) c (err (e.atN L) L)| ≤ ε * scale k := by
  obtain ⟨hp,hq⟩ := tuples e hc
  intro hg J ε hε
  have he : 0 < ε / 5 := by positivity
  filter_upwards [hp hg J _ he, hq hg J _ he, FIGold.mass_saving hg J he, small_bound e hg J _ he,
    edge_ge] with k h₂ h₄ hm hlo hk
  intro L hL hl hu c hc
  let H : ℕ := 2 ^ k
  let T := highModuliAbove (49999 / 100000) k
  let S := T.filter (fun r => Nat.Coprime L r)
  let R := (largeMods k L).filter (fun r => ¬ hbT k < r)
  have hs : S ⊆ Ioc 0 (e.atN L) := by
    intro r hr
    have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hI.1, hI.2.trans (hk L hl e).2⟩
  have hpair : |weightedError T c (pairSum e H L)| ≤ ε / 5 * scale k := h₂ L hL hl hu c hc
  have hquad : |weightedError T c (quadSum e H L)| ≤ ε / 5 * scale k := h₄ L hL hl hu c hc
  have hmass : |weightedError S c (hbMass (e.atN L))| ≤ ε / 5 * scale k := by
    exact hm _ (e.even L) (hk L hl e).1 ((e.le L).trans hu) S c hs
      (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 (mem_filter.mp hr).1))
  have hlow : |weightedError R c (err (e.atN L) L)| ≤ ε / 5 * scale k := by
    refine hlo L hL hl hu R c ?_ ?_
    · intro r hr
      obtain ⟨hlarge, ht⟩ := mem_filter.mp hr
      obtain ⟨hhigh, hcop⟩ := mem_filter.mp hlarge
      obtain ⟨hI, ho⟩ := mem_filter.mp hhigh
      exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hI).1, ho, hcop, le_of_not_gt ht⟩
    · exact fun r hr => hc.1 r (mem_filter.mp (mem_filter.mp hr).1).1
  have hdecomp : weightedError (largeMods k L) c (err (e.atN L) L) =
      weightedError S c (err (e.atN L) L) + weightedError R c (err (e.atN L) L) := by
    have h := sum_filter_add_sum_filter_not (largeMods k L) (fun r => hbT k < r)
      (fun r => c r * err (e.atN L) L r)
    rw [FIGold.above_eq] at h
    exact h.symm
  dsimp only [S] at hdecomp
  rw [weighted_eq_tuples e hu T c] at hdecomp
  rw [hdecomp, abs_le]
  rw [abs_le] at hpair hquad hmass hlow
  dsimp only [S, H] at hpair hquad hmass
  constructor <;> linarith only [hpair.1, hpair.2, hquad.1, hquad.2, hmass.1, hmass.2,
    hlow.1, hlow.2]

end OaildInterior
