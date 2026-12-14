import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.PrimeGap186WeightedCandidateCount :
    (∀ (S : Finset ℕ) (w : ℕ → ℝ) (W : ℝ),
      (∀ n ∈ S, 0 ≤ w n ∧ w n ≤ W) →
      let c : ℕ → ℕ := fun n =>
        (PrimeGap186.admissibleTuple.filter (fun h => (n + h).Prime)).card;
      S.sum (fun n => ((c n : ℝ) - 1) * w n) ≤
        ((S.filter (fun n => 2 ≤ c n)).card : ℝ) * (39 * W)) := by
  classical
  intro S w W hw
  dsimp only
  let c : ℕ → ℕ := fun n =>
    (PrimeGap186.admissibleTuple.filter (fun h => (n + h).Prime)).card
  change S.sum (fun n => ((c n : ℝ) - 1) * w n) ≤
    ((S.filter (fun n => 2 ≤ c n)).card : ℝ) * (39 * W)
  calc
    _ ≤ S.sum (fun n => if 2 ≤ c n then (39 : ℝ) * W else 0) := by
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases h : 2 ≤ c n
      · rw [if_pos h]
        have hcard : c n ≤ 40 := calc
          _ ≤ PrimeGap186.admissibleTuple.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 40 := PrimeGap186.admissibleTuple_card
        have hc : (c n : ℝ) ≤ 40 := by exact_mod_cast hcard
        calc
          _ ≤ (39 : ℝ) * w n := mul_le_mul_of_nonneg_right (by linarith) (hw n hn).1
          _ ≤ _ := mul_le_mul_of_nonneg_left (hw n hn).2 (by norm_num)
      · rw [if_neg h]
        have hcard : c n ≤ 1 := by omega
        have hc : (c n : ℝ) ≤ 1 := by exact_mod_cast hcard
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (hw n hn).1
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
