import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2XiRationalCandidate.lean:25-29
-/

noncomputable section
namespace WuPaper.R2Xi.RationalCandidate

/-- The candidate lower vector used by the actual sixth-gain profile. -/
def lowerH : Fin 9 → ℝ :=
  ![11133/500000, 21591/1000000, 20159/1000000, 563/31250, 3939/250000,
    6447/500000, 9961/1000000, 3841/500000, 7139/1000000]

private theorem vecCons_nonneg {n : ℕ} {x : ℝ} {v : Fin n → ℝ}
    (hx : 0 ≤ x) (hv : ∀ i, 0 ≤ v i) (i : Fin (n + 1)) :
    0 ≤ Matrix.vecCons x v i := by
  refine Fin.cases ?_ ?_ i
  · simpa only [Matrix.cons_val_zero] using hx
  · intro j
    simpa only [Matrix.cons_val_succ] using hv j

private theorem lowerH_nonneg_0 : 0 ≤ (11133 / 500000 : ℝ) := by norm_num

private theorem lowerH_nonneg_1 : 0 ≤ (21591 / 1000000 : ℝ) := by norm_num

private theorem lowerH_nonneg_2 : 0 ≤ (20159 / 1000000 : ℝ) := by norm_num

private theorem lowerH_nonneg_3 : 0 ≤ (563 / 31250 : ℝ) := by norm_num

private theorem lowerH_nonneg_4 : 0 ≤ (3939 / 250000 : ℝ) := by norm_num

private theorem lowerH_nonneg_5 : 0 ≤ (6447 / 500000 : ℝ) := by norm_num

private theorem lowerH_nonneg_6 : 0 ≤ (9961 / 1000000 : ℝ) := by norm_num

private theorem lowerH_nonneg_7 : 0 ≤ (3841 / 500000 : ℝ) := by norm_num

private theorem lowerH_nonneg_8 : 0 ≤ (7139 / 1000000 : ℝ) := by norm_num

theorem lowerH_nonneg (i : Fin 9) : 0 ≤ lowerH i := by
  exact vecCons_nonneg lowerH_nonneg_0
    (vecCons_nonneg lowerH_nonneg_1
      (vecCons_nonneg lowerH_nonneg_2
        (vecCons_nonneg lowerH_nonneg_3
          (vecCons_nonneg lowerH_nonneg_4
            (vecCons_nonneg lowerH_nonneg_5
              (vecCons_nonneg lowerH_nonneg_6
                (vecCons_nonneg lowerH_nonneg_7
                  (vecCons_nonneg lowerH_nonneg_8
                    (fun j => Fin.elim0 j))))))))) i

theorem lowerH_eq_0 : lowerH 0 = (11133 / 500000 : ℝ) := rfl

theorem lowerH_eq_1 : lowerH 1 = (21591 / 1000000 : ℝ) := rfl

theorem lowerH_eq_2 : lowerH 2 = (20159 / 1000000 : ℝ) := rfl

theorem lowerH_eq_3 : lowerH 3 = (563 / 31250 : ℝ) := rfl

theorem lowerH_eq_4 : lowerH 4 = (3939 / 250000 : ℝ) := rfl

theorem lowerH_eq_5 : lowerH 5 = (6447 / 500000 : ℝ) := rfl

theorem lowerH_eq_6 : lowerH 6 = (9961 / 1000000 : ℝ) := rfl

theorem lowerH_eq_7 : lowerH 7 = (3841 / 500000 : ℝ) := rfl

theorem lowerH_eq_8 : lowerH 8 = (7139 / 1000000 : ℝ) := rfl

end WuPaper.R2Xi.RationalCandidate
