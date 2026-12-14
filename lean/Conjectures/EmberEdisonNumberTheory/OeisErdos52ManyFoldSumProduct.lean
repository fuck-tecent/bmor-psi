import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos52ManyFoldSumProduct.Erdos52

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/erdos52/Erdos52.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos52ManyFoldSumProduct : (by
  classical
  exact
    let foldSizes := fun (A : Finset ℤ) (m : ℕ) =>
      let choices := Fintype.piFinset (fun _ : Fin m => A)
      max (choices.image (fun x => ∑ i, x i)).card (choices.image (fun x => ∏ i, x i)).card
    (∀ (m n : ℕ), 2 ≤ m → ∀ (A : Finset ℤ), A.Nonempty →
        (A.card : ℝ) ^ ((m : ℝ) - 1 / (n + 1)) ≤
          ((fun y : ℕ => 2 ^ y)^[9] (10 ^ 9 * m ^ 4 * (n + 1) ^ 2 + 2) : ℝ) * foldSizes A m) →
    ∀ (m : ℕ), 2 ≤ m → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ, A.Nonempty →
        C * (A.card : ℝ) ^ ((m : ℝ) - ε) ≤ foldSizes A m) := by
  classical
  intro foldSizes discrete m hm ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let Cn : ℕ := (fun y : ℕ => 2 ^ y)^[9] (10 ^ 9 * m ^ 4 * (n + 1) ^ 2 + 2)
  have tower_positive (k x : ℕ) (hx : 0 < x) : 0 < (fun y : ℕ => 2 ^ y)^[k] x := by
    induction k with
    | zero => exact hx
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact pow_pos (by decide) _
  have hc : 0 < (Cn : ℝ) := by
    exact_mod_cast tower_positive 9 _ (by omega)
  refine ⟨1 / (Cn : ℝ), by positivity, ?_⟩
  intro A hA
  have hA1 : 1 ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hn' : (1 : ℝ) / (n + 1) < ε := by
    simpa only [Nat.cast_add, Nat.cast_one] using hn
  have hpow : (A.card : ℝ) ^ ((m : ℝ) - ε) ≤
      (A.card : ℝ) ^ ((m : ℝ) - 1 / (n + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
  rw [mul_comm (foldSizes A m : ℝ) (Cn : ℝ)]
  exact hpow.trans (discrete m n hm A hA)
