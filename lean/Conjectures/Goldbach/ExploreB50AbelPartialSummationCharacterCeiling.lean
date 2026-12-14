import Mathlib

namespace Conjectures.Goldbach.ExploreB50AbelPartialSummationCharacterCeilingAux

theorem abel (S w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hS0 : S 0 = 0) :
    ∀ N : ℕ, 1 ≤ N → (∀ n ∈ Finset.Icc 1 N, |S n| ≤ B) →
      (∀ n ∈ Finset.Icc 1 (N - 1), w (n + 1) ≤ w n) →
      |Finset.sum (Finset.Icc 1 N) (fun n => w n * (S n - S (n - 1))) - w N * S N| ≤
        B * (w 1 - w N) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro _ _
    simp [hS0]
  | succ k hk ih =>
    intro hS hw
    have ih' := ih (fun n hn => hS n (by rw [Finset.mem_Icc] at hn ⊢; omega))
      (fun n hn => hw n (by rw [Finset.mem_Icc] at hn ⊢; omega))
    have hSk : |S k| ≤ B := hS k (by rw [Finset.mem_Icc]; omega)
    have hwk : w (k + 1) ≤ w k := hw k (by rw [Finset.mem_Icc]; omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e1 : k + 1 - 1 = k := by omega
    rw [e1]
    generalize Finset.sum (Finset.Icc 1 k) (fun n => w n * (S n - S (n - 1))) = T at ih' ⊢
    have e2 : T + w (k + 1) * (S (k + 1) - S k) - w (k + 1) * S (k + 1) =
        (T - w k * S k) + (w k - w (k + 1)) * S k := by ring
    rw [e2]
    have h1 : |(w k - w (k + 1)) * S k| = (w k - w (k + 1)) * |S k| := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left hSk (by linarith : (0 : ℝ) ≤ w k - w (k + 1))
    have h3 := abs_le.mp ih'
    have h4 := abs_le.mp (le_of_eq h1)
    have h5 : |(w k - w (k + 1)) * S k| ≤ (w k - w (k + 1)) * B := by linarith
    have h6 := abs_le.mp h5
    rw [abs_le]
    constructor <;> nlinarith [h3.1, h3.2, h6.1, h6.2]

end Conjectures.Goldbach.ExploreB50AbelPartialSummationCharacterCeilingAux

theorem Conjectures.Goldbach.ExploreB50AbelPartialSummationCharacterCeiling : (letI := Classical.propDecidable;
∀ (N : ℕ) (S w : ℕ → ℝ) (B : ℝ),
  1 ≤ N → 0 ≤ B → S 0 = 0 →
  (∀ n ∈ Finset.Icc 1 N, |S n| ≤ B) →
  (0 ≤ w N) →
  (∀ n ∈ Finset.Icc 1 (N - 1), w (n + 1) ≤ w n) →
  |Finset.sum (Finset.Icc 1 N) (fun n => w n * (S n - S (n - 1)))| ≤ B * w 1) := by
  intro N S w B hN hB hS0 hS hwN hw
  have h := Conjectures.Goldbach.ExploreB50AbelPartialSummationCharacterCeilingAux.abel S w B hB hS0 N hN hS hw
  have hSN : |S N| ≤ B := hS N (by rw [Finset.mem_Icc]; omega)
  have h3 : |w N * S N| ≤ w N * B := by
    rw [abs_mul, abs_of_nonneg hwN]
    exact mul_le_mul_of_nonneg_left hSN hwN
  have h4 := abs_le.mp h
  have h5 := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
