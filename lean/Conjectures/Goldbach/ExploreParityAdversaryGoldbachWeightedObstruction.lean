import Mathlib

theorem Conjectures.Goldbach.ExploreParityAdversaryGoldbachWeightedObstruction : (letI := Classical.propDecidable;
∀ (N : ℕ) (S : Finset ℕ) (w : ℕ → ℝ),
  4 ≤ N →
  (∀ n ∈ S, 2 ≤ n ∧ n ≤ 2 * N - 2) →
  (∀ n ∈ S, ¬ Nat.Prime n → w n ≤ 0) →
  let liouville : ℕ → ℝ := fun n => ((-1 : ℝ) ^ n.primeFactorsList.length);
  (∑ n ∈ S, w n) ≤ -(∑ n ∈ S, w n * liouville n) ∧
  (∑ n ∈ S, w n) ≤ |∑ n ∈ S, w n * liouville n|) := by
  intro N S w _hN _hRange hNonPrime
  let L : ℕ → ℝ := fun n => (-1 : ℝ) ^ n.primeFactorsList.length
  have hsign : ∀ k : ℕ, (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
    intro k
    induction k with
    | zero => exact Or.inl (by norm_num)
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [h] <;> norm_num
  have hL_cases : ∀ n, L n = 1 ∨ L n = -1 := fun n =>
    hsign n.primeFactorsList.length
  have hpoint : ∀ n ∈ S, w n ≤ -(w n * L n) := by
    intro n hn
    by_cases hp : Nat.Prime n
    · have hlen : n.primeFactorsList.length = 1 := by
        rw [Nat.primeFactorsList_prime hp]
        rfl
      have hL : L n = -1 := by
        change (-1 : ℝ) ^ n.primeFactorsList.length = -1
        rw [hlen]
        norm_num
      rw [hL]
      linarith
    · have hw : w n ≤ 0 := hNonPrime n hn hp
      rcases hL_cases n with hL | hL
      · rw [hL]
        linarith
      · rw [hL]
        linarith
  have hsum : ∑ n ∈ S, w n ≤ ∑ n ∈ S, -(w n * L n) :=
    Finset.sum_le_sum hpoint
  have hneg : ∑ n ∈ S, -(w n * L n) = -(∑ n ∈ S, w n * L n) :=
    Finset.sum_neg_distrib (fun n => w n * L n)
  have hfirst : ∑ n ∈ S, w n ≤ -(∑ n ∈ S, w n * L n) :=
    hsum.trans_eq hneg
  exact ⟨hfirst, hfirst.trans (neg_le_abs _)⟩
