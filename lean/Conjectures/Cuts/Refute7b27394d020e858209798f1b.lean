import Mathlib
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Diagonal
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Total

/-!
For k = 33, the proposed cover needs at least 5904 colors.
The sieve gives a certified upper bound of 11605964 on the number
of lit cells. These bounds contradict the square budget.
-/

open GoldbachBoard

theorem Conjectures.Cuts.Refute7b27394d020e858209798f1b : ¬ (by
  classical
  exact
    ∀ k : ℕ, 24 ≤ k →
      ∀ n : ℕ, 2^k ≤ n → n < 2^(k+1) → Even n →
        let B : ℕ := 3 * 2^(k/2+1)
        let H : ℕ := 2^k / (2*B)
        let T := ((Finset.range H) ×ˢ (Finset.range B)).filter
          (fun x => Nat.Prime (x.1*B+x.2) ∧ Nat.Prime (n-(x.1*B+x.2)))
        T.Nonempty ∧ ∃ d : ℕ, d^2 ≤ 3*T.card ∧
          ∃ c : ℕ × ℕ → ℕ, (∀ x ∈ T, c x < d) ∧
            ∀ x ∈ T, ∀ y ∈ T, c x = c y →
              (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∨ (y.1 ≤ x.1 ∧ y.2 ≤ x.2)) := by
  intro h
  have hbase := h 33 (by decide +kernel) 13679709952
    (by decide +kernel) (by decide +kernel) ⟨6839854976, by decide +kernel⟩
  dsimp only at hbase
  rw [show (3 : ℕ) * 2^(33/2+1) = 393216 by decide +kernel,
    show (2 : ℕ)^33 / (2*393216) = 10922 by decide +kernel] at hbase
  obtain ⟨_, d, hd, c, hc, hc'⟩ := hbase
  have ht : 5904 ≤ d := color_lower diagonal c hc hc'
  have hz : 5904 ^ 2 ≤ 3 * 11605964 :=
    (Nat.pow_le_pow_left ht 2).trans (hd.trans (Nat.mul_le_mul_left 3 lit_bound))
  exact (by decide +kernel : ¬ 5904 ^ 2 ≤ 3 * 11605964) hz
