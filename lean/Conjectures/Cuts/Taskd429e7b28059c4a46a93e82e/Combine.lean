import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LargeBound
import Conjectures.Cuts.Cut450ccb0ec0320542fe5124c2
import Conjectures.Cuts.Cut0fc625cdbbf23000954cc8be
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b

/-! Transfer the prime-modulus estimates to all moduli. The extra logarithm
in the small odd cases pays for the powers of two when doubling a modulus. -/
namespace PrimeAP

theorem combine_bounds
    (large : ∀ q : ℕ, 51 < q → q ≤ 105 → q.Prime → ready q)
    (prime : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3))
    (power : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 → (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3))
    (mixed : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → (¬∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ (0 : ℕ) < x8 ∧ x1 = x7 ^ x8) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3))
    (four : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)))
    (odd : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3))) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x9 ∈ Finset.range (x3 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) := by
  intro q a n hq hle ha hc hn
  rcases Nat.even_or_odd q with h | h
  · exact Conjectures.Cuts.Cut450ccb0ec0320542fe5124c2
      Conjectures.Cuts.Task337d615f8aa953b0dd273b3b
      (Conjectures.Cuts.Cut0fc625cdbbf23000954cc8be prime power mixed)
      four q a n hq hle h ha hc hn
  by_cases hp : q.Prime
  · by_cases hs : q ≤ 51
    · have hl : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      exact (prime q a n hq hs h hp ha hc hn).trans (sub_le_self _ hl)
    exact bound (large q (by omega) hle hp) hq hle hp ha hc hn
  exact odd q a n hq hle h hp ha hc hn

end PrimeAP
