import Conjectures.Erdos.P398.Weight
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! Prime-by-prime accounting for the two signed rational points. -/

namespace Brocard.FiberCalc

open Finset Real Brocard.Kernel
noncomputable section

/-- On a factorial the first Legendre quotient is exact at small multiplicity.
For the complementary primes it already guarantees the zero-loss range.
We account for removing the factor 4 even at p = 2. -/
lemma first_quotient {U V n p : ℕ} (hn : 49152 ≤ n) (hp : p.Prime)
    (hu : 0 < U) (hv : 0 < V) (he : 4 * (U*V) = n.factorial) :
    12 ≤ U.factorization p + V.factorization p ∨
    U.factorization p + V.factorization p = n/p := by
  have hx : n.factorial.factorization p =
      Nat.factorization 4 p + (U.factorization p + V.factorization p) := by
    rw [← he, Nat.factorization_mul (by decide) (Nat.mul_pos hu hv).ne',
      Nat.factorization_mul hu.ne' hv.ne']
    rfl
  by_cases h : 14 ≤ n / p
  · left
    have hp2 := hp.two_le
    have lo : (p*(n/p)).factorial.factorization p ≤ n.factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul hp] at lo
    have ub : Nat.factorization 4 p ≤ 2 :=
      Nat.factorization_le_of_le_pow (by nlinarith [hp2])
    omega
  · right
    have h' : n < 14 * p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
    have p14 : 14 ≤ p := by omega
    have h2 : n < p^2 := by nlinarith only [h', Nat.mul_le_mul_right p p14]
    have hd : ¬p ∣ 4 := fun bad => by have := Nat.le_of_dvd (by decide : 0 < 4) bad; omega
    have hl : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) h2
    rw [Nat.factorization_factorial hp hl, Nat.factorization_eq_zero_of_not_dvd hd] at hx
    have single : Ico 1 2 = ({1}:Finset ℕ) := by decide
    simpa [single] using hx.symm


end
end Brocard.FiberCalc
