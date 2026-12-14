import Conjectures.Goldbach.Anon03Double.Outer
import Conjectures.Goldbach.Anon03Double.One
import Conjectures.Goldbach.Anon03Double.Two
import Conjectures.Goldbach.Anon03Double.Combine
import Conjectures.Goldbach.Anon03Single.AsOne
import Conjectures.Goldbach.Anon03Single.AsTwo
import Conjectures.Goldbach.Anon03Single.AsCombine

/-!
SPDX-License-Identifier: Apache-2.0

First use single-variable cancellation when the first integer is typical.
For the second piece, translate the progression and apply positive-shift
cancellation with a weight detecting the failure of the first test.
The two exceptional sets are sieved together, excluding two residues at
every usable prime. All estimates use the same ambient multiple of the shift.
-/

theorem Conjectures.Goldbach.Anon03Double : (by
  classical
  exact
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ B D ε : ℝ, 0 < B → 0 < D → 0 < ε → ε < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ X a H h q b : ℕ, N ≤ X → X ≤ a → a+H ≤ 2*X → (X : ℝ)/(Real.log X)^D ≤ H →
    1 ≤ h → (h : ℝ) ≤ (Real.log X)^B → 1 ≤ q → (q : ℝ) ≤ (Real.log X)^B →
    ‖∑ n ∈ (Finset.Ico a (a+H)).filter (fun n => n % q = b % q), (((l n : ℂ)) * (l (n+h) : ℂ))‖ ≤ C * ((H : ℝ)/q) * (Real.log X)^(-1+ε)) := by
  exact ADouble.outer
    (ASingle.TI.combine ASingle.TI.typeOne ASingle.TI.typeTwo)
    (fun k₀ => ADouble.TI.combine k₀ ADouble.TI.typeOne ADouble.TI.typeTwo)
