import Mathlib
import Conjectures.Goldbach.BealFourBox.B015

/-
SPDX-License-Identifier: Apache-2.0
This consequence is derived from OpenAI/math (d8a83e95f2784780115951f4e26343f0de305676),
OAI.NumberTheory.Beal.Main. The proof works without any of the six upper bounds.
The accompanying modules adapt the upstream proofs to v4.36.0 and to
the public ERH dependency already checked by this project. See individual
module headers for authors, source units, and changes.
-/

theorem Conjectures.Goldbach.BealFourBox : (by
  classical
  exact
    let T := fun n t : ℕ => (fun u : ℕ => 2^u)^[n] t
    let M := T 4 500000007
    ∀ x y z a b c : ℕ, x ≤ M → y ≤ M → z ≤ M → a ≤ M → b ≤ M → c ≤ M → 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) := by
  intro _T _M x y z a b c _ _ _ _ _ _
  exact OAI.NumberTheory.Beal.conjecture x y z a b c
