import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291SteinerbergerCriterion.Criterion

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of 8xp4jtb47i5h.
https://github.com/8xp4jtb47i5h/erdos291-lean/blob/15c8d6a0caa0a09f4bc324d0c4a33d4f33aa1aed/E291/Proof.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291SteinerbergerCriterion : (∀ n p : ℕ, p.Prime → p ≤ n →
  let L := (Finset.Icc 1 n).lcm (fun i => i)
  let a := ∑ i ∈ Finset.Icc 1 n, L / i
  let k := n / p ^ Nat.log p n
  p ∣ Nat.gcd a L ↔ (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num) := by
  intro n p hp hpn
  exact EmberEdison.WuYan.Steinerberger.steinerberger n p hp hpn
