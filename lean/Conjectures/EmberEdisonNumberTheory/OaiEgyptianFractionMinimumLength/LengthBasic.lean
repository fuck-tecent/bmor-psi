import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionMinimumLength.Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337

 
theorem egyptianLength_le_of_expansion {a b k : ℕ}
    (h : ∃ n : Fin k → ℕ, IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n) :
    egyptianLength a b ≤ k := by
  exact csInf_le' h

 
theorem egyptianLength_attained_of_exists {a b : ℕ}
    (h : ∃ k : ℕ, ∃ n : Fin k → ℕ,
      IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n) :
    ∃ n : Fin (egyptianLength a b) → ℕ,
      IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n := by
  change sInf (egyptianLengths a b) ∈ egyptianLengths a b
  exact Nat.sInf_mem (show (egyptianLengths a b).Nonempty from h)

 
theorem egyptianLength_le_max {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    egyptianLength a b ≤ maxEgyptianLength b := by
  unfold maxEgyptianLength
  simpa only [ite_eq_left ha] using
    (Finset.le_sup (f := fun a => if 1 ≤ a then egyptianLength a b else 0)
      (Finset.mem_range.mpr hab))

 
theorem maxEgyptianLength_le_of_bound {b K : ℕ}
    (h : ∀ a : ℕ, 1 ≤ a → a < b → egyptianLength a b ≤ K) :
    maxEgyptianLength b ≤ K := by
  unfold maxEgyptianLength
  apply Finset.sup_le
  intro a ha
  split_ifs with ha'
  · exact h a ha' (Finset.mem_range.mp ha)
  · exact Nat.zero_le K

end Problem337

end

end OAI
