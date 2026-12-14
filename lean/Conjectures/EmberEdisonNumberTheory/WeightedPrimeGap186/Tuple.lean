import Mathlib

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/tree/61340d0b74163003b32756bb16e91d9209a5e330
-/

namespace PrimeGap186

def admissibleTuple : Finset ℕ :=
  {0, 2, 6, 12, 20, 26, 30, 32, 36, 42, 48, 50, 56, 60, 68, 72, 78, 86, 90, 92,
    98, 102, 110, 116, 120, 126, 132, 138, 140, 146, 152, 156, 158, 162,
    168, 170, 176, 180, 182, 186}

theorem admissibleTuple_card : admissibleTuple.card = 40 := rfl

theorem admissibleTuple_diameter :
    admissibleTuple.max' (by decide) - admissibleTuple.min' (by decide) = 186 := by
  norm_num [admissibleTuple]

theorem admissibleTuple_admissible (p : ℕ) (hp : p.Prime) :
    ∃ a ∈ Finset.range p, a ∉ admissibleTuple.image (· % p) := by
  by_cases h : p < 41
  · interval_cases p <;> first
      | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨3, by decide, by decide⟩
      | exact ⟨4, by decide, by decide⟩
      | exact ⟨5, by decide, by decide⟩
      | exact ⟨7, by decide, by decide⟩
      | exact ⟨8, by decide, by decide⟩
      | exact ⟨9, by decide, by decide⟩
      | exact ⟨11, by decide, by decide⟩
      | exact ⟨16, by decide, by decide⟩
  · apply Finset.exists_mem_notMem_of_card_lt_card
    exact Finset.card_image_le.trans_lt
      (by simpa [admissibleTuple_card] using (show 40 < p by omega))

end PrimeGap186
