import Mathlib
import Main
import Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/SiegelZeros/Characters/DirichletRealZeroBoundProof.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDirichletRealZeroGap : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
        (∀ a : ZMod q, (χ a).im = 0) → ∀ β : ℝ,
          (0 < β ∧ β < 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
            c ≤ (1 - β) * Real.log (q : ℝ)) := by
  classical
  refine ⟨Real.log 3 / 2, div_pos (Real.log_pos (by norm_num)) (by norm_num), ?_⟩
  intro q _ hq χ hprim _ _ β hβ
  let zeros : Set ℤ :=
    if q = 1 then {-2 * (n + 1) | (n : ℕ)}
    else if χ.Odd then {-2 * n - 1 | (n : ℕ)} else {-2 * n | (n : ℕ)}
  have hn : (β : ℂ) ∉ Int.cast '' zeros := by
    rintro ⟨m, hm, he⟩
    have hq1 : q ≠ 1 := by omega
    have hm0 : m ≤ 0 := by
      by_cases ho : χ.Odd
      · simp only [zeros, if_neg hq1, if_pos ho, Set.mem_setOf_eq] at hm
        obtain ⟨n, rfl⟩ := hm
        omega
      · simp only [zeros, if_neg hq1, if_neg ho, Set.mem_setOf_eq] at hm
        obtain ⟨n, rfl⟩ := hm
        omega
    have e : (m : ℝ) = β := by simpa using congrArg Complex.re he
    have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    exact (not_lt_of_ge (e ▸ hmR)) hβ.1
  have hs := Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis
    q χ hprim (β : ℂ) hβ.2.2 hn
  have hb : β = (1 : ℝ) / 2 := by simpa using hs
  have hlog : Real.log (3 : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  rw [hb]
  linarith
