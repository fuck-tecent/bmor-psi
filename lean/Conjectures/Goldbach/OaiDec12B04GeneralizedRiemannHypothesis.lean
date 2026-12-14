import Mathlib
import Main

/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0

Statement from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean.
The Goldbach task inlines the set of trivial zeros.
Independent proof for v4.36.0 using the verified Main library and
Mathlib's nonpositive-real-part classification.
-/


theorem Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis : (by
  classical
  exact
    let trivialZeros : ∀ {q : ℕ}, DirichletCharacter ℂ q → Set ℤ := fun {q : ℕ} (χ : DirichletCharacter ℂ q) => if q = 1 then {-2 * (n + 1) | (n : ℕ) } else if χ.Odd then { -2 * n - 1 | (n : ℕ) } else { - 2 * n | (n : ℕ) }
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
        (hs_nontrivial : s ∉ Int.cast '' trivialZeros χ), s.re = 1 / 2) := by
  classical
  intro T q _ χ hp s hs hn
  apply LFunction_eq_zero_re q χ s _ _ hs
  · by_contra! h
    apply hn
    by_cases hq : q = 1
    · subst q
      rw [DirichletCharacter.LFunction_modOne_eq] at hs
      obtain ⟨n,he⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hs
      refine ⟨-2 * ((n:ℤ) + 1), ?_, ?_⟩
      · simp only [T,ite_eq_left rfl]
        exact ⟨n,rfl⟩
      · push_cast; exact he.symm
    have hg := ((DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hp h).mp hs).1
    rcases χ.even_or_odd with he|ho
    · obtain ⟨n,hh⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_even he).mp hg
      refine ⟨-2 * (n:ℤ), ?_, ?_⟩
      · simp only [T,ite_eq_right hq,ite_eq_right he.not_odd]
        exact ⟨n,rfl⟩
      · push_cast; rw [hh]; ring
    · obtain ⟨n,hh⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd ho).mp hg
      refine ⟨-2 * (n:ℤ) - 1, ?_, ?_⟩
      · simp only [T,ite_eq_right hq,ite_eq_left ho]
        exact ⟨n,rfl⟩
      · push_cast; linear_combination -hh
  · by_contra! h
    by_cases hq : q = 1
    · subst q
      rw [DirichletCharacter.LFunction_modOne_eq] at hs
      exact riemannZeta_ne_zero_of_one_le_re h hs
    have hc : χ ≠ 1 := by
      intro hc
      apply hq
      unfold DirichletCharacter.IsPrimitive at hp
      rw [hc, DirichletCharacter.conductor_one] at hp
      exact hp.symm
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hc) h hs
