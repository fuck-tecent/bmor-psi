import Mathlib
import Conjectures.EmberEdisonNumberTheory.TauCetiKroneckerCharacter.NumberTheory_LegendreSymbol_KroneckerSymbol

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of TauCetiProject.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/LegendreSymbol/KroneckerSymbol.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.TauCetiKroneckerCharacter : (∀ D : ℤ, (D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) → D ≠ 0 →
          ∃ χ : DirichletCharacter ℤ D.natAbs,
            (∀ x : ZMod D.natAbs, χ x = 0 ∨ χ x = 1 ∨ χ x = -1) ∧
            χ (-1) = D.sign ∧ χ 2 = ZMod.χ₈ (D : ZMod 8) ∧
            (∀ b : ℕ, Odd b → χ (b : ZMod D.natAbs) = jacobiSym D b)) := by
  intro D hD hD₀
  let χ := TauCeti.kroneckerChar ℤ D hD hD₀
  refine ⟨χ, fun x => TauCeti.kroneckerChar_isQuadratic (R := ℤ) hD hD₀ x,
    TauCeti.kroneckerChar_neg_one (R := ℤ) hD hD₀, ?_, ?_⟩
  · change TauCeti.kroneckerChar ℤ D hD hD₀ ((2 : ℕ) : ZMod D.natAbs) = _
    rw [TauCeti.kroneckerChar_natCast]
    change TauCeti.kroneckerSym D (2 : ℤ) = ZMod.χ₈ (D : ZMod 8)
    exact TauCeti.kroneckerSym_two_right D
  · intro b hb
    change TauCeti.kroneckerChar ℤ D hD hD₀ (b : ZMod D.natAbs) = _
    rw [TauCeti.kroneckerChar_natCast, TauCeti.kroneckerSym_eq_jacobiSym D hb] <;> rfl
