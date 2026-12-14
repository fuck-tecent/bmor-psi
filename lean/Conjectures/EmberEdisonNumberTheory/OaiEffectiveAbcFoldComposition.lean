import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldComposition.Fold.PaddedPath

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/CongruentTransport.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldComposition : (by
  classical
  exact ∀ {G I ι : Type} [Mul G] [Fintype ι] (P : OAI.NumberTheory.ABC.Decoder.PacketSys G) (m : I → ℕ)
      (x y z : Option I → ι → G) (h k : Option I → ℝ) (l l' : ℝ),
    (∃ R : Option I → Matrix ι ι ℤ, (∀ i, OAI.NumberTheory.ABC.Transport.Good P (x i) (y i) (R i) (h i) l) ∧
      ∀ i, OAI.NumberTheory.ABC.Transport.red (m i) (R (some i)) = OAI.NumberTheory.ABC.Transport.red (m i) (R none)) →
    (∃ R : Option I → Matrix ι ι ℤ, (∀ i, OAI.NumberTheory.ABC.Transport.Good P (y i) (z i) (R i) (k i) l') ∧
      ∀ i, OAI.NumberTheory.ABC.Transport.red (m i) (R (some i)) = OAI.NumberTheory.ABC.Transport.red (m i) (R none)) →
    ∃ R : Option I → Matrix ι ι ℤ, (∀ i, OAI.NumberTheory.ABC.Transport.Good P (x i) (z i) (R i) (h i + k i) (l + l')) ∧
      ∀ i, OAI.NumberTheory.ABC.Transport.red (m i) (R (some i)) = OAI.NumberTheory.ABC.Transport.red (m i) (R none)) := by
  intro G I ι _ _ P m x y z h k l l' a b
  exact OAI.NumberTheory.ABC.Effective.Fold.FamilyTrip.trans (P := P) (m := m)
    (x := x) (y := y) (z := z) (h := h) (k := k) a b
