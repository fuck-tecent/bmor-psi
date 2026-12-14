import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part090Split
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part099ProbesMain
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part104Reduction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part113FiniteObstruction

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Dependencies are listed in the accompanying modules.
-/
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from OAI.NumberTheory.ABC.Main, abc.variants.lt_constant_mul.
The proof uses the rational reduction and the finite obstruction
in the accompanying modules. The frozen statement inlines the radical.
-/

open OAI.NumberTheory.ABC

theorem Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul : (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ (ε : ℝ) (hε : 0 < ε), ∃ K,
        ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        c < K * (radical <| a * b * c : ℝ)^(1 + ε)) := by
  classical
  intro radical ε hε
  obtain ⟨K, _, bound⟩ := Rational.reduction finite_obstruction ε hε
  refine ⟨K + 1, ?_⟩
  intro a b c ha hb hc hp hs
  have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  rw [← hs, Nat.coprime_self_add_right] at hac
  have hR : 0 < (radical (a * b * c) : ℝ) :=
    Nat.cast_pos.mpr (Rational.Probes.radical_pos _)
  exact lt_of_le_of_lt (bound a b c ha hb hc hs hac)
    (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hR _))
