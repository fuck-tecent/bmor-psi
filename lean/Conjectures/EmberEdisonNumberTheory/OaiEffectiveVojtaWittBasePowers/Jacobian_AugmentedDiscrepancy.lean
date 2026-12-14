import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

variable {ι : Type}

 
def sizes (H : ℝ) (z : ι → ℤ) : ι → ℝ := fun i => log (z i) / H

 
def lastWeight (p s : ℕ) : ℕ := p ^ (s - 1)

 
def basePower (p s : ℕ) [NeZero s] (i : ι) : WP ι s (ZMod p) := X (i, 0) ^ lastWeight p s

 
def center (p s : ℕ) [Fact p.Prime] (z : ι → ℤ) (i : ι) : W p s (ZMod p) := z i

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
