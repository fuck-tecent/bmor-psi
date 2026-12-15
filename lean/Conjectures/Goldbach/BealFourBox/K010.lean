import Mathlib
import Conjectures.Goldbach.BealFourBox.K000
import Conjectures.Goldbach.BealFourBox.K006
import Conjectures.Goldbach.BealFourBox.K007
import Conjectures.Goldbach.BealFourBox.K008
import Conjectures.Goldbach.BealFourBox.K009
import Conjectures.Goldbach.BealFourBox.K012
import Conjectures.Goldbach.BealFourBox.K014

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Klein.Signature347
section
namespace OAI.NumberTheory.Beal.Klein
theorem finite347 : HeightExclusion := by
  have := physicalTheory
  have := geometryTheory
  intro u v z eqn hu hv hz gcd ub vb zb
  exact Elimination.conclude Sieve.boxGoal (Initial.candidateGoal Sieve.siftGoal)
    Elimination.verified ⟨u, v, z, eqn, hu, hv, hz, gcd, ub, vb, zb⟩
end OAI.NumberTheory.Beal.Klein
end
