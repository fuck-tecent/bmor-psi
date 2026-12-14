import Conjectures.EmberEdisonNumberTheory.OaiPattersonEisensteinAdditiveLargeSieve.Estimates_HuxleyResiduePoints

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 
noncomputable section
namespace CubicFirstMoment

theorem huxleyAdditiveLargeSieve_proved : HuxleyAdditiveLargeSieve := by
  refine ⟨huxleyAdditiveConstant,huxleyAdditiveConstant_pos,?_⟩
  intro Q Z hQ hZ v
  rw [huxleySieveMass_eq_points]
  exact huxley_finite_primal_bound Q Z (by linarith) (by linarith)
    (huxleyResiduePointSet Q) (huxleyResiduePointSet_reduced Q)
    (huxleyResiduePointSet_shift Q) (nonzeroNormBall Z)
    (fun n hn => (mem_nonzeroNormBall.mp hn).1) v

end CubicFirstMoment

end

end OAI
