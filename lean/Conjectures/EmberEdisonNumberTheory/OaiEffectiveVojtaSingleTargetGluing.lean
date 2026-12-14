import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_GluingSeed
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Obstruction_JetAgreement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSingleTargetGluing.Jacobian_SingleTargetGluing

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSingleTargetGluing :
    (OAI.NumberTheory.EffectiveVojta.Obstruction.NoJetAgreement → OAI.NumberTheory.EffectiveVojta.Jacobian.NoSeed) := by
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.noSeed_of_noJetAgreement
