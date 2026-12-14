import Conjectures.Tfc.Tf086SmoothTests.Physical
import Conjectures.Tfc.Tf086SmoothTests.Transport
import Conjectures.Tfc.Tf086SmoothTests.Upstream.Bubble
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Filter Topology Real
open Tf086LocalProof TF086compact TF086transfer DotSpherical
noncomputable section
namespace Tf086Main

theorem calibration (h : X → ℝ) (hr : ℝ → ℝ) (hh : Espace h)
    (hm : Measurable hr) (hrep : ∀ᵐ x, h x = hr ‖x‖) :
    Integrable (E (ampl hr)) ν ∧
    J physicalKappa h = (∫ x, Real.log ‖x‖ * h x ^ 2) -
      (mellinConst * (∫ x, h x ^ 2) + (∫ z, E (ampl hr) z ∂ν))/2 := by
  obtain ⟨D,hd⟩ := physical_formula physicalKappa
  have hb := trialBubble_admissible
  have hrb : ∀ᵐ x, trialBubble x = trialProfile ‖x‖ := .of_forall trialBubble_profile
  have hmb : Measurable trialProfile := by
    unfold trialProfile bubbleProfile
    fun_prop
  have he := (hd trialBubble trialProfile hb.1 hmb hrb).2
  have hmass : (∫ x, trialBubble x ^ 2) = 1 := hb.2.2.1
  have hlog := (weighted trialBubble trialProfile Real.log hrb).1
  simp only [Real.log_exp] at hlog
  rw [J_eq hb.1, ← trialBubble_exact, trialValue,hmass,← hlog] at he
  have hD : D = -mellinConst/2 := by linarith only [he]
  obtain ⟨heint,hval⟩ := hd h hr hh hm hrep
  refine ⟨heint,?_⟩
  rw [hval,hD]
  ring
end Tf086Main
