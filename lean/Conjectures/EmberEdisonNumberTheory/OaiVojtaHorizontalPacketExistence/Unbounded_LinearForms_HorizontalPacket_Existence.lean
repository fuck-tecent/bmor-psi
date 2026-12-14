import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalMaskShape.Unbounded_LinearForms_HorizontalPacket_Robustness
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_PolynomialTranslates
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_Realization
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_Decoding

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Filter

 
theorem robustPacketExistence : RobustPacketExistence := by
  intro d s _ _ B _ a ha ha'
  filter_upwards [eventually_ge_atTop (d^3)] with q hq
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : OAI.NumberTheory.ABC.Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
