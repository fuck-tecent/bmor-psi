import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_OrbitFrame
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_Dimensions
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHorizontalPacketExistence.Unbounded_LinearForms_HorizontalPacket_Interpolation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

theorem frame_realize {d s p : ℕ} [Fact p.Prime] [NeZero d] [NeZero s]
    {B : Shape d s} (o : Orbit p B) (q : ℕ) (a : ℝ) (hq : d^3 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∃ fr : FrameData o q a, Supports B fr.packet a q := by
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨fr⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨fr, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    curve := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (fr.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g fr b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g D hg t b
    exact o.packetSpan_interpolate q a σ g D t hg _ (o.frame_col_mem q a _ fr b)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
