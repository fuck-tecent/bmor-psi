import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeD6Group003
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6Page009
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6Page010
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6Page011
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Data150DegreeChargeD6Page012

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150DegreeChargeD6Group003 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6ChargeGroup003 : Component → Lanes × Lanes
  | .rough => (⟨17490030269926080960000000, 0⟩, ⟨17490037324015104620000000, 0⟩)
  | .score .first => (⟨0, 94642168861352593937593930⟩, ⟨0, 94642129954285098355913794⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 171060590529784047504000000⟩, ⟨0, 171060522259372703952000000⟩)
  | .residual .second => (⟨171060522259372703952000000, 0⟩, ⟨171060590529784047504000000, 0⟩)
  | .score .third => (⟨146850703534715518901490, 33387373518926890451494428⟩, ⟨146850761884091439607968, 33387359803914927951235582⟩)
  | .residual .third => (⟨33387359803914927951235582, 0⟩, ⟨33387373518926890451494428, 0⟩)
  | .score .fourth => (⟨137696168721634735560123368, 0⟩, ⟨137696222240354313663668568, 0⟩)
  | .residual .fourth => (⟨45351021966256200158568846, 0⟩, ⟨45351041422863725618680092, 0⟩)
  | .score .fifth => (⟨69782382521547269518652572, 0⟩, ⟨69782410495110865925753110, 0⟩)
  | .residual .fifth => (⟨203778994149110, 0⟩, ⟨203779004461990, 0⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6ChargeGroup003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group003.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup003 b := by
  have h1 := w150D6ChargePage009_price hb
  have h2 := w150D6ChargePage010_price hb
  have h3 := w150D6ChargePage011_price hb
  have h4 := w150D6ChargePage012_price hb
  simp only [w150D6Group003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6ChargeGroup003_peak :
    packetPeaks (w150D6Group003.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage009_peak, w150D6ChargePage010_peak, w150D6ChargePage011_peak, w150D6ChargePage012_peak]

end Goldbach.DS7.Finite
