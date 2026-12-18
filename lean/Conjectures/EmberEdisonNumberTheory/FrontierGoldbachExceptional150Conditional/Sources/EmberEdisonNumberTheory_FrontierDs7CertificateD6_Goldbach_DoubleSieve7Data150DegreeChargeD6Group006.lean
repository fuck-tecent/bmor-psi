import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeD6Group006
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6Page021
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6Page022
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6Page023
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeChargeD6Page024

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150DegreeChargeD6Group006 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6ChargeGroup006 : Component → Lanes × Lanes
  | .rough => (⟨4006694149948528520000000, 0⟩, ⟨4006695950395995580000000, 0⟩)
  | .score .first => (⟨0, 33458089121821319264112824⟩, ⟨0, 33458073918106838986645858⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 47011656470966147712000000⟩, ⟨0, 47011635177872797008000000⟩)
  | .residual .second => (⟨47011635177872797008000000, 0⟩, ⟨47011656470966147712000000, 0⟩)
  | .score .third => (⟨0, 18799215338080594769190850⟩, ⟨0, 18799206774617564169396276⟩)
  | .residual .third => (⟨18799206774617564169396276, 0⟩, ⟨18799215338080594769190850, 0⟩)
  | .score .fourth => (⟨24101094086980734248928856, 0⟩, ⟨24101104577571366735142272, 0⟩)
  | .residual .fourth => (⟨22910542226723301269293632, 0⟩, ⟨22910553029226355706365800, 0⟩)
  | .score .fifth => (⟨20153841872717151148909432, 0⟩, ⟨20153850968741380182957922, 0⟩)
  | .residual .fifth => (⟨791025441290207156, 0⟩, ⟨791025554337794864, 0⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6ChargeGroup006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Group006.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargeGroup006 b := by
  have h1 := w150D6ChargePage021_price hb
  have h2 := w150D6ChargePage022_price hb
  have h3 := w150D6ChargePage023_price hb
  have h4 := w150D6ChargePage024_price hb
  simp only [w150D6Group006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6ChargeGroup006_peak :
    packetPeaks (w150D6Group006.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Group006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6ChargePage021_peak, w150D6ChargePage022_peak, w150D6ChargePage023_peak, w150D6ChargePage024_peak]

end Goldbach.DS7.Finite
