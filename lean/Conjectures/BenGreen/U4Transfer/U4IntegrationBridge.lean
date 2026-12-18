import Mathlib
import Conjectures.BenGreen.U4Integration
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.U4Transfer

/-!
# Bridge Discharging `U4IntegrationBridgeHyp`

Connects `Conjectures.BenGreen.U4Integration` (explicit constant 1, exponent 216,
with `2⁻¹ • h` rescaling) directly to `Conjectures.BenGreen.U4Transfer.U4IntegrationBridgeHyp`.
-/

namespace Conjectures.BenGreen.U4Transfer.U4IntegrationBridge

open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.QuadLift

/-- Direct proof of `U4IntegrationBridgeHyp` from `Conjectures.BenGreen.U4Integration`. -/
theorem u4_integration_bridge : U4IntegrationBridgeHyp := by
  intro p _ hp n f hf S T b L hsym
  exact Conjectures.BenGreen.U4Integration p hp n f hf S T b L hsym

end Conjectures.BenGreen.U4Transfer.U4IntegrationBridge
