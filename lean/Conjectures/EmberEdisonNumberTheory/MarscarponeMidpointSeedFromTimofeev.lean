import Mathlib
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointTimofeev
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows.MidpointRows
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointSeedFromTimofeev.MidpointSeedLower

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Marscarponetomako.
https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointSeedLower.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointSeedFromTimofeev : (MidpointSeed.TimofeevEstimate → ∀ B : ℝ, 0 ≤ B → MidpointRows.SeedLower B) := by
  intro tim B hB
  exact MidpointSeed.seedLower_of_timofeev tim hB
