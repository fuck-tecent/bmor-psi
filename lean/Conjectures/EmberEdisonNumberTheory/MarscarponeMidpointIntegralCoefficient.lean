import Mathlib
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows.MidpointWindow
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointIntegralCoefficient.Enclosure

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Marscarponetomako.
https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointDoubleSieve.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointIntegralCoefficient : ((515753713 / 10^13 : ℝ) ≤
      MidpointWindow.direct MidpointWindow.yStar + MidpointWindow.correction) := by
  exact MidpointEnclosure.paper_coefficient
