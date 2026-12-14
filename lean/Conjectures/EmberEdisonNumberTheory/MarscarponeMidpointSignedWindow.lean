import Mathlib
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows.MidpointRows
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointTimofeev
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointIntegralCoefficient
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointSeedFromTimofeev

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Marscarponetomako.
https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointSeedLower.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointSignedWindow : (MidpointSeed.TimofeevEstimate → ∀ B : ℝ, 0 < B → MidpointRows.DebitUpper B →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (q : ℕ) [Fact q.Prime], MidpointWindow.eligible B N q →
        ∀ y : ℝ, MidpointWindow.k ≤ y → y ≤ MidpointWindow.yStar →
          (515 / 10^7 : ℝ) * MidpointWindow.bq N q * MidpointWindow.U N ≤
            (MidpointWindow.F N q y : ℝ)) := by
  intro tim B hB debitBound
  have rows := MidpointRows.rowEstimate_of_sieve_bounds (Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointSeedFromTimofeev tim B hB.le) debitBound
  obtain ⟨N₁, hrows⟩ := rows (1 / 10^8) (by norm_num)
  refine ⟨max N₁ 2, ?_⟩
  intro N hN he q _ hq y _ hy
  have h2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hrow := hrows N ((le_max_left _ _).trans hN) he q hq
  have hb := MidpointWindow.bq_lower N q hq.1
  have hb₀ : 0 ≤ MidpointWindow.bq N q := by linarith
  have hcoeff := mul_le_mul_of_nonneg_left Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointIntegralCoefficient hb₀
  have hmargin : (515 / 10^7 : ℝ) * MidpointWindow.bq N q ≤
      MidpointWindow.bq N q * (MidpointWindow.direct MidpointWindow.yStar +
        MidpointWindow.correction) - 1 / 10^8 := by
    linarith only [hcoeff, hb]
  have hmono : (MidpointWindow.F N q MidpointWindow.yStar : ℝ) ≤ (MidpointWindow.F N q y : ℝ) := by
    exact_mod_cast (MidpointWindow.signed_antitone (q := q) (show 1 ≤ N by omega) hy)
  exact ((mul_le_mul_of_nonneg_right hmargin (MidpointWindow.U_pos h2).le).trans hrow).trans hmono
