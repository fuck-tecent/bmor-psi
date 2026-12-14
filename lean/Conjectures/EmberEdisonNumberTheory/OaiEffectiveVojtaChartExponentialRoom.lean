import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartExponentialRoom.Jacobian_ChartBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartExponentialRoom :
    (∀ n c : ℝ, 10 ≤ n → 0 ≤ c → ∀ t : ℕ, t ≤ 60 →
      Real.exp^[t] ((⌈Real.exp^[6] n⌉₊ : ℝ) ^ 20 + c) ≤ Real.exp^[100] (n + c)) := by
  intro n c hn hc t ht
  exact OAI.NumberTheory.EffectiveVojta.Jacobian.TowerArithmetic.chart_room hn hc ht
