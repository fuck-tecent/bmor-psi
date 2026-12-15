import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291InversePrimeLogs.Basic

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/openai-math-lean436/blob/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1/Erdos291OAI/Basic.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291InversePrimeLogs : (LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ))) := by
  exact Erdos291OAI.linearIndependent_inv_log_primes
