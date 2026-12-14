import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences.Cor6

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/schanuel_consequences/Mark/
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisSchanuelExponentialConsequences : (by
  exact
    let p := Real.pi
    let e := Real.exp 1
    Transcendental ℚ (Real.log p) ∧ Transcendental ℚ (Real.exp (p ^ 2)) ∧
    Transcendental ℚ (p ^ p) ∧ Transcendental ℚ (p ^ Real.sqrt 2) ∧
    Transcendental ℚ (Real.sin e) ∧ Transcendental ℚ (p ^ e) ∧
    Transcendental ℚ (p ^ (p ^ p)) ∧ Transcendental ℚ (p ^ (p ^ (p ^ p))) ∧
    Transcendental ℚ (Real.log (Real.log 2))) := by
  let hS : MarkSchanuel.SchanuelStatement := Conjectures.Goldbach.OaiDec12B19Schanuel
  exact ⟨MarkSchanuel.transcendental_log_pi hS, MarkSchanuel.transcendental_exp_pi_sq hS,
    MarkSchanuel.transcendental_pi_pow_pi hS, MarkSchanuel.transcendental_pi_pow_sqrt_two hS,
    MarkSchanuel.transcendental_sin_e hS, MarkSchanuel.transcendental_pi_pow_e hS,
    MarkSchanuel.transcendental_pi_pow_pi_pow_pi hS,
    MarkSchanuel.transcendental_pi_pow_pi_pow_pi_pow_pi hS,
    MarkSchanuel.transcendental_log_log_two hS⟩
