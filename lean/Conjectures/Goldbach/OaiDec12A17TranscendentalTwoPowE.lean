import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi

/-
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1
lean/OAI/NumberTheory/Transcendence/Exponential/Powers.lean
lean/OAI/NumberTheory/Transcendence/Exponential/Numerical/Again.lean
For v4.36.0, use the exponential independence result directly.
If two raised to e were algebraic, the field would contain both
log 2 and its product with e, hence also their quotient e.
-/

open Complex in
theorem GoldbachTwoPow.transcendental {K : Type} [Field K] [Algebra K ℂ]
    (F : IntermediateField K ℂ)
    (hlog : ∀ {z : ℂ}, exp z ∈ algebraicClosure ℚ ℂ → z ∈ F)
    (he : Transcendental F (exp 1)) :
    Transcendental ℚ ((2 : ℝ) ^ Real.exp 1) := by
  have hn : (Real.log 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  have hl : (Real.log 2 : ℂ) ∈ F := by
    apply hlog
    rw [← ofReal_exp, Real.exp_log (by norm_num)]
    simp
  apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  change Transcendental ℚ (((2 : ℝ) ^ Real.exp 1 : ℝ) : ℂ)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ofReal_exp, ofReal_mul,
    ofReal_exp, ofReal_one]
  intro ha
  have hp : (Real.log 2 : ℂ) * exp 1 ∈ F := hlog (mem_algebraicClosure_iff.mpr ha)
  have hm : exp 1 ∈ F := by
    have hd := F.div_mem hp hl
    rw [mul_comm, mul_div_cancel_right₀ _ hn] at hd
    exact hd
  exact he (isAlgebraic_algebraMap (A := ℂ) (⟨_, hm⟩ : F))

open OAI.NumberTheory.Transcendence in
theorem Conjectures.Goldbach.OaiDec12A17TranscendentalTwoPowE : (by
  classical
  exact
    Transcendental ℚ ((2 : ℝ) ^ Real.exp 1)) := by
  exact GoldbachTwoPow.transcendental logField (fun {_} h => mem_logField h)
    (Exponential.ExpOverLog.assembled 1 one_ne_zero)
