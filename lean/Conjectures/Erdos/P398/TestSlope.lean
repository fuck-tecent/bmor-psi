import Conjectures.Erdos.P398.Sharp
import Conjectures.Erdos.Oai14Beal.CyclicPart01

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! Variant of the local calculation in openai/math,
lean/OAI/NumberTheory/Beal/Cyclic/{FiberLocal,Rational}.lean (Apache-2.0).
Crucial change: choose a different admissible slope at each prime,
and use a passive square-root certificate at small nonzero valuations. -/

namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section

private lemma upgraded :
    2 * 0.44 ≤ six.unitGain 5 true + six.unitGain 5 six.same ∧
    2 * 0.46 ≤ six.unitGain 12 true + six.unitGain 12 six.same := by
  let c (b : Bool) := Real.exp (-six.s.weightLog b / 2) * Real.sqrt six.q
  have hc (b : Bool) : 0 ≤ c b :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  exact rates (hc true) (hc six.same) valid_six.tame

private lemma valid5 : six.Valid 5 0.44 := by
  refine ⟨?_, ?_, upgraded.1⟩ <;> norm_num [minM, cap, show six ≠ four by decide]

private lemma valid12 : six.Valid 12 0.46 := by
  refine ⟨?_, ?_, upgraded.2⟩ <;> norm_num [minM, cap, show six ≠ four by decide]

lemma slope (t : ℕ) (h : 3 ≤ t) :
    ∃ M j : ℝ, six.Valid M j ∧ M ≤ t ∧ award 0 t ≤ j * t := by
  by_cases h12 : 12 ≤ t
  · exact ⟨12, 0.46, valid12, by exact_mod_cast h12, by simp [award, h12]⟩
  by_cases h5 : 5 ≤ t
  · exact ⟨5, 0.44, valid5, by exact_mod_cast h5, by simp [award, h12, h5]⟩
  refine ⟨3, 0.40026, valid_six, by exact_mod_cast h, ?_⟩
  simp only [award, ite_eq_right h12, ite_eq_right h5, ite_eq_left h]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)


end
end Brocard.FiberCalc
