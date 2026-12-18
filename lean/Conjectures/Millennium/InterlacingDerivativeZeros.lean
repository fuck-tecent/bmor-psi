import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- OpenAI, NavierStokesAndEuler, NavierStokes/PowerMomentMatrix.lean
https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PowerMomentMatrix.lean#L51
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0. https://www.apache.org/licenses/LICENSE-2.0
Modified for Goldbach: extracted exists_ordered_derivative_zeros, restricted
dependencies and adapted the binder order to the required signature.
-/

theorem Conjectures.Millennium.InterlacingDerivativeZeros : (by
  classical
  exact
    ∀ n : ℕ, ∀ f g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) →
      ∀ x : Fin (n+1) → ℝ, StrictMono x → (∀ j, f (x j) = 0) →
      ∃ y : Fin n → ℝ, StrictMono y ∧
        (∀ j, x j.castSucc < y j ∧ y j < x j.succ) ∧ ∀ j, g (y j) = 0) := by
  intro n f f' hf x hx hz
  have hex : ∀ j : Fin n, ∃ t, t ∈ Set.Ioo (x j.castSucc) (x j.succ) ∧ f' t = 0 := by
    intro j
    apply exists_hasDerivAt_eq_zero (f := f) (f' := f') (hx j.castSucc_lt_succ)
    · exact (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    · rw [hz, hz]
    · intro t _
      exact hf t
  choose y hy hzero using hex
  refine ⟨y, ?_, hy, hzero⟩
  intro i j hij
  exact lt_trans (lt_of_lt_of_le (hy i).2 (hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)))
    (hy j).1


