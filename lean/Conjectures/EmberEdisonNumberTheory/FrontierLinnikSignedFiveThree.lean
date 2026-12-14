import Conjectures.EmberEdisonNumberTheory.FrontierLinnikProductFejer
import Conjectures.EmberEdisonNumberTheory.FrontierLinnikSignedFiveThree.Goldbach.Linnik5AssemblyAuxSigned

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierLinnikSignedFiveThree :
    (∀ (N : ℕ) (v : ℕ → ℝ) (B : ℝ),
      let l : ℕ := ⌊Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2⌋₊
      let T := fun k : ℕ => ∑ t : Fin k → Fin l, v (N - ∑ i, 2 ^ ((t i).val + 1))
      (∀ k : ℕ, k ≤ 5 → ∀ t : Fin k → Fin l, |v (N - ∑ i, 2 ^ ((t i).val + 1))| ≤ B) →
      |T 5 - (43 / 400 : ℝ) * (l : ℝ)^2 * T 3| ≤
        (1 + (43 / 400 : ℝ)) * ((l : ℝ)^5 * B)) := by
  intro N v B l T h
  exact Goldbach.Lk5H.abs_signed5_tuples_le h
