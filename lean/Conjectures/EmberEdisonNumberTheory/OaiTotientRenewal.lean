import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiTotientRenewal.TotientAsymptotic.RenewalInput

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiTotientRenewal :
    (by
  classical
  exact
    let a := fun j : ℕ => (j + 1 : ℝ) * Real.log (j + 1) - j * Real.log j - 1
    let roots : Set ℝ := {z | 0 < z ∧ z < 1 ∧ (tsum (fun j : ℕ => a (j + 1) * z ^ (j + 1))) = 1}
    let rho := sInf roots
    let gamma := (tsum (fun j : ℕ => (j + 1 : ℝ) * a (j + 1) * rho ^ (j + 1)))⁻¹
    (∃! z : ℝ, z ∈ roots) ∧ 0 < gamma ∧
      ∃ g : ℕ → ℝ, g 0 = 1 ∧
        (∀ n : ℕ, g (n + 1) = Finset.sum (Finset.range (n + 1))
          (fun d => a (d + 1) * g (n - d))) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |g n - gamma * (rho ^ n)⁻¹| ≤ C)) := by
  intro a roots rho gamma
  refine ⟨OAI.TotientAsymptotic.renewal_root_exists_unique,
    OAI.TotientAsymptotic.gamma_pos, OAI.TotientAsymptotic.g, ?_, ?_,
    OAI.TotientAsymptotic.fordRenewalInput⟩
  · rw [OAI.TotientAsymptotic.g]
  · intro n
    rw [OAI.TotientAsymptotic.g]
    rfl
