import Mathlib
import Conjectures.Erdos.EpsMrtShortExponential
import Conjectures.EmberEdisonNumberTheory.OaiTotientMain.TotientAsymptotic.UnconditionalMain

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiTotientMain :
    (by
  classical
  exact
    let isTotient := fun v : ℕ => ∃ n : ℕ, 0 < n ∧ n.totient = v
    let ell := fun v : ℕ => if h : isTotient v then Nat.find h else 0
    let V := fun x : ℝ => (((Finset.Icc 1 ⌊x⌋₊).filter isTotient).card : ℝ)
    let N := fun (k : ℕ) (x : ℝ) => (((Finset.Icc 1 ⌊x⌋₊).filter fun v =>
      isTotient v ∧ (k : ℝ) * x < ell v ∧ (ell v : ℝ) ≤ (k + 1 : ℝ) * x).card : ℝ)
    let a := fun j : ℕ => (j + 1 : ℝ) * Real.log (j + 1) - j * Real.log j - 1
    let rho := sInf {z : ℝ | 0 < z ∧ z < 1 ∧ (tsum (fun j : ℕ => a (j + 1) * z ^ (j + 1))) = 1}
    let B := fun x : ℝ => Real.log (Real.log x)
    let psi := fun x : ℝ => (Real.log (B x) - Real.log (Real.log (B x))) / Real.log (1 / rho)
    let m := fun x : ℝ => Nat.floor (psi x)
    let theta := fun x : ℝ => psi x - m x
    ∃ g : ℕ → ℝ, g 0 = 1 ∧
      (∀ n : ℕ, g (n + 1) = Finset.sum (Finset.range (n + 1)) (fun d => a (d + 1) * g (n - d))) ∧
      let scale := fun x : ℝ => x / Real.log x *
        (B x ^ m x / (((m x).factorial : ℝ) * Finset.prod (Finset.Icc 1 (m x)) g))
      ∃ A₀ : ℝ → ℝ,
        (∃ cMinus cPlus : ℝ, 0 < cMinus ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1,
          cMinus ≤ A₀ s ∧ A₀ s ≤ cPlus) ∧
        Filter.Tendsto (fun x : ℝ => V x / (scale x * A₀ (theta x))) Filter.atTop (nhds 1) ∧
        (∀ c : ℝ, 0 < c →
          Filter.Tendsto (fun x : ℝ => V (c * x) / V x) Filter.atTop (nhds c)) ∧
        ∀ k : ℕ, 1 ≤ k → ∃ Aₖ : ℝ → ℝ,
          Filter.Tendsto (fun x : ℝ => N k x / scale x - Aₖ (theta x)) Filter.atTop (nhds 0) ∧
          ((∃ d : ℕ, isTotient d ∧ k * d < ell d) →
            ∃ cMinus cPlus : ℝ, 0 < cMinus ∧ 0 < cPlus ∧
              (∀ s ∈ Set.Ico (0 : ℝ) 1, cMinus ≤ Aₖ s ∧ Aₖ s ≤ cPlus) ∧
              Filter.Tendsto (fun x : ℝ => N k x / (scale x * Aₖ (theta x))) Filter.atTop (nhds 1) ∧
              Filter.Eventually (fun x : ℝ => (cMinus / cPlus) * V x ≤ N k x ∧ N k x ≤ V x) Filter.atTop) ∧
          ((¬ ∃ d : ℕ, isTotient d ∧ k * d < ell d) →
            (∀ x : ℝ, 0 < x → N k x = 0) ∧ (∀ s ∈ Set.Ico (0 : ℝ) 1, Aₖ s = 0))) := by
  intro isTotient ell V N a rho B psi m theta
  refine ⟨OAI.TotientAsymptotic.g, ?_, ?_, OAI.TotientAsymptotic.A (fun _ => 1), ?_, ?_, ?_, ?_⟩
  · rw [OAI.TotientAsymptotic.g]
  · intro n
    rw [OAI.TotientAsymptotic.g]
    rfl
  · exact OAI.TotientAsymptotic.totient_asymptotic_formula.2.1
  · exact OAI.TotientAsymptotic.totient_asymptotic_formula.2.2.1
  · exact OAI.TotientAsymptotic.totient_asymptotic_formula.2.2.2
  · intro k hk
    have h := OAI.TotientAsymptotic.weighted_totient_asymptotic k hk
    exact ⟨OAI.TotientAsymptotic.A (OAI.TotientAsymptotic.fk k), h.2.1, h.2.2.1, h.2.2.2⟩
