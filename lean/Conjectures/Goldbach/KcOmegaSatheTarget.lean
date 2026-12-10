import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Assembly
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110AAll
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118Asm
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118Prime
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118TypeII
import Conjectures.Goldbach.KcOmegaSatheTarget.TypeI
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110U

theorem Conjectures.Goldbach.KcOmegaSatheTarget : (by
  classical
  exact
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℕ → ℕ := fun N => if Even N then 0 else 1
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let Phi : ℕ → ℝ → ℕ → ℝ := fun N ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else if p = 2 then (if Even N then 1 else 1/(2-ξ)) else 1
    let Phib : ℕ → ℝ → ℕ → ℝ := fun N ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*(p:ℝ)) else if p = 2 then (if Even N then 1 else 1/2) else 1
    ∀ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) → (∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∣ N) →
        let L2 : ℝ := Real.log (Real.log (N:ℝ))
        let r' : ℕ := j - 1 - varpi N
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (N:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (N:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phi N ξ p) Filter.atTop (nhds G) ∧
          |(piJ j N : ℝ) - Sstar N / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * (Sstar N / Real.Gamma (1 + ξ) * G * M)) ∧
      (∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
        let L2 : ℝ := Real.log (Real.log (N:ℝ))
        let r' : ℕ := j - 1 - varpi N
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (N:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (N:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phib N ξ p) Filter.atTop (nhds G) ∧
          |(piJb j N : ℝ) - Sstar N / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * (Sstar N / Real.Gamma (1 + ξ) * G * M))) := by
  exact KcSatheTarget.frozen_of_AU
    (KcSatheTarget.blk1110A_of
      (KcSatheTarget.prop118_of_blocks KcSatheTarget.blk118Prime_proof
        KcSatheTarget.blk118TypeII_proof KcSatheTarget.blk118TypeI_proof))
    KcSatheTarget.blk1110U_proof
