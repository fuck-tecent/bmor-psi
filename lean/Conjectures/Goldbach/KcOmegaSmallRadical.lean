import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaTargetBetahat

theorem Conjectures.Goldbach.KcOmegaSmallRadical : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let gamma : ℕ → ℝ := fun k => if 7 ≤ k then ((k:ℝ)-6)/(2*(k:ℝ)+4) else 0
    let betaHat : ℕ → ℝ := fun n => 1 - ((Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1:ℝ)) (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t+1), (Nat.choose (t+1) i : ℝ) * (gamma (n - (t+1) + i))^i * phi (t+1-i)) n) n)
    let rad : ℕ → ℕ := fun N => ∏ p ∈ N.primeFactors, p
    ∀ Asharp : ℝ, 1 ≤ Asharp → ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (rad N : ℝ) ≤ (Real.log (N:ℝ))^Asharp →
      (betaHat (j-1) - ε) * H j N ≤ (piJb j N : ℝ) ∧ (piJb j N : ℝ) ≤ (piJ j N : ℝ) ∧
      (piJ j N : ℝ) ≤ (4 - 3 * betaHat (j-1) + ε) * H j N) := by
  dsimp only
  intro _ _ j hj ε hε
  have hGRH : ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀ :=
    ⟨1 / 2, by norm_num, fun d _ χ s h0 h1 hz => (LFunction_eq_zero_re d χ s h0 h1 hz).le⟩
  obtain ⟨N₀, hN₀⟩ := Conjectures.Goldbach.KcOmegaTargetBetahat hGRH j hj ε hε
  exact ⟨N₀, fun N hN hev _ => hN₀ N hN hev⟩
