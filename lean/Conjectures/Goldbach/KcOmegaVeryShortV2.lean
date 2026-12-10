import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff
import Conjectures.Goldbach.KcOmegaVeryShortV2.Assembly

theorem Conjectures.Goldbach.KcOmegaVeryShortV2 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun N => ((Finset.range (N+1)).filter Nat.Prime).card
    ∀ j : ℕ, 2 ≤ j → ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε →
      let B : ℝ := 600000 * (112 * A + 426)
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ a len : ℕ, X ≤ a → a + len ≤ 2*X → (Real.log (X:ℝ))^(8*B) ≤ (len:ℝ) →
        ∀ Z : ℝ, (Real.log (X:ℝ))^(2*B) ≤ Z → Z ≤ min ((len:ℝ)^(1/4:ℝ)) (Real.exp (Real.log (X:ℝ) / Real.log (Real.log (X:ℝ)))) →
        let L : ℝ := Real.log (X:ℝ)
        let L2 : ℝ := Real.log (Real.log (X:ℝ))
        let bsum : ℝ := ∑ r ∈ Finset.range (Nat.floor Z + 1), if Nat.Prime r ∧ L^B < (r:ℝ) ∧ (r:ℝ) ≤ Z then 1/(r:ℝ) else 0
        let betaZ : ℝ := 1 - (1 - bsum / L2)^(j-1)
        ∃ E : Finset ℕ, E ⊆ (Finset.Icc a (a+len)).filter Even ∧ (E.card : ℝ) ≤ (len:ℝ) / L^A ∧
          ∀ N ∈ Finset.Icc a (a+len), Even N → N ∉ E →
            let cnt : ℕ := ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧ ∃ r ∈ Finset.range (Nat.floor Z + 1), Nat.Prime r ∧ L^B < (r:ℝ) ∧ (r:ℝ) ≤ Z ∧ r ∣ (N - p))).card
            let cntb : ℕ := ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧ Squarefree (N - p) ∧ ∃ r ∈ Finset.range (Nat.floor Z + 1), Nat.Prime r ∧ L^B < (r:ℝ) ∧ (r:ℝ) ≤ Z ∧ r ∣ (N - p))).card
            (1 - ε) * betaZ * H j N ≤ (cnt : ℝ) ∧ (cnt : ℝ) ≤ (1 + ε) * betaZ * H j N ∧
            (1 - ε) * betaZ * H j N ≤ (cntb : ℝ) ∧ (cntb : ℝ) ≤ (1 + ε) * betaZ * H j N ∧
            (betaZ - ε) * H j N ≤ (piJb j N : ℝ) ∧ (piJb j N : ℝ) ≤ (piJ j N : ℝ) ∧ (piJ j N : ℝ) ≤ (4 - 3 * betaZ + ε) * H j N) := by
  exact KcOmegaVeryShortV2.Assembly.kcOmegaVeryShortV2_core
    LFunction_eq_zero_re Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff
