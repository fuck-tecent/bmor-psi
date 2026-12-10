import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.ShortMinorArcs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModel
import Conjectures.Goldbach.KcOmegaAlmostAllShort.SelbergDelangeGlue

theorem Conjectures.Goldbach.KcOmegaAlmostAllShort : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let sN : ℕ → ℝ := fun N => ∑ p ∈ N.primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
    let varpi : ℕ → ℕ := fun N => if Even N then 0 else 1
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let Phib : ℕ → ℝ → ℕ → ℝ := fun N ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*(p:ℝ)) else if p = 2 then (if Even N then 1 else 1/2) else 1
    let Phi : ℕ → ℝ → ℕ → ℝ := fun N ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else if p = 2 then (if Even N then 1 else 1/(2-ξ)) else 1
    let Gb : ℕ → ℝ → ℕ → ℝ := fun N ξ y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phib N ξ p
    let G : ℕ → ℝ → ℕ → ℝ := fun N ξ y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phi N ξ p
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ a len : ℕ, X ≤ a → a + len ≤ 2*X → (X:ℝ)^(8/33 + ε) ≤ (len:ℝ) →
        ∃ E : Finset ℕ, E ⊆ Finset.Icc a (a+len) ∧ (E.card : ℝ) ≤ C * (len:ℝ) / (Real.log (X:ℝ))^A ∧
          ∀ N ∈ Finset.Icc a (a+len), N ∉ E → ∀ j : ℕ, 1 + varpi N ≤ j → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
            let r' : ℕ := j - 1 - varpi N
            let m : ℝ := Real.log (Real.log (N:ℝ)) - sN N
            let ξ : ℝ := (r' : ℝ) / m
            let pref : ℝ := Sstar N * (N:ℝ) / (Real.log (N:ℝ))^2 * m^(r') / ((Nat.factorial r' : ℝ))
            (∃ G1 : ℝ, Filter.Tendsto (fun y : ℕ => Gb N ξ y) Filter.atTop (nhds G1) ∧
              |(piJb j N : ℝ) - pref * (Real.exp (sN N * ξ) * G1 / Real.Gamma (1 + ξ))| ≤ C * pref * ((r' : ℝ) + 1) / (Real.log (Real.log (N:ℝ)))^2) ∧
            ((∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → p ∣ N) →
              ∃ G2 : ℝ, Filter.Tendsto (fun y : ℕ => G N ξ y) Filter.atTop (nhds G2) ∧
              |(piJ j N : ℝ) - pref * (Real.exp (sN N * ξ) * G2 / Real.Gamma (1 + ξ))| ≤ C * pref * ((r' : ℝ) + 1) / (Real.log (Real.log (N:ℝ)))^2)) := by
  classical
  exact KcAAS.theorem1_13_almost_all_short
