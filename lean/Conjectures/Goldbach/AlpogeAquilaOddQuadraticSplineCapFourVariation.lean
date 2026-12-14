import Mathlib
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectrumBudget
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.EndpointFinal

theorem Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation : (by
  classical
  exact
    let simplex := fun k : ℕ =>
      {u : Fin k → ℝ | (∀ i, 0 < u i) ∧ (∑ i, u i) < 1}
    let coordinates := fun (k : ℕ) (u : Fin k → ℝ) => Fin.snoc u (1 - ∑ i, u i)
    let diff := fun (k : ℕ) (g : ℝ → ℝ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1 : ℝ)^J.card * g (∑ j ∈ J,x j)
    let density := fun (g : ℝ → ℝ) (k : ℕ) (u : Fin k → ℝ) =>
      |diff k g (coordinates k u)| /
        ((Nat.factorial (k+1) : ℝ) * (∏ i : Fin (k+1), coordinates k u i))
    let V := fun (g : ℝ → ℝ) (k : ℕ) => ∫ u in simplex k, density g k u
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧
      Function.support g ⊆ Set.Icc (1/100 : ℝ) (99/100 : ℝ) ∧
      (∀ t : ℝ, g (1-t) = -g t) ∧
      (∀ t : ℝ, |t-1/2| ≤ (1/10000 : ℝ) → g t = 1/2-t) ∧
      (∃ k : ℕ, 0 < k ∧ ∃ t : Fin (k+1) → ℝ, StrictMono t ∧
        t 0 = 0 ∧ t (Fin.last k) = 1 ∧
        ∀ i : Fin k, ∃ a b c : ℝ, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ),
          g x = a*x^2+b*x+c) ∧
      (∀ k : ℕ, MeasureTheory.IntegrableOn (density g k) (simplex k)) ∧
      Summable (V g) ∧ 2 * (∑' k, V g k) < (999414938/1000000000 : ℝ)) := by
  refine ⟨AquilaSpline.Fit.profile, AquilaSpline.Fit.profile_contDiff, AquilaSpline.Fit.profile_support,
    AquilaSpline.Fit.profile_odd, AquilaSpline.Fit.profile_center, AquilaSpline.Fit.profile_knots, ?_, ?_, ?_⟩
  · intro k
    exact AquilaSpline.density_integrable_of_contDiff k zero_lt_one AquilaSpline.Fit.profile_contDiff
  · exact AquilaSpline.summable_variation AquilaSpline.Fit.profile_pair zero_lt_one
  · exact AquilaSpline.Fit.variation_receipt AquilaSpline.NodeCert.checkedEndpoints
