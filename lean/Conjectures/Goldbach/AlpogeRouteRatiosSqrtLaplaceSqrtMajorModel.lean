import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.UpstreamModel

/-! This binding reuses the existing public theorem LaplacePower.major_model_input published in the Goldbach proof repository. The analytic argument is credited to Konsviel-von-Einzbern, commit 9db94d4687a1be9079675514d94037675b8543b5. The supporting source attributions are retained. -/

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel : (by
  classical
  exact
    letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ =>
      ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*(1-((2*Real.pi*b : ℝ) : ℂ)*Complex.I)^((-(3/2 : ℝ)) : ℂ)
    let M := fun (X : ℝ) (q : ℕ) (b : ℝ) =>
      (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)*V (X*b)
    let A := fun (X : ℝ) (Q : ℕ) =>
      GoldbachDensityCircle.arcModel X ((Q : ℝ)^2) Q (M X)
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 0 < Q → 2*(Q : ℝ)^3 < (X : ℝ) →
      Real.sqrt ((∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
        ‖fourierCoeff (fun t : AddCircle (1 : ℝ) => (A (X : ℝ) Q t)^2) (N : ℤ) -
          ((SS N * (Real.pi/8) * (N : ℝ)^2/(X : ℝ)*Real.exp (-(N : ℝ)/(X : ℝ)) : ℝ) : ℂ)‖^2)/
          (X : ℝ)^3) ≤ C*(Q : ℝ)^(-1/4 : ℝ)) := by
  exact LaplaceMajorModelPackage.LaplacePower.major_model_input
