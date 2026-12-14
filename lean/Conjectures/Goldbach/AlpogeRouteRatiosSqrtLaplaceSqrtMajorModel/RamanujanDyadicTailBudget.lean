import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.RamanujanDyadicTailBudget.Assembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.RamanujanWeightedMajorant
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.RamanujanColumnSquareBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.RamanujanSeriesEulerProduct

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanDyadicTailBudget from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanDyadicTailBudget : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (q N : ℕ) =>
      if Squarefree q then c q N/(q.totient : ℝ)^2 else (0 : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 0 < X → 0 < Q →
      Real.sqrt ((∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
        (SS N-(∑ q ∈ Finset.Icc 1 Q, a q N))^2)/(X : ℝ)) ≤
          C*(Q : ℝ)^(-1/4 : ℝ)) := by
  exact RamanujanDyadicTailBudget.assemble Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanWeightedMajorant Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanColumnSquareBudget Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct

end LaplaceMajorModelPackage
