import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.CircleOctantDiscrepancy
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.CircleArcExponentialSums

/- Adapted from the AnalyticNumberTheory project by lixiang90, AnalyticNumberTheory.DivisorProblems.GaussCircleCubeRoot. Apache License 2.0. -/

noncomputable section

open Finset Filter Asymptotics

open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation

namespace Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

theorem abs_gaussCircleError_le_cubeRoot :
    ∃ C > 0, ∀ {x : ℝ}, 2≤x → |gaussCircleError x| ≤ C*x^(1/3:ℝ) := by
  obtain ⟨C,hC,H⟩ := abs_circleArc_sawtooth_le_cubeRoot
  refine ⟨8+8*C,by positivity,?_⟩
  intro x hx
  let S := ∑ n ∈ Icc 1 ⌊Real.sqrt (x/2)⌋₊, sawtooth (circleArc x n)
  have he : |gaussCircleError x+8*S|≤8 := abs_gaussCircleError_add_octant_sawtooth_le (by linarith)
  have hs : |S|≤C*x^(1/3:ℝ) := H hx
  have hr : 1≤x^(1/3:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1,(abs_le.mp hs).2,hr],
    by linarith only [(abs_le.mp he).2,(abs_le.mp hs).1,hr]⟩

end Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
