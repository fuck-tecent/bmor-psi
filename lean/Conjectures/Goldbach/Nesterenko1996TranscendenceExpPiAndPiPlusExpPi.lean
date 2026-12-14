import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.FinalBridge

theorem Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi : (letI := Classical.propDecidable;
AlgebraicIndependent ℚ (![Real.pi, Real.exp Real.pi] : Fin 2 → ℝ)) := by
  exact Nesterenko1996.Siegel.algIndep_pi_exp_pi
