import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceBase

/- Both published Fourier conventions use the same additive character. -/
namespace KcNpcShift

theorem unitExp_eq_eK (t : ℝ) : Erdos12Proof.unitExp t = KcNpc.eK t := by
  unfold Erdos12Proof.unitExp KcNpc.eK
  apply congrArg Complex.exp
  push_cast
  ring

end KcNpcShift
