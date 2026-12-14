import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellRetained
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.CoreAssembly
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjFinish

/- WangFinal -/
section SourceWangFinal

namespace WangBoxBudget

theorem two_smooth_side_spectrum (H : DirichletLZerosOnLine) : A113Frozen :=
  frozen_of_estimates (WangDS.DoubleSieve5TypeI2Shell.energy_bound H) WangSieve.rational_sieve

end WangBoxBudget

end SourceWangFinal
