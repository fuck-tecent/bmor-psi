import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxUnitMean
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMasks

/- DSBudget -/
section SourceDSBudget

namespace WangDS

theorem SieveRangePieces.one_lt_x {X : ℕ} (hX : 3 ≤ X) : 1 < x X :=
  by unfold x; exact_mod_cast (show 1 < X by omega)

theorem ps_log_budget_of : ∀ (C h : ℝ) (n : ℕ), 0 < h →
    sr2Eventually fun X => |C| * L X ^ n ≤ x X ^ h :=
  DoubleSieve5TypeI2Shell.taper_log_budget

end WangDS

end SourceDSBudget
