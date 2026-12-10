import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15Base
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.Psi15WalkEnd

noncomputable section

namespace M69c.Psi15Bridge

open M69c.Psi15 M69c.PsiSubTheta

theorem theta_lower_head (n : ℕ) (h1 : 1000000000000 ≤ n) (h2 : n ≤ 1873000000000) :
    (n : ℝ) - thetaBudget (n : ℝ) ≤ Chebyshev.theta (n : ℝ) := by
  have hr : RangeLo 1000000000000 B :=
    backstep_rangeLo.trans (walk_all.down Psi14.endState4.1).2
  have hpsi := hr n h1 (h2.trans (by decide : 1873000000000 ≤ B))
  have hrc := roomConst_valid h1 (h2.trans (by decide : 1873000000000 ≤ B))
  have hgap := (psi_sub_theta_tight (x := (n : ℝ)) (by exact_mod_cast h1)).2
  linarith

end M69c.Psi15Bridge
