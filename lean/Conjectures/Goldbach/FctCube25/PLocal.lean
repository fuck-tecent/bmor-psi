import Conjectures.Goldbach.FctCube25.PUnitOdd
import Conjectures.Goldbach.FctCube25.PUnitTwo
import Conjectures.Goldbach.FctCube25.PNonunit
import Conjectures.Goldbach.FctCube25.PConstruct

/-!
# P 图在任意有限处的估计

先区分 t 是否为单位。单位处只有剩余特征 2 需要处理两个靶点的碰撞。
非单位分支由两端的分歧指数 6 和 18 控制，均不超过 25。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic


/-- 两个符号同时计价的有限处估计。 -/
theorem local_pair {x y z : ℤ} (h : Core x y z) (p : Nat.Primes)
    (a b : PadicAlgCl p.val) (hb : b ≠ 0)
    (hC : a^6*b^2 = (z : PadicAlgCl p.val)^25)
    (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3) :
    PairBound y p a b := by
  refine local_pair_of_site ?_ h p a b hb hC hA
  intro q t s
  by_cases hh : s.h=0
  · by_cases hq : q.val=2
    · exact s.unit_two hh hq
    exact s.unit_odd hh hq
  exact s.nonunit hh

end CubeTwentyFive.Price
