import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchCount
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchUpper
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolFour
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolMany

/-!
SPDX-License-Identifier: Apache-2.0

Switched three-mark contribution. The prime pool constants count
ordered residual factors. Their factorials and the coefficient of
one half are incorporated in switchedCost. Original assembly by
Tazocin with Codex assistance, using the Goldbach-Proofs sieve.
-/
namespace WuChen
open Filter Goldbach.Dyadic2k.HighModulus

theorem switched_upper_strong (hgrh : DirichletGRH) :
    ∀ᶠ N : ℕ in atTop, Even N → switchedCost N ≤ (189194/1000000)*WangSieve.H N :=
  switched_of_pool (Switch.upper hgrh)
    Pool.pool_one Pool.pool_two Pool.pool_three Pool.pool_narrow

theorem switched_upper (hgrh : DirichletGRH) :
    ∀ᶠ N : ℕ in atTop, Even N → switchedCost N ≤ (18921/100000)*WangSieve.H N := by
  filter_upwards [switched_upper_strong hgrh] with N h he
  exact (h he).trans (mul_le_mul_of_nonneg_right (by norm_num) (switched_H_nonneg N))

end WuChen
