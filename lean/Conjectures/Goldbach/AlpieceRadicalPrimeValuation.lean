import Mathlib

/-!
# 不同素因子之积的素数赋值

原作：Levent Alpöge、匿名合作者与 Claude。
出处：MIT 核验档案第十包 Arithmetic/project-10/src/P/M00417.lean 第 210 行。
旧名对应：w082821 改为 AlpieceRadicalPrimeValuation，w713276 改为 factor_ne_zero。
这里用乘积的素因数分解公式直接计算指定坐标。
-/

/-- 每个不同素因子只出现一次，因此乘积在素数 q 处的赋值等于成员指示值。 -/
theorem Conjectures.Goldbach.AlpieceRadicalPrimeValuation : (by
  classical
  exact
    ∀ (q : ℕ) [Fact q.Prime] (N : ℕ), padicValNat q (∏ p ∈ N.primeFactors, p) = if q ∈ N.primeFactors then 1 else 0) := by
  intro q hq N
  -- 各因子都是素数，满足乘积分解公式所需的非零条件。
  have factor_ne_zero : ∀ p ∈ N.primeFactors, p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  -- 把赋值写成分解中 q 的指数，再将乘积的指数展开为各因子指数之和。
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hq.out,
    Nat.factorization_prod_apply (g := fun p => p) factor_ne_zero]
  -- 素数 p 只在自身坐标贡献一，故求和只需检查 q 是否在集合中。
  calc
    _ = ∑ p ∈ N.primeFactors, if p = q then 1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
    _ = _ := by rw [Finset.sum_ite_eq']
