import Conjectures.Goldbach.AlreadRationalRadical.RationalRadicalInequality

/-! 有理数上的显式 abc 不等式。
原作 Levent Alpöge、匿名合作者及 Claude。Andrew V. Sutherland 编排可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
原作及可读版采用 Apache License 2.0，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/NOTICE
Mathlib 另按 Apache License 2.0 授权。
根据 Apache 2.0 许可移植至平台锁定的 4.36.0 版本，重新组织依赖，调整证明并补充中文说明。

设 a 与 b 为互素正整数，c 为它们的和。根基 R 将 abc 的每个素因子恰好乘一次。
在任意给定的自然数 n 处，把 ε 取作 1/(n+1)。从三重幂塔给出的常数与
R 的 1+ε 次幂之积得到 c 的上界。常数依赖 n，不依赖所选的三个整数。
-/

/-- 从自然数界及对数根基界的合取中选取前者。冻结命题展开后与自然数界定义相同。 -/
theorem Conjectures.Goldbach.AlreadRationalRadical : (by
  classical
  exact
    let tower := fun h x : ℕ => (fun a : ℕ => 2^a)^[h] x
    let naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
    let NaturalInequalityAt (ε K : ℝ) : Prop :=
      ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)
    ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)) := by
  exact Arithmetic.abcInequalityRationals
