import Mathlib

/-!
# 自然数二进制对数的原始递归性

原题出自 Levent Alpöge、匿名合作者与 Claude 的算术档案第十包，
文件 Arithmetic/project-11/src/P/M40306.lean 第 23 行。
原定理 w403962.w926509.w990693 对应 AlpiecePrimitiveRecursiveLog，
原局部结论 w462571 对应 powerPrimrec。本证明独立采用有界最大值搜索，
无需原稿中关于相邻对数的递推引理。
-/

/-- 在不超过输入的指数中搜索满足幂次上界的最大者，得到原始递归的二进制对数。 -/
theorem Conjectures.Goldbach.AlpiecePrimitiveRecursiveLog : (by
  classical
  exact
    Primrec (Nat.log 2)) := by
  -- 将配对编码上的幂函数还原为二元函数，再与比较关系复合。
  have powerPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  have testPrimrec : PrimrecRel (fun n k : ℕ => 2 ^ k ≤ n) :=
    Primrec.nat_le.comp (powerPrimrec.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  -- 输入本身给出搜索上界。零输入时搜索与对数都取零。
  refine (Primrec.nat_findGreatest Primrec.id testPrimrec).of_eq fun n => ?_
  by_cases hn : n = 0
  · subst n
    simp
  -- 对正输入，对数在搜索范围内且满足幂次上界，任何更大的指数都不满足。
  refine Nat.findGreatest_eq_iff.mpr ⟨Nat.log_le_self 2 n, fun _ => Nat.pow_log_le_self 2 hn, ?_⟩
  intro k hk _ hpow
  exact hk.not_ge (Nat.le_log_of_pow_le Nat.one_lt_two hpow)
