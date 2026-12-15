import Mathlib

/-!
原题来自 Levent Alpöge、匿名合作者与 Claude 的算术项目。
原稿第十包 Arithmetic/project-10/src/P/M51585.lean 第 8 行。
原名 w439130.V.w618655.w988441对应 AlpieceComputablePrefixSum。
这里独立使用自然数递归证明前缀和的可计算性。
-/

/-- 可计算的自然数函数在每个初段上的和也是可计算函数。 -/
theorem Conjectures.Goldbach.AlpieceComputablePrefixSum : (by
  classical
  exact
    ∀ {f : ℕ → ℕ} (hf : Computable f), Computable fun n => ∑ j ∈ Finset.range n, f j) := by
  intro f hf
  -- 从输入对中取出下标与累加值，计算函数值，再用可计算的加法更新累加值。
  have step : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + f p.1) :=
    Computable.to₂ (Primrec.nat_add.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd)))
  -- 自然数递归从零开始，每步按上述规则更新一次。
  refine (Computable.nat_rec Computable.id (Computable.const 0) step).of_eq ?_
  intro n
  -- 空和为零。把范围从 n 扩到 n + 1 时，两边都加上 f n。
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact congrArg (fun s => s + f n) ih
