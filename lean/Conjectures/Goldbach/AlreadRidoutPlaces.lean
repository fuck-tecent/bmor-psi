import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.EffectiveBound

/-
有效 Ridout 定理的有限处移植

原始证明由 Levent Alpöge、匿名合作者与 Claude 完成。
Copyright 2026 Levent Alpöge
可读版由 Andrew V. Sutherland 编辑及重组。
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0

本移植使用原作和可读版的修改版本，按目标删减声明，
重组依赖及辅助文件，更名并适配 4.36.0。
沿用公开库已移植的公用引理，并保留冻结式中的全部局部范数和显式常数。

原始归档为 2026 年 12 月 12 日的 project-03。
原始证明 w893560.w765667 的命题为 EffectiveRidout.Statement。
可读版对应 EffectiveRidoutProof.theoremProved，证明主体为 Arithmetic.Roth.effectiveRidout。
可读版发行提交 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14。
项目树 d6796f1b02a0fef9ec7dff6846793e9f520e9df3。

原始归档与目标核验
https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html
https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html#EffectiveRidoutProved
https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html#EffectiveRidoutProved

上游署名文件
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/NOTICE
随完整仓库分发时使用其根目录的 LICENSE，单独分发时须随附同一完整许可。
https://www.apache.org/licenses/LICENSE-2.0
Mathlib 另按 Apache License 2.0 授权。
-/

/-!
## 实处和有限素数处的有效 Ridout 下界

设整数多项式 f 在有理数域不可约，次数 d 至少为二，α 为其实根。用系数绝对值之和
衡量 f 的规模。有限素数集 S 的代价是各素数自然对数的和。取互素整数 x、y，
其中 x 非零且 y 为正。实处的误差为 |α − x/y|。每个有限处 ℓ 的因子则是
x 和 y 各自的有理 ℓ 进范数之积。各因子先在有理数中相乘，再转到实数中。
S 为空时这部分的乘积为一。

以 t 确定 ε = 1/(t+1)。先用次数和 t 构造幂塔常数，将其乘以一加系数范数的
对数和 S 的代价。若分母的对数至少为这个阈值，实误差乘所有有限处因子严格
大于 y 的 −2−ε 次幂。这里并未舍去任何有限处或把严格不等式减弱为非严格不等式。

## 证明及导入关系

* BinaryHeight 给出二元式、系数与局部权。FormEvaluation 把逼近问题转成整数式的
  取值问题。通过加权单项式、Witt 导子和特化，控制辅助式的次数和消失条件。
* 在公共的 AlreadRationalRadical 模块中，素数处消失判据已有完整证明所需的
  提升输入。这里直接使用这些结果，把辅助式的尺度化为二的幂，统一消失判据的预算。
  因此无需重复导入原项目中与本结论无关的其他几何估计。
* EffectiveBound 将前面的估计合并。从组装的联合结论取出 Ridout 分量，再用
  显式常数的上界放大分母的阈值。系数范数的对数和各素数的对数非负，故方向不变。
  最后展开外层五个局部定义，以定义相等核对原命题。
* 原始 Statements/EffectiveRidoutProved.lean 中的 w893560.w765667 对应该入口。
  其证明主体 P/M59793.lean 中的 w439130.v447140.w079463 对应
  EffectiveBound 中的 Arithmetic.Roth.effectiveRidout。辅助文件开头给出当前导入，
  每段起始处列原始模块与可读版路径及原始直接依赖，声明前列出原名。
  模块名的点对应路径分隔符。与题库中 AlreadRationalRadical 已有的公共部分
  直接按模块导入，由这些模块提供其余依赖。

## 复核记录

按 MIT 校验表验证原始归档，在原版工具链 4.34.1 下复核原入口所需的 3003 个模块。
其中 2090 个与已编译的共同依赖递归匹配，另编译 913 个。对原入口核查公理，
仅有 propext、Classical.choice、Quot.sound。目标工具链为 4.36.0，
Mathlib 锁定 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
在题库基线 f51d24ff28d8c014587ddd4b6039cbf156afd6ca 上复用公共声明。
移植版由 31 个辅助模块和这个入口组成。独立编译各模块时按导入关系排序，
使用 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072，
缓存同时匹配源码和依赖。公共部分的两个入口经复核也只用上述三项公理。
可在题库 lean 目录运行 lake build Conjectures.Goldbach.AlreadRidoutPlaces，
再从独立文件导入本模块并打印传递公理表以检验下列定理。
-/

/-- 当分母超过指定对数阈值时，同时控制实处和有限处的逼近误差。 -/
theorem Conjectures.Goldbach.AlreadRidoutPlaces : (by
  classical
  exact
    let coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
    let logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l
    let RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
      ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
        ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
          ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
            (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)
    let RidoutWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)
    let ridoutExplicit (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000
    RidoutWith ridoutExplicit) := by
  exact Arithmetic.Roth.effectiveRidout
