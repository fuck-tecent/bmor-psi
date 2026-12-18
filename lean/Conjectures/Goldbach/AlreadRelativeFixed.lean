import Mathlib
import Conjectures.Goldbach.AlreadFieldsFixed

/-!
# 固定相对次数的数域 abc 不等式

本文件直接应用平台已核验的相对估计。原作由 Levent Alpöge、匿名合作者与 Claude
完成，可读版由 Andrew V. Sutherland 整理。原作与可读版的版权及 Apache 2.0
许可见 AlreadFieldsFixed.lean 和 https://github.com/AndrewVSutherland/alpoge-anon-claude 。

原目录 Arithmetic/project-13/src 下 P/M23062.lean 的 w439130.w078010.w343941
对应 SharpInequality 中的 Arithmetic.FixedDegree.relativeForm。
其命题 AbcRelativeFixedDegree 及相对界 RelativeAt 见 WittCoefficientsAndRelativeBounds。
P/M71087.lean 的 ht 和 w647290 在 NumberFieldBounds.DegreeConstants 中分别写作
ht 与 logarithmicRadical。二者均按扩域 F 的绝对次数归一化。根基对每个满足析取
条件的素位只计一次，即使 x 与 x − 1 在该处的赋值都不为一。

令 r 为扩张次数，n 控制斜率增量 1/(n+1)。若记
T = ((r+3)!)^160 · (n+2)^2，则基域次数项的指数为 E = 2^T，
整个基域误差的系数为 C = 2^E。扩域的对数根判别式与根基一起乘以斜率。
-/

/-- 保留任意基域 k，给出相对次数为 r 时的显式高度上界。 -/
theorem Conjectures.Goldbach.AlreadRelativeFixed : (by
  classical
  exact
    let absoluteLogHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / Module.finrank ℚ F
    let logarithmicRadical {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
      (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F
    let RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
      Module.finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
          C * (Real.log |(NumberField.discr k : ℝ)| / Module.finrank ℚ k + (1 + Real.log (Module.finrank ℚ k)) ^ E)
    ∀ r n : ℕ,
      RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))) := by
  -- 展开题面中的三个局部定义后，高度、根基以及两个域的判别式项逐项相同。
  -- 相对估计已对所有 r 和 n 成立，两个幂塔常数也与题面定义相等。
  exact Arithmetic.FixedDegree.relativeForm
