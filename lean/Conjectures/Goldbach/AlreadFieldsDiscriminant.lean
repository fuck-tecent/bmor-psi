import Mathlib
import Conjectures.Goldbach.AlreadFieldsDiscriminant.DiscriminantInequality

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
主命题见原文 P.M30189 的 w737428。以 t 控制斜率增量 1/(t+1)，
把各有限处的贡献按素理想范数的对数计入根基。除以扩张次数后，
判别式的对数与次数的对数幂分别进入误差项。二层幂塔用函数迭代表示。
-/

/-- 将消失阶界应用于三次齐次式，再把误差整理为原命题中的两个加项。 -/
theorem Conjectures.Goldbach.AlreadFieldsDiscriminant : (by
  classical
  exact
    let absoluteLogHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / Module.finrank ℚ F
    let logarithmicRadical {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
      (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F
    let tower := fun h x : ℕ => (fun a : ℕ => 2^a)^[h] x
    ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
        (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + (1 + Real.log (Module.finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))) := by
  exact Arithmetic.AllDegreesForm.BddDegA.inequalityFixedDegree
