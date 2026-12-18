import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.WittSupportDecomposition
import Conjectures.Goldbach.AlreadRidoutPlaces.EliminationIdeals
import Conjectures.Goldbach.AlreadRidoutPlaces.WittPolynomialMaps
import Conjectures.Goldbach.AlreadRidoutPlaces.WittScalars

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 从数域与理想的范数构造高度数据。 -/

/- P.M49103 → P.NumberFieldHouses.EffectiveCurveHeights.PreAtom
   直接导入 P.M35199。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
section valueEqZero_23
/-- 取十二倍维数平方的倒数作为缩小比。 原名 w439130.w949381.w164545。-/
def smallRatio (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
/-- 维数的平方与维数之和控制候选项数。 原名 w439130.w949381.w443216。-/
def dimensionFactor (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
/-- 第零层取零，其余各层按缩小比的幂分配额度。 原名 w439130.w949381.w591178。-/
def layerBudget (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * dimensionFactor k) * (smallRatio k / (k : ℝ) ^ 2) ^ (s - j)
/-- 由首层额度规定相邻约束的最小间距。 原名 w439130.w949381.w864701。-/
def separationUnit (k s : ℕ) : ℝ := layerBudget k s 1 * smallRatio k / (20 * (k : ℝ) ^ 2)
/-- 随层数线性递减的间距修正项。 原名 w439130.w949381.w762717。-/
def layerMargin (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * separationUnit k s
/-- 合并后续各层的额度与间距项。 原名 w439130.w949381.w197929。-/
def cumulativeBudget (k s j : ℕ) : ℝ := separationUnit k s + dimensionFactor k * ∑ i ∈ Finset.Ioc j s, layerBudget k s i
/-- 将层额度乘规模后向下取整。 原名 w439130.w949381.w922812。-/
def integralBudget (k s j : ℕ) (N : ℝ) : ℕ := ⌊layerBudget k s j * N⌋₊
/-- 比较当前层和相邻层的加权额度差。 原名 w439130.w949381.w153652。-/
def signedBudgetGap (k s j G : ℕ) : ℝ := G * (layerBudget k s j - 2 * layerBudget k s (j - 1) - 4 * separationUnit k s) - 4 * separationUnit k s
/-- 以零截断可能为负的额度差。 原名 w439130.w949381.w136913。-/
def nonnegativeGap (k s j G : ℕ) : ℝ := max 0 (signedBudgetGap k s j G)
/-- 在比例阈值上加入依赖层数的间距。 原名 w439130.w949381.w148637。-/
def adjustedThreshold (k s j : ℕ) (γ' : ℝ) : ℝ := layerBudget k s j * γ' + layerMargin k s j + separationUnit k s
/-- 取维数除以最小间距的向上取整。 原名 w439130.w949381.w285131。-/
def reciprocalScale (k s : ℕ) : ℕ := ⌈(k : ℝ) / separationUnit k s⌉₊
/-- 将参数代入常数族以限制域中系数的规模。 原名 w439130.w949381.w889255。-/
def fieldCoefficientBound (d n k s : ℕ) : ℕ := arTuple2 d n (reciprocalScale k s)
/-- 按层数放大的几何级数误差额度。 原名 w439130.w949381.w769371。-/
def geometricAllowance (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * smallRatio k) + 2) ^ (j + 1) / (layerBudget k s 1 * smallRatio k)
end valueEqZero_23
/-- 以有限指标集的基数指定系数界。 原名 w439130.w949381.w067630。-/
def coefficientBoundByCard (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := fieldCoefficientBound (Fintype.card ι) n k s
/-- 把原坐标、系数和逐层辅助坐标合并为一个和类型。 原名 w439130.w949381.w534253。-/
abbrev EnlargedLabels (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
/-- 分别使用各个和类型分支上的可判定相等性。 原名 w439130.w949381.w711318。-/
noncomputable instance (priority := high) decidableEnlargedLabels (ι κ φ : Type) (s : ℕ) : DecidableEq (EnlargedLabels ι κ φ s) := Classical.decEq _
/-- 用有限层与系数网格标记辅助求值约束。 原名 w439130.w949381.w996845。-/
abbrev EvaluationLabels (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
/-- 分情况指定原标签和新增标签的层数。 原名 w439130.w949381.w198376。-/
def labelMultiplicity : EnlargedLabels ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n
variable {ι κ φ s k}
variable (κ)
open Classical in
/-- 选择不超过当前阶段的坐标标签。 原名 w439130.w949381.w591434。-/
def labelsThrough (i : Fin s) : Finset (EnlargedLabels ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
/-- 从扩大后的指标中选择基准标签。 原名 w439130.w949381.w708541。-/
def baseLabels : Finset (EnlargedLabels ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}
variable (κ)
open Classical in
/-- 枚举有限系数网格，逐项建立原子限制。 原名 w439130.w949381.w915440。-/
def gridConstraints (i : Fin s) : sm6 (IhCases (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (labelsThrough κ i) (2 * separationUnit k s)))
    ((Finset.univ : Finset (ι → Fin (coefficientBoundByCard ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (labelsThrough κ i) (2 * separationUnit k s)))
/-- 用基准标签形成初始原子约束。 原名 w439130.w949381.w493302。-/
def baseConstraint : sm6 (IhCases (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k))) := .atom (.t (.inl ()) (baseLabels κ) (separationUnit k s))
variable (ι φ s k)
end subgroupElim_2
section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
/-- 在各个标签上分情况定义整数坐标，按阶段保留对应系数。 原名 w439130.w949381.w491099。-/
def extendedCoordinates (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    EvaluationLabels ι s (coefficientBoundByCard ι n s k) → EnlargedLabels ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0
/-- 将原标签嵌入扩大的坐标表。 原名 w439130.w949381.w482171。-/
def embedOriginalLabel (n : ℕ) (v : inrE (fun _ : ι => n)) : inrE (labelMultiplicity ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
/-- 利用原标签的嵌入重命名多项式变量。 原名 w439130.w949381.v602423。-/
def renameOriginal (p : ℕ) [Fact p.Prime] (n : ℕ) : psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s) :=
  rename (embedOriginalLabel (κ := κ) (φ := φ) (s := s) n)
end valBd9
end Arithmetic.ConstTuple
end
end

/- P.M11848 → P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding
   直接导入 P.M23309。-/
section
noncomputable section
namespace Arithmetic.modularCard
open MvPolynomial NumberField
section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}
end Poly
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 整数的对数高度非负。 原名 w439130.v896959.w796135。-/
theorem intLogHeightNonnegative (x : ℤ) : 0 ≤ intHt x := Real.log_nonneg (le_max_left _ _)
end Field
end Arithmetic.modularCard
end
end

/- P.M54017 → P.NumberFieldHouses.EffectiveCurveHeights.IntermediateFieldBound
   直接导入 P.M49103。-/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.ContainsSpecialLinearNumberField
section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}
/-- 对并的幂按两部分的指数分组，给出子空间上界。 原名 w439130.w949381.w576900.w961454。-/
theorem supPowerBound (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))
/-- 将 m 个因子的乘积放入子空间的 m 次幂。 原名 w439130.w949381.w576900.w588314。-/
theorem productInPower {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)
/-- 从乘积生成的描述推出整个幂空间包含于目标。 原名 w439130.w949381.w576900.w771571。-/
theorem powerLeTarget {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow
section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk
/-- 正维数保证维数因子为正。 原名 w439130.w949381.w576900.w898614。-/
theorem dimensionPositive : 0 < dimensionFactor k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold dimensionFactor; positivity
/-- 将缩小比乘回维数平方得到十二分之一。 原名 w439130.w949381.w576900.v455516。-/
theorem smallRatioIdentity : 0 < smallRatio k / (k : ℝ) ^ 2 ∧ smallRatio k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold smallRatio
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
/-- 逐层额度在正层数处严格为正。 原名 w439130.w949381.w576900.w437994。-/
theorem layerBudgetPositive (j : ℕ) : 0 < layerBudget k s (j + 1) := by
  have := dimensionPositive hk
  have := (smallRatioIdentity hk).1
  rw [layerBudget, if_neg (Nat.succ_ne_zero j)]
  positivity
/-- 相邻层之间至少相差十二倍。 原名 w439130.w949381.w576900.w421446。-/
theorem layerGrowth {j : ℕ} (hj : j < s) : 12 * layerBudget k s j ≤ layerBudget k s (j + 1) := by
  cases j with
  | zero => rw [layerBudget, if_pos rfl, mul_zero]; exact (layerBudgetPositive hk 0).le
  | succ j =>
    have e : layerBudget k s (j + 1) = layerBudget k s (j + 1 + 1) * (smallRatio k / (k : ℝ) ^ 2) := by
      rw [layerBudget, layerBudget, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (smallRatioIdentity hk).2 (layerBudgetPositive (s := s) hk (j + 1)).le
    linarith
/-- 利用层间增长率，以末项两倍控制前段总额。 原名 w439130.w949381.w576900.w245655。-/
theorem sumLayerBudgets {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, layerBudget k s (i + 1) ≤ 2 * layerBudget k s j := by
  induction j with
  | zero => simp [layerBudget]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := layerGrowth hk (show j < s by omega)
    have h3 := layerBudgetPositive (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith
/-- 乘上维数因子后，单层额度不超过四分之一。 原名 w439130.w949381.w576900.w094357。-/
theorem scaledBudgetBound (j : ℕ) : dimensionFactor k * layerBudget k s j ≤ 1 / 4 := by
  have hq := dimensionPositive hk
  rw [layerBudget]
  split_ifs
  · norm_num
  · have h1 : (smallRatio k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (smallRatioIdentity hk).1.le (by linarith [(smallRatioIdentity hk).2])
    have e : dimensionFactor k * (1 / (4 * dimensionFactor k) * (smallRatio k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (smallRatio k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith
/-- 重排最小间距的乘除表达式。 原名 w439130.w949381.w576900.w416130。-/
theorem separationUnitFormula : separationUnit k s = layerBudget k s 1 * (smallRatio k / (k : ℝ) ^ 2) / 20 := by
  rw [separationUnit]; ring
/-- 由各因子正性推出最小间距为正。 原名 w439130.w949381.w576900.w316011。-/
theorem separationPositive : 0 < separationUnit k s := by
  have := layerBudgetPositive (s := s) hk 0
  have := (smallRatioIdentity hk).1
  rw [separationUnitFormula hk]; positivity
/-- 比较最小间距与首层额度的相对大小。 原名 w439130.w949381.w576900.w437745。-/
theorem separationSmall {j : ℕ} (hj : j < s) : 240 * separationUnit k s ≤ layerBudget k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (smallRatioIdentity hk).2 (layerBudgetPositive (s := s) hk 0).le
    rw [separationUnitFormula hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := layerGrowth hk hj
    have h3 := layerBudgetPositive (s := s) hk j
    linarith
omit hk in
/-- 从后续项总和中分离当前层的贡献。 原名 w439130.w949381.w576900.w508937。-/
theorem cumulativeRecursion {j : ℕ} (hj : j < s) : cumulativeBudget k s j = cumulativeBudget k s (j + 1) + dimensionFactor k * layerBudget k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [cumulativeBudget, cumulativeBudget, e, Finset.sum_insert (by simp)]
  ring
/-- 比较不同起始层数的累计额度。 原名 w439130.w949381.w576900.w768447。-/
theorem cumulativeMonotone {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : cumulativeBudget k s j ≤ cumulativeBudget k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := cumulativeRecursion (k := k) (show j < s by omega)
    have := mul_pos (dimensionPositive hk) (layerBudgetPositive (s := s) hk j)
    linarith [ih (by omega)]
/-- 以三分之二控制累计额度。 原名 w439130.w949381.w576900.w420102。-/
theorem cumulativeBound (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : cumulativeBudget k s j ≤ 2 / 3 := by
  refine (cumulativeMonotone hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, layerBudget k s i = ∑ i ∈ Finset.range s, layerBudget k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (layerBudget k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sumLayerBudgets hk (le_refl s)) (dimensionPositive hk).le
  have h2 := scaledBudgetBound (s := s) hk s
  have h3 := separationSmall hk hs
  have h4 := scaledBudgetBound (s := s) hk (0 + 1)
  have h5 : 1 ≤ dimensionFactor k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold dimensionFactor; nlinarith
  have h6Impl := le_mul_of_one_le_left (layerBudgetPositive (s := s) hk 0).le h5
  rw [cumulativeBudget, e]
  linarith
/-- 不同层的间距修正至少相差两个最小间距。 原名 w439130.w949381.w576900.w409546。-/
theorem marginGap {i j : ℕ} (h : i < j) (hj : j ≤ s) : layerMargin k s j + 2 * separationUnit k s ≤ layerMargin k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (separationPositive (s := s) hk).le
  unfold layerMargin
  linarith
end Num
end Arithmetic.ConstTuple.ContainsSpecialLinearNumberField
end
end
