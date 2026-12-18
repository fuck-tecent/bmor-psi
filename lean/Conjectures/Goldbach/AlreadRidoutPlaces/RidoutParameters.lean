import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.NullCertificates

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 从多项式的总次数与参数区间出发，比较素数范围与阶乘界。 -/

/- P.M04309 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition
   直接导入 P.M77217、P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 给各个辅助指标指定取值，用多项式代入求值。 原名 w439130.v447140.w881762。-/
def specializeCarrier (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    Pt p (RelationIndex R) (psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n) :=
  fun j => aeval (aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p)) (valueRelations F R j)
/-- 将原指标映入更大的变量集并重命名生成元。 原名 w439130.v447140.w859392。-/
def liftCarrierVariables (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    psIdl (ResGeo.PFC p) (commonDepth n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (fun _ : ValueVariables R => n) :=
  rename fun v => (⟨(originalIndex R v.1.1, v.1.2), v.2⟩ : inrE (fun _ : ValueVariables R => n))
/-- 第三个原坐标的权重为一，其余为零。 原名 w439130.v447140.w369643。-/
def thirdVariableWeight (R : ℕ) : ValueVariables R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0
/-- 由互素性和齐次性，将同时整除纵坐标和取值的素数幂转到横轴系数。 原名 w439130.v447140.w966790。-/
def axisDivisibility : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ evalPair F x y → (l : ℤ) ^ k ∣ evalPair F 1 0
/-- 从整数分解中分出轴系数所吸收的素数，并与剩余部分互素。 原名 w439130.v447140.w163691。-/
def exceptionalDivisor : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    residualCoordinate a₀ y m * commonValuationPart a₀ y m = y.natAbs ∧ commonValuationPart a₀ y m ∣ a₀.natAbs ∧ separatedValuePart a₀ y m ∣ m.natAbs ∧
      m.natAbs / separatedValuePart a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (separatedValuePart a₀ y m) (residualCoordinate a₀ y m)
/-- 控制分组前后截断重数的损失，保留 n 与 r 的比例修正项。 原名 w439130.v447140.w056969。-/
def truncatedExponentBound : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    valuationBucket r v ≤ r ^ 2 ∧ valuationStep r v * valuationBucket r v ≤ v ∧
      (v : ℝ) - ((valuationStep r v * (valuationBucket r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r
/-- 按重数划分素因子，要求各组之间及与剩余部分互素。 原名 w439130.v447140.w019573。-/
def multiplicityGroups : Prop :=
  truncatedExponentBound → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, bucketBase r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (bucketBase r e a₀ y m) (bucketBase r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (bucketBase r e a₀ y m) (residualCoordinate a₀ y m)
/-- 以分组素因子乘积的对数控制截断以上的赋值。 原名 w439130.v447140.w008338。-/
def groupedLogBound : Prop :=
  truncatedExponentBound → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (separatedValuePart a₀ y m) - truncatedLogVal (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (bucketBase r e a₀ y m)
/-- 给出比较辅助多项式次数与取值高度时所需的线性不等式。 原名 w439130.v447140.w993199。-/
def heightBalance : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M lieSubalgebraLieSpan G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ lieSubalgebraLieSpan →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G
/-- 规定特征 p 时变量幂在分层多项式理想中的条件。 原名 w439130.v447140.w726315。-/
def coordinateIdealCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((aevalId p dep (ResGeo.PFC p) i) ^ e * aevalId p dep (ResGeo.PFC p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : inrE dep) : psIdl (ResGeo.PFC p) dep) ^
        ((e - j) * p ^ j)}
/-- 用加权齐次式在扩张坐标中的像控制消失条件。 原名 w439130.v447140.w732225。-/
def homogeneousImageCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : psIdl (ResGeo.PFC p) (commonDepth n))
    (E lam s M : ℝ) (τ : ValueVariables R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 E →
    E ≤ k → A ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittBinary p n F) t → 0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k ⊓
        smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        smDep3 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (thirdVariableWeight R) ((t : ℝ) - 1),
      liftCarrierVariables p n R A - P ∈ sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) *
        smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k
/-- 在固定参数和素特征下要求相关多项式落入指定子模。 原名 w439130.v447140.w416914。-/
def specializedImageCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n), 1 ≤ n → K ≤ k →
    B ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 ((k - K : ℕ) : ℝ) →
    grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (ValueVariables R) ℤ)) ^ K * B ∈
      (Submodule.span (ResGeo.PFC p)
          {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (ValueVariables R) ℤ)) ^ K} ⊔
        sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F)) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k
/-- 规定二元式及其关联多项式在分层投影中的约束。 原名 w439130.v447140.w257447。-/
def derivativeImageCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n), 1 ≤ n → ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 E ⊓
      smDep3 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (thirdVariableWeight R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (ResGeo.PFC p)
          {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (ValueVariables R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F)) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k
/-- 要求辅助坐标变换中所用的多项式像非零。 原名 w439130.v447140.w564700。-/
def nonzeroChartCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (ResGeo.PFC p) (fun _ : ValueVariables (r ^ 2 + 1) => n) (wittVec2 p (ResGeo.PFC p) (encodedPoint r F x y))
      (grpOver p (fun _ : ValueVariables (r ^ 2 + 1) => n) (ResGeo.PFC p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0
/-- 将无重性、坐标条件和 Witt 向量上的见证合成辅助多项式判据。 原名 w439130.v447140.w711812。-/
def auxiliaryFromWitt : Prop :=
  GoodPrimeHeight → WittFactorization → CombineLinearFactors → DifferentiateOrder → HomogeneousDescent → BinaryPowerIdentity → coordinateIdealCondition → homogeneousImageCondition → specializedImageCondition →
    derivativeImageCondition → nonzeroChartCondition → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ → 1 ≤ r → BinaryParameterBounds n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → CommonOrderForm n d e ν → LocalHeightCriterion n d k r K h e t₀
/-- 在二阶情形由二项式尾界推出指数不低于二倍次数的平方根。 原名 w439130.v447140.w834345。-/
def quadraticRootCriterion : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → BinomialAdmissible 2 d κ → Real.sqrt (2 * d) ≤ κ
/-- 对高阶情形选择整数参数，使扰动后的二项式尾和严格小于目标。 原名 w439130.v447140.w231687。-/
def selectTailParameters : Prop :=
  TailScaling → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, BinomialAdmissible n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      HeightParameterBounds n d (integerBudget n d t) (groupingScale n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      BinaryParameterBounds n d (integerBudget n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * upperBinomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1
/-- 在平方根阈值下规定二阶的阶乘参数和辅助条件。 原名 w439130.v447140.w488101。-/
def selectQuadraticParameters : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      HeightParameterBounds 2 d (integerBudget 2 d t) (groupingScale 2 d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      LocalHeightCriterion 2 d (integerBudget 2 d t) (groupingScale 2 d t) K h e t₀
/-- 将轴上整除、赋值分组和高度比较合成取值估计。 原名 w439130.v447140.w423167。-/
def packageTruncationConditions : Prop := axisDivisibility → exceptionalDivisor → truncatedExponentBound → multiplicityGroups → groupedLogBound → heightBalance → LocalToPositive
/-- 按参数的大小分情形取得所需的二元型条件。 原名 w439130.v447140.w774928。-/
theorem splitHeightCases (hC : TailScaling) (hP : selectTailParameters) (hP2 : selectQuadraticParameters) (hK : quadraticRootCriterion)
    (h5 : TailToOrder) (hA : auxiliaryFromWitt) (h1 : GoodPrimeHeight) (h2 : WittFactorization) (h4 : CombineLinearFactors) (h6Impl : DifferentiateOrder)
    (h7 : HomogeneousDescent) (h8Impl : BinaryPowerIdentity) (hW : coordinateIdealCondition) (h9Impl : homogeneousImageCondition) (hY : specializedImageCondition) (hE : derivativeImageCondition)
    (h10Impl : nonzeroChartCondition) : TailBudget := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have aevalCoeff_5 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ groupingScale n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6Impl h7 h8Impl hW h9Impl hY hE h10Impl n d _ _ K h e t₀ ν hd ht hr hA' aevalCoeff_5
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ
/-- 拼合各项高度与多项式条件。 原名 w439130.v447140.w923056。-/
theorem assembleFormConditions (hL : packageTruncationConditions) (h1 : axisDivisibility) (h2 : exceptionalDivisor) (h3 : truncatedExponentBound) (h4 : multiplicityGroups) (h5 : groupedLogBound)
    (h6Impl : heightBalance) : LocalToPositive := hL h1 h2 h3 h4 h5 h6Impl
end Arithmetic.Roth
end
end

/- P.M22961 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.TotalDegreeXPowTotalDegreeMul
   直接导入 P.M58536。-/
section
namespace Arithmetic.Roth
open MvPolynomial
variable {K : Type} [Field K]
/-- 将单项式写成常数与两个变量幂的乘积。 原名 w439130.v447140.w416331。-/
theorem binaryMonomial {i k : Fin 2} (hik : i ≠ k) (t : Fin 2 →₀ ℕ) (c : K) :
    monomial t c = C c * (X i ^ t i * X k ^ t k) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  fin_cases i <;> fin_cases k <;> simp [mul_comm] at hik ⊢
/-- 齐次性使支集中两个坐标的指数之和等于总次数。 原名 w439130.v447140.w697161。-/
theorem binaryExponentSum {i k : Fin 2} (hik : i ≠ k) {f : MvPolynomial (Fin 2) K} {m : ℕ}
    (hf : f.IsHomogeneous m) {t : Fin 2 →₀ ℕ} (ht : t ∈ f.support) : t i + t k = m := by
  have h := hf (mem_support_iff.mp ht)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h
  fin_cases i <;> fin_cases k <;> (simp_all; try omega)
/-- 用给定坐标和次数的约束确定指数向量。 原名 w439130.v447140.w666430。-/
theorem determinedExponent {i k : Fin 2} (hik : i ≠ k) {s t : Fin 2 →₀ ℕ} (hi : t i = s i) (hk : t k = s k) :
    t = s := by
  ext l
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp_all
/-- 以两个变量幂次之和控制乘积的总次数。 原名 w439130.v447140.w122797。-/
theorem binaryProductDegree (i k : Fin 2) (a b : ℕ) :
    (X i ^ a * X k ^ b : MvPolynomial (Fin 2) K).totalDegree ≤ a + b :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow])
/-- 从非空支集中选一个指定坐标指数最小的项。 原名 w439130.v447140.w098619。-/
theorem minimalCoordinate {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) (k : Fin 2) :
    ∃ s ∈ f.support, ∀ t ∈ f.support, s k ≤ t k :=
  f.support.exists_min_image (fun t => t k)
    (Finset.nonempty_iff_ne_empty.mpr fun h => hf (support_eq_empty.mp h))
/-- 用原式与单个变量幂的有界次数倍式表示目标。 原名 w439130.v447140.w210852。-/
def BoundedBezout (f : MvPolynomial (Fin 2) K) (k : Fin 2) (m N D : ℕ) (g : MvPolynomial (Fin 2) K) : Prop :=
  ∃ u v : MvPolynomial (Fin 2) K, g = u * f + v * X k ^ N ∧ u.totalDegree ≤ D - m ∧ v.totalDegree ≤ D - N
/-- 两个系数式均取零，表示零多项式。 原名 w439130.v447140.w210852.v665726。-/
theorem BoundedBezout.zeroBezout {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ} : BoundedBezout f k m N D 0 :=
  ⟨0, 0, by ring, by simp, by simp⟩
/-- 将两个有界次数表示逐项相加。 原名 w439130.v447140.w210852.add。-/
theorem BoundedBezout.add {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ} {g₁ g₂ : MvPolynomial (Fin 2) K}
    (h₁ : BoundedBezout f k m N D g₁) (h₂ : BoundedBezout f k m N D g₂) : BoundedBezout f k m N D (g₁ + g₂) := by
  obtain ⟨u₁, v₁, rfl, hu₁, hv₁⟩ := h₁
  obtain ⟨lamSm, v₂, rfl, hu₂, hv₂⟩ := h₂
  exact ⟨u₁ + lamSm, v₁ + v₂, by ring, (totalDegree_add _ _).trans (max_le hu₁ hu₂),
    (totalDegree_add _ _).trans (max_le hv₁ hv₂)⟩
/-- 建立单项式的有界次数表示。 原名 w439130.v447140.w210852.v338785。-/
theorem BoundedBezout.bezoutMonomial {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ} {g : MvPolynomial (Fin 2) K}
    (c : K) (h : BoundedBezout f k m N D g) : BoundedBezout f k m N D (C c * g) := by
  obtain ⟨u, v, rfl, hu, hvAux⟩ := h
  exact ⟨C c * u, C c * v, by ring, (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hu),
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hvAux)⟩
/-- 对单项式指数递推，维持次数预算。 原名 w439130.v447140.w433093。-/
theorem reduceExponent {i k : Fin 2} (hik : i ≠ k) {f : MvPolynomial (Fin 2) K} {m : ℕ}
    (hf : f.IsHomogeneous m) {s : Fin 2 →₀ ℕ} (hs : s ∈ f.support) (hminImpl : ∀ t ∈ f.support, s k ≤ t k)
    (N : ℕ) : ∀ a b : ℕ, s k ≤ b → m + N ≤ a + b + 1 + s k →
      BoundedBezout f k m N (a + b) (X i ^ a * X k ^ b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b hb hab
  by_cases isIntegralAdjoin_72 : N ≤ b
  · refine ⟨0, X i ^ a * X k ^ (b - N), ?_, by simp, ?_⟩
    · rw [zero_mul, zero_add, mul_assoc, ← pow_add, Nat.sub_add_cancel isIntegralAdjoin_72]
    · exact (binaryProductDegree i k a (b - N)).trans (by omega)
  push_neg at isIntegralAdjoin_72
  have hsum := binaryExponentSum hik hf hs
  have hsi : s i ≤ a := by omega
  have hc0 : f.coeff s ≠ 0 := mem_support_iff.mp hs
  have hsplit : f = monomial s (f.coeff s) + ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    (as_sum f).trans (Finset.add_sum_erase f.support (fun t => monomial t (f.coeff t)) hs).symm
  have hmono : monomial s (f.coeff s) = f - ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    eq_sub_iff_add_eq.mpr hsplit.symm
  have h1 : X i ^ a * X k ^ b =
      C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)) * monomial s (f.coeff s) := by
    rw [binaryMonomial hik]
    have e1 : (X i : MvPolynomial (Fin 2) K) ^ a = X i ^ (a - s i) * X i ^ s i := by
      rw [← pow_add, Nat.sub_add_cancel hsi]
    have e2 : (X k : MvPolynomial (Fin 2) K) ^ b = X k ^ (b - s k) * X k ^ s k := by
      rw [← pow_add, Nat.sub_add_cancel hb]
    have hC : C (f.coeff s)⁻¹ * C (f.coeff s) = (1 : MvPolynomial (Fin 2) K) := by
      rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    rw [e1, e2]
    linear_combination (-(X i ^ (a - s i) * X i ^ s i * (X k ^ (b - s k) * X k ^ s k))) * hC
  have h2 : X i ^ a * X k ^ b = C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)) * f +
      ∑ t ∈ f.support.erase s,
        C (-((f.coeff s)⁻¹ * f.coeff t)) * (X i ^ (a - s i + t i) * X k ^ (b - s k + t k)) := by
    rw [h1, hmono, mul_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [binaryMonomial hik, pow_add, C_neg, C_mul]
    ring
  rw [h2]
  refine BoundedBezout.add ⟨C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)), 0, by ring, ?_, by simp⟩ ?_
  · exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (binaryProductDegree i k _ _).trans (by omega))
  · refine Finset.sum_induction _ (BoundedBezout f k m N (a + b)) (fun _ _ => BoundedBezout.add) BoundedBezout.zeroBezout
      fun t ht => BoundedBezout.bezoutMonomial _ ?_
    obtain ⟨htsImpl, htf⟩ := Finset.mem_erase.mp ht
    have hPrimesLog := binaryExponentSum hik hf htf
    have mulIdentity_19 : s k < t k := by
      refine lt_of_le_of_ne (hminImpl t htf) fun h => htsImpl (determinedExponent hik ?_ h.symm)
      omega
    have hab' : a - s i + t i + (b - s k + t k) = a + b := by omega
    have key := ih (a - s i + t i) (by omega) (b - s k + t k) (by omega) (by omega)
    rwa [hab'] at key
/-- 将单项式表示合并，推得齐次式整除判据。 原名 w439130.v447140.w869317。-/
theorem homogeneousDivision : BinaryPowerIdentity := by
  intro K _ h δ H hh hhom hδ
  have e1 : (X 1 : MvPolynomial (Fin 2) K) ^ (2 * H) = X 1 ^ (H + δ) * X 1 ^ (H - δ) := by
    rw [← pow_add]; congr 1; omega
  constructor
  · obtain ⟨s, hs, hminImpl⟩ := minimalCoordinate hh 1
    have hsum := binaryExponentSum (by decide : (0 : Fin 2) ≠ 1) hhom hs
    obtain ⟨u, v, huv, hu, hvAux⟩ := reduceExponent (by decide : (0 : Fin 2) ≠ 1) hhom hs hminImpl
      (2 * H + δ) (2 * H) (H + δ) (by omega) (by omega)
    refine ⟨u, v, hu.trans (by omega), hvAux.trans (by omega), ?_⟩
    have e2 : (X 1 : MvPolynomial (Fin 2) K) ^ (3 * H) = X 1 ^ (2 * H + δ) * X 1 ^ (H - δ) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, e1, e2]
    linear_combination (X 1 : MvPolynomial (Fin 2) K) ^ (H - δ) * huv
  · obtain ⟨s, hs, hminImpl⟩ := minimalCoordinate hh 0
    have hsum := binaryExponentSum (by decide : (1 : Fin 2) ≠ 0) hhom hs
    obtain ⟨u, v, huv, hu, hvAux⟩ := reduceExponent (by decide : (1 : Fin 2) ≠ 0) hhom hs hminImpl
      (3 * H) (H + δ) (2 * H) (by omega) (by omega)
    refine ⟨u, X 1 ^ (H - δ) * v, hu.trans (by omega),
      (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow]; omega), ?_⟩
    rw [mul_pow, e1]
    linear_combination (X 1 : MvPolynomial (Fin 2) K) ^ (H - δ) * huv
end Arithmetic.Roth
end

/- P.M28021 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.MvPolynomialFinSuccEquiv
   直接导入 P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth
namespace SquarefreeBinary
open Polynomial
/-- 计算增添首坐标后第二个坐标的值。 原名 w439130.v447140.w000119.w714259。-/
theorem consSecond (k : ℕ) (m : Fin 1 →₀ ℕ) : Finsupp.cons k m 1 = m 0 := Finsupp.cons_succ 0 k m
/-- 展开两个指标的有限和。 原名 w439130.v447140.w000119.w866188。-/
theorem twoCoordinateSum (μ : Fin 2 →₀ ℕ) : Finsupp.weight (1 : Fin 2 → ℕ) μ = μ 0 + μ 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
/-- 按首坐标和唯一尾坐标分解总次数。 原名 w439130.v447140.w000119.w101148。-/
theorem consTotal (k : ℕ) (m : Fin 1 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = k + m 0 := by
  rw [twoCoordinateSum, Finsupp.cons_zero, consSecond]
/-- 单变量单位权的加权和就是该坐标指数。 原名 w439130.v447140.w000119.w720023。-/
theorem singletonWeight (m : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ : Fin 1 => (1 : ℤ)) m = (m 0 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp
/-- 将二元齐次式转为一元式，第 k 个系数的权为总次数减 k。 原名 w439130.v447140.w000119.w538390。-/
theorem univariateCoefficientWeight {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv R 1 F).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [consTotal] at h
  rw [singletonWeight]
  omega
/-- 超过齐次次数后所有系数消失。 原名 w439130.v447140.w000119.w566172。-/
theorem coefficientAboveDegree {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) {k : ℕ} (hk : d < k) : (MvPolynomial.finSuccEquiv R 1 F).coeff k = 0 := by
  by_contra hNeInProof
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hNeInProof
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [consTotal] at h
  omega
/-- 计算最高次项系数。 原名 w439130.v447140.w000119.w089804。-/
theorem topCoefficient {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) :
    (MvPolynomial.finSuccEquiv R 1 F).coeff d = MvPolynomial.C (F.coeff (Finsupp.cons d 0)) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; rfl
  · by_contra hm
    have hw : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons d m) = d := hF hm
    rw [consTotal] at hw
    apply h
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
/-- 将点 (1,0) 处的取值识别为横轴最高次项系数。 原名 w439130.v447140.w000119.w174107。-/
theorem evaluateAxis {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    evalPair F 1 0 = F.coeff (Finsupp.cons d 0) := by
  have h0 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 0 = d := Finsupp.cons_zero d 0
  have h1 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 1 = 0 := consSecond d 0
  unfold evalPair
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.cons d 0)]
  · simp [Fin.prod_univ_two, h0, h1]
  · intro μ hμ hNeInProof
    have hw : μ 0 + μ 1 = d := by
      have h := hF (MvPolynomial.mem_support_iff.mp hμ)
      rwa [twoCoordinateSum] at h
    have hμ1 : μ 1 ≠ 0 := by
      intro hμ1
      apply hNeInProof
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [h0]; omega
      · rw [h1]; exact hμ1
    simp [Fin.prod_univ_two, hμ1]
  · intro h
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]
/-- 利用只有一个可能非零的指数计算多项式在一点的值。 原名 w439130.v447140.w000119.w495099。-/
theorem singletonSupport {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (W : ℤ)
    (hq : q.IsWeightedHomogeneous (fun _ => (1 : ℤ)) W) :
    ∃ m, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff m ∧ ∀ m', q.coeff m' ≠ 0 → m' = m := by
  have huniq : ∀ m m', q.coeff m ≠ 0 → q.coeff m' ≠ 0 → m' = m := by
    intro m m' h h'
    have e1 := hq h
    have e2 := hq h'
    rw [singletonWeight] at e1 e2
    have e3Impl : m' 0 = m 0 := by omega
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact e3Impl
  by_cases hq0Impl : q = 0
  · exact ⟨0, by simp [hq0Impl], fun m' h => by simp [hq0Impl] at h⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hq0Impl
  refine ⟨m, ?_, fun m' h' => huniq m m' hm h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single m (fun m' hm' hNeInProof => ?_) (fun hm' => ?_)
  · exact absurd (huniq m m' hm (MvPolynomial.mem_support_iff.mp hm')) hNeInProof
  · exact absurd (MvPolynomial.mem_support_iff.mpr hm) hm'
/-- 一元求导后按照次数移动重排系数的齐次权重。 原名 w439130.v447140.w000119.w024851。-/
theorem derivativeCoefficientWeight {R : Type*} [CommRing R] {D : ℤ}
    {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (k : ℕ) :
    ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := by
  have e : (derivative P).coeff k = (k + 1) • P.coeff (k + 1) := by
    rw [coeff_derivative, nsmul_eq_mul]; push_cast; ring
  have h := hP (k + 1)
  have hw : D - ((k + 1 : ℕ) : ℤ) = D - 1 - k := by push_cast; ring
  rw [hw] at h
  have hm : P.coeff (k + 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := h
  rw [e]
  exact nsmul_mem hm (k + 1)
/-- 分别计算 Sylvester 矩阵两组列中各项的权重。 原名 w439130.v447140.w000119.w671108。-/
theorem sylvesterEntryWeight {R : Type*} [CommRing R] {D₁ D₂ : ℤ}
    {f g : (MvPolynomial (Fin 1) R)[X]} (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₁ - k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₂ - k))
    (i j : Fin (m + n)) :
    (sylvester f g m n i j).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      (Fin.addCases (fun j : Fin m => D₂ + ((j : ℕ) : ℤ)) (fun j : Fin n => D₁ + ((j : ℕ) : ℤ)) j -
        ((i : ℕ) : ℤ)) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hg ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hf ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
/-- 行列式的每个排列项权重相同，故其和仍加权齐次。 原名 w439130.v447140.w000119.w998783。-/
theorem determinantWeight {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - ((τ i : ℕ) : ℤ)) = ∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum
/-- 在特征零情形用首项计算导数的自然次数。 原名 w439130.v447140.w000119.w338210。-/
theorem degreeOfDerivative {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _
/-- 排除两个多项式共有的正次数素因子。 原名 w439130.v447140.w000119.w129140。-/
theorem noCommonPositivePrime {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f : B[X]) : ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) → f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have hq0Impl : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with hq1Impl | hq1Impl
      · have e : g1 * A = a * C' := by
          apply mul_left_cancel₀ hq0Impl
          calc q * (g1 * A) = q * g1 * A := by ring
            _ = q * a * C' := hgA
            _ = q * (a * C') := by ring
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul hq0Impl ha, hq1Impl, zero_add]
        exact this
      · exact (hpr q hq hq1Impl (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := by
        apply mul_left_cancel₀ hq0Impl
        calc q * (g * A1) = g * (q * A1) := by ring
          _ = q * a * C' := hgA
          _ = q * (a * C') := by ring
      have := ih g A1 C' e hA1 ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul hq0Impl ha, natDegree_mul hq0Impl hA1]
      omega
/-- 利用导子的乘积法则排除重复整除情形。 原名 w439130.v447140.w000119.w211741。-/
theorem derivativeDivisorContradiction {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X])
    (hf : Squarefree f) (h : B[X]) (hh : Prime h) (h1 : 0 < h.natDegree) (hdfImpl : h ∣ f)
    (hdfImpl_2 : h ∣ derivative f) : False := by
  obtain ⟨q, rfl⟩ := hdfImpl
  rw [derivative_mul] at hdfImpl_2
  have h2 : h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp hdfImpl_2
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have hd0Impl : derivative h ≠ 0 := by
      intro h0
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 hd0Impl
    rw [degreeOfDerivative] at this
    omega
  · obtain ⟨s, rfl⟩ := h3
    exact hh.not_isUnit (hf h ⟨s, by ring⟩)
/-- 由不存在公共因子推出结式非零。 原名 w439130.v447140.w000119.w741894。-/
theorem resultantNonzero {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hd0Impl : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hdegImpl : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hd0Impl
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have hNatDegreeEqBy : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hd0Impl ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, singleIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hc2Impl, evalIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set b0Impl := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hOneLeC_3 : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hC2NeNonZeroDivisors : c2 ≠ 0 := nonZeroDivisors.ne_zero hc2Impl
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [singleIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb' : map ι b0Impl = C (ι c2) * b' := by
    rw [evalIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key : g * (C c2 * a0) = f * (C c1 * b0Impl) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have hOneLeInvIdentity : ι c1 ≠ 0 := fun h => hOneLeC_3 (inj (h.trans (map_zero ι).symm))
  have hSubringIdentityNeRoot : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hOneLeInvIdentity) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hC2NeNonZeroDivisors) hSubringIdentityNeRoot
  have hle := noCommonPositivePrime f g (C c2 * a0) (C c1 * b0Impl) key hα hf hfg
  rw [natDegree_C_mul hC2NeNonZeroDivisors, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hOneLeInvIdentity] at hle
  omega
/-- 交换系数环映射与分离首变量的同构。 原名 w439130.v447140.w000119.w224677。-/
theorem coefficientMapCommutes {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]
/-- 无重因子性质在环同构下保留。 原名 w439130.v447140.w000119.w068419。-/
theorem squarefreeEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2
/-- 将齐次式无重性转为该式与导数的结式非零。 原名 w439130.v447140.w000119.v472125。-/
theorem derivativeResultantNonzero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : evalPair F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) := coefficientMapCommutes _ F
  have hSquarefreeEqBy : Squarefree ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefreeEquiv (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((evalPair F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, topCoefficient hF, evaluateAxis hF, MvPolynomial.map_C]
    rfl
  have hdegImpl : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, coefficientAboveDegree hF hk, map_zero]
  have hMvPolynomialDistinct_3 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have hMvPolynomialIdentity_8 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm hdegImpl (le_natDegree_of_ne_zero hMvPolynomialDistinct_3)
  have hDerivativeMvPolynomial : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [degreeOfDerivative, hMvPolynomialIdentity_8]
  intro h0
  apply resultantNonzero (fun h => hMvPolynomialDistinct_3 (by rw [h, coeff_zero]))
    (derivativeDivisorContradiction _ hSquarefreeEqBy)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← hDerivativeMvPolynomial, ← hMvPolynomialIdentity_8] at this
  exact this
/-- 选择不整除给定整数的素数，排除该整数在特征 p 中消失。 原名 w439130.v447140.w000119.w829185。-/
theorem castNonzeroAtGoodPrime (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (APF.ResGeo.PFC p) c ≠ 0 := by
  have : CharP (APF.ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (APF.ResGeo.PFC p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (APF.ResGeo.PFC p) p]
  exact hc
set_option maxHeartbeats 900000 in
/-- 将无重性传给换系数后的多项式。 原名 w439130.v447140.w000119.w599089。-/
theorem squarefreeAfterMap {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hdegImpl : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (evalPair F 1 0))
    (ha : ψ (evalPair F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have hGt_9 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [coefficientMapCommutes, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hNatDegreeLeN_2 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (evalPair F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have hDegreeEqWithBot : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, hdegImpl k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at hGt_9 hres hNatDegreeLeN_2 hDegreeEqWithBot
  have hDerivativeIdentity_9 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hDegreeEqWithBot 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) hDegreeEqWithBot hDerivativeIdentity_9
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have tendstoAtTop_26 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    obtain ⟨y, hy⟩ := hx
    refine ⟨MvPolynomial.finSuccEquiv K 1 y, ?_⟩
    rw [← hGt_9, hy, map_mul, map_mul]
  obtain ⟨h, hh⟩ := tendstoAtTop_26
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q := ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have h6Impl : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (evalPair F 1 0)) := by
    rw [← hNatDegreeLeN_2]
    have h1Impl : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q := by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1Impl d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit h6Impl ((Ne.isUnit ha).map MvPolynomial.C)
  have h8Impl : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h9Impl := h8Impl.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h9Impl
/-- 将结式化为 Sylvester 矩阵行列式。 原名 w439130.v447140.w000119.w685292。-/
theorem resultantAsDeterminant {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl
/-- 对结式作单变量系数特化以识别其值。 原名 w439130.v447140.w000119.w885956。-/
theorem resultantCoefficientSpecialization {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := determinantWeight (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (sylvesterEntryWeight m n hP (derivativeCoefficientWeight hP))
  rw [← resultantAsDeterminant] at hW
  exact singletonSupport _ _ hW
/-- 由系数绝对值和控制指定系数的绝对值。 原名 w439130.v447140.w000119.w180868。-/
theorem entryByMass (F : MvPolynomial (Fin 2) ℤ) (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ formMass F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold formMass
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
set_option maxHeartbeats 900000 in
/-- 将多项式系数上界传到 Sylvester 矩阵各项。 原名 w439130.v447140.w000119.w810856。-/
theorem boundSylvesterEntry (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤ B := by
  induction j using Fin.addCases
  · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · rw [Int.cast_zero, abs_zero]; exact hB
  · rw [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · rw [Int.cast_zero, abs_zero]; exact hB
/-- 按排列展开行列式，以阶乘乘系数界的幂控制其大小。 原名 w439130.v447140.w000119.w844373。-/
theorem resultantByFactorial (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using boundSylvesterEntry f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h
/-- 对阶乘上界取对数并统一成次数多项式界。 原名 w439130.v447140.w000119.w155355。-/
theorem factorialLogEstimate {d N : ℕ} {A Cc L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (hCoeffMemL : A ≤ L)
    (hcomapImpl : 1 ≤ Cc) (hC : Cc ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * Cc) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have hL1Impl : 1 ≤ L := hA1.trans hCoeffMemL
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLogBound : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have hLogIdentity_11 : 0 ≤ Real.log L := Real.log_nonneg hL1Impl
  have hLogEqBy : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogEqLogNonneg_19 : 0 ≤ Real.log d := Real.log_nonneg hd1Impl
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hNpos.le)
  have hNormEqLtOfLeOfLt_3 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hL0Impl : (0 : ℝ) < L := by linarith
  have hd0Impl : (0 : ℝ) < d := by linarith
  have hCc : Real.log Cc ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul hNormEqLtOfLeOfLt_3.ne' (by positivity), Real.log_pow, Real.log_mul hd0Impl.ne' hL0Impl.ne'] at this
    exact this
  have extraInProof : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) hCoeffMemL
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < Cc).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul hLogBound (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right hLogBound (by positivity)
  have hd2Impl : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have hD3EqAdd : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have distInProof_14 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right distInProof_14 hLogIdentity_11]
/-- 以齐次式次数和系数范数给出结式的对数上界。 原名 w439130.v447140.w000119.w058253。-/
theorem logarithmicResultantBound {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d) (ha : evalPair F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (logHeightLeFinrank : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    intHt (evalPair F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (formMass F)) := by
  have hMvPolynomialEqZero_2 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact univariateCoefficientWeight hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d (d - 1) := by
    rw [← logHeightLeFinrank, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have hL0Impl : 0 ≤ formMass F := by unfold formMass; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ formMass F := by
    intro k
    obtain ⟨m, hm, -⟩ := singletonSupport (P.coeff k) _ (hMvPolynomialEqZero_2 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact entryByMass F _
  have rEqZero : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, coefficientAboveDegree hhom hk, map_zero]
  have hDerivativeEqBy_3 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * formMass F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ formMass F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) hL0Impl
        _ = d * formMass F := mul_comm _ _
    · rw [rEqZero (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hL0Impl
  have hres := resultantByFactorial f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) hL0Impl)
    (fun k => (hfB k).trans (le_mul_of_one_le_left hL0Impl hd1Impl)) hDerivativeEqBy_3
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((evalPair F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hCoeffMemL : |((evalPair F 1 0 : ℤ) : ℝ)| ≤ formMass F := by rw [evaluateAxis hhom]; exact entryByMass F _
  have hcomapImpl : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold intHt
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 hcomapImpl)]
  exact factorialLogEstimate hd (by omega) hA1 hCoeffMemL hcomapImpl hres
/-- 在避开例外素数时保留约化后的无重性。 原名 w439130.v447140.w000119.w537036。-/
theorem squarefreeModPrime (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ evalPair F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (APF.ResGeo.PFC p)) F) := by
  refine squarefreeAfterMap (K := APF.ResGeo.PFC p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact coefficientAboveDegree hhom hk)
    (by rw [← hP, topCoefficient hhom, evaluateAxis hhom]) (castNonzeroAtGoodPrime p hpa) ?_
  intro h
  apply castNonzeroAtGoodPrime p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp
end SquarefreeBinary
open Polynomial SquarefreeBinary in
/-- 从非零结式及其显式高度界得到坏素数控制。 原名 w439130.v447140.w569215。-/
theorem controlBadPrimes : GoodPrimeHeight := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have hMvPolynomialEqZero_2 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact univariateCoefficientWeight hhom k
  have hr0 := derivativeResultantNonzero hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, logHeightLeFinrank, huniq⟩ := resultantCoefficientSpecialization hMvPolynomialEqZero_2 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨evalPair F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    logarithmicResultantBound hP hd hhom ha m0 logHeightLeFinrank hc, ?_⟩
  intro p _ hpD
  have hpa : ¬ (p : ℤ) ∣ evalPair F 1 0 := fun h => hpD (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => hpD (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefreeModPrime p hP hd hhom m0 hpa hpc⟩
end Arithmetic.Roth
end
end

/- P.M48624 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.IccSubNonneg
   直接导入 P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth
open Polynomial
/-- 用 Bernstein 基的高次项之和构造尾概率多项式。 原名 w439130.v447140.w576151。-/
private def bernsteinTail (m : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1), bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)
/-- 将二项式尾和识别为 Bernstein 多项式的取值。 原名 w439130.v447140.w195660。-/
private theorem tailAsEvaluation (m : ℕ) (s : ℝ) :
    upperBinomialTail (m + 1) s = (bernsteinTail m).eval s := by
  rw [upperBinomialTail, bernsteinTail, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m + 1 := Finset.mem_range.mp hi
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show m + 1 - 1 - i = 2 * m + 1 - (m + 1 + i) by omega]
  simp [bernsteinPolynomial]
/-- 逐项求导并抵消中间项，留下中央的 Bernstein 基函数。 原名 w439130.v447140.w375887。-/
private theorem tailDerivative (m : ℕ) :
    derivative (bernsteinTail m) = ((2 * m + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ (2 * m) m := by
  have h : ∀ i, derivative (bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)) =
      ((2 * m + 1 : ℕ) : ℝ[X]) * (bernsteinPolynomial ℝ (2 * m) (m + i) -
        bernsteinPolynomial ℝ (2 * m) (m + (i + 1))) := by
    intro i
    rw [show m + 1 + i = m + i + 1 by omega, bernsteinPolynomial.derivative_succ,
      show 2 * m + 1 - 1 = 2 * m by omega, Nat.add_assoc m i 1]
  have hs := Finset.sum_range_sub' (fun i => bernsteinPolynomial ℝ (2 * m) (m + i)) (m + 1)
  rw [bernsteinTail, derivative_sum, Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hs,
    bernsteinPolynomial.eq_zero_of_lt ℝ (show 2 * m < m + (m + 1) by omega), add_zero,
    sub_zero]
/-- 在左半区间比较导函数的值。 原名 w439130.v447140.w505658。-/
private theorem tailDerivativeMonotone (m : ℕ) :
    MonotoneOn (fun x => (derivative (bernsteinTail m)).eval x) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have e : ∀ z : ℝ, (derivative (bernsteinTail m)).eval z =
      ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) * (z * (1 - z)) ^ m := by
    intro z
    rw [tailDerivative, bernsteinPolynomial, show 2 * m - m = m by omega]
    simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one, mul_pow]
    ring
  simp only [e]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ m) (by positivity)
  · nlinarith [hx.1, hx.2]
  · nlinarith [hx.1, hx.2, hy.1, hy.2]
/-- 导数单调推出二项式尾和在左半区间凸。 原名 w439130.v447140.w550601。-/
private theorem tailConvex (m : ℕ) : ConvexOn ℝ (Set.Icc 0 (1 / 2)) (upperBinomialTail (m + 1)) := by
  have hf : upperBinomialTail (m + 1) = fun s => (bernsteinTail m).eval s := funext (tailAsEvaluation m)
  have hd :
      deriv (fun s => (bernsteinTail m).eval s) = fun x => (derivative (bernsteinTail m)).eval x :=
    funext fun x => Polynomial.deriv _
  rw [hf]
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (Polynomial.continuous _).continuousOn
    (Polynomial.differentiable _).differentiableOn ?_
  rw [interior_Icc, hd]
  exact (tailDerivativeMonotone m).mono Set.Ioo_subset_Icc_self
/-- 在原点每个尾项都消失。 原名 w439130.v447140.w565253。-/
private theorem tailAtZero (m : ℕ) : upperBinomialTail (m + 1) 0 = 0 := by
  simp [upperBinomialTail]
/-- 用凸性和原点值控制参数缩小时的二项式尾和。 原名 w439130.v447140.w607924。-/
theorem tailScaling : TailScaling := by
  intro n c s hn hc0 hc1 hs0 hs1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (tailConvex m).2 (show s ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨hs0, hs1⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) by norm_num) hc0 (sub_nonneg.2 hc1) (by ring)
  simpa [tailAtZero] using h
end Arithmetic.Roth
end
end

/- P.M64716 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.PrimeRangeCondition
   直接导入 P.M58536。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 为第零坐标赋予单位权。 原名 w439130.v447140.w330731。-/
def initialSlotWeight : Fin 2 → ℝ := fun l => if l = 0 then 1 else 0
/-- 选取总权等于指定值的多重指数。 原名 w439130.v447140.w855480。-/
def equalWeightSet (p n : ℕ) (e : ℝ) : Set (ProjH (commonDepth n)) := {a | idlEqP p 1 a = e}
/-- 在等权指数中增加第零坐标方向的次数条件。 原名 w439130.v447140.w727083。-/
def slicedWeightSet (p n : ℕ) (e ν : ℝ) : Set (ProjH (commonDepth n)) := {a | idlEqP p 1 a = e ∧ idlEqP p initialSlotWeight a < ν}
/-- 要求由两个 Witt 向量生成的数据服从规定层数的约束。 原名 w439130.v447140.w118175。-/
def wittSubfieldCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ResGeo.PFC p)), (α.coeff 0 ≠ 0 ∨ β.coeff 0 ≠ 0) →
    ∃ σ : psIdl (ResGeo.PFC p) (commonDepth n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (commonDepth n), Function.Injective σ ∧
      (∀ (γ : ℝ) (Q : psIdl (ResGeo.PFC p) (commonDepth n)), Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 γ →
        σ Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 γ) ∧
      ∀ (t : ℝ) (Q : psIdl (ResGeo.PFC p) (commonDepth n)),
        Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (aevalId p (commonDepth n) (ResGeo.PFC p) 0) t →
        σ Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) t
/-- 以扰动后的尾概率严格界保证切片基数小于总基数的给定比例。 原名 w439130.v447140.w645061。-/
def sliceCardCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d e ν : ℕ), 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * upperBinomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
    d * (slicedWeightSet p n e ν).ncard < (equalWeightSet p n e).ncard
end Arithmetic.Roth
end
end

/- P.M02091 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.Factorial
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
/-- 对二项式尾和逐项证明非负。 原名 w439130.v447140.w177023。-/
private theorem tailNonnegative (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ upperBinomialTail n s := by
  unfold upperBinomialTail
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity
/-- 在倍率修正后仍保持尾和的严格不等式。 原名 w439130.v447140.w801942。-/
private theorem strictTailAfterPerturbation (hC : TailScaling) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * upperBinomialTail n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (hValueNonneg_21 : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * upperBinomialTail n s < 1 := by
  have hValueNonneg_22 : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hDivPosIdentity : 0 ≤ 1 / κ := (one_div_pos.mpr hValueNonneg_22).le
  have hκs : 0 ≤ κ * s := mul_nonneg hValueNonneg_22.le hs0
  have hI0 : 0 ≤ upperBinomialTail n (1 / κ) := tailNonnegative n hDivPosIdentity (by linarith)
  have hcvx : upperBinomialTail n ((κ * s) * (1 / κ)) ≤ (κ * s) * upperBinomialTail n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) hDivPosIdentity hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s hValueNonneg_22.ne'
  rw [hss] at hcvx
  have isIntegralInProof_188 : (d : ℝ) * upperBinomialTail n s ≤ 1 - η := by
    calc (d : ℝ) * upperBinomialTail n s ≤ d * ((κ * s) * upperBinomialTail n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * upperBinomialTail n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have hExpEqBy_14 : 0 < 4 / e := div_pos (by norm_num) he
  have hToRealEqENNReal : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hExpEqBy_80 : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n hExpEqBy_14.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hValueNonneg_21.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * upperBinomialTail n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * upperBinomialTail n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left isIntegralInProof_188 hToRealEqENNReal.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt hToRealEqENNReal
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right hExpEqBy_80 (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero
/-- 组合整数取整和扰动估计，给出高阶情形的参数。 原名 w439130.v447140.w066494。-/
theorem chooseTailParameters : selectTailParameters := by
  intro hC n d t hn hd κ hκ hβ
  obtain ⟨hCardBound_13, lamInProof_90⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with hAddIdentity_9
  set e : ℕ := baseDegree n d t with he
  set K : ℕ := degreeCorrection n d t with hK
  set h : ℕ := combinedScale n d t with hh
  set r : ℕ := groupingScale n d t with hr
  set k : ℕ := integerBudget n d t with hk
  have hEEqPow : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have hKEqAdd : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hHEqFactorial : h = squaredScale (2 * (n - 1)) e + K + 4 * n := rfl
  have hFactorialEqAdd : enlargedScale n d t = 6 * h + e + 8 * (d + 2) := rfl
  have hREqAdd : r = 2 * n * (d + 1) * (t + 1) := rfl
  have hKEqFactorial : k = (r ^ 2 + 1) * (enlargedScale n d t + (d + 2 * rothSize d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have hFactorialEqBy_8 : (r ^ 2 + 1) * enlargedScale n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show enlargedScale n d t ≤ enlargedScale n d t + (d + 2 * rothSize d t + 2) ^ 8 + 1 by omega)
    omega
  have hLeTransIdentity_90 : enlargedScale n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hFactorialEqBy_8
  have hr2Impl : 2 ≤ r := by
    rw [hREqAdd]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have hPowEqBy_124 : 64 * d ^ 2 ≤ e := by
    rw [hEEqPow]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have hPowEqLeTrans_49 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have hMulDivAssoc_2 : 4 ≤ e := by omega
  have toIntegerInProof : (2 * d) ^ 3 ≤ K := by
    have hdd : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ hdd
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le hPowEqBy_124)
      _ = K := hKEqAdd.symm
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1Impl : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have filterInProof_54 : 0 < β := by rw [hAddIdentity_9]; positivity
  have hAddBound_15 : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have hn0Impl : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0Impl : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hValueNonneg_22 : 0 < κ := by linarith
  have hAddIdentity_77 : κ + β ≤ d := by linarith
  have hLogFactorial : κ ≤ d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [hEEqPow]; push_cast; ring
  have hByIdentity_77 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast hMulDivAssoc_2
    linarith
  have hBijectiveKerEqSpanEq : (0 : ℝ) < (e : ℝ) + 4 := by linarith
  have effectiveForm_25 : β * e = 32 * n * d ^ 2 := by
    rw [heR, hAddIdentity_9, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self ht1Impl.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [hREqAdd]; push_cast; ring
  have hIsRootEqMemRoots : β * r = 2 * n * (d + 1) := by
    rw [hrR, hAddIdentity_9, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self ht1Impl.ne', mul_one]
  set η : ℝ := β / (4 * κ) with antidiagonalTupleInProof_5
  have hMulIdentity_89 : 4 * κ * η = β := by
    rw [antidiagonalTupleInProof_5, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hValueNonneg_22).ne'
  have hValueNonneg_21 : 0 < η := div_pos filterInProof_54 (by linarith)
  have hAlgebraMapEqMapPow_2 : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hCardBound_13 hValueNonneg_21.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg filterInProof_54.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with hxdef
  have hMulEqAdd_3 : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [hxdef, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hValueNonneg_22.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hBijectiveKerEqSpanEq.le) hValueNonneg_22.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have hAddEqBy_43 : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [effectiveForm_25]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq hBijectiveKerEqSpanEq.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hMulEqAdd_3
  have hF1Impl : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hAddEqBy_43 hValueNonneg_22
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans hF1Impl (mul_le_mul_of_nonneg_right hAddIdentity_77 hx0)
  have hSubalgebraEqLeTrans_3 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with hXIdentity_2
  have hNle : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hAddEqLtFloorAddOne : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have extInProof_11 : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with hMaxSqrtIdentity
  set t₀ : ℕ := N + 2 - 4 * n with mulDivAssoc
  have onePoint_34 : ν + 2 = N := by omega
  have hAddIdentity_65 : t₀ + 4 * n = N + 2 := by omega
  have hCastMatrixIdentity_2 : (ν : ℝ) + 2 = N := by exact_mod_cast onePoint_34
  have hAdjoinEqBy_3 : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast hAddIdentity_65
  have hMulEqMulLeMulOfNonnegLeft_4 : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left hNle hValueNonneg_22.le
  have hAddEqBy_164 : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right hCardBound_13 (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg hValueNonneg_21.le hBijectiveKerEqSpanEq.le]
  have coreInProof_93 : 2 * N ≤ e + 4 := by exact_mod_cast hAddEqBy_164
  have hMulEqAdd_6 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d hMulEqAdd_6
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hKEqAdd.symm
  have hKBound_2 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hkInProof : (0 : ℝ) < k := by linarith
  have hValuationIdentity : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hkInProof]
    linarith
  have lamInProof_91 : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ hByIdentity_77]
    have hMulEqPow_12 : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * hMulIdentity_89 + (1 / 4 : ℝ) * effectiveForm_25
    have hPowEqBy_468 : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [hMulEqPow_12]
      linarith [mul_le_mul_of_nonneg_right (le_trans hLogFactorial hPowEqBy_468) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this hValueNonneg_22
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [hCastMatrixIdentity_2, mul_div_assoc', div_le_iff₀ hBijectiveKerEqSpanEq]
    linarith
  have hcountImpl := strictTailAfterPerturbation hC (d := d) (by omega) hCardBound_13 lamInProof_90 hByIdentity_77 lamInProof_91 hValueNonneg_21
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, hcountImpl⟩
  · unfold HeightParameterBounds
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ enlargedScale n d t by omega)) hFactorialEqBy_8,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), hr2Impl, filterInProof_54, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have hMatrixBound : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hAddIdentity_77 (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right hn0Impl (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold BinaryParameterBounds
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩
end Arithmetic.Roth
end
end

/- P.M03987 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.LamNonneg
   直接导入 P.M04309。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 除以正的高度参数并保留误差项，得到归一化比较。 原名 w439130.v447140.w855726。-/
theorem normalizedBalance (matrixCondition_92 : heightBalance) {n d k r K h e t₀ : ℕ} {κ β logInProof_23 la lm lieSubalgebraLieSpan G J lam s : ℝ}
    (hG : HeightParameterBounds n d k r K h e t₀ (κ + β) β) (hlH : 0 < logInProof_23) (hJImpl : J = 4 * ((d : ℝ) + 2) * logInProof_23)
    (hlam : lam = logInProof_23 / J) (hs : s = 1 / ((K : ℝ) + e)) (hLamNeZero : 0 ≤ la) (hla : 2 * k * la ≤ logInProof_23) (hLmNonneg : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * logInProof_23) (hlu : logInProof_23 - la ≤ lieSubalgebraLieSpan) (subgroupInProof_125 : lm - la - (d - κ) * logInProof_23 + 3 / 2 * β * logInProof_23 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) + 1 / k ≤
        (K * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, hzeroZMOD, hn, -, -, hKBound_3, hdk, hrk, -, hdt, -, -, hnr, -, hlowImpl⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hAddIdentity_59 : (K : ℝ) + e ≤ k := by exact_mod_cast hKBound_3
  have hAddIdentity_47 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hPowIdentity_282 : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLe_111 : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have hIdealEqBy : 0 < J := by rw [hJImpl]; positivity
  have hLamEqLeMulOfOneLeRight : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJImpl]; field_simp
  have hLamNonneg_2 : 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) hAddIdentity_59
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hHdt : (r : ℝ) ≤ k := by nlinarith
  have hIntermediateFieldEqBy_2 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have filterInProof_54 : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ hk0Impl]
    nlinarith
  have hValueNonneg_21 : 0 ≤ la / logInProof_23 := div_nonneg hLamNeZero hlH.le
  have hη : la / logInProof_23 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have hLe_63 : la / logInProof_23 ≤ β / 2 := by
    calc la / logInProof_23 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have hSupportMembership_2 : la / logInProof_23 ≤ s / 2 := by
    calc la / logInProof_23 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have hM0Impl : 0 ≤ lm / logInProof_23 := div_nonneg hLmNonneg hlH.le
  have hM : lm / logInProof_23 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have hMulEqMulLeMulOfNonnegLeft_6 : (1 - la / logInProof_23) * logInProof_23 ≤ lieSubalgebraLieSpan := by
    have : (1 - la / logInProof_23) * logInProof_23 = logInProof_23 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / logInProof_23 - la / logInProof_23 - (d - (κ + β)) + β / 2) * logInProof_23 ≤ G := by
    have : (lm / logInProof_23 - la / logInProof_23 - (d - (κ + β)) + β / 2) * logInProof_23 = lm - la - (d - κ) * logInProof_23 + 3 / 2 * β * logInProof_23 := by
      field_simp; ring
    rw [this]; exact subgroupInProof_125
  have hmainImpl := matrixCondition_92 d K e t₀ k (κ + β) β (la / logInProof_23) s logInProof_23 (lm / logInProof_23) lieSubalgebraLieSpan G (by omega) hs hValueNonneg_21 hLe_63 hSupportMembership_2 hlH.le hM0Impl
    hM ht₀ (by exact_mod_cast hk0Impl) hMulEqMulLeMulOfNonnegLeft_6 hG' hlowImpl
  have hsdImpl : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg hLamNonneg_2 ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ hIdealEqBy]
    have hLamEqFieldSimp : lam * J = logInProof_23 := by rw [hlam]; field_simp
    have hKLeJ : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * logInProof_23 / k := by rw [hJImpl]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) + 1 / k) * J =
        (1 + s) * (K + e) * logInProof_23 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23) * logInProof_23 + 4 * ((d : ℝ) + 2) * logInProof_23 / k := by
      rw [add_mul, hKLeJ]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) := by ring
      rw [this, hLamEqFieldSimp]; ring
    rw [this]
    exact hmainImpl
/-- 把两个坐标的高度贡献合并，给出归一化权重界。 原名 w439130.v447140.w310246。-/
theorem coordinateHeightBalance {n d k r K h e t₀ : ℕ} {κ β logInProof_23 lx ly J lam s : ℝ} (hG : HeightParameterBounds n d k r K h e t₀ κ β)
    (hlH : 0 < logInProof_23) (hLogLeLx : logInProof_23 ≤ lx) (hLogBound_51 : logInProof_23 ≤ ly) (hJImpl : J = 4 * ((d : ℝ) + 2) * logInProof_23) (hlam : lam = logInProof_23 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, hzeroZMOD, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hAddIdentity_47 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hIdealEqBy : 0 < J := by rw [hJImpl]; positivity
  have hLamEqLeMulOfOneLeRight : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJImpl]; field_simp
  have hLamNonneg_2 : 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hSBound_4 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hAddEqHzeroZMOD
  refine ⟨mul_nonneg hLamNonneg_2 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogLeLx hIdealEqBy.le
  have hy : lam ≤ ly / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogBound_51 hIdealEqBy.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have hy3Impl : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have hslImpl : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hSBound_4 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hAddIdentity_47
      _ = 1 * lam := by rw [hLamEqLeMulOfOneLeRight, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hLamNonneg_2
  push_cast at hx3 hy3Impl ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith
end Arithmetic.Roth
end
end

/- P.M10435 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HzeroZMODCastNonneg
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
/-- 综合非负性与归一化不等式，得到高度预算。 原名 w439130.v447140.w359382。-/
theorem proveHeightBalance : heightBalance := by
  intro d K e t₀ k κ β η s L M lieSubalgebraLieSpan G hzeroZMOD hs hzeroZMOD_2 hLe_63 hSupportMembership_2 hL hMNonneg hM ht₀ algebraMapInProof_179 hlu hG hκ
  have hAddEqHzeroZMOD : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hT0Impl : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have hAddEqFieldSimp_5 : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have expInProof_150 : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hSupportMembership_2 hK0, mul_nonneg he0 hs0]
  have hMatrixBound : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg hT0Impl (mul_nonneg hs0 hd0Impl), sub_nonneg.2 hM, mul_nonneg hT0Impl (sub_nonneg.2 hLe_63)]
  have hCoeffEqCoeffMap : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * hAddEqFieldSimp_5
  have hMulEqMulLeMulOfNonnegLeft_6 : (K : ℝ) * ((1 - η) * L) ≤ K * lieSubalgebraLieSpan := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG hT0Impl
  have key : (K : ℝ) * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * lieSubalgebraLieSpan - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL hMatrixBound]
end Arithmetic.Roth
end

/- P.M11013 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition
   直接导入 P.M04309。-/
section
namespace Arithmetic.Roth
/-- 对二阶二项式尾和直接展开为三次多项式。 原名 w439130.v447140.w372635。-/
theorem quadraticTailFormula (s : ℝ) : upperBinomialTail 2 s = 3 * s ^ 2 - 2 * s ^ 3 := by
  simp only [upperBinomialTail, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose] <;> ring
/-- 用三次表达式和参数下界推出所需的平方根界。 原名 w439130.v447140.w515683。-/
theorem quadraticThreshold : quadraticRootCriterion := by
  intro d κ _ hadm
  obtain ⟨hκ, hd⟩ := hadm
  have hValueNonneg_22 : 0 < κ := by linarith
  have hs0 : 0 < 1 / κ := by positivity
  have hs2Impl : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hsk : 1 / κ * κ = 1 := one_div_mul_cancel hValueNonneg_22.ne'
  have h2 : 2 * (1 / κ) ^ 2 ≤ upperBinomialTail 2 (1 / κ) := by
    rw [quadraticTailFormula]
    nlinarith [mul_nonneg (sq_nonneg (1 / κ)) (by linarith : (0 : ℝ) ≤ 1 - 2 * (1 / κ))]
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : (d : ℝ) * (2 * (1 / κ) ^ 2) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 hd0Impl) hd
  have h4 : 2 * (d : ℝ) ≤ κ ^ 2 := by
    have e1 : (1 / κ * κ) ^ 2 = 1 := by rw [hsk]; norm_num
    have e2 : (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 = 2 * d := by linear_combination (2 * (d : ℝ)) * e1
    calc 2 * (d : ℝ) = (d : ℝ) * (2 * (1 / κ) ^ 2) * κ ^ 2 := e2.symm
      _ ≤ 1 * κ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg κ)
      _ = κ ^ 2 := one_mul _
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt h4
    _ = κ := Real.sqrt_sq hValueNonneg_22.le
end Arithmetic.Roth
end
