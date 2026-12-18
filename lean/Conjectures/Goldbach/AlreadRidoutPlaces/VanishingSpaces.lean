import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.FormCoefficients

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 以求值的互异性和剩余类计数约束消失空间。 -/

/- P.M89925 → P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
   直接导入 P.M49103、P.M16726、P.M38318、P.M35376。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 两组整数在每个位置模同一素数幂同余。 原名 w439130.w949381.w217070。-/
def TupleCongruence (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]
/-- 对给定消失子模组合取权有界的部分。 原名 w439130.w949381.w707803。-/
def boundedNullSpace (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U j) * smDep p _ _ 1 k
end
/-- 由变量数、输入大小和系数高度控制整数求值的对数高度。 原名 w439130.w949381.w624679。-/
def IntegerEvalBound : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → CharZeroH k Q J F →
  intHt (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))
end Arithmetic.ConstTuple
end
end

/- P.M96158 → P.AbcPolynomialMethod.NullSpaceVanishing.DepZMOD
   直接导入 P.M35376、P.M28137。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
omit [Fintype ι] in
/-- 集合包含关系给出指示权的逐点比较。 原名 w439130.w949381.w579525。-/
theorem indicatorMonotone {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valLtOne2 T l ≤ valLtOne2 T' l := by
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]
omit [Fintype ι] [DecidableEq ι] in
/-- 放大各列的权，保留原有的点处消失条件。 原名 w439130.w949381.w215266。-/
theorem pointSpaceMono {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    smDep4 dep K y ω θ ≤ smDep4 dep K y ω' θ :=
  fun _ hQ => depIffSupp5.2 fun a ha => lt_of_lt_of_le (depIffSupp5.1 hQ a ha) (suppLeSumLe h a)
/-- 在指定列上按深度同余的两点给出相同的消失空间。 原名 w439130.w949381.w241834。-/
theorem pointSpaceCongruent [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    smDep4 dep K (wittVec2 p K y) (valLtOne2 T) θ = smDep4 dep K (wittVec2 p K y') (valLtOne2 T) θ := by
  refine depE11 fun l hl => wittVecE5 ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [valLtOne2, h'])
  exact h l hT
end
/-- 结合同余不变性和指示权单调性得到空间包含关系。 原名 w439130.w949381.w055321。-/
theorem congruenceInclusion : CongruenceTransfer := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [pointSpaceCongruent h]
  exact pointSpaceMono (indicatorMonotone hT)
end Arithmetic.ConstTuple
end
end

/- P.M34170 → P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple
   直接导入 P.M89925、P.M02278。-/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
/-- 将元组参数写成正整数乘积的倒数。 原名 w439130.w949381.w384700。-/
theorem scaleReciprocal (k s : ℕ) (hk : 1 ≤ k) :
    separationUnit k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk0Impl : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : smallRatio k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold smallRatio; field_simp
  unfold separationUnit layerBudget dimensionFactor
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold smallRatio
  push_cast
  field_simp
  ring
/-- 证明该倒数的分母至少为二。 原名 w439130.w949381.w199494。-/
theorem denominatorLower (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
/-- 用分母与 k 的乘积表示整数尺度。 原名 w439130.w949381.w532432。-/
theorem integralScale (k s : ℕ) (hk : 1 ≤ k) :
    reciprocalScale k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold reciprocalScale
  rw [scaleReciprocal k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]
/-- 由倒数表达式得到元组尺度严格为正。 原名 w439130.w949381.w851835。-/
theorem positiveScale (k s : ℕ) (hk : 1 ≤ k) : 0 < separationUnit k s := by
  have hX2 := denominatorLower k s hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [scaleReciprocal k s hk]
  exact one_div_pos.mpr hXPos
end Arithmetic.ConstTuple
end
end

/- P.M35059 → P.AbcPolynomialMethod.NullSpaceVanishing.LeTransMulNonneg
   直接导入 P.M89925。-/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open MvPolynomial
/-- 对数高度的定义保证其非负。 原名 w439130.w949381.w050781。-/
theorem integerHeightNonnegative (c : ℤ) : 0 ≤ intHt c := Real.log_nonneg (le_max_left _ _)
/-- 从对数高度界恢复整数绝对值的指数上界。 原名 w439130.w949381.w617833。-/
theorem coefficientExpBound {Q : ℕ} {J : ℝ} {c : ℤ} (hQ : 0 < Q) (h : (Q : ℝ) * intHt c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : intHt c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (intHt c)]
  have h2 : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (intHt c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1
/-- 按各变量的指数上界，把支撑大小控制在有限方盒的基数以内。 原名 w439130.w949381.w310878。-/
theorem supportCountBound {ι : Type} [Fintype ι] {k : ℕ} (F : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ k)
    (hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k) : F.support.card ≤ (k + 1) ^ k := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι
/-- 合并项数、单项式大小和系数高度，控制整数点的对数高度。 原名 w439130.w949381.w136027。-/
theorem integerPointHeight : IntegerEvalBound := by
  intro ι _ k Q B J F x hι hQ hx hS
  obtain ⟨hdegImpl, hc⟩ := hS
  have hJImpl : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (integerHeightNonnegative _)) (hc 0)
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ F.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ F.support, ∏ i, ((x i : ℝ)) ^ (d i) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h := hx i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := supportCountBound F hι hsum
  have hvAux : |((eval (fun m => (x m : ℤ)) F : ℤ) : ℝ)| ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    rw [eval_eq']
    push_cast
    calc |∑ d ∈ F.support, (F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i|
        ≤ ∑ d ∈ F.support, |(F.coeff d : ℝ) * ∏ i, ((x i : ℝ)) ^ d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ F.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∏ i, ((x i : ℝ)) ^ d i)]
          exact mul_le_mul (coefficientExpBound hQ (hc d)) (hmono d hd) (by positivity) (Real.exp_pos _).le
      _ = (F.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg hJImpl (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have differentiableOnEqExp : intHt (eval (fun m => (x m : ℤ)) F) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold intHt
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 hvAux)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have n2Impl : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have hNeInProof_7 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 n2Impl
  have toNNRealSubm : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul hNeInProof_7 toNNRealSubm, Real.log_mul n1 n2Impl, Real.log_pow, Real.log_pow, Real.log_exp] at differentiableOnEqExp
  have powBoundInProof_3 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have addLePow : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul powBoundInProof_3 addLePow]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg hk0Impl (sub_nonneg.2 lc), la, lb, lc]
end Arithmetic.ConstTuple
end
end

/- P.M72764 → P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
   直接导入 P.M89925。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)
/-- 要求给定多项式在规定权界内且属于指定的点条件子空间。 原名 w439130.w949381.w509259。-/
def BoundedSupportSpace (y : EvaluationLabels ι s (coefficientBoundByCard ι n s k) → EnlargedLabels ι κ φ s → ℤ) (w : sm6 (IhCases (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k))))
    (Q : psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ smDep5 p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) N) ∈ smSm3 p _ N y w
variable (n) in
/-- 将坐标索引嵌入第 i 组副本并保持层号。 原名 w439130.w949381.w322426。-/
def copyIndex (i : Fin s) (v : inrE (fun _ : ι => n)) : inrE (labelMultiplicity ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
/-- 把原式变量重命名为第 i 组副本的坐标。 原名 w439130.w949381.w402490。-/
def renameCopy (i : Fin s) : psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s) :=
  rename (copyIndex (κ := κ) (φ := φ) n i)
/-- 在扩大的元组索引集上取通用向量。 原名 w439130.w949381.w660607。-/
def tupleVariables : Pt p (EnlargedLabels ι κ φ s) (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) := aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p)
/-- 逐列取原向量和第 i 组副本之间的差。 原名 w439130.w949381.w835798。-/
def copyDifference (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) :=
  fun l => tupleVariables (κ := κ) (φ := φ) (n := n) p (.inl l) - tupleVariables (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end
/-- 由输入整数多项式的总次数控制代入各组坐标后的权。 原名 w439130.w949381.w270486。-/
def TupleWeightBounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, renameOriginal (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      smDep p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) 1 k) ∧
  ∀ B : ProjH (fun _ : κ => n), renameOriginal (κ := κ) (φ := φ) (s := s) p n
      (ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) ∈
    smDep p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) 1 (k * idlEqP p 1 B)
end Arithmetic.ConstTuple
end
end

/- P.M11191 → P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ
   直接导入 P.M72764、P.M44118、P.M28137、P.M67784。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
namespace RenameXSupportMonomialSubsetTheory
open APF.PPM.WCP.SuppWt (qMemDep2 qDep4 depDep7 qDep2 univEqOne valNonneg21)
section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}
/-- 满足同一层级限制的两个向量相减仍满足该限制。 原名 w439130.w949381.w647922.w772477。-/
theorem filteredDifference {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {g : ℤ} {a b : WittVector p S}
    (ha : WVD.AnalyticAtH Φ g m a) (hb : WVD.AnalyticAtH Φ g m b) : WVD.AnalyticAtH Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.exAlgClos
/-- 由各变量的层级求出单项式代入后所属的滤过层。 原名 w439130.w949381.w647922.w048668。-/
theorem monomialInFiltration {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
/-- 将多重次数之和换算为归一化的加权次数。 原名 w439130.w949381.w647922.w726215。-/
theorem convertDegree (g : ℤ) (I : ProjH (fun _ : σ => m + 1)) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 按代入向量的权界控制单项式代入后的权。 原名 w439130.w949381.w647922.w267756。-/
theorem substitutedMonomial (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← convertDegree]
  exact qDep4 hn (monomialInFiltration (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
/-- 对支撑逐项应用代入估计，得到整个多项式的权界。 原名 w439130.w949381.w647922.w274507。-/
theorem substitutedForm (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (fun _ : σ => m + 1)}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (substitutedMonomial hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
/-- 当权和足够大时，代入单项式满足指定点处的消失条件。 原名 w439130.w949381.w647922.w098810。-/
theorem monomialOrder (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p σ (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (fun _ : σ => m + 1)}
    (hI : γ < idlEqP p 1 I) : ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := monomialInFiltration (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [convertDegree, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end gen
section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]
variable (p) in
/-- 读取扩展向量中第 i 组副本的所有坐标。 原名 w439130.w949381.w647922.w972207。-/
def copyPoint (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) :=
  fun l => tupleVariables (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))
variable (p) in
/-- 从扩展向量中抽出原变量组。 原名 w439130.w949381.w647922.w790841。-/
def originalPoint : Pt p ι (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) :=
  fun l => tupleVariables (κ := κ) (φ := φ) (n := m + 1) p (.inl l)
/-- 副本向量加上对应差向量后恢复原向量。 原名 w439130.w949381.w647922.w410994。-/
theorem copyPlusDifference (i : Fin s) : copyPoint (ι := ι) (κ := κ) (φ := φ) (m := m) p i + copyDifference (κ := κ) (φ := φ) (n := m + 1) p i =
    originalPoint (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, copyPoint, originalPoint, copyDifference]
  abel
/-- 在原变量组求值等同于嵌入扩大的多项式环。 原名 w439130.w949381.w647922.w198601。-/
theorem evalOriginal (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (originalPoint (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      renameOriginal (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (originalPoint (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      renameOriginal (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, renameOriginal, rename_X]
    show (aevalId p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < labelMultiplicity ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]
/-- 在副本向量处求值就是把变量重命名为副本坐标。 原名 w439130.w949381.w647922.w116994。-/
theorem evalCopy (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (copyPoint (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      renameCopy (κ := κ) (φ := φ) p i C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (copyPoint (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      renameCopy (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, renameCopy, rename_X]
    show (aevalId p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < labelMultiplicity ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]
/-- 指定层的通用坐标带有由所属集合决定的指示权。 原名 w439130.w949381.w647922.w753978。-/
theorem variableIndicatorWeight (T : Finset (EnlargedLabels ι κ φ s)) (t : EnlargedLabels ι κ φ s) (ht : labelMultiplicity ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (tupleVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (depMem3 T t m).ofeqA (by rw [ht, Nat.sub_self, pow_zero])
/-- 放宽指示权的上界，统一用一控制各通用坐标。 原名 w439130.w949381.w647922.w782118。-/
theorem variableUnitBound (T : Finset (EnlargedLabels ι κ φ s)) (t : EnlargedLabels ι κ φ s) (ht : labelMultiplicity ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (tupleVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (variableIndicatorWeight T t ht).mono (WVD.monotoneMvP _) (by split_ifs <;> norm_num)
/-- 由原坐标和副本坐标的界控制差向量的权。 原名 w439130.w949381.w647922.w473249。-/
theorem differenceWeight (T : Finset (EnlargedLabels ι κ φ s)) (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (copyDifference (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  filteredDifference (variableUnitBound T _ rfl) (variableUnitBound T _ rfl)
/-- 选择全部坐标时，每个副本坐标都满足单位权界。 原名 w439130.w949381.w647922.w145704。-/
theorem copyFullWeight (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (copyPoint (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (variableIndicatorWeight Finset.univ _ rfl).ofeqA (by simp)
/-- 对较早阶段的选列集合，较晚副本的权为零。 原名 w439130.w949381.w647922.w605559。-/
theorem copyEarlierWeight {i i' : Fin s} (hi : i' < i) (l : ι) :
    WVD.AnalyticAtH (dep4 p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (labelsThrough κ i')) 0 m
      (copyPoint (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : EnlargedLabels ι κ φ s) ∉ labelsThrough κ i' := by
    simp [labelsThrough, not_le.2 hi]
  exact (variableIndicatorWeight (labelsThrough κ i') _ rfl).ofeqA (by simp [h])
/-- 阶段选列集合含有全部原坐标。 原名 w439130.w949381.w647922.w306918。-/
theorem originalIncluded (i : Fin s) (l : ι) : (.inl l : EnlargedLabels ι κ φ s) ∈ labelsThrough κ i := by
  simp [labelsThrough]
/-- 第 i 阶段的选列集合含有第 i 组副本。 原名 w439130.w949381.w647922.w216464。-/
theorem copyIncluded (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : EnlargedLabels ι κ φ s) ∈ labelsThrough κ i := by
  simp [labelsThrough]
/-- 由整数点满足的坐标关系推出差向量的负级滤过条件。 原名 w439130.w949381.w647922.w265298。-/
theorem differenceAtPoint (i : Fin s) (y : EnlargedLabels ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    WVD.AnalyticAtH (dep10 (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (labelsThrough κ i) (wittVec2 p _ y)) (-1) m
      (copyDifference (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := depMem9 (dep := labelMultiplicity ι κ φ (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (labelsThrough κ i)
    (wittVec2 p (ResGeo.PFC p) y) (.inl l : EnlargedLabels ι κ φ s) (show m < labelMultiplicity ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMem9 (dep := labelMultiplicity ι κ φ (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (labelsThrough κ i)
    (wittVec2 p (ResGeo.PFC p) y) (.inr (.inr (.inr (.inl (i, l)))) : EnlargedLabels ι κ φ s)
    (show m < labelMultiplicity ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (originalIncluded i l)] at hm
  rw [if_pos (copyIncluded i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - labelMultiplicity ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - labelMultiplicity ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [Pt.wittVecE4] at hm hc
  have hE : WVD.AnalyticAtH (dep10 (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (labelsThrough κ i) (wittVec2 p _ y)) (-1) m
      (wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inl l) -
        wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) (fun _ : EnlargedLabels ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      wittVecE5 (hy l)
    have ht : WittVector.truncate (m + 1)
        (wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inl l) -
          wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : copyDifference (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((aevalId p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl l) -
          wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inl l)) -
        (aevalId p (labelMultiplicity ι κ φ (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inl l) -
        wittVec2 p (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [copyDifference, tupleVariables]
    abel
  rw [key]
  exact (filteredDifference hm hc).add hE
end pts
end RenameXSupportMonomialSubsetTheory
end Arithmetic.ConstTuple
end
end

/- P.M31250 → P.AbcPolynomialMethod.NullSpaceVanishing.IteratedPreimage
   直接导入 P.M72764、P.M54017、P.M81211。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
namespace ContainsSpecialLinearNumberField
section TotalTop
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (psIdl K dep)}
/-- 随权上界增加，对应的有界权子空间单调扩大。 原名 w439130.w949381.w576900.w288042。-/
theorem boundedWeightMono (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 子空间相乘后，权上界至多为两个原上界之和。 原名 w439130.w949381.w576900.w157166。-/
theorem boundedWeightMul : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulDep h h'
/-- 子空间乘方时，其权上界可以按指数放大。 原名 w439130.w949381.w576900.w151550。-/
theorem boundedWeightPower (h : S ≤ smDep p dep K ω x) (b : ℕ) : S ^ b ≤ smDep p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans boundedWeightMul
/-- 乘方时把权的下界也按指数放大。 原名 w439130.w949381.w576900.w748184。-/
theorem minimumWeightPower (h : S ≤ smDep3 p dep K ω x) (b : ℕ) : S ^ b ≤ smDep3 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulDep4 h h')
/-- 将两组有界权因子合并并汇总其权上界。 原名 w439130.w949381.w576900.w189907。-/
theorem gatherWeights (e f : ℕ) : (S * smDep p dep K ω x) ^ e * smDep p dep K ω y ^ f ≤ S ^ e * smDep p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (boundedWeightPower le_rfl e) (boundedWeightPower le_rfl f)).trans boundedWeightMul)
/-- 展开三个子空间之和的幂，按达到指定重数的因子归类。 原名 w439130.w949381.w576900.v891008。-/
theorem expandThreeSpaces {E b c : ℕ} (h : S ≤ smDep p dep K ω y) (h' : S' ≤ smDep p dep K ω y) (h'' : S'' ≤ smDep p dep K ω y)
    (z₁ : S ^ E * smDep p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * smDep p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * smDep p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * smDep p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (psIdl K dep)}, T ≤ smDep p dep K ω y → T * smDep p dep K ω x ≤ smDep p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans boundedWeightMul
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (supPowerBound (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((gatherWeights _ _).trans z₃))
  refine (mul_le_mul' (supPowerBound (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((gatherWeights _ _).trans z₁) ((gatherWeights _ _).trans z₂)
end TotalTop
section CompletionCondition
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n}
/-- 将下一层消失空间写成前序空间和当前增量的和。 原名 w439130.w949381.w576900.w170331。-/
theorem nullStep (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ boundedNullSpace p n k r τ γ U j := rfl
/-- 从交空间的定义读出当前增量满足权上界。 原名 w439130.w949381.w576900.w348914。-/
theorem incrementWeight (j : ℕ) : boundedNullSpace p n k r τ γ U j ≤ smDep p _ _ 1 k := inf_le_left.trans inf_le_left
/-- 逐层归纳证明消失空间始终满足统一权界。 原名 w439130.w949381.w576900.w467975。-/
theorem nullWeight (j : ℕ) : null p _ n k r τ γ U j ≤ smDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [nullStep]; exact sup_le ih (incrementWeight j)
/-- 按阶段累加指数，控制消失空间的幂与有界权空间的乘积。 原名 w439130.w949381.w576900.w366853。-/
theorem cumulativeNullPower (m : ℕ → ℕ) {Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, boundedNullSpace p n k r τ γ U j ^ m j *
      smDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * smDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullStep]
    refine (mul_le_mul' (supPowerBound (nullWeight i) (incrementWeight i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (boundedWeightPower le_rfl _) le_rfl).trans boundedWeightMul)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (boundedWeightMono (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (boundedWeightPower le_rfl _) le_rfl).trans boundedWeightMul).trans
        (boundedWeightMono ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end CompletionCondition
section CMFieldPropertiesImpl
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)
/-- 沿包含映射把规则给出的子空间放回完整多项式环。 原名 w439130.w949381.w576900.w617383。-/
def realizedSpace (w : sm6 (IhCases L V)) : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (smSm3 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
variable {p dep N y}
/-- 将像空间成员关系写成权界及原子空间成员关系。 原名 w439130.w949381.w576900.w423702。-/
theorem realizedMem {w : sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} : Q ∈ realizedSpace p dep N y w ↔
    ∃ h : Q ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ smSm3 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
/-- 子空间嵌入保持两个子空间的和。 原名 w439130.w949381.w576900.w443535。-/
theorem realizeSup (w w' : sm6 (IhCases L V)) : realizedSpace p dep N y (w ⊓ w') = realizedSpace p dep N y w ⊔ realizedSpace p dep N y w' :=
  Submodule.map_sup _ _ _
/-- 给出多项式属于列表合成空间的充分条件。 原名 w439130.w949381.w576900.w206870。-/
theorem realizeList {w : sm6 (IhCases L V)} {l : List (sm6 (IhCases L V))} {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ realizedSpace p dep N y w) (hl : ∀ x ∈ l, Q ∈ realizedSpace p dep N y x) : Q ∈ realizedSpace p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := realizedMem.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := realizedMem.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact realizedMem.2 ⟨h1, h2, h3⟩
end CMFieldPropertiesImpl
section depInProof_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
end depInProof_151
end ContainsSpecialLinearNumberField
end Arithmetic.ConstTuple
end
end

/- P.M31552 → P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom
   直接导入 P.M72764、P.M81211、P.M04901、P.M58801。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section depInProof_159
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 把原变量组的嵌入写成坐标重命名。 原名 w439130.w949381.w429155。-/
theorem embeddingRename :
    renameOriginal (κ := κ) (φ := φ) (s := s) p n =
      rename (SigDep.elimInrDep2 (natural37 := fun _ : ι => n) (dep := labelMultiplicity ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl
/-- 原变量嵌入扩展坐标组后仍有相同权上界。 原名 w439130.w949381.w414860。-/
theorem embeddingWeight {γ : ℝ} {Q : psIdl (ResGeo.PFC p) (fun _ : ι => n)} (hQ : Q ∈ smDep p _ _ 1 γ) :
    renameOriginal (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) 1 γ := by
  rw [embeddingRename]
  exact SigDep.renameSmDep _ hQ
/-- 由普通多项式的总次数控制其底层提升的权。 原名 w439130.w949381.w234772。-/
theorem baseWeightBound (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (ResGeo.PFC p)) (hP : P.totalDegree ≤ k) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) P ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := grpDep (p := p) (K := ResGeo.PFC p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine depIffSupp.2 fun a ha => ?_
  rw [depIffSupp2.1 h a ha]
  have hcomapInProof_2 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hcomapInProof_2
/-- 输入多项式的次数界和指数的权共同控制代入式的权。 原名 w439130.w949381.w811746。-/
theorem substitutionWeightBound (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (fun _ : κ => n) (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))
      (monomial B 1) ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 (k * idlEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l) := fun l => by
    have h := depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := ResGeo.PFC p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) (ResGeo.PFC p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p)) (ρ c)) := fun c => by
    have h := ArFm.totalEval (SigDep.monotoneDep (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResGeo.PFC p)) ∈ smDep p (fun _ : κ => m + 1) (ResGeo.PFC p) 1 (idlEqP p 1 B) := by
    refine depIffSupp.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDep.depMemDep (fun _ => le_rfl) hz hA
end depInProof_159
/-- 合并变量嵌入与代入估计，证明整系数元组的权界。 原名 w439130.w949381.w039961。-/
theorem combinedTupleWeights : TupleWeightBounds := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (ResGeo.PFC p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact embeddingWeight (baseWeightBound hn _ h1)
  · intro B
    exact embeddingWeight (substitutionWeightBound ρ hρ hn B)
end Arithmetic.ConstTuple
end
end

/- P.M78817 → P.AbcPolynomialMethod.NullSpaceVanishing.DepWeight
   直接导入 P.M72764、P.M04901。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
namespace OfDvdSumNonposTheory
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 同一指数在两个列权之和下的权等于分别计算后相加。 原名 w439130.w949381.w230844.w662983。-/
theorem weightAdditive (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
/-- 将集合指示权下的加权次数换算为统一深度的整数权。 原名 w439130.w949381.w230844.w896069。-/
theorem indicatorNormalization [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjH dep) :
    idlEqP p (valLtOne2 T) a = (Finsupp.weight (dep3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsuppEqPow (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp
/-- 按支撑中各变量的滤过限制计算单项式的层级。 原名 w439130.w949381.w230844.w259485。-/
theorem monomialLevel {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : inrE dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : inrE dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WVD.MulSubgroups.mvPEqMap2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
/-- 非正的变量权使每个多项式都属于零级滤过。 原名 w439130.w949381.w230844.w372918。-/
theorem negativeWeightZero {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WVD.mvP14 K fun v => -(w v : ℤ)).F 0 := WVD.mvPIffSupp.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen
section saGt
variable {σ : Type}
/-- 把逐变量的权取负后，总权也取负。 原名 w439130.w949381.w230844.w108030。-/
theorem negativeDegree (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
/-- 将整数公因子从各变量权中提出。 原名 w439130.w949381.w230844.w374564。-/
theorem scaleDegree (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end saGt
section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 为每个索引的两份副本设置统一深度。 原名 w439130.w949381.w230844.w017268。-/
def pairDepth (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n
variable {p} in
/-- 扩展索引集上每一列的深度不超过指定层数。 原名 w439130.w949381.w230844.w718215。-/
theorem extendedDepthBound (hn : 0 < n) (l : EnlargedLabels ι κ φ s) : labelMultiplicity ι κ φ n s l ≤ n := by
  unfold labelMultiplicity; split <;> omega
variable (φ s) in
/-- 用布尔标记区分关系坐标以及原关系式与该坐标的差。 原名 w439130.w949381.w230844.w354935。-/
def splitRelation (ρ : κ → MvPolynomial ι ℤ) : Pt p (Bool × κ) (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) := fun toAffPt =>
  if toAffPt.1 then aeval (fun m => aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ toAffPt.2) -
      aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
  else aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
/-- 通用向量在全列整数权下满足单位层级限制。 原名 w439130.w949381.w230844.w008981。-/
theorem universalLevel {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 1 m (aevalId p dep (ResGeo.PFC p) l) := by
  have h := depMem3 (p := p) (K := ResGeo.PFC p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h
/-- 用关系式的次数控制拆分后两组向量的层级。 原名 w439130.w949381.w230844.w998419。-/
theorem splitLevel {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (toAffPt : Bool × κ) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) n Finset.univ) (k : ℤ) m (splitRelation φ s p ρ toAffPt) := by
  have hm : Monotone (dep4 p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) n Finset.univ).F := WVD.monotoneMvP _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (universalLevel (τ := EnlargedLabels ι κ φ s) (dep := labelMultiplicity ι κ φ n s) p (.inr (.inl toAffPt.2)) rfl m).mono hm hk'
  unfold splitRelation
  split_ifs
  · have hr := ArFm.totalEval hm zero_le_one
      (fun l => universalLevel (τ := EnlargedLabels ι κ φ s) (dep := labelMultiplicity ι κ φ n s) p (.inl l) rfl m) (hρ toAffPt.2)
    rw [sub_eq_add_neg]
    exact (hr.ofeqA (by ring)).add hy.exAlgClos
  · exact hy
end subgroupElim_2
section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ) in
/-- 取布尔标记为假的一组关系坐标。 原名 w439130.w949381.w230844.w056195。-/
def relationPart : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = false
variable (κ) in
/-- 取布尔标记为真的一组差向量坐标。 原名 w439130.w949381.w230844.w056248。-/
def differencePart : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = true
/-- 在截断范围内，通用向量的坐标正是相应变量。 原名 w439130.w949381.w230844.w270364。-/
theorem universalCoeff {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = X (⟨(l, j), hj⟩ : inrE dep) := by
  simp only [aevalId, WittVector.coeff_mk]; exact dif_pos hj
/-- 截断范围以外的通用向量坐标均为零。 原名 w439130.w949381.w230844.w646983。-/
theorem universalAbove {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = 0 := by
  simp only [aevalId, WittVector.coeff_mk]; exact dif_neg hj
/-- 对全列权取负后，计算通用向量的负级滤过条件。 原名 w439130.w949381.w230844.w864775。-/
theorem universalNegative {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE dep => -(dep3 p n Finset.univ v : ℤ)) (-1) m
      (aevalId p dep (ResGeo.PFC p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [universalCoeff p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(dep3 p n Finset.univ (⟨(l, j), hj⟩ : inrE dep) : ℤ) := by
      simp [dep3, hl]
    rw [hw]; exact WVD.mvPMem2 _ _
  · rw [universalAbove p l hj]; exact zero_mem _
/-- 按关系坐标组的权控制拆分坐标的负级条件。 原名 w439130.w949381.w230844.w519236。-/
theorem relationNegative (ρ : κ → MvPolynomial ι ℤ) (v : inrE (pairDepth κ n)) :
    (splitRelation φ s p ρ v.1.1).coeff v.1.2 ∈
      (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (labelMultiplicity ι κ φ n s) =>
        -(dep3 p n (baseLabels (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(dep3 p n (relationPart κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < labelMultiplicity ι κ φ n s (.inr (.inl c)) := hj
    have hc : (splitRelation φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : inrE (labelMultiplicity ι κ φ n s)) :=
      universalCoeff p (dep := labelMultiplicity ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ relationPart κ := by simp [relationPart]
    have h2 : (.inr (.inl c) : EnlargedLabels ι κ φ s) ∈ baseLabels (ι := ι) (φ := φ) (s := s) κ := by simp [baseLabels]
    have hw : (dep3 p n (relationPart κ) (⟨((false, c), j), hj⟩ : inrE (pairDepth κ n)) : ℤ) =
        dep3 p n (baseLabels (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : inrE (labelMultiplicity ι κ φ n s)) := by
      simp only [dep3]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact WVD.mvPMem2 _ _
  · have hw : (dep3 p n (relationPart κ) (⟨((true, c), j), hj⟩ : inrE (pairDepth κ n)) : ℤ) = 0 := by simp [dep3, relationPart]
    rw [hw]; exact negativeWeightZero _ _
/-- 通过原像定义证明点处的滤过单调。 原名 w439130.w949381.w230844.w543727。-/
theorem pointFiltrationMono {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) : Monotone (dep10 dep (ResGeo.PFC p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WVD.monotoneMvP _ h (AddSubgroup.mem_comap.1 hP))
/-- 将零级滤过成员关系转回原多项式的权条件。 原名 w439130.w949381.w230844.w433221。-/
theorem pointLevelZero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) dep) : P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (negativeWeightZero _ _)
variable {p} in
/-- 根据格点求值控制拆分坐标在差向量组上的滤过。 原名 w439130.w949381.w230844.w676763。-/
theorem differenceAtGrid (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (coefficientBoundByCard ι n s k + 1)) (v : inrE (pairDepth κ n)) :
    (splitRelation φ s p ρ v.1.1).coeff v.1.2 ∈
      (dep10 (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) n (labelsThrough (ι := ι) (φ := φ) κ i)
        (wittVec2 p (ResGeo.PFC p) (extendedCoordinates (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(dep3 p n (differencePart κ) v : ℤ)) := by
  set y := wittVec2 p (ResGeo.PFC p) (extendedCoordinates (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have hmI := pointFiltrationMono p (n := n) (dep := labelMultiplicity ι κ φ n s) (labelsThrough (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (dep3 p n (differencePart κ) (⟨((false, c), j), hj⟩ : inrE (pairDepth κ n)) : ℤ) = 0 := by simp [dep3, differencePart]
    rw [hw]; exact pointLevelZero p _ _ _
  · have hU : ∀ l : EnlargedLabels ι κ φ s, l ∈ labelsThrough (ι := ι) (φ := φ) κ i → labelMultiplicity ι κ φ n s l = n →
        WVD.AnalyticAtH (dep10 (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) n (labelsThrough (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) l -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y l) := fun l hl hd => by
      have h := depMem9 (p := p) (K := ResGeo.PFC p) (dep := labelMultiplicity ι κ φ n s) (n := n)
        (labelsThrough (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have hmapImpl : ∀ l, Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y l =
        ((extendedCoordinates (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [Pt.map, hy, wittVec2]
    have h3 : aeval (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y (.inl m)) (ρ c) =
        Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y (.inl m)) =
          wittVec2 p _ (fun m => extendedCoordinates (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => hmapImpl (.inl m)
      rw [e1, ArFm.evalEqEval6, hmapImpl]
      rfl
    have hsub := ArFm.evalAux10 hmI (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y (.inl m))
      (u := fun m => aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inl m))
      (fun m => by rw [hmapImpl]; exact ArFm.wittVec34 _)
      (fun m => hU (.inl m) (by simp [labelsThrough]) rfl) (ρ c)
    have hE : WVD.AnalyticAtH (dep10 (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) n (labelsThrough (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (splitRelation φ s p ρ (true, c)) := by
      have e : splitRelation φ s p ρ (true, c) =
          (aeval (fun m => aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
            aeval (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
          aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [labelsThrough]) rfl).exAlgClos
    have hw : (-(dep3 p n (differencePart κ) (⟨((true, c), j), hj⟩ : inrE (pairDepth κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [dep3, differencePart, pairDepth]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split
section depInProof_154
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
variable (κ n) in
/-- 逐个索引相加两份通用向量。 原名 w439130.w949381.w230844.w772680。-/
def addCopies : Pt p κ (psIdl (ResGeo.PFC p) (pairDepth κ n)) := fun c =>
  aevalId p (pairDepth κ n) (ResGeo.PFC p) (false, c) + aevalId p (pairDepth κ n) (ResGeo.PFC p) (true, c)
/-- 相加两份向量后展开单项式，总整数权保持不变。 原名 w439130.w949381.w230844.w190310。-/
theorem sumExpansionWeight (B : ProjH (fun _ : κ => n)) (a : ProjH (pairDepth κ n))
    (ha : a ∈ (ev (ResGeo.PFC p) (fun _ : κ => n) (addCopies κ n p) (monomial B 1)).support) :
    Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (dep3 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : inrE (pairDepth κ n) → ℤ) (c : ResGeo.PFC p),
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (pairDepth κ n)) c ∈ (WVD.mvP14 (ResGeo.PFC p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c
  apply le_antisymm
  · have hV : ∀ c m, WVD.AnalyticAtH (dep4 p (pairDepth κ n) (ResGeo.PFC p) n Finset.univ) 1 m (addCopies κ n p c) :=
      fun c m => (universalLevel p (τ := Bool × κ) (dep := pairDepth κ n) (false, c) rfl m).add
        (universalLevel p (τ := Bool × κ) (dep := pairDepth κ n) (true, c) rfl m)
    have h := monomialLevel (dep4 p (pairDepth κ n) (ResGeo.PFC p) n Finset.univ) (hK _)
      (fun v : inrE (fun _ : κ => n) => (dep3 p n Finset.univ v : ℤ)) (addCopies κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (dep3 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [WVD.finsupp2, WVD.finsupp2] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (pairDepth κ n) => -(dep3 p n Finset.univ v : ℤ))
        (-1) m (addCopies κ n p c) :=
      fun c m => (universalNegative p (τ := Bool × κ) (dep := pairDepth κ n) (false, c) rfl m).add
        (universalNegative p (τ := Bool × κ) (dep := pairDepth κ n) (true, c) rfl m)
    have h := monomialLevel (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (pairDepth κ n) => -(dep3 p n Finset.univ v : ℤ)) (hK _)
      (fun v : inrE (fun _ : κ => n) => -(dep3 p n Finset.univ v : ℤ)) (addCopies κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(dep3 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [negativeDegree, negativeDegree] at h2
    exact_mod_cast neg_le_neg_iff.1 h2
/-- 拆分后再相加求值，恢复原关系多项式代入的结果。 原名 w439130.w949381.w230844.w793786。-/
theorem recoverRelationEval (ρ : κ → MvPolynomial ι ℤ) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (pairDepth κ n) (splitRelation φ s p ρ) (ev (ResGeo.PFC p) (fun _ : κ => n) (addCopies κ n p) (monomial B 1)) =
      renameOriginal (κ := κ) (φ := φ) (s := s) p n (ev (ResGeo.PFC p) (fun _ : κ => n)
        (fun c => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : psIdl (ResGeo.PFC p) (pairDepth κ n) →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s) :=
    (ev (ResGeo.PFC p) (pairDepth κ n) (splitRelation (n := n) φ s p ρ) : psIdl (ResGeo.PFC p) (pairDepth κ n) →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s))
  let ε : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s) :=
    (renameOriginal (ι := ι) (κ := κ) (φ := φ) (s := s) p n : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (aevalId p (pairDepth κ n) (ResGeo.PFC p) (b, c))) =
      WittVector.truncate n (splitRelation φ s p ρ (b, c)) := fun b =>
    wittVecE2 (K := ResGeo.PFC p) (dep := pairDepth κ n) (splitRelation (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aevalId p (fun _ : ι => n) (ResGeo.PFC p) m) =
      aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [universalCoeff p (dep := fun _ : ι => n) m hjm,
        universalCoeff p (dep := labelMultiplicity ι κ φ n s) (.inl m) (show j < labelMultiplicity ι κ φ n s (.inl m) from hjm)]
      show rename (embedOriginalLabel (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : inrE (fun _ : ι => n)) : psIdl (ResGeo.PFC p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [universalAbove p (dep := fun _ : ι => n) m hjm,
        universalAbove p (dep := labelMultiplicity ι κ φ n s) (.inl m) (show ¬ j < labelMultiplicity ι κ φ n s (.inl m) from hjm), map_zero]
  have htrImpl : WittVector.truncate n (WittVector.map σ (addCopies κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c))) := by
    rw [ArFm.mvP7, funext hε, addCopies, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c)) +
      (aeval (fun m => aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
        aevalId p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrImpl
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end depInProof_154
section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]
/-- 拆分代入后的上权界由总权乘关系式次数界给出。 原名 w439130.w949381.w230844.w295526。-/
theorem splitUpperWeight (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjH (pairDepth κ n)) :
    ev (ResGeo.PFC p) (pairDepth κ n) (splitRelation (n := n) φ s p ρ) (monomial a 1) ∈
      smDep p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) 1 (k * idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := monomialLevel (K := ResGeo.PFC p) (dep := pairDepth κ n) (dep4 p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (pairDepth κ n) => (k : ℤ) * (dep3 p n Finset.univ v : ℤ)) (splitRelation (n := n) φ s p ρ) (fun v => by
      have h1 := (splitLevel (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (dep3 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [dep3, pairDepth]
      rw [e]; exact h1) a
  rw [scaleDegree] at h
  refine depIffSupp.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [WVD.finsupp2] at h2
  have h3 : (Finsupp.weight (dep3 p n (Finset.univ : Finset (EnlargedLabels ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : idlEqP p (1 : EnlargedLabels ι κ φ s → ℝ) b = idlEqP p (valLtOne2 (Finset.univ : Finset (EnlargedLabels ι κ φ s))) b := by
    congr 1; funext l; simp [valLtOne2]
  rw [e1, indicatorNormalization (p := p) (dep := labelMultiplicity ι κ φ n s) (n := n) (extendedDepthBound hn) Finset.univ b, indicatorNormalization (p := p) (dep := pairDepth κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (dep3 p n (Finset.univ : Finset (EnlargedLabels ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (Finset.univ : Finset (EnlargedLabels ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring
/-- 用关系坐标部分的权控制拆分单项式的消失程度。 原名 w439130.w949381.w230844.w370188。-/
theorem splitLowerWeight (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : ProjH (pairDepth κ n)) :
    ev (ResGeo.PFC p) (pairDepth κ n) (splitRelation (n := n) φ s p ρ) (monomial a 1) ∈
      smDep3 p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (baseLabels (ι := ι) (φ := φ) (s := s) κ)) (idlEqP p (valLtOne2 (relationPart κ)) a) := by
  have h := monomialLevel (K := ResGeo.PFC p) (dep := pairDepth κ n) (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (labelMultiplicity ι κ φ n s) =>
      -(dep3 p n (baseLabels (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (pairDepth κ n) => -(dep3 p n (relationPart κ) v : ℤ)) (splitRelation (n := n) φ s p ρ) (relationNegative p ρ) a
  rw [negativeDegree] at h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [negativeDegree] at h2
  have h3 : (Finsupp.weight (dep3 p n (relationPart κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (baseLabels (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [indicatorNormalization (p := p) (dep := labelMultiplicity ι κ φ n s) (n := n) (extendedDepthBound hn) _ b, indicatorNormalization (p := p) (dep := pairDepth κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (relationPart κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (relationPart κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
variable {p} in
/-- 用差向量部分的权控制指定格点处的消失程度。 原名 w439130.w949381.w230844.w881296。-/
theorem splitGridOrder (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (coefficientBoundByCard ι n s k + 1)) (a : ProjH (pairDepth κ n)) :
    algIndepEqZero (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (extendedCoordinates (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (ResGeo.PFC p) (pairDepth κ n) (splitRelation (n := n) φ s p ρ) (monomial a 1)) ∈
      smDep3 p (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) (valLtOne2 (labelsThrough (ι := ι) (φ := φ) κ i)) (idlEqP p (valLtOne2 (differencePart κ)) a) := by
  have h := monomialLevel (K := ResGeo.PFC p) (dep := pairDepth κ n) (dep10 (labelMultiplicity ι κ φ n s) (ResGeo.PFC p) n (labelsThrough (ι := ι) (φ := φ) κ i)
      (wittVec2 p (ResGeo.PFC p) (extendedCoordinates (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => pointLevelZero p _ _ _) (fun v : inrE (pairDepth κ n) => -(dep3 p n (differencePart κ) v : ℤ)) (splitRelation (n := n) φ s p ρ)
    (differenceAtGrid hn z ρ u i g) a
  rw [negativeDegree] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h' b hb
  rw [negativeDegree] at h2
  have h3 : (Finsupp.weight (dep3 p n (differencePart κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (labelsThrough (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [indicatorNormalization (p := p) (dep := labelMultiplicity ι κ φ n s) (n := n) (extendedDepthBound hn) _ b, indicatorNormalization (p := p) (dep := pairDepth κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (differencePart κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (differencePart κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono
section main
open APF.PPM (sm6)
/-- 把列表中的各个子空间成员条件合并成一个表达式。 原名 w439130.w949381.w230844.w989888。-/
theorem listConditionMem {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : sm6 (IhCases τ V)) (l : List (sm6 (IhCases τ V)))
    {q : smDep5 p dep (ResGeo.PFC p) N} (h₀ : q ∈ smSm3 p dep N y x₀) (h : ∀ x ∈ l, q ∈ smSm3 p dep N y x) :
    q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ smSm3 p dep N y x ⊓ smSm3 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩
/-- 按支撑上的判定条件把多项式代入后的乘积分为两部分。 原名 w439130.w949381.w230844.w845182。-/
theorem partitionExpansion {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main
end OfDvdSumNonposTheory
end Arithmetic.ConstTuple
end
end

/- P.M05968 → P.AbcPolynomialMethod.NullSpaceVanishing.HkOneLeCast
   直接导入 P.M31250。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
open ContainsSpecialLinearNumberField
/-- 若支撑内各单项式的像都属于子空间，则全式的像也属于该子空间。 原名 w439130.w949381.w576900.v797687。-/
theorem ContainsSpecialLinearNumberField.monomialImageMem {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)
end Arithmetic.ConstTuple
end
end

/- P.M79082 → P.AbcPolynomialMethod.NullSpaceVanishing.Bottom
   直接导入 P.M31250、P.M31552。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open ContainsSpecialLinearNumberField
namespace PlaceA
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}
/-- 对正深度列选取层号为零的坐标。 原名 w439130.w949381.w877358.w057773。-/
def bottomIndex (l : L) (h : 0 < dep l) : inrE dep := ⟨(l, 0), h⟩
/-- 通用向量的首坐标是该列底层变量。 原名 w439130.w949381.w877358.w390454。-/
theorem bottomCoordinate (l : L) (h : 0 < dep l) : (aevalId p dep K l).coeff 0 = X (bottomIndex l h) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos h
/-- 在整数点平移底层变量，相当于加上对应整数坐标。 原名 w439130.w949381.w877358.w128763。-/
theorem translateBottom (y : L → ℤ) (l : L) (h : 0 < dep l) :
    algIndepEqZero dep K (wittVec2 p K y) (X (bottomIndex l h)) = (y l : psIdl K dep) + X (bottomIndex l h) := by
  rw [algIndepEqZero, Pt.wittVecE4, depEqCoeff]
  show ((wittVec2 p (psIdl K dep) y + aevalId p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, wittVecE8, bottomCoordinate l h]
/-- 若变量代入误差具有一阶消失性，全式的求值误差也具有这一性质。 原名 w439130.w949381.w877358.w950222。-/
theorem evalDifferenceOrder {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* psIdl K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : psIdl K dep) ∈ smDep3 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : psIdl K dep) ∈ smDep3 p dep K ω 1 := by
  have mul : ∀ {Q : psIdl K dep} (R : psIdl K dep), Q ∈ smDep3 p dep K ω 1 → Q * R ∈ smDep3 p dep K ω 1 := fun R hQ => by
    simpa using mulDep4 hQ (depIffSupp3.2 fun a _ => degNonneg hω a : R ∈ smDep3 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : psIdl K dep) =
        (ψ F - ((eval g F : ℤ) : psIdl K dep)) * ψ (X l) + (ψ (X l) - (g l : psIdl K dep)) * ((eval g F : ℤ) : psIdl K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))
/-- 用素数幂补偿层深后，底层变量的幂按列权计算次数。 原名 w439130.w949381.w877358.w382667。-/
theorem bottomPowerWeight {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottomIndex l h) ^ p ^ m) ^ j : psIdl K dep) ∈ smDep2 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SigDep.depDep2 (p := p) (K := K) (ω := ω) (bottomIndex l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * natBd p (bottomIndex l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powDep2 (e ▸ h1) j
/-- 由一阶消失条件及乘积估计控制夹在两个乘子之间的幂。 原名 w439130.w949381.w877358.w260367。-/
theorem vanishingPower [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : psIdl K dep} (h : algIndepEqZero dep K y Q ∈ smDep3 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : psIdl K dep) : R * Q ^ a * R' ∈ smDep4 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mulDep5 hω ?_ _
  rw [smDep4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDep.qDep2 (powDep5 h a) (by rwa [mul_one])
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}
/-- 对扩展变量组中的坐标检验单位消失阶。 原名 w439130.w949381.w877358.w743630。-/
theorem groupVariableOrder {T : Finset (EnlargedLabels ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : EnlargedLabels ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    algIndepEqZero (labelMultiplicity ι κ φ (m + 1) s) _ (wittVec2 p _ y) (renameOriginal p (m + 1) (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) ∈ smDep3 p _ _ (valLtOne2 T) 1 := by
  refine evalDifferenceOrder (SigDep.valNonneg21 T)
    ((((algIndepEqZero (labelMultiplicity ι κ φ (m + 1) s) _ (wittVec2 p _ y)).comp ((renameOriginal p (m + 1)).comp
      (grpOver p (fun _ : ι => m + 1) (ResGeo.PFC p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < labelMultiplicity ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : renameOriginal (κ := κ) (φ := φ) (s := s) p (m + 1) ((aevalId p (fun _ : ι => m + 1) (ResGeo.PFC p) l).coeff 0) =
      X (bottomIndex _ h0) := by
    rw [bottomCoordinate l (Nat.succ_pos m)]
    exact rename_X _ _
  have e3Impl : ((y (.inl l) : ℤ) : psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (psIdl (ResGeo.PFC p) (labelMultiplicity ι κ φ (m + 1) s)) p m) _
  show algIndepEqZero (labelMultiplicity ι κ φ (m + 1) s) _ (wittVec2 p _ y) (renameOriginal p (m + 1) (grpOver p (fun _ : ι => m + 1) (ResGeo.PFC p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, grpOver, aeval_X, map_pow, map_pow, e2, translateBottom, Nat.add_sub_cancel, add_pow_char_pow, e3Impl, add_sub_cancel_left]
  have := SigDep.qDep5 (bottomPowerWeight (p := p) (K := ResGeo.PFC p) (ω := valLtOne2 T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, valLtOne2, if_pos (hT l)] at this
end PlaceA
open PlaceA GeoPlace
end Arithmetic.ConstTuple
end
end
