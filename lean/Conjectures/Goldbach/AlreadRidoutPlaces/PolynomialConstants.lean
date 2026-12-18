import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.NullCertificates
import Conjectures.Goldbach.AlreadRidoutPlaces.VanishingSpaces

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 在导数和消失条件下传递多项式常数界。 -/

/- P.M20063 → P.AbcPolynomialMethod.TowerConstants.SubgroupElim
   直接导入 P.M72764。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 规定规则系统的分母规模及格点界函数，并给出两者所需的估计。 原名 w439130.w949381.w391179.v074912。-/
class RuleScales where
  sz : ℕ → ℕ
  factorialBound : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  normLePow : ℕ → ℕ → ℕ → ℕ
  powBoundInProof_92 : ∀ d n M, normLePow d n M ≤ arTuple2 d n M
variable [RuleScales]
/-- 用有限索引记录各列的权、阶段参数、整数幂次和布尔选择。 原名 w439130.w949381.w391179.v167553。-/
abbrev RuleParameters (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (RuleScales.sz k)) × (Fin s → Fin (k * k * RuleScales.sz k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)
/-- 将变量数和深度代入格点界，并按阶段参数确定尺度。 原名 w439130.w949381.w391179.v992182。-/
def gridBound (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := RuleScales.normLePow (Fintype.card ι) n (reciprocalScale k s)
/-- 将较小方盒中的点嵌入完整检验方盒。 原名 w439130.w949381.w391179.w904038。-/
def extendGrid {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (gridBound ι n s k + 1)) (m : ι) : Fin (coefficientBoundByCard ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (RuleScales.powBoundInProof_92 _ _ _))
section ruleSystem
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
/-- 汇集规则系统成立所需的范围、正性和大小条件。 原名 w439130.w949381.w391179.w885911。-/
structure RuleBounds : Prop where
  le : s ≤ k
  pos : 0 < separationUnit k s
  count : geometricAllowance k s s / RuleScales.sz k < (separationUnit k s / 2) ^ Fintype.card (inrE (labelMultiplicity ι κ φ n s))
  theta : 3 ≤ separationUnit k s * RuleScales.sz k
  normLePow : gridBound ι n s k < RuleScales.sz k
  log : (k + 1 : ℝ) * Real.log ((fieldCoefficientBound (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ smallRatio k / k * RuleScales.sz k
  uniformMordellCountSharpEqRoot : (k + 2) ^ s * ((1 + (gridBound ι n s k + 1) ^ Fintype.card ι) + 4) ≤ RuleScales.sz k
variable {ι κ φ s k}
/-- 将列参数下截到二，再除以统一的分母尺度。 原名 w439130.w949381.w391179.w754010。-/
def normalizedWeight (x : RuleParameters ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (RuleScales.sz k : ℝ≥0)
/-- 原坐标和副本共用归一化列权，其余坐标取单位权。 原名 w439130.w949381.w391179.w029735。-/
def extendedWeights (x : RuleParameters ι φ s k) : EnlargedLabels ι κ φ s → ℝ≥0
  | .inl l => normalizedWeight x l
  | .inr (.inr (.inr (.inl (_, l)))) => normalizedWeight x l
  | _ => 1
/-- 将阶段整数参数除以统一分母，得到实数阈值。 原名 w439130.w949381.w391179.w528054。-/
def stageThreshold (x : RuleParameters ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (RuleScales.sz k : ℝ)
variable (κ)
open Classical in
/-- 合并零点和有限整数格点给出的阶段限制。 原名 w439130.w949381.w391179.w915440。-/
def gridConstraint (i : Fin s) : sm6 (IhCases (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (labelsThrough κ i) (2 * separationUnit k s)))
    ((Finset.univ : Finset (ι → Fin (gridBound ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, extendGrid g))) (labelsThrough κ i) (2 * separationUnit k s)))
open Classical in
/-- 在阶段选列集合上保留扩展权，在集合外取零。 原名 w439130.w949381.w391179.w980071。-/
def restrictedWeights (x : RuleParameters ι φ s k) (i : Fin s) : EnlargedLabels ι κ φ s → ℝ≥0 := fun l => if l ∈ labelsThrough κ i then extendedWeights x l else 0
open Classical in
/-- 把前序条件、检验点及权参数装配为单个阶段的规则。 原名 w439130.w949381.w391179.w774508。-/
def stageRule (x : RuleParameters ι φ s k) (i : Fin s) (Pre : sm6 (IhCases (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k)))) :
    SmRules (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k)) where
  z := .inr (.inl i)
  T := labelsThrough κ i
  θ := separationUnit k s
  ω := restrictedWeights κ x i
  γ := adjustedThreshold k s (i + 1) (stageThreshold x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := nonnegativeGap k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ gridConstraint κ n i ⊓ baseConstraint κ n }
/-- 从初始条件出发，逐步交入各阶段的输出限制。 原名 w439130.w949381.w391179.w489150。-/
def cumulativeCondition (x : RuleParameters ι φ s k) : ℕ → sm6 (IhCases (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k)))
  | 0 => baseConstraint κ n
  | j + 1 => if h : j < s then cumulativeCondition x j ⊓ (stageRule κ n x ⟨j, h⟩ (cumulativeCondition x j)).K (.inl ()) else cumulativeCondition x j
/-- 将当前累计条件代入规则，取指定分量的输出。 原名 w439130.w949381.w391179.w120647。-/
def stageOutput (x : RuleParameters ι φ s k) (i : Fin s) : sm6 (IhCases (EnlargedLabels ι κ φ s) (EvaluationLabels ι s (coefficientBoundByCard ι n s k))) :=
  (stageRule κ n x i (cumulativeCondition κ n x i)).K (.inl ())
variable (ι φ s k)
open Classical in
/-- 将有限顺序的各阶段规则与深度、权和索引装配为完整系统。 原名 w439130.w949381.w391179.w834666。-/
def ruleSystem (x : RuleParameters ι φ s k) : FinRules where
  ι := EnlargedLabels ι κ φ s
  V := EvaluationLabels ι s (coefficientBoundByCard ι n s k)
  fin := inferInstance
  dec := decidableEnlargedLabels ι κ φ s
  k := RuleScales.sz k
  n := n
  dep := labelMultiplicity ι κ φ n s
  τ := extendedWeights x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => stageRule κ n x i (cumulativeCondition κ n x i)
end ruleSystem
end Arithmetic.ConstTuple.RuleSystem
end
end

/- P.M83465 → P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomial2
   直接导入 P.M58536、P.M28137、P.M44118、Q.M31110。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
section orderIdeal
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (psIdl K dep)}
/-- 指数为一的单坐标权由层号和列深度对应的素数幂之比给出。 原名 w439130.v447140.w957474。-/
theorem normalizedSingleWeight (v : inrE dep) :
    idlEqP p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [idlEqP, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, natBd]
/-- 阶数要求非正时，单位元属于消失理想。 原名 w439130.v447140.w829390。-/
theorem oneInNonpositive {t : ℝ} (ht : t ≤ 0) : (1 : psIdl K dep) ∈ orderIdeal p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [depIffSupp3]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [idlEqP] using ht
/-- 阶数要求非正时，任意多项式都属于消失理想。 原名 w439130.v447140.w152936。-/
theorem anyInNonpositive {t : ℝ} (ht : t ≤ 0) (Q : psIdl K dep) : Q ∈ orderIdeal p K dep n f t := by
  simpa using (orderIdeal p K dep n f t).mul_mem_left Q (oneInNonpositive ht)
/-- 降低要求的阶数可扩大消失理想。 原名 w439130.v447140.w492570。-/
theorem orderAntitoneIdeal {s t : ℝ} (h : s ≤ t) : orderIdeal p K dep n f t ≤ orderIdeal p K dep n f s := by
  unfold orderIdeal
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [depIffSupp3] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)
/-- 两个消失理想的乘积包含于阶数相加的消失理想中。 原名 w439130.v447140.w962240。-/
theorem orderIdealMul (s t : ℝ) :
    orderIdeal p K dep n f s * orderIdeal p K dep n f t ≤ orderIdeal p K dep n f (s + t) := by
  unfold orderIdeal
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mulDep4 hA hB, by simp⟩
/-- 每个向量坐标都属于由其归一化权给出的消失理想。 原名 w439130.v447140.w396972。-/
theorem coordinateInOrder {j : ℕ} (hj : j < n) :
    f.coeff j ∈ orderIdeal p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : inrE (fun _ : Unit => n)) : psIdl K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact depEqCoeff _ _⟩)
  rw [depIffSupp3]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (normalizedSingleWeight (p := p) (dep := fun _ : Unit => n) (⟨((), j), hj⟩ : inrE (fun _ : Unit => n))).ge
variable (p K dep n f) in
/-- 规定展开后每个系数满足扣除对应指数权的消失条件。 原名 w439130.v447140.w034261。-/
def filteredCoefficients (t : ℝ) : AddSubgroup (psIdl (psIdl K dep) dep) :=
  { carrier := {G | ∀ J : ProjH dep, G.coeff J ∈ orderIdeal p K dep n f (t - idlEqP p 1 J)}
    zero_mem' := by
      intro J
      rw [show (0 : psIdl (psIdl K dep) dep).coeff J = 0 from map_zero (lcoeff (psIdl K dep) J)]
      exact zero_mem _, add_mem' := by
      intro G H hG hH J
      rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (psIdl K dep) J) G H]
      exact add_mem (hG J) (hH J)
    neg_mem' := by
      intro G hG J
      rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (psIdl K dep) J) G]
      exact neg_mem (hG J) }
/-- 展开滤过子群的逐系数成员条件。 原名 w439130.v447140.w506549。-/
theorem filteredCoeffIff {t : ℝ} {G : psIdl (psIdl K dep) dep} :
    G ∈ filteredCoefficients p K dep n f t ↔ ∀ J : ProjH dep, G.coeff J ∈ orderIdeal p K dep n f (t - idlEqP p 1 J) := Iff.rfl
/-- 阶界非正时，每个系数自动满足相应条件。 原名 w439130.v447140.w539635。-/
theorem coefficientsAtZero {t : ℝ} (ht : t ≤ 0) (G : psIdl (psIdl K dep) dep) : G ∈ filteredCoefficients p K dep n f t :=
  filteredCoeffIff.2 fun J => anyInNonpositive
    (by linarith [degNonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _
/-- 逐系数的消失约束随所需阶数增加而变强。 原名 w439130.v447140.w618185。-/
theorem filteredAntitone {s t : ℝ} (h : s ≤ t) : filteredCoefficients p K dep n f t ≤ filteredCoefficients p K dep n f s :=
  fun _ hG => filteredCoeffIff.2 fun J => orderAntitoneIdeal (by linarith) (filteredCoeffIff.1 hG J)
/-- 相乘时逐系数的消失阶下界可以相加。 原名 w439130.v447140.w663720。-/
theorem filteredMul {s t : ℝ} {G H : psIdl (psIdl K dep) dep} (hG : G ∈ filteredCoefficients p K dep n f s)
    (hH : H ∈ filteredCoefficients p K dep n f t) : G * H ∈ filteredCoefficients p K dep n f (s + t) := by
  classical
  rw [filteredCoeffIff]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hJImpl : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - idlEqP p 1 J = (s - idlEqP p 1 x.1) + (t - idlEqP p 1 x.2) := by
    rw [← hJImpl, mLeAdd]
    ring
  rw [hd]
  exact orderIdealMul _ _ (Ideal.mul_mem_mul (filteredCoeffIff.1 hG x.1) (filteredCoeffIff.1 hH x.2))
/-- 乘方使逐系数的消失阶下界按指数扩大。 原名 w439130.v447140.w824025。-/
theorem filteredPower {t : ℝ} {G : psIdl (psIdl K dep) dep} (hG : G ∈ filteredCoefficients p K dep n f t) (k : ℕ) :
    G ^ k ∈ filteredCoefficients p K dep n f (k * t) := by
  induction k with
  | zero => exact coefficientsAtZero (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := filteredMul ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]
/-- 有限乘积满足各项阶数之和对应的逐系数条件。 原名 w439130.v447140.w347173。-/
theorem filteredProduct {σ : Type} (s : Finset σ) (g : σ → psIdl (psIdl K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ filteredCoefficients p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ filteredCoefficients p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact coefficientsAtZero (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact filteredMul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end orderIdeal
section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (ResGeo.PFC p)}
variable (p n α β) in
/-- 由逐系数消失条件建立与乘法相容的整数滤过。 原名 w439130.v447140.w739323。-/
def orderFiltration : WVD.MulSubgroups (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n)) where
  F x := filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := coefficientsAtZero (by simp) _
  mul := by
    intro x y a b ha hb
    have h := filteredMul ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p / (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h
/-- 按坐标层号换算整数滤过与归一化消失阶。 原名 w439130.v447140.w227786。-/
theorem filtrationScale (j : ℕ) : (orderFiltration p n α β).F (-1 * (p : ℤ) ^ j) =
    filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring
/-- 将常向量置于消失阶滤过的零级。 原名 w439130.v447140.w376441。-/
theorem constantLevel (m : ℕ) (a : WittVector p (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) :
    WVD.AnalyticAtH (orderFiltration p n α β) 0 m a :=
  fun _ _ => coefficientsAtZero (by simp) _
/-- 控制通用向量在消失阶滤过中的层级。 原名 w439130.v447140.w552036。-/
theorem universalOrderLevel (m : ℕ) (l : Fin 2) :
    WVD.AnalyticAtH (orderFiltration p n α β) (-1) m (aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) l) := by
  intro j _
  rw [filtrationScale]
  by_cases hj : j < n
  · have hc : (aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : inrE (commonDepth n)) : psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n)) := by
      simp [aevalId, commonDepth, hj]
    rw [hc, filteredCoeffIff]
    intro J
    erw [coeff_X']
    split_ifs with hJImpl
    · subst hJImpl
      exact oneInNonpositive (sub_nonpos.2
        (normalizedSingleWeight (p := p) (dep := commonDepth n) (⟨(l, j), hj⟩ : inrE (commonDepth n))).ge)
    · exact zero_mem _
  · have hc : (aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) l).coeff j = 0 := by
      simp [aevalId, commonDepth, hj]
    rw [hc]
    exact zero_mem _
/-- 估计线性向量式在截断范围内的滤过层级。 原名 w439130.v447140.w054002。-/
theorem linearOrderLevel {m : ℕ} (hm : m < n) :
    WVD.AnalyticAtH (orderFiltration p n α β) (-1) m
      (WittVector.map (C : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
        (wittLinear p n α β)) := by
  intro j hj
  rw [filtrationScale, WittVector.map_coeff, filteredCoeffIff]
  intro J
  rw [coeff_C]
  split_ifs with hJImpl
  · subst hJImpl
    rw [show idlEqP p 1 (0 : ProjH (commonDepth n)) = 0 by simp [idlEqP], sub_zero]
    exact coordinateInOrder (hj.trans_lt hm)
  · exact zero_mem _
/-- 对线性向量式的坐标作平移，得到逐系数消失阶约束。 原名 w439130.v447140.w796316。-/
theorem translateCoordinate {j : ℕ} (hj : j < n) :
    isRelBind p (commonDepth n) (ResGeo.PFC p) ((wittLinear p n α β).coeff j) ∈
      filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (ResGeo.PFC p),
      WittVector.map (isRelBind p (commonDepth n) (ResGeo.PFC p) :
        psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n))) γ) =
      WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (ResGeo.PFC p),
      WittVector.map (C : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (commonDepth n))) γ) =
      WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (isRelBind p (commonDepth n) (ResGeo.PFC p) :
        psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
        (aevalId p (commonDepth n) (ResGeo.PFC p) l)) =
      WittVector.truncate n
        (WittVector.map (C : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
          (aevalId p (commonDepth n) (ResGeo.PFC p) l) + aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) l) :=
    fun l => wittVecE2 (K := ResGeo.PFC p) (dep := commonDepth n)
      (Pt.map (C : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
        (aevalId p (commonDepth n) (ResGeo.PFC p)) + aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n))) l
  have key : WittVector.truncate n
      (WittVector.map (isRelBind p (commonDepth n) (ResGeo.PFC p) :
        psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n)) (wittLinear p n α β)) =
      WittVector.truncate n
        (WittVector.map (C : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
          (wittLinear p n α β) +
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) α *
            aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) 0 +
          WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) β *
            aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) 1)) := by
    simp only [wittLinear, map_add, map_mul, hα, hα', ht]
    ring
  have hc : isRelBind p (commonDepth n) (ResGeo.PFC p) ((wittLinear p n α β).coeff j) =
      (WittVector.map (C : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
          (wittLinear p n α β) +
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) α *
            aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) 0 +
          WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) β *
            aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : WVD.AnalyticAtH (orderFiltration p n α β) (-1) j
      (WittVector.map (C : psIdl (ResGeo.PFC p) (commonDepth n) →+* psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))
          (wittLinear p n α β) +
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) α *
            aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) 0 +
          WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n))) β *
            aevalId p (commonDepth n) (psIdl (ResGeo.PFC p) (commonDepth n)) 1)) :=
    (linearOrderLevel hj).add ((((constantLevel j _).mul (universalOrderLevel j 0)).add
      ((constantLevel j _).mul (universalOrderLevel j 1))).ofeqA (by norm_num))
  have h := hI j le_rfl
  rw [filtrationScale] at h
  rw [hc]
  exact h
/-- 将平移后的逐系数估计推广到消失理想中的任意多项式。 原名 w439130.v447140.w852644。-/
theorem translateOrder {ν : ℝ} {A : psIdl (ResGeo.PFC p) (fun _ : Unit => n)}
    (hA : A ∈ smDep3 p (fun _ : Unit => n) (ResGeo.PFC p) 1 ν) :
    isRelBind p (commonDepth n) (ResGeo.PFC p)
            (ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => wittLinear p n α β) A) ∈
      filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) ν := by
  rw [depIffSupp3] at hA
  have hmonImpl : ∀ a ∈ A.support, isRelBind p (commonDepth n) (ResGeo.PFC p)
      (ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => wittLinear p n α β) (monomial a (A.coeff a))) ∈
        filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) ν := by
    intro a ha
    have hprodImpl := filteredProduct (p := p) (K := ResGeo.PFC p) (dep := commonDepth n) (n := n)
      (f := wittLinear p n α β) a.support
      (fun v => isRelBind p (commonDepth n) (ResGeo.PFC p) ((wittLinear p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => filteredPower (translateCoordinate v.2) _)
    have hdegImpl : idlEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, natBd]
    have heq : isRelBind p (commonDepth n) (ResGeo.PFC p)
        (ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => wittLinear p n α β) (monomial a (A.coeff a))) =
        algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (commonDepth n)) (commonDepth n)) (A.coeff a) *
          ∏ v ∈ a.support, isRelBind p (commonDepth n) (ResGeo.PFC p) ((wittLinear p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine filteredAntitone ?_ (filteredMul (coefficientsAtZero (t := 0) le_rfl _) hprodImpl)
    rw [zero_add, ← hdegImpl]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ hmonImpl
end linear
/-- 从平移展开中抽取导数系数，得到消失阶损失界。 原名 w439130.v447140.w496553。-/
theorem differentiateOrder : DifferentiateOrder := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : isRelBind p (commonDepth n) (ResGeo.PFC p) Q ∈
      filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) ν := by
    unfold orderIdeal at hQ
    refine Submodule.span_induction
      (p := fun x _ => isRelBind p (commonDepth n) (ResGeo.PFC p) x ∈
        filteredCoefficients p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact translateOrder hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := filteredMul (coefficientsAtZero (t := 0) le_rfl (isRelBind p (commonDepth n) (ResGeo.PFC p) r)) hx
      rwa [zero_add] at h
  rw [pderiv2]
  exact orderAntitoneIdeal (by linarith) (filteredCoeffIff.1 hcop I)
end Arithmetic.Roth
end
end
