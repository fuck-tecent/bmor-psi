import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 -/

section -- P.M95573
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 以 S.lamA 定义此量。 -/ def X : Type := S.lamA
/-- 为类型推断提供 MetricCone 实例。 -/ instance : MetricCone S.X := MetricCone.toMetricSpaceSubtype S.lamA S.filterMemLam_2 S.lamMembership_2 S.lamGtRange
/-- 为类型推断提供 MulAction 实例。 -/ instance : MulAction ProjVarsAux S.X where
  smul g x := ⟨S.filterAux_13 g x.1, S.filterMemLam_3 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.filterEqX x.1)
  mul_smul g h x := Subtype.ext (S.filterEq_13 g h x.1)
/-- 以 S.sInfInlCond x.1 定义此量。 -/ def D (x : S.X) : ℝ := S.sInfInlCond x.1
/-- 以 {x | x.1 ∈ S.lam5 a} 定义此量。 -/ def isBddGtFm (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.lam5 a}
/-- 用S.filterAux_12定义 inlLeDist。 -/ def inlLeDist (a : ℝ≥0) (x : S.X) : S.X := ⟨S.filterAux_12 a x.1, lam5.powDvdIdeal (S.filterMemLam a x.1 x.2)⟩
/-- 以 x.2.1.choose 定义此量。 -/ def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
/-- 证明 S.InlH (S.rep x) x.1。 -/ theorem inlCondRep (x : S.X) : S.InlH (S.rep x) x.1 := x.2.1.choose_spec
/-- 引入条件 InlCondLamCond S.d R S.lam x.1 w。 -/ def KillingSm (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := InlCondLamCond S.d R S.lam x.1 w
open Classical in
/-- 根据条件分段定义 K。 -/ def K {σ : Type} [Fintype σ] (Z : σ → smVarieties) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.FilterPrimesPrimes Z E ∧ S.KillingSm x fun p => S.ζ p (E p) a then h.2.choose else 0
/-- 用suppMonomialD3定义 triA。 -/ def triA (x y z : S.A.M.F) : S.A.M.F := suppMonomialD3 S.A.mass (onePt2 ℚ) ![x, y, z] (0, 1)
/-- 给出 SSImpl 的逐点定义。 -/ def SSImpl (x y z : S.X) : ℝ := ultralimit R.U fun i => RMA.radius (S.triA (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
/-- 给出 tendstoGtMvPoly 的逐点定义。 -/ def tendstoGtMvPoly (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ultralimit R.U fun i => S.A.mvP4 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)
/-- 将 B、ν 等组织成一组数据。 -/ structure MetricSpaceBotGtMulActionRepData : Type 1 where
  B : Type
  [mBImpl : MetricSpace B]
  [cBImpl : CAT0 B]
  [botGt : MulAction ProjVarsAux B]
  [iMemRules : IsIsometricSMul ProjVarsAux B]
  ν : S.X → B
  limTop : S.X → B → ℝ
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType95573 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType95573 实例。 -/
instance fieldProjection95573Aux1Part0 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.mBImpl := @MetricSpaceBotGtMulActionRepData.mBImpl
/-- 为类型推断提供 fieldProjectionType95573 实例。 -/
instance fieldProjection95573Aux1Part1 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.cBImpl := @MetricSpaceBotGtMulActionRepData.cBImpl
/-- 为类型推断提供 fieldProjectionType95573 实例。 -/
instance fieldProjection95573Aux1Part2 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.botGt := @MetricSpaceBotGtMulActionRepData.botGt
/-- 为类型推断提供 fieldProjectionType95573 实例。 -/
instance fieldProjection95573Aux1Part3 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.iMemRules := @MetricSpaceBotGtMulActionRepData.iMemRules
variable {S}
/-- 将 subgroupEquiv_5、hDistBound 等组织成一组数据。 -/ structure MetricSpaceBotGtMulActionRepData.ColumnAxioms (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  subgroupEquiv_5 : ∀ (g : ProjVarsAux) x, v.ν (g • x) = g • v.ν x
  hDistBound : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  hDistEq_3 : ∀ x, dist (v.ν x) (v.ν 0) = idealEqLog x
  distZero : ∀ x, CAT0.IsGeodesicallyConcave (v.limTop x)
  valueEqZero_54 : ∀ x, v.limTop x (v.ν 0) = 0
  natAbsEqMul : ∀ (t : ℝ≥0) x p, v.limTop (t • x) p = t * v.limTop x p
  subgroupEquiv_6 : ∀ (g : ProjVarsAux) x p, v.limTop (g • x) (g • p) = v.limTop x p
  subLeDist_3 : ∀ x y p q, (v.limTop x p - v.limTop y p) - (v.limTop x q - v.limTop y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ x z, matA x z ≤ v.limTop x (v.ν z)
  hDistBound_4 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + idealEqLog x ^ 2 - 2 * v.limTop x p
variable (S)
/-- 以 ℕ → ∀ ℓ, S.A.X ℓ 定义此量。 -/ abbrev MvPolyAevalCond := ℕ → ∀ ℓ, S.A.X ℓ
/-- 用对数定义 logFactor。 -/ def logFactor (u : ℕ → ℕ) (n n' : S.MvPolyAevalCond) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) / (Real.log (u i) * (S.lam i : ℝ) ^ 2)
/-- 要求 (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) 等条件。 -/ def IntegralEqFilterCond (u : ℕ → ℕ) (n : S.MvPolyAevalCond) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.logFactor u n (fun _ _ => L2Pt.o) i ≤ C
variable {S}
/-- 将 surj、distEqPow 等组织成一组数据。 -/
structure SurjTendstoLogFactorRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) (pt : S.MvPolyAevalCond → v.B) : Prop where
  surj : ∀ p, ∃ n, S.IntegralEqFilterCond u n ∧ pt n = p
  distEqPow : ∀ n n', S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u n' → Tendsto (S.logFactor u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  existsSmulInvSmulCastNeZero : ∀ (g : ProjVarsAux) n, S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  inlCond_2 : ∀ (x : S.X) y, S.InlH y x.1 → S.IntegralEqFilterCond u (fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
  hTendstoGt : ∀ (x : S.X) y n, S.InlH y x.1 → S.IntegralEqFilterCond u n → Tendsto (fun i =>
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.limTop x (pt n)))
/-- 将 logBd16、col组织成一组数据。 -/ structure LogBoundInlCondFilterRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  logBd16 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.InlH y x.1 → S.InlH y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.limTop x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.InlH y x.1 → S.InlH y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (c * S.lam i) ∧ BinFm.IntStep (y' i) (c * S.lam i) ∧
      S.d.primesLog (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.limTop x n + v.limTop z n - e ≤ v.limTop (APF.Ultralimits.MetricCone.box x z) n
end IndepH
end APF.Ultralimits
end
end

section -- P.M20071
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsLtOne
/-- 将 P、o 等组织成一组数据。 -/ structure MetDep (A : AGG) : Type 1 where
  P : Type
  [end4 : MetricSpace P]
  [countablePolynomial : CAT0 P]
  [depAux_5 : MulAction sgEquiv P]
  [hEvalDistinctEqPull : IsIsometricSMul sgEquiv P]
  o : P
  hOEq : ∀ g : sgEquiv, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType20071 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType20071 实例。 -/ instance fieldProjection20071Aux1Part0 : fieldProjectionType20071 @MetDep.end4 := @MetDep.end4
/-- 为类型推断提供 fieldProjectionType20071 实例。 -/
instance fieldProjection20071Aux1Part1 : fieldProjectionType20071 @MetDep.countablePolynomial := @MetDep.countablePolynomial
/-- 为类型推断提供 fieldProjectionType20071 实例。 -/ instance fieldProjection20071Aux1Part2 : fieldProjectionType20071 @MetDep.depAux_5 := @MetDep.depAux_5
/-- 为类型推断提供 fieldProjectionType20071 实例。 -/
instance fieldProjection20071Aux1Part3 : fieldProjectionType20071 @MetDep.hEvalDistinctEqPull := @MetDep.hEvalDistinctEqPull
/-- 将 subgroupEquiv_5、hDistBound 等组织成一组数据。 -/ structure MetDep.ColumnAxioms {A : AGG} (T : MetDep A) : Prop where
  subgroupEquiv_5 : ∀ (g : sgEquiv) y, T.ν (g • y) = g • T.ν y
  hDistBound : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  hDistEq_3 : ∀ y, dist (T.ν y) T.o = RMA.radius y.negShift
  distZero : ∀ y, CAT0.IsGeodesicallyConcave (T.b y)
  valueEqZero_54 : ∀ y, T.b y T.o = 0
  natAbsEqMul : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  subgroupEquiv_6 : ∀ (g : sgEquiv) y p, T.b (g • y) (g • p) = T.b y p
  subLeDist_3 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  matrixBound_9 : ∀ y z, RMA.cPair y.negShift z.negShift ≤ T.b y (T.ν z)
  hDistBound_4 : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + RMA.radius y ^ 2 - 2 * T.b y p
namespace MetDep.ColumnAxioms
variable {A : AGG} {T : MetDep A} (h : T.ColumnAxioms)
include h
/-- 改写后证明 T.ν 0 = T.o。 -/ theorem distEqZeroEq : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.hDistEq_3, L2F.valEqZero42, RMA.valEqZero8])
/-- 化简后得到 T.b 0 p = 0。 -/ theorem boundedDegreeMvPoly_7 (p : T.P) : T.b 0 p = 0 := by simpa using h.natAbsEqMul 0 0 p
/-- 给出 |T.b y p - T.b y' q| 的上界。 -/ theorem distDistComm (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.subLeDist_3 y y' p T.o
  have h₂ := h.subLeDist_3 y' y p T.o
  have h₃ := h.subLeDist_3 y' 0 p q
  have h₄ := h.subLeDist_3 y' 0 q p
  simp only [h.valueEqZero_54, h.boundedDegreeMvPoly_7] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- 化简后得到 |T.b y p| ≤ dist y 0 * dist p T.o。 -/ theorem distBd13 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.boundedDegreeMvPoly_7] using h.distDistComm y 0 p p
end MetDep.ColumnAxioms
variable {R : UFTopUnif} (S : IndepH R) (T : ℕ → MetDep S.A)
/-- 给出 lamSubmod_3 的逐点定义。 -/ abbrev lamSubmod_3 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
/-- 给出 sm22 的逐点定义。 -/ abbrev sm22 := UltrafilterMetricSpaceBddData R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
/-- 给出 sf3 的逐点定义。 -/ abbrev sf3 := separationQuotientUltrafilter R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
variable {S T}
/-- 构造满足距离条件的 C。 -/ theorem sm22.filterLeC_4 (g : ProjVarsAux) (p : sm22 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).hOEq (g i), dist_smul]
/-- 给出 valStrictBd 的逐点定义。 -/ def sm22.valStrictBd (g : ProjVarsAux) (p : sm22 S T) : sm22 S T := ⟨fun i => g i • p.val i, p.filterLeC_4 g⟩
/-- 给出 algMap 的逐点定义。 -/ def sm22.algMap : sm22 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩
/-- 证明与F有关的存在性结论。 -/
theorem subfieldEq_25 (g : ProjVarsAux) : ∃ F : sf3 S T → sf3 S T, ∀ p : sm22 S T, F (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) :=
  (separationQuotientUltrafilter.injEqIsPushout (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (sm22.algMap.filterLeC_4 g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
/-- 以 (subfieldEq_25 g).choose 定义此量。 -/ def sf8 (g : ProjVarsAux) : sf3 S T → sf3 S T := (subfieldEq_25 g).choose
/-- 求出 sf8 g (separationQuotientUltrafilter.mk p) 的等价表达式。 -/
theorem subfieldEq_18 (g : ProjVarsAux) (p : sm22 S T) : sf8 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) := (subfieldEq_25 g).choose_spec p
/-- 逐步推得 sf8 1 p = p。 -/ theorem subfieldEqP (p : sf3 S T) : sf8 1 p = p := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  exact (subfieldEq_18 1 p).trans (separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i)))
/-- 改写后证明 sf8 (g * h) p = sf8 g (sf8 h p)。 -/ theorem subfieldEq_28 (g h : ProjVarsAux) (p : sf3 S T) : sf8 (g * h) p = sf8 g (sf8 h p) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEq_18, subfieldEq_18, subfieldEq_18]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
/-- 改写后证明 (sf8 g : sf3 S T → sf3 S T) 的保距性。 -/
theorem isometrySubfield (g : ProjVarsAux) : Isometry (sf8 g : sf3 S T → sf3 S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  rw [subfieldEq_18, subfieldEq_18, separationQuotientUltrafilter.dist35, separationQuotientUltrafilter.dist35]
  simp only [sm22.valStrictBd, dist_smul]
/-- 为类型推断提供 MulAction 实例。 -/ instance : MulAction ProjVarsAux (sf3 S T) where
  smul := sf8
  one_smul := subfieldEqP
  mul_smul := subfieldEq_28
/-- 为类型推断提供 IsIsometricSMul 实例。 -/ instance : IsIsometricSMul ProjVarsAux (sf3 S T) := ⟨isometrySubfield⟩
/-- 求出 g • separationQuotientUltrafilter.mk p 的等价表达式。 -/
theorem subfieldEqEq (g : ProjVarsAux) (p : sm22 S T) : g • separationQuotientUltrafilter.mk p = separationQuotientUltrafilter.mk (p.valStrictBd g) := subfieldEq_18 g p
/-- 给出 lamAux_26 的逐点定义。 -/ def lamAux_26 (x : S.filterAux_6) (p : sf3 S T) : ℝ := ultralimit R.U fun i =>
  (T i).b ((separationQuotientUltrafilter.surjectiveAux_2 x).choose.val i) ((separationQuotientUltrafilter.surjectiveAux_2 p).choose.val i) / (S.lam i : ℝ) ^ 2
/-- 给出 a / (S.lam i : ℝ) ^ 2 的上界。 -/ private theorem lamBound_68 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [lamEq_14, lamEq_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)
variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ColumnAxioms)
include H
/-- 改写后证明 sf3 S T, LipschitzWith 1 F 等条件。 -/ theorem subfieldEq_4 : ∃ F : S.filterAux_6 → sf3 S T, LipschitzWith 1 F ∧
    (∀ y : lamSubmod_3 S, ∃ p : sm22 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : lamSubmod_3 S) (p : sm22 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk p := separationQuotientUltrafilter.lipschitzWithEq (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.hDistBound a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.distEqZeroEq, dist_self, mul_zero]⟩
/-- 以 (subfieldEq_4 H).choose 定义此量。 -/ def subfieldAux_6 : S.filterAux_6 → sf3 S T := (subfieldEq_4 H).choose
/-- 构造满足距离条件的 C。 -/ theorem filterLeC_6 (y : lamSubmod_3 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (subfieldEq_4 H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
/-- 给出 submodAux_208 的逐点定义。 -/ def submodAux_208 (y : lamSubmod_3 S) : sm22 S T := ⟨fun i => (T i).ν (y.val i), filterLeC_6 H y⟩
/-- 证明subfieldAux_6的等式。 -/
theorem subfieldEqSubmod (y : lamSubmod_3 S) : subfieldAux_6 H (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk (submodAux_208 H y) :=
  (subfieldEq_4 H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
/-- 求出 subfieldAux_6 H 0 的等价表达式。 -/ theorem subfieldEqSubmod_2 : subfieldAux_6 H 0 = separationQuotientUltrafilter.mk sm22.algMap :=
  (subfieldEq_4 H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.distEqZeroEq.symm)
/-- 逐步推得极限的等式。 -/ theorem tendstoGtLam_12 (y : lamSubmod_3 S) (q : sm22 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (lamAux_26 (separationQuotientUltrafilter.mk y) (separationQuotientUltrafilter.mk q))) := by
  set y' := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk y)).choose
  set q' := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk q)).choose
  have eyA : separationQuotientUltrafilter.mk y' = separationQuotientUltrafilter.mk y := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk y)).choose_spec
  have eq : separationQuotientUltrafilter.mk q' = separationQuotientUltrafilter.mk q := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (lamAux_26 (separationQuotientUltrafilter.mk y) (separationQuotientUltrafilter.mk q))) := by
    refine tendstoTendstoGt R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (lamBound_68 i (hi.distBd13 _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((separationQuotientUltrafilter.mk_eq_mkImpl.1 eyA).mul (separationQuotientUltrafilter.tendstoGtDist q' sm22.algMap)).add
    ((separationQuotientUltrafilter.tendstoGtLam y).mul (separationQuotientUltrafilter.mk_eq_mkImpl.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.distDistComm _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (lamBound_68 i le_rfl) (lamBound_68 i le_rfl)
/-- 给出 subfieldLam 的逐点定义。 -/
def subfieldLam : S.MetricSpaceBotGtMulActionRepData := { B := sf3 S T, ν := fun x => subfieldAux_6 H x.1, limTop := fun x => lamAux_26 x.1 }
end APF.Ultralimits.OfDistEqIsIsometricSMulTheory
end
end

section -- P.M43079
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMulTheory
open IndepH (valEqZero7)
/-- 以 Real.log ℓ / Real.log m 定义此量。 -/ def sm112 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m
/-- 证明 sm112 m ℓ 非负。 -/ theorem submodNonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ sm112 m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
/-- 证明 (0 : ℝ) < m.factorization ℓ.1。 -/ theorem factorizationStrictBound {m : ℕ} (ℓ : valEqZero7 m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)
/-- 证明 sm112 m ℓ.1 为正。 -/ theorem submodPos_2 {m : ℕ} (ℓ : valEqZero7 m) : 0 < sm112 m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))
/-- 逐步推得素因子分解的等式。 -/ theorem submodEqOne {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (valEqZero7 m) fun ℓ => sm112 m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _
/-- 用平方根定义 evalIff。 -/ def evalIff {m : ℕ} (ℓ : valEqZero7 m) : {c : ℝ // 0 < c} :=
  ⟨√(sm112 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ))⟩
variable (A : AGG)
/-- 用n定义 IntegralEqPrimesCarrier。 -/ abbrev IntegralEqPrimesCarrier (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).intE n = 0}
/-- 为类型推断提供 CAT0 实例。 -/ instance (ℓ : Nat.Primes) : CAT0 (IntegralEqPrimesCarrier A ℓ) := (A.pl ℓ).integralEqEq_5.iccI
/-- 给出 PiLpEvalIffCarrier 的逐点定义。 -/ def PiLpEvalIffCarrier (m : ℕ) : Type := PiLp 2 fun ℓ : valEqZero7 m => metDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)
/-- 为类型推断提供 MetricSpace 实例。 -/ instance (m : ℕ) : MetricSpace (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : valEqZero7 m => metDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))
/-- 为类型推断提供 CAT0 实例。 -/ instance (m : ℕ) : CAT0 (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (CAT0 (PiLp 2 fun ℓ : valEqZero7 m => metDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))
namespace PiLpEvalIffCarrier
variable {A} {m : ℕ}
/-- 用IntegralEqPrimesCarrier定义 coordA。 -/
def coordA (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : A.X ℓ.1 := (show IntegralEqPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).1
/-- 证明 (A.pl ℓ.1).intE (p.coordA ℓ) = 0。 -/ theorem integralEqEqZero_4 (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : (A.pl ℓ.1).intE (p.coordA ℓ) = 0 :=
  (show IntegralEqPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).2.2
/-- 证明左端元素属于 {n ∈ (A.pl ℓ).B | (A.pl ℓ).intE n = 0}。 -/ theorem nMemIntegralEq {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).intE n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).intE n = 0} := ⟨A.B_pl_eq_univ ℓ ▸ Set.mem_univ n, h⟩
/-- 给出 mk 的逐点定义。 -/ def mk (n : ∀ ℓ : valEqZero7 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).intE (n ℓ) = 0) : PiLpEvalIffCarrier A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, nMemIntegralEq (h ℓ)⟩ : IntegralEqPrimesCarrier A ℓ.1)
/-- 由定义直接得到 (mk n h).coordA ℓ = n ℓ。 -/ @[simp] theorem coordEq_15 (n : ∀ ℓ : valEqZero7 m, A.X ℓ.1) (h) (ℓ : valEqZero7 m) : (mk n h).coordA ℓ = n ℓ := rfl
/-- 利用外延性证明 p = q。 -/ theorem ext {p q : PiLpEvalIffCarrier A m} (h : ∀ ℓ, p.coordA ℓ = q.coordA ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)
/-- 求出 dist p q ^ 2 的等价表达式。 -/ theorem distEqSm (p q : PiLpEvalIffCarrier A m) :
    dist p q ^ 2 = ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * dist (p.coordA ℓ) (q.coordA ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le, ← mul_pow]
  rfl
/-- 求出 (CAT0.geodesicPt p q t).coordA ℓ 的等价表达式。 -/ theorem coordEq_13 (p q : PiLpEvalIffCarrier A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : valEqZero7 m) :
    (CAT0.geodesicPt p q t).coordA ℓ = CAT0.geodesicPt (p.coordA ℓ) (q.coordA ℓ) t := (congrArg Subtype.val ((CAT0.ofLpEq p q ht ℓ).trans 
    (CAT0.pEqDist (evalIff ℓ) (X := IntegralEqPrimesCarrier A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).integralEqEq_5.haveIAux _ _ ht)
/-- 以 dist p q 为上界。 -/ theorem distLeLam2 (hm : 2 ≤ m) (p q : PiLpEvalIffCarrier A m) :
    ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * dist (p.coordA ℓ) (q.coordA ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSm, ← one_mul (∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * _), ← submodEqOne hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(factorizationStrictBound ℓ).ne']
/-- 给出 valStrictBd 的逐点定义。 -/ def valStrictBd (g : sgEquiv) (p : PiLpEvalIffCarrier A m) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => g • p.coordA ℓ) fun ℓ => (A.intE3 ℓ.1 g _).1.trans (p.integralEqEqZero_4 ℓ)
/-- 利用外延性证明 valStrictBd 1 p = p。 -/ theorem nId2 (p : PiLpEvalIffCarrier A m) : valStrictBd 1 p = p := ext fun ℓ => one_smul _ (p.coordA ℓ)
/-- 求出 valStrictBd (g * h) p 的等价表达式。 -/
theorem mul18 (g h : sgEquiv) (p : PiLpEvalIffCarrier A m) : valStrictBd (g * h) p = valStrictBd g (valStrictBd h p) := ext fun ℓ => mul_smul g h (p.coordA ℓ)
/-- 为类型推断提供 MulAction 实例。 -/ instance : MulAction sgEquiv (PiLpEvalIffCarrier A m) where
  smul := valStrictBd
  one_smul := nId2
  mul_smul := mul18
/-- 由定义直接得到 (g • p).coordA ℓ = g • p.coordA ℓ。 -/
@[simp] theorem coordE2 (g : sgEquiv) (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : (g • p).coordA ℓ = g • p.coordA ℓ := rfl
/-- 改写后证明Isometry的等式。 -/ theorem isometryGt_2 (g : sgEquiv) : Isometry fun p : PiLpEvalIffCarrier A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqSm, distEqSm]
  simp only [coordE2, dist_smul]
/-- 为类型推断提供 IsIsometricSMul 实例。 -/ instance : IsIsometricSMul sgEquiv (PiLpEvalIffCarrier A m) := ⟨isometryGt_2⟩
/-- 给出 algMap 的逐点定义。 -/ def algMap : PiLpEvalIffCarrier A m := mk (fun _ => L2Pt.o) fun ℓ => (A.pl ℓ.1).intEqZero
/-- 求出 g • (algMap : PiLpEvalIffCarrier A m) 的等价表达式。 -/
theorem factorizationSubmodEq (g : sgEquiv) : g • (algMap : PiLpEvalIffCarrier A m) = algMap := ext fun ℓ => (A.intE3 ℓ.1 g L2Pt.o).2
/-- 给出 isUnitIffEval 的逐点定义。 -/ def isUnitIffEval (y : A.M.F) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => (A.pl ℓ.1).isUnitIffEval ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).intgIdL _ 0).2.1
/-- 用和式定义 b。 -/ def b (y : A.M.F) (p : PiLpEvalIffCarrier A m) : ℝ := ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * (A.pl ℓ.1).b y (p.coordA ℓ)
variable (hm : 2 ≤ m)
/-- 求出 (A.pl ℓ).b (t • y) n 的等价表达式。 -/ private theorem mulEq_823 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).natAbsEqMul t 0, L2F.natAbsEqX]
include hm in
/-- 清除分母后证明左端表达式等于 a ^ 2。 -/ private theorem submodEqPow_3 (a : ℝ) :
    ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← submodEqOne hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(factorizationStrictBound ℓ).ne']
include hm in
/-- 以 dist y y' 为上界。 -/ private theorem distBd26 (y y' : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) (isUnitIffEval y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSm, ← submodEqPow_3 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le
  exact (((A.pl ℓ.1).intgIdL _ _).1.trans (L2F.distBd2 (A.pl ℓ.1).totalRank_eq_one _ _)).trans_eq (RMA.distE _ y y')
include hm in
/-- 改写后证明左端表达式等于 RMA.radius y.negShift。 -/
private theorem distEq_145 (y : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) algMap = RMA.radius y.negShift := by
  rw [← sq_eq_sq₀ dist_nonneg (RMA.valNN _), distEqSm, ← submodEqPow_3 hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [isUnitIffEval, algMap, coordEq_15, GeoPlace.dist5, L2F.eqNeSimpEq, RMA.val3, NNReal.coe_natCast]
include hm in
/-- 给出 (b y p - b y' p) - (b y q - b y' q) 的上界。 -/ private theorem subLeDist_3 (y y' : A.M.F) (p q : PiLpEvalIffCarrier A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distLeLam2 hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (submodNonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).intgIdL y y').2.2.2.2 _ _ (p.integralEqEqZero_4 ℓ) (q.integralEqEqZero_4 ℓ))).trans
    (mul_le_mul_of_nonneg_right (L2F.distBd2 (A.pl ℓ.1).totalRank_eq_one _ _) dist_nonneg)
include hm in
/-- 给出 RMA.cPair y.negShift z.negShift 的上界。 -/
private theorem matrixBound_9 (y z : A.M.F) : RMA.cPair y.negShift z.negShift ≤ b y (isUnitIffEval z : PiLpEvalIffCarrier A m) := by
  rw [← one_mul (RMA.cPair _ _), ← submodEqOne hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorEq_2 := ((A.pl ℓ.1).matEqDist y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at hFactorEq_2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hFactorEq_2 (submodNonneg _ _)
include hm in
/-- 给出 dist p (isUnitIffEval y) ^ 2 的上界。 -/ private theorem distBound_124 (y : A.M.F) (p : PiLpEvalIffCarrier A m) :
    dist p (isUnitIffEval y) ^ 2 ≤ dist p algMap ^ 2 + RMA.radius y ^ 2 - 2 * b y p := by
  rw [distEqSm, distEqSm, ← submodEqPow_3 hm (RMA.radius y), b, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorEq_2 := ((A.pl ℓ.1).matEqDist ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.integralEqEqZero_4 ℓ)
  have isMaxIffAlgMap := pow_le_pow_left₀ (RMA.valNN _)
    (L2F.rBd2 (A.pl ℓ.1).totalRank_eq_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [mulEq_823, NNReal.coe_natCast] at hFactorEq_2
  rw [RMA.val3, NNReal.coe_natCast] at isMaxIffAlgMap
  refine (mul_le_mul_of_nonneg_left (hFactorEq_2.trans (sub_le_sub_right (add_le_add_right isMaxIffAlgMap _) _))
    (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le).trans_eq ?_
  simp only [algMap, coordEq_15]
  field_simp [(factorizationStrictBound ℓ).ne']
/-- 利用外延性证明左端表达式等于 g • isUnitIffEval y。 -/
private theorem placeEq (g : sgEquiv) (y : A.M.F) : (isUnitIffEval (g • y) : PiLpEvalIffCarrier A m) = g • isUnitIffEval y := ext fun ℓ => by
  refine Eq.trans ?_ (A.placeEq ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 L2Pt.o).1
  rw [GsGeo.sgAbsEq]
  rfl
/-- 化简后得到关于IsGeodesicallyConcave的断言。 -/ private theorem distZero (y : A.M.F) : CAT0.IsGeodesicallyConcave (b y : PiLpEvalIffCarrier A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coordEq_13 _ _ ht, mul_left_comm _ (sm112 m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).distZero y _ _ t ht) (submodNonneg _ _)
/-- 证明 b y (algMap : PiLpEvalIffCarrier A m) = 0。 -/ private theorem valueEqZero_54 (y : A.M.F) : b y (algMap : PiLpEvalIffCarrier A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).valEqZero16 y)
/-- 化简后得到 b (t • y) p = t * b y p。 -/ private theorem natAbsEqMul (t : ℝ≥0) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (t • y) p = t * b y p := by
  simp only [b, mulEq_823, Finset.mul_sum, mul_left_comm]
/-- 证明 b (g • y) (g • p) = b y p。 -/ private theorem sumCongrEq (g : sgEquiv) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeEq ℓ.1 g 0 y _).2
end PiLpEvalIffCarrier
/-- 用素因子分解定义 dAt。 -/ def dAt (m : ℕ) : MetDep A :=
  { P := PiLpEvalIffCarrier A m, o := .algMap, hOEq := PiLpEvalIffCarrier.factorizationSubmodEq, ν := PiLpEvalIffCarrier.isUnitIffEval, b := PiLpEvalIffCarrier.b }
/-- 证明 (dAt A m).ColumnAxioms。 -/ theorem dataAt_2 {m : ℕ} (hm : 2 ≤ m) : (dAt A m).ColumnAxioms where
  subgroupEquiv_5 := PiLpEvalIffCarrier.placeEq
  hDistBound := PiLpEvalIffCarrier.distBd26 hm
  hDistEq_3 := PiLpEvalIffCarrier.distEq_145 hm
  distZero := PiLpEvalIffCarrier.distZero
  valueEqZero_54 := PiLpEvalIffCarrier.valueEqZero_54 (A := A) (m := m)
  natAbsEqMul := PiLpEvalIffCarrier.natAbsEqMul
  subgroupEquiv_6 := PiLpEvalIffCarrier.sumCongrEq
  subLeDist_3 := PiLpEvalIffCarrier.subLeDist_3 hm
  matrixBound_9 := PiLpEvalIffCarrier.matrixBound_9 hm
  hDistBound_4 := PiLpEvalIffCarrier.distBound_124 hm
end APF.Ultralimits.OfDistEqIsIsometricSMulTheory
end
end

section -- P.M87716
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsLtOne
variable {R : UFTopUnif} {S : IndepH R} {T : ℕ → MetDep S.A}
/-- 证明极限的等式。 -/ private theorem tendstoGtDist (p q : sm22 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _
/-- 选取 y 使 S.InlH y.val x.1。 -/ private theorem inlCondEq_3 (x : S.X) : ∃ y : lamSubmod_3 S, S.InlH y.val x.1 ∧ x.1 = separationQuotientUltrafilter.mk y := by
  obtain ⟨adm, b, e⟩ := S.inlCondRep x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩
/-- 证明与y有关的存在性结论。 -/ private theorem existsLamSubmod (g : ProjVarsAux) (x : S.X) :
    ∃ y y' : lamSubmod_3 S, x.1 = separationQuotientUltrafilter.mk y ∧ (g • x).1 = separationQuotientUltrafilter.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨-, b, e'⟩ := (rep.valStrictBd g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩
/-- 改写后证明极限的等式。 -/ private theorem tendstoGtMatrix_18 {x z : S.filterAux_6} {y y'} (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => RMA.cPair (y i).negShift (y' i).negShift / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  have lim := (h.tendstoGtLim h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [L2F.matE23 (matE7 S.A), sub_div, div_mul_div_comm, ← sq]
variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ColumnAxioms)
include H
/-- 求出 subfieldAux_6 H (g • x).1 的等价表达式。 -/ private theorem subfieldEq_30 (g : ProjVarsAux) (x : S.X) : subfieldAux_6 H (g • x).1 = g • subfieldAux_6 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmod g x
  rw [e, e', subfieldEqSubmod, subfieldEqSubmod, subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrImpl (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.subgroupEquiv_5 _ _))
/-- 改写后证明左端表达式等于 RMA.radius x.1。 -/ private theorem distEq_140 (x : S.X) : dist (subfieldAux_6 H x.1) (subfieldAux_6 H 0) = RMA.radius x.1 := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  refine tendsto_nhds_unique ?_ rep.tendstoGtLam.2.1
  rw [e, subfieldEqSubmod, subfieldEqSubmod_2]
  exact (tendstoGtDist _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.hDistEq_3 _))
/-- 改写后证明关于IsGeodesicallyConcave的断言。 -/
private theorem distProj (x : S.filterAux_6) : CAT0.IsGeodesicallyConcave (lamAux_26 x : sf3 S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  obtain ⟨m, hm⟩ := separationQuotientUltrafilter.distBd37 p q ht
  rw [separationQuotientUltrafilter.pEqSurjectiveEq p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).const_mul _).add ((tendstoGtLam_12 H y q).const_mul _))
    (tendstoGtLam_12 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.distZero _ _ _ t ht) (sq_nonneg _)
/-- 改写后证明 lamAux_26 x (subfieldAux_6 H 0) = 0。 -/ private theorem lamEqZero (x : S.filterAux_6) : lamAux_26 x (subfieldAux_6 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [subfieldEqSubmod_2]
  refine tendsto_nhds_unique (tendstoGtLam_12 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [sm22.algMap, hi.valueEqZero_54, zero_div]
/-- 改写后证明 lamAux_26 (t • x) p = t * lamAux_26 x p。 -/
private theorem tendstoEqGe (t : ℝ≥0) (x : S.filterAux_6) (p : sf3 S T) : lamAux_26 (t • x) p = t * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [separationQuotientUltrafilter.subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ p) (((tendstoGtLam_12 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [separationQuotientUltrafilter.distTendstoNhdsUnique, hi.natAbsEqMul, mul_div_assoc]
/-- 求出 lamAux_26 (g • x).1 (g • p) 的等价表达式。 -/
private theorem lamEq_55 (g : ProjVarsAux) (x : S.X) (p : sf3 S T) : lamAux_26 (g • x).1 (g • p) = lamAux_26 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmod g x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [e, e', subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ _) ((tendstoGtLam_12 H y p).congr' (H.mono fun i hi => ?_))
  simp only [sm22.valStrictBd, hy, hi.subgroupEquiv_6]
/-- 以 dist x z * dist p q 为上界。 -/ private theorem lamLeDist (x z : S.filterAux_6) (p q : sf3 S T) :
    (lamAux_26 x p - lamAux_26 z p) - (lamAux_26 x q - lamAux_26 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨y', rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).sub (tendstoGtLam_12 H y' p)).sub
    ((tendstoGtLam_12 H y q).sub (tendstoGtLam_12 H y' q))) ((separationQuotientUltrafilter.tendstoGtDist y y').mul (tendstoGtDist p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, lamEq_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.subLeDist_3 _ _ _ _) (sq_nonneg _)
/-- 给出 RMA.cPair x.1 z.1 的上界。 -/ private theorem matrixLeLam_2 (x z : S.X) : RMA.cPair x.1 z.1 ≤ lamAux_26 x.1 (subfieldAux_6 H z.1) := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨y', coeffEqAeval, e'⟩ := inlCondEq_3 z
  refine le_of_tendsto_of_tendsto (tendstoGtMatrix_18 rep coeffEqAeval) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', subfieldEqSubmod]
    exact tendstoGtLam_12 H y (submodAux_208 H y')
  · exact div_le_div_of_nonneg_right (hi.matrixBound_9 _ _) (sq_nonneg _)
/-- 给出 dist p (subfieldAux_6 H x) ^ 2 的上界。 -/ private theorem distBound_124 (x : S.filterAux_6) (p : sf3 S T) :
    dist p (subfieldAux_6 H x) ^ 2 ≤ dist p (subfieldAux_6 H 0) ^ 2 + RMA.radius x ^ 2 - 2 * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEqSubmod, subfieldEqSubmod_2]
  refine le_of_tendsto_of_tendsto ((tendstoGtDist p _).pow 2) ((((tendstoGtDist p sm22.algMap).pow 2).add
    ((separationQuotientUltrafilter.tendstoGtLam y).pow 2)).sub ((tendstoGtLam_12 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [lamEq_14, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.hDistBound_4 _ _) (sq_nonneg _)
/-- 证明 (subfieldLam H).ColumnAxioms。 -/ theorem subfieldLam_2 : (subfieldLam H).ColumnAxioms where
  subgroupEquiv_5 := subfieldEq_30 H
  hDistBound x y := ((subfieldEq_4 H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  hDistEq_3 := distEq_140 H
  distZero x := distProj H x.1
  valueEqZero_54 x := lamEqZero H x.1
  natAbsEqMul t x := tendstoEqGe H t x.1
  subgroupEquiv_6 := lamEq_55 H
  subLeDist_3 x y := lamLeDist H x.1 y.1
  matrixBound_9 := matrixLeLam_2 H
  hDistBound_4 x := distBound_124 H x.1
end APF.Ultralimits.OfDistEqIsIsometricSMulTheory
end
end

section -- P.M07773
open Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace APF.Ultralimits.OfBoundTransIsLittleOTheory
open TransIsLtOne
variable {R : UFTopUnif} {S : IndepH R} {x x' : S.filterAux_6} {y y' : ℕ → S.A.M.F}
/-- 逐步推得 S.InlH y' x 等条件。 -/ theorem cBound_12 (h : S.InlH y x) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {ρ : ℕ → ℕ} (lab : ∀ i, BinFm.IntStep (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (opTgt : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) : S.InlH y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).mom1 - (y' i).mom1) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2F.subLeDist2 (matE7 S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (fEqFilter S opTgt))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, lamPos S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.valNonneg4 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.IntLog y' := ⟨fin, ⟨ρ, lab, hρ⟩, mean, bound⟩
  exact ⟨h.rootFilter adm opTgt, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (IndepH.IntLog.tendstoBound_3 adm).1 (height ε hε)⟩
/-- 化简后得到 x = x'。 -/ theorem xEq_115 (h : S.InlH y x) (h' : S.InlH y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendstoGtDist h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))
/-- 用线性估计证明极限的等式。 -/ theorem tendstoGtDist3 (h : S.InlH y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lam5 a, dist x x' < ε ∧ ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, lab⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [lab, range, (h.tendstoGtDist rep).eventually_lt_const close] with i hb hn hi
  have tail := L2F.distBd53 (x := y i) (R := n i) (hb.lam2 hn).exComputableCase
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith
/-- 选取 y' 使 S.InlH y' x。 -/ theorem existsLabRange (h : S.InlH y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lam5 a, dist x x' < ε ∧ ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (n i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  have lab' := fun i => lowCeilLe (lab i) (n i)
  have main := cBound_12 h (fun i => (h.1.fin i).inlLeDist (n i)) lab' hn (tendstoGtDist3 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(IndepH.IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), lamPos S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.negLeNegMonoLe (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, lab'⟩
variable (S) in
/-- 逐步推得乘方的等式。 -/ theorem lamEqFilter_4 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)
/-- 选取 y' 使 S.InlH y' x。 -/ theorem lamBound_51 (hx : x ∈ S.lamA) (h : S.InlH y x) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (S.lam i ^ 2) := by
  refine existsLabRange h (lamEqFilter_4 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendstoGtLam_2 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
/-- 选取 y' 使 S.InlH y' x。 -/ theorem cBound_9 (h : S.InlH y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.lamA, ∃ y', S.InlH y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) : ∃ y', S.InlH y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.IsFinGenerated (w i) ∧ BinFm.IntStep (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧ S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', powDvdIdeal, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, coeffEqAeval, le, lab⟩ := lamBound_51 powDvdIdeal rep
    exact ⟨w, fun i => ⟨coeffEqAeval.1.fin i, lab i⟩, ((h.tendstoGtDist coeffEqAeval).eventually_lt_const close).and
      ((IndepH.IntLog.tendstoBound_3 coeffEqAeval.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := tendstoBd2 R.U R.hU _ small
  have evalEqZero_6 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, cBound_12 h (fun i => (good _ i).1) (fun i => (good _ i).2) (lamEqFilter_4 S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) evalEqZero_6)
    fun ε hε => ?_⟩
  filter_upwards [diag, evalEqZero_6.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]
variable (S) in
/-- 证明 1 (S.filterAux_12 a) 的利普希茨条件。 -/ theorem lipschitzWithAux_6 (a : ℝ≥0) : LipschitzWith 1 (S.filterAux_12 a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.1
/-- 逐步推得 S.filterAux_12 a x = x。 -/ theorem xEq_56 {a : ℝ≥0} (h : S.InlH y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate (a * S.lam i) = y i) : S.filterAux_12 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.inlLeDist a
  refine xEq_115 rep (h.rootFilter rep.1 ?_)
  have bound := h.tendstoGtLam.2.2.add (tendstoGtLam_5 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).negShift).trans (by linarith)) (Nat.cast_nonneg _)
/-- 用线性估计证明 S.filterAux_12 a' x = x。 -/ theorem xEq_65 {a a' : ℝ≥0} (h : x ∈ S.lam5 a) (ha : a + 1 ≤ a') : S.filterAux_12 a' x = x := by
  obtain ⟨y, rep, lab⟩ := h
  refine xEq_56 rep ?_
  filter_upwards [lab, lamBound_3 S] with i hi h₁
  refine L2F.LowS.lamE2 (hi.exComputableCase.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith
end APF.Ultralimits.OfBoundTransIsLittleOTheory
end
end

section -- P.M60457
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA OfBoundTransIsLittleOTheory
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 证明与r有关的存在性结论。 -/ private theorem inlCondEq_4 (x : S.X) : {r | ∃ y, S.InlH y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.inlCondRep x, rfl⟩
/-- 证明 r 非负。 -/ private theorem inlCondEq_5 (x : S.X) : ∀ r ∈ {r | ∃ y, S.InlH y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (IntLog.tendstoBound_3 h.1).2
/-- 证明 S.D x ≤ S.ht y。 -/ theorem csInfLeInlCondLe {x : S.X} {y} (h : S.InlH y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.inlCondEq_5 x⟩ ⟨y, h, rfl⟩
/-- 选取 y 使 S.InlH y x.1。 -/ theorem inlCondEq (x : S.X) : ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlCondRep x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.inlCondEq_4 x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.csInfLeInlCondLe rep)⟩
/-- 选取 y 使 S.InlH y x.1。 -/ theorem inlCondEqSupportMonom {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) :
    ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, lab⟩ := existsLabRange rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (TransIsLtOne.addEqFilter (fun i => by positivity) ((TransIsLtOne.lamEqFilter S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', coeffEqAeval, (le.trans_eq least).antisymm (S.csInfLeInlCondLe coeffEqAeval), lab⟩
/-- 证明 S.D x 非负。 -/ theorem valNonneg4 (x : S.X) : 0 ≤ S.D x := le_csInf (S.inlCondEq_4 x) (S.inlCondEq_5 x)
/-- 逐步推得 S.D (t • x) ≤ t * S.D x。 -/ private theorem mulBoundAux_193 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.smul t
  exact (S.csInfLeInlCondLe (x := t • x) coeffEqAeval).trans (least ▸ le)
/-- 改写后证明 S.D (t • x) = t * S.D x。 -/ theorem natAbsEqMul2 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.mulBoundAux_193 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.valNonneg4 _
  · have back := S.mulBoundAux_193 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
/-- 逐步推得 S.D (g • x) ≤ S.D x。 -/ private theorem repLeastLe_2 (g : ProjVarsAux) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  exact (S.csInfLeInlCondLe (x := g • x) (rep.valStrictBd g).1).trans_eq ((rep.valStrictBd g).2.trans least)
/-- 化简后得到 S.D (g • x) = S.D x。 -/ theorem antisymmInvSmulSmulEq (g : ProjVarsAux) (x : S.X) : S.D (g • x) = S.D x :=
  (S.repLeastLe_2 g x).antisymm (by simpa only [inv_smul_smul] using S.repLeastLe_2 g⁻¹ (g • x))
/-- 给出 S.D (APF.Ultralimits.MetricCone.box x z) 的上界。 -/ theorem addBound_47 (x z : S.X) : S.D (APF.Ultralimits.MetricCone.box x z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, hLeast_10⟩ := S.inlCondEq z
  exact (S.csInfLeInlCondLe (x := (APF.Ultralimits.MetricCone.box x z)) (rep.box coeffEqAeval).1).trans (least ▸ hLeast_10 ▸ (rep.box coeffEqAeval).2)
/-- 逐步推得 LowerSemicontinuous S.D。 -/ theorem lowerSemicontinuousAux : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlCondRep x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.inlCondEq z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.csInfLeInlCondLe rep).trans le
/-- 逐步推得 S.D (S.inlLeDist a x) ≤ S.D x。 -/ theorem repLeastLe (a : ℝ≥0) (x : S.X) : S.D (S.inlLeDist a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.inlLeDist a
  exact (S.csInfLeInlCondLe (x := S.inlLeDist a x) coeffEqAeval).trans (le.trans_eq least)
/-- 给出 idealEqLog (S.inlLeDist a x) 的上界。 -/ theorem shortLipschitzWithLe (a : ℝ≥0) (x : S.X) : idealEqLog (S.inlLeDist a x) ≤ idealEqLog x := by
  have short := (lipschitzWithAux_6 S a).dist_le_mul x.1 0
  rwa [xEq_56 repEqZero_2 (.of_forall fun _ => TransIsLtOne.existsFilter_2 _), NNReal.coe_one, one_mul] at short
/-- 用线性估计证明 (fun a => S.inlLeDist a x) atTop (𝓝 x) 的沿滤子的收敛性。 -/ theorem tendstoGtAtTop_11 (x : S.X) : Tendsto (fun a => S.inlLeDist a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitzWithAux_6 S a').dist_le_mul x.1 x'
  rw [xEq_65 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.filterAux_12 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.filterAux_12 a' x.1) x.1 x']
/-- 证明 Dense (⋃ a, S.isBddGtFm a)。 -/ theorem denseAux_11 : Dense (⋃ a, S.isBddGtFm a) := fun x =>
  mem_closure_of_tendsto (S.tendstoGtAtTop_11 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.filterMemLam a x.1 x.2⟩)
end IndepH
end APF.Ultralimits
end
end

section -- P.M00617
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace T2SpaceCeilNatCastTheory
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ ρ' : ℕ}
/-- 用线性估计证明 BinFm.IntStep y ρ'。 -/ theorem topLeIffAnti (h : BinFm.IntStep y ρ) (hρ : ρ ≤ ρ') : BinFm.IntStep y ρ' := by
  have hLamBd4 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg hLamBd4)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith
/-- 改写后证明 BinFm.IntStep (A.actFil g y) ρ。 -/
theorem mapTopBot {A : GsGeo K} {y : A.M.F} (h : BinFm.IntStep y ρ) (g : sgEquiv) : BinFm.IntStep (A.actFil g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.stepEqAct, A.stepEqAct, ← h.1 a]
  · rw [A.stepEqAct, h.2.1]; exact map_top _
  · rw [A.stepEqAct, h.2.2]; exact map_bot _
/-- 证明 A.SmSmH2 lam c' y。 -/ theorem lamAux_33 {A : AGG} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.SmSmH2 lam c y) (hc : c ≤ c') :
    A.SmSmH2 lam c' y := fun i => ⟨(h i).1, topLeIffAnti (h i).2 (Nat.mul_le_mul_right _ hc)⟩
/-- 证明A.SmSmH2的等式。 -/ theorem lamGt_11 {A : AGG} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.SmSmH2 lam c y) (g : ProjVarsAux) :
    A.SmSmH2 lam c fun i => A.toGsGeo.actFil (g i) (y i) := fun i => ⟨(h i).1.valStrictBd _, mapTopBot (h i).2 _⟩
end T2SpaceCeilNatCastTheory
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 证明极限的等式。 -/ theorem tendstoGtLam_3 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
/-- 证明 (1 : ℝ) ≤ S.lam i。 -/ theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendstoGtLam_3.eventually_ge_atTop 1
/-- 用线性估计证明乘方的比较关系。 -/ theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le hJA (show (1 / 10 : ℝ) ≤ 1 by norm_num)
variable {S}
/-- 选取 y' 使 S.InlH y' x。 -/ theorem InlH.lamEq_17 {x : S.filterAux_6} {y : ℕ → S.A.M.F} (h : S.InlH y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.InlH y' x ∧ (∀ i, BinFm.IntStep (y' i) (ρ i)) ∧ S.A.SmSmH2 S.lam c y' ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have facBd : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.lamLePow_3, S.lamBound_3] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, lab, e⟩ := supportMonomEq y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) facBd h.1.mean h.1.height
  refine ⟨y', h.rootFilter adm (tendsto_const_nhds.congr' ?_), lab, fun i => ⟨adm.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]
/-- 选取 y 使 S.InlH y x.1。 -/ theorem lamEq_37 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) :
    ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x ∧ S.A.SmSmH2 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, lab⟩ := S.inlCondEqSupportMonom hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
/-- 借助整数运算证明与c有关的存在性结论。 -/ theorem lamEq_18 {x z : S.X} (hx : x ∈ ⋃ a, S.isBddGtFm a) (hz : z ∈ ⋃ a, S.isBddGtFm a) :
    ∃ c y y', 1 ≤ c ∧ S.InlH y x.1 ∧ S.InlH y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧ S.A.SmSmH2 S.lam c y ∧ S.A.SmSmH2 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := lamEq_37 hx
  obtain ⟨y', h', hD', sl'⟩ := lamEq_37 hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', T2SpaceCeilNatCastTheory.lamAux_33 sl (by omega),
    T2SpaceCeilNatCastTheory.lamAux_33 sl' (by omega)⟩
/-- 改写后证明 x ∈ ⋃ a, S.isBddGtFm a。 -/ theorem xMembership_15 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.InlH y x.1) (sl : S.A.SmSmH2 S.lam c y) :
    x ∈ ⋃ a, S.isBddGtFm a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]
/-- 证明 f x = g x。 -/ theorem continuousExtOnEq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → f x = g x) (x : S.X) : f x = g x := by
  refine congrFun (Continuous.ext_on S.denseAux_11 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 hx hx
  exact h x c y hy sl
/-- 证明 f (x, z) = g (x, z)。 -/ theorem continuousExtOnEq_2 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.InlH y x.1 → S.InlH y' z.1 → S.A.SmSmH2 S.lam c y →
      S.A.SmSmH2 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.denseAux_11.prod S.denseAux_11) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := lamEq_18 hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'
/-- 改写后证明 Isometry fun x : S.X => g • x。 -/ theorem isometryGt (g : ProjVarsAux) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, MetricCone.matA (g • x) (g • z) = MetricCone.matA x z := fun x z => S.matrixEq_389 g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.distEqSm, MetricCone.distEqSm, e, e, e]
/-- 化简后得到 v.ν 的连续性。 -/
theorem MetricSpaceBotGtMulActionRepData.ColumnAxioms.continuousAux_27 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.hDistBound x y).continuous
end IndepH
end APF.Ultralimits
end
end

section -- P.M22940
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 将 matA组织成一组数据。 -/ structure MetricSpaceMatrixSlData {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] (ι : X → Y) : Prop where
  matA : ∀ x z, RMA.cPair (ι x) (ι z) = matA x z
namespace MetricSpaceMatrixSlData
variable {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] [CAT0 Y] {ι : X → Y} (h : MetricSpaceMatrixSlData ι)
include h
omit [CAT0 Y] in
/-- 改写后证明 RMA.radius (ι x) ^ 2 = MetricCone.matA x x。 -/ theorem powEqRk (x : X) : RMA.radius (ι x) ^ 2 = MetricCone.matA x x := by rw [← matEqPow, h.matA]
omit [CAT0 Y] in
/-- 改写后证明 RMA.radius (ι x) = idealEqLog x。 -/ theorem idealEqLog (x : X) : RMA.radius (ι x) = idealEqLog x := by
  rw [← sq_eq_sq₀ (valNN _) dist_nonneg, h.powEqRk, MetricCone.powEqRk]
omit [CAT0 Y] in
/-- 改写后证明 dist (ι x) (ι z) = dist x z。 -/ theorem distEq_32 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, h.powEqRk, h.powEqRk, h.matA, MetricCone.distEqSm]
omit [CAT0 Y] in
/-- 改写后证明 ι 0 = 0。 -/ theorem aevalIff : ι 0 = 0 := iffEqZeroDist.1 (by rw [h.idealEqLog, Ultralimits.idealEqLog, dist_self])
/-- 改写后证明 ι (t • x) = t • ι x。 -/ theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, intIoi, val3, mul_pow, matE2, h.powEqRk, h.powEqRk, h.matA, MetricCone.matrixEq_90, MetricCone.mat9]
  ring
/-- 求出 ι (APF.Ultralimits.MetricCone.box x z) 的等价表达式。 -/ theorem box (x z : X) : ι (APF.Ultralimits.MetricCone.box x z) = (APF.RMA.box (ι x) (ι z)) := by
  have e : RMA.radius (APF.RMA.box (ι x) (ι z)) ^ 2 = MetricCone.matA (APF.Ultralimits.MetricCone.box x z) (APF.Ultralimits.MetricCone.box x z) := by
    rw [powEqMat, h.powEqRk, h.powEqRk, h.matA, MetricCone.hMatrixEq]
  refine wId ((sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [e, h.powEqRk])) ?_
  rw [e, h.matA, h.matA, MetricCone.hMatrixEq, MetricCone.matE (APF.Ultralimits.MetricCone.box x z), MetricCone.matE (APF.Ultralimits.MetricCone.box x z)]
  linarith [MetricCone.hMatrixBound_8 x x z, MetricCone.hMatrixBound_8 z x z, MetricCone.matE x z]
end MetricSpaceMatrixSlData
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)
/-- 化简后得到 dist (P.cls y) (P.cls y') = dist x z。 -/ theorem distEq_111 {x z : S.filterAux_6} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.InlH y x) (h' : S.InlH y' z)
    (sl : S.A.SmSmH2 S.lam c y) (sl' : S.A.SmSmH2 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendstoGtDist_4 (max c c') y y' 1 (T2SpaceCeilNatCastTheory.lamAux_33 sl (le_max_left _ _))
    (T2SpaceCeilNatCastTheory.lamAux_33 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendstoGtDist h')
set_option maxHeartbeats 1200000 in
/-- 改写后证明 L2F P.𝔏, MetricSpaceMatrixSlData ι 等条件。 -/ theorem mvPolyEqAeval_6 : ∃ ι : S.X → L2F P.𝔏, MetricSpaceMatrixSlData ι ∧ (∀ x, (ι x).negShift = ι x) ∧
    ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.isBddGtFm a), ∃ y c, S.InlH y x.1.1 ∧ S.A.SmSmH2 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have evalBd : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (distEq_111 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.denseAux_11.lipschitzWith_extend evalBd).continuous
  have val : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → S.denseAux_11.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := xMembership_15 h sl'
    rw [S.denseAux_11.extend_eq evalBd.continuous ⟨x, mem⟩, ← dist_eq_zero, distEq_111 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine continuousExtOnEq_2 (f := fun p => RMA.cPair (S.denseAux_11.extend _ p.1) (S.denseAux_11.extend _ p.2))
      (g := fun p => matA p.1 p.2) (contGtMat.comp (cont.prodMap cont)) MetricCone.contGtMat
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendstoGtMatrix_4 c y y' sl sl') (h.tendstoGtLim h')
  · have mean : Continuous (L2F.mom1 : L2F P.𝔏 → ℝ) := (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, L2F.distE12 P.v.totalRank_eq_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.denseAux_11.extend (fun x => P.cls (r x)) x).mom1 = 0 := by
      refine continuousExtOnEq (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendstoGtLam_10 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [L2F.negShift, zero, neg_zero, L2F.natAbsEqX]
end IndepH
end APF.Ultralimits
end
end

section -- P.M97878
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 逐步推得 v.isUnitIffEval 的连续性。 -/ theorem continuousAux_52 : Continuous v.isUnitIffEval :=
  (LipschitzWith.mk_one fun y y' => (v.intgIdL y y').1.trans (L2F.distBd2 v.totalRank_eq_one y y')).continuous
/-- 给出 |v.b y n - v.b y' n| 的上界。 -/ theorem subLeDist_10 (y y' : L2F 𝔏) {n} (hn : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o hn v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBd2 v.totalRank_eq_one y y') dist_nonneg)
/-- 证明 Continuous fun y => v.b y n。 -/ theorem continuousGt_16 {n} (hn : v.intE n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n L2Pt.o) fun y y' =>
    (v.subLeDist_10 y y' hn).trans_eq (mul_comm _ _)).continuous
end GeoPlace
namespace Ultralimits.IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)
/-- 以 {n ∈ P.v.B | P.v.intE n = 0} 定义此量。 -/ abbrev IntegralEqPrimesCarrier : Type := {n ∈ P.v.B | P.v.intE n = 0}
/-- 逐步推得左端元素属于 {n ∈ P.v.B | P.v.intE n = 0}。 -/
theorem integralEqMembership (g : ProjVarsAux) (n : IntegralEqPrimesCarrier P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.intE n = 0} :=
  ⟨P.subsemiringDepMemOfEqOfMemMem g _ n.2.1, (P.hIntegralEqEq g _).trans n.2.2⟩
/-- 为类型推断提供 MulAction 实例。 -/ instance : MulAction ProjVarsAux (IntegralEqPrimesCarrier P) where
  smul g n := ⟨P.mv g n.1, integralEqMembership P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)
/-- 为类型推断提供 IsIsometricSMul 实例。 -/ instance : IsIsometricSMul ProjVarsAux (IntegralEqPrimesCarrier P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩
/-- 给出 haveIAux_3 的逐点定义。 -/ def haveIAux_3 (ι : S.X → L2F P.𝔏) : S.MetricSpaceBotGtMulActionRepData :=
  haveI := P.v.integralEqEq_5.iccI
  { B := IntegralEqPrimesCarrier P
    ν := fun x => ⟨P.v.isUnitIffEval (ι x), P.v.intMem _, (P.v.intgIdL (ι x) (ι x)).2.1⟩
    limTop := fun x n => P.v.b (ι x) n.1 }
variable {P} {ι : S.X → L2F P.𝔏} (h : MetricSpaceMatrixSlData ι) (isMaxIffAlgMap : ∀ x, (ι x).negShift = ι x)
  (val : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y)
include h isMaxIffAlgMap val in
/-- 利用外延性证明 (haveIAux_3 P ι).ColumnAxioms。 -/ theorem haveIAux_5 : (haveIAux_3 P ι).ColumnAxioms := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.distEq_32).continuous
  have base : ((haveIAux_3 P ι).ν 0).1 = L2Pt.o := by
    change P.v.isUnitIffEval (ι 0) = L2Pt.o
    rw [h.aevalIff, P.v.intEq]
  have hProjectiveVarietiesInl : ∀ (g : ProjVarsAux) (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toGsGeo.actFil (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.valStrictBd g).1 (T2SpaceCeilNatCastTheory.lamGt_11 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuousExtOnEq (f := fun x => P.v.isUnitIffEval (ι (g • x))) (g := fun x => P.mv g (P.v.isUnitIffEval (ι x)))
      (P.v.continuousAux_52.comp (cont.comp (isometryGt g).continuous))
      ((P.mv g).continuous.comp (P.v.continuousAux_52.comp cont)) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.artinLSeriesEq c y g sl]
  · exact (P.v.intgIdL (ι x) (ι y)).1.trans_eq (by rw [isMaxIffAlgMap, isMaxIffAlgMap, h.distEq_32])
  · change dist (P.v.isUnitIffEval (ι x)) ((haveIAux_3 P ι).ν 0).1 = _
    rw [base, P.v.dist5, isMaxIffAlgMap, h.idealEqLog]
  · have := P.v.distZero (ι x) p.1 q.1 t ht
    rwa [← P.v.integralEqEq_5.haveIAux p q ht] at this
  · change P.v.b (ι x) ((haveIAux_3 P ι).ν 0).1 = 0
    rw [base, P.v.valEqZero16]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.natAbsEqMul t 0, L2F.natAbsEqX]
  · refine continuousExtOnEq (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuousGt_16 (g • p).2.2).comp (cont.comp (isometryGt g).continuous))
      ((P.v.continuousGt_16 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.sumCongrEq c y g _ sl]
  · have := (P.v.intgIdL (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [isMaxIffAlgMap, isMaxIffAlgMap, h.distEq_32] at this
    exact (le_abs_self _).trans this
  · have := (P.v.matEqDist (ι x) (ι z)).1
    rwa [isMaxIffAlgMap, isMaxIffAlgMap, h.matA] at this
  · have := (P.v.matEqDist (ι x) (ι x)).2 p.1 p.2.2
    rwa [isMaxIffAlgMap, h.idealEqLog, ← base] at this
include h val in
/-- 分情况证明关于u的断言。 -/ theorem haveIAux_4 : LogBoundInlCondFilterRepData u (haveIAux_3 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, lab, sl, e⟩ := hy.lamEq_17 (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', lab', sl', e'⟩ := hy'.lamEq_17 (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.naturalAux_18 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, lab i, lab' i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.isUnitIffEval (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.lamEq_17 (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.lamEq_17 (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (APF.Ultralimits.MetricCone.box x z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.lamAux_30 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Ultralimits.IndepH
end APF
end
end

section -- P.M68204
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 选取 c 使 (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i)。 -/ private theorem filterLeLog_2 {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.logLeRk2 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.logLeRk2 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lamLePow_3, (UFTopUnif.FilterExp2.filterGtLog h.2.1).1.eventually_const_lt (half_lt_self pos),
    UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi diffExp hJA
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ hJA] at diffExp
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [valSr.u] at diffExp
  linarith
/-- 选取 v 使 v.ColumnAxioms。 -/
theorem existsValSubringInf (u : ℕ → ℕ) : ∃ v : S.MetricSpaceBotGtMulActionRepData, (valSr.inf u).SrLam R → v.ColumnAxioms ∧ LogBoundInlCondFilterRepData u v := by
  by_cases h : (valSr.inf u).SrLam R
  · obtain ⟨P⟩ := S.d.lamAux_34 R.U R.hU u S.lam (S.tendstoGtLam_2.mono_left R.hU) (S.filterLeLog_2 h)
    obtain ⟨ι, hι, isMaxIffAlgMap, val⟩ := mvPolyEqAeval_6 P
    exact ⟨haveIAux_3 P ι, fun _ => ⟨haveIAux_5 hι isMaxIffAlgMap val, haveIAux_4 hι val⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end

section -- P.M56830
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 用素数定义 TorH。 -/ abbrev TorH := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
/-- 记录与距离有关的约束。 -/ def SuccH (w w' : S.TorH) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.TorH}
/-- 证明极限的等式。 -/
private theorem tendstoGtLam_33 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.filterPrimes atTop := (TransIsLtOne.tendstoGtLam_2 S).comp R.tendstoFilterPrimes
/-- 证明c的等式。 -/ private theorem filterPrimesEq_3 (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendstoGtLam_33))
/-- 逐步推得 S.SuccH w w'。 -/ private theorem tendstoGtDist_6 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.SuccH w w' := IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
/-- 改写后证明极限的等式。 -/ private theorem tendstoGtLam_25 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterPrimes (𝓝 c)) : Tendsto (fun p => b p / S.lam p.1) R.filterPrimes (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)
/-- 证明 S.SuccH w' w。 -/ theorem SuccH.symm (h : S.SuccH w w') : S.SuccH w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
/-- 证明 S.SuccH w w''。 -/ theorem SuccH.trans (h : S.SuccH w w') (h' : S.SuccH w' w'') : S.SuccH w w'' :=
  tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
/-- 证明 S.SuccH w w'。 -/ theorem isLittleOZeroMono (h : ∀ᶠ p in R.filterPrimes, w p = w' p) : S.SuccH w w' :=
  tendstoGtDist_6 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
/-- 证明S.KillingSm的等式。 -/ theorem resGt {y} (h : S.InlH y x.1) : S.KillingSm x fun p => S.A.reduceFil p.2 (y p.1) :=
  ⟨y, h, isLittleOZeroMono (.of_forall fun _ => rfl)⟩
/-- 逐步推得S.SuccH的等式。 -/ private theorem KillingSm.resGt_4 {y} (h : S.KillingSm x w) (hy : S.InlH y x.1) : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := TransIsLtOne.fEqFilter S (dist_self x.1 ▸ InlH.tendstoGtDist hy hy')
  refine SuccH.trans (tendstoGtDist_6 (close.comp_tendsto R.tendstoFilterPrimes) (.of_forall fun p => ?_)) e
  simpa using (AGG.distBd3 p.2).dist_le_mul (y p.1) (y' p.1)
/-- 逐步推得 S.SuccH w w'。 -/ theorem KillingSm.opTgt (h : S.KillingSm x w) (h' : S.KillingSm x w') : S.SuccH w w' :=
  (h.resGt_4 (S.inlCondRep x)).symm.trans (h'.resGt_4 (S.inlCondRep x))
/-- 逐步推得 S.KillingSm x w'。 -/ theorem KillingSm.congr (h : S.KillingSm x w) (e : S.SuccH w w') : S.KillingSm x w' :=
  h.imp fun _ hy => ⟨hy.1, SuccH.trans hy.2 e⟩
/-- 逐步推得对数的比较关系。 -/ private theorem rangeLeDet {y y' : S.A.M.F} {ρ : ℕ} (xEqZero : S.A.IsFinGenerated y) (closeA : S.A.IsFinGenerated y') (hy : BinFm.IntStep y ρ)
    (hy' : BinFm.IntStep y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.scalarIm P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have cellA := suppMonomialIff.2 hy
  have hHyEq_7 := suppMonomialIff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one xEqZero closeA cellA hHyEq_7
  have part := (S.d.summGtLog2 one_pos xEqZero closeA cellA hHyEq_7).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [ArakDeg.primesLog, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.valNonneg4 (xEqZero.box closeA)]
/-- 清除分母后证明距离的比较关系。 -/ theorem scalarColumnImageLeDist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterPrimes, S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFil p.2 (APF.RMA.box (y p.1) (y' p.1))) (APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1))) ≤ 1 := by
  have top := R.hJA.mono_left R.hU
  have small := R.powBoundAux_58 (fun i P => S.A.scalarIm P (y i) (y' i))
    (.of_forall fun i P => AGG.scalarNonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨xEqZero, closeA, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 := (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := rangeLeDet xEqZero closeA hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendstoFilterPrimes.eventually h, R.tendstoFilterPrimes.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ facBd
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact AGG.scalarNonneg _ _ _
    _ = 1 := by field_simp
/-- 逐步推得 f i ≤ R.J i。 -/ private theorem filterAux_37 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hJA.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi facBd one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right facBd pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
/-- 利用单调性证明 S.d.D (y i) ≤ R.J i ^ 3。 -/ private theorem IntLog.exceptionalLeHt {y} (h : S.IntLog y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, filterAux_37 (TransIsLtOne.lamEqFilter S), filterAux_37 ((TransIsLtOne.lamEqFilter S).const_mul_left C),
    TransIsLtOne.oneBound_6 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
/-- 借助整数运算证明与乘方有关的存在性结论。 -/ private theorem IntLog.filterLePow {y y'} (h : S.IntLog y) (h' : S.IntLog y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [filterAux_37 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), h.exceptionalLeHt, h'.exceptionalLeHt] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega, by exact_mod_cast hi, hD, hD'⟩
/-- 逐步推得S.KillingSm的等式。 -/
theorem KillingSm.box (h : S.KillingSm x w) (h' : S.KillingSm z w') : S.KillingSm (APF.Ultralimits.MetricCone.box x z) fun p => (APF.RMA.box (w p) (w' p)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow hy.1 hy'.1
  refine ⟨_, (InlH.box hy hy').1, tendstoGtDist_6 ((filterPrimesEq_3 1).add (e.add e')) ?_⟩
  exact (scalarColumnImageLeDist hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (distBd _ _ _ _))
/-- 逐步推得 S.KillingSm (t • x) fun p => t • w p。 -/ theorem KillingSm.smul (h : S.KillingSm x w) (t : ℝ≥0) : S.KillingSm (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := InlH.smul hy t
  refine ⟨y', hy', tendstoGtDist_6 ((filterPrimesEq_3 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (AGG.distBd3 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, AGG.resE] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (RMA.distE t _ _).le)
/-- 改写后证明 S.KillingSm (g • x) fun p => g p.1 • w p。 -/
theorem KillingSm.valStrictBd (h : S.KillingSm x w) (g : ProjVarsAux) : S.KillingSm (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (InlH.valStrictBd hy g).1, e.congr_left fun p => ?_⟩
  rw [GsGeo.arLeftMat, AGG.res5]
  exact (((S.A.res p.2).isoAux2 (g p.1)).dist_eq _ _).symm
/-- 逐步推得 S.KillingSm 0 fun _ => 0。 -/ theorem polynomialEqEqZero : S.KillingSm 0 fun _ => 0 :=
  (resGt (x := 0) repEqZero_2).congr (isLittleOZeroMono (.of_forall fun p =>
    iffEqZeroDist.1 ((AGG.res3 p.2 0).trans valEqZero8)))
/-- 清除分母后证明极限的等式。 -/ private theorem InlH.tendstoGtMatrix_30 {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) : Tendsto (fun p =>
    RMA.cPair (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matA x z)) := by
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow h.1 h'.1
  have low := (InlH.tendstoGtLim h h').comp R.tendstoFilterPrimes
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendstoGtLam_33 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (AGG.matBd4 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [scalarColumnImageLeDist hρ, R.tendstoFilterPrimes.eventually hρ, R.tendstoFilterPrimes.eventually (TransIsLtOne.oneBound_6 R)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ one
  have gp := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).2
  have small : ρ p.1 * S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) := mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (AGG.scalarNonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
/-- 改写后证明极限的等式。 -/ private theorem InlH.tendstoGtRes_3 {y} (h : S.InlH y x.1) :
    Tendsto (fun p => RMA.radius (S.A.reduceFil p.2 (y p.1)) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  ((InlH.tendstoGtLam h).1.comp R.tendstoFilterPrimes).congr fun p => by rw [AGG.res3]; rfl
/-- 改写后证明极限的等式。 -/ private theorem InlH.tendstoGtDist_14 {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) : Tendsto (fun p =>
    dist (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  have sq := (((h.tendstoGtRes_3.pow 2).add (h'.tendstoGtRes_3.pow 2)).sub
    ((h.tendstoGtMatrix_30 h').const_mul 2)).sqrt
  rw [MetricCone.powEqRk, MetricCone.powEqRk, ← MetricCone.distEqSm, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), intIoi]
  congr 1
  ring
/-- 证明极限的等式。 -/ theorem KillingSm.tendstoGtDist (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendstoGtLam_25 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (InlH.tendstoGtDist_14 hy hy')
/-- 证明极限的等式。 -/ theorem KillingSm.tendstoGtLam (h : S.KillingSm x w) : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  h.tendstoGtDist polynomialEqEqZero
/-- 改写后证明极限的等式。 -/ theorem KillingSm.tendstoGtLim (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => RMA.cPair (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matA x z)) := by
  rw [MetricCone.lowE]
  refine ((((h.tendstoGtLam.pow 2).add (h'.tendstoGtLam.pow 2)).sub ((h.tendstoGtDist h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [RMA.cPair]
  ring
/-- 化简后得到 x = z。 -/ theorem KillingSm.isomorphicA (h : S.KillingSm x w) (h' : S.KillingSm z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendstoGtDist h') (by simp))
end IndepH
end APF.Ultralimits
end
end

section -- P.M51086
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
open TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {k : ℕ}
/-- 将 exIsFac、adm 等组织成一组数据。 -/ structure OneMod (E : ℕ → AGG.SuppDeg S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  exIsFac : ∀ i v, (E i).exIsFac v = exMvIdeal (N v)
  adm : ∀ v, S.IntLog fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).sumR : ℝ) ≤ c * S.lam i
  diteEqLeftConstEq : ∀ i, (E i).H = H
/-- 给出 ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) 的上界。 -/ theorem lamBd12 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamBound_3 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]
/-- 求出 (fun i => (S.lam i : ℝ)) 的等价表达式。 -/ theorem lamEqFilter_3 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hJA (by norm_num)).trans (le_abs_self _))
/-- 逐步推得乘方的等式。 -/ theorem lamEqFilter_2 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hJA (by norm_num)
  have expE := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UFTopUnif.tendstoFilter (R := R))
  exact ((lamEqFilter_3 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (expE.congr_left fun i => by simp only [Function.comp]; ring)
/-- 求出 (fun i => ht (s₁ i, s₂ i)) 的等价表达式。 -/ theorem filterEq_36 {s₁ s₂ : unifOnA} (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, oneBound_6 R] with i h₁ h₂ hJA
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ → (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))
variable {S} {E : ℕ → AGG.SuppDeg S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : unifOnA}
namespace OneMod
/-- 改写后证明i的等式。 -/ theorem filterEq_22 (h : OneMod S E N H c) :
    (fun i => ((E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])
/-- 逐步推得对数的等式。 -/ theorem logEqFilter (h : OneMod S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).sumR ^ 2 * Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.filterEq_22.trans (lamEqFilter_3 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).sumR) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).sumR)
    rw [h.diteEqLeftConstEq, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.filterEq_22.pow 2).const_mul_left C).mul log)
/-- 证明 (E i).saMvP (atTopElim (s₁ i, s₂ i))。 -/ theorem exMvPEval (h : OneMod S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).saMvP (atTopElim (s₁ i, s₂ i)) := ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (mul160 _ (h.exIsFac i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩
/-- 选取 x 使 S.InlH y x.1。 -/ theorem filterE2 (h : OneMod S E N H c) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) : ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (E i).sumR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).saMvP (atTopElim (s₁ i, s₂ i)) := hs.mono fun i hi => h.exMvPEval hi.1 hi.2.2
  have fin := fun i => AGG.imSubset (E i).toData (E i).fin (atTopElim (s₁ i, s₂ i))
  have mean : (fun i => ((E i).rHBd (atTopElim (s₁ i, s₂ i))).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).stepVarEq hi, (E i).sum3 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).rHBd (atTopElim (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.logEqFilter S.c₀).add ((h.filterEq_22.pow 2).mul (filterEq_36 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.valNonneg4 (fin i))]
    exact ((S.hA.clsA (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, lab, statement_eq_proof_type⟩ := IndepH.supportMonomEq _ (fun i => (E i).sumR)
    (off.mono fun i hi => ⟨fin i, (E i).stepVarEq hi ▸ (E i).oneInfty hi.1⟩)
    (h.filterEq_22.trans (lamEqFilter S)) mean height
  obtain ⟨x, rep⟩ := adm.idealBd2
    ⟨c, h.range.mono fun i hi => ((lab i).exComputableCase.filterLeB (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.lam5 c := ⟨y, rep, h.range.mono fun i hi => (lab i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, IndepH.lam5.powDvdIdeal bdd⟩, y, rep, statement_eq_proof_type.mono fun i hi => ⟨hi, lab i⟩⟩
end OneMod
/-- 用模整数环定义 val5。 -/ abbrev val5 (s₁ s₂ : unifOnA) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)
/-- 给出 powLeDist 的逐点定义。 -/ abbrev powLeDist (N : Fin k → ℤ) (u : Fin k → S.TorH) (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => oneCl (N v : ZMod p.2)) (fun v => u v p) (oneCl (val5 s₁ s₂ p))
/-- 证明 (u p.1 : ZMod p.2) 非零。 -/ theorem zNeZero3 {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, (u p.1 : ZMod p.2) ≠ 0 := (R.filterPrimes_2 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
/-- 用反证法证明模整数环的等式。 -/ theorem injectiveGtZMod_2 (R : UFTopUnif) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterPrimes, Function.Injective fun v => (N v : ZMod p.2) := by
  have mat15 : ∀ v w, ∀ᶠ p in R.filterPrimes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (zNeZero3 (UFTopUnif.cGt _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (mat15 v)] with p hp v w e
  by_contra hNeA
  exact hp v w hNeA (by rw [Int.cast_sub, sub_eq_zero]; exact e)
/-- 逐步推得S.KillingSm的等式。 -/ theorem OneMod.polyE (h : OneMod S E N H c) (hN : Function.Injective N) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.InlH y x.1)
    (statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i))) :
    S.KillingSm x (powLeDist N (fun v p => S.A.reduceFil p.2 ((E p.1).z v)) s₁ s₂) := by
  choose evalA2 nonneg sum completionE using fun i => S.hA.goodReduction (E i)
  have total := ((h.filterEq_22.const_mul_left 2).mul (h.logEqFilter S.c₀)).trans_isLittleO (lamEqFilter_2 S)
  have small := R.powBoundAux_58 evalA2 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.filterPrimes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (zNeZero3 (h₁.add ((UFTopUnif.cGt (N v)).mul h₂).exAlgClos)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).sumR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 := (h.filterEq_22.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoGtLam_2 S) |>.congr_left fun i => pow_one _)
  refine (IndepH.resGt rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendstoFilterPrimes)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, injectiveGtZMod_2 R hN, zNeZero3 h₂ (hs.mono fun _ hi => hi.1),
    R.tendstoFilterPrimes.eventually statement_eq_proof_type, R.tendstoFilterPrimes.eventually (oneBound_6 R)] with p small off inj unit statement_eq_proof_type hJA
  have opTgt := distRes (E p.1) (h.exIsFac p.1) p.2 (fun E' red => (completionE p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : evalA2 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hJA))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_eq_proof_type]
  exact opTgt.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))
end APF.Ultralimits.PrimesMass
end
end

section -- P.M87443
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} {S : IndepH R} {k : ℕ} {x z : S.X} {u h w : S.TorH} {δ μ : ℕ × Nat.Primes → ℝ} {tendstoGtCoeff m : ℝ}
/-- 清除分母后证明极限的比较关系。 -/ private theorem powLeMatrix_23 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w)
    (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterPrimes, k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * idealEqLog z ^ 2 - (m + ε) - k * tendstoGtCoeff * idealEqLog z ≤ matA x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * (m + ε) / k) := by
  have powNeZero : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 ∧
      k * RMA.radius (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * RMA.radius (w p) ≤ RMA.cPair (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [opTgt, norm, c2, R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)] with p opTgt norm c2 one
    exact ⟨by linarith, powLeMat10 hk norm rfl (by rwa [← sub_sub]) opTgt⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendstoGtLam.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendstoGtLam)) (hx.tendstoGtLim hz) (powNeZero.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendstoGtDist hz) bound (powNeZero.mono fun p ⟨pos, _, completionE⟩ => ?_)
    refine (div_le_div_of_nonneg_right completionE pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k = 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]
/-- 用线性估计证明极限的比较关系。 -/ theorem comapSmId7 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w) (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * idealEqLog z ^ 2 - m - k * tendstoGtCoeff * idealEqLog z ≤ matA x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * m / k) := by
  have all := fun ε hε => powLeMatrix_23 hk hx hz opTgt hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tendstoGtCoeff + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)
/-- 化简后得到极限的等式。 -/ theorem tendstoGtLam4 (S : IndepH R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => eNNRealLeMetric R.n (S.mvPolynomialIff p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (eNNRealLeMetric R.n S.κ a)) := by
  simp only [eNNRealLeMetric, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _
end APF.Ultralimits.PrimesMass
end
end

section -- P.M96674
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA OfDistEqIsIsometricSMulTheory
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
section SrcSrc
variable (u : ℕ → ℕ)
/-- 以 dAt S.A (u i) 定义此量。 -/ private abbrev filter2 (i : ℕ) : MetDep S.A := dAt S.A (u i)
variable {S u}
/-- 要求 (q i).coordA ℓ = n i ℓ.1。 -/
private def ArRelativeCarrier (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) (n : S.MvPolyAevalCond) : Prop := ∀ i ℓ, (q i).coordA ℓ = n i ℓ.1
/-- 求出 S.logFactor u n n' i 的等价表达式。 -/
private theorem ArRelativeCarrier.logFactorEqLam {q q' : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n n' : S.MvPolyAevalCond} (h : ArRelativeCarrier q n) (h' : ArRelativeCarrier q' n')
    (i : ℕ) : S.logFactor u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [TransIsLtOne.lamEq_14, div_pow, PiLpEvalIffCarrier.distEqSm, logFactor, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', sm112]
  ring
/-- 改写后证明对数的归属条件。 -/
private theorem ArRelativeCarrier.tagsE {q : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) = PiLpEvalIffCarrier.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEvalIffCarrier.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, sm112]
  ring
/-- 证明ArRelativeCarrier的等式。 -/ private theorem indepCond_5 : ArRelativeCarrier (S := S) (u := u) (fun _ => .algMap) fun _ _ => L2Pt.o := fun _ _ => rfl
/-- 改写后证明 S.IntegralEqFilterCond u n。 -/
private theorem ArRelativeCarrier.bddIntegralEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q.val n)
    (intE : ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) : S.IntegralEqFilterCond u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨intE, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.logFactorEqLam indepCond_5]
  exact pow_le_pow_left₀ (by positivity) hi 2
/-- 选取 q 使 ArRelativeCarrier q.val n。 -/
private theorem IntegralEqFilterCond.inlCondEq_3 {n : S.MvPolyAevalCond} (h : S.IntegralEqFilterCond u n) : ∃ q : sm22 S (S.filter2 u), ArRelativeCarrier q.val n := by
  obtain ⟨intE, C, hC⟩ := h
  have coords : ArRelativeCarrier (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => intE i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.logFactorEqLam indepCond_5] at hi
  exact Real.le_sqrt_of_sq_le hi
open Classical in
/-- 根据条件分段定义 subfieldFilter。 -/ private def subfieldFilter (n : S.MvPolyAevalCond) : sf3 S (S.filter2 u) :=
  if h : S.IntegralEqFilterCond u n then separationQuotientUltrafilter.mk h.inlCondEq_3.choose else separationQuotientUltrafilter.mk sm22.algMap
/-- 求出 subfieldFilter n 的等价表达式。 -/
private theorem ArRelativeCarrier.subfieldFilterEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q.val n) (hn : S.IntegralEqFilterCond u n) :
    subfieldFilter n = separationQuotientUltrafilter.mk q := by
  rw [subfieldFilter, dite_eq_left hn]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => PiLpEvalIffCarrier.ext fun ℓ => (hn.inlCondEq_3.choose_spec i ℓ).trans (h i ℓ).symm)
/-- 选取 n 使 ArRelativeCarrier q n。 -/ private theorem mvPEqSz (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) :
    ∃ n : S.MvPolyAevalCond, ArRelativeCarrier q n ∧ ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ valEqZero7 (u i) then (q i).coordA ⟨ℓ, h⟩ else L2Pt.o, fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).integralEqEqZero_4 ⟨ℓ, h⟩, (S.A.pl ℓ).intEqZero]
/-- 逐步推得关于极限的断言。 -/ private theorem subfieldLamSubfieldFilter (H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms) :
    SurjTendstoLogFactorRepData u (subfieldLam H) subfieldFilter where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
    obtain ⟨n, h, intE⟩ := mvPEqSz q.val
    exact ⟨n, h.bddIntegralEq intE, h.subfieldFilterEq (h.bddIntegralEq intE)⟩
  distEqPow n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    obtain ⟨q', h'⟩ := hn'.inlCondEq_3
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact ((separationQuotientUltrafilter.tendstoGtDist q q').pow 2).congr fun i => (h.logFactorEqLam h' i).symm
  existsSmulInvSmulCastNeZero g n hn := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    have h' : ArRelativeCarrier (q.valStrictBd g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.bddIntegralEq fun i ℓ => (S.A.intE3 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact subfieldEqEq g q
  inlCond_2 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : ArRelativeCarrier (submodAux_208 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i) := fun _ _ => rfl
    have hn := h.bddIntegralEq fun i ℓ => ((S.A.pl ℓ).intgIdL _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.subfieldFilterEq hn]
    exact (congrArg (subfieldAux_6 H) e).trans (subfieldEqSubmod H ⟨y, b⟩)
  hTendstoGt x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    rw [h.subfieldFilterEq hn]
    change Tendsto _ _ (𝓝 (lamAux_26 x.1 (separationQuotientUltrafilter.mk q)))
    rw [e]
    exact (tendstoGtLam_12 H ⟨y, b⟩ q).congr fun i => (h.tagsE (y i) i).symm
end SrcSrc
/-- 选取 v 使 v.ColumnAxioms。 -/ theorem existsValSubringFin (u : ℕ → ℕ) :
    ∃ v : S.MetricSpaceBotGtMulActionRepData, ∃ pt : S.MvPolyAevalCond → v.B, (valSr.fin u).SrLam R → v.ColumnAxioms ∧ SurjTendstoLogFactorRepData u v pt := by
  by_cases h : (valSr.fin u).SrLam R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms := h.1.mono fun i hi => dataAt_2 S.A hi
    exact ⟨subfieldLam H, subfieldFilter, fun _ => ⟨subfieldLam_2 H, subfieldLamSubfieldFilter H⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end

section -- P.M38207
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 用valSr定义 surjIffVal。 -/ def surjIffVal : valSr → S.MetricSpaceBotGtMulActionRepData
  | .fin u => (S.existsValSubringFin u).choose
  | .inf u => (S.existsValSubringInf u).choose
/-- 用S.existsValSubringFin定义 mvPEqEval。 -/
def mvPEqEval (u : ℕ → ℕ) : S.MvPolyAevalCond → (S.surjIffVal (.fin u)).B := (S.existsValSubringFin u).choose_spec.choose
/-- 证明关于极限的断言。 -/ theorem finAux_3 {u} (h : (valSr.fin u).SrLam R) : SurjTendstoLogFactorRepData u (S.surjIffVal (.fin u)) (S.mvPEqEval u) :=
  ((S.existsValSubringFin u).choose_spec.choose_spec h).2
/-- 证明关于u的断言。 -/
theorem infAux_3 {u} (h : (valSr.inf u).SrLam R) : LogBoundInlCondFilterRepData u (S.surjIffVal (.inf u)) := ((S.existsValSubringInf u).choose_spec h).2
/-- 证明valSr的等式。 -/ theorem bGt : ∀ {𝔭 : valSr}, 𝔭.SrLam R → (S.surjIffVal 𝔭).ColumnAxioms
  | .fin u, h => ((S.existsValSubringFin u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.existsValSubringInf u).choose_spec h).1
/-- 以 ⌈Real.exp (R.J i)⌉₊ 定义此量。 -/ def u₀ (R : UFTopUnif) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
/-- 给出 infLog 的逐点定义。 -/ def infLog (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.surjIffVal (.inf (u₀ R))).limTop y
  ((S.surjIffVal (.inf (u₀ R))).ν ((R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal • z))
end IndepH
end APF.Ultralimits
end
end

section -- P.M96899
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
/-- 证明对数的等式。 -/ theorem valSr.SrLam.tendstoGtLog {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.filterGtLog.1
/-- 证明 Real.log (𝔭.u i) 为正。 -/ theorem valSr.SrLam.logPos_7 {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 证明极限的等式。 -/ theorem tendstoGtLam_18 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
/-- 证明 (1 : ℝ) ≤ S.lam i 等条件。 -/ theorem lamBound_22 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendstoGtLam_18.eventually_ge_atTop 1).and (R.tendstoFilter.eventually_ge_atTop 1)
/-- 清除分母后证明极限的等式。 -/ theorem tendstoGtLam_14 {𝔭 : valSr} (h : 𝔭.SrLam R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendstoGtLog.mul hf).congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  field_simp
/-- 清除分母后证明对数的等式。 -/ theorem tendstoGtLam_17 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendstoGtLog hd.ne').congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp
variable {S}
/-- 证明极限的等式。 -/ theorem InlH.tendstoGtLam_23 {x : S.X} {y} (h : S.InlH y x.1) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (idealEqLog x)) := (InlH.tendstoGtLam h).1
/-- 证明极限的等式。 -/ theorem InlH.tendstoGtDist_5 {x z : S.X} {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := InlH.tendstoGtDist h h'
/-- 选取 y 使 S.InlH y x.1。 -/ theorem inlCondEqSupportMonom_2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.inlCondEqSupportMonom (a := c) (x := x) (lam5.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this
/-- 证明 S.inlLeDist a x ∈ S.isBddGtFm (2 * a)。 -/ theorem mulMembership_8 (a : ℝ≥0) (x : S.X) : S.inlLeDist a x ∈ S.isBddGtFm (2 * a) := S.filterMemLam a x.1 x.2
namespace MetricSpaceBotGtMulActionRepData.ColumnAxioms
variable {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms)
include h
/-- 化简后得到 v.limTop 0 p = 0。 -/ theorem valueEqZero_242 (p : v.B) : v.limTop 0 p = 0 := by
  simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 0 p
/-- 给出 v.limTop x p - v.limTop y q 的上界。 -/ theorem subLeDist_32 (x y : S.X) (p q : v.B) :
    v.limTop x p - v.limTop y q ≤ dist x y * dist p (v.ν 0) + idealEqLog y * dist p q := by
  have h₁ := h.subLeDist_3 x y p (v.ν 0)
  have h₂ := h.subLeDist_3 y 0 p q
  rw [h.valueEqZero_54, h.valueEqZero_54] at h₁
  rw [h.valueEqZero_242, h.valueEqZero_242] at h₂
  rw [idealEqLog]
  linarith
/-- 用线性估计证明极限的等式。 -/ theorem tendstoGtLam_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.limTop (x a) (p a)) l (𝓝 (v.limTop x₀ p₀)) := by
  have derivationRatFunc_2 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (derivationRatFunc_2.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (idealEqLog x₀))
  have low := (derivationRatFunc_2.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.limTop x₀ p₀))
    (by simpa using up.const_add (v.limTop x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.subLeDist_32 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), idealEqLog] at this
    linarith
  · linarith [h.subLeDist_32 (x a) x₀ (p a) p₀]
/-- 证明 v.ν 的连续性。 -/ theorem continuousAux_24 : Continuous v.ν :=
  (LipschitzWith.mk_one h.hDistBound).continuous
/-- 证明极限的等式。 -/ theorem tendstoGtAtTop_24 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.limTop (S.inlLeDist a y) (v.ν (ξ • S.inlLeDist a z))) atTop (𝓝 (v.limTop y (v.ν (ξ • z)))) :=
  h.tendstoGtLam_9 (S.tendstoGtAtTop_11 y) ((h.continuousAux_24.tendsto _).comp
    ((MetricCone.continuousGe_3.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendstoGtAtTop_11 z))))
end MetricSpaceBotGtMulActionRepData.ColumnAxioms
end IndepH
end APF.Ultralimits
end
end

section -- P.M08528
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace IndepH
/-- 证明素因子集的等价条件。 -/ theorem primeFactorsIff_2 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype
/-- 利用外延性证明 valEqZero7 ℓ = {ℓ}。 -/ theorem primeFactorsMemSingletonEq (ℓ : Nat.Primes) : valEqZero7 ℓ = {ℓ} := by
  ext hMap_8
  rw [primeFactorsIff_2, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm
/-- 求出 ∑ ℓ ∈ valEqZero7 m, Real.log ℓ 的等价表达式。 -/ theorem logEq_132 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]
/-- 证明 (∏ P ∈ s, P) 的无平方因子性。 -/ theorem squarefreeMembership {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree
variable {R : UFTopUnif} (S : IndepH R)
/-- 给出 factorizationAux 的逐点定义。 -/ abbrev factorizationAux (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.MvPolyAevalCond :=
  fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
/-- 改写后证明关于极限的断言。 -/ theorem tendstoFactor {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {x z : S.X} {y y'} (hy : S.InlH y x.1)
    (hy' : S.InlH y' z.1) : Tendsto (S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finAux_3 h).inlCond_2 x y hy
  obtain ⟨b', e'⟩ := (S.finAux_3 h).inlCond_2 z y' hy'
  rw [e, e']
  exact (S.finAux_3 h).distEqPow _ _ b b'
/-- 改写后证明对数的归属条件。 -/ theorem factorizationEqLog {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y') i =
      (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [logFactor]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [factorizationAux, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hℓ)),
    Nat.cast_one, div_one, one_smul]
/-- 改写后证明素因子分解的比较关系。 -/ theorem factorizationBound_3 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {primesAux_25 : Nat.Primes} (hP : P i = primesAux_25) (matrixInr : ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ≤ dist ((S.A.pl primesAux_25).isUnitIffEval (y i)) ((S.A.pl primesAux_25).isUnitIffEval (y' i))) :
    S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y') i ≤ S.logFactor P (S.factorizationAux P y) (S.factorizationAux P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log primesAux_25 := Real.log_pos (by exact_mod_cast primesAux_25.2.one_lt)
  rw [S.factorizationEqLog h, S.factorizationEqLog (hP ▸ primesAux_25.2.squarefree), hP, primeFactorsMemSingletonEq, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← logEq_132 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (matrixInr ℓ hℓ) 2) (Real.log_natCast_nonneg _)
/-- 化简后得到 (valSr.fin fun i => (ℓ i : ℕ)).SrLam R。 -/ theorem finGt_2 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i)) : (valSr.fin fun i => (ℓ i : ℕ)).SrLam R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (primeFactorsIff_2.1 mem)
/-- 分情况证明与素因子集有关的存在性结论。 -/ theorem filterLeDist_3 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧ dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ≤
        dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν z) := by
  have pick : ∀ i, ∃ primesAux_25 : Nat.Primes, 2 ≤ u i → primesAux_25 ∈ valEqZero7 (u i) ∧ ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)) ≤
        dist ((S.A.pl primesAux_25).isUnitIffEval (S.rep x i)) ((S.A.pl primesAux_25).isUnitIffEval (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨primesAux_25, h₀⟩ := (valEqZero7 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, primeFactorsIff_2.2 hp⟩
      exact ⟨primesAux_25, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => primeFactorsIff_2.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendstoFactor h (S.inlCondRep x) (S.inlCondRep z))
    (S.tendstoFactor (finGt_2 h mem) (S.inlCondRep x) (S.inlCondRep z)) ?_)
  exact h.1.mono fun i hi => S.factorizationBound_3 (sq i) hi rfl (hℓ i hi).2
end IndepH
end APF.Ultralimits
end
end
