import Conjectures.Goldbach.AlreadSlopeTwo.IntegralRestriction2
import Conjectures.Goldbach.AlreadSlopeTwo.DegreeContinuity
import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits4
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction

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

/-! 以显式误差比较子模格的秩与维特多项式空间的相对维数。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 在一般位置的维特点上比较格运算前后的秩，控制提升产生的核。 -/

section -- P.M60367
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {w w' Θ : S.X}
/-- 用线性估计证明 S.matrixPowerSeries z T ≤ 0。 -/ theorem mat24.valueNonpos_14 (h : S.mat24 T) (hz : S.valLePow3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  have h₁ : S.indepCond (S.isAlgIsRing T) z ≤ S.D (S.isAlgIsRing T) := hz _
  have h₂ := h.inlCondTransEqLe
  rw [matrixPowerSeries]
  linarith
/-- 用线性估计证明 S.valPrimes z (T ⊔ T') 等条件。 -/ theorem valPrimes.valuationPrimesEqZero (hz : S.valLePow3.Top (P₀ R) z) (h : S.valPrimes z T) (h' : S.valPrimes z T') :
    S.valPrimes z (T ⊔ T') ∧ S.valPrimes z (T ⊓ T') ∧ S.withZeroMultiplicative T T' = 0 := by
  have h₁ := h.1.addBound_204 h'.1 z
  have h₂ := (h.1.smEqTop h'.1).valueNonpos_14 hz
  have h₃ := (h.1.degLeN h'.1).valueNonpos_14 hz
  have h₄ := h.1.valueNonneg_75 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.smEqTop h'.1, by linarith⟩, ⟨h.1.degLeN h'.1, by linarith⟩, by linarith⟩
/-- 改写后证明 S.valPrimes w T ↔ S.valPrimes w' T。 -/
theorem valuationPrimesIff (e : S.valLePow3.ν (P₀ R) w = S.valLePow3.ν (P₀ R) w') : S.valPrimes w T ↔ S.valPrimes w' T := by
  unfold valPrimes matrixPowerSeries indepCond
  rw [e]
/-- 给出 S.withZeroMultiplicative T T' 的上界。 -/ theorem relBound_45 (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.matA w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box w' Θ) : S.X) = (APF.Ultralimits.MetricCone.box w Θ)) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') : S.withZeroMultiplicative T T' ≤ (c₁ - c₀) * rel (S.idlInc T) (S.idlInc T') := by
  have up : ∀ {V : S.sa3}, S.mat24 V → S.matrixPowerSeries (APF.Ultralimits.MetricCone.box w Θ) V ≤ RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) := fun {V} hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) (APF.Ultralimits.MetricCone.box w Θ) ≤ S.D (S.isAlgIsRing V) + MetricCone.matA (S.isAlgIsRing V) Θ :=
      hw.logLeRk3 valuationSubringEqOne.1 valuationSubringEqOne.2 hD hi (S.isAlgIsRing V)
    have h₂ := hV.inlCondTransEqLe
    rw [matrixPowerSeries, ← hV.matrixEq_370]
    linarith
  have low : ∀ {v : S.X} {V : S.sa3}, S.valLePow3.SmMat3 (P₀ R) v Θ → S.valPrimes v V →
      RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) ≤ S.matrixPowerSeries (APF.Ultralimits.MetricCone.box v Θ) V := fun {v V} hr hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) v + MetricCone.matA (S.isAlgIsRing V) Θ ≤ S.indepCond (S.isAlgIsRing V) (APF.Ultralimits.MetricCone.box v Θ) := hr _
    have h₂ := hV.2
    rw [matrixPowerSeries] at h₂ ⊢
    rw [← hV.1.matrixEq_370]
    linarith
  have h₁ := h.1.addBound_204 h'.1 (APF.Ultralimits.MetricCone.box w Θ)
  have h₂ := up (h.1.smEqTop h'.1)
  have h₃ := up (h.1.degLeN h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := L2F.matLeMul2 le_sup_right hi'
  have h₇ := L2F.mulLeMat2 (inf_le_left (b := S.idlInc T')) lo
  rw [e] at h₄
  rw [idealInc] at h₂
  rw [idealInc2] at h₃
  rw [← relEqSub2] at h₆
  rw [← rel] at h₇
  linarith
/-- 以 ∑ f, S.lengthA (u f) (g f) T T' 为上界。 -/ theorem finLeSum (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.matA w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box w' Θ) : S.X) = (APF.Ultralimits.MetricCone.box w Θ)) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    (∑ f, (valSr.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.idlInc T) (S.idlInc T') ≤ ∑ f, S.lengthA (u f) (g f) T T' := by
  have h₁ := relBound_45 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.finBound_3 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith
end IndepH
end APF.Ultralimits
end
end

section -- P.M34108
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
section Defs
variable {F : Type} [Field F] [NumberField F]
/-- 用 δ 记录素理想在扩张 F/ℚ 的不同理想中的重数。 -/ def multiplicityAsIdeal (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
/-- 选择非零的 a、b、a+b 使 x=a/(a+b)，并要求对应的高度、理想归属和各无穷位处的大小受控。 -/ structure ElimInrH (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ idealAux_15 F ∧ b ∈ idealAux_15 F
  le : varLocalHeight a ≤ θ ∧ varLocalHeight b ≤ θ ∧ varLocalHeight (a + b) ≤ θ ∧ logFinrank_4 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
/-- 把前两个坐标取为 a、b，其余坐标从五个辅助整数中读取。 -/ def elimValueValue {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : IhCases r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
/-- 要求辅助整数满足约化条件、给定多项式关系及六个非零取值的高度界。 -/ structure ExpBoundCond {r : ℕ} (f : FrameTopSideSideData r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, RedBaseCond 2 (t i) ∧ varLocalHeight (t i) ≤ f.expBd i * θ
  rel : aeval (elimValueValue a b t) f.factorizationRelation = 0
  form : ∀ s, aeval (elimValueValue a b t) (f.natDeg s) ≠ 0 ∧ varLocalHeight (aeval (elimValueValue a b t) (f.natDeg s)) ≤ f.inlAux_13 s * θ
/-- 在给定有限位处记录第 s 个多项式取值的素理想重数。 -/
def valuationEqAeval {r : ℕ} (f : FrameTopSideSideData r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  valIdL v (aeval (elimValueValue a b t) (f.natDeg s))
/-- 在无穷位处，从加权高度上界减去实际取值的绝对值对数。 -/ def inlLog_2 {r : ℕ} (f : FrameTopSideSideData r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.inlAux_13 s * θ - Real.log (v ((aeval (elimValueValue a b t) (f.natDeg s) : 𝓞 F) : F))
end Defs
/-- 规定局部参数的整除约束，并区分是否需要平移。 -/ def SignVec {r : ℕ} (f : FrameTopSideSideData r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
/-- 平移时取误差 δ，其他情形取两个重数估计的较大值。 -/ def logA {r : ℕ} (f : FrameTopSideSideData r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)
/-- 要求每个非零且不等于一的 x 都有上述整表示，尺度取绝对高度加上域的固定误差。 -/ def MvPolyNatDegreeCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, ElimInrH x (AbcStatement.ht x + logFinrank_4 2 F) a b
/-- 要求对每个有限位的重数差 m 和不同理想指数 δ，选择满足误差界的局部参数。 -/
def ModelNumFieldCond : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : FrameTopSideSideData r) (y : ℕ), f.fldE = j ∧ SignVec f m δ y ∧
  r * logA f m δ y ≤ r * min m 1 + (r + 2) * δ + m
/-- 在有限多个素位指定同余式，并要求同一个非零代数整数在所有无穷位满足大小上界。 -/ def NumFieldIdealCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * eNNRealLeMetric v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * finrankExp F * Real.exp ν
/-- 对具有相同局部参数的有限位同时选择辅助整数，控制六个取值的重数与总和。 -/
def NumFieldHeightOneSpectrum_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : FrameTopSideSideData r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), ElimInrH x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valIdL v (![a, b, a + b] f.fldE) = valIdL v (![b, a, a] f.fldE) + m v ∧
    SignVec f (m v) (multiplicityAsIdeal v) (y v)) → ∃ t, ExpBoundCond f θ a b t ∧ ∀ v ∈ S,
    f.LeastShiftRelSymbolData (valuationEqAeval f a b t v) (valuationEqAeval f a b t v 0 + valuationEqAeval f a b t v 1 - logA f (m v) (multiplicityAsIdeal v) (y v)) ∧
    ∑ s, valuationEqAeval f a b t v s ≤ 6 * valIdL v (a * b * (a + b)) + 3 * logA f (m v) (multiplicityAsIdeal v) (y v)
/-- 在三元组中指定绝对值最小的一项，要求相应的辅助整数满足对数差值界。 -/
def NumFieldInfinitePlaceCond_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → ElimInrH x θ a b → ∃ t, ExpBoundCond (.inr j : FrameTopSideSideData r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) → let o := inlLog_2 (.inr j : FrameTopSideSideData r) θ a b t v
    FrameTopSideSideData.LeastShiftRelSymbolData (.inr j : FrameTopSideSideData r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
/-- 把所有有限位与无穷位的贡献相加。重数差截断到一后由根基控制，不同理想的重数由判别式控制。 -/ def NumFieldHeightOneSpectrum_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), ElimInrH x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, valIdL v (![a, b, a + b] i) ≤ valIdL v (![a, b, a + b] (j v))) ∧ valIdL v (![a, b, a + b] (j v)) = valIdL v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - AbcStatement.ht x - 4) ≤ ∑ v ∈ S, valIdL v (![b, a, a] (j v)) * eNNRealLeMetric v ∧
  finrank ℚ F * (3 * AbcStatement.ht x - 8) ≤ ∑ v ∈ S, m v * eNNRealLeMetric v + P ∧
  ∑ v ∈ S, valIdL v (a * b * (a + b)) * eNNRealLeMetric v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * eNNRealLeMetric v ≤ finrank ℚ F * AbcStatement.logarithmicRadical x ∧
  ∑ v ∈ S, multiplicityAsIdeal v * eNNRealLeMetric v ≤ finrank ℚ F * logRootDiscr F
/-- 设定非消失多项式的取幂次数为十万乘以 r。 -/ def exSubalgAlgIndep (r : ℕ) : ℕ := 10 ^ 5 * r
/-- 六个坐标的指数都在同一范围内。以指数选择的总数为规模上界。 -/ def numberFieldAbcStatement (r : ℕ) : ℕ := (exSubalgAlgIndep r * symbolAux r + 1) ^ 6
/-- 若高度足够大且根基和判别式的合计偏小，则要求存在满足指定维特坐标条件的加权消失数据。 -/
def SubmonoidCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  ElimInrH x θ a b → θ ≤ 500 * AbcStatement.ht x → 40 * r ^ 2 ≤ AbcStatement.ht x →
  AbcStatement.logarithmicRadical x + (1 + 2 / r) * logRootDiscr F ≤ (1 / 2 - 4 / r) * AbcStatement.ht x →
  ∃ c : UniformlyEncardCond F 2 (numberFieldAbcStatement r) (IhCases r) (FrameTopSideSideData r) (FrameTopSideSideData r) (Fin 6 → Fin (exSubalgAlgIndep r * symbolAux r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], numberFieldAbcStatement r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (P : ExpSr p 2 (IhCases r)), (∀ v, EtaleCoordinatesCond_8 (B v) (A v)) →
      (∀ f : FrameTopSideSideData r, natDegreeLtDerivative (B f.fldE) (A f.fldE) (symbol p 2 f.computableGt) (symbol p 2 f.snd) = P) → c.ClassesCond p (P ^ exSubalgAlgIndep r)
/-- 对精度参数 t 取 r=30(t+1)，使求和后的误差可计入斜率增量。 -/ def cellA (t : ℕ) : ℕ := 30 * (t + 1)
/-- 将消失定理的两个规模参数取为同一上界，再增加 40r² 以满足高度下限。 -/
def cellAux_3 (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (numberFieldAbcStatement (cellA t)) (numberFieldAbcStatement (cellA t)) + 40 * cellA t ^ 2
/-- 把分式理想中的逼近结论转化为 x 的整表示。 -/ def ArithCond_30 : Prop := NumFieldFractionalIdealCond → MvPolyNatDegreeCond_2
/-- 从分式理想估计推出带有同余限制的整数逼近。 -/ def SubmonoidCondCond_2 : Prop := NumFieldFractionalIdealCond_2 → NumFieldIdealCond
/-- 由整环上的关系、微分与同余估计得到有限位辅助元。 -/
def FactorialOrderCond_2 : Prop := ArithAllDegreesFormCond_7 → KaehlerDifferentialCond → NumFieldHeightOneSpectrum_11 → NumFieldIdealCond → NumFieldHeightOneSpectrum_44
/-- 用分式理想逼近和微分条件构造无穷位辅助元。 -/
def FactorialOrderCond_3 : Prop := ArithAllDegreesFormCond_7 → KaehlerDifferentialCond → NumFieldHeightOneSpectrum_11 → NumFieldFractionalIdealCond → NumFieldInfinitePlaceCond_18
/-- 将局部选择、两类辅助元与求和界合并成统一的消失数据。 -/
def FactorialOrderCond : Prop := KaehlerDifferentialCond → NumFieldHeightOneSpectrum_11 → ModelNumFieldCond → NumFieldHeightOneSpectrum_44 → NumFieldInfinitePlaceCond_18 → NumFieldHeightOneSpectrum_6 → ModelAlgIccCond →
  NumFieldFinrankCond_27 → PrimeMvPolyCond_32 → SubmonoidCond_3
/-- 若加权消失估计在所有足够大的规模上成立，则通过非消失多项式反证斜率二的界。 -/
def SlopeTwoCriterion : Prop := PrimeMvPolyCond_9 → MvPolyNatDegreeCond_2 → SubmonoidCond_3 → SpacePts → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → NumFieldCardCond_26 E 2 a (C a)) → SlopeTwoWith (cellAux_3 C) E
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M33434
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}
/-- 要求存在 c 使 v.LowS (c * S.lam i)。 -/ def FilterLam (S : IndepH R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.LowS (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i
/-- 用线性估计证明 FilterLam S y。 -/ theorem filterUpwardsLamBound_2 (h : S.InlH y x.1) : FilterLam S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.supEqEq_11.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.lamBound_3] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.hySumMem y i).truncate c, mul_comm (c : ℝ) _ ▸ (lowEqLeft _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [RMA.distE, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
/-- 选取 x 使 S.InlH y x.1。 -/ theorem filterE2 (h : S.IntLog y) (ht : FilterLam S y) : ∃ x : S.X, S.InlH y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.InlH y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine IntLog.idealBd2 h ⟨1 + c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => ?_⟩
    have short := hvAux.filterLeB (by positivity) (TransIsLtOne.matE7 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add opTgt short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => (distBound_41 hvAux _).trans (by linarith)⟩
/-- 利用外延性证明 x = x'。 -/ theorem xEq_120 (h : S.InlH y x.1) (h' : S.InlH y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)
/-- 逐步推得极限的等式。 -/ theorem tendstoGtDist_8 (h : S.InlH y x.1) (h' : S.InlH y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).negShift (t • (y' i).negShift) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, opTgt, -⟩ := h'.smul t
  have err := (h.tendstoGtLam.2.2.add (h'.tendstoGtLam.2.2.const_mul (t : ℝ))).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendstoGtDist rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).negShift), opTgt i, RMA.distE t (y' i) (y' i).negShift]
variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}
/-- 逐步推得乘方的等式。 -/ private theorem addEqFilter_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (TransIsLtOne.lamEqFilter S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi
/-- 逐步推得乘方的等式。 -/ private theorem filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height
/-- 证明i的等式。 -/ private theorem filterEq_23 (y : ℕ → S.A.M.F) :
    (fun i => (midNatAbs (a i) (k i) (y i)).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (.of_forall fun _ => oneBound_101 _ _ _ (TransIsLtOne.matE7 S.A)))
/-- 用线性估计证明与inlAux有关的存在性结论。 -/ theorem inlCondGtInl (h : S.IntLog y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 := by
  obtain ⟨ρ, lab, -⟩ := h.range
  have fin := fun i => subBoundNatAbs (a i) (k i) (h.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonom_26 _ _ (TransIsLtOne.matE7 S.A) (lab i), addEqFilter_2 hk⟩,
    filterEq_23 y, filterEq_10 h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (castNegAbsNeg _ (k i) _ (TransIsLtOne.matE7 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs_2 (a i) (k i) (h.fin i))]
/-- 逐步推得与ofRealMulVec有关的存在性结论。 -/ theorem inlCondGt_3 (h : S.InlH y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ ofRealMulVec : S.X, S.InlH (fun i => natAbsShift (a i) (k i) (y i)) ofRealMulVec.1 := by
  obtain ⟨ρ, lab, hρ⟩ := h.1.range
  have fin := fun i => subBoundNatAbs_2 (a i) (k i) (h.1.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonom_24 _ _ (TransIsLtOne.matE7 S.A) (lab i), ?_⟩, ?_, filterEq_10 h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (addEqFilter_2 hk)
  · refine (h.1.mean.sub (filterEq_23 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← addE, yEq_20]
  · linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := filterUpwardsLamBound_2 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, hvAux, opTgt⟩ hi
    obtain ⟨w, hw, valuationIff_2⟩ := distBound_120 (a i) (k i) (y i) (TransIsLtOne.matE7 S.A) hvAux
    exact ⟨w, hw.mono (by push_cast; linarith), valuationIff_2.trans opTgt⟩
/-- 用线性估计证明与inlAux有关的存在性结论。 -/ theorem inlEq_29 (h : S.InlH y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 ∧ ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      S.ht (fun i => midNatAbs (a i) (k i) (y i)) ≤ S.indepCond inlAux z := by
  obtain ⟨inlAux, hm⟩ := inlCondGtInl (a := a) h.1 hk
  obtain ⟨ofRealMulVec, hr⟩ := inlCondGt_3 (a := a) h hk
  refine ⟨inlAux, hm, fun z top valuationPrimesMulVecLin => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (natAbsShift (a i) (k i) (y i)) (midNatAbs (a i) (k i) (y i)) := .of_forall fun i => stepCond_13 _ _ _
  have rootA := hr.addEq_210 hm chain
  have sum := (hr.box hm).1
  simp only [yEq_20] at rootA sum
  obtain rfl : x = (APF.Ultralimits.MetricCone.box ofRealMulVec inlAux) := xEq_120 h sum
  have sumSm2 : S.indepCond ofRealMulVec z ≤ S.D ofRealMulVec := top ofRealMulVec
  linarith [hr.addEq_196 hm chain z, S.csInfLeInlCondLe hr, show S.ht (fun i => y i) = S.ht y from rfl]
end APF.Ultralimits.AMAlg
end
end

section -- P.M09881
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x inlAux z : S.X} {y : ℕ → S.A.M.F} {T : S.sa3}
/-- 给出 S.indepCond x z - S.indepCond x' z 的上界。 -/
theorem subLeDist_19 (x x' z : S.X) : S.indepCond x z - S.indepCond x' z ≤ dist x x' * Ultralimits.idealEqLog z :=
  (S.valLePow3.subLeDist_12 valuationSubringEqOne.1 x x' _).trans_eq (congrArg _ (S.valLePow3.hDistEq_3 _ z valuationSubringEqOne.1))
/-- 求出 S.indepCond (t • x) z 的等价表达式。 -/
theorem mulEq_329 (t : ℝ≥0) (x z : S.X) : S.indepCond (t • x) z = t * S.indepCond x z := S.valLePow3.natAbsEqMul _ t x _ valuationSubringEqOne.1
/-- 清除分母后证明极限的等式。 -/ theorem tendstoGtLam6 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (TransIsLtOne.tendstoGtLam_5 S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.lamBound_3.mono fun i hi => ?_)
  field_simp
  ring
/-- 清除分母后证明 S.mat24 T 等条件。 -/ theorem matrixBound_70 (h : S.IntLog y) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) (word : ∀ i, S.A.StepGen (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.mat24 T ∧ -(ϱ * S.rHEqSupp T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤ S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.lamBound_3, TransIsLtOne.oneBound_6 R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.mat24 T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (IntLog.tendstoBound_3 h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ hLamBd3]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendstoGtDeg.const_mul ϱ).neg (IntLog.tendstoBound_3 h).1
    (quot.mono fun _ => And.right)⟩
/-- 逐步推得距离的比较关系。 -/ theorem distLeStep_3 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.mat24 fun i => (y i).step (j i)) : dist inlAux (ϱ • S.isAlgIsRing fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.idlInc fun i => (y i).step (a i)) - val (S.idlInc fun i => (y i).step (a i + k i))) := by
  have bound := ((tendstoGtLam6 hk).mul ((S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i)).sub
    (S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i + k i))).sqrt).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_8 hm tm.inlCond_3 ϱ) bound fun i => ?_
  rw [lamAbs, natAbs6 (TransIsLtOne.matE7 S.A), ← eqNeSimpEq, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((distLeStep_4 _ _ _ (TransIsLtOne.matE7 S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2
end APF.Ultralimits.AMAlg
end
end

section -- P.M17323
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat AMAlg
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 选取 T 使 S.mat24 T。 -/ theorem supEqEq_20 (x : S.X) (β : ℝ) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) : ∃ T, S.mat24 T ∧
    (S.supId x).step (β + 2 * ϱ) ≤ S.idlInc T ∧ S.idlInc T ≤ (S.supId x).step (β - ϱ) ∧ ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      -(idealEqLog z * √(val ((S.supId x).step (β - ϱ)) - val ((S.supId x).step (β + 2 * ϱ)))) ≤ S.matrixPowerSeries z T := by
  lift ϱ to ℝ≥0 using hLamBd3.le
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨ρ, lab, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)], by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.idealInclusionLeCls (tendstoGtLam6 ha) (sub_le_self β hLamBd3.le)
  have low := rep.supEqLeIdealInclusion (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendstoGtLam6 ha).add (tendstoGtLam6 hk')) (by linarith)
  obtain ⟨inlAux, hm, valuationPrimesMulVecLin⟩ := inlEq_29 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.lamBound_3.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' powMemO using fun i => aLtDeg (a i) (k i) (rep.1.fin i) (lab i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := matrixBound_70 hm.1 hLamBd3 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (powMemO i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have opTgt := (distLeStep_3 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (strictMonotoneLe high) (strictMonotoneLe low))) hLamBd3.le)
  have evalBd := (subLeDist_19 inlAux _ z).trans (mul_le_mul_of_nonneg_right opTgt dist_nonneg)
  rw [mulEq_329] at evalBd
  refine le_of_mul_le_mul_left ?_ hLamBd3
  rw [matrixPowerSeries]
  linarith [valuationPrimesMulVecLin z top e]
/-- 给出 S.matrixPowerSeries z T - idealEqLog z 的上界。 -/
private theorem mat24.subBound_43 (h : S.mat24 T) (z : S.X) : S.matrixPowerSeries z T - idealEqLog z ≤ S.rHEqSupp T := by
  have one : dist (S.isAlgIsRing T) 0 ≤ 1 := by
    refine (supEq_8.idealEqLog _).ge.trans (h.supEqEqIdealInclusion ▸ (L2F.rBd2 oneEq_61 _).trans ?_)
    exact (sq_le_one_iff₀ (valNN _)).1 ((L2F.pow5 _).trans_le ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  have zero : S.indepCond 0 z = 0 := by simpa only [MetricCone.zero_smul', NNReal.coe_zero, zero_mul] using mulEq_329 0 0 z
  have evalBd := (subLeDist_19 (S.isAlgIsRing T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [matrixPowerSeries]
  linarith
/-- 选取 V 使 S.mat24 V。 -/ private theorem filterLePow_2 {T : ℕ → S.sa3} (tm : ∀ n, S.mat24 (T n)) {s : S.SubGtCarrier}
    (lim : Tendsto (fun n => rkDist (S.idlInc (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.rHEqSupp (T n)) :
    ∃ V, S.mat24 V ∧ S.idlInc V = s ∧ ∀ δ, Tendsto (fun n => S.rHEqSupp (T n)) atTop (𝓝 δ) → S.rHEqSupp V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := tendstoBd2 R.U R.hU (fun n i =>
      dist (S.rHEqSupp (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      rkDist (T n i) (S.matAckMem s i) ≤ rkDist (S.idlInc (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have opTgt := S.hyperfilterNeMul.tendstoGtStep2 (T n) (S.matAckMem s)
    rw [S.idealInclusionEqT] at opTgt
    exact ((Metric.tendsto_nhds.1 (tm n).tendstoGtDeg _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (opTgt.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have hMatrixEqBy_28 : S.mat24 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.lamBound_3, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, hMatrixEqBy_28, ?_, fun δ hδ => tendsto_nhds_unique hMatrixEqBy_28.tendstoGtDeg ((hδ.comp top).congr_dist ?_)⟩
  · refine (aEqB5 (tendsto_nhds_unique (S.hyperfilterNeMul.tendstoGtStep2 _ (S.matAckMem s)) ?_)).trans (S.idealInclusionEqT s)
    exact squeeze_zero' (.of_forall fun _ => valNonneg8 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)
/-- 选取 T 使 S.idlInc T = (S.supId x).step β。 -/ theorem rkEqSpan (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) {z₀ : S.X}
    (h₀ : S.valLePow3.Top (P₀ R) z₀) (e₀ : S.indepCond x z₀ = S.D x) : ∃ T, S.idlInc T = (S.supId x).step β ∧
    ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x → S.valPrimes z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => supEqEq_20 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.supId x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.supId x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have opTgt : ∀ n, rkDist (S.idlInc (T n)) ((S.supId x).step β) ≤ ε n := fun n =>
    sub_le_sub (strictMonotoneLe (sup_le (high n) ((S.supId x).anti (by linarith [pos n]))))
      (strictMonotoneLe (le_inf (low n) ((S.supId x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  obtain ⟨V, hMatrixEqBy_28, cls, deg⟩ := filterLePow_2 tm (squeeze_zero (fun _ => valNonneg8 _ _) opTgt hε)
    (C := 2 * idealEqLog z₀) fun n => by
      linarith [(tm n).subBound_43 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ idealEqLog z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨hMatrixEqBy_28, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.matrixPowerSeries z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (idealEqLog z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).valueNonpos_14 top
  have limTop : Tendsto (fun n => S.indepCond (S.isAlgIsRing (T n)) z) atTop (𝓝 (S.indepCond (S.isAlgIsRing V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (idealEqLog z)))
    have close : dist (S.isAlgIsRing (T n)) (S.isAlgIsRing V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).distLeIdealInclusion hMatrixEqBy_28).trans (cls ▸ opTgt n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ idealEqLog z)
    exact abs_sub_le_iff.2 ⟨(subLeDist_19 _ _ z).trans this, (subLeDist_19 _ _ z).trans (dist_comm (S.isAlgIsRing V) _ ▸ this)⟩
  rw [matrixPowerSeries, deg _ (by simpa only [matrixPowerSeries, add_sub_cancel_right] using psi.sub limTop), zero_sub, neg_add_cancel]
end IndepH
end APF.Ultralimits
end
end

section -- P.M93477
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
/-- 给出 leAddRightGood 的逐点定义。 -/ def IndepH.leAddRightGood {R : UFTopUnif} (S : IndepH R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.FilterExp2 (coeffEqSupp c)) : DistGtValSubringFilterDepth R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toLimitGeometry := S.valLePow3
    distGt := S.distGt hn
    good := S.algebE hn
    hMvPolyLeBound := S.ssAux
    S := S.SSImpl
    distBd116 := S.subLeDist_26
    tendstoGtMvPoly := S.tendstoGtMvPoly
    infLog := S.infLog a c
    valuationSubringEq_4 := S.valuationSubringEq_4
    valueEqZero_252 := S.valueEqZero_252
    valuationSubringEq_3 := S.valuationSubringEq_3 hac hc
    subLeValSubring := S.subLeValSubring
    UnifBd := S.mvPolyLeValSubring h hc
    κ₁ := S.κ₁
    filterLeLog := S.filterLeLog hn }
end APF.Ultralimits
end
end

section -- P.M07370
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.IndepH RLat
variable {R : UFTopUnif}
/-- 给出 onePosLeRfl_2 的逐点定义。 -/ def onePosLeRfl_2 (S : IndepH R) (hn : 0 < R.n) : DistGtValSubringFilterDepth R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.leAddRightGood hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (UFTopUnif.cGt _)
/-- 将 S、hn 等组织成一组数据。 -/ structure Data (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) where
  S : FSF X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : mat2 R.n → smVarieties
  hElimGt : R.LocMeasureCond_2 Z (zMembership_2 R τ)
  E : ∀ p : ℕ × Nat.Primes, mat2 R.n → MSS → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimes Z E
namespace Data
variable {X : mat7} {τ : Fin 7 → ℝ≥0} (d : Data X R τ)
/-- 以 d.S.toIndepH 定义此量。 -/ abbrev T : IndepH R := d.S.toIndepH
/-- 以 √d.T.κ 定义此量。 -/ def s : ℝ := √d.T.κ
/-- 用onePosLeRfl_2定义 mvPEqEval。 -/
def mvPEqEval (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : d.T.X := existsFiniteDimensionalFinrank (onePosLeRfl_2 d.T d.hn) d.Z y s t
/-- 给出 valA2 的逐点定义。 -/ def valA2 (y : Pt unifOnA) : d.T.X := d.mvPEqEval y (fun β => τ β.submatId) 0
/-- 用积定义 val。 -/ def val (x : DepTight (Pt unifOnA) R.n) : d.T.SubGtCarrier := (d.T.supId (d.mvPEqEval x.y x.s x.t)).step (x.β * d.s)
/-- 用U定义 valPrimes。 -/ def valPrimes (z : Pt unifOnA) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idlInc V = U ∧ d.T.valPrimes (d.valA2 z) V}
/-- 用商定义 ixA。 -/ def ixA (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthA u (g * d.s) (d.T.matAckMem U) (d.T.matAckMem U') / d.s
/-- 以 √(d.T.mvPolynomialIff p.1) 定义此量。 -/ def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)
/-- 证明 d.s 为正。 -/ theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7
include d in
/-- 证明 IntLog R τ 0。 -/ theorem depthAux_15 : IntLog R τ 0 := depthAux_9 fun l => (d.hτ l).1
variable {y z : Pt unifOnA} {u : ℕ → ℕ} {g : ℝ}
/-- 证明 d.T.valLePow3.Top (P₀ R) (d.valA2 y)。 -/ theorem top (hy : IntLog R τ y) : d.T.valLePow3.Top (P₀ R) (d.valA2 y) :=
  topDep (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy valuationSubringEqOne.1 valuationSubringEqOne.2
/-- 证明 d.mvPEqEval y s t = d.mvPEqEval 0 s t。 -/
theorem depEqEq_2 (hy : IntLog R τ y) {s t : InrD R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : d.mvPEqEval y s t = d.mvPEqEval 0 s t :=
  depEq_20 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy h
/-- 求出 d.mvPEqEval y (s + s') (t + t') 的等价表达式。 -/ theorem addEq_49 (hy : IntLog R τ y) (s s' t t' : InrD R.n → ℝ≥0) :
    d.mvPEqEval y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (d.mvPEqEval y s t) (d.mvPEqEval y s' t')) :=
  depEq_26 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s s' t t'
/-- 求出 d.mvPEqEval y (ξ • s) (ξ • t) 的等价表达式。 -/
theorem depIdEq (hy : IntLog R τ y) (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : d.mvPEqEval y (ξ • s) (ξ • t) = ξ • d.mvPEqEval y s t :=
  depEq_24 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy ξ s t
/-- 求出 d.T.D (d.mvPEqEval y s t) 的等价表达式。 -/
theorem valuationEq_59 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : d.T.D (d.mvPEqEval y s t) = matA (d.mvPEqEval y s t) (d.valA2 y) :=
  depEq_21 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t
/-- 求出 matA (d.mvPEqEval y s 0) (d.mvPEqEval y 0 t) 的等价表达式。 -/
theorem logE10 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : matA (d.mvPEqEval y s 0) (d.mvPEqEval y 0 t) = 0 :=
  depEqZero_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t
/-- 证明关于d.T.valLePow3.SmMat3的断言。 -/ theorem mvPEqLam (hy : IntLog R τ y) (t : InrD R.n → ℝ≥0) : d.T.valLePow3.SmMat3 (P₀ R) (d.valA2 y) (d.mvPEqEval y 0 t) :=
  depAux_44 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hElimGt hy valuationSubringEqOne.1 (valuationSubringEqOne.2.symm ▸ one_pos) _ _ _ _
/-- 证明乘方的等式。 -/ theorem finrankEqGt (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) :
    d.T.KillingSm (d.mvPEqEval y s t) fun p => d.T.ζ p (rkE (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.overEqUnfoldGt (fun α => ⟨_, (finrankEqDep_2 d.hElimGt hy).addGtLog α⟩) (finrankEqGt_2 d.hat) _
/-- 证明Continuous的等式。 -/ theorem mvPolyEqSubtype {x : DepTight (Pt unifOnA) R.n} (hy : IntLog R τ x.y) (hx : x.ElimInr2) :
    Continuous fun c => APF.val ((d.T.supId (d.mvPEqEval x.y x.s x.t)).step c) := by
  refine (d.finrankEqGt hy _ _).continuousGtSupEq (fun e => ?_) ?_
  · have := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (finrankEqGt_2 (y := x.y) d.hat).1] with p hp hu using hp _ _ hu
/-- 由双向不等式得到 d.val x ∈ d.valPrimes x.y。 -/
theorem valuationPrimesMembership (x : DepTight (Pt unifOnA) R.n) (hy : IntLog R τ x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes x.y := by
  have e : d.T.indepCond (d.mvPEqEval x.y x.s x.t) (d.valA2 x.y) = d.T.D (d.mvPEqEval x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationEq_59 hy _ _).trans_le (d.T.valLePow3.matrixBound_9 _ _ _ valuationSubringEqOne.1))
  obtain ⟨V, hV, h⟩ := rkEqSpan _ (d.mvPolyEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩
/-- 求出 d.valPrimes (fun l => (y l : unifOnA)) 的等价表达式。 -/ theorem valuationPrimesEq (y : Pt ℤ) : d.valPrimes (fun l => (y l : unifOnA)) = d.valPrimes 0 := by
  have e : d.T.valLePow3.ν (P₀ R) (d.valA2 fun l => (y l : unifOnA)) = d.T.valLePow3.ν (P₀ R) (d.valA2 0) :=
    infEq_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.T.evalIff valuationSubringEqOne.1 valuationSubringEqOne.2 y
  simp only [valPrimes, valuationPrimesIff e]
/-- 用归纳法证明 U ≤ d.val ⟨0, 0, t, 0⟩。 -/ theorem distBd6 (t : InrD R.n → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.mvPEqEval 0 0 0 = 0 := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.depthAux_15).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, supEq_8.aevalIff, L2F.stepEqBot, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.addEq_49 d.depthAux_15 0 0 f g
    rw [add_zero] at this
    rw [this, supEq_8.box]
    simpa using (le_inf hf hg).trans (L2F.stepBd6 _ _ 0 0)
  | single β ξ =>
    have := d.depIdEq d.depthAux_15 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, supEq_8.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.zero_smul', L2F.stepEqBot, ite_eq_left le_rfl]
      exact le_top
    · rw [L2F.stepBd hξ, zero_div]
      exact h β
/-- 求出 d.ixA u g (d.T.idlInc V) (d.T.idlInc V') 的等价表达式。 -/ theorem mulEq_481 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V V' : d.T.sa3) :
    d.ixA u g (d.T.idlInc V) (d.T.idlInc V') = d.T.lengthA u (g * d.s) V V' / d.s := by
  rw [ixA, keyBdEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]
/-- 给出 d.ixA u g U U' 的上界。 -/ theorem finBd2 (U U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U U' ≤ (valSr.fin u).depth R * g * rel U U' := by
  have := finBd hu (mul_nonneg hg d.valuePos_57.le) (d.T.matAckMem U) (d.T.matAckMem U')
  rw [idealInclusionEqT, idealInclusionEqT] at this
  rw [ixA, div_le_iff₀ d.valuePos_57]
  linarith
/-- 给出 d.ixA u g U hGt_10 的上界。 -/ theorem addBd25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U hGt_10 ≤ d.ixA u g U U' + d.ixA u g U' hGt_10 := by
  rw [ixA, ixA, ixA, ← add_div]
  exact div_le_div_of_nonneg_right (tBound_2 hu (mul_nonneg hg d.valuePos_57.le) _ _ _) d.valuePos_57.le
/-- 给出 d.ixA u g (U₁ ⊔ U₂) U' 的上界。 -/ theorem valLeAdd2 (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g (U₁ ⊔ U₂) U' ≤ d.ixA u g U₁ U' + d.ixA u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
/-- 给出 d.ixA u g U' (U₁ ⊓ U₂) 的上界。 -/ theorem valLeAdd (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g U' (U₁ ⊓ U₂) ≤ d.ixA u g U' U₁ + d.ixA u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc2, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
/-- 改写后证明差非正。 -/ theorem intSubr (s : InrD R.n → ℝ≥0) (β : ℝ) (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntLog R τ z) (e : z 6 = coeffEqSupp u)
    (hs : ∀ b, s b = if InrD.submatId b = 6 then 1 else 0) : d.ixA u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.mvPEqEval z s 0) (x' := d.mvPEqEval 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (finEq_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hz hu hd h2 e hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl
/-- 以 ∑ f, d.ixA (u f) (g f) U K 为上界。 -/ theorem finLeSum {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f')))
    (hz : IntLog R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valPrimes z) (hK : K ∈ d.valPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.submatId, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.submatId, γ⟩ ≤ K) :
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixA (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.mvPEqEval z 0 (fun β => ω β.submatId) = d.mvPEqEval 0 0 fun β => ω β.submatId := d.depEqEq_2 hz fun _ => .inl zero_le
  have e : ((APF.Ultralimits.MetricCone.box (d.valA2 z) (d.mvPEqEval 0 0 (fun β => ω β.submatId))) : d.T.X) = (APF.Ultralimits.MetricCone.box (d.valA2 0) (d.mvPEqEval 0 0 fun β => ω β.submatId)) := by
    rw [valA2, valA2, ← d.addEq_49 d.depthAux_15, ← inv, ← d.addEq_49 hz]
    exact d.depEqEq_2 hz fun β => (hω β.submatId).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logE10 d.depthAux_15 (fun β => τ β.submatId) fun β => ω β.submatId
  have h := IndepH.finLeSum (d.top d.depthAux_15) ((d.valuationEq_59 d.depthAux_15 _ _).trans ((MetricCone.matE _ _).trans hi₀)) hi₀.ge
    (d.mvPEqLam d.depthAux_15 _) (inv ▸ d.mvPEqLam hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  simp only [fun f => d.mulEq_481 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.valuePos_57]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith
/-- 化简后得到极限的等式。 -/ theorem tendstoGtLam_24 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  refine (d.T.hTendstoGtLam.sqrt.comp R.tendstoFilterPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']
/-- 选取 V 使 d.T.idlInc V = x.eval d.val。 -/ theorem evalEq_145 {x : sm6 (DepTight (Pt unifOnA) R.n)} (hx : x.ForAllA fun a => IntLog R τ a.y ∧ a.ElimInr2) :
    ∃ V, d.T.idlInc V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.valuationPrimesMembership a hx.1 hx.2
    refine ⟨V, hV, (d.finrankEqGt hx.1 a.s a.t).stepGt_5 (d.mvPolyEqSubtype hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendstoGtLam_24.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [idealInc, hV, hV']; rfl, h.smEqTop h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [idealInc2, hV, hV']; rfl, h.degLeN h'⟩
/-- 证明极限的等式。 -/ theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  d.T.tendstoGtLam_3.comp R.tendstoFilterPrimes
/-- 证明 d.σ R.filterPrimes atTop 的沿滤子的收敛性。 -/ theorem facBd : Tendsto d.σ R.filterPrimes atTop := by
  refine (d.tendstoGtLam_24.pos_mul_atTop d.valuePos_57 d.tendstoGtLam_3).congr' ?_
  filter_upwards [d.tendstoGtLam_3.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'
/-- 利用单调性证明 (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)。 -/ theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have subA : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subA p.1 := R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ h _ => h)
  filter_upwards [d.tendstoGtLam_24.eventually_le_const (lt_add_one _), subA, d.tendstoGtLam_3.eventually_ge_atTop 1,
    d.tendstoGtLam_3.eventually_ge_atTop (|C| * (d.s + 1)), R.tendstoFilterPrimes.eventually d.T.lamLePow_3,
    R.tendstoFilterPrimes.eventually (UFTopUnif.tendstoFilter.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.prLePow h₂ h₆).2.1
/-- 改写后证明乘方的等式。 -/ theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ LocU fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.facBd.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩
/-- 给出 prod5 的逐点定义。 -/ def prod5 : PadicFrobenius X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valPrimes
  ixA := d.ixA
  val_inv _ _ _ _ hy h := by simp only [val, d.depEqEq_2 hy fun β => .inl (h β)]
  corner := d.distBd6
  valuationPrimesMembership := d.valuationPrimesMembership
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  valuationPrimesEq := d.valuationPrimesEq
  finBd2 _ _ := d.finBd2
  addBd25 _ _ := d.addBd25
  valLeAdd2 _ _ _ := d.valLeAdd2
  valLeAdd _ _ _ := d.valLeAdd
  con _ _ _ := d.intSubr
  finLeSum u g _ ω γ U K hu hd hz hω _ _ := d.finLeSum u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  facBd := d.facBd
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.evalEq_145 hx
    obtain ⟨V', hV', h'⟩ := d.evalEq_145 hx'
    exact hV ▸ hV' ▸ h.tendstoGtRel h'
end Data
/-- 证明 TightCond X。 -/ theorem dataProdEq {X : mat7} (h : ∀ R : UFTopUnif, 0 < R.n → Nonempty (FSF X R)) : TightCond X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep R hτ'
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  exact ⟨Data.prod5 ⟨S, hn, hτ', Z, hZImpl, E, hE⟩⟩
end APF.PPM
end
end

section -- P.M31174
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep FSF onePosLeRfl_2)
namespace PosMulAtTopSingleInductionTheory
open APF.PPM hiding IntLog DepTight InrD mat2 rkE wt rkBd PadicFrobenius Data existsFiniteDimensionalFinrank submatrixEq_2 zMembership_2 prodGt2 sgEval sm3 Pt TightCond SubmodForAllDataCond_2
open Ultralimits.IndepH RLat
section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
/-- 将 hElimGt、finrankEqDep_2 等组织成一组数据。 -/
structure MatrixDepFinrankEqDepData (R : UFTopUnif) (τ : ι → ℝ≥0) (W : DistGtValSubringFilterDepth R a b c) (Z : mat2 dep → smVarieties) : Prop where
  hElimGt : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ)
  finrankEqDep_2 : ∀ y, NatAbsMin R τ y → R.LocMeasureCond_2 (rkE dep y Z) (matrixDep_10 dep R τ)
  finrankEqGt_2 : ∀ y E, R.FilterPrimesPrimes Z E → R.FilterPrimesPrimes (rkE dep y Z) fun p => rkE dep (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  depEq_26 : ∀ y, NatAbsMin R τ y → ∀ s s' t t',
    finrankEqDep dep W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t'))
  depEq_24 : ∀ y, NatAbsMin R τ y → ∀ (ξ : ℝ≥0) s t, finrankEqDep dep W Z y (ξ • s) (ξ • t) = ξ • finrankEqDep dep W Z y s t
  depIff_2 : ∀ y, NatAbsMin R τ y → ∀ s t, finrankEqDep dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  depEq_20 : ∀ y, NatAbsMin R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (InrD.submatId β) = 0) → finrankEqDep dep W Z y s t = finrankEqDep dep W Z 0 s t
  depEq_21 : ∀ y, NatAbsMin R τ y → ∀ s t, W.D (finrankEqDep dep W Z y s t) = matA (finrankEqDep dep W Z y s t) (depSubmatrixEq dep W τ Z y)
  depEqZero_5 : ∀ y, NatAbsMin R τ y → ∀ s t, matA (finrankEqDep dep W Z y s 0) (finrankEqDep dep W Z y 0 t) = 0
  topDep : ∀ y, NatAbsMin R τ y → ∀ 𝔭 : valSr, 𝔭.SrLam R → 𝔭.depth R = 1 → W.toLimitGeometry.Top 𝔭 (depSubmatrixEq dep W τ Z y)
  depAux_44 : ∀ y, NatAbsMin R τ y → ∀ 𝔭 : valSr, 𝔭.SrLam R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toLimitGeometry.SmMat3 𝔭 (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t')
  finEq_2 : ∀ y, NatAbsMin R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R →
    2 * (valSr.fin u).depth R < τ l → y l = coeffEqSupp u → ∀ s : InrD dep → ℝ≥0, (∀ β, s β = if InrD.submatId β = l then 1 else 0) →
    W.ν (.fin u) (finrankEqDep dep W Z y s 0) = W.ν (.fin u) (finrankEqDep dep W Z 0 s 0)
  infEq_2 : W.toLimitGeometry.UFRep → ∀ u : ℕ → ℕ, (valSr.inf u).SrLam R → (valSr.inf u).depth R = 1 → ∀ y, LogMaxCond R y →
    W.ν (.inf u) (depSubmatrixEq dep W τ Z y) = W.ν (.inf u) (depSubmatrixEq dep W τ Z 0)
end Frames
/-- 用存在条件刻画与矩阵有关的性质。 -/ def DepMatrixCond_2 : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : mat2 dep → smVarieties, ∀ {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c), MatrixDepFinrankEqDepData dep R τ W Z
section PairUpper
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : UFTopUnif}
/-- 将 S、hn 等组织成一组数据。 -/ structure Data (X : mat7) (R : UFTopUnif) (τ : ι → ℝ≥0) where
  S : FSF X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : mat2 dep → smVarieties
  vEqZero : MatrixDepFinrankEqDepData dep R τ (onePosLeRfl_2 S.toIndepH hn) Z
  E : ∀ p : ℕ × Nat.Primes, mat2 dep → ResGeo.MSS → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimes Z E
namespace Data
variable {dep} {X : mat7} {τ : ι → ℝ≥0} (d : Data dep X R τ)
/-- 以 d.S.toIndepH 定义此量。 -/ abbrev T : IndepH R := d.S.toIndepH
/-- 以 √d.T.κ 定义此量。 -/ def s : ℝ := √d.T.κ
/-- 用维数定义 mvPEqEval。 -/ def mvPEqEval (y : ι → unifOnA) (s t : InrD dep → ℝ≥0) : d.T.X := finrankEqDep dep (onePosLeRfl_2 d.T d.hn) d.Z y s t
/-- 给出 valA2 的逐点定义。 -/ def valA2 (y : ι → unifOnA) : d.T.X := d.mvPEqEval y (fun β => τ (InrD.submatId β)) 0
/-- 用积定义 val。 -/ def val (x : DepTight dep (ι → unifOnA)) : d.T.SubGtCarrier := (d.T.supId (d.mvPEqEval x.y x.s x.t)).step (x.β * d.s)
/-- 用U定义 valPrimes。 -/ def valPrimes (z : ι → unifOnA) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idlInc V = U ∧ d.T.valPrimes (d.valA2 z) V}
/-- 用商定义 ixA。 -/ def ixA (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthA u (g * d.s) (d.T.matAckMem U) (d.T.matAckMem U') / d.s
/-- 以 √(d.T.mvPolynomialIff p.1) 定义此量。 -/ def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)
/-- 证明 d.s 为正。 -/ theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7
include d in
/-- 证明 NatAbsMin R τ y。 -/ theorem transLt_3 {y : ι → unifOnA} (hy : LogMaxCond R y) : NatAbsMin R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩
include d in
/-- 证明 NatAbsMin R τ 0。 -/ theorem depthAux_15 : NatAbsMin R τ 0 := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  have := (UFTopUnif.limsupReal (R := R) (APF.PPM.FramesWeightsTheory.tendstoGtLog_5 (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this
variable {y z : ι → unifOnA} {u : ℕ → ℕ} {g : ℝ}
/-- 证明 d.T.valLePow3.Top (P₀ R) (d.valA2 y)。 -/ theorem top (hy : NatAbsMin R τ y) : d.T.valLePow3.Top (P₀ R) (d.valA2 y) :=
  d.vEqZero.topDep y hy _ valuationSubringEqOne.1 valuationSubringEqOne.2
/-- 证明 d.mvPEqEval y s t = d.mvPEqEval 0 s t。 -/ theorem depEqEq_2 (hy : NatAbsMin R τ y) {s t : InrD dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (InrD.submatId β) = 0) :
    d.mvPEqEval y s t = d.mvPEqEval 0 s t := d.vEqZero.depEq_20 y hy s t h
/-- 求出 d.mvPEqEval y (s + s') (t + t') 的等价表达式。 -/ theorem addEq_49 (hy : NatAbsMin R τ y) (s s' t t' : InrD dep → ℝ≥0) :
    d.mvPEqEval y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (d.mvPEqEval y s t) (d.mvPEqEval y s' t')) := d.vEqZero.depEq_26 y hy s s' t t'
/-- 求出 d.mvPEqEval y (ξ • s) (ξ • t) 的等价表达式。 -/
theorem depIdEq (hy : NatAbsMin R τ y) (ξ : ℝ≥0) (s t : InrD dep → ℝ≥0) : d.mvPEqEval y (ξ • s) (ξ • t) = ξ • d.mvPEqEval y s t := d.vEqZero.depEq_24 y hy ξ s t
/-- 求出 d.T.D (d.mvPEqEval y s t) 的等价表达式。 -/
theorem valuationEq_59 (hy : NatAbsMin R τ y) (s t : InrD dep → ℝ≥0) : d.T.D (d.mvPEqEval y s t) = matA (d.mvPEqEval y s t) (d.valA2 y) :=
  d.vEqZero.depEq_21 y hy s t
/-- 求出 matA (d.mvPEqEval y s 0) (d.mvPEqEval y 0 t) 的等价表达式。 -/
theorem logE10 (hy : NatAbsMin R τ y) (s t : InrD dep → ℝ≥0) : matA (d.mvPEqEval y s 0) (d.mvPEqEval y 0 t) = 0 := d.vEqZero.depEqZero_5 y hy s t
/-- 证明关于d.T.valLePow3.SmMat3的断言。 -/ theorem mvPEqLam (hy : NatAbsMin R τ y) (t : InrD dep → ℝ≥0) : d.T.valLePow3.SmMat3 (P₀ R) (d.valA2 y) (d.mvPEqEval y 0 t) :=
  d.vEqZero.depAux_44 y hy _ valuationSubringEqOne.1 (valuationSubringEqOne.2.symm ▸ one_pos) _ _ _ _
/-- 证明乘方的等式。 -/ theorem finrankEqGt (hy : NatAbsMin R τ y) (s t : InrD dep → ℝ≥0) :
    d.T.KillingSm (d.mvPEqEval y s t) fun p => d.T.ζ p (rkE dep (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.overEqUnfoldGt (fun α => ⟨_, (d.vEqZero.finrankEqDep_2 y hy).addGtLog α⟩) (d.vEqZero.finrankEqGt_2 y _ d.hat) _
/-- 证明Continuous的等式。 -/ theorem mvPolyEqSubtype {x : DepTight dep (ι → unifOnA)} (hy : NatAbsMin R τ x.y) (hx : x.ElimInr2) :
    Continuous fun c => APF.val ((d.T.supId (d.mvPEqEval x.y x.s x.t)).step c) := by
  refine (d.finrankEqGt hy _ _).continuousGtSupEq (fun e => ?_) ?_
  · have := (d.vEqZero.depIff_2 x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.vEqZero.finrankEqGt_2 x.y _ d.hat).1] with p hp hu using hp _ _ hu
/-- 由双向不等式得到 d.val x ∈ d.valPrimes x.y。 -/
theorem valuationPrimesMembership (x : DepTight dep (ι → unifOnA)) (hy : NatAbsMin R τ x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes x.y := by
  have e : d.T.indepCond (d.mvPEqEval x.y x.s x.t) (d.valA2 x.y) = d.T.D (d.mvPEqEval x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationEq_59 hy _ _).trans_le (d.T.valLePow3.matrixBound_9 _ _ _ valuationSubringEqOne.1))
  obtain ⟨V, hV, h⟩ := rkEqSpan _ (d.mvPolyEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩
/-- 化简后得到 d.val x ∈ d.valPrimes 0。 -/
theorem valuationPrimesMembership_2 (x : DepTight dep (ι → unifOnA)) (hy : LogMaxCond R x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes 0 := by
  have e : d.T.valLePow3.ν (P₀ R) (d.valA2 x.y) = d.T.valLePow3.ν (P₀ R) (d.valA2 0) :=
    d.vEqZero.infEq_2 d.T.evalIff _ valuationSubringEqOne.1 valuationSubringEqOne.2 x.y hy
  have h := d.valuationPrimesMembership x (d.transLt_3 hy) hx
  simpa only [valPrimes, valuationPrimesIff e] using h
/-- 用归纳法证明 U ≤ d.val ⟨0, 0, t, 0⟩。 -/ theorem distBd6 (t : InrD dep → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.mvPEqEval 0 0 0 = 0 := (d.vEqZero.depIff_2 0 d.depthAux_15 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, supEq_8.aevalIff, L2F.stepEqBot, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.addEq_49 d.depthAux_15 0 0 f g
    rw [add_zero] at this
    rw [this, supEq_8.box]
    simpa using (le_inf hf hg).trans (L2F.stepBd6 _ _ 0 0)
  | single β ξ =>
    have := d.depIdEq d.depthAux_15 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, supEq_8.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.zero_smul', L2F.stepEqBot, ite_eq_left le_rfl]
      exact le_top
    · rw [L2F.stepBd hξ, zero_div]
      exact h β
/-- 求出 d.ixA u g (d.T.idlInc V) (d.T.idlInc V') 的等价表达式。 -/ theorem mulEq_481 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V V' : d.T.sa3) :
    d.ixA u g (d.T.idlInc V) (d.T.idlInc V') = d.T.lengthA u (g * d.s) V V' / d.s := by
  rw [ixA, keyBdEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]
/-- 给出 d.ixA u g U U' 的上界。 -/ theorem finBd2 (U U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U U' ≤ (valSr.fin u).depth R * g * rel U U' := by
  have := finBd hu (mul_nonneg hg d.valuePos_57.le) (d.T.matAckMem U) (d.T.matAckMem U')
  rw [idealInclusionEqT, idealInclusionEqT] at this
  rw [ixA, div_le_iff₀ d.valuePos_57]
  linarith
/-- 给出 d.ixA u g U hGt_10 的上界。 -/ theorem addBd25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U hGt_10 ≤ d.ixA u g U U' + d.ixA u g U' hGt_10 := by
  rw [ixA, ixA, ixA, ← add_div]
  exact div_le_div_of_nonneg_right (tBound_2 hu (mul_nonneg hg d.valuePos_57.le) _ _ _) d.valuePos_57.le
/-- 给出 d.ixA u g (U₁ ⊔ U₂) U' 的上界。 -/ theorem valLeAdd2 (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : NatAbsMin R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g (U₁ ⊔ U₂) U' ≤ d.ixA u g U₁ U' + d.ixA u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
/-- 给出 d.ixA u g U' (U₁ ⊓ U₂) 的上界。 -/ theorem valLeAdd (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : NatAbsMin R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g U' (U₁ ⊓ U₂) ≤ d.ixA u g U' U₁ + d.ixA u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc2, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
/-- 改写后证明差非正。 -/ theorem intSubr (s : InrD dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (valSr.fin u).SrLam R)
    (hd : 0 < (valSr.fin u).depth R) (h2 : 2 * (valSr.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : NatAbsMin R τ z)
    (e : z l = coeffEqSupp u) (hs : ∀ b, s b = if InrD.submatId b = l then 1 else 0) : d.ixA u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.mvPEqEval z s 0) (x' := d.mvPEqEval 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (d.vEqZero.finEq_2 z hz u l hl hu hd h2 e s hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl
/-- 以 ∑ f, d.ixA (u f) (g f) U K 为上界。 -/ theorem finLeSum {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f')))
    (hz : NatAbsMin R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valPrimes z) (hK : K ∈ d.valPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (InrD.submatId β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (InrD.submatId β), γ⟩ ≤ K) :
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixA (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.mvPEqEval z 0 (fun β => ω (InrD.submatId β)) = d.mvPEqEval 0 0 fun β => ω (InrD.submatId β) := d.depEqEq_2 hz fun _ => .inl zero_le
  have e : ((APF.Ultralimits.MetricCone.box (d.valA2 z) (d.mvPEqEval 0 0 (fun β => ω (InrD.submatId β)))) : d.T.X) = (APF.Ultralimits.MetricCone.box (d.valA2 0) (d.mvPEqEval 0 0 fun β => ω (InrD.submatId β))) := by
    rw [valA2, valA2, ← d.addEq_49 d.depthAux_15, ← inv, ← d.addEq_49 hz]
    exact d.depEqEq_2 hz fun β => (hω (InrD.submatId β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logE10 d.depthAux_15 (fun β => τ (InrD.submatId β)) fun β => ω (InrD.submatId β)
  have h := IndepH.finLeSum (d.top d.depthAux_15) ((d.valuationEq_59 d.depthAux_15 _ _).trans ((MetricCone.matE _ _).trans hi₀)) hi₀.ge
    (d.mvPEqLam d.depthAux_15 _) (inv ▸ d.mvPEqLam hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  simp only [fun f => d.mulEq_481 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.valuePos_57]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith
/-- 化简后得到极限的等式。 -/ theorem tendstoGtLam_24 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  refine (d.T.hTendstoGtLam.sqrt.comp R.tendstoFilterPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']
/-- 选取 V 使 d.T.idlInc V = x.eval d.val。 -/ theorem evalEq_145 {x : sm6 (DepTight dep (ι → unifOnA))} (hx : x.ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) :
    ∃ V, d.T.idlInc V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.valuationPrimesMembership a hx.1 hx.2
    refine ⟨V, hV, (d.finrankEqGt hx.1 a.s a.t).stepGt_5 (d.mvPolyEqSubtype hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendstoGtLam_24.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [idealInc, hV, hV']; rfl, h.smEqTop h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [idealInc2, hV, hV']; rfl, h.degLeN h'⟩
/-- 证明极限的等式。 -/ theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  d.T.tendstoGtLam_3.comp R.tendstoFilterPrimes
/-- 证明 d.σ R.filterPrimes atTop 的沿滤子的收敛性。 -/ theorem facBd : Tendsto d.σ R.filterPrimes atTop := by
  refine (d.tendstoGtLam_24.pos_mul_atTop d.valuePos_57 d.tendstoGtLam_3).congr' ?_
  filter_upwards [d.tendstoGtLam_3.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'
/-- 利用单调性证明 (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)。 -/ theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have subA : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subA p.1 := R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ h _ => h)
  filter_upwards [d.tendstoGtLam_24.eventually_le_const (lt_add_one _), subA, d.tendstoGtLam_3.eventually_ge_atTop 1,
    d.tendstoGtLam_3.eventually_ge_atTop (|C| * (d.s + 1)), R.tendstoFilterPrimes.eventually d.T.lamLePow_3,
    R.tendstoFilterPrimes.eventually (UFTopUnif.tendstoFilter.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.prLePow h₂ h₆).2.1
/-- 改写后证明乘方的等式。 -/ theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    ResGeo.LocU fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.facBd.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩
/-- 给出 depAux_99 的逐点定义。 -/ def depAux_99 : MatrixDepTightData dep X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valPrimes
  ixA := d.ixA
  val_inv _ _ _ _ hy h := by simp only [val, d.depEqEq_2 hy fun β => .inl (h β)]
  corner := d.distBd6
  valuationPrimesMembership := d.valuationPrimesMembership
  valuationPrimesMembership_2 := d.valuationPrimesMembership_2
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  finBd2 _ _ := d.finBd2
  addBd25 _ _ := d.addBd25
  valLeAdd2 _ _ _ := d.valLeAdd2
  valLeAdd _ _ _ := d.valLeAdd
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.intSubr s β l hl hu hd h2 hg hz e hs
  finLeSum u g _ ω γ U K hu hd hz hω _ _ := d.finLeSum u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  facBd := d.facBd
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.evalEq_145 hx
    obtain ⟨V', hV', h'⟩ := d.evalEq_145 hx'
    exact hV ▸ hV' ▸ h.tendstoGtRel h'
end Data
end PairUpper
/-- 证明 ArithCond_154 X。 -/ theorem depTransLe (hF : DepMatrixCond_2) (X : mat7) : ArithCond_154 X := by
  intro h R ι _ _ dep τ hι hDepPos_3 hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (hDepPos_3 l).1.trans_le (hDepPos_3 l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, hZImpl⟩ := hF R dep τ hn hDepPos_3 hτ
  have F := hZImpl (onePosLeRfl_2 S.toIndepH hn)
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow F.hElimGt.1 F.hElimGt.cardCompTendsto
  exact ⟨Data.depAux_99 ⟨S, hn, hτ, Z, F, E, hE⟩⟩
end PosMulAtTopSingleInductionTheory
/-- 证明关于矩阵的断言。 -/ theorem depDepEq_5 : PosMulAtTopSingleInductionTheory.DepMatrixCond_2 := by
  intro R ι _ _ dep τ hn hDepPos_3 hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (hDepPos_3 l).2
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { hElimGt := hZImpl
      finrankEqDep_2 := fun y hy => finrankEqDep_2 hZImpl hy
      finrankEqGt_2 := fun y E hE => finrankEqGt_2 hE
      depEq_26 := fun y hy s s' t t' => depEq_26 hn hd hτ hZImpl hy s s' t t'
      depEq_24 := fun y hy ξ s t => depEq_24 hn hd hτ hZImpl hy ξ s t
      depIff_2 := fun y hy s t => depIff_2 hn hd hτ hZImpl hy
      depEq_20 := fun y hy s t h => depEq_20 hn hd hτ hZImpl hy h
      depEq_21 := fun y hy s t => depEq_21 hn hd hτ hZImpl hy s t
      depEqZero_5 := fun y hy s t => depEqZero_5 hn hd hτ hZImpl hy s t
      topDep := fun y hy 𝔭 hWeightedHomogComponent hdpImpl => topDep hn hd hτ hZImpl hy hWeightedHomogComponent hdpImpl
      depAux_44 := fun y hy 𝔭 hWeightedHomogComponent hdpImpl s s' t t' => depAux_44 hn hd hZImpl hy hWeightedHomogComponent hdpImpl s s' t t'
      finEq_2 := fun y hy u l hl hu hdu h2 e s hs => finEq_2 hn hd hτ hZImpl hy hl hu hdu h2 e hs
      infEq_2 := fun hs u hu hdu y hy => infEq_2 hn hd hτ hZImpl hs hu hdu hy }
/-- 证明 ArithCond_154 X。 -/ theorem dataAux_8 (X : mat7) : ArithCond_154 X := PosMulAtTopSingleInductionTheory.depTransLe depDepEq_5 X
end Arithmetic.G
end
end

section -- P.M30835
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace LeMinDivDivTheory
/-- 用乘方定义 oneLeOneLeOneLe2。 -/ def oneLeOneLeOneLe2 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
/-- 用和定义 oneLeMulOfOneLeOfOneLe_5。 -/ def oneLeMulOfOneLeOfOneLe_5 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * oneLeOneLeOneLe2 b k + 2 * b)
/-- 用乘方定义 oneLeOneLeOneLe3。 -/ def oneLeOneLeOneLe3 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * oneLeOneLeOneLe2 b k ^ (b + 2)) ^ (8 * n ^ 2)
/-- 用乘方定义 prodGe1。 -/ def prodGe1 (b n k : ℕ) : ℕ := 7 * n * oneLeOneLeOneLe3 b n k * b * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k ^ 2
/-- 求出 comparisonConstant b n k 的等价表达式。 -/ theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k * prodGe1 b n k ^ (2 * b) + 100 := rfl
/-- 求出 (oneLeOneLeOneLe2 b k : ℝ) 的等价表达式。 -/ theorem powEq_897 (b k : ℕ) : (oneLeOneLeOneLe2 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold oneLeOneLeOneLe2; push_cast; ring
/-- 求出 (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) 的等价表达式。 -/
theorem addEq_660 (b n k : ℕ) : (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (oneLeOneLeOneLe2 b k : ℝ) + 2 * b) := by
  unfold oneLeMulOfOneLeOfOneLe_5; push_cast; ring
/-- 求出 (oneLeOneLeOneLe3 b n k : ℝ) 的等价表达式。 -/
theorem powEq_845 (b n k : ℕ) : (oneLeOneLeOneLe3 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (oneLeOneLeOneLe2 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold oneLeOneLeOneLe3; push_cast; ring
/-- 求出 (prodGe1 b n k : ℝ) 的等价表达式。 -/ theorem powEq_1099 (b n k : ℕ) : (prodGe1 b n k : ℝ) =
    7 * n * (oneLeOneLeOneLe3 b n k : ℝ) * b * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) ^ 2 := by
  unfold prodGe1; push_cast; ring
/-- 求出 (comparisonConstant b n k : ℝ) 的等价表达式。 -/ theorem comparisonConstantEqPow (b n k : ℕ) : (comparisonConstant b n k : ℝ) =
    100 * b * n * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) * (prodGe1 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [comparisonConstantEqMatrix]; push_cast; ring
/-- 整理多项式得到左端表达式等于 (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b。 -/ theorem powEq_546 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring
/-- 求出 (Y * (P * Q * R)) ^ b 的等价表达式。 -/ theorem powEq_1165 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]
/-- 以 (oneLeOneLeOneLe2 b k : ℝ) * minMax_2 b k 为上界。 -/
theorem oneLeMinMax (hC : MaxMinMaxCond) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (oneLeOneLeOneLe2 b k : ℝ) * minMax_2 b k := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hValueEqZero_15 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := powEq_897 b k
  have hE0 : 0 < (oneLeOneLeOneLe2 b k : ℝ) := by rw [hE]; positivity
  generalize hExpSymNonneg : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have hC0Aux : 0 ≤ C := hc0.trans hc1
  have hk0Aux : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg hC0Aux hk0Aux) hk0Aux]
  have h1 : 100 * ((b:ℝ) + 1) ≤ oneLeOneLeOneLe2 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (maxAux_15 b * k + 1) ≤ oneLeOneLeOneLe2 b k := by
    rw [hE]
    calc (k:ℝ) * (maxAux_15 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (maxAux_15 b * k + 1) := mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 hk0Aux])
  have heq : minMax_2 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (maxAux_15 b * k + 1))) := rfl
  have hminAux : 1 / (oneLeOneLeOneLe2 b k : ℝ) ≤ minMax_2 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ hE0]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ hE0] at hminAux; linarith
/-- 利用单调性证明 20 ≤ maxSqrt b n e 等条件。 -/ theorem maxSqrtBound {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (hOneLeMul_5 : 1 ≤ E * e) : 20 ≤ maxSqrt b n e ∧ maxSqrt b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (maxSqrt b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hDivLeIffEq_4 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have hie : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have diffExp : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have hLogNonneg : 0 ≤ Real.log (1 / e) := Real.log_nonneg hie
  have hLogEq_5 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have hLogEqLogNonneg_84 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : maxSqrt b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have hExpEqIdeal : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤ (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  -- 用 L 代表上式，随后只需处理这个新变量。
  generalize hAddLeL : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA hExpEqIdeal
  have hL0Aux : 0 ≤ L := by
    rw [← hAddLeL]; exact add_nonneg (mul_nonneg (by positivity) hLogNonneg) (mul_nonneg (by positivity) hLogEqLogNonneg_84)
  have logDiscr_23 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left diffExp (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left hLogEq_5 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← hAddLeL]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have hDvdEq : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have hm2Aux : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt hL0Aux]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : maxSqrt b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm2Aux (by positivity)
    calc Real.exp (maxSqrt b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExpEqIdeal _
/-- 清除分母后证明乘方的比较关系。 -/ theorem oneLePow_12 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * maxMaxSqrt b n e := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [maxMaxSqrt, expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hA0Aux : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Aux : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Aux : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ hA0Aux]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := powEq_1165 _ _ _ _ b
/-- 清除分母后证明乘方的比较关系。 -/ theorem powBoundAux_1019 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)) ≤ b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [expMaxSqrt, maxSqrtExp]
  -- 用 A 代表上式，随后只需处理这个新变量。
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hZ0 : 0 < Z := by rw [← hCenterEqTop]; exact Real.exp_pos _
  have hA0Aux : 0 < A := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Aux : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Aux : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) * (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b := powEq_546 _ _ _ _ _ b
  have key2Impl : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) * (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, key2Impl]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeMul_5) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ hA0Aux]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ finiteIndexAux_16)) (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  rw [div_le_iff₀ hD]
  have hbnImpl : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 hbnImpl
  linarith
end LeMinDivDivTheory
set_option maxHeartbeats 1000000 in
open LeMinDivDivTheory in
/-- 逐步推得条件 ArithConstantFamilyCond_12。 -/ theorem oneLeMulOfOneLeOfOneLe_4 : ArithConstantFamilyCond_12 := by
  intro hC b n k hb hn hk
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have hOneLeMul_5 := oneLeMinMax hC hb hk
  -- 用 E 代表上式，随后只需处理这个新变量。
  generalize natural39 : (oneLeOneLeOneLe2 b k : ℝ) = E at hOneLeMul_5
  have hE0 : (0:ℝ) ≤ E := by rw [← natural39]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg hE0 (sub_nonneg.2 he1)]
  obtain ⟨hMaxSqrtBound, hMaxSqrtLeAb, hMvPolyNeMulNeZero_2⟩ := maxSqrtBound hb hn he0 he1 hOneLeMul_5
  have hCompAux_11 := addEq_660 b n k
  have hHc := powEq_845 b n k
  have hLocGt := powEq_1099 b n k
  have hF := comparisonConstantEqPow b n k
  rw [natural39] at hCompAux_11 hHc hLocGt hF
  rw [← hCompAux_11] at hMaxSqrtLeAb
  rw [← hHc] at hMvPolyNeMulNeZero_2
  generalize (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = Ab at hMaxSqrtLeAb hCompAux_11 hLocGt hF
  generalize (oneLeOneLeOneLe3 b n k : ℝ) = H at hMvPolyNeMulNeZero_2 hHc hLocGt
  generalize (prodGe1 b n k : ℝ) = Y at hLocGt hF
  generalize (comparisonConstant b n k : ℝ) = F at hF ⊢
  generalize he : minMax_2 b k = e at *
  have hA0Aux : 0 < maxSqrt b n e := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (maxSqrt b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans hMvPolyNeMulNeZero_2
  have hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2) := by
    have h0 : Real.exp (maxSqrt b n e ^ 2 / 2) * Real.exp (-(maxSqrt b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show maxSqrt b n e ^ 2 / 2 + -(maxSqrt b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right hMvPolyNeMulNeZero_2 (Real.exp_pos _).le
  have hvAux := oneLePow_12 hb hn he0 hOneLeMul_5 hMaxSqrtBound hMaxSqrtLeAb hHZ
  have hx := powBoundAux_1019 hb hn he0 hOneLeMul_5 hE hH hMaxSqrtBound hMaxSqrtLeAb hHZ
  rw [← hLocGt] at hvAux hx
  have hY : 1 ≤ Y := by
    rw [hLocGt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) finiteIndexAux_16)
      (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  have hYbEqLam : 1 ≤ Y ^ b := one_le_pow₀ hY
  have hSubringBound_6 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have hbnImpl : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le finiteIndexAux_16 hnR
  have hE2Aux : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hMap_3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have hM0Aux : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hSubringBound_6)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hE2Aux) hSubringBound_6)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hOneLeMulOfOneLeOfOneLe_6) hYbEqLam)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hbnImpl hSubringBound_6)
  have varsX_2 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE hOneLeMulOfOneLeOfOneLe_6)
  have hMaxSqrtEqLeDivIff : 1 ≤ Ab / maxSqrt b n e := by rw [le_div_iff₀ hA0Aux]; linarith
  have onePoint_30 : e / maxSqrt b n e ≤ 1 := by rw [div_le_iff₀ hA0Aux]; linarith
  have real32 : 0 ≤ e / maxSqrt b n e := by positivity
  have hMaxSqrtEqMulLeOfLeOneLeft : e * (e / maxSqrt b n e) ≤ 1 := (mul_le_of_le_one_left real32 he1).trans onePoint_30
  have hMaxSqrtEq_2 : 0 ≤ e * (e / maxSqrt b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / maxSqrt b n e) * (E * e) := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff hOneLeMul_5
      _ = Ab * E * (e / maxSqrt b n e) := by ring
      _ ≤ F * (e / maxSqrt b n e) := mul_le_mul_of_nonneg_right (by linarith) real32
  · have hv0Aux : 0 ≤ maxMaxSqrt b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * maxMaxSqrt b n e :=   hvAux
      _ = (2 * Y ^ b) * (maxMaxSqrt b n e /    2) := by ring
      _ ≤ F * (maxMaxSqrt b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : maxMaxSqrt_2 b n e = max 3 (8 / (e * (e * (e / maxSqrt b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h8Aux := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff (one_le_pow₀ (n := 3) hOneLeMul_5)
      calc (8:ℝ) ≤ 8 * ((Ab / maxSqrt b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / maxSqrt b n e))) := by ring
        _ ≤ F * (e * (e * (e / maxSqrt b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : maxMaxSqrt_3 b n e = max 2 (|maxSqrt_2 b n e + e * (e / maxSqrt b n e)| + 2) := rfl
      have hr : maxSqrt_2 b n e = max (5 * maxSqrtExp b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)))) := rfl
      have hMaxEq_18 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b))) ≤ 1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [hMaxEq_18]))
          _ = _ := Real.sqrt_sq (by linarith)
      have hnuImpl : maxSqrtExp b n e ≤ 1 := by unfold maxSqrtExp; exact onePoint_30
      have kAux : 0 ≤ maxSqrt_2 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : maxSqrt_2 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg kAux hMaxSqrtEq_2)]
      linarith
end Arithmetic.E.ConstantFamily
end
end

section -- P.M26400
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace UnpairedMulOneDivCancelTheory
/-- 用多项式估计证明乘方的比较关系。 -/ theorem oneLePow_17 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := oneLePow_17 a ha n
    nlinarith
/-- 用多项式估计证明 (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b。 -/ theorem powBoundAux_1589 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := oneLePow_17 _ (by linarith) c
  nlinarith
/-- 用线性估计证明 maxAux_15 b 非负。 -/ theorem maxNonneg_7 (b : ℕ) : 0 ≤ maxAux_15 b := by
  have h : 0 ≤ maxAux_30 b (coeffEqF b) := by unfold maxAux_30 isAdicIdeal2 cVImpl; positivity
  unfold maxAux_15
  have := le_max_right (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
  linarith
/-- 给出 maxAux_15 b 的上界。 -/ theorem maxLePow_25 (b : ℕ) (hb : 1 ≤ b) : maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := powBoundAux_1589 b hb
  have hc0 : |coeffEqF b| = 65 * (b : ℝ) + 5 := by
    unfold coeffEqF
    rw [abs_of_nonneg (by positivity)]
    ring
  have hB2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := mul_le_mul_of_nonneg_right hB2 (by linarith)
  have pairIdentity : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have f3A : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : maxAux_30 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_30, isAdicIdeal2, cVImpl, hc0]; nlinarith
  have indepAux_40 : maxAux_28 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_28, maxAux_30, maxAux_45, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hLogBd47 : maxAux_22 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_22, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have loc62 : maxAux_37 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_37, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hLogBd47 loc62) indepAux_40) hT
  unfold maxAux_15
  nlinarith
/-- 逐步推得 0 < minMax_2 b k 等条件。 -/ theorem minMaxPos (b k : ℕ) (hk : 1 ≤ k) : 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧ maxAux_15 b * k * minMax_2 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := maxNonneg_7 b
  have hTotalLePow : 0 ≤ maxAux_15 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < maxAux_15 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < minMax_2 b k := by unfold minMax_2; exact lt_min one_pos (lt_min h1 h2)
  have e1 : minMax_2 b k ≤ 1 := by unfold minMax_2; exact min_le_left _ _
  have e2 : minMax_2 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3A : minMax_2 b k ≤ (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left e3A hTotalLePow
    have h4 : maxAux_15 b * k * ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith
/-- 用乘方定义 mat52。 -/ def mat52 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
/-- 用和定义 matrixAux_63。 -/ def matrixAux_63 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * mat52 b k + 2 * b)
/-- 用乘方定义 computableGt_20。 -/ def computableGt_20 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * mat52 b k ^ (b + 2)) ^ (8 * n ^ 2)
/-- 用乘方定义 computableGtMatrix。 -/ def computableGtMatrix (b n k : ℕ) : ℕ := 7 * n * computableGt_20 b n k * b * mat52 b k ^ 3 * matrixAux_63 b n k ^ 2
/-- 求出 comparisonConstant b n k 的等价表达式。 -/ theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * mat52 b k ^ 3 * matrixAux_63 b n k * computableGtMatrix b n k ^ (2 * b) + 100 := rfl
/-- 借助整数运算证明 a ^ m ≤ a' ^ m'。 -/ theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)
section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbbImpl : b ≤ b') (hnn : n ≤ n') (hkkImpl : k ≤ k')
include hb hk in
/-- 借助整数运算证明 mat52 b k 为正。 -/ theorem matrixPos_14 : 0 < mat52 b k := by
  unfold mat52
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hbbImpl hkkImpl in
/-- 利用单调性证明 mat52 b k ≤ mat52 b' k'。 -/ theorem matrixBound_254 : mat52 b k ≤ mat52 b' k' := by
  unfold mat52
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hbbImpl
  gcongr
include hb hk hbbImpl hnn hkkImpl in
/-- 利用单调性证明 matrixAux_63 b n k ≤ matrixAux_63 b' n' k'。 -/ theorem matrixBound_232 : matrixAux_63 b n k ≤ matrixAux_63 b' n' k' := by
  unfold matrixAux_63
  have := matrixBound_254 hb hbbImpl hkkImpl
  gcongr
include hb hn hk in
/-- 借助整数运算证明 matrixAux_63 b n k 为正。 -/ theorem matrixPos_15 : 0 < matrixAux_63 b n k := by
  unfold matrixAux_63
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
/-- 证明 computableGt_20 b n k 为正。 -/ theorem computableGtPos : 0 < computableGt_20 b n k := by
  unfold computableGt_20
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) _
include hb hk hbbImpl hnn hkkImpl in
/-- 给出 computableGt_20 b n k 的上界。 -/ theorem computableGtBound_2 : computableGt_20 b n k ≤ computableGt_20 b' n' k' := by
  unfold computableGt_20
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : mat52 b k ^ (b + 2) ≤ mat52 b' k' ^ (b' + 2) := pm (matrixPos_14 hb hk) (matrixBound_254 hb hbbImpl hkkImpl) (by omega)
  have h3 : 3 ^ (25 + b) * mat52 b k ^ (b + 2) ≤ 3 ^ (25 + b') * mat52 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) h3 h4
include hb hn hk in
/-- 借助整数运算证明 computableGtMatrix b n k 为正。 -/ theorem valuePos_172 : 0 < computableGtMatrix b n k := by
  unfold computableGtMatrix
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (computableGtPos hb hk)) (by omega)) (pow_pos (matrixPos_14 hb hk) _)) (pow_pos (matrixPos_15 hb hn hk) _)
include hb hn hk hbbImpl hnn hkkImpl in
/-- 给出 computableGtMatrix b n k 的上界。 -/ theorem unfoldMatrixBoundLe : computableGtMatrix b n k ≤ computableGtMatrix b' n' k' := by
  unfold computableGtMatrix
  have h1 := computableGtBound_2 (n := n) (n' := n') hb hk hbbImpl hnn hkkImpl
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  gcongr
include hb hn hk hbbImpl hnn hkkImpl in
/-- 给出 comparisonConstant b n k 的上界。 -/ theorem comparisonConstantBound : comparisonConstant b n k ≤ comparisonConstant b' n' k' := by
  rw [comparisonConstantEqMatrix, comparisonConstantEqMatrix]
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  have h4 : computableGtMatrix b n k ^ (2 * b) ≤ computableGtMatrix b' n' k' ^ (2 * b') :=
    pm (valuePos_172 hb hn hk) (unfoldMatrixBoundLe hb hn hk hbbImpl hnn hkkImpl) (by omega)
  gcongr
end mono
/-- 改写后证明 comparisonConstant b n k = 100。 -/ theorem comparisonConstantEq (b n k : ℕ) (h : b * n * k = 0) : comparisonConstant b n k = 100 := by
  rw [comparisonConstantEqMatrix]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, mat52]
/-- 证明 Computable fun x => f x + g x。 -/ theorem coeffEq {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
/-- 证明 Computable fun x => f x * g x。 -/ theorem coeffMemW {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
/-- 证明 Computable fun x => f x ^ g x。 -/ theorem computableGtPow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
/-- 证明 Computable fun _ : ℕ => c。 -/ theorem computableGtC (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c
end UnpairedMulOneDivCancelTheory
open UnpairedMulOneDivCancelTheory in
/-- 由 b 推出 MaxMinMaxCond。 -/ theorem maxNonneg : MaxMinMaxCond :=
  ⟨fun b hb => ⟨maxNonneg_7 b, maxLePow_25 b hb⟩, fun b k hk => minMaxPos b k hk⟩
open UnpairedMulOneDivCancelTheory in
/-- 分情况证明条件 ComparisonConstantComputable。 -/ theorem leAddLeftPosOfNeZero : ComparisonConstantComputable := by
  intro b b' n n' k k' hbbImpl hnn hkkImpl
  by_cases h : b * n * k = 0
  · rw [comparisonConstantEq b n k h, comparisonConstantEqMatrix]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparisonConstantBound hb hn hk hbbImpl hnn hkkImpl
open UnpairedMulOneDivCancelTheory in
/-- 逐点验证条件 ComputableComparisonConstant。 -/ theorem ncardCard_2 : ComputableComparisonConstant := by
  have hidAux : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computableGtPow hidAux (computableGtC 2)
  have hE : Computable fun k : ℕ => mat52 (k ^ 2) k := by
    have h := coeffMemW (coeffMemW (coeffMemW (computableGtC 100) (coeffEq hb (computableGtC 1))) hidAux)
      (coeffEq (coeffMemW (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow hb (computableGtC 2))) (computableGtPow (coeffMemW (computableGtC 2) hb) hb)) hidAux) (computableGtC 1))
    exact h
  have hA : Computable fun k : ℕ => matrixAux_63 (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (computableGtC 4) hidAux) (coeffEq (coeffEq (computableGtC 5) (coeffMemW (coeffEq hb (computableGtC 2)) hE)) (coeffMemW (computableGtC 2) hb))
    exact h
  have hH : Computable fun k : ℕ => computableGt_20 (k ^ 2) k k := by
    have h := computableGtPow (coeffMemW (computableGtPow (computableGtC 3) (coeffEq (computableGtC 25) hb)) (computableGtPow hE (coeffEq hb (computableGtC 2))))
      (coeffMemW (computableGtC 8) (computableGtPow hidAux (computableGtC 2)))
    exact h
  have hY : Computable fun k : ℕ => computableGtMatrix (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 7) hidAux) hH) hb) (computableGtPow hE (computableGtC 3))) (computableGtPow hA (computableGtC 2))
    exact h
  have h := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
    (computableGtC 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
      (computableGtPow hY (coeffMemW (computableGtC 2) hb))) (computableGtC 100)
    exact h2
  have heq : comparisonConstantDiagonal = fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact comparisonConstantEqMatrix (k ^ 2) k k
  unfold ComputableComparisonConstant
  rw [heq]
  exact h'
end Arithmetic.E.ConstantFamily
end
end

section -- P.M99771
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
/-- 由 polyMvP3 推出 DepMaxCond。 -/
theorem totAux (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) : DepMaxCond := by
  have polyMvP3 : VolumeRealCond := h1
  have caA : DepVolumeCond := h3 polyMvP3
  have cl : DepPtsCond := h4 polyMvP3
  have la : DepElimInrCond := h5 polyMvP3
  have cn : DepGeneralPositionCond := h6Aux la
  have tot : DepDepCondCond_4 := h7 caA
  have basAux : DepDepCondCond_7 := h8Aux cl
  have existsAlgIndepOnInjective : DepMaxCond_2 := h9Aux tot basAux
  have lt : DepDepCondCond_2 := h10Aux existsAlgIndepOnInjective la cn
  have lc : DepDepCondCond_3 := h11Aux existsAlgIndepOnInjective tot cn
  have gen : DepDepCondCond_6 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @existsAlgIndepOnInjective @tot dep
/-- 逐步推得条件 Arithmetic.E.ComputableMonotoneCond_3。 -/
theorem arithmeticAux_351 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (dep132 : ComparisonConstantComputable) (memComplSingletonIff_4 : ComputableComparisonConstant) : Arithmetic.E.ComputableMonotoneCond_3 := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Aux h12
  have hnum : ComparisonConstantMaxCond := exp148 dep131
  refine ⟨comparisonConstantDiagonal, memComplSingletonIff_4, fun a c hac => dep132 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PPM.WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ sgEval dep := Fintype.card_pos
  have hbkAux : sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PPM.WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : PPM.WCP.inrE dep, PPM.WittGeo.fIff dep β + 1 ≤ n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 poly120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstant (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast dep132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.E.ConstantFamily
end
end

section -- P.M19622
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
/-- 逐步推得关于DepCardCond_2的断言。 -/
theorem arithmeticComparisonConstant_2 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10)
    (h6Aux : ArithConstantFamilyCond_6) (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (dep132 : ComparisonConstantComputable) : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonal := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Aux h12
  have hnum : ComparisonConstantMaxCond := exp148 dep131
  intro ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PPM.WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ sgEval dep := Fintype.card_pos
  have hbkAux : sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PPM.WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : PPM.WCP.inrE dep, PPM.WittGeo.fIff dep β + 1 ≤ n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 poly120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstant (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast dep132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.E.ConstantFamily
end
end

section -- P.M83432
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open Arithmetic.G
open APF.PPM (sm6 mat7 UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 atTopAux_4 depSurj saMvP2)
/-- 逐步推得 ρ * σ + a * σ + 3 ≤ σ ^ 3 等条件。 -/ theorem addLePow_80 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
/-- 用线性估计证明与D有关的存在性结论。 -/ theorem existsDep_2 (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D} (h : WittDualLift p (dep := dep) m.a.T D P.N)
/-- 改写后证明子域的等式。 -/ theorem arithmeticGtZMod (hB : DepNeZeroDep) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UFRep} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SrLam k) :
    (Arithmetic.G.depAux_50 d ok hCutEqMin h).Pair ((UFRep.S dep s (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hDepPos_3 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.depE7 d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change PPM.WCP.natEqPoly p dep _ P.N _ = PPM.WCP.natEqPoly p dep _ P.N _
    rw [hB.depE15 (n := n) (fun l => (hDepPos_3 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hDepPos_3 l).1⟩, hl⟩, hB.valMap d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime
/-- 逐步推得条件 DepCond_14。 -/ theorem depCond_3 : DepCond_14 := by
  intro hB ι _ _ dep n k hNeA hDepPos_3 algebraMapAux_179 C ε hε hC hzeroDep_2 hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvAux par
  have hne' : Nonempty (InrD dep) := ⟨⟨(hNeA.some, 0), (hDepPos_3 hNeA.some).1⟩⟩
  set b : ℝ := (Fintype.card (PPM.WCP.inrE dep) : ℝ) with hb
  have hAddEq_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ σ E V y ex valE2 hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : PPM.ValMvP ζ (σ ^ 2) := ex
  have lt : ∀ β : PPM.WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksE⟩ := ex'.blocks (fIff dep) E lt valE2
  let d : CardSubMemH ζ (σ ^ 2) (fIff dep) E := ⟨ex', lt, valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := existsDep_2 d ok hCutEqMin hp2
  let S := Arithmetic.G.depAux_50 d ok hCutEqMin h
  have analyticAtA : relDep ⟨A, ε, hA, hε⟩ ζ E σ = S.X.analyticAtA S.P :=
    congrArg₂ RLat.rel (hB.dep25 d hne' InrGtCond) (hB.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (PPM.WittGeo.coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (PPM.WittGeo.coeffCond _ P.N) at opTgt
    nlinarith
  · have pr := arithmeticGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, hε⟩) InrGtCond EmptyCarrier hMulEq_53 (k := k) y
    have key := hzeroDep_2 S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (UFRep.S dep ⟨A, ε, hA, hε⟩ (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [sub4, PPM.sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((saMvP2 x : ℝ) + saMvP2 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans hFinrankEqBy_2
end Arithmetic.E.ConstantFamily
end
end

section -- P.M99170
namespace Arithmetic.E.ConstantFamily
/-- 证明关于DepCardCond_2的断言。 -/ theorem arithmeticComparisonConstant : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonal :=
  arithmeticComparisonConstant_2 G.depDepE unfoldAddMul depGeneralPosition evalBoundDep evalBoundDep_2 evalBoundDep_3 cardBoundDep depCount_2 depCount totDep depWide depSubmod_3 depMax cardMulNonneg
    depCond_3 maxNonneg oneLeMulOfOneLeOfOneLe_4 leAddLeftPosOfNeZero
end Arithmetic.E.ConstantFamily
end

section -- P.M63555
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub
/-- 利用外延性证明条件 C2Impl。 -/ theorem matrixDet_16 : C2Impl := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := matZ ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matZ, Matrix.det_fin_two]
  have pt : oneMat g = ((s : ℚ), 1) := by simp [hg, matZ, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) = ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) = E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  rw [ratIm, IsCoprimeInt.castRHEq2, ← hg]
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV, Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
end Arithmetic.E.ValMvP
end
end
