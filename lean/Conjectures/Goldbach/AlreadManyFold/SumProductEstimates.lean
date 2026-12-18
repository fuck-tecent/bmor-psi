import Conjectures.Goldbach.AlreadManyFold.AbcStatementSettings
import Conjectures.Goldbach.AlreadManyFold.DivisorialForms

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadManyFold.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 从和集与积集的基数界提取局部赋值信息。比较交比与坐标的高度。定义有限概率分布、条件熵及细分时的势函数。 -/

/- P.M77800 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical
/-- 在有限支撑上指定实权重。 -/ structure FiniteLaw (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ
namespace FiniteLaw
variable {Ω Ω' α β γ : Type}
/-- 要求各点权重非负且总和为一。 -/ def IsProbability (μ : FiniteLaw Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1
/-- 对满足事件的点求权重之和。 -/ def massOf (μ : FiniteLaw Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω
/-- 按权重计算函数的期望。 -/ def meanOf (μ : FiniteLaw Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω
/-- 对各个取值的概率 p 求和，单项为 −p log p。 -/ def entropyOf (μ : FiniteLaw Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.massOf fun ω => X ω = x)
/-- 用联合熵减去 Y 的熵得到给定 Y 后 X 的条件熵。 -/ def condEntropy (μ : FiniteLaw Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.entropyOf (fun ω => (X ω, Y ω)) - μ.entropyOf Y
/-- 在有限集上取常权分布。 -/ def uniformLaw (s : Finset Ω) : FiniteLaw Ω := ⟨s, fun _ => 1 / #s⟩
/-- 用乘积权重定义两个分布的独立积。 -/ def productLaw (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') : FiniteLaw (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩
/-- 在 W 相同的点对上以纤维质量归一化乘积权重。 -/ def fiberPairLaw (μ : FiniteLaw Ω) (W : Ω → γ) : FiniteLaw (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.massOf fun ω => W ω = W p.1⟩
/-- 要求在支撑集上由 Y 的值唯一确定 X 的值。 -/ def Determines (μ : FiniteLaw Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'
end FiniteLaw
section Field
variable {K : Type} [Field K] [NumberField K]
/-- 把乘法赋值转换成整数阶数。 -/ def signedOrder (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)
/-- 用素理想绝对范数的对数作为局部权重。 -/ def logNorm (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)
/-- 将对数高度除以数域次数。 -/ def affineHeight (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K
/-- 在 P 中各个位按精度 n 取以 x 为中心的闭球。 -/ def localBalls (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ signedOrder q (y - x)} else ∅
variable (K) in
/-- 用各无穷位绝对值的二进对数的整数部分分类。 -/ def dyadicClasses : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋
end Field
/-- 记录左因子子集、各位精度和因子与点对的等价关系。 -/ structure RefinementState (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)
namespace RefinementState
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : RefinementState K)
/-- 在当前子集与另外两个集合的直积上取均匀分布。 -/ def tripleLaw : FiniteLaw (K × K × K) := FiniteLaw.uniformLaw (σ.A' ×ˢ B ×ˢ C)
/-- 合并给定和与局部球后左因子的熵、给定乘积与类别后右因子的熵。 -/ def sumProductEntropy : ℝ :=
  (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, localBalls P σ.n ω.1)) +
    (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
/-- 合计局部球与分类信息给定后剩余的五项条件熵。 -/ def remainingEntropy : ℝ :=
  (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => localBalls P σ.n ω.1) +
    (σ.tripleLaw B C).condEntropy (fun ω => ω.2.1) (fun ω => localBalls P σ.n ω.2.1) +
    (σ.tripleLaw B C).condEntropy (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.tripleLaw B C).condEntropy (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.tripleLaw B C).condEntropy (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
/-- 要求点对的分类同时与乘积、右因子类别及局部球相容。 -/ def IsAdmissible : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, localBalls P σ.n a = localBalls P σ.n a' → σ.F.r (a, c) (a', c))
/-- 将左因子集分成不交的两块，同时细化等价关系并提高精度。 -/ def RefinementPair : Prop := IsAdmissible P A C τ₁ ∧ (τ₂.A' = ∅ ∨ IsAdmissible P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F
/-- 按两块的基数对函数值加权平均。 -/ def weightedMean (f : RefinementState K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂
/-- 限制细分时两种熵的损失之比，并要求熵严格下降或某一位的精度增加一。 -/ def ImprovingSplit (ε : ℝ) : Prop := RefinementPair P A C σ τ₁ τ₂ ∧
  σ.sumProductEntropy P B C - weightedMean σ τ₁ τ₂ (sumProductEntropy P B C) ≤ ε * (σ.remainingEntropy P B C - weightedMean σ τ₁ τ₂ (remainingEntropy P B C)) ∧
  (weightedMean σ τ₁ τ₂ (remainingEntropy P B C) < σ.remainingEntropy P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))
/-- 在给定两个类别与乘积值后计算点对总数。 -/ def fiberSize (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)
/-- 选出至少一半情形落在小纤维中的左因子。 -/ def thinFactors (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiberSize C a p.2 < R₀)
/-- 要求有两个不同点具有相同局部球、小纤维占比受限且无法再作合格细分。 -/ def TerminalState (ε κ : ℝ) (R₀ : ℕ) : Prop := IsAdmissible P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ localBalls P σ.n a = localBalls P σ.n a') ∧
  (#(σ.thinFactors B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : RefinementState K, ¬ ImprovingSplit P A B C σ τ₁ τ₂ ε
end RefinementState
/-- 同组元素在 S 外有相同赋值，在无穷位大小相近，在 S 内有足够多的点对之商接近一。 -/ def WeightedCluster (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, signedOrder q c = signedOrder q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(signedOrder q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * signedOrder q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2
end Corollaries.SumProduct
end
end

/- P.M24412 -/
section
noncomputable section
namespace Corollaries.SumProduct.SubringOrderCond
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))
/-- 证明 signedOrder q (0 : K) = 0。 -/ theorem valuationEqWithZero : signedOrder q (0 : K) = 0 := by
  simp [signedOrder]
/-- 证明 signedOrder q (-x) = signedOrder q x。 -/ theorem valuationEqEq_6 (x : K) : signedOrder q (-x) = signedOrder q x := by
  simp [signedOrder, Valuation.map_neg]
/-- 给出 signedOrder q (x - y) 的等价表达式。 -/ theorem valuationEqEq_63 (x y : K) : signedOrder q (x - y) = signedOrder q (y - x) := by
  rw [← neg_sub, valuationEqEq_6]
/-- 给出 signedOrder q (x * y) 的等价表达式。 -/ theorem orderEq_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : signedOrder q (x * y) = signedOrder q x + signedOrder q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [signedOrder, map_mul, WithZero.log_mul hx' hy']
  ring
/-- 证明 signedOrder q x⁻¹ = -signedOrder q x。 -/ theorem orderEq (x : K) : signedOrder q x⁻¹ = -signedOrder q x := by
  simp [signedOrder, map_inv₀, WithZero.log_inv]
/-- 给出 signedOrder q (x / y) 的等价表达式。 -/ theorem valuationEqEq_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : signedOrder q (x / y) = signedOrder q x - signedOrder q y := by
  rw [div_eq_mul_inv, orderEq_2 q hx (inv_ne_zero hy), orderEq]
  ring
/-- 以 signedOrder q (x + y) 作为左端的上界。 -/ theorem minLeValEq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (signedOrder q x) (signedOrder q y) ≤ signedOrder q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [signedOrder]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)
/-- 用赋值定义 addSubgroupAux_16。 -/ def addSubgroupAux_16 (n : ℤ) : AddSubgroup K :=
  { carrier := {x | x = 0 ∨ n ≤ signedOrder q x}
    zero_mem' := Or.inl rfl
  , add_mem' := by
      intro x y hx hy
      by_cases hxy : x + y = 0
      · exact Or.inl hxy
      right
      rcases hx with hx | hx
      · subst hx
        rcases hy with hy | hy
        · simp [hy] at hxy
        · simpa using hy
      rcases hy with hy | hy
      · subst hy
        simpa using hx
      by_cases hx0 : x = 0
      · subst hx0
        simpa using hy
      by_cases hy0 : y = 0
      · subst hy0
        simpa using hx
      exact (le_min hx hy).trans (minLeValEq q hx0 hy0 hxy)
    neg_mem' := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl (by simp [hx])
      · exact Or.inr (by rw [valuationEqEq_6]; exact hx) }
/-- 证明两组条件等价。 -/ theorem addSubgroupIffValEq {n : ℤ} {x : K} : x ∈ addSubgroupAux_16 q n ↔ x = 0 ∨ n ≤ signedOrder q x := Iff.rfl
/-- 估计 addSubgroupAux_16 q n' 的上界。 -/ theorem addSubgroupBound {n n' : ℤ} (h : n ≤ n') : addSubgroupAux_16 q n' ≤ addSubgroupAux_16 q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)
/-- 证明 x * c 属于右端集合。 -/ theorem mulMemAddSubgroup {n : ℤ} {x c : K} (hx : x ∈ addSubgroupAux_16 q n) (hc : c ≠ 0) :
    x * c ∈ addSubgroupAux_16 q (n + signedOrder q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [orderEq_2 q hx0 hc]; omega)
/-- 给出 localBalls P n x q 的等价表达式。 -/ theorem addSubgroupEq_5 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : localBalls P n x q = {y | y - x ∈ addSubgroupAux_16 q (n q)} := by
  ext y
  simp [localBalls, hq, addSubgroupIffValEq, sub_eq_zero]
/-- 证明两组条件等价。 -/ theorem addSubgroupIff_5 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : localBalls P n x q = localBalls P n y q ↔ x - y ∈ addSubgroupAux_16 q (n q) := by
  rw [addSubgroupEq_5 q n x hq, addSubgroupEq_5 q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ addSubgroupAux_16 q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (addSubgroupAux_16 q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (addSubgroupAux_16 q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this
/-- 估计 k - signedOrder q c₀ 的上界。 -/ theorem valuationEqBound_10 {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ signedOrder q (c₁ - c₀)) : k - signedOrder q c₀ ≤ signedOrder q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, valuationEqEq_2 q hsub h₀]
  omega
end Corollaries.SumProduct.SubringOrderCond
end
end

/- P.M44052 -/
section
noncomputable section
namespace Corollaries.SumProduct.UnionSdiffOfSubsetATheory
open Finset NumberField IsDedekindDomain
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)
/-- 逐点证明 localBalls P n a = localBalls P n a'。 -/ theorem corollariesSumProductEq {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : localBalls P n' a = localBalls P n' a') : localBalls P n a = localBalls P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [SubringOrderCond.addSubgroupIff_5 q n a a' hq]
    have h' := congrFun h q
    rw [SubringOrderCond.addSubgroupIff_5 q n' a a' hq] at h'
    exact SubringOrderCond.addSubgroupBound q (hn q) h'
  · simp [localBalls, hq]
/-- 证明关于 aLam 的条件。 -/ theorem aLam (σ : RefinementState K) (hσ : σ.IsAdmissible P A C) {A'' : Finset K} (hA : A'' ⊆ σ.A') (hNeA : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : RefinementState K).IsAdmissible P A C := by
  obtain ⟨hsub, _, hF, hF₂, arithmeticCond_168⟩ := hσ
  refine ⟨hA.trans hsub, hNeA, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact arithmeticCond_168 a (hA ha) a' (hA ha') c hc (corollariesSumProductEq P hn h)
/-- 证明条件 RefinementPair。 -/ theorem updateLam (σ : RefinementState K) (hσ : σ.IsAdmissible P A C) (q : HeightOneSpectrum (𝓞 K)) (τ₂ : RefinementState K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    RefinementState.RefinementPair P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨aLam P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩
/-- 证明条件 RefinementPair。 -/ theorem lamAux_52 (σ : RefinementState K) (hσ : σ.IsAdmissible P A C) {A₁ : Finset K} (hA : A₁ ⊆ σ.A') (hNeA : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    RefinementState.RefinementPair P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨aLam P A C σ hσ hA hNeA hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (aLam P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
end Corollaries.SumProduct.UnionSdiffOfSubsetATheory
end
end

/- P.M72997 -/
section
noncomputable section
namespace Corollaries.SumProduct.MulNonposOfNonnegOfNonposCardPosTheory
open Finset NumberField IsDedekindDomain
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
/-- 化简左端为 f τ₁。 -/ theorem cardPosNeEq (σ τ₁ τ₂ : RefinementState K) (f : RefinementState K → ℝ) (h₁ : τ₁.A' = σ.A') (hNeA : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : RefinementState.weightedMean σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast hNeA.card_pos.ne'
  simp [RefinementState.weightedMean, h₁, h₂, hc]
/-- 反证得给定的积界。 -/ theorem mulLeLog_11 (σ τ₁ τ₂ : RefinementState K) (ε : ℝ) (hε : 0 ≤ ε) (hs : RefinementState.RefinementPair P A C σ τ₁ τ₂)
    (hnc : ¬ RefinementState.ImprovingSplit P A B C σ τ₁ τ₂ ε)
    (hLogNonneg_2 : 0 ≤ σ.sumProductEntropy P B C - RefinementState.weightedMean σ τ₁ τ₂ (RefinementState.sumProductEntropy P B C)) :
    ε * (σ.remainingEntropy P B C - RefinementState.weightedMean σ τ₁ τ₂ (RefinementState.remainingEntropy P B C)) ≤
      σ.sumProductEntropy P B C - RefinementState.weightedMean σ τ₁ τ₂ (RefinementState.sumProductEntropy P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : RefinementState.weightedMean σ τ₁ τ₂ (RefinementState.remainingEntropy P B C) < σ.remainingEntropy P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.remainingEntropy P B C - RefinementState.weightedMean σ τ₁ τ₂ (RefinementState.remainingEntropy P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith
/-- 证明给定的积界。 -/ theorem updateLtLog (σ : RefinementState K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.TerminalState P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.remainingEntropy P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : RefinementState K).remainingEntropy P B C) <
      σ.sumProductEntropy P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : RefinementState K).sumProductEntropy P B C := by
  set τ₁ : RefinementState K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : RefinementState K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have hvAux := hσ.1
  have hs : RefinementState.RefinementPair P A C σ τ₁ τ₂ :=
    UnionSdiffOfSubsetATheory.updateLam P A C σ hvAux q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : RefinementState K → ℝ, RefinementState.weightedMean σ τ₁ τ₂ f = f τ₁ := fun f =>
    cardPosNeEq σ τ₁ τ₂ f rfl hvAux.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
end Corollaries.SumProduct.MulNonposOfNonnegOfNonposCardPosTheory
end
end

/- P.M90108 -/
section
noncomputable section
namespace Corollaries.SumProduct.SndSwapFstSwapTheory
open Finset Real
open scoped Classical
variable {Ω Ω' Ω₁ Ω₂ carrierAux_26 α β : Type}
/-- 给出 μ.entropyOf X 的等价表达式。 -/ theorem negMulLogEq_2 (μ : FiniteLaw Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.entropyOf X = ∑ x ∈ s, negMulLog (μ.massOf fun ω => X ω = x) := by
  unfold FiniteLaw.entropyOf
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [FiniteLaw.massOf, hempty]
/-- 证明 μ.entropyOf X = ν.entropyOf Y。 -/ theorem subsetUnionLeftSuppEq (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.massOf fun ω => E (X ω)) = ν.massOf fun ω => E (Y ω)) : μ.entropyOf X = ν.entropyOf Y := by
  rw [negMulLogEq_2 μ X (subset_union_left (s₂ := ν.supp.image Y)),
    negMulLogEq_2 ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]
/-- 证明 μ.condEntropy X Y = ν.condEntropy X' Y'。 -/ theorem unfoldMatrixEq (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.massOf fun ω => E (X ω, Y ω)) = ν.massOf fun ω => E (X' ω, Y' ω)) :
    μ.condEntropy X Y = ν.condEntropy X' Y' := by
  unfold FiniteLaw.condEntropy
  rw [subsetUnionLeftSuppEq μ ν _ _ fun E => h E, subsetUnionLeftSuppEq μ ν Y Y' fun E => h fun p => E p.2]
/-- 给出 (FiniteLaw.uniformLaw s).massOf E 的等价表达式。 -/ theorem matrixEqFilter (s : Finset Ω) (E : Ω → Prop) :
    (FiniteLaw.uniformLaw s).massOf E = #(s.filter E) / #s := by
  simp [FiniteLaw.massOf, FiniteLaw.uniformLaw, div_eq_mul_inv]
/-- 证明含基数的等式。 -/ theorem matrixEqFilter_2 (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((FiniteLaw.uniformLaw A).productLaw (FiniteLaw.uniformLaw B)).massOf E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [FiniteLaw.massOf, FiniteLaw.productLaw, FiniteLaw.uniformLaw, div_eq_mul_inv, mul_comm]
/-- 证明含给定参数的等式。 -/ theorem matrixEq_564 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierAux_26) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).massOf (fun ω => E (ω.1, ω.2.1)) = ((FiniteLaw.uniformLaw A).productLaw (FiniteLaw.uniformLaw B)).massOf E := by
  rw [matrixEqFilter, matrixEqFilter_2]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hC0Aux : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ hC0Aux]
/-- 化简左端为 μ.massOf E。 -/ theorem unfoldMatrixGt_3 {γ : Type} (μ : FiniteLaw Ω) (W : Ω → γ) (hμ : μ.IsProbability) (E : Ω → Prop) :
    ((μ.fiberPairLaw W).massOf fun x => E x.1) = μ.massOf E := by
  unfold FiniteLaw.massOf FiniteLaw.fiberPairLaw
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.massOf fun ω => W ω = W ω₁ with hSpanEq
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [hSpanEq, FiniteLaw.massOf, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.massOf (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [hSpanEq]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]
/-- 化简左端为 μ.massOf E。 -/ theorem unfoldMatrixGt_5 {γ : Type} (μ : FiniteLaw Ω) (W : Ω → γ) (hμ : μ.IsProbability) (E : Ω → Prop) :
    ((μ.fiberPairLaw W).massOf fun x => E x.2) = μ.massOf E := by
  rw [← unfoldMatrixGt_3 μ W hμ E]
  unfold FiniteLaw.massOf FiniteLaw.fiberPairLaw
  simp only
  rw [filter_filter, filter_filter]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter] at hx
    simp only [Prod.fst_swap, Prod.snd_swap, hx.2.1]
    ring
end Corollaries.SumProduct.SndSwapFstSwapTheory
end
end

/- P.M16439 -/
section
noncomputable section
namespace Corollaries.SumProduct.DecideEqFalseIffNotNegMulLogMulTheory
open Finset Real
open scoped Classical
variable {Ω α : Type}
/-- 证明关于基数的条件。 -/ theorem matrixEq_959 (s t : Finset Ω) (htsAux : t ⊆ s) (Z : Ω → α) (z : α) :
    (FiniteLaw.uniformLaw s).massOf (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (FiniteLaw.uniformLaw t).massOf fun ω => Z ω = z := by
  rw [SndSwapFstSwapTheory.matrixEqFilter, SndSwapFstSwapTheory.matrixEqFilter]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨htsAux h.1, h.2, h.1⟩⟩
/-- 化简左端为 1。 -/ theorem matrixEqOne_121 (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (FiniteLaw.uniformLaw t).massOf (fun ω => Z ω = z) = 1 := by
  simp only [SndSwapFstSwapTheory.matrixEqFilter, ← sum_div]
  have hmapAux : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise hmapAux).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]
/-- 证明含熵的等式。 -/ theorem matrixEq_988 (s t : Finset Ω) (htsAux : t ⊆ s) (Z : Ω → α) :
    (FiniteLaw.uniformLaw s).entropyOf (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (FiniteLaw.uniformLaw t).entropyOf Z + (#(s \ t) / #s : ℝ) * (FiniteLaw.uniformLaw (s \ t)).entropyOf Z +
        (FiniteLaw.uniformLaw s).entropyOf (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [SndSwapFstSwapTheory.negMulLogEq_2 _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    SndSwapFstSwapTheory.negMulLogEq_2 (FiniteLaw.uniformLaw s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((FiniteLaw.uniformLaw s).massOf fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (FiniteLaw.uniformLaw t).massOf fun ω => Z ω = z := by
    intro z
    rw [← matrixEq_959 s t htsAux Z z]
    unfold FiniteLaw.massOf
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((FiniteLaw.uniformLaw s).massOf fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (FiniteLaw.uniformLaw (s \ t)).massOf fun ω => Z ω = z := by
    intro z
    rw [← matrixEq_959 s (s \ t) hdiff Z z]
    unfold FiniteLaw.massOf
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, FiniteLaw.uniformLaw, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have hIT : ((FiniteLaw.uniformLaw s).massOf fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [SndSwapFstSwapTheory.matrixEqFilter]
    simp only [decide_eq_true_eq]
    have hfil : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨htsAux h, h⟩⟩
    rw [hfil]
  have hENNRealBound : ((FiniteLaw.uniformLaw s).massOf fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [SndSwapFstSwapTheory.matrixEqFilter]
    simp only [decide_eq_false_iff_not]
    have hfil : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [hfil]
  have nonnegativeLeMax : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (FiniteLaw.uniformLaw u).massOf fun ω => Z ω = z) =
      (#u / #s : ℝ) * (FiniteLaw.uniformLaw u).entropyOf Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have hMatrixEqImageSubsetImage : (FiniteLaw.uniformLaw u).supp.image Z ⊆ S := image_subset_image hus
    rw [SndSwapFstSwapTheory.negMulLogEq_2 _ _ hMatrixEqImageSubsetImage, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [matrixEqOne_121 u hu Z hMatrixEqImageSubsetImage, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, hIT, hENNRealBound]
  rw [sum_add_distrib, nonnegativeLeMax t htsAux, nonnegativeLeMax (s \ t) hdiff]
  ring
/-- 化简左端为 μ.entropyOf X。 -/ theorem unfoldMatrixGt_2 {β : Type} (μ : FiniteLaw Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.entropyOf (fun ω => f (X ω)) = μ.entropyOf X := by
  rw [SndSwapFstSwapTheory.negMulLogEq_2 μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    SndSwapFstSwapTheory.negMulLogEq_2 μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold FiniteLaw.massOf
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy
/-- 证明含条件熵的等式。 -/ theorem matrixEq_789 {β : Type} (s t : Finset Ω) (htsAux : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (FiniteLaw.uniformLaw s).condEntropy X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (FiniteLaw.uniformLaw t).condEntropy X Y + (#(s \ t) / #s : ℝ) * (FiniteLaw.uniformLaw (s \ t)).condEntropy X Y := by
  unfold FiniteLaw.condEntropy
  have hassoc : (FiniteLaw.uniformLaw s).entropyOf (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (FiniteLaw.uniformLaw s).entropyOf (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := unfoldMatrixGt_2 (FiniteLaw.uniformLaw s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [hassoc, matrixEq_988 s t htsAux (fun ω => (X ω, Y ω)), matrixEq_988 s t htsAux Y]
  ring
end Corollaries.SumProduct.DecideEqFalseIffNotNegMulLogMulTheory
end
end

/- P.M05842 -/
section
noncomputable section
namespace Corollaries.SumProduct.DivLtDivOfPosLeftNatAbsEqNatAbsIffTheory
open Finset Real
open scoped Classical
variable {Ω : Type}
/-- 证明 ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 - r)。 -/ theorem natAbsLeSub (s : Finset ℤ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 - r) := by
  have hExp4 : ∀ t : Finset ℕ, ∑ n ∈ t, r ^ n ≤ 1 / (1 - r) := by
    intro t
    rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum t fun n _ => pow_nonneg h0 n
  have nonnegativeLeMax : ∀ t : Finset ℤ, (∀ j ∈ t, 0 ≤ j) ∨ (∀ j ∈ t, j < 0) →
      ∑ j ∈ t, r ^ j.natAbs ≤ 1 / (1 - r) := by
    intro t ht
    have hinj : ∀ x ∈ t, ∀ y ∈ t, x.natAbs = y.natAbs → x = y := by
      intro x hx y hy hxy
      rcases Int.natAbs_eq_natAbs_iff.1 hxy with h | h
      · exact h
      · rcases ht with ht | ht
        · have := ht x hx; have := ht y hy; omega
        · have := ht x hx; have := ht y hy; omega
    rw [← sum_image hinj]
    exact hExp4 _
  rw [← sum_filter_add_sum_filter_not s (fun j => 0 ≤ j)]
  have h2 : (2 : ℝ) / (1 - r) = 1 / (1 - r) + 1 / (1 - r) := by ring
  rw [h2]
  refine add_le_add (nonnegativeLeMax _ (Or.inl fun j hj => (mem_filter.1 hj).2)) (nonnegativeLeMax _ (Or.inr fun j hj => ?_))
  exact lt_of_not_ge (mem_filter.1 hj).2
/-- 证明 negMulLog p ≤ -p * Real.log q + (q - p)。 -/ theorem negMulLogLeLog_3 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) : negMulLog p ≤ -p * Real.log q + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h' : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp.le
  have hqp : p * (q / p - 1) = q - p := by field_simp
  rw [negMulLog]
  nlinarith [h', hqp]
/-- 将左端的期望写成右端的有限和。 -/ theorem suppEq_17 (μ : FiniteLaw Ω) (J : Ω → ℤ) (f : ℤ → ℝ) :
    μ.meanOf (fun ω => f (J ω)) = ∑ j ∈ μ.supp.image J, (μ.massOf fun ω => J ω = j) * f j := by
  unfold FiniteLaw.meanOf FiniteLaw.massOf
  rw [← sum_fiberwise_of_maps_to (g := J) (t := μ.supp.image J) fun ω hω => mem_image_of_mem J hω]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr (by ext; simp) fun ω hω => ?_
  simp only [mem_filter] at hω
  simp only [hω.2]
/-- 估计 μ.entropyOf J 的上界。 -/ theorem oneLeTrace (μ : FiniteLaw Ω) (J : Ω → ℤ) (hμ : μ.IsProbability) :
    μ.entropyOf J ≤ 3 + Real.log (1 + μ.meanOf fun ω => |(J ω : ℝ)|) := by
  set M := μ.meanOf fun ω => |(J ω : ℝ)| with hM
  have hM0Aux : 0 ≤ M := sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
  set r : ℝ := (M + 1) / (M + 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  set q : ℤ → ℝ := fun j => r ^ j.natAbs / (2 * (M + 2)) with hq
  have hCastPos : ∀ j, 0 < q j := fun j => by positivity
  set s := μ.supp.image J
  set p : ℤ → ℝ := fun j => μ.massOf fun ω => J ω = j with hp
  have hp0 : ∀ j, 0 ≤ p j := fun j => sum_nonneg fun ω _ => hμ.1 ω
  have he1 : μ.meanOf (fun _ => (1 : ℝ)) = 1 := by
    simp only [FiniteLaw.meanOf, mul_one]
    exact hμ.2
  have hRadicalEqBy : ∑ j ∈ s, p j = 1 := by
    rw [← he1, suppEq_17 μ J (fun _ => 1)]
    simp only [mul_one]
    rfl
  have hSumEqBy_7 : ∑ j ∈ s, q j ≤ 1 := by
    rw [hq, ← sum_div, div_le_one (by positivity)]
    have := natAbsLeSub s hr0.le hr1
    have h1r : 1 - r = 1 / (M + 2) := by rw [hr]; field_simp; ring
    rw [h1r] at this
    calc ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 / (M + 2)) := this
      _ = 2 * (M + 2) := by field_simp
  have logAux_150 : ∀ j, -Real.log (q j) = Real.log (2 * (M + 2)) + |(j : ℝ)| * Real.log (1 / r) := by
    intro j
    rw [hq]
    dsimp only
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv,
      Nat.cast_natAbs, Int.cast_abs]
    ring
  have hLogEqBy_249 : μ.entropyOf J ≤ ∑ j ∈ s, p j * (-Real.log (q j)) := by
    rw [SndSwapFstSwapTheory.negMulLogEq_2 μ J (s := s) fun x hx => by simpa [s] using hx]
    calc ∑ j ∈ s, negMulLog (p j) ≤ ∑ j ∈ s, (-p j * Real.log (q j) + (q j - p j)) :=
          sum_le_sum fun j _ => negMulLogLeLog_3 _ _ (hp0 j) (hCastPos j)
      _ = ∑ j ∈ s, p j * (-Real.log (q j)) + (∑ j ∈ s, q j - ∑ j ∈ s, p j) := by
          rw [sum_add_distrib, sum_sub_distrib]
          congr 1
          exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by linarith
  have spanUniv_33 : ∑ j ∈ s, p j * (-Real.log (q j)) = Real.log (2 * (M + 2)) + M * Real.log (1 / r) := by
    simp only [logAux_150, mul_add, sum_add_distrib, ← sum_mul, hRadicalEqBy, one_mul]
    congr 1
    rw [hM, suppEq_17 μ J (fun j => |(j : ℝ)|), sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hLogEqBy_211 : Real.log (1 / r) ≤ 1 / (M + 1) := by
    have : 1 / r = (M + 2) / (M + 1) := by rw [hr]; field_simp
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < (M + 2) / (M + 1) by positivity)
    have h' : (M + 2) / (M + 1) - 1 = 1 / (M + 1) := by field_simp; ring
    linarith
  have hLogEqBy_308 : M * Real.log (1 / r) ≤ 1 := by
    calc M * Real.log (1 / r) ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hLogEqBy_211 hM0Aux
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hLog3 : Real.log (2 * (M + 2)) ≤ 2 + Real.log (1 + M) := by
    have h4 : 2 * (M + 2) ≤ 4 * (1 + M) := by linarith
    have := Real.log_le_log (by positivity) h4
    have e4 : Real.log (4 * (1 + M)) = Real.log 4 + Real.log (1 + M) :=
      Real.log_mul (by norm_num) (by positivity)
    have hltAux : Real.log 4 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
      rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have : 4 / Real.exp 1 < 4 / 2.7 := div_lt_div_of_pos_left (by norm_num) (by norm_num) he
      linarith
    linarith
  linarith [hLogEqBy_249, spanUniv_33]
end Corollaries.SumProduct.DivLtDivOfPosLeftNatAbsEqNatAbsIffTheory
end
end

/- P.M56770 -/
section
noncomputable section
namespace Corollaries.SumProduct.SqSumDivLeSumSqDivMonotoneFilterTheory
open Finset
open scoped Classical
variable {Ω α γ : Type}
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  sum_nonneg fun ω _ => hμ.1 ω
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma unfoldMatrixLe {μ : FiniteLaw Ω} (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ hω => h ω hω) fun ω _ _ => hμ.1 ω
/-- 给出 μ.massOf E 的等价表达式。 -/ private lemma suppEq_10 (μ : FiniteLaw Ω) (E : Ω → Prop) :
    μ.massOf E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  simp [FiniteLaw.massOf, sum_filter]
/-- 给出 μ.massOf E 的等价表达式。 -/ private lemma suppEq_18 (μ : FiniteLaw Ω) (W : Ω → γ) (E : Ω → Prop) :
    μ.massOf E = ∑ w ∈ μ.supp.image W, μ.massOf (fun ω => W ω = w ∧ E ω) := by
  have hmapAux : ∀ ω ∈ μ.supp.filter E, W ω ∈ μ.supp.image W :=
    fun ω hω => mem_image_of_mem W (mem_filter.1 hω).1
  unfold FiniteLaw.massOf
  rw [← sum_fiberwise_of_maps_to hmapAux]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter]
  exact sum_congr (by ext ω; simp [and_comm]) fun _ _ => rfl
/-- 证明所列各项幂条件。 -/ theorem powEq_306 (μ : FiniteLaw Ω) (W : Ω → γ) (T : Ω → α) (τ : γ → α) (G : γ → Prop) {κ : ℝ}
    (hμ : μ.IsProbability) (hκ : 0 ≤ κ) (h : κ ≤ μ.massOf fun ω => T ω = τ (W ω) ∧ G (W ω)) :
    κ ^ 2 ≤ (μ.fiberPairLaw W).massOf fun x => T x.1 = T x.2 ∧ G (W x.1) := by
  set good : Ω → Prop := fun ω => T ω = τ (W ω) ∧ G (W ω) with hgood
  set p : γ → ℝ := fun w => μ.massOf fun ω => W ω = w with hp
  set a : γ → ℝ := fun w => μ.massOf fun ω => W ω = w ∧ good ω with ha
  set ratIm := μ.supp.image W with himgAux
  have hsum : μ.massOf good = ∑ w ∈ ratIm, a w := suppEq_18 μ W good
  have honeA : ∑ w ∈ ratIm, p w = 1 := by
    have := suppEq_18 μ W (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    simpa [FiniteLaw.massOf] using hμ.2
  have ha0 : ∀ w, 0 ≤ a w := fun w => valueNonneg_44 hμ _
  have hap : ∀ w, a w ≤ p w := fun w => unfoldMatrixLe hμ fun ω hω => hω.1
  have hElim3 : ∑ w ∈ ratIm, a w ^ 2 / p w ≤ (μ.fiberPairLaw W).massOf fun x => T x.1 = T x.2 ∧ G (W x.1) := by
    have hsub : ∑ x ∈ (μ.supp ×ˢ μ.supp).filter (fun x => good x.1 ∧ good x.2 ∧ W x.1 = W x.2),
          μ.w x.1 * μ.w x.2 / p (W x.1) ≤ (μ.fiberPairLaw W).massOf fun x => T x.1 = T x.2 ∧ G (W x.1) := by
      unfold FiniteLaw.massOf FiniteLaw.fiberPairLaw
      simp only
      rw [filter_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        simp only [mem_filter, hgood] at hx ⊢
        obtain ⟨hx0, ⟨h1, g1⟩, ⟨h2, _⟩, hW⟩ := hx
        exact ⟨hx0, hW, by rw [h1, h2, hW], g1⟩
      · intro x _ _
        exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (valueNonneg_44 hμ _)
    refine le_trans (le_of_eq ?_) hsub
    rw [sum_filter, sum_product]
    have hinAux : ∀ ω₁ ∈ μ.supp, (∑ ω₂ ∈ μ.supp, if good (ω₁, ω₂).1 ∧ good (ω₁, ω₂).2 ∧ W (ω₁, ω₂).1 = W (ω₁, ω₂).2
        then μ.w (ω₁, ω₂).1 * μ.w (ω₁, ω₂).2 / p (W (ω₁, ω₂).1) else 0)
        = if good ω₁ then μ.w ω₁ / p (W ω₁) * a (W ω₁) else 0 := by
      intro ω₁ _
      by_cases hg : good ω₁
      · simp only [hg, true_and, ite_true]
        rw [ha]
        dsimp only
        rw [suppEq_10, mul_sum]
        refine sum_congr rfl fun ω₂ _ => ?_
        by_cases h2 : good ω₂ ∧ W ω₁ = W ω₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.2.symm, h2.1⟩)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false fun h' => h2 ⟨h'.2, h'.1.symm⟩), mul_zero]
      · simp [hg]
    rw [sum_congr rfl hinAux]
    have hmapAux : ∀ ω ∈ μ.supp, W ω ∈ ratIm := fun ω hω => mem_image_of_mem W hω
    rw [← sum_fiberwise_of_maps_to hmapAux]
    refine sum_congr rfl fun w _ => ?_
    have hSLeUniv : ∀ ω ∈ μ.supp.filter (fun ω => W ω = w),
        (if good ω then μ.w ω / p (W ω) * a (W ω) else 0) = (if good ω then μ.w ω else 0) * (a w / p w) := by
      intro ω hω
      have hw := (mem_filter.1 hω).2
      split_ifs
      · rw [hw]
        ring
      · ring
    rw [sum_congr rfl hSLeUniv, ← sum_mul]
    have hfaAux : ∑ ω ∈ μ.supp.filter (fun ω => W ω = w), (if good ω then μ.w ω else 0) = a w := by
      rw [sum_filter, ha]
      dsimp only
      rw [suppEq_10]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : W ω = w <;> by_cases h2 : good ω <;> simp [h1, h2]
    rw [hfaAux]
    ring
  set S := ratIm.filter fun w => 0 < p w with hS
  have hzeroA : ∀ w ∈ ratIm, w ∉ S → a w = 0 := by
    intro w hw hwS
    have hAevalEqPow : p w ≤ 0 := by
      by_contra hc
      exact hwS (mem_filter.2 ⟨hw, lt_of_not_ge hc⟩)
    exact le_antisymm ((hap w).trans hAevalEqPow) (ha0 w)
  have hFinitePlaceEqLog : ∑ w ∈ ratIm, a w = ∑ w ∈ S, a w := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun w hw => ?_
    split_ifs with hAevalEqPow
    · rfl
    · exact hzeroA w hw (fun hwS => hAevalEqPow (mem_filter.1 hwS).2)
  have hSqrtEqMulSelfSqrt_2 : ∑ w ∈ S, a w ^ 2 / p w ≤ ∑ w ∈ ratIm, a w ^ 2 / p w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => div_nonneg (sq_nonneg _) (valueNonneg_44 hμ _)
  have hpS : ∑ w ∈ S, p w ≤ 1 := honeA ▸
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => valueNonneg_44 hμ _
  have hIntermediateFieldEqTop_4 : κ ≤ ∑ w ∈ S, a w := h.trans (hsum.trans hFinitePlaceEqLog).le
  have hcs : (∑ w ∈ S, a w) ^ 2 ≤ ∑ w ∈ S, a w ^ 2 / p w := by
    rcases S.eq_empty_or_nonempty with hSe | hSneImpl
    · simp [hSe]
    have hpos : 0 < ∑ w ∈ S, p w := sum_pos (fun w hw => (mem_filter.1 hw).2) hSneImpl
    have := sq_sum_div_le_sum_sq_div S a (g := p) fun w hw => (mem_filter.1 hw).2
    calc (∑ w ∈ S, a w) ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 / ∑ w ∈ S, p w :=
          le_div_self (sq_nonneg _) hpos hpS
      _ ≤ _ := this
  calc κ ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 := pow_le_pow_left₀ hκ hIntermediateFieldEqTop_4 2
    _ ≤ _ := hcs.trans (hSqrtEqMulSelfSqrt_2.trans hElim3)
end Corollaries.SumProduct.SqSumDivLeSumSqDivMonotoneFilterTheory
end
end

/- P.M07784 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumEqZeroIffOfNonposSumProductTheory
open Finset
open scoped Classical
variable {Ω₁ Ω₂ : Type}
/-- 给出 (μ₁.productLaw μ₂).massOf E 的等价表达式。 -/ theorem suppEq_6 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.productLaw μ₂).massOf E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.massOf fun ω₁ => E (ω₁, ω₂) := by
  unfold FiniteLaw.massOf FiniteLaw.productLaw
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring
/-- 选取满足所列不等式的 ω₂。 -/ theorem existsSupp_2 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₂ : μ₂.IsProbability) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.productLaw μ₂).massOf E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.massOf fun ω₁ => E (ω₁, ω₂) := by
  by_contra hNeA
  push Not at hNeA
  rw [suppEq_6] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.massOf fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [hNeA ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.massOf fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.massOf fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have hzeroA := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [hNeA ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (hzeroA ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [hNeA ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this
end Corollaries.SumProduct.SumEqZeroIffOfNonposSumProductTheory
end
end

/- P.M67009 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumNbijMemProductTheory
open Finset
open scoped Classical
variable {Ω₁ Ω₂ carrierAux_26 γ : Type}
/-- 由 1 构造 inlBd2。 -/ def inlBd2 (x : (Ω₁ × Ω₂ × carrierAux_26) × (Ω₁ × Ω₂ × carrierAux_26)) : (Ω₁ × Ω₂ × carrierAux_26) × (Ω₁ × Ω₂ × carrierAux_26) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))
/-- 由定义得 inlBd2 (inlBd2 x) = x。 -/ theorem inlBoundEqX (x : (Ω₁ × Ω₂ × carrierAux_26) × (Ω₁ × Ω₂ × carrierAux_26)) : inlBd2 (inlBd2 x) = x := rfl
/-- 证明含给定参数的等式。 -/ theorem matrixEq_608 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierAux_26) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × carrierAux_26) × (Ω₁ × Ω₂ × carrierAux_26) → Prop) :
    ((FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).fiberPairLaw fun ω => W (ω.1, ω.2.1)).massOf (fun x => E (inlBd2 x)) =
      ((FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).fiberPairLaw fun ω => W (ω.1, ω.2.1)).massOf E := by
  unfold FiniteLaw.massOf FiniteLaw.fiberPairLaw
  refine sum_nbij' inlBd2 inlBd2 ?_ ?_ (fun x _ => inlBoundEqX x) (fun x _ => inlBoundEqX x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, FiniteLaw.uniformLaw, inlBd2] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, FiniteLaw.uniformLaw, inlBd2] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [inlBd2, FiniteLaw.uniformLaw, hx.1.2]
end Corollaries.SumProduct.SumNbijMemProductTheory
end
end

/- P.M48111 -/
section
noncomputable section
namespace Corollaries.SumProduct.AndFalseSumNbijTheory
open Finset
open scoped Classical
variable {Ω₁ Ω₂ carrierAux_26 γ : Type}
/-- 给出有限和的等价表达式。 -/ theorem matrixEqFilter_3 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierAux_26) (W : Ω₁ × Ω₂ → γ)
    (f : (Ω₁ × Ω₂ × carrierAux_26) × (Ω₁ × Ω₂ × carrierAux_26) → ℝ) :
    ∑ x ∈ ((FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).fiberPairLaw fun ω => W (ω.1, ω.2.1)).supp, f x =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) := by
  have hr : (∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c'))) =
      ∑ y ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2) ×ˢ (C ×ˢ C),
        f ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2)) := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => by rw [sum_product]
  rw [hr]
  refine sum_nbij' (fun x => (((x.1.1, x.1.2.1), (x.2.1, x.2.2.1)), (x.1.2.2, x.2.2.2)))
    (fun y => ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro x hx
    simp only [FiniteLaw.fiberPairLaw, FiniteLaw.uniformLaw, mem_filter, mem_product] at hx ⊢
    tauto
  · intro y hy
    simp only [FiniteLaw.fiberPairLaw, FiniteLaw.uniformLaw, mem_filter, mem_product] at hy ⊢
    tauto
/-- 证明给定的积界。 -/ theorem matrixBound_186 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierAux_26) (W : Ω₁ × Ω₂ → γ)
    (G : Ω₁ → Ω₂ → Ω₁ → Ω₂ → Prop) (H : Ω₁ → carrierAux_26 → Prop) (good : Ω₁ → Prop)
    (hgood : ∀ a, good a → (#C : ℝ) ≤ 2 * #(C.filter (H a))) :
    ((FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).fiberPairLaw fun ω => W (ω.1, ω.2.1)).massOf
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ good x.1.1) ≤
      2 * ((FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).fiberPairLaw fun ω => W (ω.1, ω.2.1)).massOf
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ H x.1.1 x.1.2.2) := by
  set ν := (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).fiberPairLaw fun ω => W (ω.1, ω.2.1) with hν
  set wt : Ω₁ × Ω₂ → ℝ := fun p => (1 / #(A ×ˢ B ×ˢ C) * (1 / #(A ×ˢ B ×ˢ C))) /
    (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).massOf (fun ω => W (ω.1, ω.2.1) = W p) with hwt
  have hValueNonneg_64 : ∀ p, 0 ≤ wt p := fun p => div_nonneg (by positivity)
    (sum_nonneg fun _ _ => by simp only [FiniteLaw.uniformLaw]; positivity)
  have hw : ∀ x, ν.w x = wt (x.1.1, x.1.2.1) := fun x => rfl
  have hIsProbabilityMeasureEqUnfold : ∀ E : (Ω₁ × Ω₂ × carrierAux_26) × (Ω₁ × Ω₂ × carrierAux_26) → Prop, ν.massOf E =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        if E ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) then wt p.1 else 0 := by
    intro E
    rw [FiniteLaw.massOf, sum_filter, hν, matrixEqFilter_3]
    rfl
  rw [hIsProbabilityMeasureEqUnfold, hIsProbabilityMeasureEqUnfold, mul_sum]
  refine sum_le_sum fun p _ => ?_
  dsimp only
  by_cases hG : G p.1.1 p.1.2 p.2.1 p.2.2
  · by_cases hg : good p.1.1
    · simp only [hG, hg, true_and, and_self, ite_true, sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
      have := hgood _ hg
      have h0 := hValueNonneg_64 p.1
      have hc : (0 : ℝ) ≤ #C := by positivity
      nlinarith [mul_nonneg hc h0]
    · simp only [hG, hg, and_false, ite_false, sum_const_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [hValueNonneg_64])
  · simp [hG]
end Corollaries.SumProduct.AndFalseSumNbijTheory
end
end

/- P.M96991 -/
section
noncomputable section
namespace Corollaries.SumProduct.FilterFilterNegMulLogTheory
open Finset Real
open scoped Classical
variable {Ω Ω₁ Ω₂ α β : Type}
/-- 证明关于有限和的条件。 -/ theorem imageEqSum_2 (s : Finset Ω) (w : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a ∈ s.image X, g a * ∑ ω ∈ s with X ω = a, w ω = ∑ ω ∈ s, w ω * g (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X) (fun ω hω => Finset.mem_image_of_mem X hω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.mp hω).2, mul_comm]
/-- 给出 μ.entropyOf X 的等价表达式。 -/ theorem suppEq_13 (μ : FiniteLaw Ω) (X : Ω → α) :
    μ.entropyOf X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.massOf fun ω' => X ω' = X ω) := by
  rw [FiniteLaw.entropyOf, ← imageEqSum_2 μ.supp μ.w X (fun a => -Real.log (μ.massOf fun ω' => X ω' = a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog, FiniteLaw.massOf]
  ring
/-- 给出 μ.condEntropy X Y 的等价表达式。 -/ theorem suppEq_5 (μ : FiniteLaw Ω) (X : Ω → α) (Y : Ω → β) :
    μ.condEntropy X Y = ∑ ω ∈ μ.supp, μ.w ω *
      (Real.log (μ.massOf fun ω' => Y ω' = Y ω) - Real.log (μ.massOf fun ω' => X ω' = X ω ∧ Y ω' = Y ω)) := by
  rw [FiniteLaw.condEntropy, suppEq_13, suppEq_13, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  ring
/-- 估计 μ.condEntropy X Y 的上界。 -/ theorem suppBound_6 (μ : FiniteLaw Ω) (X : Ω → α) (Y : Ω → β) (Q : α → Ω → ℝ) (hμ : μ.IsProbability)
    (hQ : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → ∀ a, Q a ω = Q a ω')
    (houseNonneg : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω)
    (hsum : ∀ ω ∈ μ.supp, ∑ a ∈ (μ.supp.filter fun ω' => Y ω' = Y ω).image X, Q a ω ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω) :
    μ.condEntropy X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := by
  have hw := hμ.1
  set pYA : Ω → ℝ := fun ω => μ.massOf fun ω' => Y ω' = Y ω with hSubLeMul
  set arithmeticOrder_17 : Ω → ℝ := fun ω => μ.massOf fun ω' => X ω' = X ω ∧ Y ω' = Y ω with arithmeticOrder_16
  have hptAux : ∀ ω ∈ μ.supp, μ.w ω * (Real.log (pYA ω) - Real.log (arithmeticOrder_17 ω)) ≤
      μ.w ω * -Real.log (Q (X ω) ω) + (μ.w ω * (Q (X ω) ω * pYA ω / arithmeticOrder_17 ω) - μ.w ω) := by
    intro ω hω
    rcases (hw ω).eq_or_lt with h0 | hwp
    · rw [← h0]; simp
    have h1 : 0 < arithmeticOrder_17 ω := lt_of_lt_of_le hwp
      (Finset.single_le_sum (f := μ.w) (fun i _ => hw i) (by simp [hω]))
    have h2 : arithmeticOrder_17 ω ≤ pYA ω := Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω' h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) (fun i _ _ => hw i)
    have h3 := hpos ω hω hwp
    have ht : 0 < Q (X ω) ω * pYA ω / arithmeticOrder_17 ω := div_pos (mul_pos h3 (h1.trans_le h2)) h1
    have hl := Real.log_le_sub_one_of_pos ht
    rw [Real.log_div (mul_pos h3 (h1.trans_le h2)).ne' h1.ne', Real.log_mul h3.ne' (h1.trans_le h2).ne'] at hl
    nlinarith
  have hSLeUniv : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * pYA ω / arithmeticOrder_17 ω) ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
    calc _ ≤ ∑ b ∈ μ.supp.image Y, ∑ ω ∈ μ.supp with Y ω = b, μ.w ω := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨dim29, hSubalgebraEq_6, rfl⟩ := Finset.mem_image.mp hb
          set s := μ.supp.filter fun ω => Y ω = Y dim29 with hs
          set c : α → ℝ := fun a => ∑ ω ∈ s with X ω = a, μ.w ω with hc
          have htermA : ∀ ω ∈ s, μ.w ω * (Q (X ω) ω * pYA ω / arithmeticOrder_17 ω) =
              (∑ ω ∈ s, μ.w ω) * (μ.w ω * (Q (X ω) dim29 / c (X ω))) := by
            intro ω hHlift_11
            obtain ⟨hω, hY⟩ := Finset.mem_filter.mp hHlift_11
            have e1 : pYA ω = ∑ ω ∈ s, μ.w ω := by
              simp only [hSubLeMul, FiniteLaw.massOf, hs, hY]
            have e2 : arithmeticOrder_17 ω = c (X ω) := by
              simp only [arithmeticOrder_16, FiniteLaw.massOf, hc, hs, Finset.filter_filter, hY]
              congr 1
              ext ω'
              simp only [Finset.mem_filter]
              tauto
            rw [e1, e2, hQ ω hω dim29 hSubalgebraEq_6 hY]
            ring
          rw [Finset.sum_congr rfl htermA, ← Finset.mul_sum]
          have hP : 0 ≤ ∑ ω ∈ s, μ.w ω := Finset.sum_nonneg fun i _ => hw i
          refine mul_le_of_le_one_right hP ?_
          rw [← imageEqSum_2 s μ.w X (fun a => Q a dim29 / c a)]
          refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hsum dim29 hSubalgebraEq_6)
          rcases eq_or_ne (c a) 0 with h | h
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, h, mul_zero]
            exact houseNonneg dim29 hSubalgebraEq_6 a
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, div_mul_cancel₀ _ h]
      _ = 1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem Y hω)]
          exact hμ.2
  rw [suppEq_5]
  calc _ ≤ ∑ ω ∈ μ.supp, (μ.w ω * -Real.log (Q (X ω) ω) +
        (μ.w ω * (Q (X ω) ω * pYA ω / arithmeticOrder_17 ω) - μ.w ω)) := Finset.sum_le_sum hptAux
    _ = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) +
        (∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * pYA ω / arithmeticOrder_17 ω) - ∑ ω ∈ μ.supp, μ.w ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := by rw [hμ.2]; linarith
/-- 证明权重非负且总和为一。 -/ theorem mulNonnegMatrix {μ₁ : FiniteLaw Ω₁} {μ₂ : FiniteLaw Ω₂} (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) : (μ₁.productLaw μ₂).IsProbability := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  show ∑ p ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w p.1 * μ₂.w p.2 = 1
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
/-- 以 μ.massOf E 作为有限和的上界。 -/ theorem rangeLeMul_3 (μ : FiniteLaw Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (T : Finset α) (E : Ω → Prop) :
    ∑ a ∈ T, μ.massOf (fun ω => X ω = a ∧ E ω) ≤ μ.massOf E := by
  set s := μ.supp.filter fun ω => E ω ∧ X ω ∈ T
  have e : ∀ a ∈ T, μ.massOf (fun ω => X ω = a ∧ E ω) = ∑ ω ∈ s with X ω = a, μ.w ω := by
    intro a ha
    unfold FiniteLaw.massOf
    congr 1
    ext ω
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl, hE⟩; exact ⟨⟨h, hE, ha⟩, rfl⟩
    · rintro ⟨⟨h, hE, _⟩, rfl⟩; exact ⟨h, rfl, hE⟩
  rw [Finset.sum_congr rfl e]
  calc _ = ∑ ω ∈ s, μ.w ω := by
        convert Finset.sum_fiberwise_of_maps_to (g := X) (s := s) (t := T)
          (fun ω hω => by simp only [s, Finset.mem_filter] at hω; exact hω.2.2) μ.w
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω h => by simp only [s, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩) (fun i _ _ => hμ i)
/-- 证明 μ.massOf E 为正。 -/ theorem valuePos_129 (μ : FiniteLaw Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hw : 0 < μ.w ω) (hE : E ω) : 0 < μ.massOf E :=
  lt_of_lt_of_le hw (Finset.single_le_sum (f := μ.w) (fun i _ => hμ i)
    (by simp only [Finset.mem_filter]; exact ⟨hω, hE⟩))
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ theorem unfoldMatrixLe (μ : FiniteLaw Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun i _ _ => hμ i)
end Corollaries.SumProduct.FilterFilterNegMulLogTheory
end
end

/- P.M63642 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumSqrtMulSqrtLeSumProductTheory
open Finset Real
open scoped Classical
variable {Ω₁ Ω₂ : Type}
/-- 比较有限和与平方根。 -/ theorem suppLeSqrt (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (i : Ω₁ → ℝ)
    (j : Ω₂ → ℝ) (hi : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω) (hj : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω)
    (E : Ω₁ × Ω₂ → Prop) :
    ∑ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt ((μ₁.productLaw μ₂).massOf E) * ((μ₁.meanOf i + μ₂.meanOf j) / 2) := by
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have condInr : μ₁.meanOf i = ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 := by
    unfold FiniteLaw.meanOf
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₁ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hi ω hω h)]
  have argAux : μ₂.meanOf j = ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 := by
    unfold FiniteLaw.meanOf
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₂ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hj ω hω h)]
  have hA : 0 ≤ ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₁ ω) (le_max_right _ _)
  have hB : 0 ≤ ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₂ ω) (le_max_right _ _)
  have htermA : ∀ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.productLaw μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt (if E ω then (μ₁.productLaw μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
    intro ω hω
    obtain ⟨m1, prodEqMul⟩ := Finset.mem_product.mp hω
    have hPart : (μ₁.productLaw μ₂).w ω = μ₁.w ω.1 * μ₂.w ω.2 := rfl
    by_cases hE : E ω
    · simp only [hE, ↓reduceIte]
      rcases (hw₁ ω.1).eq_or_lt with h1 | h1
      · rw [hPart, ← h1]; simp
      rcases (hw₂ ω.2).eq_or_lt with h2 | h2
      · rw [hPart, ← h2]; simp
      have i0 := hi _ m1 h1
      have j0A := hj _ prodEqMul h2
      rw [max_eq_left i0, max_eq_left j0A, hPart, ← Real.sqrt_mul (mul_pos h1 h2).le]
      have hminAux : min (i ω.1) (j ω.2) ^ 2 ≤ i ω.1 * j ω.2 := by
        rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min i0 j0A) i0
      have hsq : (μ₁.w ω.1 * μ₂.w ω.2 * min (i ω.1) (j ω.2)) ^ 2 ≤
          μ₁.w ω.1 * μ₂.w ω.2 * (μ₁.w ω.1 * i ω.1 * (μ₂.w ω.2 * j ω.2)) := by
        calc _ = (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * min (i ω.1) (j ω.2) ^ 2 := by ring
          _ ≤ (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * (i ω.1 * j ω.2) := by gcongr
          _ = _ := by ring
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    · simp [hE]
  have hAB : Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) * ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) ≤
      ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 := by
    rw [show ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 =
      Real.sqrt ((((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2) ^ 2)
      from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) -
      ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0)])
  calc _ ≤ ∑ ω ∈ (μ₁.productLaw μ₂).supp, Real.sqrt (if E ω then (μ₁.productLaw μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := Finset.sum_le_sum htermA
    _ ≤ Real.sqrt (∑ ω ∈ (μ₁.productLaw μ₂).supp, if E ω then (μ₁.productLaw μ₂).w ω else 0) *
        Real.sqrt (∑ ω ∈ (μ₁.productLaw μ₂).supp, (μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
        refine Real.sum_sqrt_mul_sqrt_le _ (fun ω => ?_) (fun ω => ?_)
        · split_ifs
          · exact mul_nonneg (hw₁ _) (hw₂ _)
          · exact le_rfl
        · exact mul_nonneg (mul_nonneg (hw₁ _) (le_max_right _ _)) (mul_nonneg (hw₂ _) (le_max_right _ _))
    _ = Real.sqrt ((μ₁.productLaw μ₂).massOf E) * Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) *
        ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) := by
        congr 2
        · rw [FiniteLaw.massOf, Finset.sum_filter]
        · show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, _ = _
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := by
        rw [condInr, argAux]
        exact mul_le_mul_of_nonneg_left hAB (Real.sqrt_nonneg _)
end Corollaries.SumProduct.SumSqrtMulSqrtLeSumProductTheory
end
end

/- P.M07443 -/
section
noncomputable section
namespace Corollaries.SumProduct.NeCommFilterFilterTheory
open Finset Real
open scoped Classical
variable {Ω α γ : Type}
/-- 选取满足所列不等式的 m。 -/ theorem existsSupp [Nonempty α] (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.massOf (fun ω => X ω ≠ m (W ω)) ≤ (μ.fiberPairLaw W).massOf (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨smPoly, hPW⟩ : ∃ smPoly : γ → ℝ, ∀ b, smPoly b = μ.massOf fun ω => W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨hArithOrder_2, hArithOrder_4⟩ : ∃ hArithOrder_2 : α → γ → ℝ, ∀ a b, hArithOrder_2 a b = μ.massOf fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → hArithOrder_2 (X ω) b ≤ hArithOrder_2 a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => hArithOrder_2 a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have hSupp_4 : ∀ a b, hArithOrder_2 a b ≤ smPoly b := fun a b => by
    rw [hArithOrder_4, hPW]; unfold FiniteLaw.massOf
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have hSupp_9 : ∀ a b, 0 ≤ hArithOrder_2 a b := fun a b => by
    rw [hArithOrder_4]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = smPoly b - hArithOrder_2 a b := by
    intro a b
    rw [hPW, hArithOrder_4, FiniteLaw.massOf, FiniteLaw.massOf, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have hElim3 : (μ.fiberPairLaw W).massOf (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / smPoly (W ω) * (smPoly (W ω) - hArithOrder_2 (X ω) (W ω)) := by
    unfold FiniteLaw.massOf FiniteLaw.fiberPairLaw
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [hPW]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [hElim3]
  calc μ.massOf (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (smPoly b - hArithOrder_2 (m b) b) := by
        rw [FiniteLaw.massOf, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / smPoly b * (smPoly b - hArithOrder_2 (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have hsbAux : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = smPoly b := by rw [hPW, FiniteLaw.massOf]
        rw [hsbAux]
        rcases (hSupp_9 (m b) b).trans (hSupp_4 (m b) b) |>.eq_or_lt with h0 | h0
        · have := hSupp_4 (m b) b
          rw [← h0] at this ⊢
          have h' : hArithOrder_2 (m b) b = 0 := le_antisymm this (hSupp_9 _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / smPoly (W ω) * (smPoly (W ω) - hArithOrder_2 (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((hSupp_9 (X ω) (W ω)).trans (hSupp_4 _ _)))
        linarith [hm (W ω) ω hω rfl]
end Corollaries.SumProduct.NeCommFilterFilterTheory
end
end

/- P.M95679 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumProductSumFilterTheory
open Finset
open scoped Classical
variable {Ω₁ Ω₂ carrierAux_26 : Type}
/-- 选取满足所列不等式的 b₀。 -/ theorem matrixBound_162 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset carrierAux_26) (hB : B.Nonempty)
    (E : Ω₁ → Ω₂ → carrierAux_26 → Prop) : ∃ b₀ ∈ B, (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).massOf (fun ω => E ω.1 ω.2.1 ω.2.2) ≤
      (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).massOf (fun ω => E ω.1 b₀ ω.2.2) := by
  set g : Ω₂ → ℝ := fun b => ∑ a ∈ A, ∑ c ∈ C, if E a b c then (1 : ℝ) else 0 with hg
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image g hB
  refine ⟨b₀, hb₀, ?_⟩
  have key : ∀ F : Ω₁ → Ω₂ → carrierAux_26 → Prop, (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).massOf (fun ω => F ω.1 ω.2.1 ω.2.2) =
      (∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, if F a b c then (1 : ℝ) else 0) * (1 / #(A ×ˢ B ×ˢ C)) := by
    intro F
    simp only [FiniteLaw.massOf, FiniteLaw.uniformLaw, sum_filter, sum_product]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [key E, key fun a _ c => E a b₀ c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b c then (1 : ℝ) else 0) = ∑ b ∈ B, g b := rfl
    _ ≤ ∑ b ∈ B, g b₀ := sum_le_sum fun b hb => hmax b hb
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b₀ c then (1 : ℝ) else 0) := rfl
end Corollaries.SumProduct.SumProductSumFilterTheory
end
end

/- P.M82955 -/
section
noncomputable section
namespace Corollaries.SumProduct.CharZeroTrdegCond_2.UnderDefUnderNeBotTheory
open Finset NumberField IsDedekindDomain Module
open scoped Classical
variable (K' K : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K' K]
/-- 用理想定义 comapMap。 -/ def comapMap (q : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') where
  asIdeal := q.asIdeal.under (𝓞 K')
  isPrime := inferInstance
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K') q.ne_bot
omit [NumberField K] [NumberField K'] in
/-- 证明条件 LiesOver。 -/ theorem asIdealLiesOver (q : HeightOneSpectrum (𝓞 K)) : q.asIdeal.LiesOver (comapMap K' K q).asIdeal := ⟨rfl⟩
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType82955 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ local instance fieldProjection82955Aux1Part0 : projectionType82955 @asIdealLiesOver := @asIdealLiesOver
/-- 给出 signedOrder q (algebraMap K' K x) 的等价表达式。 -/ theorem valuationEqEqAsIdeal_2 (q : HeightOneSpectrum (𝓞 K)) (x : K') :
    signedOrder q (algebraMap K' K x) = (q.asIdeal.ramificationIdx (𝓞 K') : ℤ) * signedOrder (comapMap K' K q) x := by
  rw [signedOrder, signedOrder, ← HeightOneSpectrum.valuation_liesOver K (comapMap K' K q) q x, WithZero.log_pow,
    nsmul_eq_mul]
  ring
/-- 给出 logNorm q 的等价表达式。 -/ theorem arithmeticEqLog_2 (q : HeightOneSpectrum (𝓞 K)) :
    logNorm q = (q.asIdeal.inertiaDeg (𝓞 K') : ℝ) * logNorm (comapMap K' K q) := by
  rw [logNorm, logNorm, ← Ideal.absNorm_pow_inertiaDeg (comapMap K' K q).asIdeal q.asIdeal, Nat.cast_pow,
    Real.log_pow]
omit [NumberField K] in
/-- 选取 q 使 comapMap K' K q = p。 -/ theorem pEq_69 (p : HeightOneSpectrum (𝓞 K')) : ∃ q, comapMap K' K q = p := by
  have : p.asIdeal.IsMaximal := p.isMaximal
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p.asIdeal
  have hNeA : Q ≠ ⊥ := by
    rintro rfl
    exact p.ne_bot (by rw [hQp.over, Ideal.under_def, Ideal.comap_bot_of_injective _
      (FaithfulSMul.algebraMap_injective _ _)])
  exact ⟨⟨Q, hQ.isPrime, hNeA⟩, HeightOneSpectrum.ext hQp.over.symm⟩
/-- 以 finrank K' K 作为有限和的上界。 -/ theorem asIdealLeFinrank_3 (p : HeightOneSpectrum (𝓞 K'))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ q ∈ T, comapMap K' K q = p) :
    ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K') ≤ finrank K' K := by
  set g : Ideal (𝓞 K) → ℕ := fun I => I.ramificationIdx (𝓞 K') * I.inertiaDeg (𝓞 K')
  have hinj : Set.InjOn (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) T :=
    fun a _ b _ h => HeightOneSpectrum.ext h
  have hsub : T.image (fun q => q.asIdeal) ⊆ (p.asIdeal.primesOver (𝓞 K)).toFinset := by
    intro I hI
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI
    rw [Set.mem_toFinset]
    refine ⟨q.isPrime, ⟨?_⟩⟩
    rw [← hT q hq]
    rfl
  have coeff52 : ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I = finrank K' K := by
    rw [IsFractionRing.finrank_eq (𝓞 K') K' (𝓞 K) K,
      ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)]
    exact Finset.sum_subtype _ (fun _ => Set.mem_toFinset) g
  calc ∑ q ∈ T, q.asIdeal.ramificationIdx (𝓞 K') * q.asIdeal.inertiaDeg (𝓞 K')
      = ∑ I ∈ T.image (fun q => q.asIdeal), g I := (Finset.sum_image (f := g) hinj).symm
    _ ≤ ∑ I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset, g I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = finrank K' K := coeff52
/-- 选取 u 等，使所列约束同时成立。 -/ theorem valuationEqLeFinrank_3 : ∃ (u : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K'))
    (e f : HeightOneSpectrum (𝓞 K) → ℕ), (∀ q, 0 < e q) ∧ (∀ q, 0 < f q) ∧
    (∀ q (x : K'), signedOrder q (algebraMap K' K x) = e q * signedOrder (u q) x) ∧
    (∀ q, logNorm q = f q * logNorm (u q)) ∧ (∀ p, ∃ q, u q = p) ∧
    ∀ p (T : Finset (HeightOneSpectrum (𝓞 K))), (∀ q ∈ T, u q = p) →
      ∑ q ∈ T, e q * f q ≤ finrank K' K :=
  ⟨comapMap K' K, fun q => q.asIdeal.ramificationIdx (𝓞 K'), fun q => q.asIdeal.inertiaDeg (𝓞 K'),
    fun q => q.asIdeal.ramificationIdx_pos (𝓞 K'), fun q => q.asIdeal.inertiaDeg_pos (𝓞 K'),
    valuationEqEqAsIdeal_2 K' K, arithmeticEqLog_2 K' K, pEq_69 K' K, asIdealLeFinrank_3 K' K⟩
end Corollaries.SumProduct.CharZeroTrdegCond_2.UnderDefUnderNeBotTheory
end
end

/- P.M53531 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]
/-- 取值为 x 0 * y 1 - x 1 * y 0。 -/ def mLeLog (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
/-- 用商定义 formAux_3。 -/ def formAux_3 (a b c u : Fin 2 → F) : F := mLeLog a u * mLeLog b c / (mLeLog a b * mLeLog u c)
/-- 规定 mLeLog (x i) (x j) 非零。 -/ def FormCond {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → mLeLog (x i) (x j) ≠ 0
/-- 由 formAux_3 构造 formAux_7。 -/ def formAux_7 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  formAux_3 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
/-- 用有限积定义 finRotateAux。 -/ def finRotateAux {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, mLeLog (x (σ i)) (x (σ (finRotate k i))))⁻¹
/-- 汇集 form、homogeneous 等数据。 -/ structure ProjectiveLineEndomorphism (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace ProjectiveLineEndomorphism
variable {δ : ℕ} (f : ProjectiveLineEndomorphism F δ)
/-- 由 eval 构造 lift。 -/ def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
/-- 规定 x ≠ 0 等条件。 -/ def LiftCond_2 (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ mLeLog (f.lift^[i] x) (f.lift^[j] x) = 0
/-- 以 B 作为左端的上界。 -/ def ProjectivizationLiftCond (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.LiftCond_2 P.rep}.encard ≤ B
/-- 给出 lift 的计算公式。 -/ def ClDim2 (g : ProjectiveLineEndomorphism F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)
/-- 规定 f.LiftCond_2 ![0, 1] 等条件。 -/ def TagIcc : Prop := f.LiftCond_2 ![0, 1] ∧ f.LiftCond_2 ![1, 1] ∧ f.LiftCond_2 ![1, 0]
variable [NumberField F]
/-- 用对数高度定义 size。 -/ def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F
/-- 规定 f.TagIcc 等条件。 -/ def SubEqCases : Prop :=
  f.TagIcc ∧ (∀ g M, f.ClDim2 g M → g.TagIcc → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.LiftCond_2 ![t, 1]} = ⊤
end ProjectiveLineEndomorphism
/-- 根据输入逐点分情况定义 choice。 -/ def choice {δ k : ℕ} (f : ProjectiveLineEndomorphism F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
/-- 规定 G ≠ 0 等条件。 -/ def IsWeightedHomogCond {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e
variable [NumberField F] {k : ℕ}
/-- 用有限支撑和定义 heightOneSpectrumVal_5。 -/ def heightOneSpectrumVal_5 (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (formAux_7 x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)
/-- 用有限和定义 logHeightAux_3。 -/ def logHeightAux_3 (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (formAux_7 x q)
/-- 要求存在满足条件的自然数 B。 -/ def NumFieldFinrankCond_242 : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : ProjectiveLineEndomorphism F δ, f.ProjectivizationLiftCond B
end Arithmetic.PreperiodicPoints
end
end

/- P.M97360 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyNumFieldCond_2 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogCond G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCond x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateAux x) ≤ heightOneSpectrumVal_5 x + ε * logHeightAux_3 x + log |(discr F : ℝ)| + C
/-- 规定条件 MvPolyNumFieldCond_2。 -/ def AbcStatementNumFieldCond : Prop := AbcStatement.PairCond_3 → MvPolyNumFieldCond_2
end Arithmetic.PreperiodicPoints
end
end

/- P.M08075 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open MvPolynomial
/-- 规定 f.lift (a • x) = a ^ δ • f.lift x。 -/ def LiftCond_231 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x
/-- 规定 f.lift x 非零。 -/ def LiftCond_113 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0
/-- 规定关于 LiftCondCond 的条件。 -/ def LiftCondCond : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.LiftCond_2 (a • x) ↔ f.LiftCond_2 x)
/-- 规定条件 f.LiftCond_2 (f.lift x)。 -/ def LiftCond_118 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (x : Fin 2 → F), f.LiftCond_2 x → f.LiftCond_2 (f.lift x)
/-- 规定条件 f.ProjectivizationLiftCond (B + 1)。 -/ def EncardCond_4 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (S : Set F) (B : ℕ),
    {t : F | f.LiftCond_2 ![t, 1]} ⊆ S → S.encard ≤ B → f.ProjectivizationLiftCond (B + 1)
end Arithmetic.PreperiodicPoints
end
end

/- P.M07793 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 规定条件 f.ClDim2 h (N * M)。 -/ def ArithCond_318 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : ProjectiveLineEndomorphism F δ) (M N : GL (Fin 2) F), f.ClDim2 g M → g.ClDim2 h N → f.ClDim2 h (N * M)
/-- 给出 f.LiftCond_2 x 的充要条件。 -/ def MatrixMulVecCond_3 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : ProjectiveLineEndomorphism F δ) (M : GL (Fin 2) F), f.ClDim2 g M →
    ∀ x, g.LiftCond_2 ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.LiftCond_2 x
/-- 规定关于 ArithCond_136 的条件。 -/ def ArithCond_136 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : ProjectiveLineEndomorphism F δ) (M : GL (Fin 2) F) (B : ℕ), f.ClDim2 g M → (g.ProjectivizationLiftCond B ↔ f.ProjectivizationLiftCond B)
/-- 规定条件 ArithCond_136。 -/ def ArithCondCond_68 : Prop := MatrixMulVecCond_3 → LiftCondCond → ArithCond_136
/-- 要求存在 g 使 f.ClDim2 g M。 -/ def ArithCond_242 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (M : GL (Fin 2) F), ∃ g : ProjectiveLineEndomorphism F δ, f.ClDim2 g M
/-- 要求存在 g 等，使所列约束同时成立。 -/ def LiftCondCond_14 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (a b c : Fin 2 → F), f.LiftCond_2 a → f.LiftCond_2 b →
    f.LiftCond_2 c → mLeLog a b ≠ 0 → mLeLog a c ≠ 0 → mLeLog b c ≠ 0 →
      ∃ (g : ProjectiveLineEndomorphism F δ) (M : GL (Fin 2) F), f.ClDim2 g M ∧ g.TagIcc
/-- 规定条件 LiftCondCond_14。 -/ def ArithCondCond_88 : Prop := ArithCond_242 → MatrixMulVecCond_3 → LiftCondCond → LiftCondCond_14
end Arithmetic.PreperiodicPoints
end
end

/- P.M70360 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 规定 D = 0。 -/ def MvPolyIsHomogCond_75 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    FormCond x → (∀ k, eval (x k) D = 0) → D = 0
/-- 规定条件 IsRelPrime (f.form 0) (f.form 1)。 -/ def IsRelPrimeFormCond : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ), IsRelPrime (f.form 0) (f.form 1)
/-- 要求存在 a 使 P₀ = C a * f.form 0。 -/ def MvPolyIsHomogCond_74 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1
/-- 规定条件 MvPolyIsHomogCond_74。 -/ def ArithCond_584 : Prop := IsRelPrimeFormCond → MvPolyIsHomogCond_74
/-- 要求存在 c 使 c ≠ 0。 -/ def SubfieldMatrixCond_6 : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E
/-- 要求存在 c 使 c ≠ 0。 -/ def SubfieldLiftCondCond : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : ProjectiveLineEndomorphism F δ), (∀ t : F, f.LiftCond_2 ![t, 1] → t ∈ E) →
    ¬ f.ProjectivizationLiftCond (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E
/-- 规定条件 SubfieldLiftCondCond。 -/ def LiftCondCond_24 : Prop :=
  LiftCond_113 → LiftCond_118 → MvPolyIsHomogCond_75 → MvPolyIsHomogCond_74 → SubfieldMatrixCond_6 → SubfieldLiftCondCond
end Arithmetic.PreperiodicPoints
end
end

/- P.M77382 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 要求存在满足所列约束的 c。 -/ def UniformSpread : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ),
    f.SubEqCases → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.LiftCond_2 (u i)) →
      (∀ s, FormCond (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightAux_3 (choice f u s)
/-- 要求存在满足条件的自然数 B。 -/ def FilterH : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogCond G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ), ¬ f.ProjectivizationLiftCond B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCond_2 (u i)) ∧ ∀ s, FormCond (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
end Arithmetic.PreperiodicPoints
end
end

/- P.M07829 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 要求存在满足条件的实数 C。 -/ def NumFieldLogHeightCond_15 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ) (x : Fin 2 → F),
    f.LiftCond_2 x → logHeight x ≤ C * f.size
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_15 : Prop :=
  ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ C * J
/-- 要求存在满足条件的自然数 B。 -/ def NumFieldFinrankCond_21 : Prop :=
  ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B
end Arithmetic.PreperiodicPoints
end
end

/- P.M61146 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 要求存在满足条件的实数 C。 -/ def NumFieldLiftCondCond : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), FormCond x → (∀ i, f.LiftCond_2 (x i)) →
      heightOneSpectrumVal_5 x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size
end Arithmetic.PreperiodicPoints
end
end

/- P.M49273 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 要求存在满足条件的实数 C。 -/ def NumFieldLogHeightCond_12 : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), FormCond x →
    logHeightAux_3 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (finRotateAux x) - heightOneSpectrumVal_5 x) +
      10 * k ^ 2 * heightOneSpectrumVal_5 x + C * finrank ℚ F
end Arithmetic.PreperiodicPoints
end
end

/- P.M31937 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 规定 f.TagIcc 等条件。 -/ def SizeCond_4 {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : ProjectiveLineEndomorphism F δ) : Prop :=
  f.TagIcc ∧ ∀ g M, f.ClDim2 g M → g.TagIcc → f.size ≤ g.size
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyNumFieldCond_5 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogCond G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCond x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateAux x) ≤ heightOneSpectrumVal_5 x + ε * logHeightAux_3 x + C * (1 + log |(discr F : ℝ)|)
/-- 规定条件 MvPolyNumFieldCond_5。 -/ def AbcStatementCond_3 : Prop := AbcStatement.PairCond_2 → MvPolyNumFieldCond_5
/-- 要求存在满足所列约束的 c。 -/ def NumFieldSizeCondCond_4 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ),
    SizeCond_4 f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.LiftCond_2 (u i)) →
      (∀ s, FormCond (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightAux_3 (choice f u s)
/-- 要求存在满足条件的自然数 B。 -/ def ArithCond_619 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : ProjectiveLineEndomorphism F δ, f.ProjectivizationLiftCond B
/-- 规定条件 ArithCond_619 F。 -/ def NumFieldSizeCondCond_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : ProjectiveLineEndomorphism F δ, SizeCond_4 f → f.ProjectivizationLiftCond B) → ArithCond_619 F
/-- 规定条件 ArithCond_619 F。 -/ def LiftCondEncardCond : Prop :=
  LiftCond_113 → LiftCondCond → LiftCond_118 → EncardCond_4 → MvPolyNumFieldCond_5 → NumFieldLogHeightCond_12 →
    NumFieldSizeCondCond_3 → NumFieldLogHeightCond_15 → NumFieldLiftCondCond → NumFieldSizeCondCond_4 → FilterH → NumFieldFinrankCond_21 →
      ∀ (F : Type) [Field F] [NumberField F], ArithCond_619 F
/-- 规定条件 UniformSpread。 -/ def ArithCond_678 : Prop := NumFieldSizeCondCond_4 → UniformSpread
end Arithmetic.PreperiodicPoints
end
end

/- P.M37195 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints.ExplicitInequalities
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 限制 heightOneSpectrumVal_5 x 的上界。 -/ def NumFieldSizeCond_4 (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), FormCond x → (∀ i, f.LiftCond_2 (x i)) →
      heightOneSpectrumVal_5 x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size
/-- 规定 logHeight x ≤ (C δ : ℝ) * f.size。 -/ def NumFieldLogHeightCond_22 (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ) (x : Fin 2 → F),
    f.LiftCond_2 x → logHeight x ≤ (C δ : ℝ) * f.size
/-- 规定 log |(discr F : ℝ)| ≤ (C d : ℝ) * J。 -/ def NumFieldFinrankCond_186 (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J
/-- 限制 {t : F | logHeight₁ t ≤ J}.encard 的上界。 -/ def NumFieldFinrankCond_99 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J
/-- 限制 logHeightAux_3 x 的上界。 -/ def NumFieldLogHeightCond_24 (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), FormCond x →
    logHeightAux_3 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (finRotateAux x) - heightOneSpectrumVal_5 x) +
      10 * k ^ 2 * heightOneSpectrumVal_5 x + (C k : ℝ) * finrank ℚ F
/-- 要求存在满足所列不等式的 s。 -/ def NumFieldFinrankCond_48 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ),
    f.SubEqCases → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCond_2 (u i)) → (∀ s, FormCond (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ logHeightAux_3 (choice f u s)
/-- 要求存在满足所列不等式的 s。 -/ def NumFieldSizeCondCond_5 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ),
    SizeCond_4 f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCond_2 (u i)) → (∀ s, FormCond (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ logHeightAux_3 (choice f u s)
/-- 要求存在满足所列约束的 u。 -/ def MvPolyNumFieldCond_12 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogCond G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : ProjectiveLineEndomorphism F δ), ¬ f.ProjectivizationLiftCond (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.LiftCond_2 (u i)) ∧ ∀ s, FormCond (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
/-- 用有限和定义 rangeAux_13。 -/ def rangeAux_13 (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'
/-- 规定 ProjectivizationLiftCond 的适用条件。 -/ def NumFieldFinrankCond_199 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : ProjectiveLineEndomorphism F δ, f.SubEqCases → f.ProjectivizationLiftCond (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : ProjectiveLineEndomorphism F δ, f.ProjectivizationLiftCond (rangeAux_13 B δ d)
/-- 规定条件 f.ProjectivizationLiftCond (B δ + 2)。 -/ def NumFieldSizeCondCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : ProjectiveLineEndomorphism F δ, SizeCond_4 f → f.ProjectivizationLiftCond (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : ProjectiveLineEndomorphism F δ, f.ProjectivizationLiftCond (B δ + 2)
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyNumFieldCond_6 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ IsWeightedHomogCond G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCond x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateAux x) ≤ heightOneSpectrumVal_5 x + 1 / ((n : ℝ) + 1) * logHeightAux_3 x + log |(discr F : ℝ)| +
          (C k d n : ℝ)
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyNumFieldCond_9 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ IsWeightedHomogCond G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCond x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateAux x) ≤ heightOneSpectrumVal_5 x + 1 / ((n : ℝ) + 1) * logHeightAux_3 x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)
end Arithmetic.PreperiodicPoints.ExplicitInequalities
end
end

/- P.M87487 -/
section
noncomputable section
namespace Arithmetic.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 规定集合的有限性。 -/ def NumFieldSizeCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : ProjectiveLineEndomorphism F δ, g.size = s}.Finite
/-- 要求存在 g 等，使所列约束同时成立。 -/ def NumFieldSizeCondCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : ProjectiveLineEndomorphism F δ), ¬ f.ProjectivizationLiftCond 2 →
    ∃ (g : ProjectiveLineEndomorphism F δ) (M : GL (Fin 2) F), f.ClDim2 g M ∧ SizeCond_4 g
/-- 规定条件 NumFieldSizeCondCond。 -/ def ArithCondCond_96 : Prop := NumFieldSizeCond_2 → LiftCondCond_14 → ArithCond_318 → NumFieldSizeCondCond
/-- 规定条件 NumFieldSizeCondCond_3。 -/ def ArithCondCond_94 : Prop := ArithCond_136 → NumFieldSizeCondCond → NumFieldSizeCondCond_3
end Arithmetic.PreperiodicPoints
end
end

/- P.M28752 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 取值为 -WithZero.log (v.valuation F x)。 -/ def vAdd {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyIsWeightedHomog_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          C * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + δ)
/-- 要求存在 G 等，使所列约束同时成立。 -/ def MvPolyIsWeightedHomog_7 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + δ)
/-- 规定 t 0 + t 1 + t 2 + t 3 = 0 等条件。 -/ def ArithCond_36 {K : Type} [CommRing K] (a x y : K) (t : Fin 4 → K) : Prop :=
  t 0 + t 1 + t 2 + t 3 = 0 ∧
  t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3 = -6 * x ∧
  t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3 = 8 * y ∧
  t 0 * t 1 * t 2 * t 3 = -(4 * a + 3 * x ^ 2)
/-- 用积定义 arithmeticAux_92。 -/ def arithmeticAux_92 {K : Type} [CommRing K] (t : Fin 4 → K) (σ : Equiv.Perm (Fin 4)) : K :=
  (t (σ 0) - t (σ 1)) * (t (σ 1) - t (σ 2)) * (t (σ 2) - t (σ 3))
/-- 由 t 构造 arithmeticAux_84。 -/ def arithmeticAux_84 {K : Type} [CommRing K] (t : Fin 4 → K) : Fin 5 → Fin 2 → K :=
  ![![t 0, 1], ![t 1, 1], ![t 2, 1], ![t 3, 1], ![1, 0]]
end Arithmetic.MvPolyIsHomogCond_7
end
end

/- P.M55864 -/
section
noncomputable section
namespace Arithmetic.MvPolyIsHomogCond_7
open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height
/-- 规定 u + v = -((t 0 - t 3) * (t 1 - t 2)) 等条件。 -/ def ArithCondCond_6 : Prop :=
  ∀ (K : Type) [CommRing K] (a b x y : K) (t : Fin 4 → K), y ^ 2 = x ^ 3 + a * x + b →
    ArithCond_36 a x y t → ∀ u v : K, u = (t 0 - t 1) * (t 2 - t 3) → v = (t 0 - t 2) * (t 3 - t 1) →
      u + v = -((t 0 - t 3) * (t 1 - t 2)) ∧ u ^ 2 + u * v + v ^ 2 = -48 * a ∧
      ((u - v) * (2 * u + v) * (u + 2 * v)) ^ 2 = (1728 * b) ^ 2 ∧
      (u * v * (u + v)) ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2)
/-- 要求存在 c 使 0 < c。 -/ def MaxCond_38 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (a b x y : ℂ) (t : Fin 4 → ℂ), y ^ 2 = x ^ 3 + a * x + b → ArithCond_36 a x y t →
    ∃ σ, c * max ‖x‖ (max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) *
      max (‖a‖ ^ 3) (‖b‖ ^ 2) ^ (1 / 6 : ℝ) ≤ ‖arithmeticAux_92 t σ‖
/-- 规定条件 MaxCond_38。 -/ def MaxCondCond_11 : Prop := ArithCondCond_6 → MaxCond_38
/-- 要求存在满足所列不等式的 σ。 -/ def NumFieldHeightOneSpectrum_47 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → ArithCond_36 (a : F) x y t → ∀ v : HeightOneSpectrum (𝓞 F), ∃ σ,
      vAdd v (arithmeticAux_92 t σ) + vAdd v ((naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs : ℕ) : F) ≤
        vAdd v ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : F) + 4 * vAdd v (6 : F)
/-- 规定条件 NumFieldHeightOneSpectrum_47。 -/ def ArithCond_588 : Prop := ArithCondCond_6 → NumFieldHeightOneSpectrum_47
/-- 要求存在满足条件的实数 C。 -/ def NumFieldLogCond_21 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → ArithCond_36 (a : F) x y t →
      (1 / 2) * log (max |(x : ℝ)| (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ))) +
        (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) +
        log (naturalRadical (4 * a ^ 3 + 27 * b ^ 2).natAbs) ≤
      logHeight (arithmeticAux_92 t) / finrank ℚ F + log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + C
/-- 规定条件 NumFieldLogCond_21。 -/ def MaxCondCond_10 : Prop := MaxCond_38 → NumFieldHeightOneSpectrum_47 → ArithCondCond_6 → NumFieldLogCond_21
end Arithmetic.MvPolyIsHomogCond_7
end
end

end
