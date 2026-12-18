import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates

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
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 从和集与积集的基数界提取局部赋值信息。列出条件熵与赋值估计之间的依赖。 -/

/- P.M46938 -/
section
noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module Arithmetic.V.EffectiveForm Height
open scoped Pointwise Classical
/-- 记录熵的非负性、支撑界、条件单调性和链式法则。 -/ def EntropyRules : Prop := ∀ {Ω α β γ : Type} (μ : FiniteLaw Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.IsProbability →
  0 ≤ μ.condEntropy X Y ∧ μ.condEntropy X Y ≤ μ.entropyOf X ∧ μ.entropyOf X ≤ Real.log #(μ.supp.image X) ∧
  (μ.Determines Z Y → μ.condEntropy X Z ≤ μ.condEntropy X Y) ∧ (μ.Determines Y X → μ.condEntropy X Y = 0) ∧
  μ.condEntropy (fun ω => (X ω, Z ω)) Y = μ.condEntropy Z Y + μ.condEntropy X (fun ω => (Y ω, Z ω))
/-- 同纤维的左坐标很少变化时，要求条件熵至多为原条件熵和的指定比例。 -/ def EntropyContraction (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsProbability → μ₂.IsProbability →
  (μ₁.productLaw μ₂).Determines W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.productLaw μ₂).fiberPairLaw W).massOf (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.productLaw μ₂).condEntropy (fun ω => x ω.1) W ≤ ε * (μ₁.condEntropy x al + μ₂.condEntropy y be)
/-- 给定收缩因子，要求存在有效的分离概率阈值。 -/ def EntropyThreshold : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ EntropyContraction ε κ
/-- 原条件熵之和很小时，直接要求纤维内的熵满足收缩界。 -/ def SmallEntropyContraction : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : FiniteLaw Ω₁)
  (μ₂ : FiniteLaw Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsProbability → μ₂.IsProbability →
  (μ₁.productLaw μ₂).Determines W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.condEntropy x al + μ₂.condEntropy y be < Real.exp (-21 / ε) →
  (μ₁.productLaw μ₂).condEntropy (fun ω => x ω.1) W ≤ ε * (μ₁.condEntropy x al + μ₂.condEntropy y be)
/-- 以分离概率的平方根和对数误差估计纤维中的熵。 -/ def FiberCollisionBound : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : FiniteLaw Ω₁)
  (μ₂ : FiniteLaw Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsProbability → μ₂.IsProbability →
  (μ₁.productLaw μ₂).Determines W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.productLaw μ₂).fiberPairLaw W).massOf (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.productLaw μ₂).condEntropy (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.condEntropy x al + μ₂.condEntropy y be)
/-- 整数变量以零为条件中位数时，要求有统一的绝对偏差界和分离概率下界，或两变量几乎处处为零。 -/ def MatrixLamCond_4 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.IsProbability → μ₂.IsProbability →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.massOf (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.massOf fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.massOf (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.massOf fun ω => mu ω = l) →
  (μ₁.productLaw μ₂).Determines W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.productLaw μ₂).massOf (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.productLaw μ₂).fiberPairLaw W).massOf (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.meanOf (fun ω => |(X ω : ℝ)|) + μ₂.meanOf (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ
/-- 由条件熵上界在给定事件内选取从 V 预测 T 的函数，并保证命中概率。 -/ def MatrixExpCond_4 : Prop := ∀ {Ω α β : Type} (μ : FiniteLaw Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.IsProbability →
  0 < γ → μ.condEntropy T V ≤ K → γ ≤ μ.massOf E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.massOf fun ω => E ω ∧ T ω = τ (V ω)
/-- 从熵的基本法则推出小熵情形的收缩界。 -/ def MatrixCondCond_22 : Prop := EntropyRules → SmallEntropyContraction
/-- 由熵法则推出含分离概率的估计。 -/ def MatrixCondCond_20 : Prop := EntropyRules → FiberCollisionBound
/-- 合并两类熵界，选定统一的概率阈值。 -/ def MatrixCondCond_28 : Prop := SmallEntropyContraction → FiberCollisionBound → EntropyThreshold
/-- 由熵法则导出整数变量的分离条件。 -/ def SizesCond_5 : Prop := EntropyRules → MatrixLamCond_4
/-- 由熵法则导出预测函数的命中概率下界。 -/ def SizesCond_2 : Prop := EntropyRules → MatrixExpCond_4
/-- 选出复平面中球半径扩大三十二倍时权重增长足够快的尺度。 -/ def sizesAux (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}
/-- 控制增长尺度的数量和不对应尺度差的点数。 -/ def NcardLogCond_2 : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((sizesAux X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((sizesAux X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (sizesAux X₂ ν₂ θ (a * c)) (sizesAux X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))
/-- 用和集的基数上界控制已知乘积后右因子的无穷位分类熵。 -/ def GenusBoxCond : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk (dyadicClasses K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N
/-- 将复平面的尺度计数与熵法则用于所有无穷位。 -/ def InterCond : Prop := EntropyRules → NcardLogCond_2 → GenusBoxCond
namespace RefinementState
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
/-- 初始状态保留整个 A，并按右因子的等价类给点对分类。 -/ def range5 (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (setoidAux_21 : Setoid K) : RefinementState K := ⟨A, n₀, ⊤, setoidAux_21, Setoid.comap Prod.snd setoidAux_21⟩
/-- 要求当前局部球已经能区分所有不同的左因子。 -/ def SizesCond (σ : RefinementState K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', localBalls P σ.n a = localBalls P σ.n a' → a = a'
/-- 要求至少一半三元组的乘积纤维严格小于门槛。 -/ def FilterSubmatrixCond (σ : RefinementState K) (R₀ : ℕ) : Prop := #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.fiberSize C ω.1 ω.2.2 < R₀)
end RefinementState
/-- 反复细分直至每块满足三种终止条件之一，并限制加权熵损失。 -/ def NumFieldHeightOneSpectrum_76 : Prop := EntropyRules → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : RefinementState K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.IsAdmissible P A C →
  ∃ L : Finset (RefinementState K), (∀ τ ∈ L, τ.IsAdmissible P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.TerminalState P A B C ε κ R₀ ∨ τ.SizesCond P ∨ τ.FilterSubmatrixCond B C R₀)) ∧
    (L : Set (RefinementState K)).PairwiseDisjoint RefinementState.A' ∧ L.biUnion RefinementState.A' = σ₀.A' ∧
    σ₀.sumProductEntropy P B C - ε * σ₀.remainingEntropy P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.sumProductEntropy P B C
/-- 若各块均能区分左因子或有许多小纤维，则加权熵界与小像集假设矛盾。 -/ def Count : Prop := EntropyRules → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (setoidAux_21 : Setoid K) (L : Finset (RefinementState K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk setoidAux_21 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, localBalls P n₀ a = localBalls P n₀ a') →
  (∀ τ ∈ L, τ.IsAdmissible P A C ∧ τ.mu ≤ setoidAux_21 ∧ (τ.SizesCond P ∨ τ.FilterSubmatrixCond B C R₀)) →
  (L : Set (RefinementState K)).PairwiseDisjoint RefinementState.A' → L.biUnion RefinementState.A' = A →
  (RefinementState.range5 A n₀ setoidAux_21).sumProductEntropy P B C - η / 70 * (RefinementState.range5 A n₀ setoidAux_21).remainingEntropy P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.sumProductEntropy P B C → False
/-- 排除两种终止情形后，得到不能继续改进的细分状态。 -/ def CountNumFieldCond : Prop := EntropyRules → NumFieldHeightOneSpectrum_76 → Count → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (setoidAux_21 : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, signedOrder q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (FiniteLaw.uniformLaw (A ×ˢ B ×ˢ C)).condEntropy (fun ω => Quotient.mk setoidAux_21 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : RefinementState K, σ.mu ≤ setoidAux_21 ∧ σ.TerminalState P A B C (η / 70) κ R₀
namespace RefinementState
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : RefinementState K)
/-- 保留至少一类因子的赋值尚未恒定的素位。 -/ def varyingPlaces : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → signedOrder q a = signedOrder q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → signedOrder q c = signedOrder q c')
/-- 同时记录乘积及左右两因子的类别。 -/ def labeledProduct (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)
/-- 在正尺度 Δ 上控制平均绝对偏差，并给出同纤维中远离点对的概率下界。 -/ def SeparatedAt (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.tripleLaw B C).meanOf (fun ω => |(signedOrder q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.tripleLaw B C).fiberPairLaw σ.labeledProduct).massOf fun p => (Δ : ℤ) ≤ |signedOrder q p.1.2.2 - signedOrder q p.2.2.2|
/-- 计算大纤维中右因子相同或两者之商在局部接近一的概率。 -/ def closePairMass (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.tripleLaw B C).fiberPairLaw σ.labeledProduct).massOf fun p => R₀ ≤ σ.fiberSize C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * signedOrder q (p.2.2.2 / p.1.2.2 - 1))
end RefinementState
/-- 对每个赋值有变化的素位选取尺度及各右因子类别的中心。 -/ def NumFieldHeightOneSpectrum_126 : Prop := EntropyRules → MatrixLamCond_4 → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RefinementState K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, signedOrder q x = 0) → σ.TerminalState P A B C ε κ R₀ →
    ∀ q ∈ σ.varyingPlaces P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.SeparatedAt B C q Δ m K₁ κ₁
/-- 由分离条件和熵收缩推出局部邻近点对的概率下界。 -/ def MatrixCondNumFieldCond : Prop := EntropyRules → MatrixExpCond_4 → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → EntropyContraction ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RefinementState K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, signedOrder q x = 0) → σ.TerminalState P A B C ε κ R₀ →
    ∀ q ∈ σ.varyingPlaces P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.SeparatedAt B C q Δ m K₁ κ₁ → κ₃ ≤ σ.closePairMass B C q Δ R₀
/-- 将同一乘积纤维中的右因子组成带权的集合族。 -/ def ClusterOfTerminal : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RefinementState K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, signedOrder q x = 0) → σ.mu ≤ dyadicClasses K →
  σ.TerminalState P A B C ε κ R₀ →
  (∀ q ∈ σ.varyingPlaces P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.SeparatedAt B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.closePairMass B C q Δ R₀) →
  WeightedCluster K κ₃ K₁ R₀
/-- 从不能改进的细分状态统一提取局部聚集。 -/ def UniformClustering : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  EntropyContraction ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : RefinementState K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, signedOrder q x = 0) → σ.mu ≤ dyadicClasses K →
    σ.TerminalState P A B C ε κ R₀ → WeightedCluster K κ₃ K₁ R₀
/-- 合并分离、邻近与集合族构造三步。 -/ def SizesCond_4 : Prop := EntropyRules → MatrixLamCond_4 → MatrixExpCond_4 → NumFieldHeightOneSpectrum_126 → MatrixCondNumFieldCond → ClusterOfTerminal → UniformClustering
/-- 当和集与积集都偏小时，在充分大的规模上要求出现局部聚集。 -/ def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → WeightedCluster K κ K₁ R₀
/-- 从无穷位分类估计、细分和局部邻近推得聚集。 -/ def PositivityCountCond : Prop := EntropyRules → EntropyThreshold → MatrixLamCond_4 → MatrixExpCond_4 → GenusBoxCond → CountNumFieldCond → NumFieldHeightOneSpectrum_76 → Count → UniformClustering →
  Core
/-- 按有限位赋值差与无穷位因子二估计商的高度。 -/ def NumFieldMonicCond_2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, signedOrder q c = signedOrder q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    affineHeight (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(signedOrder q c' : ℝ) - signedOrder q c| * logNorm q) / finrank ℚ K
/-- 按域次数和高度上界控制点数。 -/ def NumFieldFinrankCond_21 : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight x ≤ H) → #U ≤ M
/-- 按变量数与多项式规模控制例外点比例。 -/ def CharZeroPiFinsetCond : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => Exceptional e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)
/-- 在例外集外以高度和判别式控制各坐标减一后的正赋值总和。 -/ def UnitProximityBound (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, signedOrder p s = 0 ∧ ∀ j, signedOrder p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (signedOrder p (t j - 1)) : ℝ) * logNorm p ≤ ∑ p ∈ Q, logNorm p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g
/-- 将多元高度界用于坐标减一的情形。 -/ def CorollariesCond_311 : Prop := MvPolyBddDegreeCond → ∀ G, Corollaries.LaplacianWNonnegTheory.InfinitePlaceFinitePlaceCond_2 G → UnitProximityBound G
/-- 若给定坐标生成全域，则以坐标高度线性控制对数判别式。 -/ def SpacePtsCondCond_2 : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)
/-- 比较数域嵌入前后的绝对高度、素位权重与正赋值和。 -/ def CharZeroTrdegCond_2 : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', affineHeight (φ x) = affineHeight x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, logNorm p) / finrank ℚ K' ≤ ∑ q ∈ S, logNorm q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (signedOrder q (φ x)) : ℝ) * logNorm q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (signedOrder p x) : ℝ) * logNorm p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, signedOrder q (φ x) = 0) → ∀ p ∉ Q, signedOrder p x = 0
/-- 在各坐标生成的子域中重写坐标，并记录回到原域的嵌入。 -/ def NumFieldIntermediateField_17 : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤
/-- 把判别式项换成共同高度的线性函数，并按域次数归一化。 -/ def NumFieldFinrankCond_356 : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, signedOrder q s = 0 ∧ ∀ j, signedOrder q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
    ¬ Exceptional e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (signedOrder q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
        ∑ q ∈ S, logNorm q + a * T + ε * ∑ j, affineHeight (u j) + C₁
/-- 下降到生成子域，利用生成元估计和素位比较消去判别式。 -/ def SizesCond_3 : Prop := MvPolyBddDegreeCond → SpacePtsCondCond_2 → CharZeroTrdegCond_2 → NumFieldIntermediateField_17 → ∀ G : ℕ → ℕ, UnitProximityBound G → NumFieldFinrankCond_356
/-- 对任意给定聚集参数，要求足够大的集合族不能满足聚集条件。 -/ def NumFieldFinrankCond_300 : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ WeightedCluster K κ K₁ R₀
/-- 用商的高度、点数估计和非例外点的局部估计排除聚集。 -/ def ArithFixedDegreeCond : Prop := NumFieldMonicCond_2 → NumFieldFinrankCond_21 → CharZeroPiFinsetCond → NumFieldFinrankCond_356 → NumFieldFinrankCond_300
/-- 由三集合界推出任意重数的和积界。 -/ def SumProductCond : Prop := SumProduct → NumFieldFinrankCond_258
/-- 合并从熵的基本性质到高度排除所需的各项引理。 -/ structure BirationalData : Prop where
  suppEqRefin : EntropyRules
  hmonoAux : MatrixCondCond_22
  sumNonneg_2 : MatrixCondCond_20
  sizesAux_3 : MatrixCondCond_28
  sizesCond_3 : SizesCond_5
  sizesCond : SizesCond_2
  inlInrLog_2 : NcardLogCond_2
  genusZeroLe : InterCond
  logBound_194 : NumFieldHeightOneSpectrum_76
  count : Count
  hstartHdisj : CountNumFieldCond
  sizesAux_4 : NumFieldHeightOneSpectrum_126
  sizesAux_5 : MatrixCondNumFieldCond
  productCardPos : ClusterOfTerminal
  sizesCond_4 : SizesCond_4
  evalEqTwo : PositivityCountCond
  hcDivNeZero : NumFieldMonicCond_2
  logHeightEq_7 : NumFieldFinrankCond_21
  algebraMapInjective_2 : CharZeroPiFinsetCond
  boundedDegreeMvPoly_36 : CorollariesCond_311
  minDiscr : SpacePtsCondCond_2
  descend : CharZeroTrdegCond_2
  intermediateFieldAdjoin_18 : NumFieldIntermediateField_17
  sizesCond_2 : SizesCond_3
  spanBGt : ArithFixedDegreeCond
  sizesAux_2 : SumProductCond
/-- 由熵法则选取参数并提取局部聚集。 -/ theorem BirationalData.sEval (s : BirationalData) : Core :=
  s.evalEqTwo s.suppEqRefin (s.sizesAux_3 (s.hmonoAux s.suppEqRefin) (s.sumNonneg_2 s.suppEqRefin))
    (s.sizesCond_3 s.suppEqRefin) (s.sizesCond s.suppEqRefin) (s.genusZeroLe s.suppEqRefin s.inlInrLog_2) s.hstartHdisj
    s.logBound_194 s.count
    (s.sizesCond_4 s.suppEqRefin (s.sizesCond_3 s.suppEqRefin) (s.sizesCond s.suppEqRefin) s.sizesAux_4 s.sizesAux_5 s.productCardPos)
/-- 将多元高度估计与点数界结合，排除足够大的聚集。 -/ theorem BirationalData.spanBGtSizes (s : BirationalData) (sizes : MvPolyBddDegreeCond) {G : ℕ → ℕ} (frame : Corollaries.LaplacianWNonnegTheory.InfinitePlaceFinitePlaceCond_2 G) :
    NumFieldFinrankCond_300 :=
  s.spanBGt s.hcDivNeZero s.logHeightEq_7 s.algebraMapInjective_2
    (s.sizesCond_2 sizes s.minDiscr s.descend s.intermediateFieldAdjoin_18 G (s.boundedDegreeMvPoly_36 sizes G frame))
/-- 取规模大到同时允许提取与排除聚集，证明三集合与多重和积的渐近形式。 -/ theorem BirationalData.sumProductAndManyTerms (s : BirationalData) (sizes : MvPolyBddDegreeCond) {G : ℕ → ℕ} (frame : Corollaries.LaplacianWNonnegTheory.InfinitePlaceFinitePlaceCond_2 G) :
    SumProduct ∧ NumFieldFinrankCond_258 := by
  have sp : SumProduct := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.sEval η hη
    obtain ⟨R₀, -, hR₀⟩ := s.spanBGtSizes sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC dirAux_15 muAux hAN hBN hCNImpl hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC dirAux_15 muAux hAN hBN hCNImpl hN h.1 h.2)
  exact ⟨sp, s.sizesAux_2 sp⟩
end Corollaries.SumProduct
end
end

/- P.M04994 -/
section
noncomputable section
namespace Corollaries.SumProduct.SuppLamTheory
open Finset Real
open scoped Classical
variable {Ω₁ Ω₂ α β γ : Type}
/-- 取值为 p - p * Real.log p。 -/ def logAux_22 (p : ℝ) : ℝ := p - p * Real.log p
/-- 用事件权重定义 arithmeticOrder_4。 -/ def arithmeticOrder_4 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.massOf (fun ω => R < |(X ω : ℝ)|) + μ₂.massOf (fun ω => R < |(Y ω : ℝ)|)
/-- 用有限和定义 suppImage_2。 -/ def suppImage_2 (μ : FiniteLaw Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l) *
    logAux_22 (μ.massOf (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.massOf (fun ω => lam ω = l))
/-- 规定 μ₁.IsProbability 等条件。 -/ def LamCond_10 (ε : ℝ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.IsProbability ∧ μ₂.IsProbability ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.massOf (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.massOf fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.massOf (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.massOf fun ω => mu ω = l) ∧
  (μ₁.productLaw μ₂).Determines W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.condEntropy (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.condEntropy (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)
end Corollaries.SumProduct.SuppLamTheory
end
end

/- P.M56912 -/
section
noncomputable section
namespace Corollaries.SumProduct.ConcaveOnIdConcaveOnTheory
open Finset Real SuppLamTheory
open scoped Classical
variable {Ω β : Type}
/-- 化简左端为 μ.massOf F。 -/ theorem addEq_137 (μ : FiniteLaw Ω) (E F : Ω → Prop) :
    μ.massOf (fun ω => E ω ∧ F ω) + μ.massOf (fun ω => ¬ E ω ∧ F ω) = μ.massOf F := by
  unfold FiniteLaw.massOf
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]
/-- 将左端的熵写成右端的有限和。 -/ theorem suppEq_4 (μ : FiniteLaw Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.entropyOf (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.massOf fun ω => B ω ∧ Y ω = y) + negMulLog (μ.massOf fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold FiniteLaw.entropyOf
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold FiniteLaw.massOf; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.massOf fun ω => (B ω, Y ω) = p) = 0 := by
      unfold FiniteLaw.massOf
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]
/-- 化简左端为 m * binEntropy (a / m)。 -/ theorem negMulLogEqBinEntropy (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]
/-- 给出 μ.condEntropy B Y 的等价表达式。 -/ theorem suppEq_8 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β) :
    μ.condEntropy B Y = ∑ y ∈ μ.supp.image Y, (μ.massOf fun ω => Y ω = y) *
      binEntropy ((μ.massOf fun ω => B ω ∧ Y ω = y) / μ.massOf fun ω => Y ω = y) := by
  unfold FiniteLaw.condEntropy
  rw [suppEq_4]
  unfold FiniteLaw.entropyOf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := addEq_137 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.massOf fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.massOf fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← negMulLogEqBinEntropy _ _ ha (by linarith)]
  have : (μ.massOf fun ω => ¬ B ω ∧ Y ω = y) = (μ.massOf fun ω => Y ω = y) - μ.massOf fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]
/-- 化简左端为 μ.massOf E。 -/ theorem suppEq (μ : FiniteLaw Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.massOf (fun ω => E ω ∧ Y ω = y) = μ.massOf E := by
  unfold FiniteLaw.massOf
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]
/-- 证明 logAux_22 p = p + negMulLog p。 -/ theorem logEqNegMulLog_2 (p : ℝ) : logAux_22 p = p + negMulLog p := by
  simp only [logAux_22, negMulLog]; ring
/-- 证明 p ≤ logAux_22 p。 -/ theorem pLeLog {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ logAux_22 p := by
  rw [logEqNegMulLog_2]; linarith [negMulLog_nonneg h0 h1]
/-- 证明 logAux_22 p ≤ 1。 -/ theorem logLeOne_3 {p : ℝ} (h0 : 0 ≤ p) : logAux_22 p ≤ 1 := by
  rw [logEqNegMulLog_2]; linarith [negMulLog_le_one_sub_self h0]
/-- 证明条件 ConcaveOn ℝ (Set.Ici 0) logAux_22。 -/ theorem concaveOnIci : ConcaveOn ℝ (Set.Ici 0) logAux_22 := by
  have : logAux_22 = fun p => id p + negMulLog p := funext logEqNegMulLog_2
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog
/-- 证明 logAux_22 x ≤ logAux_22 y。 -/ theorem logBound_95 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    logAux_22 x ≤ logAux_22 y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (logLeOne_3 hx).trans (by simp [logAux_22])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have ht0Aux : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1Aux : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have hNeA : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have hCombE : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := concaveOnIci.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) ht0Aux ht1Aux
      (by ring)
    simp only [smul_eq_mul] at this
    rw [hCombE] at this
    have h1 : logAux_22 1 = 1 := by simp [logAux_22]
    rw [h1] at this
    have := logLeOne_3 hx
    nlinarith
/-- 证明 binEntropy p ≤ logAux_22 p。 -/ theorem binEntropyLeLog_4 {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ logAux_22 p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, logEqNegMulLog_2]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]
/-- 估计 binEntropy p 的上界。 -/ theorem binEntropyLeLog_2 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ logAux_22 (2 * p * (1 - p)) := by
  have hq1Aux : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (binEntropyLeLog_4 h1).trans
      (logBound_95 h0 (by nlinarith) hq1Aux)
  · rw [← binEntropy_one_sub]
    exact (binEntropyLeLog_4 (by linarith)).trans
      (logBound_95 (by linarith) (by nlinarith) hq1Aux)
/-- 证明 logAux_22 p / 2 ≤ binEntropy p。 -/ theorem logLeBinEntropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    logAux_22 p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [logAux_22]
  have hl1Aux : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have hl2Aux : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left hl1Aux (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hl2Aux
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [logAux_22, negMulLog]
  nlinarith
/-- 以 μ.condEntropy B Y 作为左端的上界。 -/ theorem suppBound_2 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β)
    (hLamEq_15 : ∀ y, 2 * μ.massOf (fun ω => B ω ∧ Y ω = y) ≤ μ.massOf fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.massOf fun ω => Y ω = y) *
      logAux_22 ((μ.massOf fun ω => B ω ∧ Y ω = y) / μ.massOf fun ω => Y ω = y)) / 2 ≤ μ.condEntropy B Y := by
  rw [suppEq_8 μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.massOf fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.massOf fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.massOf fun ω => B ω ∧ Y ω = y) / (μ.massOf fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [hLamEq_15 y]
  have := logLeBinEntropy (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm
/-- 证明 μ.massOf B ≤ 2 * μ.condEntropy B Y。 -/ theorem mulBoundAux_201 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β)
    (hLamEq_15 : ∀ y, 2 * μ.massOf (fun ω => B ω ∧ Y ω = y) ≤ μ.massOf fun ω => Y ω = y) :
    μ.massOf B ≤ 2 * μ.condEntropy B Y := by
  have h := suppBound_2 μ hμ B Y hLamEq_15
  rw [← suppEq μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.massOf (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.massOf fun ω => Y ω = y) *
        logAux_22 ((μ.massOf fun ω => B ω ∧ Y ω = y) / μ.massOf fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.massOf fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.massOf fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.massOf fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := addEq_137 μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.massOf fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.massOf fun ω => B ω ∧ Y ω = y) / (μ.massOf fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (pLeLog (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith
end Corollaries.SumProduct.ConcaveOnIdConcaveOnTheory
end
end

/- P.M37893 -/
section
noncomputable section
namespace Corollaries.SumProduct.NegMulLogEqOrLtOfLeTheory
open Finset Real SuppLamTheory
/-- 用和定义 negMulLogAux_3。 -/ def negMulLogAux_3 (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)
/-- 规定 0 < θ 等条件。 -/ def LogCond_28 (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * logAux_22 (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * logAux_22 (θ / τ + 2 * θ) ≤ ε / 256
/-- 以 q * s - a 作为左端的上界。 -/ private theorem logLeMul_34 {a s q : ℝ} (ha : 0 ≤ a) (hasAux : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le hasAux
  · have hs : 0 < s := lt_of_lt_of_le h hasAux
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]
/-- 证明 a * Real.log a ≤ a * Real.log (a + b)。 -/ private theorem logBound_538 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha
/-- 证明 Real.log (1 / (1 - q)) ≤ 2 * q。 -/ private theorem logLeMul_29 {q : ℝ} (hq0Aux : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith
/-- 估计 negMulLogAux_3 a b 的上界。 -/ theorem logBound_614 {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0Aux : 0 < q) (hq1Aux : q < 1) :
    negMulLogAux_3 a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := logLeMul_34 ha (le_add_of_nonneg_right hb) hq0Aux
  have h2 := logLeMul_34 hb (le_add_of_nonneg_left ha) (sub_pos.mpr hq1Aux)
  unfold negMulLogAux_3
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]
/-- 证明 negMulLogAux_3 a b 非负。 -/ theorem valueNonneg_346 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ negMulLogAux_3 a b := by
  have h1 := logBound_538 ha hb
  have h2 := logBound_538 hb ha
  rw [add_comm b a] at h2
  unfold negMulLogAux_3
  simp only [Real.negMulLog]
  nlinarith [h1, h2]
/-- 估计有限和的上界。 -/ private theorem sumLeLog_22 {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (hC0Aux : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (hMaxBound_2 : ∀ k ∈ s, D k ≤ m) (hValuePos_26 : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (hpmAux : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, negMulLogAux_3 (C k) (D k) ≤ 2 * n * (logAux_22 (2 * θ) * (m * logAux_22 (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp hpmAux
  set q := 2 * θ * p / m with hq
  have hq0Aux : 0 < q := by positivity
  have hq1Aux : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have logAux_150 : Real.log (1 / (1 - q)) ≤ 2 * q := logLeMul_29 hq0Aux.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0Aux]; linarith)
  have step : ∀ k ∈ s, negMulLogAux_3 (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := logBound_614 (hC0Aux k hk) (hD0 k hk) hq0Aux (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left logAux_150 (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (hMaxBound_2 k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, negMulLogAux_3 (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, negMulLogAux_3 (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hmqAux : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have logAux_152 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : logAux_22 (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold logAux_22; ring
  have hφ2 : m * logAux_22 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logAux_22
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL1Aux : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp hpmAux
    linarith
  rw [hφ1, hφ2]
  rw [hmqAux, logAux_152] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]
/-- 估计有限和的上界。 -/ private theorem sumLeLog_26 {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (hA0Aux : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (hLamMembership : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    (hValuePos_26 : 0 < θ) (hθ : θ ≤ 1 / 16) (inl57 : 0 < τ) (diffExp : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (logAux_170 : 2 * logAux_22 (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (hpmAux : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, negMulLogAux_3 (A k) (B k) ≤ ε / 256 * n * (m * logAux_22 (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp hpmAux
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * logAux_22 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logAux_22
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp hpmAux
    linarith
  have hRangeEqInfinitePlace_2 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hLamMembership k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with finsuppSingle_53 | exp151
  ·
    set o := ε / 256 with ho
    have hONonneg_2 : 0 < o := by positivity
    have hPrimrecSuccEq : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := logLeMul_29 hONonneg_2.le hPrimrecSuccEq
    have hAlgNeZero : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, negMulLogAux_3 (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := logBound_614 (hA0Aux k hk) (hB0 k hk) hONonneg_2 (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, negMulLogAux_3 (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, negMulLogAux_3 (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact hRangeEqInfinitePlace_2 _ hAlgNeZero
    have hInrEq_2 : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ inl57 hp]; linarith
    have hplAux : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (diffExp.trans (mul_le_mul_of_nonneg_left hInrEq_2 hONonneg_2.le)) hp.le
      linarith
    have hB2 := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left hplAux hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have e3A : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, e3A, hB2, hsum]
  ·
    set ξ := θ / τ + 2 * θ with intermediateFieldMemAdjoinSimple_2
    have hValueNeZero_17 : 0 < ξ := by positivity
    have hLogEq_347 : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := logLeMul_29 hValueNeZero_17.le hξ
    have hAlgNeZero : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNeZero_17]; linarith)
    have step : ∀ k ∈ s, negMulLogAux_3 (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := logBound_614 (hA0Aux k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left hLogEq_347 (hA0Aux k hk)
      linarith
    have hSumEqBy_3 : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have hMulEqBy_22 : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ inl57]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [intermediateFieldMemAdjoinSimple_2]; nlinarith
    have hsum : ∑ k ∈ s, negMulLogAux_3 (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, negMulLogAux_3 (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact hRangeEqInfinitePlace_2 _ (by positivity)
    have hφ : logAux_22 ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold logAux_22; rw [one_div, Real.log_inv]; ring
    rw [hφ] at logAux_170
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left logAux_170 (by positivity)
    have e3A : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have e4 : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have e5 : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg e5 e3A, mul_nonneg e5 e4]
/-- 估计有限和的上界。 -/ theorem sumLeLog_6 {ε θ : ℝ} (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (hθ : LogCond_28 ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (hA0Aux : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (hC0Aux : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (hLamMembership : ∀ k ∈ s, A k ≤ p) (hMaxBound_2 : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (hpmAux : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (negMulLogAux_3 (A k) (B k) + negMulLogAux_3 (C k) (D k)) ≤
      ε / 128 * n * (m * logAux_22 (p / m) + m * w) := by
  obtain ⟨hValuePos_26, hAevalEqBound, hNegMulLog, τ, inl57, -, diffExp, hξ, logAux_170⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (hLamMembership k hk) (hA0Aux k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum hC0Aux hk).trans hCs) (hC0Aux k hk)
    have hz : ∑ k ∈ s, (negMulLogAux_3 (A k) (B k) + negMulLogAux_3 (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, negMulLogAux_3]
    rw [hz]
    have hm0 : 0 ≤ m := hpmAux
    simp only [zero_div, logAux_22, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp hpmAux
    have hCD := sumLeLog_22 s n hs C D hC0Aux hD0 hMaxBound_2 hValuePos_26 hAevalEqBound hp hpmAux hC
    have hAB := sumLeLog_26 s n hs A B hA0Aux hB0 hLamMembership hε hSubMemPow hValuePos_26 hAevalEqBound inl57 diffExp hξ logAux_170 hp hpmAux hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * logAux_22 (p / m) := by
      have hφ2 : m * logAux_22 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold logAux_22
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp hpmAux
        linarith
      rw [hφ2]
      nlinarith
    set M := m * logAux_22 (p / m)
    have hNLeAdd : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right hNegMulLog hNLeAdd
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, hNLeAdd, hmw]
end Corollaries.SumProduct.NegMulLogEqOrLtOfLeTheory
end
end

/- P.M50486 -/
section
noncomputable section
namespace Corollaries.SumProduct.LeMapSumFilterFilterTheory
open Finset Real SuppLamTheory ConcaveOnIdConcaveOnTheory
open scoped Classical
variable {Ω γ : Type}
/-- 给出 (μ.fiberPairLaw W).massOf E 的等价表达式。 -/ theorem suppEq_7 (μ : FiniteLaw Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.fiberPairLaw W).massOf E = ∑ y ∈ μ.supp.image W,
      (∑ p ∈ (μ.supp ×ˢ μ.supp).filter (fun p => (W p.1 = y ∧ W p.2 = y) ∧ E p), μ.w p.1 * μ.w p.2) /
        μ.massOf (fun ω => W ω = y) := by
  show ∑ p ∈ ((μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2).filter E,
    μ.w p.1 * μ.w p.2 / (μ.massOf fun ω => W ω = W p.1) = _
  rw [Finset.filter_filter, ← Finset.sum_fiberwise_of_maps_to (g := fun p => W p.1) (t := μ.supp.image W)
    (fun p hp => Finset.mem_image_of_mem W (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_div, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun p hp => ?_
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, ⟨h12, hE⟩, h1⟩
      exact ⟨hp, ⟨h1, h12.symm.trans h1⟩, hE⟩
    · rintro ⟨hp, ⟨h1, h2⟩, hE⟩
      exact ⟨hp, ⟨h1.trans h2.symm, hE⟩, h1⟩
  · rw [(Finset.mem_filter.mp hp).2.1.1]
/-- 证明含有限和的等式。 -/ theorem suppEq_24 (μ : FiniteLaw Ω) (B : Ω → Prop) (W : Ω → γ) :
    (μ.fiberPairLaw W).massOf (fun p => ¬ (B p.1 ↔ B p.2)) = ∑ y ∈ μ.supp.image W,
      2 * (μ.massOf fun ω => B ω ∧ W ω = y) * ((μ.massOf fun ω => W ω = y) - μ.massOf fun ω => B ω ∧ W ω = y) /
        μ.massOf (fun ω => W ω = y) := by
  rw [suppEq_7]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  set A := μ.supp.filter fun ω => B ω ∧ W ω = y
  set A' := μ.supp.filter fun ω => ¬ B ω ∧ W ω = y
  have hdis : Disjoint (A ×ˢ A') (A' ×ˢ A) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A, A', Finset.mem_filter, Finset.mem_product] at h1 h2
    exact h2.1.2.1 h1.1.2.1
  have hsplit := addEq_137 μ B (fun ω => W ω = y)
  have ha : (∑ ω ∈ A, μ.w ω) = μ.massOf fun ω => B ω ∧ W ω = y := by simp [A, FiniteLaw.massOf]
  have ha' : (∑ ω ∈ A', μ.w ω) = μ.massOf fun ω => ¬ B ω ∧ W ω = y := by simp [A', FiniteLaw.massOf]
  refine (Finset.sum_congr (s₂ := A ×ˢ A' ∪ A' ×ˢ A) ?_ (fun _ _ => rfl)).trans ?_
  · ext p
    simp only [A, A', Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  rw [Finset.sum_union hdis, Finset.sum_product, Finset.sum_product, ← Finset.sum_mul_sum,
    ← Finset.sum_mul_sum, ha, ha']
  rw [show (μ.massOf fun ω => W ω = y) - (μ.massOf fun ω => B ω ∧ W ω = y) = μ.massOf fun ω => ¬ B ω ∧ W ω = y by
    linarith]
  ring
/-- 估计 μ.condEntropy B W 的上界。 -/ theorem logBound_280 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (W : Ω → γ) :
    μ.condEntropy B W ≤ logAux_22 ((μ.fiberPairLaw W).massOf (fun p => ¬ (B p.1 ↔ B p.2))) := by
  rw [suppEq_8 μ hμ, suppEq_24 μ]
  set m : γ → ℝ := fun y => μ.massOf fun ω => W ω = y with hMulEqUnits
  set a : γ → ℝ := fun y => μ.massOf fun ω => B ω ∧ W ω = y with mvPowerSeriesSlice
  have hm0 : ∀ y, 0 ≤ m y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha0 : ∀ y, 0 ≤ a y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ham : ∀ y, a y ≤ m y := fun y => by
    have := addEq_137 μ B (fun ω => W ω = y)
    have : 0 ≤ μ.massOf fun ω => ¬ B ω ∧ W ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    simp only [mvPowerSeriesSlice, hMulEqUnits]; linarith
  have hq0Aux : ∀ y, 0 ≤ a y / m y := fun y => div_nonneg (ha0 y) (hm0 y)
  have hq1Aux : ∀ y, a y / m y ≤ 1 := fun y => div_le_one_of_le₀ (ham y) (hm0 y)
  have hsum : ∑ y ∈ μ.supp.image W, m y = 1 := by
    rw [← hμ.2]
    have := suppEq μ (fun _ => True) W
    simp only [true_and] at this
    rw [this]
    unfold FiniteLaw.massOf
    simp
  calc ∑ y ∈ μ.supp.image W, m y * binEntropy (a y / m y)
      ≤ ∑ y ∈ μ.supp.image W, m y * logAux_22 (2 * (a y / m y) * (1 - a y / m y)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (binEntropyLeLog_2 (hq0Aux y) (hq1Aux y)) (hm0 y)
    _ ≤ logAux_22 (∑ y ∈ μ.supp.image W, m y * (2 * (a y / m y) * (1 - a y / m y))) := by
        have := concaveOnIci.le_map_sum (t := μ.supp.image W) (w := m)
          (p := fun y => 2 * (a y / m y) * (1 - a y / m y)) (fun y _ => hm0 y) hsum
          (fun y _ => Set.mem_Ici.mpr (mul_nonneg (mul_nonneg zero_le_two (hq0Aux y)) (by linarith [hq1Aux y])))
        simpa only [smul_eq_mul] using this
    _ = logAux_22 (∑ y ∈ μ.supp.image W, 2 * a y * (m y - a y) / m y) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases eq_or_lt_of_le (hm0 y) with h | h
        · rw [← h]; simp
        · field_simp
/-- 化简左端为 1。 -/ theorem oneEq_157 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (W : Ω → γ) : (μ.fiberPairLaw W).massOf (fun _ => True) = 1 := by
  rw [suppEq_7, ← hμ.2]
  have hs := suppEq μ (fun _ => True) W
  simp only [true_and] at hs
  have hallAux : (μ.massOf fun _ => True) = ∑ ω ∈ μ.supp, μ.w ω := by simp [FiniteLaw.massOf]
  rw [← hallAux, ← hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  set S := μ.supp.filter fun ω => W ω = y
  have hm : (μ.massOf fun ω => W ω = y) = ∑ ω ∈ S, μ.w ω := by simp [S, FiniteLaw.massOf]
  have key : ∀ s : Finset (Ω × Ω), s = S ×ˢ S →
      (∑ p ∈ s, μ.w p.1 * μ.w p.2) / (μ.massOf fun ω => W ω = y) = μ.massOf fun ω => W ω = y := by
    intro s hs
    rw [hs, Finset.sum_product, ← Finset.sum_mul_sum, ← hm]
    rcases eq_or_lt_of_le (show 0 ≤ μ.massOf fun ω => W ω = y from Finset.sum_nonneg fun ω _ => hμ.1 ω) with h | h
    · rw [← h]; simp
    · field_simp
  apply key
  ext p
  simp only [S, Finset.mem_filter, Finset.mem_product, and_true]
  tauto
end Corollaries.SumProduct.LeMapSumFilterFilterTheory
end
end

/- P.M77182 -/
section
noncomputable section
namespace Corollaries.SumProduct.NatCastCardFilterFilterFalseOfMemTheory
open Finset Real
open scoped Classical
variable {Ω α : Type}
/-- 给出 ∑ k ∈ s, μ.massOf (E k) 的等价表达式。 -/ private theorem sumEqSupp (μ : FiniteLaw Ω) (s : Finset ℤ) (E : ℤ → Ω → Prop) [∀ k ω, Decidable (E k ω)] :
    ∑ k ∈ s, μ.massOf (E k) = ∑ ω ∈ μ.supp, μ.w ω * (#(s.filter fun k => E k ω) : ℝ) := by
  unfold FiniteLaw.massOf
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : E k ω <;> simp [h]
/-- 化简左端为 c * μ.massOf E。 -/ private theorem suppEqMul (μ : FiniteLaw Ω) (E : Ω → Prop) [DecidablePred E] (c : ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then c else 0) = c * μ.massOf E := by
  unfold FiniteLaw.massOf
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h, mul_comm]
/-- 证明 μ.massOf E 非负。 -/ private theorem valueNonneg_148 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 证明 (Finset.Ico a (a + n)).card = n。 -/ private theorem icoEqN (a : ℤ) (n : ℕ) : (Finset.Ico a (a + n)).card = n := by
  rw [Int.card_Ico]; omega
/-- 估计基数的上界。 -/ private theorem icoBound_5 (a : ℤ) (n r R : ℕ) (hRLeA : (R : ℤ) ≤ a) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (k < z ∧ ¬ k < z + v) ∧ P) : ℝ) ≤
      (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ v < -(r : ℤ) then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have swapApplyDef : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSpaceEqMemBallSelf : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => k < z ∧ ¬ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => k < z ∧ ¬ k < z + v)
    rw [icoEqN] at this
    exact_mod_cast this
  by_cases hz : (R : ℝ) < (z : ℝ)
  swap
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    have : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k hk h
      simp only [Finset.mem_Ico] at hk
      omega
    rw [this, ite_eq_right (fun h => hz h.1), ite_eq_right hz]
    simp
  by_cases hvAux : v < -(r : ℤ)
  · rw [ite_eq_left ⟨hz, hvAux⟩, ite_eq_left hz]
    linarith
  · have hsub : (Finset.Ico a (a + n)).filter (fun k => k < z ∧ ¬ k < z + v) ⊆ Finset.Ico (z - r) z := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      omega
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Ico] at h1
    have h2 : (z - (z - r)).toNat = r := by omega
    rw [h2] at h1
    rw [ite_eq_right (fun h => hvAux h.2), ite_eq_left hz, zero_add]
    exact_mod_cast h1
/-- 估计基数的上界。 -/ private theorem icoLeSub (a : ℤ) (n r R : ℕ) (z v : ℤ) (P : Prop) :
    (#((Finset.Ico a (a + n)).filter fun k => (¬ k < z ∧ k < z + v) ∧ P) : ℝ) ≤
      (if P ∧ a - R < v then (n : ℝ) else 0) +
        (if (P ∧ (R : ℝ) < (z : ℝ)) ∧ (r : ℤ) < v then (n : ℝ) else 0) +
        (if P ∧ (R : ℝ) < (z : ℝ) then (r : ℝ) else 0) := by
  by_cases hP : P
  swap
  · simp [hP]
  simp only [hP, and_true, true_and]
  have swapApplyDef : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSpaceEqMemBallSelf : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ n := by
    have := Finset.card_filter_le (Finset.Ico a (a + n)) (fun k => ¬ k < z ∧ k < z + v)
    rw [icoEqN] at this
    exact_mod_cast this
  have hi1 : (0 : ℝ) ≤ if a - R < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have hi2Aux : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v then (n : ℝ) else 0 := by split_ifs <;> linarith
  have hDivXE : (0 : ℝ) ≤ if (R : ℝ) < (z : ℝ) then (r : ℝ) else 0 := by split_ifs <;> linarith
  by_cases hz : (R : ℝ) < (z : ℝ)
  · by_cases hvAux : (r : ℤ) < v
    · rw [ite_eq_left (show (R : ℝ) < (z : ℝ) ∧ (r : ℤ) < v from ⟨hz, hvAux⟩)]
      linarith
    · have hsub : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) ⊆ Finset.Ico z (z + r) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        omega
      have h1 := Finset.card_le_card hsub
      rw [Int.card_Ico] at h1
      have h2 : (z + r - z).toNat = r := by omega
      rw [h2] at h1
      have h3 : (#((Finset.Ico a (a + n)).filter fun k => ¬ k < z ∧ k < z + v) : ℝ) ≤ r := by
        exact_mod_cast h1
      rw [ite_eq_left hz]
      linarith
  · have hz' : z ≤ (R : ℤ) := by exact_mod_cast not_lt.mp hz
    by_cases hvAux : a - R < v
    · rw [ite_eq_left hvAux]
      linarith
    · have : (Finset.Ico a (a + n)).filter (fun k => ¬ k < z ∧ k < z + v) = ∅ := by
        apply Finset.filter_false_of_mem
        intro k hk h
        simp only [Finset.mem_Ico] at hk
        omega
      rw [this]
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith
/-- 估计有限和的上界。 -/ theorem icoLeLam (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.massOf (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.massOf (fun ω => P (lam ω) (Z ω)) * μ.massOf (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (hRLeA : R ≤ a) (θ : ℝ) (hV₁ : μ.massOf (fun ω => V ω < -(r : ℤ)) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.massOf (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) ≤
      (n * θ + r) * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := valueNonneg_148 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  have hLeSuccOfLeEq : (R : ℤ) ≤ (a : ℤ) := by exact_mod_cast hRLeA
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.massOf (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        sumEqSupp μ _ (fun k ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ) then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (icoBound_5 (a : ℤ) n r R hLeSuccOfLeEq (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.massOf (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) +
          r * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [suppEqMul μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)),
          suppEqMul μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.massOf (fun ω => V ω < -(r : ℤ))) +
          r * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
    _ ≤ n * (μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = (n * θ + r) * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by ring
/-- 估计有限和的上界。 -/ theorem icoLeLam_2 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z V : Ω → ℤ) (lam : Ω → α)
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.massOf (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.massOf (fun ω => P (lam ω) (Z ω)) * μ.massOf (fun ω => Q (V ω)))
    (l : α) (R a n r : ℕ) (θ : ℝ) (hV₂ : μ.massOf (fun ω => (r : ℤ) < V ω) ≤ θ) :
    ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.massOf (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) ≤
      n * (μ.massOf (fun ω => lam ω = l) * μ.massOf (fun ω => (a : ℤ) - R < V ω)) +
        (n * θ + r) * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
  have hp := valueNonneg_148 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
  calc ∑ k ∈ Finset.Ico (a : ℤ) (a + n), μ.massOf (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
      = ∑ ω ∈ μ.supp, μ.w ω *
          (#((Finset.Ico (a : ℤ) (a + n)).filter fun k => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) : ℝ) :=
        sumEqSupp μ _ (fun k ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l)
    _ ≤ ∑ ω ∈ μ.supp, μ.w ω *
          ((if lam ω = l ∧ (a : ℤ) - R < V ω then (n : ℝ) else 0) +
            (if (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω then (n : ℝ) else 0) +
            (if lam ω = l ∧ (R : ℝ) < (Z ω : ℝ) then (r : ℝ) else 0)) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (icoLeSub (a : ℤ) n r R (Z ω) (V ω) (lam ω = l)) (hμ.1 ω)
    _ = n * μ.massOf (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω) +
          n * μ.massOf (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
          r * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [suppEqMul μ (fun ω => lam ω = l ∧ (a : ℤ) - R < V ω),
          suppEqMul μ (fun ω => (lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω),
          suppEqMul μ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))]
    _ = n * (μ.massOf (fun ω => lam ω = l) * μ.massOf (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * μ.massOf (fun ω => (r : ℤ) < V ω)) +
          r * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by
        rw [hind (fun l' _ => l' = l) (fun v => (a : ℤ) - R < v),
          hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
    _ ≤ n * (μ.massOf (fun ω => lam ω = l) * μ.massOf (fun ω => (a : ℤ) - R < V ω)) +
          n * (μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) * θ) +
          r * μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) := by gcongr
    _ = _ := by ring
end Corollaries.SumProduct.NatCastCardFilterFilterFalseOfMemTheory
end
end

/- P.M52581 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumPropSumProductRightTheory
open Finset Real SuppLamTheory ConcaveOnIdConcaveOnTheory NegMulLogEqOrLtOfLeTheory NatCastCardFilterFilterFalseOfMemTheory
open scoped Classical
variable {Ω α β γ : Type}
/-- 用有限和定义 suppImage。 -/ def suppImage (μ : FiniteLaw Ω) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) : ℝ :=
  ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l) *
    logAux_22 (μ.massOf (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) / μ.massOf (fun ω => lam ω = l))
/-- 证明 μ.massOf E 非负。 -/ private theorem valueNonneg_148 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private theorem unfoldMatrixLe_5 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf E = μ.massOf F。 -/ private theorem propextEq_2 (μ : FiniteLaw Ω) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : μ.massOf E = μ.massOf F := by
  have : E = F := funext fun ω => propext (h ω)
  subst this; rfl
/-- 证明 0 ≤ μ.massOf E / μ.massOf F 等条件。 -/ private theorem valueNonneg_442 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    0 ≤ μ.massOf E / μ.massOf F ∧ μ.massOf E / μ.massOf F ≤ 1 :=
  ⟨div_nonneg (valueNonneg_148 μ hμ E) (valueNonneg_148 μ hμ F), div_le_one_of_le₀ (unfoldMatrixLe_5 μ hμ h) (valueNonneg_148 μ hμ F)⟩
/-- 证明 suppImage μ Z lam t 非负。 -/ theorem suppImageNonneg (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    0 ≤ suppImage μ Z lam t := by
  refine Finset.sum_nonneg fun l _ => mul_nonneg (valueNonneg_148 μ hμ _) ?_
  obtain ⟨h0, h1⟩ := valueNonneg_442 μ hμ (E := fun ω => lam ω = l ∧ t < (Z ω : ℝ)) (F := fun ω => lam ω = l)
    (fun ω h => h.1)
  exact h0.trans (pLeLog h0 h1)
/-- 给出 μ.condEntropy B Y 的等价表达式。 -/ theorem suppEq_15 (μ : FiniteLaw Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.condEntropy B Y = ∑ y ∈ μ.supp.image Y,
      negMulLogAux_3 (μ.massOf fun ω => B ω ∧ Y ω = y) (μ.massOf fun ω => ¬ B ω ∧ Y ω = y) := by
  unfold FiniteLaw.condEntropy
  rw [suppEq_4]
  unfold FiniteLaw.entropyOf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := addEq_137 μ B (fun ω => Y ω = y)
  unfold negMulLogAux_3
  rw [h]
/-- 将左端的条件熵写成右端的有限和。 -/ theorem suppEq_21 (μ : FiniteLaw Ω) (B g : Ω → Prop) (Y : Ω → β) :
    μ.condEntropy B (fun ω => (g ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLogAux_3 (μ.massOf fun ω => B ω ∧ g ω ∧ Y ω = y) (μ.massOf fun ω => ¬ B ω ∧ g ω ∧ Y ω = y) +
        negMulLogAux_3 (μ.massOf fun ω => B ω ∧ ¬ g ω ∧ Y ω = y) (μ.massOf fun ω => ¬ B ω ∧ ¬ g ω ∧ Y ω = y)) := by
  rw [suppEq_15]
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_Prop]
    congr 1 <;> congr 1 <;> (apply propextEq_2; intro ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have hz : ∀ E : Ω → Prop, (∀ ω, E ω → (g ω, Y ω) = p) → μ.massOf E = 0 := by
      intro E hE
      unfold FiniteLaw.massOf
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hE ω hω.2]
      convert Finset.mem_image_of_mem (fun ω => (g ω, Y ω)) hω.1
    rw [hz _ (fun ω h => h.2), hz _ (fun ω h => h.2)]
    simp [negMulLogAux_3]
/-- 证明给定的和界。 -/ theorem suppImageBound_5 (hL : EntropyRules) {ε θ : ℝ} (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    (hθ : LogCond_28 ε θ) (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z V : Ω → ℤ) (lam : Ω → α) (W : Ω → γ)
    (hW : μ.Determines W (fun ω => (lam ω, Z ω + V ω)))
    (hind : ∀ (P : α → ℤ → Prop) (Q : ℤ → Prop), μ.massOf (fun ω => P (lam ω) (Z ω) ∧ Q (V ω)) =
      μ.massOf (fun ω => P (lam ω) (Z ω)) * μ.massOf (fun ω => Q (V ω)))
    (hLamEq_15 : ∀ l, 2 * μ.massOf (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => lam ω = l)
    (hNCImpl : ∀ k : ℤ, 0 ≤ k → μ.condEntropy (fun ω => k < Z ω) lam = 0 ∨
      ε * μ.condEntropy (fun ω => k < Z ω) lam < μ.condEntropy (fun ω => k < Z ω) W)
    (R a n r : ℕ) (hRLeA : R ≤ a) (hn : 1 ≤ n) (hr : (r : ℝ) ≤ θ * n)
    (hV₁ : μ.massOf (fun ω => V ω < -(r : ℤ)) ≤ θ) (hV₂ : μ.massOf (fun ω => (r : ℤ) < V ω) ≤ θ)
    (hV₃ : μ.massOf (fun ω => (a : ℤ) - R < V ω) ≤ θ) :
    suppImage μ Z lam ((a + n - 1 : ℕ) : ℝ) ≤
      (suppImage μ Z lam R + μ.massOf (fun ω => (a : ℤ) - R < V ω)) / 64 := by
  set w := μ.massOf (fun ω => (a : ℤ) - R < V ω) with algebraMapAux_188
  set negStep := suppImage μ Z lam ((a + n - 1 : ℕ) : ℝ) with submodCondSuppImage
  set FinrankAbsValCond := suppImage μ Z lam R with suppImageLam
  have hw0 : 0 ≤ w := valueNonneg_148 μ hμ _
  have hSubMemIdeal : 0 ≤ FinrankAbsValCond := suppImageNonneg μ hμ Z lam _
  have hValuePos_26 : 0 < θ := hθ.1
  set s := Finset.Ico (a : ℤ) (a + n) with hs_defImpl
  have hs : s.card = n := by simp [hs_defImpl]
  have hmem : ∀ k ∈ s, (a : ℤ) ≤ k ∧ k < a + n := fun k hk => Finset.mem_Ico.mp hk
  have hr2Aux : (n : ℝ) * θ + r ≤ 2 * n * θ := by linarith
  have hInrMembership : ∑ l ∈ μ.supp.image lam, μ.massOf (fun ω => lam ω = l) = 1 := by
    have h := suppEq μ (fun _ => True) lam
    simp only [true_and] at h
    rw [h]
    unfold FiniteLaw.massOf
    simpa using hμ.2
  have hupAux : ∑ k ∈ s, μ.condEntropy (fun ω => k < Z ω) W ≤ ε / 128 * n * (FinrankAbsValCond + w) := by
    calc ∑ k ∈ s, μ.condEntropy (fun ω => k < Z ω) W
        ≤ ∑ k ∈ s, ∑ l ∈ μ.supp.image lam,
            (negMulLogAux_3 (μ.massOf fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.massOf fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              negMulLogAux_3 (μ.massOf fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.massOf fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdetAux : μ.Determines W (fun ω => (k < Z ω + V ω, lam ω)) := by
            intro ω hω ω' hSc4 h
            have h' := hW ω hω ω' hSc4 h
            simp only [Prod.mk.injEq] at h' ⊢
            exact ⟨by rw [h'.2], h'.1⟩
          have h1 := (hL μ (fun ω => k < Z ω) (fun ω => (k < Z ω + V ω, lam ω)) W hμ).2.2.2.1 hdetAux
          rw [suppEq_21] at h1
          exact h1
      _ = ∑ l ∈ μ.supp.image lam, ∑ k ∈ s,
            (negMulLogAux_3 (μ.massOf fun ω => k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                (μ.massOf fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l) +
              negMulLogAux_3 (μ.massOf fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                (μ.massOf fun ω => ¬ k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)) := Finset.sum_comm
      _ ≤ ∑ l ∈ μ.supp.image lam, ε / 128 * n * (μ.massOf (fun ω => lam ω = l) *
            logAux_22 (μ.massOf (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ)) / μ.massOf (fun ω => lam ω = l)) +
            μ.massOf (fun ω => lam ω = l) * w) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hdownImpl := icoLeLam μ hμ Z V lam hind l R a n r hRLeA θ hV₁
          have hLamEq_66 := icoLeLam_2 μ hμ Z V lam hind l R a n r θ hV₂
          have hp0 := valueNonneg_148 μ hμ (fun ω => lam ω = l ∧ (R : ℝ) < (Z ω : ℝ))
          refine sumLeLog_6 hε hSubMemPow hθ s n hs _ _ _ _ _ _ w
            (fun k _ => valueNonneg_148 μ hμ _) (fun k _ => valueNonneg_148 μ hμ _)
            (fun k _ => valueNonneg_148 μ hμ _) (fun k _ => valueNonneg_148 μ hμ _) ?_ ?_ hp0
            (unfoldMatrixLe_5 μ hμ fun ω h => h.1) hw0 hV₃ ?_ ?_
          · intro k hk
            refine unfoldMatrixLe_5 μ hμ fun ω h => ⟨h.2.2, ?_⟩
            have : (R : ℤ) < Z ω := by have := (hmem k hk).1; omega
            exact_mod_cast this
          · intro k _
            exact unfoldMatrixLe_5 μ hμ fun ω h => h.2.2
          · calc ∑ k ∈ s, μ.massOf (fun ω => k < Z ω ∧ ¬ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.massOf (fun ω => (k < Z ω ∧ ¬ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => propextEq_2 μ fun ω => and_assoc.symm
              _ ≤ _ := hdownImpl
              _ ≤ _ := mul_le_mul_of_nonneg_right hr2Aux hp0
          · calc ∑ k ∈ s, μ.massOf (fun ω => ¬ k < Z ω ∧ k < Z ω + V ω ∧ lam ω = l)
                = ∑ k ∈ s, μ.massOf (fun ω => (¬ k < Z ω ∧ k < Z ω + V ω) ∧ lam ω = l) :=
                  Finset.sum_congr rfl fun k _ => propextEq_2 μ fun ω => and_assoc.symm
              _ ≤ _ := hLamEq_66
              _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right hr2Aux hp0
                nlinarith
      _ = ε / 128 * n * (FinrankAbsValCond + w) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hInrMembership, one_mul]
          rfl
  have hlowAux : ∀ k ∈ s, negStep / 2 ≤ μ.condEntropy (fun ω => k < Z ω) lam := by
    intro k hk
    have hk0Aux : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    have hkT : k ≤ ((a + n - 1 : ℕ) : ℤ) := by have := (hmem k hk).2; omega
    refine le_trans ?_ (suppBound_2 μ hμ (fun ω => k < Z ω) lam ?_)
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (valueNonneg_148 μ hμ _)
      have himp : ∀ ω, (lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ)) → (k < Z ω ∧ lam ω = l) := by
        intro ω h
        have : ((a + n - 1 : ℕ) : ℤ) < Z ω := by exact_mod_cast h.2
        exact ⟨by omega, h.1⟩
      obtain ⟨h0, -⟩ := valueNonneg_442 μ hμ (E := fun ω => lam ω = l ∧ ((a + n - 1 : ℕ) : ℝ) < (Z ω : ℝ))
        (F := fun ω => lam ω = l) (fun ω h => h.1)
      obtain ⟨-, h1⟩ := valueNonneg_442 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l)
        (F := fun ω => lam ω = l) (fun ω h => h.2)
      exact logBound_95 h0
        (div_le_div_of_nonneg_right (unfoldMatrixLe_5 μ hμ himp) (valueNonneg_148 μ hμ _)) h1
    · intro l
      refine le_trans ?_ (hLamEq_15 l)
      have := unfoldMatrixLe_5 μ hμ (E := fun ω => k < Z ω ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
        (fun ω h => ⟨h.2, by omega⟩)
      linarith
  by_contra hcon'
  have hcon := not_le.mp hcon'
  have onePointZMod_41 : 0 < negStep := lt_of_le_of_lt (by positivity) hcon
  have hNeA : s.Nonempty := by
    rw [← Finset.card_pos, hs]; omega
  have hstrict : ∀ k ∈ s, ε * (negStep / 2) < μ.condEntropy (fun ω => k < Z ω) W := by
    intro k hk
    have hl := hlowAux k hk
    have hk0Aux : 0 ≤ k := le_trans (Int.natCast_nonneg a) (hmem k hk).1
    rcases hNCImpl k hk0Aux with h0 | h1
    · linarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl hε.le) h1
  have hsum := Finset.sum_lt_sum_of_nonempty hNeA hstrict
  rw [Finset.sum_const, hs, nsmul_eq_mul] at hsum
  have h2 := lt_of_lt_of_le hsum hupAux
  have e1 : (n : ℝ) * (ε * (negStep / 2)) = (n * ε / 2) * negStep := by ring
  have e2 : ε / 128 * n * (FinrankAbsValCond + w) = (n * ε / 2) * ((FinrankAbsValCond + w) / 64) := by ring
  rw [e1, e2] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := lt_of_mul_lt_mul_left h2 (by positivity)
  linarith
end Corollaries.SumProduct.SumPropSumProductRightTheory
end
end

/- P.M76293 -/
section
noncomputable section
namespace Corollaries.SumProduct.NegMulLogZeroDivSqrtTheory
open Real SuppLamTheory
/-- 证明给定的和界。 -/ theorem negMulLogLeLog_2 {c b q : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hq : 0 < q) (hq1Aux : q < 1) :
    negMulLog c + negMulLog b - negMulLog (c + b) ≤ c * -Real.log q + b * -Real.log (1 - q) := by
  have hlq : Real.log q < 0 := Real.log_neg hq hq1Aux
  have hLogEq_15 : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  rcases hc.eq_or_lt with rfl | hc'
  · simp only [negMulLog_zero, zero_add, sub_self, zero_mul]
    nlinarith
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [negMulLog_zero, add_zero, sub_self, zero_mul]
    nlinarith
  have hcb : 0 < c + b := by linarith
  have hq' : 0 < 1 - q := by linarith
  have h1 : Real.log (q * (c + b) / c) ≤ q * (c + b) / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((1 - q) * (c + b) / b) ≤ (1 - q) * (c + b) / b - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hc'.ne', Real.log_mul hq.ne' hcb.ne'] at h1
  rw [Real.log_div (by positivity) hb'.ne', Real.log_mul hq'.ne' hcb.ne'] at h2
  have e1 : c * (q * (c + b) / c - 1) = q * (c + b) - c := by field_simp
  have e2 : b * ((1 - q) * (c + b) / b - 1) = (1 - q) * (c + b) - b := by field_simp
  have m1 := mul_le_mul_of_nonneg_left h1 hc
  have prodEqMul := mul_le_mul_of_nonneg_left h2 hb
  simp only [negMulLog]
  nlinarith [m1, prodEqMul, e1, e2]
/-- 证明 -Real.log (1 - x) ≤ 2 * x。 -/ private lemma logBound_72 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
  have hi : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hvAux : (1 - x)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  nlinarith
/-- 证明 x * -Real.log x ≤ 2 * Real.sqrt x。 -/ private lemma logLeSqrt_6 {x : ℝ} (hx : 0 < x) : x * -Real.log x ≤ 2 * Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hxy : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hxy]
    rw [Real.log_pow]; push_cast; ring
  have h1 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h1
  have h2 : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by rw [← div_eq_mul_inv, Real.div_sqrt]
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  rw [hl]
  nlinarith
/-- 选取 t 使 0 < t。 -/ private lemma logPos_33 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * s ^ 2 * P * -Real.log t + -Real.log (1 - t) ≤ om * logAux_22 P + δ := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  rcases hP.eq_or_lt with hP0 | hP0
  · subst hP0
    refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    have := logBound_72 (le_min (by positivity) (by norm_num)) (min_le_right (δ / 2) (1 / 2))
    have := min_le_left (δ / 2) (1 / 2)
    simp only [mul_zero, zero_mul, zero_add, hφ]
    linarith
  · have ht : 2 * s ^ 2 * P ≤ 1 / 2 := by nlinarith
    refine ⟨2 * s ^ 2 * P, by positivity, by linarith, ?_⟩
    have h1 := logBound_72 (by positivity)     ht
    have h2 : Real.log (2 * s ^ 2 * P) = Real.log (2 * s ^ 2) + Real.log P :=
      Real.log_mul (by positivity) hP0.ne'
    have h3 := logLeSqrt_6 (show 0             < 2 * s ^ 2 by positivity)
    have h4 : Real.sqrt (2 * s ^ 2) ≤ 2 * s := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h5 : 2 * s ^ 2 * P * -Real.log (2 * s ^ 2) ≤ 4 * s * P := by
      have := mul_le_mul_of_nonneg_right h3 hP
      nlinarith
    have h6Aux : 2 * s ^ 2 * (P * -Real.log P) ≤ om * (P * -Real.log P) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hAevalEq_13
    have h8Aux : 4 * s + 4 * s ^ 2 ≤ om := by nlinarith
    have h7 : 4 * s * P + 4 * s ^ 2 * P ≤ om * P := by
      have := mul_le_mul_of_nonneg_right h8Aux hP
      linarith
    have e : 2 * s ^ 2 * P * -(Real.log (2 * s ^ 2) + Real.log P) =
        2 * s ^ 2 * P * -Real.log (2 * s ^ 2) + 2 * s ^ 2 * (P * -Real.log P) := by ring
    rw [h2, hφ, e]
    nlinarith
/-- 选取 q 使 0 < q。 -/ private lemma logPos_34 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w)
    (hs2Aux : Real.log s ≤ (1 / om) * Real.log om) (hPs : P < s) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logAux_22 P + 2 * om * w := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  refine ⟨om, pEqZero_2, by linarith, ?_⟩
  have h1 := logBound_72 pEqZero_2.le (by linarith)
  have h2 : P * -Real.log om ≤ om * (P * -Real.log P) := by
    rcases hP.eq_or_lt with hP0 | hP0
    · subst hP0; simp
    · have h3 : Real.log P < Real.log s := Real.log_lt_log hP0 hPs
      have h4 : -Real.log om ≤ om * -Real.log P := by
        have : om * Real.log P ≤ Real.log om := by
          have := mul_le_mul_of_nonneg_left (hs2Aux.trans' h3.le) pEqZero_2.le
          rwa [← mul_assoc, mul_one_div_cancel pEqZero_2.ne', one_mul] at this
        linarith
      have := mul_le_mul_of_nonneg_left h4 hP
      linarith
  have h6Aux : (2 * s ^ 2 * P + w) * -Real.log (1 - om) ≤ (2 * s ^ 2 * P + w) * (2 * om) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h7 : 2 * s ^ 2 ≤ 1 := by nlinarith
  have h8Aux := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * om * P)
  have e3A : (2 * s ^ 2 * P + w) * (2 * om) = 2 * om * P * (2 * s ^ 2) + 2 * om * w := by ring
  have e4 : 2 * om * (P + P * -Real.log P) = 2 * om * P * 1 + 2 * om * (P * -Real.log P) := by ring
  have h9Aux : 0 ≤ om * (P * -Real.log P) := by positivity
  rw [hφ, e4]
  linarith
/-- 选取 q 使 0 < q。 -/ private lemma logPos_28 {om s P : ℝ} (pEqZero_2 : 0 < om) (hom1 : om ≤ 1 / 256) (hs0 : 0 < s) (hs1 : s ≤ om ^ 2 / 64)
    (hSBound_16 : s ≤ om / 16384) (hP : 0 ≤ P) (hP1 : P ≤ 1) {w : ℝ} (hw : 0 ≤ w) (hAlgebraMapEq_13 : w ≤ s ^ 2) (hPs : s ≤ P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logAux_22 P + 2 * om * w := by
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  have hs1' : s ≤ 1 := by linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = 2 * s ^ 2 + s := ⟨_, rfl⟩
  have hValueNeZero_17 : 0 < ξ := by rw [hξ]; positivity
  have hss : s ^ 2 ≤ s := by nlinarith
  have hAlgOfSizeGt : ξ ≤ 3 * s := by rw [hξ]; linarith
  have hValueEqZero_25 : ξ ≤ om / 4096 := by linarith
  refine ⟨1 / (1 + ξ), by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
  have e1 : -Real.log (1 / (1 + ξ)) = Real.log (1 + ξ) := by rw [one_div, Real.log_inv, neg_neg]
  have e2 : -Real.log (1 - 1 / (1 + ξ)) = Real.log (1 + ξ) - Real.log ξ := by
    have : 1 - 1 / (1 + ξ) = ξ / (1 + ξ) := by field_simp; ring
    rw [this, Real.log_div hValueNeZero_17.ne' (by linarith)]; ring
  have l1 : Real.log (1 + ξ) ≤ ξ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ξ by linarith); linarith
  have l2A := logLeSqrt_6 hValueNeZero_17
  have expLeNorm : Real.sqrt ξ ≤ om / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 3 * s ≤ (om / 4) ^ 2 := by nlinarith
    linarith
  have hsP : s ^ 2 ≤ s * P := by rw [sq]; exact mul_le_mul_of_nonneg_left hPs hs0.le
  have hb : 2 * s ^ 2 * P + w ≤ ξ * P := by
    have : ξ * P = 2 * s ^ 2 * P + s * P := by rw [hξ]; ring
    linarith
  have logAux_152 : 0 ≤ Real.log (1 + ξ) - Real.log ξ := by
    have := Real.log_le_log hValueNeZero_17 (show ξ ≤ 1 + ξ by linarith); linarith
  rw [e1, e2]
  have k1A : (2 * s ^ 2 * P + w) * (Real.log (1 + ξ) - Real.log ξ) ≤ ξ * P * (ξ + -Real.log ξ) :=
    mul_le_mul hb (by linarith) logAux_152 (by positivity)
  have k2A : ξ * P * (ξ + -Real.log ξ) ≤ P * (ξ * ξ + 2 * Real.sqrt ξ) := by
    have := mul_le_mul_of_nonneg_left l2A hP
    have e : ξ * P * (ξ + -Real.log ξ) = P * (ξ * ξ) + P * (ξ * -Real.log ξ) := by ring
    have e' : P * (ξ * ξ + 2 * Real.sqrt ξ) = P * (ξ * ξ) + P * (2 * Real.sqrt ξ) := by ring
    linarith
  have k3 : P * Real.log (1 + ξ) ≤ P * ξ := mul_le_mul_of_nonneg_left l1 hP
  have k4 : ξ * ξ + ξ + 2 * Real.sqrt ξ ≤ om := by
    have : ξ * ξ ≤ ξ := by nlinarith
    linarith
  have k5 := mul_le_mul_of_nonneg_left k4 hP
  have k6 : P * (ξ * ξ + ξ + 2 * Real.sqrt ξ) = P * ξ + P * (ξ * ξ + 2 * Real.sqrt ξ) := by ring
  have frameA6 : 0 ≤ om * w := by positivity
  have frame7 : 0 ≤ om * (P * -Real.log P) := by positivity
  have frameAux_21 : 0 ≤ P * om := by positivity
  have e5 : 2 * om * (P + P * -Real.log P) = 2 * (P * om) + 2 * (om * (P * -Real.log P)) := by ring
  rw [hφ, e5]
  linarith
/-- 选取 θ 使 0 < θ。 -/ theorem logPos6 (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧
    ∀ P w δ : ℝ, 0 ≤ P → P ≤ 1 → 0 ≤ w → w ≤ θ → 0 < δ → ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * P * -Real.log t + -Real.log (1 - t) + P * -Real.log q + (2 * θ * P + w) * -Real.log (1 - q) ≤
        3 * ε / 256 * (logAux_22 P + w) + δ := by
  obtain ⟨om, hom⟩ : ∃ om : ℝ, om = ε / 256 := ⟨_, rfl⟩
  have pEqZero_2 : 0 < om := by rw [hom]; positivity
  have hom1 : om ≤ 1 / 256 := by rw [hom]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (by positivity) (Real.exp_pos _)
  have hs1 : s ≤ om ^ 2 / 64 := hs ▸ min_le_left _ _
  have hs2Aux : Real.log s ≤ (1 / om) * Real.log om := by
    have := min_le_right (om ^ 2 / 64) (Real.exp ((1 / om) * Real.log om))
    calc Real.log s ≤ Real.log (Real.exp ((1 / om) * Real.log om)) := Real.log_le_log hs0 (hs ▸ this)
      _ = _ := Real.log_exp _
  have hSBound_16 : s ≤ om / 16384 := by nlinarith
  refine ⟨s ^ 2, by positivity, by nlinarith, ?_⟩
  intro P w δ hP hP1 hw hAlgebraMapEq_13 hδ
  have hLogLeS : Real.log P ≤ 0 := Real.log_nonpos hP hP1
  have hφ : logAux_22 P = P + P * -Real.log P := by unfold logAux_22; ring
  have hAevalEq_13 : 0 ≤ P * -Real.log P := mul_nonneg hP (by linarith)
  obtain ⟨t, ht0Aux, ht1Aux, htbAux⟩ := logPos_33 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hδ
  obtain ⟨q, hq0Aux, hq1Aux, hqb⟩ : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      P * -Real.log q + (2 * s ^ 2 * P + w) * -Real.log (1 - q) ≤ 2 * om * logAux_22 P + 2 * om * w := by
    rcases lt_or_ge P s with hPs | hPs
    · exact logPos_34 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hw hs2Aux hPs
    · exact logPos_28 pEqZero_2 hom1 hs0 hs1 hSBound_16 hP hP1 hw hAlgebraMapEq_13 hPs
  refine ⟨t, q, ht0Aux, ht1Aux, hq0Aux, hq1Aux, ?_⟩
  have hConstEqZero : 0 ≤ logAux_22 P := by rw [hφ]; linarith
  have : 3 * ε / 256 = 3 * om := by rw [hom]; ring
  rw [this]
  have h9Aux : 0 ≤ om * logAux_22 P := by positivity
  have h10Aux : 0 ≤ om * w := by positivity
  linarith
end Corollaries.SumProduct.NegMulLogZeroDivSqrtTheory
end
end

/- P.M63878 -/
section
noncomputable section
namespace Corollaries.SumProduct.FilterFilterSumFiberwiseOfMapsToTheory
open Finset Real
open scoped Classical
variable {Ω β : Type}
/-- 估计 μ.condEntropy B Y 的上界。 -/ theorem suppBound (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.condEntropy B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.massOf fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.massOf fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold FiniteLaw.condEntropy
  rw [ConcaveOnIdConcaveOnTheory.suppEq_4]
  unfold FiniteLaw.entropyOf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := ConcaveOnIdConcaveOnTheory.addEq_137 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.massOf fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.massOf fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact NegMulLogZeroDivSqrtTheory.negMulLogLeLog_2 ha hb (hq y).1 (hq y).2
/-- 给出有限和的等价表达式。 -/ theorem suppEq_20 (μ : FiniteLaw Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.massOf fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold FiniteLaw.massOf
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]
/-- 估计 μ.condEntropy B Y 的上界。 -/ theorem logBound_501 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.condEntropy B Y ≤ μ.meanOf fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (suppBound μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, suppEq_20 μ B Y (fun y => -Real.log (q y)),
    suppEq_20 μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold FiniteLaw.meanOf
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]
end Corollaries.SumProduct.FilterFilterSumFiberwiseOfMapsToTheory
end
end

/- P.M18792 -/
section
noncomputable section
namespace Corollaries.SumProduct.SumPropEqIffIffTheory
open Finset Real
open scoped Classical
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma unfoldMatrixLe_2 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 比较条件熵与有限和。 -/ theorem suppBound_3 (bGt : EntropyRules) {Ω δ γ : Type} (μ : FiniteLaw Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.IsProbability) (hdetAux : μ.Determines W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (ht0Aux : ∀ l, 0 < t l) (ht1Aux : ∀ l, t l < 1) (hq0Aux : ∀ l, 0 < q l) (hq1Aux : ∀ l, q l < 1) :
    μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.massOf fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.massOf fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.massOf fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.massOf fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, ht0Aux, ht1Aux, hq0Aux, hq1Aux]
  have hdet' : μ.Determines W Y := by
    intro ω hω ω' hSc4 h
    have := hdetAux ω hω ω' hSc4 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have step1A : μ.condEntropy x W ≤ μ.condEntropy x Y := (bGt μ x Y W hμ).2.2.2.1 hdet'
  have step2Impl := FilterFilterSumFiberwiseOfMapsToTheory.suppBound μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.massOf fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.massOf fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.massOf fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (valueNonneg_44 μ hμ _) (hnl y).1) (mul_nonneg (valueNonneg_44 μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.condEntropy x W ≤ _ := step1A.trans step2Impl
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have hLogLePow_11 : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [hLogLePow_11, hQF]
      have n1 := hnl (True, l)
      have n2A := hnl (False, l)
      rw [hLogLePow_11] at n1
      rw [hQF] at n2A
      have e1 : (μ.massOf fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.massOf fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.massOf fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.massOf fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have e3A : (μ.massOf fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.massOf fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have e4 : (μ.massOf fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.massOf fun ω => c ω = l :=
        unfoldMatrixLe_2 μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have f3A := mul_le_mul_of_nonneg_right e3A n2A.1
      have f4 := mul_le_mul_of_nonneg_right e4 n2A.2
      linarith
end Corollaries.SumProduct.SumPropEqIffIffTheory
end
end

/- P.M26279 -/
section
noncomputable section
namespace Corollaries.SumProduct.IfFalseSumFilterTheory
open Finset
open scoped Classical
/-- 估计 ∑ j ∈ range R, μ.massOf (E j) 的上界。 -/ theorem rangeLeMul_3 {Ω : Type} (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (R K : ℕ) (E : ℕ → Ω → Prop) (F : Ω → Prop)
    (hEF : ∀ j ω, E j ω → F ω) (hK : ∀ ω, #((range R).filter fun j => E j ω) ≤ K) :
    ∑ j ∈ range R, μ.massOf (E j) ≤ K * μ.massOf F := by
  unfold FiniteLaw.massOf
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hw := hμ.1 ω
  by_cases hF : F ω
  · simp only [hF, if_true]
    have : ∑ j ∈ range R, (if E j ω then μ.w ω else 0) = #((range R).filter fun j => E j ω) * μ.w ω := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK ω) hw
  · simp only [hF, if_false, mul_zero]
    exact (Finset.sum_eq_zero fun j _ => by simp [show ¬ E j ω from fun h => hF (hEF j ω h)]).le
end Corollaries.SumProduct.IfFalseSumFilterTheory
end
end

/- P.M95083 -/
section
noncomputable section
namespace Corollaries.SumProduct.MulEdivAddEmodEmodLtOfPosTheory
open Finset NumberField IsDedekindDomain SubringOrderCond
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))
/-- 用差定义 addSubgroupAux_21。 -/ def addSubgroupAux_21 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ SubringOrderCond.addSubgroupAux_16 q k}
/-- 取值为 ((Δ : ℤ) + 2) / 3。 -/ def analyticAtEqEval (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3
/-- 取值为 Δ - analyticAtEqEval Δ + 1。 -/ def lift (Δ : ℕ) : ℤ := Δ - analyticAtEqEval Δ + 1
/-- 用整数阶数定义 exLogCard。 -/ def exLogCard (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + analyticAtEqEval Δ * ((signedOrder q c - m c) / analyticAtEqEval Δ)
/-- 证明 analyticAtEqEval Δ 为正。 -/ theorem valuePos_80 {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < analyticAtEqEval Δ := by
  unfold analyticAtEqEval; omega
/-- 证明 exLogCard q m Δ c ≤ signedOrder q c。 -/ theorem valuationEqBound_2 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : exLogCard q m Δ c ≤ signedOrder q c := by
  have h := valuePos_80 hΔ
  unfold exLogCard
  have := Int.mul_ediv_add_emod (signedOrder q c - m c) (analyticAtEqEval Δ)
  have := Int.emod_nonneg (signedOrder q c - m c) h.ne'
  linarith
/-- 估计 signedOrder q c 的上界。 -/ theorem valuationEqLtAdd (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : signedOrder q c < exLogCard q m Δ c + analyticAtEqEval Δ := by
  have h := valuePos_80 hΔ
  unfold exLogCard
  have := Int.mul_ediv_add_emod (signedOrder q c - m c) (analyticAtEqEval Δ)
  have := Int.emod_lt_of_pos (signedOrder q c - m c) h
  linarith
/-- 分类得所列情形至少成立一种。 -/ theorem valuationEqEq_44 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ addSubgroupAux_16 q (lift Δ + exLogCard q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * signedOrder q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := valuationEqBound_10 q h₀ he h
  have := valuationEqLtAdd q m hΔ c₀
  unfold lift analyticAtEqEval at *
  omega
/-- 证明左端属于 addSubgroupAux_16 q (g + e)。 -/ theorem subMemAddSubgroup_3 {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : signedOrder q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ signedOrder q c) (ht₀ : t₀ - t ∈ addSubgroupAux_16 q (n + g))
    (minimalPeriodA : u₀ - t * c ∈ addSubgroupAux_16 q (n + g + e)) : c - u₀ / t₀ ∈ addSubgroupAux_16 q (g + e) := by
  have hCastNonnegEq_2 : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [valuationEqEq_6] at h; omega
  have hValEqEq_23 : signedOrder q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := minLeValEq q hd ht (by rw [← h1]; exact hCastNonnegEq_2)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have hle2 := minLeValEq q hCastNonnegEq_2 (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, valuationEqEq_6] at hle2
    omega
  have hnum : c * t₀ - u₀ ∈ addSubgroupAux_16 q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (addSubgroupAux_16 q (n + g + e)).sub_mem ?_ minimalPeriodA
    exact addSubgroupBound q (by omega) (mulMemAddSubgroup q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := mulMemAddSubgroup q hnum (inv_ne_zero hCastNonnegEq_2)
  rw [orderEq, hValEqEq_23] at this
  exact addSubgroupBound q (by omega) this
end Corollaries.SumProduct.MulEdivAddEmodEmodLtOfPosTheory
end
end

/- P.M26592 -/
section
noncomputable section
namespace Corollaries.SumProduct.InjEqLeAntisymmTheory
open Finset Real
variable {Ω α α' β γ : Type}
/-- 证明 μ.condEntropy X Y = μ.condEntropy X Z。 -/ theorem leAntisymmEq_2 (hL : EntropyRules) {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (algMap154 : μ.Determines Y Z) (hZY : μ.Determines Z Y) : μ.condEntropy X Y = μ.condEntropy X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 algMap154) ((hL μ X Y Z hμ).2.2.2.1 hZY)
/-- 证明两侧 condEntropy 的值相同。 -/ theorem unfoldMatrixGt (μ : FiniteLaw Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.condEntropy (fun ω => (X ω, X' ω)) Y = μ.condEntropy (fun ω => (X' ω, X ω)) Y := by
  unfold FiniteLaw.condEntropy
  congr 1
  exact (DecideEqFalseIffNotNegMulLogMulTheory.unfoldMatrixGt_2 μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
/-- 证明 μ.condEntropy X Y = μ.condEntropy X' Y。 -/ theorem linarEq (hL : EntropyRules) {μ : FiniteLaw Ω} (hμ : μ.IsProbability) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.Determines (fun ω => (Y ω, X ω)) X') (h₂ : μ.Determines (fun ω => (Y ω, X' ω)) X) :
    μ.condEntropy X Y = μ.condEntropy X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.condEntropy X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.condEntropy X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := unfoldMatrixGt μ X X' Y
  linarith
end Corollaries.SumProduct.InjEqLeAntisymmTheory
end
end

/- P.M41431 -/
section
namespace Corollaries.SumProduct
/-- 将给定坐标提升到它们生成的子域，保留原域中的取值。 -/ theorem intermediateFieldAdjoin_18 : NumFieldIntermediateField_17 := by
  intro K _ _ k u
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range u)
  have hmem : ∀ j, u j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  refine ⟨E, inferInstance, NumberField.of_intermediateField E, E.val.toRingHom,
    fun j => ⟨u j, hmem j⟩, fun j => rfl, ?_⟩
  apply IntermediateField.map_injective E.val
  have himage : E.val '' Set.range (fun j => (⟨u j, hmem j⟩ : E)) = Set.range u := by
    rw [← Set.range_comp]
    rfl
  rw [IntermediateField.adjoin_map, himage]
  ext x
  simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
end Corollaries.SumProduct
end

end
