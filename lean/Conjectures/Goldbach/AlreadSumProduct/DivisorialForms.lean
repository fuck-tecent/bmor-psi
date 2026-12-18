import Mathlib
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4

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

/-! 用多项式描述除子及其局部方程。在平展坐标下检验导子的相容性。汇集有界代数表示所满足的运算规则。 -/

/- P.M74175 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open Arithmetic
/-- 要求存在 J₀ 等，使所列约束同时成立。 -/ def CardCond_11 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q
/-- 证明条件 CardCond_11。 -/ theorem cardCond_43 {constantSizeC : ℕ → ℕ} (hM : ComputableMonotoneCond) (hC : CardConstantSizeCCond constantSizeC) : CardCond_11 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩
end Arithmetic.submoduleMatrix.Core
end
end

/- P.M51105 -/
section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
/-- 要求增长函数单调且在每个参数上支配指定幂。 -/ def ValH (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b
/-- 先迭代九十九次求出新的迭代次数，再从原参数开始计算。 -/ def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b
/-- 要求新界逐点支配旧增长函数的九十九次迭代。 -/ def Lift (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, G^[99] b ≤ G' b
/-- 把 i 次增长变换后的函数逐点控制在给定上界之内。 -/ def ClosedCondDimCond (i : ℕ) (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, jump^[i] G b ≤ G' b
/-- 要求性质在逐点放宽界后仍然成立。 -/ def ChainValid (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'
/-- 多项式总次数至多为 g，系数绝对值之和至多为二的 g 次幂。 -/ def BddDegA (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
/-- 限制外层多项式次数及其每个多元系数的规模。 -/ def NatDegreeBddDegreeCond (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, BddDegA g (q.coeff k)
/-- 若一组坐标满足有界规模的非零整系数多项式关系，则称它为例外点。 -/ def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ BddDegA e H ∧ aeval t H = 0
/-- 将 x 添到已知坐标后要求存在有界规模的非零多项式关系。 -/ def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y
/-- 将 x 表示为两个有界多项式取值的商，分母须非零。 -/ def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, BddDegA g a ∧ BddDegA g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a
/-- 要求指定方程在 x 消失且固定参数方向后其线性化方程只有零解。 -/ def AevalPderivCond {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0
/-- 在特化后保持所有原来成立的整系数多项式关系。 -/ def Specialises {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0
/-- 记录迭代与增长变换对加法与乘法、阶乘及复合步骤的控制。 -/ def ValCondJumpCond : Prop := ∀ G, ValH G → (∀ b, b < G b) ∧ (∀ i, ValH G^[i + 1]) ∧ ValH (jump G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ jump G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump G b) ∧
  (∀ i j, ClosedCondDimCond i G (jump^[i + j] G)) ∧ ∀ i G', ClosedCondDimCond (i + 1) G G' → Lift G G' ∧ ClosedCondDimCond i (jump G) G'
/-- 增长变换保持可计算性。 -/ def ComputableJumpCond : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (jump G)
/-- 记录加法、乘法、偏导、重命名、代入、行列式及提取系数对多项式规模的影响。 -/ def MvPolyBddDegreeCond : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → BddDegA g P → BddDegA g' P) ∧ BddDegA g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, BddDegA 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → BddDegA g (C m : MvPolynomial σ ℤ)) ∧ (BddDegA g P → BddDegA g (-P)) ∧
  (BddDegA g P → BddDegA g Q → BddDegA (g + 1) (P + Q)) ∧ (BddDegA g P → BddDegA g' Q → BddDegA (g + g') (P * Q)) ∧
  (BddDegA g P → ∀ k, BddDegA (k * g) (P ^ k)) ∧ (BddDegA g P → ∀ i, BddDegA (2 * g) (pderiv i P)) ∧
  (BddDegA g P → ∀ f : σ → τ, BddDegA g (rename f P)) ∧ (BddDegA g P → P.support.card ≤ 2 ^ g) ∧
  (BddDegA g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, BddDegA g' (f i)) → BddDegA (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, BddDegA g (f i)) →
    BddDegA (g + s.card) (∑ i ∈ s, f i) ∧ BddDegA (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, BddDegA g (M i j)) →
    BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, BddDegA g R → ∀ a, BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, BddDegA g R → NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R) → BddDegA (2 * g + 1) R
end Arithmetic.V.EffectiveForm
end

/- P.M34407 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
/-- 汇集 K、τ 等数据。 -/ structure FieldCharZeroCharZeroQuotData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType34407 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection34407Aux1Part0 : projectionType34407 @FieldCharZeroCharZeroQuotData.field := @FieldCharZeroCharZeroQuotData.field
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection34407Aux1Part1 : projectionType34407 @FieldCharZeroCharZeroQuotData.charZero := @FieldCharZeroCharZeroQuotData.charZero
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection34407Aux1Part2 : projectionType34407 @FieldCharZeroCharZeroQuotData.fintype := @FieldCharZeroCharZeroQuotData.fintype
/-- 规定 Fintype.card E.τ ≤ g 等条件。 -/ def FieldCharZeroCharZeroQuotData.FamA (E : FieldCharZeroCharZeroQuotData) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSize g E.y (w l)
/-- 取值为 IntermediateField.adjoin ℚ (Set.range w)。 -/ abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)
namespace CardAbs
variable (G : ℕ → ℕ)
/-- 规定 AlgOfSize (G g) E.y (a + b) 等条件。 -/ def AlgOfSizeNatAbsCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (a b : E.K), AlgOfSize g E.y a → AlgOfSize g E.y b →
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧ AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)
/-- 规定所列各项基数条件。 -/ def DegreeOneTransfer : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x → AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det
/-- 规定有界非零多项式关系的存在性。 -/ def Count : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamA g z →
  Fintype.card E.τ < Fintype.card ι → Exceptional (G g) z
/-- 规定有界非零多项式关系的存在性。 -/ def InrInlCarrier : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.FamA g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z
/-- 要求存在 P 使 BddDegA (G g) P。 -/ def FamAlgIndependentCond_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.FamA g c → E.FamA g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, BddDegA (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0
/-- 规定 q 满足规模界 (G g)。 -/ def PolyMvPolyCond_21 : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → NatDegreeBddDegreeCond g W → W.eval q = 0 → BddDegA (G g) q
/-- 规定分子分母的多项式规模界。 -/ def CardGenCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → AlgOfSize g E.y x →
  QuotOfSize (G g) E.y x
/-- 要求存在满足所列约束的 c。 -/ def MatrixMvPolyCond_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m
/-- 要求存在满足所列约束的 c。 -/ def IntermediateFieldFamCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.FamA g z → AlgOfSize g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ x = ∑ j, c j * z j
/-- 规定分子分母的多项式规模界。 -/ def Quot : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.FamA g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x
/-- 要求存在满足所列约束的 a。 -/ def Span : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.FamA g c → E.FamA g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j
/-- 要求存在 P 使 BddDegA (G g) P。 -/ def SmCol : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  BddDegA (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0
/-- 规定加入新坐标后的代数关系界。 -/ def DerivationFamCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.FamA g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)
/-- 要求存在 H 使 H ≠ 0。 -/ def MvPolyAlgOfSizeCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → BddDegA g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ BddDegA (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0
/-- 规定有界非零多项式关系的存在性。 -/ def MvPolyCardCond_48 : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, BddDegA g (f o)) → Exceptional (G g) f
/-- 规定加入新坐标后的代数关系界。 -/ def PrP26 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), AevalPderivCond T ρ x →
  Exceptional g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    AlgOfSize g (fun t : T => x t) (aeval x h)
/-- 规定加入新坐标后的代数关系界。 -/ def CharZeroMvPolyCond_2 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, BddDegA g (ρ i)) → AevalPderivCond T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)
/-- 要求存在 r 等，使所列约束同时成立。 -/ def FamIndep : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.FamA g c → E.FamA g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamA (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)
/-- 要求存在 W 使 W.Monic。 -/ def MvPolyAlgIndependent_2 : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0
/-- 要求存在 W 使 W.Monic。 -/ def Integral : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.FamA g c → E.FamA g z → AlgOfSize g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0
/-- 要求存在 ϑ 使 AlgOfSize (G g) E.y ϑ。 -/ def FamIsAlgCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.FamA g c → E.FamA g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}
/-- 规定 AlgOfSizeNatAbsCond G 等条件。 -/ def ColumnAxioms : Prop := AlgOfSizeNatAbsCond G ∧ DegreeOneTransfer G ∧ InrInlCarrier G ∧ FamAlgIndependentCond_2 G ∧ Quot G ∧ Span G ∧ SmCol G ∧ DerivationFamCond G ∧
  MvPolyAlgOfSizeCond G ∧ CharZeroMvPolyCond_2 G ∧ Integral G ∧ FamIsAlgCond G
/-- 规定条件 AlgOfSizeNatAbsCond G'。 -/ def LiftCountCond_6 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCond G'
/-- 规定条件 DegreeOneTransfer G'。 -/ def LiftCountCond_2 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → AlgOfSizeNatAbsCond G → DegreeOneTransfer G'
/-- 规定条件 Count G'。 -/ def LiftCountCond : Prop := ∀ G G', Lift G G' → Count G'
/-- 规定条件 InrInlCarrier G'。 -/ def LiftCountCond_3 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCond G → Count G → InrInlCarrier G'
/-- 规定条件 FamAlgIndependentCond_2 G'。 -/ def LiftCond_100 : Prop := ∀ G G', Lift G G' → InrInlCarrier G → FamAlgIndependentCond_2 G'
/-- 规定条件 PolyMvPolyCond_21 G'。 -/ def LiftCond_114 : Prop := ∀ G G', Lift G G' → PolyMvPolyCond_21 G'
/-- 规定条件 CardGenCond G'。 -/ def LiftQuotCond_2 : Prop := ∀ G G', Lift G G' → PolyMvPolyCond_21 G → CardGenCond G'
/-- 规定条件 MatrixMvPolyCond_2 G'。 -/ def LiftQuotCond : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCond G → DegreeOneTransfer G → MatrixMvPolyCond_2 G'
/-- 规定条件 IntermediateFieldFamCond G'。 -/ def LiftQuotCond_3 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCond G → MatrixMvPolyCond_2 G → IntermediateFieldFamCond G'
/-- 规定条件 Quot G'。 -/ def LiftQuotCond_4 : Prop := ∀ G G', Lift G G' → DegreeOneTransfer G → InrInlCarrier G → CardGenCond G → IntermediateFieldFamCond G → Quot G'
/-- 规定条件 Span G'。 -/ def FacMonic : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCond G → DegreeOneTransfer G → InrInlCarrier G → MatrixMvPolyCond_2 G → IntermediateFieldFamCond G → Quot G → Span G'
/-- 规定条件 SmCol G'。 -/ def LiftCountCond_5 : Prop := ∀ G G', Lift G G' → SmCol G'
/-- 规定条件 DerivationFamCond G'。 -/ def LiftCountCond_4 : Prop := ∀ G G', Lift G G' → AlgOfSizeNatAbsCond G → DegreeOneTransfer G → SmCol G → DerivationFamCond G'
/-- 规定条件 MvPolyAlgOfSizeCond G'。 -/ def LiftCountCond_7 : Prop := ∀ G G', Lift G G' → DegreeOneTransfer G → MvPolyAlgOfSizeCond G'
/-- 规定条件 MvPolyCardCond_48 G'。 -/ def LiftCountCond_8 : Prop := ∀ G G', Lift G G' → Count G → MvPolyCardCond_48 G'
/-- 规定条件 CharZeroMvPolyCond_2 G'。 -/ def LiftSpanCond_3 : Prop := ∀ G G', Lift G G' → PrP26 → MvPolyCardCond_48 G → CharZeroMvPolyCond_2 G'
/-- 规定条件 FamIndep G'。 -/ def LiftSpanCond_2 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → AlgOfSizeNatAbsCond G → FamAlgIndependentCond_2 G → FamIndep G'
/-- 规定条件 Integral G'。 -/ def LiftSpanCond : Prop := ∀ G G', Lift G G' → MvPolyAlgIndependent_2 → DegreeOneTransfer G → FamAlgIndependentCond_2 G → Span G →
  FamIndep G → Integral G'
/-- 规定条件 FamIsAlgCond G'。 -/ def LiftCond_120 : Prop := ∀ G G', Lift G G' → DegreeOneTransfer G → FamAlgIndependentCond_2 G → FamIsAlgCond G'
/-- 规定条件 ColumnAxioms G'。 -/ def LiftCondCond_5 : Prop := LiftCountCond_6 → LiftCountCond_2 → LiftCountCond → LiftCountCond_3 → LiftCond_100 → LiftCond_114 → LiftQuotCond_2 →
  LiftQuotCond → LiftQuotCond_3 → LiftQuotCond_4 → FacMonic → LiftCountCond_5 → LiftCountCond_4 → LiftCountCond_7 → LiftCountCond_8 → PrP26 → LiftSpanCond_3 →
  LiftSpanCond_2 → MvPolyAlgIndependent_2 → LiftSpanCond → LiftCond_120 → ∀ G G', ClosedCondDimCond 3 G G' → ColumnAxioms G'
end CardAbs
end Arithmetic.V.EffectiveForm
end
end

/- P.M25757 -/
section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
variable {κ K ι : Type} [Field κ] [Field K] [Algebra κ K]
/-- 归纳得含多项式取值的等式。 -/ private theorem optionEquivLeftEqAeval_4 (z : ι → K) (x : K) (P : MvPolynomial (Option ι) κ) :
    (optionEquivLeft κ ι P).eval₂ (aeval z).toRingHom x =
      aeval (fun o : Option ι => o.elim x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
/-- 证明条件 MvPolyAlgIndependent_2。 -/ theorem mvPolyAeval_7 : MvPolyAlgIndependent_2 := by
  intro κ K ι _ _ _ _ z x g P hz hx hP hdegAux hPx
  let : Algebra (MvPolynomial ι κ) K := (aeval z).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial ι κ) K) :=
    algebraicIndependent_iff_injective_aeval.1 hz
  have hint : IsIntegral (MvPolynomial ι κ) x := by
    obtain ⟨p, hm, hp⟩ := hx
    refine ⟨p.map hz.aevalEquiv.symm.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hz.aevalEquiv.apply_symm_apply s)
  have : Module.IsTorsionFree (MvPolynomial ι κ) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hint (p := optionEquivLeft κ ι P) <| by
    rw [Polynomial.aeval_def]
    exact (optionEquivLeftEqAeval_4 z x P).trans hPx
  set W := minpoly (MvPolynomial ι κ) x
  set e := optionEquivLeft κ ι
  have hPEqMul_2 : P = e.symm W * e.symm Q := by
    apply e.injective
    simp [hQ]
  have hPolyGtMap : e.symm W ≠ 0 := fun h => hP (by rw [hPEqMul_2, h, zero_mul])
  have hAevalGtElim : e.symm Q ≠ 0 := fun h => hP (by rw [hPEqMul_2, h, mul_zero])
  have hNatDegreeEq : (e.symm W).totalDegree ≤ g := by
    have := totalDegree_mul_of_isDomain hPolyGtMap hAevalGtElim
    rw [← hPEqMul_2] at this
    omega
  refine ⟨W, minpoly.monic hint, ?_, fun k => ?_, minpoly.aeval _ x⟩
  · have := natDegree_optionEquivLeft κ (e.symm W)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this ▸ (degreeOf_le_totalDegree _ _).trans hNatDegreeEq
  · simpa [e] using (totalDegree_coeff_optionEquivLeft_le κ ι (e.symm W) k).trans hNatDegreeEq
end Arithmetic.V.EffectiveForm.CardAbs
end

/- P.M35996 -/
section
namespace Arithmetic.V.EffectiveForm
variable {G G' : ℕ → ℕ}
namespace ValH
/-- 证明 b + 2 ≤ G b。 -/ theorem addBound_4 (h : ValH G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)
/-- 证明 b < G b。 -/ theorem valStrictBd2 (h : ValH G) (b : ℕ) : b < G b := by have := h.addBound_4 b; omega
/-- 归纳得 b + i ≤ G^[i] b。 -/ theorem addLeMax (h : ValH G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.valStrictBd2 (G^[i] b); omega
/-- 证明 b ≤ G^[i] b。 -/ theorem bLePow (h : ValH G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.addLeMax i b)
/-- 证明 G^[i] b ≤ G^[j] b'。 -/ theorem powLeSize (h : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.bLePow k b'))
/-- 证明 x ≤ G^[j] b。 -/ theorem up (h : ValH G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.powLeSize hij le_rfl)
/-- 证明 x ^ y ≤ G^[i + 1] b。 -/ theorem powBoundAux_33 (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)
/-- 证明 x ^ y ≤ G^[i + 1] b。 -/ theorem derivle (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.powBoundAux_33 (by omega) (by omega)
/-- 证明 2 ^ x ≤ G^[i + 1] b。 -/ theorem powLeExp (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.powBoundAux_33 (by omega) (by omega)
/-- 证明 x * y ≤ G^[i + 1] b。 -/ theorem mulLeMax (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.powBoundAux_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
/-- 证明 x + y ≤ G^[i + 1] b。 -/ theorem addmem (h : ValH G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.powBoundAux_33 (i := i) (b := b) (y := 2) le_rfl (by omega))
/-- 证明 x.factorial ≤ G^[i + 1] b。 -/ theorem factorialLeExp (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.derivle hx hx)
/-- 证明 G x ≤ G^[i + 1] b。 -/ theorem powBoundAux_4 (h : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx
/-- 证明 G^[k] x ≤ G^[k + i] b。 -/ theorem powBoundAux_32 (h : ValH G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.powLeSize le_rfl hx
/-- 证明 1000 ≤ G^[2] b。 -/ theorem powBoundAux_7 (h : ValH G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.powBoundAux_33 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.powBoundAux_33 (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))
/-- 证明 10 ^ 9 ≤ G^[3] b。 -/ theorem powBoundAux_54 (h : ValH G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.derivle (le_trans (by norm_num) (h.powBoundAux_7 b)) (le_trans (by norm_num) (h.powBoundAux_7 b))
/-- 证明条件 ValH G^[i]。 -/ theorem iterate (h : ValH G) {i : ℕ} (hi : 0 < i) : ValH G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.powLeSize (i := 1) hi le_rfl)⟩
/-- 证明 G^[n] b ≤ jump G b。 -/ theorem powLeJump_2 (h : ValH G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b := h.powLeSize hn le_rfl
/-- 证明 G^[99 ^ i] b ≤ jump G b。 -/ theorem powLeJump (h : ValH G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.powLeJump_2 (h.up (h.derivle (le_trans (by norm_num) (h.powBoundAux_7 b))
    (le_trans (by omega) (h.powBoundAux_7 b))) (by norm_num))
/-- 证明 G b ≤ jump G b。 -/ theorem xLeJump (h : ValH G) (b : ℕ) : G b ≤ jump G b := h.powLeJump (i := 0) (by norm_num) b
/-- 证明条件 ValH (jump G)。 -/ theorem jump (h : ValH G) : ValH (jump G) :=
  ⟨fun _ _ hb => h.powLeSize (h.powLeSize le_rfl hb) hb, fun b => (h.2 b).trans (h.xLeJump b)⟩
/-- 归纳得条件 ValH (EffectiveForm.jump^[i] G)。 -/ theorem valuationCondEffectiveForm (h : ValH G) (i : ℕ) : ValH (EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump
/-- 估计 EffectiveForm.jump^[i] G b 的上界。 -/ theorem jumpLeRoot (h : ValH G) (i j b : ℕ) : EffectiveForm.jump^[i] G b ≤ EffectiveForm.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.valuationCondEffectiveForm _).xLeJump b)
/-- 归纳得 x n ≤ G^[k * n + i] b。 -/ theorem powBoundAux_454 (h : ValH G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.powBoundAux_32 k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega
/-- 证明 G^[99] (x n) ≤ EffectiveForm.jump G b。 -/ theorem powLeEffectiveForm (h : ValH G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ EffectiveForm.jump G b := by
  refine (h.powBoundAux_32 99 (h.powBoundAux_454 99 h₀ hx)).trans (h.powLeJump_2 ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.addmem hn (h.up (le_trans (by norm_num) (h.powBoundAux_7 b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.mulLeMax (h.up (le_trans (by norm_num) (h.powBoundAux_7 b)) (by norm_num)) h₁
  omega
/-- 证明条件 Lift G^[99 ^ i] G'。 -/ theorem liftAux_6 (h : ValH G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩
/-- 证明 G^[99 ^ i] b ≤ G^[99 ^ j] b。 -/ theorem facBd2 (h : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.powLeSize (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end ValH
/-- 证明 x ≤ G' b。 -/ theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)
/-- 证明条件 Lift G G'。 -/ theorem ClosedCondDimCond.lift {i : ℕ} (h : ClosedCondDimCond (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.powLeJump (i := 1) (by norm_num) b).trans
    ((h.1.jumpLeRoot 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩
/-- 证明条件 ValCondJumpCond。 -/ theorem iterateSuccPos : ValCondJumpCond := fun _ h =>
  ⟨h.valStrictBd2, fun i => h.iterate i.succ_pos, h.jump, fun _ _ _ _ => h.powLeSize, fun _ _ _ _ hx hy =>
    ⟨h.addmem hx hy, h.mulLeMax hx hy, h.derivle hx hy, h.powLeExp hx, h.factorialLeExp hx, h.powBoundAux_4 hx⟩, h.powBoundAux_54,
    fun _ _ _ => h.powLeEffectiveForm, fun i _ hij => h.liftAux_6 i (h.facBd2 hij), fun _ hi => h.powLeJump hi,
    fun i j => ⟨h, h.jumpLeRoot i j⟩, fun _ _ hj => ⟨hj.lift, h.jump, hj.2⟩⟩
end Arithmetic.V.EffectiveForm
end

/- P.M88644 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial Finset
variable {σ τ : Type}
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ private def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 证明两组条件等价。 -/ private theorem boundedDegreeIffTotalDegree {g : ℕ} {P : MvPolynomial σ ℤ} :
    BddDegA g P ↔ P.totalDegree ≤ g ∧ supportCoeff_2 P ≤ 2 ^ g := Iff.rfl
/-- 给出 supportCoeff_2 P 的等价表达式。 -/ private theorem supportCoeffEqCoeff {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 估计 supportCoeff_2 (P + Q) 的上界。 -/ private theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 证明 supportCoeff_2 (-P) = supportCoeff_2 P。 -/ private theorem supportCoeffEq_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, support_neg, Int.natAbs_neg]
/-- 证明 supportCoeff_2 (monomial m c) = c.natAbs。 -/ private theorem supportCoeffLeNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]
/-- 化简左端为 1。 -/ private theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs_2]; rfl
/-- 估计 supportCoeff_2 (∑ j ∈ s, f j) 的上界。 -/ private theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 估计 supportCoeff_2 (P * Q) 的上界。 -/ private theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  calc supportCoeff_2 (P * Q)
      = supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff_2 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs_2 _ _))
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        unfold supportCoeff_2
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]
/-- 估计 supportCoeff_2 (P ^ k) 的上界。 -/ private theorem supportCoeffBound_10 (P : MvPolynomial σ ℤ) (k : ℕ) :
    supportCoeff_2 (P ^ k) ≤ supportCoeff_2 P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne_3]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 估计 supportCoeff_2 (∏ j ∈ s, f j) 的上界。 -/ private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne_3]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 证明 supportCoeff_2 P ≤ supportCoeff_2 R。 -/ private theorem supportCoeffBound_18 {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    supportCoeff_2 P ≤ supportCoeff_2 R := by
  classical
  calc supportCoeff_2 P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ supportCoeff_2 R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd
/-- 证明给定的数量界。 -/ private theorem sumBound_45 {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _
/-- 估计 m i 的上界。 -/ private theorem degreeBoundAux (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := sumBound_45 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h
/-- 估计 (monomial m c).totalDegree 的上界。 -/ private theorem monomialLeSum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]
/-- 证明所列各项总次数条件。 -/ private theorem totalDegreeLeSupportCoeff {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, BddDegA g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ supportCoeff_2 (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (supportCoeffBound_4 _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2
/-- 证明所列各项多项式取值条件。 -/ private theorem aevalLeSum_2 {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, BddDegA b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff_2 (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegAux : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodA, hdegAux]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (supportCoeffBound_8 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs_2]
    refine Nat.mul_le_mul_left _ ((supportCoeffLeCard _ _).trans ?_)
    calc ∏ i ∈ m.support, supportCoeff_2 (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (supportCoeffBound_10 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
/-- 给出 sumAlgEquiv ℤ σ τ (monomial m c) 的等价表达式。 -/ private theorem sumAlgEquivEqMonom (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl
/-- 化简左端为 R.coeff (a.sumElim b)。 -/ private theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sumAlgEquivEqMonom, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]
/-- 给出 optionEquivLeft ℤ σ (rename some p) 的等价表达式。 -/ private theorem mvPolyEqPoly_2 (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]
/-- 给出 R 的等价表达式。 -/ private theorem rEqRange_2 (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, mvPolyEqPoly_2, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn
/-- 证明 n ≤ 2 ^ n。 -/ private theorem sLePow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
/-- 证明 P 满足规模界 g'。 -/ private theorem boundedDegree_8 (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩
/-- 证明 (monomial m c) 满足规模界 g。 -/ private theorem boundedDegreeDegree (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : BddDegA g (monomial m c) :=
  boundedDegreeIffTotalDegree.mpr ⟨(monomialLeSum m c).trans hm, by rwa [supportCoeffLeNatAbs_2]⟩
/-- 证明 (0 : MvPolynomial σ ℤ) 满足规模界 g。 -/ private theorem boundedDegreeMvPoly_3 : BddDegA g (0 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeDegree (σ := σ) (g := g) 0 0 (by simp) (by simp)
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  boundedDegreeDegree _ _ (by simp) (by simp)
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_4 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) :=
  boundedDegreeDegree _ _ (by simp) hm
/-- 证明 (-P) 满足规模界 g。 -/ private theorem boundedDegree_5 (hP : BddDegA g P) : BddDegA g (-P) := by
  rw [boundedDegreeIffTotalDegree] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [supportCoeffEq_2]; exact hP.2⟩
/-- 证明 (P + Q) 满足规模界 (g + 1)。 -/ private theorem boundedDegree_6 (hP : BddDegA g P) (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (supportCoeffBound_6 P Q).trans ?_⟩
  rw [pow_succ]
  omega
/-- 证明 (P * Q) 满足规模界 (g + g')。 -/ private theorem boundedDegree_3 (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (supportCoeffBound_8 _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2
/-- 证明 (P ^ k) 满足规模界 (k * g)。 -/ private theorem boundedDegree_4 (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (supportCoeffBound_10 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]
/-- 证明 (pderiv i P) 满足规模界 (2 * g)。 -/ private theorem boundedDegreeMvPoly_5 (hP : BddDegA g P) (i : σ) : BddDegA (2 * g) (pderiv i P) := by
  rw [boundedDegreeIffTotalDegree] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (monomialLeSum _ _).trans ((sumBound_45 tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [supportCoeffLeNatAbs_2, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((degreeBoundAux m i).trans ((le_totalDegree hm).trans hP.1))
      _ = supportCoeff_2 P * g := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (sLePow g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]
/-- 证明 (rename f P) 满足规模界 g。 -/ private theorem boundedDegreeRename (f : σ → τ) (hP : BddDegA g P) : BddDegA g (rename f P) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, supportCoeffLeNatAbs_2]
/-- 证明 P.support.card ≤ supportCoeff_2 P。 -/ private theorem supportLeSupportCoeff (P : MvPolynomial σ ℤ) :
    P.support.card ≤ supportCoeff_2 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)
/-- 证明 (aeval f P) 满足规模界 (g + g * g')。 -/ private theorem aevalLeSupportCoeff (hP : BddDegA g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, BddDegA g' (f i)) : BddDegA (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [boundedDegreeIffTotalDegree] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aevalLeSum_2 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aevalLeSum_2 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = supportCoeff_2 P * 2 ^ (g * g') := by rw [supportCoeff_2, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]
/-- 证明 (∑ i ∈ s, f i) 满足规模界 (g + s.card)。 -/ private theorem boundedDegreeMembership_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := totalDegreeLeSupportCoeff s f hf
  refine boundedDegreeIffTotalDegree.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (sLePow _)
/-- 证明 (∏ i ∈ s, f i) 满足规模界 (s.card * g)。 -/ private theorem boundedDegreeMembership_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) : BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  refine boundedDegreeIffTotalDegree.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (supportCoeffLeCard _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, supportCoeff_2 (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeCard [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have htermA : ∀ p : Equiv.Perm τ,
      BddDegA (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have hprodA := boundedDegreeMembership_3 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at hprodA
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using hprodA
    · rw [Units.neg_smul, one_smul]
      exact boundedDegree_5 hprodA
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := totalDegreeLeSupportCoeff Finset.univ _ fun p _ => htermA p
  refine boundedDegreeIffTotalDegree.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (sLePow n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeSumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : BddDegA g R)
    (a : σ →₀ ℕ) : BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [boundedDegreeIffTotalDegree] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (supportCoeffBound_18 (e := a.sumElim) ?_ (sumAlgEquivEqCoeff R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← sumAlgEquivEqCoeff]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
/-- 证明外层次数与各系数的规模界。 -/ private theorem optionEquivLeftAux (R : MvPolynomial (Option σ) ℤ) (hR : BddDegA g R) :
    NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R) := by
  rw [boundedDegreeIffTotalDegree] at hR
  refine ⟨?_, fun k => boundedDegreeIffTotalDegree.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (supportCoeffBound_18 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)
/-- 证明 R 满足规模界 (2 * g + 1)。 -/ private theorem boundedDegree_16 (R : MvPolynomial (Option σ) ℤ)
    (hq : NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R)) : BddDegA (2 * g + 1) R := by
  rw [rEqRange_2 R (n := g + 1) (Nat.lt_succ_of_le hq.1), boundedDegreeIffTotalDegree]
  have hX : ∀ k, supportCoeff_2 (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, supportCoeffLeNatAbs_2]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          supportCoeff_2 (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (supportCoeffBound_8 _ _).trans ?_
          rw [hX, mul_one]
          exact (boundedDegreeIffTotalDegree.mp (boundedDegreeRename some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (sLePow _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf
/-- 证明条件 MvPolyBddDegreeCond。 -/ theorem boundedDegree_2 : MvPolyBddDegreeCond := by
  intro σ τ g g' P Q
  refine ⟨boundedDegree_8, boundedDegreeMvPoly_3, boundedDegreeMvPoly, boundedDegreeMvPoly_4, boundedDegree_5, boundedDegree_6, boundedDegree_3,
    boundedDegree_4, boundedDegreeMvPoly_5, fun hP f => boundedDegreeRename f hP,
    fun hP => (supportLeSupportCoeff P).trans (boundedDegreeIffTotalDegree.mp hP).2, aevalLeSupportCoeff,
    fun s f hf => ⟨boundedDegreeMembership_2 s f hf, boundedDegreeMembership_3 s f hf⟩, fun M hM => boundedDegreeCard M hM,
    boundedDegreeSumAlgEquiv, optionEquivLeftAux, boundedDegree_16⟩
end Arithmetic.V.EffectiveForm
end
end

/- P.M65572 -/
section
namespace Arithmetic.IsComplete.AlgIndependentMvPoly
open MvPolynomial
/-- 化简左端为 aeval τ (monomial n c)。 -/ private lemma aevalEq_532 {k K σ : Type*} [CommSemiring k] [CommSemiring K]
    [Algebra k K] [DecidableEq σ] (τ : σ → K) (i : σ) (x : K) {n : σ →₀ ℕ} (hn : n i = 0) (c : k) :
    aeval (Function.update τ i x) (monomial n c) = aeval τ (monomial n c) := by
  simp only [aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun j hj => ?_
  rw [Function.update_of_ne]
  rintro rfl
  exact Finsupp.mem_support_iff.mp hj hn
/-- 分类得 P.degreeOf i ≤ e。 -/ theorem degreeOfLeE {k K σ : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq σ] {τ : σ → K}
    (hτ : AlgebraicIndependent k τ) (i : σ) (e : ℕ) (P : MvPolynomial σ k)
    (h : MvPolynomial.aeval τ P * (τ i)⁻¹ ^ e ∈ Algebra.adjoin k (Set.range (Function.update τ i (τ i)⁻¹))) :
    P.degreeOf i ≤ e := by
  by_cases hP : P = 0
  · simp [hP]
  have hτi : τ i ≠ 0 := hτ.ne_zero i
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨Φ, lat18⟩ := h
  have hΦ : aeval (Function.update τ i (τ i)⁻¹) Φ = aeval τ P * (τ i)⁻¹ ^ e := lat18
  set M := Φ.degreeOf i
  set Ψ : MvPolynomial σ k :=
    ∑ m ∈ Φ.support, monomial (m.erase i) (Φ.coeff m) * X i ^ (M - m i) with hΨ
  have hDegreeEqBy : Ψ.degreeOf i ≤ M := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp hm), degreeOf_X_self_pow, Finsupp.erase_same,
      zero_add]
    exact Nat.sub_le _ _
  have hAevalEq_81 : aeval τ Ψ = τ i ^ M * aeval (Function.update τ i (τ i)⁻¹) Φ := by
    conv_rhs => rw [Φ.as_sum]
    rw [hΨ, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmM : m i ≤ M := monomial_le_degreeOf i hm
    have hsplit : monomial m (Φ.coeff m) = monomial (m.erase i) (Φ.coeff m) * X i ^ (m i) := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
    rw [hsplit, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X,
      aevalEq_532 _ _ _ (Finsupp.erase_same) _, Function.update_self,
      inv_pow, pow_sub₀ _ hτi hmM]
    ring
  have key : X i ^ e * Ψ = X i ^ M * P := by
    refine hτ ?_
    simp only [map_mul, map_pow, aeval_X, hAevalEq_81, hΦ, inv_pow]
    rw [mul_left_comm, mul_left_comm (τ i ^ e), mul_inv_cancel₀ (pow_ne_zero e hτi), mul_one]
  have hdegAux := congrArg (degreeOf i) key
  rw [mul_comm (X i ^ M), degreeOf_mul_X_self_pow_eq_add_of_ne_zero _ _ hP] at hdegAux
  have h2 := degreeOf_mul_le i (X i ^ e) Ψ
  rw [hdegAux, degreeOf_X_self_pow] at h2
  omega
end Arithmetic.IsComplete.AlgIndependentMvPoly
end

/- P.M86228 -/
section
namespace Arithmetic.IsComplete.AlgIndependentMvPoly
open Function Set
/-- 证明两组条件等价。 -/ private theorem algebraicIndependentIffAlg {k K ι : Type*} [Field k] [Field K]
    [Algebra k K] (y : ι → K) (i : ι) :
    AlgebraicIndependent k y ↔ AlgebraicIndepOn k y {i}ᶜ ∧
      Transcendental (Algebra.adjoin k (y '' {i}ᶜ)) (y i) := by
  have huniv : insert i ({i}ᶜ : Set ι) = univ := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [← AlgebraicIndepOn.univ, ← huniv]
  exact AlgebraicIndepOn.insert_iff (by simp)
/-- 证明代数无关性。 -/ theorem algebraicIndependentUpdate {k K ι : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq ι] {τ : ι → K}
    (hτ : AlgebraicIndependent k τ) (i : ι) : AlgebraicIndependent k (Function.update τ i (τ i)⁻¹) := by
  rw [algebraicIndependentIffAlg _ i] at hτ ⊢
  have hoff : (fun j : ({i}ᶜ : Set ι) ↦ update τ i (τ i)⁻¹ j) =
      fun j : ({i}ᶜ : Set ι) ↦ τ j :=
    funext fun j ↦ update_of_ne (Set.mem_compl_singleton_iff.mp j.2) _ _
  have himgAux : update τ i (τ i)⁻¹ '' {i}ᶜ = τ '' {i}ᶜ :=
    Set.image_congr fun j hj ↦ update_of_ne (Set.mem_compl_singleton_iff.mp hj) _ _
  refine ⟨?_, ?_⟩
  · show AlgebraicIndependent k (fun j : ({i}ᶜ : Set ι) ↦ update τ i (τ i)⁻¹ j)
    rw [hoff]
    exact hτ.1
  · rw [himgAux, update_self, Transcendental, IsAlgebraic.inv_iff]
    exact hτ.2
/-- 由反对称性得两侧 adjoin 的值相同。 -/ theorem intermediateFieldEq_18 {k K ι : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq ι] (τ : ι → K)
    (i : ι) : IntermediateField.adjoin k (Set.range (Function.update τ i (τ i)⁻¹)) =
      IntermediateField.adjoin k (Set.range τ) := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> rintro _ ⟨j, rfl⟩
  · by_cases h : j = i
    · subst h
      rw [update_self]
      exact inv_mem (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    · rw [update_of_ne h]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  · by_cases h : j = i
    · subst h
      have hmem : (update τ j (τ j)⁻¹ j)⁻¹ ∈
          IntermediateField.adjoin k (range (update τ j (τ j)⁻¹)) :=
        inv_mem (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
      rwa [update_self, inv_inv] at hmem
    · rw [← update_of_ne h (τ i)⁻¹ τ]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
end Arithmetic.IsComplete.AlgIndependentMvPoly
end

/- P.M91745 -/
section
namespace Arithmetic.IsComplete.AlgIndependentMvPoly
open IntermediateField.algebraAdjoinAdjoin in
/-- 证明左端属于 Algebra.adjoin k (Set.range τ)。 -/ theorem traceMemAdjoin {k K ι : Type*} [Field k] [Field K] [Algebra k K] {τ : ι → K}
    (hτ : AlgebraicIndependent k τ) {L : IntermediateField k K} (hL : L = IntermediateField.adjoin k (Set.range τ))
    {f : K} (hf : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, τ i ∈ O) → f ∈ O) :
    ((Algebra.trace L K f : L) : K) ∈ Algebra.adjoin k (Set.range τ) := by
  classical
  subst hL
  set A := Algebra.adjoin k (Set.range τ)
  by_cases hfin : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K
  swap
  · rw [Algebra.trace_eq_zero_of_not_exists_basis _ fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b)]
    exact zero_mem A
  let s : Set K := Set.range τ ∪ Set.range (algebraMap k K)
  have hle : Subring.closure s ≤ A.toSubring := Subring.closure_le.mpr <|
    Set.union_subset (Algebra.subset_adjoin) (by rintro _ ⟨c, rfl⟩; exact A.algebraMap_mem c)
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => hf V.1 (fun c => V.2 (Or.inr ⟨c, rfl⟩)) (fun i => V.2 (Or.inl ⟨i, rfl⟩))
  rw [iInf_valuationSubring_superset] at hmem
  have hfA : IsIntegral A f :=
    IsIntegral.map_of_comp_eq (ψ := RingHom.id K)
      ((Subring.closure s).subtype.codRestrict A fun x => hle x.2) (by ext; rfl) hmem
  have htrAux := Algebra.isIntegral_trace (L := IntermediateField.adjoin k (Set.range τ)) hfA
  have : IsIntegrallyClosed A := .of_equiv hτ.aevalEquiv.toRingEquiv
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp htrAux
  rw [← hy, IntermediateField.algebraAdjoinAdjoin.coe_algebraMap]
  exact y.2
end Arithmetic.IsComplete.AlgIndependentMvPoly
end

/- P.M95690 -/
section
namespace Arithmetic.V.SubIffFam
/-- 取值为 (a + b + 2) ^ (a + 10) ^ 2。 -/ def arithmeticAux (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2
/-- 规定 Monotone G 等条件。 -/ def MonotoneCond (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, arithmeticAux a b ≤ G b
/-- 规定 MonotoneCond a G 等条件。 -/ def MatIsSymmCases (a : ℕ) (G G' : ℕ → ℕ) : Prop := MonotoneCond a G ∧ ∀ b, G^[9] b ≤ G' b
/-- 规定 MonotoneCond a (arithmeticAux a) 等条件。 -/ def MonotoneCondCond : Prop := ∀ a : ℕ, MonotoneCond a (arithmeticAux a) ∧ (∀ i b, (arithmeticAux a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧
  ∀ G, MonotoneCond a G → (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
    (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → MatIsSymmCases a G^[9 ^ i] G'
end Arithmetic.V.SubIffFam
end

/- P.M06258 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
namespace MvPolyBddDegreeCond
variable {σ τ : Type}
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ def supportCoeff (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 给出 supportCoeff P 的等价表达式。 -/ theorem supportCoeffEqCoeff_2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    supportCoeff P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold supportCoeff
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]
/-- 证明 supportCoeff (0 : MvPolynomial σ ℤ) = 0。 -/ theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff]
/-- 证明 supportCoeff (-P) = supportCoeff P。 -/ theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, Int.natAbs_neg]
/-- 估计 supportCoeff (P + Q) 的上界。 -/ theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_2 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 估计 supportCoeff (∑ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 分类得 supportCoeff (monomial m c) = c.natAbs。 -/ theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeffEqZero]
  · simp [supportCoeff, support_monomial, hc]
/-- 估计 supportCoeff (P * Q) 的上界。 -/ theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound _ _).trans ?_
  unfold supportCoeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supportCoeffLeNatAbs, Int.natAbs_mul]
/-- 证明 supportCoeff (1 : MvPolynomial σ ℤ) = 1。 -/ theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supportCoeffLeNatAbs]
  rfl
/-- 估计 supportCoeff (∏ i ∈ s, f i) 的上界。 -/ theorem supportCoeffBound_5 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqOne]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 证明 supportCoeff (P ^ n) ≤ supportCoeff P ^ n。 -/ theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (n : ℕ) : supportCoeff (P ^ n) ≤ supportCoeff P ^ n := by
  simpa using supportCoeffBound_5 (Finset.range n) fun _ => P
/-- 估计 supportCoeff (rename f P) 的上界。 -/ theorem supportCoeffBound_9 (f : σ → τ) (P : MvPolynomial σ ℤ) : supportCoeff (rename f P) ≤ supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, supportCoeffLeNatAbs]
/-- 证明 a i ≤ P.totalDegree。 -/ theorem totalDegreeBound (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]
/-- 证明 (pderiv i P).totalDegree ≤ P.totalDegree。 -/ theorem pderivEqZero (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub
/-- 估计 supportCoeff (pderiv i P) 的上界。 -/ theorem supportCoeffLeTotalDegree (P : MvPolynomial σ ℤ) (i : σ) :
    supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (totalDegreeBound P ha i)
/-- 证明所列各项总次数条件。 -/ theorem infLeHt {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d L : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d ∧ supportCoeff (f i) ≤ L) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ supportCoeff (∑ i ∈ s, f i) ≤ s.card * L := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  calc supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := supportCoeffBound _ _
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * L := by rw [Finset.sum_const, smul_eq_mul]
/-- 证明 P 满足规模界 g'。 -/ theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 证明 (0 : MvPolynomial σ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_3 (g : ℕ) : BddDegA g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  change supportCoeff (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, supportCoeffLeNatAbs]
  norm_num
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeMvPoly_4 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : BddDegA g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change supportCoeff (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rwa [C_apply, supportCoeffLeNatAbs]
/-- 证明 (-P) 满足规模界 g。 -/ theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (supportCoeffEq P).le.trans hP.2⟩
/-- 证明 (P + Q) 满足规模界 (g + 1)。 -/ theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans ((max_le hP.1 hQ.1).trans (Nat.le_succ _)), ?_⟩
  calc supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := supportCoeffBound_3 _ _
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by ring
/-- 证明 (P * Q) 满足规模界 (g + g')。 -/ theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P) (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩
/-- 证明 (P ^ k) 满足规模界 (k * g)。 -/ theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1), ?_⟩
  calc supportCoeff (P ^ k) ≤ supportCoeff P ^ k := supportCoeffBound_7 _ _
    _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left hP.2 _
    _ = 2 ^ (k * g) := by rw [← pow_mul, mul_comm]
/-- 证明 (pderiv i P) 满足规模界 (2 * g)。 -/ theorem boundedDegreeMvPoly_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (i : σ) :
    BddDegA (2 * g) (pderiv i P) := by
  refine ⟨(pderivEqZero P i).trans (hP.1.trans (by omega)), ?_⟩
  calc supportCoeff (pderiv i P) ≤ P.totalDegree * supportCoeff P := supportCoeffLeTotalDegree P i
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2
    _ = 2 ^ (2 * g) := by ring
/-- 证明 (rename f P) 满足规模界 g。 -/ theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (f : σ → τ) :
    BddDegA g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (supportCoeffBound_9 f P).trans hP.2⟩
/-- 证明 P.support.card ≤ 2 ^ g。 -/ theorem supportLeTotalDegree {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha)
/-- 证明 (∑ i ∈ s, f i) 满足规模界 (g + s.card)。 -/ theorem boundedDegreeMembership_2 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := infLeHt s f h
  refine ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  calc s.card * 2 ^ g ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by ring
/-- 归纳得 (∏ i ∈ s, f i) 满足规模界 (s.card * g)。 -/ theorem boundedDegreeMembership_3 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact boundedDegree_3 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 证明所列各项总次数条件。 -/ theorem idealEqCard {a b : ℕ} (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, BddDegA b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc supportCoeff (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ supportCoeff (C (P.coeff d)) * supportCoeff (∏ i ∈ d.support, Q i ^ d i) := supportCoeffBound_2 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, 2 ^ (b * d i) := by
        rw [C_apply, supportCoeffLeNatAbs]
        refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hsum))
/-- 证明 (aeval Q P) 满足规模界 (g + g * g')。 -/ theorem aevalLeSupportCoeff {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, BddDegA g' (Q i)) : BddDegA (g + g * g') (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (idealEqCard P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc supportCoeff (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * 2 ^ (g * g') :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum fun d hd => (idealEqCard P hP.1 Q hQ hd).2)
      _ = supportCoeff P * 2 ^ (g * g') := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm
/-- 证明 (u • P) 满足规模界 g。 -/ theorem boundedDegree_30 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (u : ℤˣ) : BddDegA g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using boundedDegree_5 hP
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeCard {g : ℕ} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, BddDegA g (M i j)) : BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have htermA : ∀ p : Equiv.Perm τ, BddDegA (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := fun p =>
    boundedDegree_30 (boundedDegreeMembership_3 Finset.univ _ fun i _ => hM (p i) i) _
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := infLeHt Finset.univ _ fun p (_ : p ∈ Finset.univ) => htermA p
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  have hfactImpl : n.factorial ≤ 2 ^ (n * n) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
  rw [Finset.card_univ, Fintype.card_perm]
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := Nat.mul_le_mul_right _ hfactImpl
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add]; ring_nf
/-- 证明 Q 满足规模界 g。 -/ theorem boundedDegree_24 {ρ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {Q : MvPolynomial ρ ℤ}
    (φ : (ρ →₀ ℕ) → (σ →₀ ℕ)) (hφ : Function.Injective φ) (hc : ∀ b, Q.coeff b = P.coeff (φ b))
    (hd : ∀ b, b.degree ≤ (φ b).degree) (hP : BddDegA g P) : BddDegA g Q := by
  classical
  have hmem : ∀ b ∈ Q.support, φ b ∈ P.support := fun b hb => by
    rw [mem_support_iff, ← hc]; exact mem_support_iff.mp hb
  refine ⟨Finset.sup_le fun b hb => (hd b).trans ((le_totalDegree (hmem b hb)).trans hP.1), ?_⟩
  refine le_trans ?_ hP.2
  calc ∑ b ∈ Q.support, (Q.coeff b).natAbs = ∑ b ∈ Q.support, (P.coeff (φ b)).natAbs :=
        Finset.sum_congr rfl fun b _ => by rw [hc]
    _ = ∑ x ∈ Q.support.image φ, (P.coeff x).natAbs := (Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ x ∈ P.support, (P.coeff x).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)
/-- 给出 sumAlgEquiv ℤ σ τ (monomial m c) 的等价表达式。 -/ theorem sumAlgEquivEqMonom (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 c) := by
  simp [sumAlgEquiv, monomial]
/-- 化简左端为 R.coeff (Finsupp.sumElim a b)。 -/ theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (Finsupp.sumElim a b) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    classical
    have key : m = Finsupp.sumElim a b ↔ Finsupp.sumFinsuppAddEquivProdFinsupp m = (a, b) := by
      rw [← AddEquiv.eq_symm_apply]
      rfl
    rw [sumAlgEquivEqMonom, coeff_monomial, coeff_monomial]
    simp only [key]
    generalize Finsupp.sumFinsuppAddEquivProdFinsupp m = x
    obtain ⟨p, q⟩ := x
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeSumAlgEquiv {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : BddDegA g R) (a : σ →₀ ℕ) :
    BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine boundedDegree_24 (Finsupp.sumElim a) (fun b b' h => ?_) (sumAlgEquivEqCoeff R a) (fun b => ?_) hR
  · ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
  · have hb : b = (Finsupp.sumElim a b).comapDomain Sum.inr Sum.inr_injective.injOn := by
      ext i; simp
    conv_lhs => rw [hb]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _
/-- 证明外层次数与各系数的规模界。 -/ theorem optionEquivLeftAux {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : BddDegA g R) :
    NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R) := by
  refine ⟨(natDegree_optionEquivLeft ℤ R).le.trans ((degreeOf_le_totalDegree R none).trans hR.1), fun k => ?_⟩
  refine boundedDegree_24 (fun d => d.optionElim k) (fun d d' h => ?_)
    (fun d => optionEquivLeft_coeff_coeff ℤ R k d) (fun d => ?_) hR
  · simpa using congrArg Finsupp.some h
  · have hd : d = (d.optionElim k).some := (Finsupp.some_optionElim k d).symm
    conv_lhs => rw [hd]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _
/-- 给出 R 的等价表达式。 -/ theorem rEqRange (R : MvPolynomial (Option σ) ℤ) :
    R = ∑ k ∈ Finset.range ((optionEquivLeft ℤ σ R).natDegree + 1),
      rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  conv_lhs => rw [← (optionEquivLeft ℤ σ).symm_apply_apply R]
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    Polynomial.eval₂_eq_sum_range]
  rfl
/-- 证明 R 满足规模界 (2 * g + 1)。 -/ theorem boundedDegree_16 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : NatDegreeBddDegreeCond g (optionEquivLeft ℤ σ R)) : BddDegA (2 * g + 1) R := by
  set q := optionEquivLeft ℤ σ R
  rw [rEqRange R]
  have htermA : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        supportCoeff (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := boundedDegreeRename (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (supportCoeffBound_2 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, supportCoeffLeNatAbs, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := infLeHt _ _ htermA
  refine ⟨h1.trans (Nat.le_succ _), h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ (g + 1) * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf
end MvPolyBddDegreeCond
open MvPolyBddDegreeCond in
/-- 证明条件 MvPolyBddDegreeCond。 -/ theorem boundedDegree_104 : MvPolyBddDegreeCond := by
  intro σ τ g g' P Q
  refine ⟨boundedDegree, MvPolyBddDegreeCond.boundedDegreeMvPoly_3 g, boundedDegreeMvPoly, fun m hm => MvPolyBddDegreeCond.boundedDegreeMvPoly_4 hm, boundedDegree_5, boundedDegree_6,
    boundedDegree_3, boundedDegree_4, boundedDegreeMvPoly_5, MvPolyBddDegreeCond.boundedDegreeRename, supportLeTotalDegree,
    fun hP f hf => aevalLeSupportCoeff hP f hf, fun s f hf => ⟨boundedDegreeMembership_2 s f hf, boundedDegreeMembership_3 s f hf⟩,
    fun M hM => boundedDegreeCard M hM, fun R hR a => MvPolyBddDegreeCond.boundedDegreeSumAlgEquiv hR a,
    fun R hR => MvPolyBddDegreeCond.optionEquivLeftAux hR, fun R hR => MvPolyBddDegreeCond.boundedDegree_16 hR⟩
end Arithmetic.V.EffectiveForm
end
end

/- P.M83234 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
namespace MatrixMvPolyCond_2
/-- 选取 r 等，使所列约束同时成立。 -/ theorem linearIndependentEqSubmod {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hspanA, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hspanA]
/-- 选取 r 等，使所列约束同时成立。 -/ theorem matrixNeSubmod {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hspanA⟩ := linearIndependentEqSubmod (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, linearIndependentAux_54, hspan'⟩ := linearIndependentEqSubmod (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card linearIndependentAux_54
    rw [hspan', ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := linearIndependentAux_54
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hspanA]
    exact Submodule.subset_span ⟨m, rfl⟩
/-- 证明 N.det ∈ L。 -/ theorem univMembership {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n] (L : IntermediateField ℚ K)
    (N : Matrix n n K) (h : ∀ i j, N i j ∈ L) : N.det ∈ L := by
  let N' : Matrix n n L := fun i j => ⟨N i j, h i j⟩
  have hN : N = L.val.mapMatrix N' := by
    ext i j
    rfl
  rw [hN, ← AlgHom.map_det]
  exact N'.det.2
/-- 证明加入新坐标后的代数关系界。 -/ theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩
/-- 证明加入新坐标后的代数关系界。 -/ theorem algOfSize_2 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, ?_⟩
  · rw [totalDegree_X]
    exact hg
  · simpa [support_X] using Nat.one_le_two_pow
  · simp
/-- 证明 b ≤ G b。 -/ theorem addBound_9 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_self_pow (by omega) (b + 2)).trans' (by omega)).trans (hG.2 b)
/-- 证明 G (G (G b)) ≤ G^[99] b。 -/ theorem leTransIterateAddApplyLe {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : G (G (G b)) ≤ G^[99] b := by
  have hidAux : id ≤ G := fun c => addBound_9 hG c
  have h := Function.id_le_iterate_of_id_le hidAux 96 (G^[3] b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact h
end MatrixMvPolyCond_2
/-- 证明条件 LiftQuotCond。 -/ theorem hGGHc : LiftQuotCond := by
  intro G G' hGG' phiAux_4 hR E g L μ ι _ A b hι hAb aevalElim_16
  classical
  obtain ⟨c', hc'⟩ := aevalElim_16
  obtain ⟨r, f, e, hdetAux, hspanA⟩ := MatrixMvPolyCond_2.matrixNeSubmod A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hkkImpl
    by_contra hNeA
    exact hdetAux (Matrix.det_zero_of_column_eq hNeA fun i => by simp [M, hkkImpl])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have mulLeAdd : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hdetAux]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · have hG := hGG'.1
    have htop : G (G (G g)) ≤ G' g := (MatrixMvPolyCond_2.leTransIterateAddApplyLe hG g).trans (hGG'.2 g)
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have hAlgOfSizeEq_18 : ∀ k₁ k₂, M k₁ k₂ ∈ L ∧ AlgOfSize g E.y (M k₁ k₂) := fun k₁ k₂ => (hAb (f k₁)).2 (e k₂)
      have hentry : ∀ k₁ k₂, M.updateCol k (b ∘ f) k₁ k₂ ∈ L ∧
          AlgOfSize g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact (hAb (f k₁)).1
        · exact hAlgOfSizeEq_18 k₁ k₂
      have hvalAux : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hvalAux]
      have hd := (hR E g (Fin r)).2 M hcard fun k₁ k₂ => (hAlgOfSizeEq_18 k₁ k₂).2
      have hn := (hR E g (Fin r)).2 _ hcard fun k₁ k₂ => (hentry k₁ k₂).2
      have hinv := (phiAux_4 E (G g) _ _ hd hd).2.2.2.1
      have hn' := MatrixMvPolyCond_2.algOfSize (MatrixMvPolyCond_2.addBound_9 hG (G g)) hn
      have hprodA := (phiAux_4 E (G (G g)) _ _ hinv hn').2.1
      exact ⟨L.mul_mem (L.inv_mem (MatrixMvPolyCond_2.univMembership L M fun k₁ k₂ => (hAlgOfSizeEq_18 k₁ k₂).1))
        (MatrixMvPolyCond_2.univMembership L _ fun k₁ k₂ => (hentry k₁ k₂).1), MatrixMvPolyCond_2.algOfSize htop hprodA⟩
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      have h1 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
      exact ⟨L.zero_mem, MatrixMvPolyCond_2.algOfSize_2 _
        (h1.trans (((MatrixMvPolyCond_2.addBound_9 hG _).trans (MatrixMvPolyCond_2.addBound_9 hG _)).trans htop))⟩
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (hspanA m)
    have hlinAux : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlinAux, ← hc', hlinAux]
    simp only [mulLeAdd, hc']
end Arithmetic.V.EffectiveForm.CardAbs
end
end

/- P.M19990 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
/-- 取值为 (4 * (g + 1)) ^ (4 * g + 4)。 -/ def arithmeticEffectiveForm_21 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)
/-- 取值为 (4 * (g + 1)) ^ (8 * g + 8)。 -/ def arithmeticEffectiveForm_6 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)
/-- 要求存在 a 等，使所列约束同时成立。 -/ def AlgOfSizeMvPolyCond_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), AlgOfSize g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), BddDegA g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, BddDegA (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0
/-- 规定总次数与系数绝对值之和的界。 -/ def PolyMvPolyCond_28 : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, BddDegA g (W.coeff i)) → ∀ j, BddDegA ((g + 1) * k) ((Polynomial.modByMonic (Polynomial.X ^ k) W).coeff j)
/-- 要求存在 ξ 使 ξ ≠ 0。 -/ def MvPolyBddDegreeCond_30 : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, BddDegA s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0
/-- 规定有界非零多项式关系的存在性。 -/ def MvPolyPolyCond_7 : Prop := PolyMvPolyCond_28 → MvPolyBddDegreeCond_30 →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, BddDegA g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, BddDegA (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → Exceptional (arithmeticEffectiveForm_6 g) z
/-- 规定 arithmeticEffectiveForm_6 g ≤ G' g。 -/ def LiftCond_243 : Prop := ∀ G G', Lift G G' → ∀ g, arithmeticEffectiveForm_6 g ≤ G' g
/-- 规定条件 LiftCountCond。 -/ def LiftCondCond_35 : Prop := AlgOfSizeMvPolyCond_2 → PolyMvPolyCond_28 → MvPolyBddDegreeCond_30 → MvPolyPolyCond_7 → LiftCond_243 → LiftCountCond
end Arithmetic.V.EffectiveForm.CardAbs
end
end

/- P.M84983 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
section PairComm
open MvPolynomial
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ private def l1Aux {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 证明 l1Aux P = ∑ a ∈ S, (P.coeff a).natAbs。 -/ private theorem coeffEq_7 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : l1Aux P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold l1Aux
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]
/-- 证明 l1Aux (P + Q) ≤ l1Aux P + l1Aux Q。 -/ private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    l1Aux (P + Q) ≤ l1Aux P + l1Aux Q := by
  classical
  rw [coeffEq_7 (P + Q) (S := P.support ∪ Q.support) support_add,
    coeffEq_7 P Finset.subset_union_left, coeffEq_7 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 证明 l1Aux (-P) = l1Aux P。 -/ private theorem supportEq_4 {σ : Type} (P : MvPolynomial σ ℤ) : l1Aux (-P) = l1Aux P := by
  simp [l1Aux, support_neg]
/-- 证明 l1Aux (monomial s c) = c.natAbs。 -/ private theorem monomialEqNatAbs {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : l1Aux (monomial s c) = c.natAbs := by
  classical
  rw [coeffEq_7 _ (S := {s}) support_monomial_subset]
  simp
/-- 证明 l1Aux (P * Q) ≤ l1Aux P * l1Aux Q。 -/ private theorem mulBoundAux_41 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    l1Aux (P * Q) ≤ l1Aux P * l1Aux Q := by
  have hz : l1Aux (0 : MvPolynomial σ ℤ) = 0 := by simp [l1Aux]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive l1Aux hz.le supportBound _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive l1Aux hz.le supportBound _ _).trans ?_
  simp only [monomial_mul_monomial, monomialEqNatAbs, Int.natAbs_mul]
  rw [l1Aux, l1Aux, Finset.sum_mul_sum]
/-- 证明 (0 : MvPolynomial σ ℤ) 满足规模界 b。 -/ private theorem boundedDegreeMvPoly_3 {σ : Type} (b : ℕ) : BddDegA b (0 : MvPolynomial σ ℤ) := by
  simp [BddDegA]
/-- 证明 (P - c * w) 满足规模界 (b + g + 1)。 -/ private theorem boundedDegree_111 {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : BddDegA b P)
    (hc : BddDegA b c) (hw : BddDegA g w) : BddDegA (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : l1Aux (P - c * w) ≤ l1Aux P + l1Aux c * l1Aux w := by
      rw [sub_eq_add_neg]
      exact (supportBound _ _).trans (by rw [supportEq_4]; exact Nat.add_le_add_left (mulBoundAux_41 _ _) _)
    have h2 : l1Aux c * l1Aux w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : l1Aux P ≤ 2 ^ b := hP.2
    show l1Aux (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith
end PairComm
open Polynomial
/-- 给出 Polynomial.modByMonic (X ^ (k + 1)) W 的等价表达式。 -/ private theorem powEqCoeff_2 {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    Polynomial.modByMonic (X ^ (k + 1)) W = X * (Polynomial.modByMonic (X ^ k) W) - C ((Polynomial.modByMonic (X ^ k) W).coeff (W.natDegree - 1)) * W := by
  set r := Polynomial.modByMonic (X ^ k) W with hr
  set c := r.coeff (W.natDegree - 1)
  have hPolyGtMap : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree hPolyGtMap]; exact degree_modByMonic_lt _ hW
  have hdegAux : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree hPolyGtMap, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr hdegAux]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h
/-- 证明条件 PolyMvPolyCond_28。 -/ theorem modByMonicOneNatDegree : PolyMvPolyCond_28 := by
  intro σ g k W hW hsizeAux_2
  by_cases hW1Impl : W = 1
  · subst hW1Impl
    intro j
    simpa [modByMonic_one] using boundedDegreeMvPoly_3 _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact hW1Impl (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : Polynomial.modByMonic (1 : Polynomial (MvPolynomial σ ℤ)) W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [BddDegA]
    · exact boundedDegreeMvPoly_3 _
  | succ k ih =>
    intro j
    rw [powEqCoeff_2 hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine boundedDegree_111 ?_ (ih _) (hsizeAux_2 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact boundedDegreeMvPoly_3 _
    · rw [coeff_X_mul]; exact ih j
end Arithmetic.V.EffectiveForm.CardAbs
end
end

/- P.M12160 -/
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.CardAbs
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.CardAbs
variable {ι : Type} [DecidableEq ι]
/-- 按构造子分别给出 inrInl_33 的值。 -/ def inrInl_33 (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩
/-- 用多元多项式定义 mvPolyAux_317。 -/ def mvPolyAux_317 (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (inrInl_33 T) W)
/-- 用矩阵定义 matrixMvPoly_13。 -/ def matrixMvPoly_13 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)
end Arithmetic.Variants.TupleHeightInequality.CardAbs
namespace Arithmetic.Variants.TupleHeightInequality.CardAbs
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.CardAbs
/-- 规定 aeval x (matrixMvPoly_13 T ρ).det 非零。 -/ def MvPolyAevalCond_36 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), AevalPderivCond T ρ x → aeval x (matrixMvPoly_13 T ρ).det ≠ 0
/-- 要求存在满足所列约束的 D。 -/ def MvPolyDerivationCond_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (matrixMvPoly_13 T ρ).det else 0
/-- 规定 φ (P.coeff β) = 0。 -/ def CharZeroDerivationCond_6 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0
/-- 要求存在满足所列约束的 β。 -/ def MvPolyBddDegreeCond_15 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → BddDegA g W → ∃ β : {i // i ∉ T} →₀ ℕ, (mvPolyAux_317 T W).coeff β ≠ 0 ∧ BddDegA g ((mvPolyAux_317 T W).coeff β) ∧
    ∀ β' ∈ (mvPolyAux_317 T W).support, β.degree ≤ β'.degree
/-- 给出代入值的等价表达式。 -/ def MvPolyEvalCond_28 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mvPolyAux_317 T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W
/-- 规定条件 PrP26。 -/ def ArithVariantsCond_97 : Prop := MvPolyAevalCond_36 → MvPolyDerivationCond_3 → CharZeroDerivationCond_6 → MvPolyBddDegreeCond_15 →
  MvPolyEvalCond_28 → PrP26
end Arithmetic.Variants.TupleHeightInequality.CardAbs
end
end

/- P.M62565 -/
section
noncomputable section
namespace Arithmetic.Variants.TupleHeightInequality.CardAbs
open MvPolynomial
namespace CharZeroDerivationCond_6
variable {S N : Type} [CommRing S] [DecidableEq N]
/-- 用系数定义 mvPolyAux_192。 -/ def mvPolyAux_192 (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)
omit [DecidableEq N] in
/-- 由定义得 (mvPolyAux_192 f P).coeff m = f (P.coeff m)。 -/ theorem mvPolyEqCoeff_6 (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (mvPolyAux_192 f P).coeff m = f (P.coeff m) := rfl
/-- 给出 D (eval z P) 的等价表达式。 -/ theorem evalEqDerivative_3 (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (mvPolyAux_192 D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [mvPolyEqCoeff_6, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (p + q) =
        mvPolyAux_192 D.toLinearMap.toAddMonoidHom p + mvPolyAux_192 D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [mvPolyEqCoeff_6]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (p * X j) =
        mvPolyAux_192 D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [mvPolyEqCoeff_6, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true, map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj, ite_false,
        map_zero]
      ring
/-- 归纳得 φ (eval z P) = φ (P.coeff 0)。 -/ theorem evalEqCoeff_9 {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]
/-- 反证得 φ 所需的性质。 -/ theorem coeffEqZero_20 {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← evalEqCoeff_9 φ z hz P, hP, map_zero]
  | n + 1, P, β, hβ, hP, hlowAux => by
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra h
      have : β = 0 := Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩
      simp [this] at hβ
    have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    have hβ' : β - Finsupp.single k 1 + Finsupp.single k 1 = β := tsub_add_cancel_of_le hle
    have hdegAux : (β - Finsupp.single k 1).degree = n := by
      have := congrArg Finsupp.degree hβ'
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    set Q := mvPolyAux_192 (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← evalEqDerivative_3 (D k) z d k (hD k), hP, map_zero]
    have hCoeffEq : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := hlowAux α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        hlowAux _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, mvPolyEqCoeff_6, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := coeffEqZero_20 φ z d D hz hd hD n Q (β - Finsupp.single k 1) hdegAux hQz hCoeffEq
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := hlowAux _ (by omega)
    rw [hQ] at key
    simp [mvPolyEqCoeff_6, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)
end CharZeroDerivationCond_6
/-- 证明条件 CharZeroDerivationCond_6。 -/ theorem absurdMemSupportIff : CharZeroDerivationCond_6 := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP hminAux
  refine CharZeroDerivationCond_6.coeffEqZero_20 φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (hminAux α (mem_support_iff.2 h)) (not_le.2 hα)
end Arithmetic.Variants.TupleHeightInequality.CardAbs
end
end

/- P.M22196 -/
section
namespace Arithmetic.IsComplete.LiftCond_24
/-- 选取满足所列约束的 g。 -/ theorem existsArithEffectiveForm {K ι : Type} [Field K] [CharZero K] {τ : ι → K} (hτ : IsTranscendenceBasis ℚ τ) (f : K) :
    ∃ g, Arithmetic.V.EffectiveForm.AlgOfSize g τ f := by
  classical
  have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option ι => o.elim f τ) := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hQ : AlgebraicIndependent ℚ (fun o : Option ι => o.elim f τ) := h.extendScalars ℚ
    have ht := (hτ.1.option_iff_transcendental f).1 hQ
    have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) K := hτ.isAlgebraic
    exact ht (Algebra.IsAlgebraic.isAlgebraic f)
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨H, hH, hH0⟩ := hnot
  refine ⟨H.totalDegree + ∑ a ∈ H.support, (H.coeff a).natAbs, H, hH0, ⟨Nat.le_add_right _ _, ?_⟩, hH⟩
  exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
end Arithmetic.IsComplete.LiftCond_24
end

/- P.M22356 -/
section
namespace Arithmetic.IsComplete.LiftCond_24
/-- 给出 AlgebraicIndependent ℚ y 的充要条件。 -/ private theorem algebraicIndependentIff_4 {K ι : Type} [Field K] [CharZero K] (y : ι → K) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ K) y ↔ AlgebraicIndependent ℚ y :=
  algebraicIndependent_ringHom_iff_of_comp_eq (x := y)
    ((IntermediateField.botEquiv ℚ K).symm.toRingEquiv) (RingHom.id K) Function.injective_id
    (RingHom.ext_rat _ _)
/-- 给出 IsTranscendenceBasis ℚ x 的充要条件。 -/ theorem isTranscendenceBasisIff {K ι : Type} [Field K] [CharZero K] (x : ι → K) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraicIndependentIff_4]
end Arithmetic.IsComplete.LiftCond_24
end
