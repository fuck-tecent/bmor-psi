import Conjectures.Goldbach.AlreadSumProduct.AbcStatementSettings
import Conjectures.Goldbach.AlreadSumProduct.FunctionFieldDerivations
import Conjectures.Goldbach.AlreadSumProduct.VojtaBoundAssembly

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

/-! 通过超滤子极限构造局部标架。在可交换导子下考察高阶导数。通过子式控制切向量的高度。 -/

/- P.M87300 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
open NumberField Module AbcStatement Filter MvPolynomial
/-- 规定所列各项积条件。 -/ def NumMap : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C
/-- 规定所列各项多项式取值条件。 -/ def DerivationValCond : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumFieldFieldCharData U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det
/-- 要求存在满足所列约束的 κ。 -/ def UltrafilterNumFieldCond_4 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumFieldFieldCharData U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.CharZeroH x
/-- 要求存在满足所列约束的 z。 -/ def UltrafilterNumFieldCond_2 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumFieldFieldCharData U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : PtA K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)
/-- 要求存在满足所列约束的 c。 -/ def UltrafilterNumFieldCond_5 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : UltrafilterNumFieldFieldCharData U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.CharZeroH y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0
/-- 要求存在 K 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_50 : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)
/-- 规定 E = ∑ j, E (T j) • D j。 -/ def CharZeroIntermediateFieldCond_6 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → DerivationCharZeroTheory.DetEqCond κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j
/-- 要求存在 K₀ 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_35 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (infPlace : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), infPlace.FG ∧ (⊤ : IntermediateField infPlace K₀).FG ∧ IsTranscendenceBasis infPlace T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ infPlace, j x ∈ κ
/-- 规定 j (D₀ a x) = D a (j x)。 -/ def CharZeroInfinitePlaceCond : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (infPlace : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infPlace T₀ → (∀ x ∈ infPlace, j x ∈ κ) → DerivationCharZeroTheory.DetEqCond infPlace D₀ T₀ →
    DerivationCharZeroTheory.DetEqCond κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)
/-- 要求存在满足所列约束的 e。 -/ def FinitePlacePrimesCond : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = elimPadicNorm (some (e w)) x
open Classical in
/-- 要求存在 a 等，使所列约束同时成立。 -/ def PrimesLogCond_11 : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', infinitePlaceMult j u a b' = ∑ᶠ w, (Real.log (elimPadicNorm w (j (b w))) -
    w.elim 0 fun q => if ∃ k, elimPadicNorm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)
/-- 规定条件 UltrafilterNumFieldCond。 -/ def DualCondCond_9 : Prop := NumMap → UltrafilterNumFieldCond
/-- 规定条件 UltrafilterNumFieldCond_4。 -/ def DualCondCond_16 : Prop := NumMap → DerivationValCond → UltrafilterNumFieldCond_4
/-- 规定条件 UltrafilterNumFieldCond_2。 -/ def DualCondCond_14 : Prop := DerivationValCond → UltrafilterNumFieldCond_2
/-- 规定条件 UltrafilterNumFieldCond_5。 -/ def DualCondCond_11 : Prop := DerivationValCond → UltrafilterNumFieldCond_5
/-- 规定 CharZeroIntermediateFieldCond_6 的适用条件。 -/ def DualCondCond_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroIntermediateFieldCond_6 ∧ CharZeroInfinitePlaceCond
/-- 规定条件 FieldRangeSubfieldCond。 -/ def DualCondCond_12 : Prop := DualCond_2 → UltrafilterNumFieldCond_4 → CharZeroIntermediateFieldCond_50 → CharZeroIntermediateFieldCond_6 → FieldRangeSubfieldCond
/-- 规定条件 PrimesLogCond_11。 -/ def ArithCond_243 : Prop := FinitePlacePrimesCond → PrimesLogCond_11
/-- 规定条件 DualCondCond_8。 -/ def ArithCond_580 : Prop :=
  DerivationValCond → UltrafilterNumFieldCond_2 → UltrafilterNumFieldCond_5 → CharZeroIntermediateFieldCond_35 → CharZeroInfinitePlaceCond → PrimesLogCond_11 → DualCondCond_8
/-- 证明 UltrafilterNumFieldCond 等条件。 -/ theorem ambientHeight (dual : DualCond_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (height : NumMap) (value : DerivationValCond)
    (generated : CharZeroIntermediateFieldCond_50) (constants : CharZeroIntermediateFieldCond_35) (idealNeZero : FinitePlacePrimesCond) (ambientImpl : DualCondCond_9)
    (castNonnegDivNonneg : DualCondCond_16) (points : DualCondCond_14) (relation : DualCondCond_11) (expansionAux : DualCondCond_2)
    (fderivEq_2 : DualCondCond_12) (sum : ArithCond_243) (gate : ArithCond_580) :
    UltrafilterNumFieldCond ∧ FieldRangeSubfieldCond ∧ DualCondCond_8 :=
  ⟨ambientImpl height, fderivEq_2 dual (castNonnegDivNonneg height value) generated (expansionAux ext).1,
    gate value (points value) (relation value) constants (expansionAux ext).2 (sum idealNeZero)⟩
end Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
end
end

/- P.M83298 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ModularFormHeights
open Module AbcStatement Filter Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
/-- 由 classical 构造 mvPIffEval。 -/ def mvPIffEval {𝒮 : UFZero} (X : FldZeroZero 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.CharZero4 i w f then 𝒮.𝔸.val i (m f a) else 0
/-- 由 elim 构造 surjIffVal。 -/ def surjIffVal (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q
/-- 用商定义 arithmeticAux_54。 -/ def arithmeticAux_54 {𝒮 : UFZero} (X : FldZeroZero 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)
/-- 逐一检验参数所需的条件。 -/ def LeadInlCarrier {𝒮 : UFZero} (X : FldZeroZero 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v
/-- 用有限支撑和定义 eNNReal_2。 -/ def eNNReal_2 {𝒮 : UFZero} (X : FldZeroZero 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (addLeCard (surjIffVal w) (mvPIffEval X Φ (arithmeticAux_54 X v) i w))
/-- 用指数函数定义 bound。 -/ def bound (𝒮 : UFZero) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1
/-- 要求存在 θ 使 θ ≠ 0。 -/ def BoundMatrixDetCond {𝒮 : UFZero} (X : FldZeroZero 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.CharZero4 i w (f k) ∧ elimPadicNorm w (c k) ≤ bound 𝒮 μ i w) ∧ matrixDet_2 v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.coeffEq_2 v (f k) a)
/-- 规定 BoundMatrixDetCond 的适用条件。 -/ def SubmodCond_12 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CharZero2 Φ → X.LinearIndependentCond v → ∀ ε > (0 : ℝ), BoundMatrixDetCond X Φ v μ ∨ X.MatrixDetCond_6 Φ v (μ + ε)
/-- 要求存在满足所列不等式的 X'。 -/ def EtaleCoordinatesPrimesCond_3 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CharZero2 Φ → X.SubmodSpanCond_7 v → BoundMatrixDetCond X Φ v μ →
    ∃ (X' : FldZeroZero 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.CharZero2 Φ' ∧ X'.SubmodSpanCond_7 v' ∧ X.intCoeff Φ v + min μ (r * μ) ≤ X'.intCoeff Φ' v'
/-- 规定所列各项支撑条件。 -/ def NumFieldPlaceCond : Prop := (∀ w x, surjIffVal w x = elimPadicNorm w x) ∧ (∀ q, IsNonarchimedean (surjIffVal (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (elimPadicNorm w x)).Finite ∧ ∑ᶠ w, Real.log (elimPadicNorm w x) = 0 ∧
    ∑ᶠ w, |Real.log (elimPadicNorm w x)| ≤ 2 * ht x
/-- 逐一检验参数所需的条件。 -/ def DerivationSubmodCond : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.CharZero2 Φ → LeadInlCarrier X u → X.LinearIndependentCond v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < addLeCard (surjIffVal w) (mvPIffEval X Φ (arithmeticAux_54 X u) i w)) ∧
      (Function.support fun w => Real.log (addLeCard (surjIffVal w) (mvPIffEval X Φ (arithmeticAux_54 X u) i w))).Finite) ∧
    Tendsto (fun i => eNNReal_2 X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.intE Φ (X.coeffEq_2 v)))
/-- 规定 x + n * μ ≤ x'。 -/ def PrimesSupportCond : Prop := ∀ (𝒮 : UFZero) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      elimPadicNorm w (𝒮.𝔸.val i y) * a i w ≤ evalNeTop (surjIffVal w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'
/-- 汇集 comp、mem_iff 等数据。 -/ structure SubmodSpanCond_24 {𝒮 : UFZero} (X X' : FldZeroZero 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)
/-- 要求存在 X' 等，使所列约束同时成立。 -/ def EtaleCoordinatesCardCond : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : FldZeroZero 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0
/-- 要求存在 W 使 SubmodSpanCond_24 X X' j v W。 -/ def EtaleCoordinatesDerivationCond_4 : Prop := ∀ (𝒮 : UFZero) (X X' : FldZeroZero 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.LinearIndependentCond v → ∃ W, SubmodSpanCond_24 X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.SubmodSpanCond_7 v → ArithCond_18 W)
/-- 规定 X.intCoeff Φ v ≤ X'.intCoeff Φ' v'。 -/ def EtaleCoordinatesPrimesCond_8 : Prop := ∀ (𝒮 : UFZero) (X X' : FldZeroZero 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.CharZero2 Φ → X'.CharZero2 Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.LinearIndependentCond v → X'.LinearIndependentCond v' → SubmodSpanCond_24 X X' j v (Submodule.span X'.K (Set.range v')) →
    X.intCoeff Φ v ≤ X'.intCoeff Φ' v'
/-- 以 2 * X.intE Φ (X.coeffEq_2 v) 作为左端的上界。 -/ def EtaleCoordinatesPrimesCond_5 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.CharZero2 Φ → LeadInlCarrier X b → X.LinearIndependentCond v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → ArithCond_18 (Submodule.span X.K (Set.range b)) →
  (∀ x, aevalAux_2 f₀ g₀ (b (.inl x)) = 0) → aevalAux_2 f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, aevalAux_2 f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => aevalAux_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, aevalAux_2 p.1 p.2 (b x) = aevalAux_2 f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.CharZero4 i w (p.1 k) ∧
    elimPadicNorm w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.intE Φ (X.coeffEq_2 fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.intE Φ (X.coeffEq_2 v)
/-- 规定条件 DerivationSubmodCond。 -/ def LiftCondDualCondCond : Prop := DerivationValCond → NumFieldPlaceCond → CharZeroIntermediateFieldCond_6 → DerivationSubmodCond
/-- 规定条件 PrimesSupportCond。 -/ def LiftCond_53 : Prop := DerivationValCond → NumFieldPlaceCond → PrimesSupportCond
/-- 规定条件 EtaleCoordinatesCardCond。 -/ def LiftCond_9 : Prop := FieldRangeSubfieldCond → EtaleCoordinatesCardCond
/-- 规定条件 EtaleCoordinatesDerivationCond_4。 -/ def LiftCond_16 : Prop := DualCond_2 → CharZeroIntermediateFieldCond_6 → EtaleCoordinatesDerivationCond_4
/-- 规定条件 EtaleCoordinatesPrimesCond_8。 -/ def LiftCond_54 : Prop := DerivationValCond → FieldRangeSubfieldCond → CharZeroIntermediateFieldCond_6 → EtaleCoordinatesDerivationCond_4 → DerivationSubmodCond → PrimesSupportCond →
  AbsValCond_2 → EtaleCoordinatesPrimesCond_8
/-- 规定条件 EtaleCoordinatesPrimesCond_5。 -/ def LiftBoundCondCond_2 : Prop := DerivationValCond → NumFieldPlaceCond → DerivationSubmodCond → PrimesSupportCond → AbsValInlCond → AbsValInlCond_2 →
  CharZeroDerivationCond_3 → EtaleCoordinatesPrimesCond_5
/-- 规定条件 DerivationCond_6。 -/ def DerivationCondLiftCond : Prop := EtaleCoordinatesPrimesCond_8 → DerivationCond_6
/-- 规定条件 SubmodCond_12。 -/ def LiftBoundCondCond : Prop := DerivationValCond → NumMap → NumFieldPlaceCond → DerivationSubmodCond → PrimesMatrixCond_4 → SubmodCond_12
/-- 规定条件 EtaleCoordinatesPrimesCond_3。 -/ def BoundCondCond : Prop := DerivationValCond → EtaleCoordinatesCardCond → EtaleCoordinatesDerivationCond_4 → CharZeroSubmodCond_3 → EtaleCoordinatesPrimesCond_8 →
  EtaleCoordinatesPrimesCond_5 → EtaleCoordinatesPrimesCond_3
/-- 规定条件 CharZeroCond_6。 -/ def SubmodCondDerivation : Prop :=
  FieldRangeSubfieldCond → SubmodCond_12 → DerivationCond_6 → EtaleCoordinatesPrimesCond_3 → DerivationLamCond → DerivationCond_2 → CharZeroCond_6
/-- 逐项验证 CharZeroCond_6 所需的条件。 -/ theorem stepValCondGt (values : DerivationValCond) (rootA : NumMap) (expansion : CharZeroIntermediateFieldCond_6) (dual : DualCond_2)
    (fderivEq_2 : FieldRangeSubfieldCond) (cardMembership : DerivationLamCond) (space : DerivationCond_2) (maximalEqLog : NumFieldPlaceCond) (pivot : AbsValMatrixCond_6)
    (normLeEval : ValEqLiftCond) (transfer : SeminormMatrixCond) (lattice : PrimesMatrixCond_10) (short : ArithCond_171)
    (bracket : CharZeroDerivationCond_3) (matrixCard : ArithCond_165) (limit : LiftCondDualCondCond) (sum : LiftCond_53)
    (adjoin : LiftCond_9) (schemeAux_4 : LiftCond_16) (intCoeff : LiftCond_54) (mvP4 : LiftBoundCondCond_2)
    (mono : DerivationCondLiftCond) (dichotomy : LiftBoundCondCond) (step : BoundCondCond) (free : SubmodCondDerivation) : CharZeroCond_6 :=
  let liftCond_4 := limit values maximalEqLog expansion
  let matEqPlace := intCoeff values fderivEq_2 expansion (schemeAux_4 dual expansion) liftCond_4 (sum values maximalEqLog) (normLeEval pivot).2.2
  free fderivEq_2 (dichotomy values rootA maximalEqLog liftCond_4 (short transfer lattice)) (mono matEqPlace)
    (step values (adjoin fderivEq_2) (schemeAux_4 dual expansion) (matrixCard bracket) matEqPlace
      (mvP4 values maximalEqLog liftCond_4 (sum values maximalEqLog) (normLeEval pivot).1 (normLeEval pivot).2.1 bracket)) cardMembership space
end Arithmetic.V.RationalAbc.ModularFormHeights
end
end

/- P.M48907 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.IteratedDerivatives
open Module AbcStatement Filter Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond Arithmetic.V.RationalAbc.ModularFormHeights
section
variable {K : Type} [Field K] [CharZero K]
/-- 由 ofFn 构造 matNeAbs。 -/ def matNeAbs {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
/-- 用子模定义 submodAux_288。 -/ def submodAux_288 {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = matNeAbs (v ∘ a)}
/-- 取值为 ∏ j, t j ^ (a j : ℕ)。 -/ def exSubalgAlgIndep {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
/-- 规定 c = 0。 -/ def ArithCond_75 {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end
/-- 要求存在 v' 使 X.LinearIndependentCond v'。 -/ def EtaleCoordinatesDerivationCond_9 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.SubmodSpanCond_7 v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.LinearIndependentCond v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0
/-- 规定条件 X.MatrixDetCond_6 Φ v' μ。 -/ def DerivationSubmodCond_2 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.LinearIndependentCond v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.MatrixDetCond_6 Φ v μ → X.MatrixDetCond_6 Φ v' μ
/-- 规定左端属于 submodAux_288 v m。 -/ def CharZeroDerivationCond_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (matNeAbs fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (matNeAbs (v ∘ a) : K →ₗ[ℚ] K) ∈ submodAux_288 v m
/-- 要求存在 m 等，使所列约束同时成立。 -/ def CharZeroDerivationCond_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), ArithCond_75 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => matNeAbs (v ∘ a b) (x l)).det ≠ 0
/-- 要求存在满足所列约束的 t。 -/ def DerivationCond_15 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.LinearIndependentCond v → ¬ X.AlgIndependentCond v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, ArithCond_75 v (exSubalgAlgIndep (k := k) t)
/-- 要求存在 N 等，使所列约束同时成立。 -/ def EtaleCoordinatesDerivationCond_7 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.LinearIndependentCond v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = matNeAbs (v ∘ a) (exSubalgAlgIndep t b)
/-- 要求存在 k 等，使所列约束同时成立。 -/ def EtaleCoordinatesDerivationCond_2 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.LinearIndependentCond v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, elimPadicNorm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (matNeAbs (v ∘ a) (exSubalgAlgIndep t b)) = 0
/-- 要求存在 Φ₁ 使 X.CharZero2 Φ₁。 -/ def DerivationIntegralEqCond : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CharZero2 Φ → X.LinearIndependentCond v → (∀ Φ', X.CharZero2 Φ' → Φ ⊆ Φ' → X.MatrixDetCond_6 Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.CharZero2 Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.CharZero2 Φ' → Φ₁ ⊆ Φ' → X.intE Φ' (X.coeffEq_2 v) ≤ X.intE Φ₁ (X.coeffEq_2 v) + η
/-- 要求存在 Φ' 使 X.CharZero2 Φ'。 -/ def EtaleCoordinatesPrimesCond_9 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZero2 Φ → X.LinearIndependentCond v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.CharZero2 Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZero4 i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, elimPadicNorm w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, elimPadicNorm w (𝒮.𝔸.val i (X.ι (matNeAbs (fun j => ∑ b, c f (a j) b • v b) x))) *
          addLeCard (surjIffVal w) (mvPIffEval X Φ (arithmeticAux_54 X v) i w) ^ 2 ^ m ≤ addLeCard (surjIffVal w) (mvPIffEval X Φ' (arithmeticAux_54 X v) i w) ^ 2 ^ m
/-- 要求存在满足条件的实数 H。 -/ def DerivationLamCond_2 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.CharZero2 Φ → X.LinearIndependentCond v → (∀ Φ', X.CharZero2 Φ' → Φ ⊆ Φ' → X.MatrixDetCond_6 Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, elimPadicNorm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (matNeAbs (v ∘ a) (exSubalgAlgIndep t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (matNeAbs (v ∘ a) (exSubalgAlgIndep t b)) ≠ 0) → m * lam ≤ k * H
/-- 规定条件 EtaleCoordinatesDerivationCond_9。 -/ def LiftProCond : Prop := CharZeroIntermediateFieldCond_6 → EtaleCoordinatesDerivationCond_9
/-- 规定条件 DerivationCond_15。 -/ def DerivationCondLiftCond_2 : Prop := CharZeroIntermediateFieldCond_6 → DerivationCond_15
/-- 规定条件 EtaleCoordinatesDerivationCond_2。 -/ def LiftCond_19 : Prop := DerivationValCond → NumMap → EtaleCoordinatesDerivationCond_7 → EtaleCoordinatesDerivationCond_2
/-- 规定条件 DerivationIntegralEqCond。 -/ def LiftCondDerivationCond_2 : Prop := DerivationValCond → NumFieldPlaceCond → DerivationSubmodCond → PrimesSupportCond → DerivationIntegralEqCond
/-- 规定条件 EtaleCoordinatesPrimesCond_9。 -/ def LiftCond_49 : Prop := DerivationValCond → NumFieldPlaceCond → DerivationSubmodCond → EtaleCoordinatesPrimesCond_9
/-- 规定条件 DerivationLamCond_2。 -/ def LiftCondDerivationCond : Prop := DerivationValCond → NumFieldPlaceCond → DerivationSubmodCond → PrimesSupportCond → CharZeroDerivationCond_5 → DerivationIntegralEqCond → EtaleCoordinatesPrimesCond_9 →
  DerivationLamCond_2
/-- 规定条件 DerivationLamCond。 -/ def LiftCond_45 : Prop := EtaleCoordinatesDerivationCond_9 → DerivationSubmodCond_2 → CharZeroDerivationCond_8 → DerivationCond_15 →
  EtaleCoordinatesDerivationCond_2 → DerivationLamCond_2 → DerivationLamCond
/-- 由 cardMembership 推出 DerivationLamCond。 -/ theorem cardMembershipCommuting (values : DerivationValCond) (rootA : NumMap) (expansion : CharZeroIntermediateFieldCond_6)
    (maximalEqLog : NumFieldPlaceCond) (liftCond_4 : DerivationSubmodCond) (sum : PrimesSupportCond) (span : DerivationSubmodCond_2) (leading : CharZeroDerivationCond_5)
    (wronskian : CharZeroDerivationCond_8) (degree : EtaleCoordinatesDerivationCond_7) (commuting : LiftProCond)
    (independent : DerivationCondLiftCond_2) (small : LiftCond_19) (stationary : LiftCondDerivationCond_2)
    (rangeNonunits : LiftCond_49) (order : LiftCondDerivationCond) (cardMembership : LiftCond_45) : DerivationLamCond :=
  cardMembership (commuting expansion) span wronskian (independent expansion) (small values rootA degree)
    (order values maximalEqLog liftCond_4 sum leading (stationary values maximalEqLog liftCond_4 sum) (rangeNonunits values maximalEqLog liftCond_4))
end Arithmetic.V.RationalAbc.IteratedDerivatives
end
end

/- P.M34244 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ModularFormHeights.primeAlgNumbers
/-- 证明 m.factorization p = 0。 -/ private lemma factorizationEqZero {m p : ℕ} (h : p ∉ m.primeFactors) : m.factorization p = 0 :=
  Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
/-- 化简左端为 Real.log m。 -/ private lemma primeFactorsEqLog {m : ℕ} {S : Finset ℕ} (hS : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact (Finset.sum_subset hS fun p _ hp => by simp [factorizationEqZero hp]).symm
/-- 给出 Real.log (elimPadicNorm (some q) x) 的等价表达式。 -/ private lemma logEqDen (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log (elimPadicNorm (some q) x) =
      ((x.den.factorization q : ℝ) - (x.num.natAbs.factorization q : ℝ)) * Real.log (q : ℕ) := by
  have hq : (q : ℕ).Prime := q.2
  simp only [elimPadicNorm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow, padicValRat_def,
    Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  simp only [padicValInt]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring
end Arithmetic.V.RationalAbc.ModularFormHeights.primeAlgNumbers
namespace Arithmetic.V.RationalAbc.ModularFormHeights
open primeAlgNumbers
/-- 证明条件 NumFieldPlaceCond。 -/ theorem haveIPrime : NumFieldPlaceCond := by
  refine ⟨fun w x => ?_, fun q => ?_, fun x hx => ?_⟩
  · cases w with
    | none => simp [surjIffVal, elimPadicNorm]
    | some q => simp [surjIffVal, elimPadicNorm]
  · haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    intro a b
    simp only [surjIffVal, Option.elim, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast padicNorm.nonarchimedean
  · set n := x.num.natAbs with denAux_13
    set d := x.den with hSubEqD
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
    have hd : d ≠ 0 := x.den_nz
    have hnd : n * d ≠ 0 := mul_ne_zero hn hd
    set S := (n * d).primeFactors with consAux_35
    set T : Finset Nat.Primes := S.subtype Nat.Prime with hSubmatrixSucc
    have hnS : n.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right n d) hnd
    have hdSImpl : d.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left d n) hnd
    set g : ℕ → ℝ := fun p => ((d.factorization p : ℝ) - (n.factorization p : ℝ)) * Real.log p with finitePlaceLog_9
    have hsome : ∀ q : Nat.Primes, Real.log (elimPadicNorm (some q) x) = g q := fun q => logEqDen q hx
    have hRealEqTrue : Real.log (elimPadicNorm none x) = Real.log n - Real.log d := by
      have hcast : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := Rat.cast_def x
      have hnum : (x.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hx)
      have hden : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
      have habs : (n : ℝ) = |(x.num : ℝ)| := by rw [denAux_13, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      simp only [elimPadicNorm, Option.elim, Real.log_abs]
      rw [hcast, Real.log_div hnum hden, habs, Real.log_abs]
    have hSumEq_29 : ∀ h : ℕ → ℝ, ∑ q ∈ T, h q = ∑ p ∈ S, h p := fun h => by
      rw [hSubmatrixSucc]
      exact Finset.sum_subtype_of_mem h fun p hp => Nat.prime_of_mem_primeFactors hp
    have hzeroA : ∀ p ∉ S, g p = 0 := fun p hp => by
      simp [finitePlaceLog_9, factorizationEqZero (fun h => hp (hnS h)),
        factorizationEqZero (fun h => hp (hdSImpl h))]
    have hsupp : (Function.support fun w => Real.log (elimPadicNorm w x)) ⊆ ↑(Finset.insertNone T) := by
      intro w hw
      cases w with
      | none => simp
      | some q =>
        rw [Finset.mem_coe, Finset.some_mem_insertNone, hSubmatrixSucc]
        exact Finset.mem_subtype.mpr (by_contra fun h => hw ((hsome q).trans (hzeroA q h)))
    have hsupp' : (Function.support fun w => |Real.log (elimPadicNorm w x)|) ⊆ ↑(Finset.insertNone T) := fun w hw =>
      hsupp (by simpa [Function.mem_support] using hw)
    refine ⟨(Finset.insertNone T).finite_toSet.subset hsupp, ?_, ?_⟩
    · rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_insertNone, hRealEqTrue]
      simp_rw [hsome]
      rw [hSumEq_29 g, finitePlaceLog_9]
      simp only [sub_mul, Finset.sum_sub_distrib, primeFactorsEqLog hnS, primeFactorsEqLog hdSImpl]
      ring
    · rw [finsum_eq_sum_of_support_subset _ hsupp', Finset.sum_insertNone, hRealEqTrue]
      simp_rw [hsome]
      rw [hSumEq_29 fun p => |g p|]
      have hbound : ∑ p ∈ S, |g p| ≤ Real.log d + Real.log n := by
        rw [← primeFactorsEqLog hdSImpl, ← primeFactorsEqLog hnS, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p _ => ?_
        have hL : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        have ha : (0 : ℝ) ≤ d.factorization p := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ n.factorization p := Nat.cast_nonneg _
        rw [finitePlaceLog_9, abs_mul, abs_of_nonneg hL, ← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hL
      have hRkE : AbcStatement.ht x = Real.log (max (n : ℝ) (d : ℝ)) := by
        rw [denAux_13, hSubEqD, AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
          Nat.cast_max]
      have hn1 : Real.log n ≤ AbcStatement.ht x := by
        rw [hRkE]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (le_max_left _ _)
      have hd1Aux : Real.log d ≤ AbcStatement.ht x := by
        rw [hRkE]
        exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (le_max_right _ _)
      rcases abs_cases (Real.log n - Real.log d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
end Arithmetic.V.RationalAbc.ModularFormHeights
end
end

/- P.M02659 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ModularFormHeights.SeminormMatrixCond
open Matrix
/-- 选取满足所列约束的 c。 -/ theorem normBoundAux_193 {r : ℕ} (N : Seminorm ℝ (Fin r → ℝ)) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ c > 0, ∀ x, c * ‖x‖ ≤ N x := by
  classical
  have hC0Aux : 0 ≤ ∑ i, N (Pi.single i 1) := Finset.sum_nonneg fun i _ => apply_nonneg N _
  have hupAux : ∀ x, N x ≤ (∑ i, N (Pi.single i 1)) * ‖x‖ := by
    intro x
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin r → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc N x = N (∑ i, x i • (Pi.single i 1 : Fin r → ℝ)) := by rw [← hx]
      _ ≤ ∑ i, N (x i • (Pi.single i 1 : Fin r → ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
      _ = ∑ i, |x i| * N (Pi.single i 1) := by simp [map_smul_eq_mul, Real.norm_eq_abs]
      _ ≤ ∑ i, ‖x‖ * N (Pi.single i 1) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) (apply_nonneg N _)
      _ = (∑ i, N (Pi.single i 1)) * ‖x‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcont : Continuous N := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨_, hC0Aux⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub N x y).trans (hupAux _)
  have hSphereMembership_2 : ∀ x : Fin r → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin r → ℝ) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hx).ne']
  by_cases hNeA : (Metric.sphere (0 : Fin r → ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, hminAux⟩ := (isCompact_sphere (0 : Fin r → ℝ) 1).exists_isMinOn hNeA hcont.continuousOn
    have hNeZeroOfMemUnitSphereDistinct : x₀ ≠ 0 := by
      rintro rfl
      rw [mem_sphere_zero_iff_norm, norm_zero] at hx₀
      exact zero_ne_one hx₀
    refine ⟨N x₀, lt_of_le_of_ne (apply_nonneg N _) fun h => hNeZeroOfMemUnitSphereDistinct (hN _ h.symm), fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := isMinOn_iff.1 hminAux _ (hSphereMembership_2 x hx)
      rw [map_smul_eq_mul, norm_inv, norm_norm] at h1
      calc N x₀ * ‖x‖ ≤ ‖x‖⁻¹ * N x * ‖x‖ := mul_le_mul_of_nonneg_right h1 hxn.le
        _ = N x := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact absurd ⟨_, hSphereMembership_2 x hx⟩ hNeA
/-- 选取 v 使 v ≠ 0。 -/ theorem mulNotMemLattice {r : ℕ} (N : Seminorm ℝ (Fin r → ℝ)) (hN : ∀ x, N x = 0 → x = 0) (u₀ : Fin r → ℤ)
    (minimalPeriodA : u₀ ≠ 0) : ∃ v : Fin r → ℤ, v ≠ 0 ∧
      ∀ u : Fin r → ℤ, u ≠ 0 → N (fun a => (v a : ℝ)) ≤ N (fun a => (u a : ℝ)) := by
  obtain ⟨c, hc, hlowAux⟩ := normBoundAux_193 N hN
  set B := N (fun a => (u₀ a : ℝ)) with hB
  have hS : {u : Fin r → ℤ | u ≠ 0 ∧ N (fun a => (u a : ℝ)) ≤ B}.Finite := by
    refine (Set.finite_Icc (fun _ => -⌈B / c⌉) (fun _ => ⌈B / c⌉)).subset fun u hu => ?_
    have hle : ‖(fun a => (u a : ℝ))‖ ≤ B / c := by
      rw [le_div_iff₀ hc, mul_comm]; exact (hlowAux _).trans hu.2
    have hb : ∀ a, |u a| ≤ ⌈B / c⌉ := fun a => by
      have h0 : |(u a : ℝ)| ≤ ‖(fun a => (u a : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun a => (u a : ℝ)) a
      have h1 : |(u a : ℝ)| ≤ B / c := h0.trans hle
      have h2 : ((|u a| : ℤ) : ℝ) ≤ ⌈B / c⌉ := by push_cast; exact h1.trans (Int.le_ceil _)
      exact_mod_cast h2
    exact Set.mem_Icc.2 ⟨Pi.le_def.2 fun a => neg_le_of_abs_le (hb a), Pi.le_def.2 fun a => le_of_abs_le (hb a)⟩
  obtain ⟨v, hvSImpl, hvAux⟩ := Set.exists_min_image _ (fun u : Fin r → ℤ => N (fun a => (u a : ℝ))) hS
    ⟨u₀, minimalPeriodA, le_rfl⟩
  refine ⟨v, hvSImpl.1, fun u hu => ?_⟩
  by_cases hPMemS : N (fun a => (u a : ℝ)) ≤ B
  · exact hvAux u ⟨hu, hPMemS⟩
  · exact hvSImpl.2.trans (not_le.1 hPMemS).le
/-- 选取 U 等，使所列约束同时成立。 -/ theorem mulEq_1112 {r : ℕ} (v : Fin (r + 1) → ℤ) (hvAux : v ≠ 0) :
    ∃ (U V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) (d : ℤ), U * V = 1 ∧ ∀ a, v a = d * U a 0 := by
  classical
  obtain ⟨n, S⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin (r + 1))) (Submodule.span ℤ {v})
  have hSubmodEq_21 : v ∈ Submodule.span ℤ {v} := Submodule.mem_span_singleton_self v
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have h1 := S.bN.sum_repr ⟨v, hSubmodEq_21⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact absurd (by simpa using (congrArg Subtype.val h1).symm) hvAux
    · exact h
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 (S.bN ⟨0, hn⟩).2
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact S.bN.ne_zero ⟨0, hn⟩ (Subtype.ext (by simpa using hm.symm))
  have hzeroA : ∀ j, j ≠ S.f ⟨0, hn⟩ → S.bM.repr v j = 0 := by
    intro j hj
    have h1 : m * S.bM.repr v j = S.a ⟨0, hn⟩ * (Finsupp.single (S.f ⟨0, hn⟩) (1 : ℤ)) j := by
      have h2 := congrArg (fun x => S.bM.repr x j) (hm.trans (S.snf ⟨0, hn⟩))
      simp only [map_smul, Finsupp.smul_apply, S.bM.repr_self, smul_eq_mul] at h2
      exact h2
    simp only [Finsupp.single_apply, Ne.symm hj, ↓reduceIte, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hm0
  have zMod_270 : v = S.bM.repr v (S.f ⟨0, hn⟩) • S.bM (S.f ⟨0, hn⟩) := by
    conv_lhs => rw [← S.bM.sum_repr v]
    exact Finset.sum_eq_single _ (fun j _ hj => by rw [hzeroA j hj, zero_smul]) (by simp)
  refine ⟨Matrix.of fun a j => S.bM (Equiv.swap 0 (S.f ⟨0, hn⟩) j) a,
    Matrix.of fun j a => S.bM.repr (Pi.single a 1) (Equiv.swap 0 (S.f ⟨0, hn⟩) j),
    S.bM.repr v (S.f ⟨0, hn⟩), ?_, fun a => ?_⟩
  · ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Equiv.sum_comp (Equiv.swap 0 (S.f ⟨0, hn⟩))
      (fun j => S.bM j a * S.bM.repr (Pi.single a' 1) j)]
    have h1 := congrFun (S.bM.sum_repr (Pi.single a' (1 : ℤ))) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [show (if a = a' then (1 : ℤ) else 0) = (Pi.single a' (1 : ℤ) : Fin (r + 1) → ℤ) a by simp [Pi.single_apply], ← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [Matrix.of_apply, Equiv.swap_apply_left]
    calc v a = (S.bM.repr v (S.f ⟨0, hn⟩) • S.bM (S.f ⟨0, hn⟩)) a := congrFun zMod_270 a
      _ = _ := by simp
/-- 选取 e' 使 (Matrix.of e').det ≠ 0。 -/ theorem matrixDistinct_11 {r : ℕ} (N : Seminorm ℝ (Fin r → ℝ)) (B : ℝ) (U V : Matrix (Fin r) (Fin r) ℤ)
    (hUV : U * V = 1) (e : Fin r → Fin r → ℤ) (he : (Matrix.of e).det ≠ 0)
    (hN : ∀ b, N (U.map (Int.castRingHom ℝ) *ᵥ fun a => (e b a : ℝ)) ≤ B) :
    ∃ e' : Fin r → Fin r → ℤ, (Matrix.of e').det ≠ 0 ∧ ∀ b, N (fun a => (e' b a : ℝ)) ≤ B := by
  refine ⟨fun b => U *ᵥ e b, ?_, fun b => ?_⟩
  · have h1 : Matrix.of (fun b => U *ᵥ e b) = Matrix.of e * U.transpose := by
      ext b a
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
    have hU : U.det ≠ 0 := fun h => by
      have h2 := congrArg Matrix.det hUV
      rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h2
      exact zero_ne_one h2
    rw [h1, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero he hU
  · have h1 : (fun a => ((U *ᵥ e b) a : ℝ)) = U.map (Int.castRingHom ℝ) *ᵥ fun a => (e b a : ℝ) := by
      funext a
      simpa [Function.comp_def] using RingHom.map_mulVec (Int.castRingHom ℝ) U (e b) a
    rw [h1]
    exact hN b
/-- 证明条件 BddBelow。 -/ theorem bddBelowGtCons {n : ℕ} (N : Seminorm ℝ (Fin (n + 1) → ℝ)) (z : Fin n → ℝ) :
    BddBelow (Set.range fun t : ℝ => N (Fin.cons t z)) :=
  ⟨0, Set.forall_mem_range.2 fun _ => apply_nonneg N _⟩
/-- 化简左端为 a • Fin.cons s z。 -/ theorem consEq_10 {n : ℕ} (a s : ℝ) (z : Fin n → ℝ) :
    (Fin.cons (a * s) (a • z) : Fin (n + 1) → ℝ) = a • Fin.cons s z := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
/-- 化简左端为 Fin.cons t z + Fin.cons s w。 -/ theorem consEq_6 {n : ℕ} (t s : ℝ) (z w : Fin n → ℝ) :
    (Fin.cons (t + s) (z + w) : Fin (n + 1) → ℝ) = Fin.cons t z + Fin.cons s w := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
/-- 化简左端为 0。 -/ theorem valueEqZero_1217 {n : ℕ} : (Fin.cons 0 0 : Fin (n + 1) → ℝ) = 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
/-- 用范数定义 seminormAux。 -/ def seminormAux {n : ℕ} (N : Seminorm ℝ (Fin (n + 1) → ℝ)) : Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.ofSMulLE (fun z => ⨅ t : ℝ, N (Fin.cons t z))
    (le_antisymm ((ciInf_le (bddBelowGtCons N 0) 0).trans_eq (by rw [valueEqZero_1217, map_zero]))
      (le_ciInf fun _ => apply_nonneg N _))
    (fun z w => by
      have h1 : ∀ t s : ℝ, ⨅ u : ℝ, N (Fin.cons u (z + w)) ≤ N (Fin.cons t z) + N (Fin.cons s w) := fun t s =>
        (ciInf_le (bddBelowGtCons N _) (t + s)).trans (by rw [consEq_6]; exact map_add_le_add N _ _)
      have h2 : ∀ s : ℝ, (⨅ u : ℝ, N (Fin.cons u (z + w))) - N (Fin.cons s w) ≤ ⨅ t : ℝ, N (Fin.cons t z) :=
        fun s => le_ciInf fun t => by linarith [h1 t s]
      have h3 : (⨅ u : ℝ, N (Fin.cons u (z + w))) - ⨅ t : ℝ, N (Fin.cons t z) ≤ ⨅ s : ℝ, N (Fin.cons s w) :=
        le_ciInf fun s => by linarith [h2 s]
      linarith)
    (fun a z => by
      have h1 : ∀ s : ℝ, (⨅ t : ℝ, N (Fin.cons t (a • z))) ≤ ‖a‖ * N (Fin.cons s z) := fun s =>
        (ciInf_le (bddBelowGtCons N _) (a * s)).trans_eq (by rw [consEq_10, map_smul_eq_mul])
      rcases eq_or_ne a 0 with rfl | ha
      · simpa using h1 0
      · have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
        rw [← div_le_iff₀' ha']
        exact le_ciInf fun s => by rw [div_le_iff₀' ha']; exact h1 s)
/-- 给出 seminormAux N z 的等价表达式。 -/ theorem seminormEqCons {n : ℕ} (N : Seminorm ℝ (Fin (n + 1) → ℝ)) (z : Fin n → ℝ) :
    seminormAux N z = ⨅ t : ℝ, N (Fin.cons t z) := rfl
/-- 要求存在 e 使 (Matrix.of e).det ≠ 0。 -/ def SeminormMatrixCond_2 (r : ℕ) : Prop := ∀ (N : Seminorm ℝ (Fin r → ℝ)) (ε : ℝ), 0 < ε → (∀ x, N x = 0 → x = 0) →
  (∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|) →
  ∃ e : Fin r → Fin r → ℤ, (Matrix.of e).det ≠ 0 ∧ ∀ b, N (fun a => e b a) ≤ 3 ^ r / ε
/-- 选取 e 使 (Matrix.of e).det ≠ 0。 -/ theorem matrixNePow {n : ℕ} (ih : SeminormMatrixCond_2 n) (N : Seminorm ℝ (Fin (n + 1) → ℝ)) (ε : ℝ)
    (hε : 0 < ε) (hN : ∀ x, N x = 0 → x = 0)
    (h : ∀ θ : Fin (n + 1) → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|)
    (hminAux : ∀ u : Fin (n + 1) → ℤ, u ≠ 0 → N (Pi.single 0 1) ≤ N (fun a => (u a : ℝ))) :
    ∃ e : Fin (n + 1) → Fin (n + 1) → ℤ, (Matrix.of e).det ≠ 0 ∧
      ∀ b, N (fun a => e b a) ≤ 3 ^ (n + 1) / ε := by
  classical
  obtain ⟨c, hc, hlowAux⟩ := normBoundAux_193 N hN
  have hcons : ∀ (t : ℝ) (z : Fin n → ℝ), ‖z‖ ≤ ‖(Fin.cons t z : Fin (n + 1) → ℝ)‖ := fun t z =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa using norm_le_pi_norm (Fin.cons t z : Fin (n + 1) → ℝ) i.succ
  have hValueNonneg_61 : ∀ z, seminormAux N z = 0 → z = 0 := fun z hz => by
    have h1 : c * ‖z‖ ≤ seminormAux N z := by
      rw [seminormEqCons]
      exact le_ciInf fun t => (mul_le_mul_of_nonneg_left (hcons t z) hc.le).trans (hlowAux _)
    rw [hz] at h1
    have h2 : ‖z‖ ≤ 0 := by nlinarith [norm_nonneg z]
    exact norm_le_zero_iff.1 h2
  have hSpanGtWithLp : ∀ θ : Fin n → ℤ, θ ≠ 0 → ∃ z, seminormAux N z ≤ 1 ∧ ε ≤ |∑ a, θ a * z a| := by
    intro θ hθ
    obtain ⟨x, hx1, hXBound_4⟩ := h (Fin.cons 0 θ : Fin (n + 1) → ℤ)
      (fun h0 => hθ (funext fun a => by simpa using congrFun h0 a.succ))
    refine ⟨Fin.tail x, ?_, ?_⟩
    · calc seminormAux N (Fin.tail x) ≤ N (Fin.cons (x 0) (Fin.tail x)) := by
            rw [seminormEqCons]; exact ciInf_le (bddBelowGtCons N _) _
        _ = N x := by rw [Fin.cons_self_tail]
        _ ≤ 1 := hx1
    · simpa [Fin.sum_univ_succ, Fin.tail] using hXBound_4
  obtain ⟨e', hHeSeminorm, heAux⟩ := ih (seminormAux N) ε hε hValueNonneg_61 hSpanGtWithLp
  have hδ : 0 < 3 ^ n / (2 * ε) := by positivity
  have hlift : ∀ b, ∃ t : ℝ, N (Fin.cons t fun a => (e' b a : ℝ)) <
      seminormAux N (fun a => (e' b a : ℝ)) + 3 ^ n / (2 * ε) := fun b => by
    rw [seminormEqCons]
    exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hδ)
  choose t ht using hlift
  let y : Fin n → Fin (n + 1) → ℤ := fun b => (Fin.cons (round (t b)) (e' b) : Fin (n + 1) → ℤ)
  have hyR : ∀ b, (fun a => (y b a : ℝ)) =
      (Fin.cons (t b) fun a => (e' b a : ℝ)) + ((round (t b) : ℝ) - t b) • Pi.single 0 1 := by
    intro b
    ext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [y]
    · simp [y, Fin.succ_ne_zero]
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    apply hHeSeminorm
    refine Matrix.det_eq_zero_of_row_eq_zero b fun a => ?_
    simpa [y] using congrFun hb a.succ
  have hMaxBound_3 : ∀ b, N (fun a => (y b a : ℝ)) ≤
      seminormAux N (fun a => (e' b a : ℝ)) + 3 ^ n / (2 * ε) + N (Pi.single 0 1) / 2 := by
    intro b
    rw [hyR b]
    refine (map_add_le_add N _ _).trans ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    have h1 : |(round (t b) : ℝ) - t b| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have h2 := mul_le_mul_of_nonneg_right h1 (apply_nonneg N (Pi.single 0 1))
    linarith [ht b]
  have valuationEq_252 : 2 * (3 ^ n / ε) + 2 * (3 ^ n / (2 * ε)) = (3 : ℝ) ^ (n + 1) / ε := by
    field_simp; ring
  have hyb : ∀ b, N (fun a => (y b a : ℝ)) ≤ 3 ^ (n + 1) / ε := by
    intro b
    have h1 := hminAux (y b) (hy0 b)
    have h2 := hMaxBound_3 b
    have h3 := heAux b
    linarith
  have he0 : N (Pi.single 0 1) ≤ 3 ^ (n + 1) / ε := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      obtain ⟨x, hx1, hXBound_4⟩ := h (Pi.single 0 1) (fun h0 => by simpa using congrFun h0 0)
      have hx : x = x 0 • (Pi.single 0 1 : Fin (0 + 1) → ℝ) := by
        ext a
        rw [Fin.fin_one_eq_zero a]
        simp
      have h1 : N x = |x 0| * N (Pi.single 0 1) := by
        conv_lhs => rw [hx]
        rw [map_smul_eq_mul, Real.norm_eq_abs]
      have h2 : ε ≤ |x 0| := by simpa using hXBound_4
      have h3 := mul_le_mul_of_nonneg_right h2 (apply_nonneg N (Pi.single 0 1))
      rw [le_div_iff₀ hε]
      norm_num
      linarith
    · exact (hminAux _ (hy0 ⟨0, hn⟩)).trans (hyb _)
  have hcast : (fun a => (((Pi.single (0 : Fin (n + 1)) (1 : ℤ) : Fin (n + 1) → ℤ) a : ℤ) : ℝ)) = Pi.single 0 1 := by
    ext a
    by_cases ha : a = 0 <;> simp [ha]
  refine ⟨Fin.cons (Pi.single 0 1) y, ?_, fun b => ?_⟩
  · have hsub : (Matrix.of (Fin.cons (Pi.single 0 1) y : Fin (n + 1) → Fin (n + 1) → ℤ)).submatrix Fin.succ
        (Fin.succAbove 0) = Matrix.of e' := by
      ext b a
      simp [y]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hsub]
    simpa [Fin.succ_ne_zero] using hHeSeminorm
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp only [Fin.cons_zero]
      rw [hcast]
      exact he0
    · simpa using hyb b
/-- 归纳得条件 SeminormMatrixCond_2 r。 -/ theorem matrixDetFinZero (r : ℕ) : SeminormMatrixCond_2 r := by
  induction r with
  | zero =>
    intro N ε _ _ _
    exact ⟨fun b => b.elim0, by rw [Matrix.det_fin_zero]; exact one_ne_zero, fun b => b.elim0⟩
  | succ n ih =>
    intro N ε hε hN h
    classical
    obtain ⟨v, hv0Aux, hvAux⟩ := mulNotMemLattice N hN (Pi.single 0 1) (fun h0 => by simpa using congrFun h0 0)
    obtain ⟨U, V, d, hUV, hvU⟩ := mulEq_1112 v hv0Aux
    have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
    have hCastRingHomEq_11 : U.map (Int.castRingHom ℝ) * V.map (Int.castRingHom ℝ) = 1 := by
      have h1 := congrArg (Int.castRingHom ℝ).mapMatrix hUV
      rwa [map_mul, map_one] at h1
    have hCastRingHomEqMulEqOneComm : V.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ) = 1 := mul_eq_one_comm.1 hCastRingHomEq_11
    have hdefAux : ∀ x, N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) x = 0 → x = 0 := by
      intro x hx
      rw [Seminorm.comp_apply, Matrix.toLin'_apply] at hx
      have h1 := hN _ hx
      calc x = (V.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ)) *ᵥ x := by rw [hCastRingHomEqMulEqOneComm, Matrix.one_mulVec]
        _ = V.map (Int.castRingHom ℝ) *ᵥ (U.map (Int.castRingHom ℝ) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h1, Matrix.mulVec_zero]
    have hSpanGtWithLp : ∀ θ : Fin (n + 1) → ℤ, θ ≠ 0 → ∃ x, N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) x ≤ 1 ∧
        ε ≤ |∑ a, θ a * x a| := by
      intro θ hθ
      obtain ⟨x, hx1, hXBound_4⟩ := h (θ ᵥ* V) (fun h0 => hθ (by
        have h1 := congrArg (· ᵥ* U) h0
        simpa [Matrix.vecMul_vecMul, hVU] using h1))
      refine ⟨V.map (Int.castRingHom ℝ) *ᵥ x, ?_, ?_⟩
      · rw [Seminorm.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hCastRingHomEq_11, Matrix.one_mulVec]
        exact hx1
      · have h1 : ∀ a, ((θ ᵥ* V) a : ℝ) = ((fun i => (θ i : ℝ)) ᵥ* V.map (Int.castRingHom ℝ)) a := fun a => by
          simpa [Function.comp_def] using RingHom.map_vecMul (Int.castRingHom ℝ) V θ a
        have h2 : ∑ a, (θ a : ℝ) * (V.map (Int.castRingHom ℝ) *ᵥ x) a = ∑ a, ((θ ᵥ* V) a : ℝ) * x a := by
          calc ∑ a, (θ a : ℝ) * (V.map (Int.castRingHom ℝ) *ᵥ x) a
              = (fun i => (θ i : ℝ)) ⬝ᵥ (V.map (Int.castRingHom ℝ) *ᵥ x) := rfl
            _ = ((fun i => (θ i : ℝ)) ᵥ* V.map (Int.castRingHom ℝ)) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
            _ = ∑ a, ((θ ᵥ* V) a : ℝ) * x a := by simp only [dotProduct, h1]
        rw [h2]
        exact hXBound_4
    have hminAux : ∀ u : Fin (n + 1) → ℤ, u ≠ 0 → N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) (Pi.single 0 1) ≤
        N.comp (Matrix.toLin' (U.map (Int.castRingHom ℝ))) (fun a => (u a : ℝ)) := by
      intro u hu
      rw [Seminorm.comp_apply, Seminorm.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
      have hw : (U.map (Int.castRingHom ℝ)).col 0 = fun a => (U a 0 : ℝ) := by
        ext a; simp
      have hUuImpl : (U.map (Int.castRingHom ℝ) *ᵥ fun a => (u a : ℝ)) = fun a => ((U *ᵥ u) a : ℝ) := by
        ext a
        simpa [Function.comp_def] using (RingHom.map_mulVec (Int.castRingHom ℝ) U u a).symm
      have hSeminorm : U *ᵥ u ≠ 0 := fun h0 => hu (by
        have h1 := congrArg (V *ᵥ ·) h0
        simpa [Matrix.mulVec_mulVec, hVU] using h1)
      rw [hw, hUuImpl]
      refine le_trans ?_ (hvAux _ hSeminorm)
      have hd : d ≠ 0 := by
        rintro rfl
        exact hv0Aux (funext fun a => by simp [hvU a])
      have hValPoly : (fun a => (v a : ℝ)) = (d : ℝ) • fun a => (U a 0 : ℝ) := by
        ext a; simp [hvU a]
      rw [hValPoly, map_smul_eq_mul, Real.norm_eq_abs]
      have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd
      nlinarith [apply_nonneg N fun a => (U a 0 : ℝ)]
    obtain ⟨e, hSeminorm_2, he⟩ := matrixNePow ih _ ε hε hdefAux hSpanGtWithLp hminAux
    exact matrixDistinct_11 N _ U V hUV e hSeminorm_2 fun b => by
      simpa [Seminorm.comp_apply, Matrix.toLin'_apply] using he b
end Arithmetic.V.RationalAbc.ModularFormHeights.SeminormMatrixCond
namespace Arithmetic.V.RationalAbc.ModularFormHeights
/-- 证明条件 SeminormMatrixCond。 -/ theorem arithmeticAux_104 : SeminormMatrixCond := fun r => SeminormMatrixCond.matrixDetFinZero r
end Arithmetic.V.RationalAbc.ModularFormHeights
end
end

/- P.M98526 -/
section
noncomputable section
open Matrix Module
namespace Arithmetic.V.RationalAbc.ModularFormHeights.ModelSubmodCond
/-- 选取 z 使 x * m = z。 -/ theorem mulEqZ_8 {x : ℚ} {m : ℕ} (h : x.den ∣ m) : ∃ z : ℤ, x * m = z := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩
/-- 证明 padicNorm p (x * m) ≤ 1。 -/ theorem padicNormLeOne_8 (p : ℕ) [Fact p.Prime] {x : ℚ} {m : ℕ} (h : x.den ∣ m) :
    padicNorm p (x * m) ≤ 1 := by
  obtain ⟨z, hz⟩ := mulEqZ_8 h
  rw [hz]
  exact padicNorm.of_int z
/-- 证明 padicNorm p (x * y) ≤ 1。 -/ theorem padicNormLeOne_5 (p : ℕ) [Fact p.Prime] {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x * y) ≤ 1 := by
  rw [padicNorm.mul]
  exact (mul_le_mul hx hy (padicNorm.nonneg y) zero_le_one).trans_eq (one_mul 1)
/-- 证明 (f i a b).den 整除右端。 -/ theorem denDivisibility_9 {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) {i : ι} (hi : i ∈ s)
    (a b : κ) : (f i a b).den ∣ ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den :=
  ((Finset.dvd_prod_of_mem (fun b => (f i a b).den) (Finset.mem_univ b)).trans
    (Finset.dvd_prod_of_mem (fun a => ∏ b, (f i a b).den) (Finset.mem_univ a))).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ a, ∏ b, (f i a b).den) hi)
/-- 证明左端非零。 -/ theorem denNeZero_7 {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) :
    ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _
/-- 用素数定义 submodAux_55。 -/ def submodAux_55 {κ : Type} [Fintype κ] (M : Nat.Primes → Matrix κ κ ℚ) (D : ℕ) : Submodule ℤ (κ → ℤ) :=
  { carrier := {y | ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1}
  , add_mem' := by
      intro y z hy hz
      simp only [Set.mem_ofPred_eq] at hy hz ⊢
      intro q a
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h : (fun c => (((y + z) c : ℤ) : ℚ) / D) = (fun c => (y c : ℚ) / D) + fun c => (z c : ℚ) / D := by
        funext c
        simp [add_div]
      rw [h, mulVec_add, Pi.add_apply]
      exact padicNorm.nonarchimedean.trans (max_le (hy q a) (hz q a))
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      intro q a
      simp [mulVec, dotProduct]
    smul_mem' := by
      intro m y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      intro q a
      have h : (fun c => (((m • y) c : ℤ) : ℚ) / D) = (m : ℚ) • fun c => (y c : ℚ) / D := by
        funext c
        simp [mul_div_assoc]
      rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      exact padicNormLeOne_5 q (padicNorm.of_int m) (hy q a) }
/-- 证明两组条件等价。 -/ theorem submodIffPrimes {κ : Type} [Fintype κ] {M : Nat.Primes → Matrix κ κ ℚ} {D : ℕ} {y : κ → ℤ} :
    y ∈ submodAux_55 M D ↔ ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1 :=
  Iff.rfl
end Arithmetic.V.RationalAbc.ModularFormHeights.ModelSubmodCond
namespace Arithmetic.V.RationalAbc.ModularFormHeights
open Arithmetic.V.RationalAbc.ModularFormHeights.ModelSubmodCond
/-- 证明条件 PrimesMatrixCond_10。 -/ theorem primesPrime : PrimesMatrixCond_10 := by
  intro κ _ _ M hfin hdetAux
  classical
  have hF : ∀ q : Nat.Primes, Fact (q : ℕ).Prime := fun q => ⟨q.2⟩
  have hS : ∀ q, M q ∈ hfin.toFinset := fun q => hfin.mem_toFinset.2 ⟨q, rfl⟩
  obtain ⟨N, hN, inlInr⟩ : ∃ N : ℕ, (∀ q a b, (M q a b).den ∣ N) ∧ N ≠ 0 :=
    ⟨_, fun q a b => denDivisibility_9 _ id (hS q) a b, denNeZero_7 _ id⟩
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℕ, (∀ q a b, ((M q)⁻¹ a b).den ∣ D) ∧ D ≠ 0 :=
    ⟨_, fun q a b => denDivisibility_9 _ (·⁻¹) (hS q) a b, denNeZero_7 _ (·⁻¹)⟩
  obtain ⟨E, hE, hE0⟩ : ∃ E : ℕ, (∀ p q a b, ((M p * (M q)⁻¹) a b).den ∣ E) ∧ E ≠ 0 :=
    ⟨_, fun p q a b => denDivisibility_9 (i := (M p, M q)) (hfin.toFinset ×ˢ hfin.toFinset)
      (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹) (Finset.mem_product.2 ⟨hS p, hS q⟩) a b,
      denNeZero_7 (hfin.toFinset ×ˢ hfin.toFinset) (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹)⟩
  have hAdjoinMembership_3 : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have hNlt : ∀ y : κ → ℤ, ((D * N : ℕ) : ℤ) • y ∈ submodAux_55 M D := by
    intro y
    rw [submodIffPrimes]
    intro q a
    have := hF q
    simp only [mulVec, dotProduct]
    refine padicNorm.sum_le' (fun c _ => ?_) zero_le_one
    have h : M q a c * ((((((D * N : ℕ) : ℤ) • y) c : ℤ) : ℚ) / D) = M q a c * N * y c := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [h]
    exact padicNormLeOne_5 q (padicNormLeOne_8 q (hN q a c)) (padicNorm.of_int _)
  have hrank : finrank ℤ (submodAux_55 M D) = Fintype.card κ := by
    refine le_antisymm ((Submodule.finrank_le _).trans (by simp)) ?_
    let f : (κ → ℤ) →ₗ[ℤ] submodAux_55 M D :=
      LinearMap.codRestrict _ (((D * N : ℕ) : ℤ) • LinearMap.id) fun y => by
        rw [LinearMap.smul_apply, LinearMap.id_apply]
        exact hNlt y
    have hf : Function.Injective f := by
      intro y z h
      funext c
      simpa [f, hD0, inlInr] using congrFun (congrArg Subtype.val h) c
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let b := (finBasisOfFinrankEq ℤ (submodAux_55 M D) hrank).reindex (Fintype.equivFin κ).symm
  let B : Matrix κ κ ℚ := Matrix.of fun c j => ((b j : κ → ℤ) c : ℚ) / D
  have hrepr : ∀ (y : κ → ℤ) (hy : y ∈ submodAux_55 M D),
      B *ᵥ (fun j => (b.repr ⟨y, hy⟩ j : ℚ)) = fun c => (y c : ℚ) / D := by
    intro y hy
    funext c
    have h := congrArg (fun z : submodAux_55 M D => ((z : κ → ℤ) c : ℚ)) (b.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul] at h
    rw [← h]
    simp only [B, mulVec, dotProduct, of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : IsUnit B.det := by
    let C : Matrix κ κ ℚ := Matrix.of fun j m => (b.repr ⟨_, hNlt (Pi.single m 1)⟩ j : ℚ)
    refine isUnit_det_of_right_inverse (B := (N : ℚ)⁻¹ • C) ?_
    ext c m
    have h := congrFun (hrepr _ (hNlt (Pi.single m 1))) c
    simp only [mulVec, dotProduct] at h
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    simp only [C, of_apply]
    rw [h, Matrix.one_apply]
    have hLogBd45 : (N : ℚ) ≠ 0 := by exact_mod_cast inlInr
    split_ifs with hcmImpl
    · subst hcmImpl
      simp
      field_simp
    · simp [hcmImpl]
  refine ⟨B, hB.ne_zero, fun q a a' => ⟨?_, ?_⟩⟩
  · have h := (b a').2
    rw [submodIffPrimes] at h
    simpa [B, Matrix.mul_apply, mulVec, dotProduct] using h q a
  · have := hF q
    obtain ⟨z, hz⟩ : ∃ z : κ → ℤ, ∀ c, (M q)⁻¹ c a' * D = z c :=
      ⟨fun c => (mulEqZ_8 (hD q c a')).choose,
        fun c => (mulEqZ_8 (hD q c a')).choose_spec⟩
    obtain ⟨s, e, hs0, hsq, insertAux_7⟩ : ∃ s e : ℕ, 0 < s ∧ ¬ (q : ℕ) ∣ s ∧ (q : ℕ) ^ e * s = E :=
      ⟨_, _, Nat.ordCompl_pos _ hE0, Nat.not_dvd_ordCompl q.2 hE0, Nat.ordProj_mul_ordCompl_eq_self E q⟩
    have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs0.ne'
    let y : κ → ℤ := fun c => (s : ℤ) * z c
    have hyx : (fun c => (y c : ℚ) / D) = (s : ℚ) • fun c => (M q)⁻¹ c a' := by
      funext c
      simp only [y, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [← hz c]
      field_simp
    have hy : y ∈ submodAux_55 M D := by
      rw [submodIffPrimes]
      intro p a''
      have := hF p
      rw [hyx, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hcol : (M p *ᵥ fun c => (M q)⁻¹ c a') a'' = (M p * (M q)⁻¹) a'' a' := by
        simp [mulVec, dotProduct, Matrix.mul_apply]
      rw [hcol]
      by_cases hpq : p = q
      · subst hpq
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdetAux p)), Matrix.one_apply]
        split_ifs <;> simp [padicNorm.of_nat]
      · have hP : padicNorm p (((q : ℕ) ^ e : ℕ) : ℚ) = 1 := by
          rw [padicNorm.nat_eq_one_iff]
          intro h
          exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (p.2.dvd_of_dvd_pow h)))
        have hq0Aux : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
        have h : (s : ℚ) * (M p * (M q)⁻¹) a'' a' = (M p * (M q)⁻¹) a'' a' * E / (((q : ℕ) ^ e : ℕ) : ℚ) := by
          rw [← insertAux_7]
          push_cast
          field_simp
        rw [h, padicNorm.div, hP, div_one]
        exact padicNormLeOne_8 p (hE p q a'' a')
    have hc := hrepr y hy
    rw [hyx] at hc
    have hinv : (s : ℚ) • (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') = fun j => (b.repr ⟨y, hy⟩ j : ℚ) := by
      rw [← mulVec_smul, ← hc, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
    have hk : (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a = (b.repr ⟨y, hy⟩ a : ℚ) / s := by
      rw [eq_div_iff hs', mul_comm]
      simpa using congrFun hinv a
    have hentry : (B⁻¹ * (M q)⁻¹) a a' = (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a := by
      simp [mulVec, dotProduct, Matrix.mul_apply]
    rw [Matrix.mul_inv_rev, hentry, hk, padicNorm.div, (padicNorm.nat_eq_one_iff s).2 hsq, div_one]
    exact padicNorm.of_int _
end Arithmetic.V.RationalAbc.ModularFormHeights
end
end

/- P.M73884 -/
section
noncomputable section
namespace Arithmetic.V.SpaceAt
open Polynomial DerivationCharZeroTheory
section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)
/-- 规定 O.valuation (D g / g) ≤ 1 等条件。 -/ def ValStrictCond (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)
/-- 要求存在满足条件的有限集 finiteSet_2。 -/ def StrictDer (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ finiteSet_2 : Finset M, (∀ g ∈ finiteSet_2, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finiteSet_2, ValStrictCond O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, ValStrictCond O strict D' g
end Defs
/-- 规定条件 ValStrictCond O strict D x。 -/ def CharZeroValSubringCond_2 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, ValStrictCond O strict D (f.coeff i / f.coeff j)) → ValStrictCond O strict D x
/-- 规定给定的赋值界。 -/ def ValSubringMultisetCond : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)
/-- 要求存在满足所列约束的 a。 -/ def CharZeroIsAlgClosedCond_40 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)
/-- 要求存在满足条件的有限集 finiteSet_2。 -/ def CharZeroIsAlgClosedCond_13 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ finiteSet_2 : Finset M, (∀ g ∈ finiteSet_2, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finiteSet_2, ValStrictCond O strict D g) →
    ValStrictCond O strict D x
/-- 规定 StrictDer 的适用条件。 -/ def CharZeroValSubringCond_38 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, StrictDer O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})
/-- 规定条件 StrictDer O K₀ ⊤。 -/ def CharZeroIsAlgClosedCond_94 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, StrictDer O K₀ ⊤
/-- 汇集 F、z 等数据。 -/ structure FieldPointAbsValStrictData (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : PtA K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  triangle : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType73884 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection73884Aux1Part0 : projectionType73884 @FieldPointAbsValStrictData.field := @FieldPointAbsValStrictData.field
/-- 取值为 σ.w (σ.z.val g)。 -/ def FieldPointAbsValStrictData.size {K : Type} [Field K] (σ : FieldPointAbsValStrictData K) (g : K) : ℝ := σ.w (σ.z.val g)
/-- 规定所列各项条件。 -/ def FieldPointAbsValStrictData.SignVec {K : Type} [Field K] (σ : FieldPointAbsValStrictData K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ
/-- 要求存在满足所列约束的 O。 -/ def UltrafilterValSubringCond : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → FieldPointAbsValStrictData K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)
/-- 规定所列各项商条件。 -/ def ArithCond_45 {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, ArithCond_24 κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0
/-- 用上确界定义 intermediateFieldAux_19。 -/ def intermediateFieldAux_19 {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)
/-- 要求存在满足所列约束的 τ。 -/ def CharZeroValSubringCond_7 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → matrixDet_2 D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ matrixDet_2 D τ ≠ 0 ∧
    (∀ a g, D' a g / g = matrixDet_2 D (Function.update τ a g) / matrixDet_2 D τ) ∧
    ∀ a, ∀ g ∈ Ξ, ValStrictCond O (O.valuation (τ a) ≠ 1) (D' a) g
/-- 要求存在 𝒯 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_49 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → ArithCond_45 κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldAux_19 κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : FieldPointAbsValStrictData K, σ.SignVec G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (matrixDet_2 (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (matrixDet_2 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)
/-- 要求存在 𝒯 等，使所列约束同时成立。 -/ def CharZeroIntermediateFieldCond_38 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → DetEqCond κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, matrixDet_2 D τ ≠ 0 ∧ ∀ a, τ a ∈ intermediateFieldAux_19 κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : FieldPointAbsValStrictData K, σ.SignVec G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (matrixDet_2 D (Function.update τ a u) / matrixDet_2 D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (matrixDet_2 D (Function.update τ a u) / matrixDet_2 D τ) < 1)
/-- 要求存在满足所列约束的 D'。 -/ def CharZeroDerivationCond_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)
/-- 规定条件 CharZeroIsAlgClosedCond_13。 -/ def ArithCond_566 : Prop := CharZeroValSubringCond_2 → ValSubringMultisetCond → CharZeroIsAlgClosedCond_40 → CharZeroIsAlgClosedCond_13
/-- 规定条件 CharZeroValSubringCond_38。 -/ def ArithCond_382 : Prop := CharZeroIntermediateFieldCond_5 → CharZeroValSubringCond_38
/-- 规定条件 CharZeroIsAlgClosedCond_94。 -/ def ArithCond_415 : Prop := CharZeroIsAlgClosedCond_13 → CharZeroValSubringCond_38 → CharZeroIsAlgClosedCond_94
/-- 规定条件 CharZeroIntermediateFieldCond_49。 -/ def ArithCond_449 : Prop :=
  CharZeroIntermediateFieldCond_5 → CharZeroIntermediateFieldCond_3 → CharZeroDerivationCond_2 → UltrafilterValSubringCond → CharZeroValSubringCond_7 → CharZeroIsAlgClosedCond_94 → CharZeroIntermediateFieldCond_49
/-- 规定条件 CharZeroIntermediateFieldCond_38。 -/ def ArithCond_597 : Prop := CharZeroDerivationCond_2 → UltrafilterValSubringCond → CharZeroValSubringCond_7 → CharZeroIsAlgClosedCond_13 → CharZeroIntermediateFieldCond_38
/-- 证明条件 CharZeroIntermediateFieldCond_49。 -/ theorem dualLiftAux_3 (dual : CharZeroIntermediateFieldCond_5) (ext : CharZeroIntermediateFieldCond_3) (simple : CharZeroValSubringCond_2)
    (mat15 : ValSubringMultisetCond) (opTgt : CharZeroIsAlgClosedCond_40) (limit : UltrafilterValSubringCond) (lift : CharZeroDerivationCond_2) (powMemO : CharZeroValSubringCond_7)
    (isAlgAdjoin : ArithCond_566) (step : ArithCond_382) (top : ArithCond_415) (residueNeEval : ArithCond_449)
    (bound : ArithCond_597) : CharZeroIntermediateFieldCond_49 ∧ CharZeroIntermediateFieldCond_38 :=
  ⟨residueNeEval dual ext lift limit powMemO (top (isAlgAdjoin simple mat15 opTgt) (step dual)),
    bound lift limit powMemO (isAlgAdjoin simple mat15 opTgt)⟩
end Arithmetic.V.SpaceAt
end
end

/- P.M84017 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.mvMat
open NumberField Module AbcStatement Filter Matrix Height
/-- 要求存在满足所列约束的 j。 -/ def UltrafilterNumFieldCond_3 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (rationalAux_8 : UltrafilterNumFieldFieldCharData U J fun _ => ℚ) (𝔸 : UltrafilterNumFieldFieldCharData U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : rationalAux_8.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (rationalAux_8.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial rationalAux_8.L, g.Monic ∧ g.eval₂ j x = 0
/-- 汇集 U、J 等数据。 -/ structure PairFramesUltrafilterValuesData (P : Pair) (𝒰 : CharZeroH.Frames P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : UltrafilterNumFieldFieldCharData U J F
  ι : P.K →+* 𝔸.L
  largeAux : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    infinitePlaceMult (fun β => 𝔸.val i (ι (P.matrixDet (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType84017 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection84017Aux1Part0 : projectionType84017 @PairFramesUltrafilterValuesData.field := @PairFramesUltrafilterValuesData.field
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection84017Aux1Part1 : projectionType84017 @PairFramesUltrafilterValuesData.numberField := @PairFramesUltrafilterValuesData.numberField
/-- 规定空性。 -/ def PairFramesCond_4 : Prop := ∀ (P : Pair) (𝒰 : CharZeroH.Frames P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (PairFramesUltrafilterValuesData P 𝒰 d ε)
/-- 汇集 κ、T 等数据。 -/ structure TowerConstsAux (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  isAlgAdjoin : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0
/-- 要求存在满足所列约束的 γ。 -/ def ArithCond_111 {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)
/-- 规定所列各项积条件。 -/ def InfinitePlaceFinitePlaceCond {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, ArithCond_111 ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    ArithCond_111 ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)
/-- 要求存在 Φ 等，使所列约束同时成立。 -/ def CharZeroTowerConstantsCond : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : TowerConstsAux K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      InfinitePlaceFinitePlaceCond N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)
/-- 要求存在 n 等，使所列约束同时成立。 -/ def EtaleCoordinatesCharZeroCond_2 : Prop := ∀ (P : Pair) (𝒰 : CharZeroH.Frames P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : TowerConstsAux K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PtA K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', infinitePlaceMult (fun β => z.val (ι (P.matrixDet (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          infinitePlaceMult (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))
/-- 规定所列各项素数条件。 -/ def ExpPrimesCond {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1
/-- 要求存在 e 使 e.det ≠ 0。 -/ def EtaleCoordinatesPrimesCond : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ExpPrimesCond (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.coeffEq_2 X.D f) a)
/-- 要求存在 q 等，使所列约束同时成立。 -/ def NumFieldFinitePlaceCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|
/-- 规定 w (A + vecMulVec ρ g).det ≤ R。 -/ def AbsValMatrixCond_2 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R
/-- 要求存在满足条件的实数 C。 -/ def NumFieldMatrixCond_12 : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → ExpPrimesCond E Λ f m →
    (∀ β k, InfinitePlaceFinitePlaceCond N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, infinitePlaceMult j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)
/-- 要求存在 X 等，使所列约束同时成立。 -/ def EtaleCoordinatesCharZeroCond : Prop := ∀ (𝒮 : UFZero) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : FldZeroZero 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstsAux X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)
/-- 规定条件 UltrafilterNumFieldCond_3。 -/ def DualCondLiftCondCond_6 : Prop := ContinuousDifferentiableAtCond.NumMap → ContinuousDifferentiableAtCond.DerivationValCond → UltrafilterNumFieldCond_3
/-- 规定条件 CharZeroTowerConstantsCond。 -/ def DualCondLiftCondCond_5 : Prop := SpaceAt.CharZeroIntermediateFieldCond_38 → CharZeroTowerConstantsCond
/-- 规定条件 EtaleCoordinatesCharZeroCond_2。 -/ def DualCondLiftCond_2 : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → ContinuousDifferentiableAtCond.CharZeroIntermediateFieldCond_35 → CharZeroIntermediateFieldCond_11 →
  CharZeroH.NumFieldAbsValCond_2 → EtaleCoordinatesCharZeroCond_2
/-- 规定条件 EtaleCoordinatesPrimesCond。 -/ def LiftCond_43 : Prop :=
  ContinuousDifferentiableAtCond.DerivationValCond → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → ModularFormHeights.EtaleCoordinatesCardCond → CharZeroCond_6 → EtaleCoordinatesPrimesCond
/-- 规定条件 NumFieldMatrixCond_12。 -/ def ArithCond_55 : Prop := NumFieldFinitePlaceCond_4 → AbsValMatrixCond_2 → NumFieldMatrixCond_12
/-- 规定条件 EtaleCoordinatesCharZeroCond。 -/ def DualCondLiftCond : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → FieldRangeSubfieldCond → EtaleCoordinatesCharZeroCond
/-- 规定条件 PairFramesCond_4。 -/ def ArithCond_551 : Prop := UltrafilterNumFieldCond → ContinuousDifferentiableAtCond.DerivationValCond → ContinuousDifferentiableAtCond.UltrafilterNumFieldCond_2 → UltrafilterNumFieldCond_3 → EtaleCoordinatesCharZeroCond →
  EtaleCoordinatesCharZeroCond_2 → CharZeroTowerConstantsCond → EtaleCoordinatesPrimesCond → NumFieldMatrixCond_12 → PairFramesCond_4
/-- 规定 PairNumFieldCond_2 的适用条件。 -/ def TowerCondTowerCond : Prop := UltrafilterNumFieldCond → ContinuousDifferentiableAtCond.DerivationValCond → CharZeroH.CharZeroIntermediateFieldCond_13 → CharZeroH.NumFieldLogHeightCond_5 →
  CharZeroH.NumFieldInfinitePlaceCond_2 → PairFramesCond_4 → ∀ d, PairNumFieldCond_2 {d} fun C L => L + C
/-- 由 valuationCondIff 推出 PairCond_3。 -/ theorem framesAmbient (dual : DualCond_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (contraction : CharZeroIntermediateFieldCond_11)
    (valuationCondIff : UniformCond_4) (ambientImpl : UltrafilterNumFieldCond) (fderivEq_2 : FieldRangeSubfieldCond) (free : CharZeroCond_6)
    (rootA : ContinuousDifferentiableAtCond.NumMap) (values : ContinuousDifferentiableAtCond.DerivationValCond) (points : ContinuousDifferentiableAtCond.UltrafilterNumFieldCond_2)
    (constants : ContinuousDifferentiableAtCond.CharZeroIntermediateFieldCond_35) (adjoin : ModularFormHeights.EtaleCoordinatesCardCond) (bound : SpaceAt.CharZeroIntermediateFieldCond_38)
    (compare : CharZeroH.NumFieldAbsValCond_2) (mvPolyDistinct : CharZeroH.CharZeroIntermediateFieldCond_13) (coordinate : CharZeroH.NumFieldLogHeightCond_5)
    (le : CharZeroH.NumFieldInfinitePlaceCond_2) (maximalEqLog : NumFieldFinitePlaceCond_4) (rankOne : AbsValMatrixCond_2) (isAlgAdjoin : DualCondLiftCondCond_6)
    (expansion : DualCondLiftCondCond_5) (expansionAux_2 : DualCondLiftCond_2) (pole : LiftCond_43) (sum : ArithCond_55)
    (tower : DualCondLiftCond) (contradiction : ArithCond_551) (frames : TowerCondTowerCond) : PairCond_3 :=
  valuationCondIff (frames ambientImpl values mvPolyDistinct coordinate le
    (contradiction ambientImpl values points (isAlgAdjoin rootA values) (tower dual ext fderivEq_2)
      (expansionAux_2 dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum maximalEqLog rankOne)))
end Arithmetic.V.RationalAbc.mvMat
end
end

/- P.M79550 -/
section
noncomputable section
namespace Arithmetic.V.SpaceAt
open KaehlerDifferential
/-- 证明条件 CharZeroDerivationCond_2。 -/ theorem formallyEtaleAlgClosure : CharZeroDerivationCond_2 := by
  intro K _ _ D
  have : Algebra.FormallyEtale K (AlgebraicClosure K) :=
    Algebra.FormallyEtale.of_isSeparable K (AlgebraicClosure K)
  let f : Ω[K⁄ℚ] →ₗ[K] AlgebraicClosure K :=
    (Algebra.linearMap K (AlgebraicClosure K)).comp D.liftKaehlerDifferential
  let g : Ω[AlgebraicClosure K⁄ℚ] →ₗ[AlgebraicClosure K] AlgebraicClosure K :=
    (f.liftBaseChange (AlgebraicClosure K)).comp
      (tensorKaehlerEquivOfFormallyEtale ℚ K (AlgebraicClosure K)).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D ℚ (AlgebraicClosure K)), fun x => ?_⟩
  change g (KaehlerDifferential.D ℚ (AlgebraicClosure K) (algebraMap K _ x)) = _
  simp only [g, f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Algebra.linearMap_apply, Derivation.liftKaehlerDifferential_comp_D]
end Arithmetic.V.SpaceAt
end
end

/- P.M94072 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
open NumberField
/-- 给出 v.asIdeal 的等价表达式。 -/ private lemma asIdealEqIdeal_2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : 𝓞 ℚ)} := by
  ext x
  rw [Ideal.mem_span_singleton,
    ← Ideal.apply_mem_of_equiv_iff (I := v.asIdeal) (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Rat.HeightOneSpectrum.span_natGenerator, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast]
/-- 给出 Ideal.absNorm v.asIdeal 的等价表达式。 -/ private lemma idealEqHeightOneSpectrum (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  rw [asIdealEqIdeal_2, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
/-- 给出 w 的计算公式。 -/ private lemma heightOneSpectrumEq_2 (w : FinitePlace ℚ) :
    w (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℚ) =
      ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : ℝ)⁻¹ := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal
  have hNeA : ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : 𝓞 ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 hp.ne_zero
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hNeA (asIdealEqIdeal_2 _),
    WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp [idealEqHeightOneSpectrum, WithZero.toAdd_unzero_eq_log]
/-- 证明 w (q : ℚ) = 1。 -/ private lemma oneEq_143 (w : FinitePlace ℚ) {q : ℕ} (hq : q.Prime)
    (hNeA : q ≠ Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) : w (q : ℚ) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_eq_one_iff_notMem,
    asIdealEqIdeal_2, Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h
  rw [map_natCast, map_natCast, Int.natCast_dvd_natCast] at h'
  exact hNeA ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator _) hq).1 h').symm
/-- 给出 w (n : ℚ) 的等价表达式。 -/ private lemma padicNormEq_3 (w : FinitePlace ℚ) (n : ℕ) :
    w (n : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) n : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    have hq' : q.Prime := hq
    by_cases h : q = Rat.HeightOneSpectrum.natGenerator w.maximalIdeal
    · rw [h, heightOneSpectrumEq_2, padicNorm.padicNorm_p_of_prime]
      push_cast
      rfl
    · have := Fact.mk hq'
      rw [oneEq_143 w hq' h, padicNorm.padicNorm_of_prime_of_ne (Ne.symm h)]
      simp
  | mul a b ha hb => simp only [Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ha, hb]
/-- 给出 w x 的等价表达式。 -/ private lemma withZeroMulIntEq (w : FinitePlace ℚ) (x : ℚ) :
    w x = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) x : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  have hint (m : ℤ) : w (m : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) m : ℝ) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa only [Int.cast_natCast] using padicNormEq_3 w n
    · simpa only [Int.cast_neg, Int.cast_natCast, map_neg_eq_map, padicNorm.neg] using padicNormEq_3 w n
  rw [← Rat.num_div_den x, map_div₀, padicNorm.div, Rat.cast_div, hint, padicNormEq_3]
/-- 逐项验证 FinitePlacePrimesCond 所需的条件。 -/ theorem finitePlaceEquivHeightOneSpectrum : FinitePlacePrimesCond :=
  ⟨FinitePlace.equivHeightOneSpectrum.trans Rat.HeightOneSpectrum.primesEquiv,
    fun w => ⟨idealEqHeightOneSpectrum w.maximalIdeal, fun x => withZeroMulIntEq w x⟩⟩
end Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
end
end

/- P.M11438 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL
open IsWeightedHomogLogHeightTheory AbcStatement NumberField Height MvPolynomial Module
/-- 汇集 σ、ν 等数据。 -/ structure EquationSystem : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [leadAux_10 : Fintype σ]
  [leadAux_12 : DecidableEq σ]
  [leadAux_11 : Fintype ν]
  [leadAux_15 : DecidableEq ν]
  [leadAux_13 : Fintype B]
  [leadAux_14 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType11438 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection11438Aux1Part0 : projectionType11438 @EquationSystem.leadAux_10 := @EquationSystem.leadAux_10
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection11438Aux1Part1 : projectionType11438 @EquationSystem.leadAux_12 := @EquationSystem.leadAux_12
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection11438Aux1Part2 : projectionType11438 @EquationSystem.leadAux_11 := @EquationSystem.leadAux_11
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection11438Aux1Part3 : projectionType11438 @EquationSystem.leadAux_15 := @EquationSystem.leadAux_15
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection11438Aux1Part4 : projectionType11438 @EquationSystem.leadAux_13 := @EquationSystem.leadAux_13
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection11438Aux1Part5 : projectionType11438 @EquationSystem.leadAux_14 := @EquationSystem.leadAux_14
namespace EquationSystem
variable (S : EquationSystem)
/-- 规定所列各项多项式取值条件。 -/ def OrderHypotheses {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0
/-- 用行列式定义 inlAux_3。 -/ def inlAux_3 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det
/-- 用有限和定义 rhs。 -/ def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, logHeightAux S.β x (S.β (.inl s)) + ε * ∑ b, logHeightAux S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 要求存在 H 使 H ≠ 0。 -/ def Exceptional {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ MatDer (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0
/-- 规定所列情形至少成立一种。 -/ def NumRk5 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.Exceptional e x ∨ logHeight (S.inlAux_3 v) ≤ S.rhs ε C x
/-- 给出 S.β (.inl (lead (S.β (.inl s)))) 的等价表达式。 -/ def InlLeadCond_2 (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)
/-- 规定所列各项条件。 -/ def InlLeadCond {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1
/-- 规定所列情形至少成立一种。 -/ def NumFieldOrderReductionCond_2 (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.InlLeadCond lead x → S.Exceptional e x ∨ logHeight (S.inlAux_3 v) ≤ S.rhs ε C x
/-- 取值为 {s : S.σ // lead (S.β (.inl s)) ≠ s}。 -/ abbrev LeadInlCarrier (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}
/-- 由 B 构造 Frame。 -/ abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)
/-- 用商定义 inlAux_8。 -/ def inlAux_8 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.LeadInlCarrier lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)
/-- 用矩阵定义 matrixLead。 -/ def matrixLead {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.LeadInlCarrier lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.inlAux_8 lead x k t).det
/-- 汇集 P、X 等数据。 -/ structure BinGauss (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  leadEqSubmatrix : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  inlEqValueNonpos_2 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.LeadInlCarrier lead
  dual : ∀ j s, P.evalEqPoly j (X (.inl s)) = if (free j).1 = s then 1 else 0
/-- 由 X 构造 gen。 -/ def BinGauss.gen {S : EquationSystem} {lead : S.B → S.σ} (M : S.BinGauss lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩
/-- 要求存在 k 等，使所列约束同时成立。 -/ def ModelLeadCond (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.BinGauss lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ MatDer (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v → S.InlLeadCond lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : PtA (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l
end EquationSystem
open EquationSystem
/-- 规定条件 valAuxL。 -/ def SystemValCond : Prop :=
  (∀ S : EquationSystem, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.NumRk5 ε e C) → valAuxL
/-- 要求存在 e 等，使所列约束同时成立。 -/ def SystemLeadCond_2 : Prop := ∀ (S : EquationSystem) (ε : ℝ), 0 < ε →
  (∀ lead, S.InlLeadCond_2 lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.NumFieldOrderReductionCond_2 lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.NumRk5 ε e C
/-- 规定 x l = 0。 -/ def SystemOrderReductionHypotheses : Prop := ∀ (S : EquationSystem) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.OrderHypotheses x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0
/-- 要求存在 k 等，使所列约束同时成立。 -/ def ModelIsAdmissibleCond : Prop := ∀ (S : EquationSystem) (lead : S.B → S.σ), S.InlLeadCond_2 lead →
  ∃ (k : ℕ) (M : Fin k → S.BinGauss lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v → S.InlLeadCond lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l
/-- 要求存在 e 等，使所列约束同时成立。 -/ def SystemLeadCond_3 : Prop := ∀ (S : EquationSystem) (lead : S.B → S.σ), S.InlLeadCond_2 lead → ∀ (M : S.BinGauss lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ MatDer (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : PtA M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)
/-- 规定条件 S.ModelLeadCond lead。 -/ def SystemLeadCond_13 : Prop := ModelIsAdmissibleCond → SystemLeadCond_3 → ∀ (S : EquationSystem) (lead : S.B → S.σ), S.InlLeadCond_2 lead → S.ModelLeadCond lead
/-- 要求存在满足条件的实数 c。 -/ def SystemLeadCond_11 : Prop := ∀ (S : EquationSystem) (lead : S.B → S.σ), S.InlLeadCond_2 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.InlLeadCond lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixLead lead x v (a w) ≠ 0 ∧ ∀ t, S.inlAux_8 lead x (a w) t ≠ 0) ∧
      (∀ w, S.matrixLead lead x v (b w) ≠ 0 ∧ ∀ t, S.inlAux_8 lead x (b w) t ≠ 0) ∧
      logHeight (S.inlAux_3 v) ≤ infinitePlaceMult (S.matrixLead lead x v) (S.inlAux_8 lead x) a b +
        ∑ s, logHeightAux S.β x (S.β (.inl s)) + c * finrank ℚ F
/-- 要求存在满足条件的有限集 G。 -/ def SystemLeadCond_16 : Prop := ∀ (S : EquationSystem) (lead : S.B → S.σ) (M : S.BinGauss lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : PtA M.P.K F), S.OrderHypotheses x v → S.InlLeadCond lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.matrixLead lead x v (a w) ≠ 0 ∧ ∀ t, S.inlAux_8 lead x (a w) t ≠ 0) →
        (∀ w, S.matrixLead lead x v (b w) ≠ 0 ∧ ∀ t, S.inlAux_8 lead x (b w) t ≠ 0) →
        infinitePlaceMult (S.matrixLead lead x v) (S.inlAux_8 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)
/-- 规定条件 SystemLeadCond_16。 -/ def UnivCond_6 : Prop := PairNumFieldCond_2 Set.univ (fun C L => C * (1 + L)) → SystemLeadCond_16
/-- 规定 logHeight y ≤ ∑ b, logHeightAux β x b。 -/ def NumFieldLogHeightCond_11 : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, logHeightAux β x b
/-- 要求存在 e 等，使所列约束同时成立。 -/ def SystemLeadCond_7 : Prop := (∀ (S : EquationSystem) (lead : S.B → S.σ), S.InlLeadCond_2 lead → S.ModelLeadCond lead) → SystemLeadCond_11 →
  SystemLeadCond_16 → NumFieldLogHeightCond_11 → SystemOrderReductionHypotheses →
    ∀ (S : EquationSystem) (lead : S.B → S.σ), S.InlLeadCond_2 lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.NumFieldOrderReductionCond_2 lead ε e C
/-- 由 explicitConstantsForm 推出 valAuxL。 -/ theorem valuationAux_8 (maxAux_9 : ArithCond_64) (dual : DualCond_2) (contraction : CharZeroIntermediateFieldCond_11) (gate : UnivDualCondCond_2)
    (algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond) (explicitConstantsForm : SystemValCond) (normal : SystemLeadCond_2) (euler : SystemOrderReductionHypotheses)
    (components : ModelIsAdmissibleCond) (exit : SystemLeadCond_3) (covering : SystemLeadCond_13) (maximalEqLog : SystemLeadCond_11)
    (frames : UnivCond_6) (rootA : NumFieldLogHeightCond_11) (bound : SystemLeadCond_7) : valAuxL :=
  explicitConstantsForm fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) maximalEqLog (frames (algebraicIndependentGtIdeal dual contraction _ (gate maxAux_9))) rootA euler
      S lead hl ε hε
end Arithmetic.V.valAuxL
end
end

end
