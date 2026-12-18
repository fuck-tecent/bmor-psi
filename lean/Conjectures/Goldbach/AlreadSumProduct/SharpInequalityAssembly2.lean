import Conjectures.Goldbach.AlreadSumProduct.SizeArithmetic
import Conjectures.Goldbach.AlreadSumProduct.GrowthSteps
import Conjectures.Goldbach.AlreadSumProduct.EtaleCharts3
import Conjectures.Goldbach.AlreadSumProduct.UniformEffectiveAlgebra
import Conjectures.Goldbach.AlreadSumProduct.UniformEffectiveAlgebra2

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

/-! 合并消元与增长估计，得到显式高度界。按导子个数下降，估计导数矩阵的行空间。统一估计方程解与生成元的高度。 -/

/- P.M92373 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求存在 renameAux_8 使 renameAux_8.CardAbs (G g)。 -/ def NumFieldCardCond_18 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.CardAbs g → 𝓛.RelativeAt x V A → (MvPolyAevalCond_2 g h fun i => x (.inl (𝓛.e i))) →
    ∃ (renameAux_8 : IsAlgClosedCharZeroCond_2 σ r) (A' : _), renameAux_8.CardAbs (G g) ∧ renameAux_8.RelativeAt x V A' ∧ renameAux_8.s < 𝓛.s ∧ renameAux_8.height ≤ 𝓛.height + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → renameAux_8.ρ i = rename .inr f
/-- 限制 ∑ l, logHeight₁ (x l) 的上界。 -/ def NumFieldCardCond_24 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.CardAbs g → 𝓛.RelativeAt x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.height
/-- 规定有界非零多项式关系的存在性。 -/ def NumFieldMvPolyCond_115 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ BddDegA g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → Tangent ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  FinitePlaceInfinitePlaceCond x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → Exceptional (2 ^ G^[3 * K + 3] g) (x ∘ .inl)
/-- 规定 FinitePlaceInfinitePlaceCond 的适用条件。 -/ def NumFieldInfinitePlaceCond_34 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, matrixDet_3 x v (a w) ≠ 0) →
  (∀ w, matrixDet_3 x v (b w) ≠ 0) →
    FinitePlaceInfinitePlaceCond x' (Matrix.of v') (infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b - card σ ^ 2)
/-- 要求存在满足所列约束的 ρ'。 -/ def NumFieldMvPolyCond_61 : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, BddDegA g (ρ i)) → Tangent ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ BddDegA (2 * g) (ρ' i)) ∧ Tangent ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l
/-- 以 tower 3 (10 ^ 15 * (g + 1) ^ 5) 作为左端的上界。 -/ def SizeDepthCond_2 : Prop := ∀ g : ℕ, let Z := ((arithmeticAux (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ tower 3 (10 ^ 15 * (g + 1) ^ 5)
/-- 规定条件 NumFieldCardCond_18 a G'。 -/ def CutOutInWeightLangCond : Prop := PrimeCharPCond.CutWt → ∀ a G G', MatIsSymmCases a G G' → NumFieldCardCond_18 a G'
/-- 规定条件 NumFieldCardCond_24 a G'。 -/ def LangRelativeFormCond : Prop := ∀ a G G', MatIsSymmCases a G G' → Lang.NumFieldPolyCond G → CharZeroMvPolyCond_4 a G → NumFieldCardCond_24 a G'
/-- 规定条件 NumFieldMvPolyCond_115 a G。 -/ def VariantsCond : Prop := ∀ a G, MonotoneCond a G → (NumFieldCardCond_3 a G fun g => 2 ^ G g) → NumFieldCardCond a G → NumFieldCardCond_18 a G →
  NumFieldCardCond_24 a G → NumFieldMvPolyCond_115 a G
/-- 规定条件 NumFieldInfinitePlaceCond_34。 -/ def TowerCondCond : Prop := RationalAbc.ContinuousDifferentiableAtCond.FinitePlacePrimesCond → RationalAbc.mvMat.AbsValMatrixCond_2 → NumFieldInfinitePlaceCond_34
/-- 规定条件 TowerCond_6。 -/ def TowerCondCond_2 : Prop := MonotoneCondCond → CharZeroH.NumFieldInfinitePlaceCond_2 → IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond → IntermediateFieldSubmodMatrixData MvPolyCardCond_9 → NumFieldInfinitePlaceCond_34 → NumFieldMvPolyCond_61 →
  SizeDepthCond_2 → (∀ a, NumFieldMvPolyCond_115 a (arithmeticAux a)^[9 ^ 9]) → TowerCond_6
/-- 规定条件 TowerCond_8。 -/ def TowerCondCond_5 : Prop := TowerCond_6 → TowerCond_8
end Arithmetic.V.SubIffFam
end
end

/- P.M58381 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.PrimeCharPCond
open MvPolynomial AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Fintype (card)
/-- 规定在放宽增长界后成立的估计。 -/ def MatrixRelativeInequalityAtCond : Prop := IntermediateFieldSubmodMatrixData MvPolyCardCond_9
/-- 要求存在 𝓛 等，使所列约束同时成立。 -/ def MvPolyBddDegreeCond_10 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, BddDegA g (ρ i)) → (∀ l, x l ≠ 0) → Tangent ρ x v →
    ∃ (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.CardAbs g ∧ 𝓛.RelativeAt x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.height = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)
/-- 要求存在 B 等，使所列约束同时成立。 -/ def ArithVariantsCond_31 : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)
/-- 规定所列各项高度条件。 -/ def PrimeSubmodCond_4 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), MonotoneCond a G → (NumFieldCardCond_3 a G fun g => 2 ^ G g) → NumFieldCardCond a G →
  NumFieldCardCond_18 a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.CardAbs g → 𝓛.RelativeAt x V A → ∑ i, logHeight₁ (x i) = H → FinitePlaceInfinitePlaceCond x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.height ≤ H →
    Exceptional (2 ^ G g) (x ∘ .inl) ∨ ∃ (renameAux_8 : IsAlgClosedCharZeroCond_2 σ r) (A' : Matrix (Fin renameAux_8.s) (σ ⊕ Fin r) ℚ),
      renameAux_8.CardAbs (G^[3] g) ∧ renameAux_8.RelativeAt x V A' ∧ renameAux_8.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → renameAux_8.ρ i = rename .inr f) ∧
      renameAux_8.height ≤ 𝓛.height + G^[3] g * max (2 ^ G g * 𝓛.height) (H / ((Q : ℝ) + 1))
/-- 规定条件 VariantsCond。 -/ def VariantsCondCond : Prop := MvPolyBddDegreeCond_10 → ArithVariantsCond_31 → PrimeSubmodCond_4 → VariantsCond
end Arithmetic.Variants.TowerComparisons.PrimeCharPCond
end
end

/- P.M26822 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.PrimeCharPCond
open MvPolynomial Arithmetic.V.EffectiveForm
namespace MatrixRelativeInequalityAtCond
/-- 证明 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g。 -/ theorem powBoundAux_1648 {a : ℕ} {G G' : ℕ → ℕ} (hS : Arithmetic.V.SubIffFam.MatIsSymmCases a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have hcastAux : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold Arithmetic.V.SubIffFam.arithmeticAux
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have hidAux : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le hcastAux n
  have frameAux_17 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (hidAux 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have hfaAux : (g + 2) ^ 4 ≤ Arithmetic.V.SubIffFam.arithmeticAux a g := by
    unfold Arithmetic.V.SubIffFam.arithmeticAux
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (hfaAux.trans ((hS.1.2 g).trans (frameAux_17.trans (hS.2 g))))
end MatrixRelativeInequalityAtCond
open MatrixRelativeInequalityAtCond LiftCardCondCond_3 in
/-- 证明条件 MatrixRelativeInequalityAtCond。 -/ theorem hcardAeval_2 : MatrixRelativeInequalityAtCond := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (matrixDependent ρ).det ≠ 0 := by rw [aevalEqMatrix_2]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := powBoundAux_1648 hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have hCardEqBy_2 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, boundedDegree hCardEqBy_2 (boundedDegreeCard_17 hρ s l),
    boundedDegree hCardEqBy_2 (boundedDegreeCard_18 hρ), hD, aevalEq_290 hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((aevalEq_290 hT' s l).trans (aevalEq_290 hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, boundedDegreeMvPoly_3 _, boundedDegreeMvPoly_2 _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, matrixDet_3]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, boundedDegree ?_ (boundedDegreeCard _ fun s t => boundedDegreeCard_17 hρ s (I t)),
    boundedDegree ?_ (boundedDegreeMembership_3 Finset.univ _ fun t _ => boundedDegree_3 (boundedDegreeCard_18 hρ) (boundedDegreeMvPoly (I t))),
    ?_, aevalEq_345 hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)
end Arithmetic.Variants.TowerComparisons.PrimeCharPCond
end
end

/- P.M28860 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open AbcStatement NumberField Height MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.MatrixLinearIndependentCondition
open Fintype (card)
/-- 规定所列情形至少成立一种。 -/ def PairMvPolyCond_8 (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 →
    (∀ i, BddDegA g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, Specialises P.x y →
      Exceptional (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.heightOneSpectrumVal y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g
/-- 规定 PairMvPolyCond_8 的适用条件。 -/ def TowerAlgIndependentCond : Prop :=
  PairMvPolyCond_8 (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)
/-- 规定所列情形至少成立一种。 -/ def MvPolyIsHomogCond_81 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → BddDegA g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        BddDegA (tower 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (tower 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)
variable (E : ℕ → ℕ)
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_61 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, BddDegA (2 ^ 2 ^ g) (ρ i)) → (∀ k, BddDegA g (p k) ∧ BddDegA g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, matrixDet_3 u v' (a w) ≠ 0) → (∀ w, matrixDet_3 u v' (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g
/-- 规定所列情形至少成立一种。 -/ def MvPolyIsHomogCond_25 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  BddDegA g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ BddDegA (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g
/-- 规定 f ∈ z.A。 -/ def QuotOfSizeCond (e : ℕ) (P : Pair) {F : Type} [Field F] (z : PtA P.K F) : Prop :=
  ∀ f, QuotOfSize e P.x f → f ∈ z.A
variable (a : ℕ) (G : ℕ → ℕ)
/-- 规定所列各项条件。 -/ def PairSpecialisesCond_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → AlgIndependentAlgOfSize g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
    ∃ z : PtA P.K F, QuotOfSizeCond g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b
/-- 规定符合约束的对象存在。 -/ def PairMvPolyCond_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), AlgIndependentAlgOfSize g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, BddDegA ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (ArithEffectiveFormCond P T → (∀ u j, QuotOfSize g P.x u → QuotOfSize (G g) P.x (P.evalEqPoly j u)) ∧
    ∀ u, (∀ i, QuotOfSize g P.x (u i)) → QuotOfSize (G g) P.x (P.matrixDet u))
/-- 要求存在 n 等，使所列约束同时成立。 -/ def PairQuotOfSizeCond_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f), f ≠ 0 → AlgIndependentAlgOfSize g P T → ArithEffectiveFormCond P T → DenBddDegreeCond g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, QuotOfSize (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDet (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), QuotOfSizeCond (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (valuationSubringAux_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
        NumFieldFinitePlaceValData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a)))
          (fun a i => z.val (u a i)) (AevalDegCond P fun b => z.val (P.x b)) valuationSubringAux_10 finitePlace_19
/-- 规定所列情形至少成立一种。 -/ def PairCardCond_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgIndependentAlgOfSize g P T → ArithEffectiveFormCond P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∀ z : PtA P.K ℚ, QuotOfSizeCond (G g) P z →
    (Exceptional (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g
/-- 规定 MvPolyCardCond_61 的适用条件。 -/ def MonotoneCond_6 : Prop := ∀ E, MvPolyCardCond_45 E → MvPolyCardCond_61 fun g => E ((g + 1) ^ 3) + 1
/-- 规定 MvPolyIsHomogCond_25 的适用条件。 -/ def MonotoneMonotoneCondCond : Prop := ∀ E G, Monotone G → SystemLeadCond_4 G → MvPolyCardCond_61 E →
  MvPolyIsHomogCond_25 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
/-- 规定 MvPolyCardCond_20 的适用条件。 -/ def MonotoneCondCond_9 : Prop := PolynomialElimination.InfiniteMvPolyCond → MvPolyCardCond_20 fun g => 2 ^ (10 * (g + 2) ^ 3)
/-- 规定条件 MvPolyIsHomogCond_81。 -/ def MonotoneCondCond_14 : Prop := MonotoneCondCond → IntermediateFieldSubmodMatrixData SystemLeadCond_4 → MonotoneCond_6 → MonotoneMonotoneCondCond →
  (MvPolyCardCond_20 fun g => 2 ^ (10 * (g + 2) ^ 3)) → TowerCond_6 → MvPolyIsHomogCond_81
/-- 规定条件 PairSpecialisesCond_2 a G'。 -/ def ArithCond_160 : Prop := ∀ a G G', MatIsSymmCases a G G' → PairMvPolyCond_3 G → CharZeroMvPolyCond_4 a G → PairSpecialisesCond_2 a G'
/-- 规定条件 PairQuotOfSizeCond_3 G'。 -/ def MonotoneCondCond_8 : Prop := ∀ a G G', MatIsSymmCases a G G' → PairMvPolyCond_3 G → PairQuotOfSizeCond_3 G'
/-- 规定 PairCardCond_3 的适用条件。 -/ def MonotoneCondTowerCond : Prop := ∀ E a G G', MatIsSymmCases a G G' → PairMvPolyCond_3 G → MvPolyCardCond_61 E →
  PairCardCond_3 (fun g => E (2 * (g + 1) ^ 4)) G'
/-- 规定 PairMvPolyCond_8 的适用条件。 -/ def MonotoneCondTowerCond_2 : Prop := MonotoneCondCond → NumFieldFinitePlaceCond_3 → PairNumFieldCond → IntermediateFieldSubmodMatrixData PairMvPolyCond_3 → IntermediateFieldSubmodMatrixData MvPolyCardCond_10 →
  LangCond_4 → ArithCond_160 → MonotoneCondCond_8 → MonotoneCondTowerCond → MonotoneCond_6 → TowerCond_6 →
  PairMvPolyCond_8 (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) ArithEffectiveFormCond
/-- 规定条件 PairMvPolyCond_8 E q。 -/ def DualCondCond_13 : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → ∀ E q, PairMvPolyCond_8 E ArithEffectiveFormCond → PairMvPolyCond_8 E q
end Arithmetic.V.SubIffFam
end
end

/- P.M68842 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond.LiftCond_12
open Fintype (card)
namespace MvPolyCardCond_10
/-- 证明 b ≤ G b。 -/ theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
/-- 归纳得 b ≤ G^[n] b。 -/ theorem bLePow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (addBound_9 hG _)
/-- 证明 g * (g + g) ≤ arithmeticAux a g。 -/ theorem addBound_252 (a g : ℕ) : g * (g + g) ≤ arithmeticAux a g := by
  unfold arithmeticAux
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
/-- 证明 g * (g + g) ≤ G' g。 -/ theorem mulBoundAux_105 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h9Aux : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (bLePow h.1 8 g)
  exact (addBound_252 a g).trans ((h.1.2 g).trans (h9Aux.trans (h.2 g)))
end MvPolyCardCond_10
open MvPolyCardCond_10 in
/-- 证明条件 ArithVariantsCond_6。 -/ theorem aevalHspan : ArithVariantsCond_6 := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA aevalElim_16
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hdetAux, hspanA⟩ := CardAbs.MatrixMvPolyCond_2.matrixNeSubmod M
  have he := injectiveAux_16 M hdetAux
  obtain ⟨l₀, hl₀⟩ := rangeNotMem M hdetAux aevalElim_16
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    extendSingle e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have hmapAux : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = extendSingle e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [extendSingleEq]
    congr 1
    · funext k
      simp only [Function.comp_apply, hmapAux]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hmapAux]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mulBoundAux_105 hS g)
  have hdetP : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, BddDegA g (N i j)) →
      BddDegA (G' g) N.det := fun N hN =>
    MvPolyBddDegreeCond.boundedDegree (by simpa using hsize) (MvPolyBddDegreeCond.boundedDegreeCard N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hNeA : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, extendSingle, Pi.add_apply, he.extend_apply, Pi.single_apply, hNeA, ↓reduceIte, add_zero]
      refine hdetP _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, extendSingle, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact MvPolyBddDegreeCond.boundedDegree_5 (hdetP _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact MvPolyBddDegreeCond.boundedDegreeMvPoly_3 _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [extendSingle, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact hdetAux
  · have h := extendSingleEqZero M he l₀ hspanA m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M40937 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm
/-- 汇集 bGt、height 等数据。 -/ structure BGtHeightRootFramesData : Prop where
  bGt : MonotoneCondCond
  height : IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond
  root : IntermediateFieldSubmodMatrixData Lang.NumFieldPolyCond
  kernel : IntermediateFieldSubmodMatrixData MvPolyCardCond_10
  inverse : IntermediateFieldSubmodMatrixData PolyMvPolyCond_3
  parameters : LangCond_4
  factor : LangCond_5
  generator : ArithCond_10
  model : ArithCond_21
/-- 汇集 linear、relation 等数据。 -/ structure LinearRelationZerosFramesData : Prop where
  linear : PolynomialElimination.InfiniteIsDomainCond
  relation : PolynomialElimination.PrimeCharPCond_16
  zeros : PolynomialElimination.LiftCondHeightTransferCond
  rank : PolynomialElimination.LiftCondHeightTransferCond_2
  small : PolynomialElimination.LiftCond_19
  transfer : PolynomialElimination.HeightTransferCond
  degree : DenCond_3
  witness : DenCond_2
  explicitConstantsForm : HeightTransferCond_50
  traces : NumFieldCardCond_21
  fderivEq_2 : HeightTransferCond_2
  fields : HeightTransferCond_4
/-- 汇集 tangent、next 等数据。 -/ structure IntegerSimpleRootIffGateData : Prop where
  tangent : IntermediateFieldSubmodMatrixData MvPolyCardCond_9
  next : CutOutInWeightLangCond
  framesAux_3 : LangRelativeFormCond
  liftCond_34 : VariantsCond
  mvP4 : TowerCondCond
  smLeSum : NumFieldMvPolyCond_61
  addLtCard : SizeDepthCond_2
  frames : TowerCondCond_2
  algMapIff : TowerCondCond_5
variable (s : BGtHeightRootFramesData) (a : ℕ)
include s
/-- 证明条件 P (exLogCard a (j + 1))。 -/ theorem bGtSuccPos {P : (ℕ → ℕ) → Prop} (h : IntermediateFieldSubmodMatrixData P) (j : ℕ) : P (exLogCard a (j + 1)) :=
  h a _ _ (bGtPowLePowRight s.bGt j.succ_pos)
/-- 证明条件 CharZeroMvPolyCond_4。 -/ theorem parametersBGt (j : ℕ) : CharZeroMvPolyCond_4 a (exLogCard a (j + 2)) :=
  s.parameters a _ _ (bGtPowLePowRight (i := 1) s.bGt (by omega)) (bGtSuccPos s a s.kernel 0)
/-- 证明条件 IsHomogGenCond_2 a (exLogCard a 3)。 -/ theorem generatorBGt : IsHomogGenCond_2 a (exLogCard a 3) :=
  s.generator a _ _ (bGtPowLePowRight (i := 2) s.bGt) (bGtSuccPos s a s.height 1) (parametersBGt s a 0)
    (s.factor a _ _ (bGtPowLePowRight (i := 1) s.bGt) (bGtSuccPos s a s.root 0) (bGtSuccPos s a s.height 0))
/-- 证明条件 ChainValid。 -/ theorem arithmeticAux_32 (lift : EffectiveLogDerivatives.TopologicalSpaceENNRealCond.CharZeroPointCond) (free : MvPolyPolyRootClsData.CharZeroIntermediateFieldCond_8)
    (covers : MvPolyPolyRootClsData.MvPolyPolyCond) : ChainValid (exLogCard a 4) (NumFieldMvPolyCond_7 a) := fun _ h =>
  s.model lift free covers a _ _ (stepEqTop_2 s.bGt h) (bGtSuccPos s a s.height 2) (parametersBGt s a 1)
    (generatorBGt s a) (bGtSuccPos s a s.inverse 2)
/-- 证明条件 NumFieldCardCond_3。 -/ theorem powGt_62 (t : LinearRelationZerosFramesData) (lift : EffectiveLogDerivatives.TopologicalSpaceENNRealCond.CharZeroPointCond) (minpoly : CardAbs.MvPolyAlgIndependent_2)
    (place : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_14) (mulEq_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) :
    NumFieldCardCond_3 a (exLogCard a 9) fun g => 2 ^ exLogCard a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have explicitConstantsForm := t.explicitConstantsForm a _ _ (bGtPowLePowRight (i := 0) (j := 4) s.bGt)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (bGtPowLePowRight (i := 4) s.bGt)
    (t.fderivEq_2 lift a _ _ (bGtPowLePowRight (i := 3) s.bGt) (bGtSuccPos s a s.height 2) (parametersBGt s a 1)
      (generatorBGt s a) (bGtSuccPos s a s.inverse 2))
    (t.witness place mulEq_31 ext a _ _ (bGtPowLePowRight (i := 1) s.bGt)
      (t.degree t.linear minpoly a _ _ (bGtPowLePowRight (i := 0) s.bGt))) explicitConstantsForm.1 explicitConstantsForm.2
/-- 证明 TowerCond_6 ∧ TowerCond_8。 -/ theorem framesBGt (u : IntegerSimpleRootIffGateData) (cut : PrimeCharPCond.CutWt) (idealNeZero : RationalAbc.ContinuousDifferentiableAtCond.FinitePlacePrimesCond)
    (rankOne : RationalAbc.mvMat.AbsValMatrixCond_2) (le : CharZeroH.NumFieldInfinitePlaceCond_2) (gate : ∀ a, NumFieldCardCond a (exLogCard a 9))
    (normal : ∀ a, NumFieldCardCond_3 a (exLogCard a 9) fun g => 2 ^ exLogCard a 9 g) : TowerCond_6 ∧ TowerCond_8 :=
  have frames := u.frames s.bGt le s.height u.tangent (u.mvP4 idealNeZero rankOne) u.smLeSum u.addLtCard fun a =>
    u.liftCond_34 a (exLogCard a 9) (bGtPowLePowRight (j := 10) s.bGt).1 (normal a) (gate a)
      (u.next cut a _ _ (bGtPowLePowRight (i := 0) s.bGt))
      (u.framesAux_3 a _ _ (bGtPowLePowRight (i := 2) s.bGt) (bGtSuccPos s a s.root 1) (parametersBGt s a 0))
  ⟨frames, u.algMapIff frames⟩
end Arithmetic.V.SubIffFam
end

/- P.M76214 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial
namespace CharZeroDenCond
variable {κ : Type} [Field κ]
/-- 估计 (b + g) ^ (n + 1) 的上界。 -/ private theorem powBoundAux_1170 (b g n : ℕ) : (b + g) ^ (n + 1) ≤ b ^ (n + 1) + (n + 1) * g * (b + g) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ (n + 1) ≤ (b + g) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_add_right b g) _
    calc (b + g) ^ (n + 1 + 1) = (b + g) * (b + g) ^ (n + 1) := by ring
      _ ≤ (b + g) * (b ^ (n + 1) + (n + 1) * g * (b + g) ^ n) := Nat.mul_le_mul_left _ ih
      _ = b ^ (n + 1 + 1) + g * b ^ (n + 1) + (n + 1) * g * (b + g) ^ (n + 1) := by ring
      _ ≤ b ^ (n + 1 + 1) + g * (b + g) ^ (n + 1) + (n + 1) * g * (b + g) ^ (n + 1) := by gcongr
      _ = b ^ (n + 1 + 1) + (n + 1 + 1) * g * (b + g) ^ (n + 1) := by ring
/-- 用和定义 mvPIdeal3。 -/ private def mvPIdeal3 (σ : Type) [Fintype σ] (M : ℕ) : {n : σ →₀ ℕ | ∀ i, n i ≤ M} ≃ (σ → Fin (M + 1)) where
  toFun n i := ⟨n.1 i, Nat.lt_succ_of_le (n.2 i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ), fun i => by simpa using Fin.is_le (f i)⟩
  left_inv n := by ext; simp
  right_inv f := by ext; simp
/-- 给出 FiniteDimensional 的实例。 -/ private instance (σ : Type) [Fintype σ] (M : ℕ) : FiniteDimensional κ (restrictDegree σ κ M) :=
  have : Finite {n : σ →₀ ℕ | ∀ i, n i ≤ M} := Finite.of_equiv _ (mvPIdeal3 σ M).symm
  Module.Finite.of_basis (basisRestrictSupport κ _)
/-- 化简左端为 (M + 1) ^ Fintype.card σ。 -/ private theorem finrankEqCard_9 (σ : Type) [Fintype σ] (M : ℕ) :
    Module.finrank κ (restrictDegree σ κ M) = (M + 1) ^ Fintype.card σ := by
  rw [restrictDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport κ _), Nat.card_congr (mvPIdeal3 σ M),
    Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (M + 1)), Fintype.card_fin, Nat.card_eq_fintype_card]
/-- 证明 p ∈ restrictDegree σ κ M。 -/ private theorem pMemRestrictDegree_2 {σ : Type} {p : MvPolynomial σ κ} {M : ℕ} (hp : p.totalDegree ≤ M) :
    p ∈ restrictDegree σ κ M :=
  (mem_restrictDegree _ _ _).2 fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree p i).trans hp)
/-- 以 (s + 1) * g * (M + 1) ^ s 作为维数的上界。 -/ private theorem finrankLePow_5 {K : Type} [Field K] [Algebra κ K] {s g M : ℕ} (t : Option (Fin s) → K)
    {W : MvPolynomial (Option (Fin s)) κ} (hW : W ≠ 0) (hTotalDegreeLeG : W.totalDegree ≤ g) (hWt : aeval t W = 0)
    (hGLeM : g ≤ M) :
    Module.finrank κ (LinearMap.range ((aeval t).toLinearMap.domRestrict (restrictDegree _ κ M))) ≤
      (s + 1) * g * (M + 1) ^ s := by
  set ev := (aeval t).toLinearMap.domRestrict (restrictDegree (Option (Fin s)) κ M)
  have hmem : ∀ p : restrictDegree (Option (Fin s)) κ (M - g), W * (p : MvPolynomial _ κ) ∈ restrictDegree _ κ M := by
    intro p
    rw [mem_restrictDegree]
    intro m hm i
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul W _ hm)
    have h1 := (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree W i).trans hTotalDegreeLeG)
    have h2 := (mem_restrictDegree _ _ _).1 p.2 b hb i
    simp only [Finsupp.add_apply]
    omega
  let restrictDegreeLinearMap : restrictDegree (Option (Fin s)) κ (M - g) →ₗ[κ] LinearMap.ker ev :=
    { toFun := fun p => ⟨⟨W * p, hmem p⟩, by simp [ev, hWt]⟩
      map_add' := fun p q => by ext; simp [mul_add]
      map_smul' := fun c p => by ext; simp }
  have hinj : Function.Injective restrictDegreeLinearMap := fun p q hpq => by
    have := congrArg (fun x : LinearMap.ker ev => (x.1.1 : MvPolynomial (Option (Fin s)) κ)) hpq
    exact Subtype.ext (mul_left_cancel₀ hW this)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := LinearMap.finrank_range_add_finrank_ker ev
  rw [finrankEqCard_9] at h1 h2
  simp only [Fintype.card_option, Fintype.card_fin] at h1 h2
  have h3 := powBoundAux_1170 (M - g + 1) g s
  rw [show M - g + 1 + g = M + 1 by omega] at h3
  linarith
/-- 选取 P 使 P ≠ 0。 -/ private theorem monicEqZero {K : Type} [Field K] [Algebra κ K] {s g h : ℕ} {E : Type} [Fintype E]
    (t : Option (Fin s) → K) {W den : MvPolynomial (Option (Fin s)) κ} (e : E → K)
    (N : E → MvPolynomial (Option (Fin s)) κ) (hW : W ≠ 0) (hTotalDegreeLeG : W.totalDegree ≤ g) (hWt : aeval t W = 0)
    (hden : aeval t den ≠ 0) (hh : 0 < h) (hDenLeH : den.totalDegree ≤ h)
    (hN : ∀ i, (N i).totalDegree ≤ h ∧ aeval t den * e i = aeval t (N i)) (hE : s + 1 ≤ Fintype.card E) :
    ∃ P : MvPolynomial E κ, P ≠ 0 ∧
      P ∈ restrictDegree E κ ((s + 1) * g * (Fintype.card E * h + 1) ^ s) ∧ aeval e P = 0 := by
  have hg : 0 < g := by
    by_contra h0
    have h00Aux : W.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h00Aux
    rw [h00Aux, aeval_C] at hWt
    exact hW (by rw [h00Aux, (map_eq_zero_iff _ (algebraMap κ K).injective).1 hWt, C_0])
  set k := Fintype.card E
  set D := (s + 1) * g * (k * h + 1) ^ s with den12
  set d := aeval t den
  have hD : g ≤ D := by
    have : 1 ≤ (s + 1) * (k * h + 1) ^ s := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc g = 1 * g := (one_mul g).symm
      _ ≤ (s + 1) * (k * h + 1) ^ s * g := Nat.mul_le_mul_right _ this
      _ = D := by rw [den12]; ring
  have hk : 1 ≤ k := by omega
  have hGLeM : g ≤ k * D * h := le_trans hD (by
    calc D = 1 * D * 1 := by ring
      _ ≤ k * D * h := Nat.mul_le_mul (Nat.mul_le_mul hk le_rfl) hh)
  set V := LinearMap.range ((aeval t).toLinearMap.domRestrict (restrictDegree (Option (Fin s)) κ (k * D * h)))
  have hV : ∀ m : E →₀ ℕ, (∀ i, m i ≤ D) → d ^ (k * D) * aeval e (monomial m (1 : κ)) ∈ V := by
    intro m hm
    have hsum : ∑ i, m i ≤ k * D := by
      calc ∑ i, m i ≤ ∑ _i : E, D := Finset.sum_le_sum fun i _ => hm i
        _ = k * D := by simp [k]
    refine ⟨⟨den ^ (k * D - ∑ i, m i) * ∏ i, N i ^ m i, pMemRestrictDegree_2 ?_⟩, ?_⟩
    · calc (den ^ (k * D - ∑ i, m i) * ∏ i, N i ^ m i).totalDegree
            ≤ (k * D - ∑ i, m i) * h + ∑ i, m i * h := by
              refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans ?_) ?_)
              · exact Nat.mul_le_mul_left _ hDenLeH
              · refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hN i).1)
        _ = k * D * h := by rw [← Finset.sum_mul, ← add_mul, Nat.sub_add_cancel hsum]
    · simp only [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, map_mul, map_pow, map_prod, aeval_monomial,
        map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [← (hN _).2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hsum, d]
  let Φ : restrictDegree E κ D →ₗ[κ] V := LinearMap.codRestrict V
    ((LinearMap.mulLeft κ (d ^ (k * D))) ∘ₗ (aeval e).toLinearMap ∘ₗ (restrictDegree E κ D).subtype) (fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply]
      rw [(p : MvPolynomial E κ).as_sum, map_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [show monomial m ((p : MvPolynomial E κ).coeff m) = (p : MvPolynomial E κ).coeff m • monomial m (1 : κ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
      exact Submodule.smul_mem _ _ (hV m ((mem_restrictDegree _ _ _).1 p.2 m hm)))
  have hlt : Module.finrank κ V < Module.finrank κ (restrictDegree E κ D) := by
    rw [finrankEqCard_9]
    have hM : k * D * h + 1 ≤ D * (k * h + 1) := by nlinarith
    calc Module.finrank κ V ≤ (s + 1) * g * (k * D * h + 1) ^ s := finrankLePow_5 t hW hTotalDegreeLeG hWt hGLeM
      _ ≤ (s + 1) * g * (D * (k * h + 1)) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = (s + 1) * g * (k * h + 1) ^ s * D ^ s := by rw [mul_pow]; ring
      _ = D ^ (s + 1) := by rw [← den12, pow_succ']
      _ < (D + 1) ^ (s + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _)
      _ ≤ (D + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos _) hE
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  have hΦ : d ^ (k * D) * aeval e (p : MvPolynomial E κ) = 0 := by
    exact congrArg Subtype.val (LinearMap.mem_ker.1 hp)
  refine ⟨p, fun h0 => hp0 (Subtype.ext h0), p.2, ?_⟩
  exact (mul_eq_zero.1 hΦ).resolve_left (pow_ne_zero _ hden)
/-- 选取 L 使 L.totalDegree ≤ 1。 -/ private theorem coverEq {K ι : Type} [Field K] [Algebra κ K] {s g : ℕ} (t : Option (Fin s) → K)
    (den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ) (f : Option ι → K)
    (hnum : ∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) {x : K}
    (hx : x ∈ Submodule.span κ (Set.range (f ∘ some))) :
    ∃ L : MvPolynomial ι κ, L.totalDegree ≤ 1 ∧ aeval (R := κ) (f ∘ Option.some) L = x ∧
      ∃ N : MvPolynomial (Option (Fin s)) κ, N.totalDegree ≤ g ∧ aeval t den * x = aeval t N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, (totalDegree_X _).le, by simp, num (some i), (hnum _).1, (hnum _).2⟩
  | zero => exact ⟨0, by simp, by simp, 0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L, hL, hOneLeLog, N, hN, isIntegralAux_183⟩ := hx
    obtain ⟨L', hL', hMulEq_27, N', hN', indepAux_45⟩ := hy
    exact ⟨L + L', (totalDegree_add _ _).trans (max_le hL hL'), by simp [hOneLeLog, hMulEq_27], N + N',
      (totalDegree_add _ _).trans (max_le hN hN'), by simp [mul_add, isIntegralAux_183, indepAux_45]⟩
  | smul c x _ hx =>
    obtain ⟨L, hL, hOneLeLog, N, hN, isIntegralAux_183⟩ := hx
    exact ⟨c • L, (totalDegree_smul_le _ _).trans hL, by simp [hOneLeLog], c • N, (totalDegree_smul_le _ _).trans hN,
      by rw [map_smul, ← isIntegralAux_183, mul_smul_comm]⟩
/-- 估计 (eval₂ C v p).totalDegree 的上界。 -/ private theorem evalLeNatDegree_3 {σ τ : Type} (v : σ → MvPolynomial τ κ) (hvAux : ∀ i, (v i).totalDegree ≤ 1)
    (p : MvPolynomial σ κ) : (eval₂ C v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, eval₂_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [eval₂_monomial, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have h2 := le_totalDegree hm
  rw [Finsupp.sum] at h2
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) h2)
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hvAux i)).trans (mul_one _).le)
/-- 证明 p.totalDegree ≤ Fintype.card σ * D。 -/ private theorem totalDegreeLeCard_4 {σ : Type} [Fintype σ] {p : MvPolynomial σ κ} {D : ℕ}
    (hp : p ∈ restrictDegree σ κ D) : p.totalDegree ≤ Fintype.card σ * D := by
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, m i ≤ ∑ _i : σ, D := Finset.sum_le_sum fun i _ => (mem_restrictDegree _ _ _).1 hp m hm i
    _ = Fintype.card σ * D := by simp
/-- 证明整性。 -/ private theorem isIntegralAux_26 {K : Type} [Field K] [Algebra κ K] {S T : Subalgebra κ K} (hST : S ≤ T) {x : K}
    (hx : IsIntegral S x) : IsIntegral T x :=
  IsIntegral.map_of_comp_eq (Subalgebra.inclusion hST).toRingHom (RingHom.id K) (RingHom.ext fun _ => rfl) hx
/-- 以 G' g 作为左端的上界。 -/ private theorem sqrtLeExp {a s g : ℕ} {G G' : ℕ → ℕ} (hstepA : MatIsSymmCases a G G') (hs : s ≤ a) :
    (s + 1) * ((s + 1) * g * ((s + 1) * (g + 1) + 1) ^ s) ≤ G' g := by
  obtain ⟨⟨-, hcastAux⟩, h9Aux⟩ := hstepA
  have h1 : s + 1 ≤ a + g + 2 := by omega
  have h2 : g ≤ a + g + 2 := by omega
  have h3 : (s + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by nlinarith
  have hG : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega : x ≤ a + x + 2) (Nat.le_self_pow (by positivity) _)) (hcastAux x)
  have hitAux : ∀ m y, y ≤ G^[m] y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hG _)
  calc (s + 1) * ((s + 1) * g * ((s + 1) * (g + 1) + 1) ^ s)
      ≤ (a + g + 2) * ((a + g + 2) * (a + g + 2) * ((a + g + 2) ^ 2) ^ s) := by gcongr
    _ = (a + g + 2) ^ (2 * s + 3) := by rw [← pow_mul]; ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ ≤ G g := hcastAux g
    _ ≤ G^[8] (G g) := hitAux 8 (G g)
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := h9Aux g
end CharZeroDenCond
open CharZeroDenCond in
/-- 证明条件 DenCond_3。 -/ theorem hstepDen : DenCond_3 := by
  intro hlinAux hminAux a G G' hstepA g s κ K ι _ _ _ _ _ t W den num f hs hW hTotalDegreeLeG hWt torsionPoints hden hnum ht hint
  classical
  set A := Algebra.adjoin κ (Set.range (f ∘ some))
  let z : ι → A := fun i => ⟨f (some i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hz : Algebra.adjoin κ (Set.range z) = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    rfl
  obtain ⟨n, ψ, hψ, hSubmodEq_58, hRestrictDegree⟩ := hlinAux κ A ι z hz
  set commutesRingHom : Fin n → K := A.val ∘ ψ
  have hAlgIndependentEqMap : AlgebraicIndependent κ commutesRingHom := hψ.map' Subtype.val_injective
  have hMvPolyEq_139 : ∀ i, ∃ L : MvPolynomial ι κ, L.totalDegree ≤ 1 ∧ aeval (R := κ) (f ∘ Option.some) L = commutesRingHom i ∧
      ∃ N : MvPolynomial (Option (Fin s)) κ, N.totalDegree ≤ g ∧ aeval t den * commutesRingHom i = aeval t N := by
    intro i
    refine coverEq t den num f hnum ?_
    have := Submodule.mem_map_of_mem (f := A.val.toLinearMap) (hSubmodEq_58 i)
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  choose restrictDegreeAux_2 restrictDegreeAux_4 using hMvPolyEq_139
  set R := Algebra.adjoin κ (Set.range commutesRingHom)
  have hRA : R ≤ A := Algebra.adjoin_le (Set.range_subset_iff.2 fun i => (ψ i).2)
  have hToREq : (Algebra.adjoin κ (Set.range ψ)).map A.val = R := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
  have hyR : IsIntegral R (f none) := by
    let _ : Algebra R A := (Subalgebra.inclusion hRA).toRingHom.toAlgebra
    have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsIntegral R A := ⟨fun x => by
      let φ : Algebra.adjoin κ (Set.range ψ) →+* R := ((Subalgebra.equivOfEq _ _ hToREq).toAlgHom.comp
        (Subalgebra.equivMapOfInjective _ A.val Subtype.val_injective).toAlgHom).toRingHom
      exact IsIntegral.map_of_comp_eq φ (RingHom.id A) (RingHom.ext fun _ => rfl) (hRestrictDegree.isIntegral x)⟩
    exact isIntegral_trans _ hint
  let FlipH := AlgebraicIndependent.matroid κ K
  have hI : FlipH.Indep (Set.range commutesRingHom) := AlgebraicIndependent.matroid_indep_iff.2 hAlgIndependentEqMap.to_subtype_range
  obtain ⟨J, hJA, hAlgebraMapEqBy_7⟩ := hI.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range (t ∘ some)))
    (by simp [FlipH])
  have hJX : J ⊆ Set.range commutesRingHom ∪ Set.range (t ∘ some) := hJA.subset
  have hFiniteRangeEq_2 : J.Finite := ((Set.finite_range _).union (Set.finite_range _)).subset hJX
  let _ := hFiniteRangeEq_2.fintype
  have hAlgIndependentEq : AlgebraicIndependent κ ((↑) : J → K) := AlgebraicIndependent.matroid_indep_iff.1 hJA.indep
  have hsJImpl : s ≤ Fintype.card J := by
    have h1 := (AlgebraicIndependent.matroid_indep_iff.2 ht.to_subtype_range).encard_le_eRk_of_subset
      (M := FlipH) (X := Set.range commutesRingHom ∪ Set.range (t ∘ some)) Set.subset_union_right
    rw [← hJA.encard_eq_eRk, ht.injective.encard_range, Set.encard_eq_coe_toFinset_card, Set.toFinset_card,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hRangeMvPoly : ∀ x ∈ Set.range commutesRingHom ∪ Set.range (t ∘ some), ∃ N : MvPolynomial (Option (Fin s)) κ,
      N.totalDegree ≤ g + 1 ∧ aeval t den * x = aeval t N := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨-, -, N, hN, isIntegralAux_183⟩ := restrictDegreeAux_4 i
      exact ⟨N, hN.trans (Nat.le_succ g), isIntegralAux_183⟩
    · refine ⟨X (some i) * den, (totalDegree_mul _ _).trans ?_, by simp [mul_comm]⟩
      rw [totalDegree_X]
      omega
  choose restrictDegreeAux_3 hNLeJ using fun x : J => hRangeMvPoly x (hJX x.2)
  have hJs : Fintype.card J ≤ s := by
    by_contra hlt
    obtain ⟨P, hP0, -, hP⟩ := monicEqZero t ((↑) : J → K) restrictDegreeAux_3 hW hTotalDegreeLeG hWt hden (Nat.succ_pos g)
      (torsionPoints.trans (Nat.le_succ g)) hNLeJ (by convert Nat.succ_le_of_lt (not_le.1 hlt) using 1)
    exact hP0 (hAlgIndependentEq.eq_zero_of_aeval_eq_zero P hP)
  have hJn : Nat.card J = s := by rw [← Fintype.card_eq_nat_card]; omega
  have hcard : Fintype.card (Option J) = s + 1 := by rw [Fintype.card_option, Fintype.card_eq_nat_card, hJn]
  obtain ⟨P, hP0, hPdeg, hP⟩ := monicEqZero (E := Option J) t (fun o => o.elim (f none) (↑))
    (fun o => o.elim (num none) restrictDegreeAux_3) hW hTotalDegreeLeG hWt hden (Nat.succ_pos g) (torsionPoints.trans (Nat.le_succ g))
    (fun o => by
      cases o with
      | none => exact ⟨(hnum none).1.trans (Nat.le_succ g), (hnum none).2⟩
      | some x => exact hNLeJ x) (by omega)
  rw [hcard] at hPdeg
  have hHPdegEq_2 := totalDegreeLeCard_4 hPdeg
  rw [hcard] at hHPdegEq_2
  have hbound := sqrtLeExp (g := g) hstepA hs
  have hyJImpl : IsIntegral (Algebra.adjoin κ (Set.range ((↑) : J → K))) (f none) :=
    isIntegralAux_26 (Algebra.adjoin_mono (by rw [Subtype.range_coe]; exact hAlgebraMapEqBy_7)) hyR
  obtain ⟨submodAux_24, hSubmod_40, hSubmod_41, hSubmod_38, hPolyGtMap⟩ := hminAux κ K J (↑) (f none) _ P hAlgIndependentEq hyJImpl hP0 hHPdegEq_2 hP
  set SubmodInrInlCond : Set K := J \ Set.range commutesRingHom
  let S := Algebra.adjoin R {f none}
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by simpa using hyR)
  have hT : AlgebraicIndependent S ((↑) : SubmodInrInlCond → K) := by
    have hinj : Function.Injective
        (fun o : SubmodInrInlCond ⊕ Fin n => (o.elim (fun x => ⟨x.1, Set.sdiff_subset x.2⟩) (fun i => ⟨commutesRingHom i, hAlgebraMapEqBy_7 ⟨i, rfl⟩⟩) : J)) := by
      intro o o' h
      rcases o with x | i <;> rcases o' with y | j
      · have h' : (x : K) = y := congrArg (fun u : J => (u : K)) h
        exact congrArg Sum.inl (Subtype.ext h')
      · have h' : (x : K) = commutesRingHom j := congrArg (fun u : J => (u : K)) h
        exact absurd ⟨j, h'.symm⟩ ((Set.mem_sdiff _).1 x.2).2
      · have h' : commutesRingHom i = y := congrArg (fun u : J => (u : K)) h
        exact absurd ⟨i, h'⟩ ((Set.mem_sdiff _).1 y.2).2
      · have h' : commutesRingHom i = commutesRingHom j := congrArg (fun u : J => (u : K)) h
        exact congrArg Sum.inr (hAlgIndependentEqMap.injective h')
    have hsum : AlgebraicIndependent κ (Sum.elim ((↑) : SubmodInrInlCond → K) commutesRingHom) := by
      convert hAlgIndependentEq.comp _ hinj using 1
      funext o
      cases o <;> rfl
    exact (AlgebraicIndependent.sumElim_iff.1 hsum).2.extendScalars_of_isIntegral S
  have hmemS : ∀ x ∈ Set.range commutesRingHom, x ∈ S := fun x hx =>
    Subalgebra.algebraMap_mem S (⟨x, Algebra.subset_adjoin hx⟩ : R)
  let v : J → MvPolynomial SubmodInrInlCond S := fun x =>
    if hx : (x : K) ∈ Set.range commutesRingHom then C ⟨x, hmemS x hx⟩ else X ⟨x, Set.mem_sdiff_of_mem x.2 hx⟩
  let φ : MvPolynomial J κ →+* MvPolynomial SubmodInrInlCond S :=
    eval₂Hom ((C : S →+* MvPolynomial SubmodInrInlCond S).comp ((algebraMap R S).comp (algebraMap κ R))) v
  have key1Impl : (aeval ((↑) : SubmodInrInlCond → K) : MvPolynomial SubmodInrInlCond S →ₐ[S] K).toRingHom.comp φ =
      (aeval ((↑) : J → K)).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun x => ?_)
    · simp [φ]
    · simp only [φ, v, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      split_ifs with hx
      · rw [aeval_C]; rfl
      · rw [aeval_X]
  set y0A : S := ⟨f none, Algebra.self_mem_adjoin_singleton R _⟩
  have hAevalGtElim : submodAux_24.eval₂ φ (C y0A) = 0 := by
    refine hT.eq_zero_of_aeval_eq_zero _ ?_
    have := Polynomial.hom_eval₂ submodAux_24 φ (aeval ((↑) : SubmodInrInlCond → K) : MvPolynomial SubmodInrInlCond S →ₐ[S] K).toRingHom (C y0A)
    have hC : (aeval ((↑) : SubmodInrInlCond → K) : MvPolynomial SubmodInrInlCond S →ₐ[S] K).toRingHom (C y0A) = f none := aeval_C _ _
    rw [key1Impl, hC] at this
    exact this.trans hPolyGtMap
  let ρ : MvPolynomial SubmodInrInlCond S →+* K := (algebraMap S K).comp constantCoeff
  have h0 : submodAux_24.eval₂ (ρ.comp φ) (f none) = 0 := by
    have := Polynomial.hom_eval₂ submodAux_24 φ ρ (C y0A)
    rw [hAevalGtElim, map_zero] at this
    convert this.symm using 2
    simp [ρ, y0A]
  let ℓ : J → MvPolynomial ι κ := fun x => if hx : (x : K) ∈ Set.range commutesRingHom then restrictDegreeAux_2 hx.choose else 0
  have hℓ : ∀ x, (ℓ x).totalDegree ≤ 1 := fun x => by
    simp only [ℓ]
    split_ifs with hx
    · exact (restrictDegreeAux_4 _).1
    · simp
  have key2Impl : (aeval (f ∘ some)).toRingHom.comp (eval₂Hom C ℓ) = ρ.comp φ := by
    refine ringHom_ext (fun r => ?_) (fun x => ?_)
    · simp [ρ, φ]
    · simp only [ℓ, ρ, φ, v, RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      split_ifs with hx
      · rw [(restrictDegreeAux_4 _).2.1, hx.choose_spec, constantCoeff_C]; rfl
      · rw [map_zero, constantCoeff_X, map_zero]
  refine ⟨submodAux_24.map (eval₂Hom C ℓ), hSubmod_40.map _, Polynomial.natDegree_map_le.trans (hSubmod_41.trans hbound),
    fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (evalLeNatDegree_3 ℓ hℓ _).trans ((hSubmod_38 k).trans hbound)
  · rw [Polynomial.eval₂_map, key2Impl]
    exact h0
end Arithmetic.V.SubIffFam
end
end

/- P.M33243 -/
section
namespace Arithmetic.One
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.submoduleMatrix.NumberFieldSide
/-- 汇集 aEqEmpty、matrixAux_75 等数据。 -/ structure MatrixSectionsModelGateData : Prop where
  aEqEmpty : AbsValMatrixCond
  matrixAux_75 : MatrixLeadCond_2
  choice : ArithRelativeFormCond_5
  sections : EtaleCoordinatesCond_6
  model : ArithRelativeFormCond
  gate : ArithRelativeFormCond_7
/-- 证明条件 ChainValid。 -/ theorem gateBGt (s : MatrixSectionsModelGateData) (span : UniformlyEncardCond.PrimeCharPCond_2) (bounded : MvPolyBddDegreeCond) (bGt : MonotoneCondCond)
    (aux : PrimeCharPCond_24) (gateAux : PrimeCharPCond_9) (tensor : PrimeCharPCond_7) {a : ℕ}
    (point : NumFieldMvPolyCond_7 a (exLogCard a 6)) (formula : ModelIsAdmissibleCond_2 a (exLogCard a 7)) : ChainValid (exLogCard a 8) (NumFieldCardCond a) :=
  fun _ h => s.gate bGt (s.choice s.aEqEmpty s.matrixAux_75) (s.sections span s.matrixAux_75 aux gateAux tensor) a _ _
    (stepEqTop_2 bGt h) (s.model bounded bGt a _ _ (stepEqTop_2 bGt fun _ => le_rfl) point) formula
/-- 汇集 integer、smLeSum 等数据。 -/ structure IntegerSimpleRootIffGateData : Prop where
  integer : SubmodMatrixCoreCond
  smLeSum : ArithRelativeFormCond_3
  simple : EqnDerivativeCond
  rootIff : PolyPowerSeriesCond
  relation : PolyMvPolyCond_13
  height : NumFieldMvPolyCond_43
  mono : NumFieldMatrixCond_3
  iooNeHasDerivAt : ArithRelativeFormCond_6
  matrixCard : NumFieldMatrixCond_6
  step : LiftCond
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond
  bound : AbcStatementTowerCond_4
/-- 逐一检验参数所需的条件。 -/ theorem computableCurves (s : IntegerSimpleRootIffGateData) (bGt : MonotoneCondCond) (gate : ∀ a, NumFieldCardCond a (exLogCard a 8)) (symbols : SymbolBound)
    (hD : ArithSubmodMatrixCond_2 PrimeCharPCond.arithmeticSubmodMatrix_3) (hZImpl : NumFieldFinrankCond_28 arithmeticSubmodMatrix_4) (hM : ArithSubmodMatrixCond_4) :
    (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)) ∧ AbcStatement.SharpInequalityAtTowerCond :=
  have main := s.algebraicIndependentGtIdeal hD hZImpl hM (s.step s.simple (s.iooNeHasDerivAt s.rootIff s.relation) s.matrixCard s.height s.mono symbols
    (s.smLeSum bGt s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩
end Arithmetic.One
end

/- P.M48804 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds
/-- 证明 exLogCard a i b ≤ exLogCard a j b。 -/ theorem facBd2 (bGt : MonotoneCondCond) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : exLogCard a i b ≤ exLogCard a j b :=
  ((bGt a).2.2 _ (bGt a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl
/-- 证明条件 NumFieldCardCond a (exLogCard a i)。 -/ theorem oneGateBGt (s : One.MatrixSectionsModelGateData) (span : UniformlyEncardCond.PrimeCharPCond_2) (bounded : MvPolyBddDegreeCond) (bGt : MonotoneCondCond)
    (aux : PrimeCharPCond_24) (gateAux : PrimeCharPCond_9) (tensor : PrimeCharPCond_7)
    (point : ∀ a, ChainValid (exLogCard a 4) (NumFieldMvPolyCond_7 a)) (formula : ∀ a, ChainValid (exLogCard a 7) (ModelIsAdmissibleCond_2 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : NumFieldCardCond a (exLogCard a i) :=
  One.gateBGt s span bounded bGt aux gateAux tensor (point a _ (facBd2 bGt a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (facBd2 bGt a hi)
/-- 汇集 maximalEqLog、maxAux_9 等数据。 -/ structure MaxQuotMonotoneCondGradientData : Prop where
  maximalEqLog : IntermediateFieldSubmodMatrixData SystemLeadCond_4
  maxAux_9 : IntermediateFieldSubmodMatrixData PairMvPolyCond_3
  quot : MonotoneCond_6
  gradient : MonotoneMonotoneCondCond
  fmA : MonotoneCondCond_9
  hypersurfaceImpl : MonotoneCondCond_14
  point : ArithCond_160
  normLeEval : MonotoneCondCond_8
  field : MonotoneCondTowerCond
  dual : MonotoneCondTowerCond_2
  impArithGt : DualCondCond_13
/-- 证明条件 TowerAlgIndependentCond。 -/ theorem logHeightLeAdd_2 (s : BGtHeightRootFramesData) (t : MaxQuotMonotoneCondGradientData) (zeros : PolynomialElimination.InfiniteMvPolyCond) (dual : DualCond_2)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (sum : MatrixLinearIndependentCondition.NumFieldFinitePlaceCond_3) (count : MatrixLinearIndependentCondition.PairNumFieldCond)
    (frames : TowerCond_6) : TowerAlgIndependentCond ∧ MvPolyIsHomogCond_81 :=
  ⟨t.impArithGt dual ext _ _ (t.dual s.bGt sum count t.maxAux_9 s.kernel s.parameters t.point t.normLeEval t.field t.quot frames),
    t.hypersurfaceImpl s.bGt t.maximalEqLog t.quot t.gradient (t.fmA zeros) frames⟩
end Arithmetic.V.SubIffFam
end

/- P.M38317 -/
section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
/-- 由 hliftHcover 推出 Arithmetic.V.SubIffFam.ArithCond_21。 -/ theorem arithmeticAux_32 : Arithmetic.V.SubIffFam.ArithCond_21 :=
  Arithmetic.V.SubIffFam.hliftHcover hliftHcomp coeAevalEqEval coverInverse
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end

/- P.M11716 -/
section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open Arithmetic.V.SubIffFam
/-- 逐项验证 BGtHeightRootFramesData 所需的条件。 -/ theorem bGtHeight (bGt : MonotoneCondCond) : BGtHeightRootFramesData where
  bGt := bGt
  height := addBoundIdLeIterateOfIdLe
  root := langCond_3
  kernel := aevalHspan
  inverse := hstepNatDegree
  parameters := hcardBddDegree
  factor := langCond_2
  generator := hstepHquot fractionRingMvPoly_2 charZeroCharZeroOfInjectiveAlgebra_4 aevalElim_4
  model := Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.arithmeticAux_32
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end

/- P.M18844 -/
section
namespace Arithmetic.Variants.TowerComparisons.L2Pt
open Arithmetic.One Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.NumberFieldSide
/-- 证明条件 IntegerSimpleRootIffGateData。 -/ theorem integerSimple : Arithmetic.One.IntegerSimpleRootIffGateData where
  integer := expSymConstantZero
  smLeSum := hgateTotalDegree
  simple := leAddRightLeSelfPow
  rootIff := hyPowerSeries
  relation := charpolyMatrix
  height := inlInrHeight
  mono := leTransMulLeMulOfNonnegLeft
  iooNeHasDerivAt := inlInr_28
  matrixCard := totalDegreeCard
  step := subAux_40
  algebraicIndependentGtIdeal := dualContractionCoordinateCompare
  bound := finrankBoundPowLePowRight
/-- 逐一检验参数所需的条件。 -/ theorem abcStatementSharpInequalityAt_2 (bGt : MonotoneCondCond) (gate : ∀ a, NumFieldCardCond a (exLogCard a 8)) (symbols : SymbolBound)
    (algebraicIndependentGtIdeal : ArithSubmodMatrixCond_2 PrimeCharPCond.arithmeticSubmodMatrix_3) (zero : NumFieldFinrankCond_28 arithmeticSubmodMatrix_4) :
    (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)) ∧ AbcStatement.SharpInequalityAtTowerCond :=
  computableCurves integerSimple bGt gate symbols algebraicIndependentGtIdeal zero monoAux_8
end Arithmetic.Variants.TowerComparisons.L2Pt
end

/- P.M12944 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 汇集 H、ch 等数据。 -/ structure ValSubringNeZeroUnitGermData {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (n : ℕ) where
  H : Set Ω
  ch : Ω → Ω
  ne_zero : 0 ∉ H
  unit : ∀ y, O.valuation y = 1 → y ∈ H ∧ O.valuation (ch y) < 1
  mul : ∀ y ∈ H, ∀ y' ∈ H, y * y' ∈ H ∧ O.valuation (ch (y * y') - ch y - ch y') < 1
  inv : ∀ y ∈ H, y⁻¹ ∈ H
  root : ∀ y j, 0 < j → j ≤ n → y ^ j ∈ H → y ∈ H
  integral : ∀ y ∈ H, ch y ∈ O
  nat : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1
/-- 规定 y = 0 ∨ y ∈ 𝒲.H 等条件。 -/ def ValSubringNeZeroUnitGermData.SuccH {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O n)
    (D : Derivation ℚ Ω Ω) (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ O.valuation (D y / y - 𝒲.ch y) < 1
/-- 用有限积定义 polynomialAux_23。 -/ def polynomialAux_23 {Ω : Type} [Field Ω] {n : ℕ} (a : Ω) (x : Fin n → Ω) : Polynomial Ω :=
  Polynomial.C a * ∏ i, (Polynomial.X - Polynomial.C (x i))
/-- 由 hasseDeriv 构造 polynomialHasseDeriv。 -/ def polynomialHasseDeriv {Ω : Type} [Field Ω] {n : ℕ} (a : Ω) (x : Fin n → Ω) (m : ℕ) (i : Fin n) : Ω :=
  (Polynomial.hasseDeriv m (polynomialAux_23 a x)).eval (x i)
/-- 取值为 2 ^ (32 ^ (r + 2) * (Nat.log 2 a + 6))。 -/ def logAux_15 (r a : ℕ) : ℕ := 2 ^ (32 ^ (r + 2) * (Nat.log 2 a + 6))
/-- 规定所列各项赋值条件。 -/ def CharZeroValSubringCond_17 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (n : ℕ) (𝒲 : ValSubringNeZeroUnitGermData O n)
  (D : Derivation ℚ Ω Ω), (∀ y y', 𝒲.SuccH D y → 𝒲.SuccH D y' → 𝒲.SuccH D (y * y') ∧ 𝒲.SuccH D y⁻¹ ∧
    (y + y' ∈ 𝒲.H → O.valuation y ≤ O.valuation (y + y') → 𝒲.SuccH D (y + y'))) ∧
  (∀ y j, 0 < j → j ≤ n → 𝒲.SuccH D (y ^ j) → 𝒲.SuccH D y) ∧
  (∀ y ∈ 𝒲.H, y ∈ O → O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1) ∧
  ∀ (g : Polynomial Ω) (y : Ω), g ≠ 0 → g.natDegree ≤ n → (∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H) → g.eval y = 0 → y = 0 ∨ y ∈ 𝒲.H
/-- 规定所列各项赋值条件。 -/ def CharZeroValSubringCond_18 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (n m : ℕ) (a ρ : Ω)
  (x : Fin n → Ω) (U : Finset (Fin n)) (l : Fin n), a ≠ 0 → ρ ≠ 0 →
  (∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ) → U.card = m + 1 →
    let η := polynomialHasseDeriv a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) - ∑ k ∈ U, (x l - x k) / ρ
    O.valuation η < 1 ∧ ∀ D : Derivation ℚ Ω Ω, D ρ / ρ ∈ O → (∀ k, D (x l - x k) / (x l - x k) ∈ O) → O.valuation (D η) < 1
open Classical in
/-- 以 1 作为左端的上界。 -/ def CharZeroIsAlgClosedCond_52 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) (N n c : ℕ)
  (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω) (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c),
  (∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O) → (∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) →
  O.valuation (p i j₀ / r j₀) = 1 →
  (∀ α, 𝒲.SuccH D ((∏ l, (1 - ∑ j, MvPolynomial.X j * MvPolynomial.C (p l j)) : MvPolynomial (Fin c) Ω).coeff α)) →
    O.valuation (∑ l with ∀ j, O.valuation ((p l j - p i j) / r j) < 1, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1
/-- 规定条件 𝒲.SuccH D (x i - x k)。 -/ def CharZeroValSubringCond_29 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (N n : ℕ) (𝒲 : ValSubringNeZeroUnitGermData O N)
  (D : Derivation ℚ Ω Ω) (a : Ω) (x : Fin n → Ω), n ≤ N → a ≠ 0 → 𝒲.SuccH D a →
  (∀ (m i : Fin n), 𝒲.SuccH D (polynomialHasseDeriv a x m i)) → ∀ i k, 𝒲.SuccH D (x i - x k)
/-- 要求存在 S 使 S.card ≤ (b + 1) ^ 19。 -/ def CharZeroIsAlgClosedCond_85 : Prop := ∀ (Ω γ : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (y : γ → Ω) (b : ℕ)
  (g : Polynomial (MvPolynomial γ ℤ)), 0 < b → NatDegreeBddDegreeCond b g → ∃ S : Finset (MvPolynomial γ ℤ),
    S.card ≤ (b + 1) ^ 19 ∧ (∀ s ∈ S, BddDegA (576 * b ^ 9) s) ∧
    ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω), b ≤ N →
      (∀ s ∈ S, 𝒲.SuccH D (MvPolynomial.aeval y s)) → let g' := g.map (MvPolynomial.aeval y).toRingHom
        𝒲.SuccH D g'.leadingCoeff ∧ ∀ x ∈ g'.roots, ∀ x' ∈ g'.roots, 𝒲.SuccH D (x - x')
/-- 要求存在满足所列约束的 S'。 -/ def CharZeroIsAlgClosedCond_73 : Prop := ∀ (Ω γ : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (y : Option γ → Ω) (v : Derivation ℚ Ω Ω) (b : ℕ)
  (S : Finset (MvPolynomial (Option γ) ℤ)), 0 < b → v (y none) ≠ 0 → (∀ k, v (y (some k)) = 0) → (∀ s ∈ S, BddDegA b s) →
  ∃ S' : Finset (MvPolynomial γ ℤ), S'.card ≤ S.card ^ 2 * (2 * b + 1) ^ 19 ∧
    (∀ s ∈ S', BddDegA (576 * (2 * b) ^ 9) s) ∧ ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω),
      2 * b ≤ N → (∀ P, BddDegA (2 * b) P → MvPolynomial.aeval y P = 0 ∨ MvPolynomial.aeval y P ∈ 𝒲.H) →
      (∀ s ∈ S', 𝒲.SuccH D (MvPolynomial.aeval (y ∘ some) s)) → ∃ c : Ω, ∀ s ∈ S, 𝒲.SuccH (D + c • v) (MvPolynomial.aeval y s)
/-- 要求存在 G 使 BddDegA a G。 -/ def MvPolyBddDegreeCond_4 (a : ℕ) {K γ κ ι : Type} [Field K] (y : γ → K) (t : κ → K) (ξ : ι → K) : Prop :=
  ∀ l, ∃ G : MvPolynomial (γ ⊕ Option κ) ℤ, BddDegA a G ∧ subst y G ≠ 0 ∧
    MvPolynomial.aeval (Sum.elim y fun o : Option κ => o.elim (ξ l) t) G = 0
/-- 规定 P = 0。 -/ def CharZeroDerivationCond_10 : Prop := ∀ (K κ : Type) [Field K] [CharZero K] (t : κ → K) (v : κ → Derivation ℚ K K)
  (P : MvPolynomial κ K), (∀ i k, v i (t k) = 0 ↔ i ≠ k) → (∀ i α, v i (P.coeff α) = 0) → MvPolynomial.eval t P = 0 → P = 0
/-- 要求存在 S 使 S.card ≤ logAux_15 r a。 -/ def CharZeroIsAlgClosedCond_21 : Prop := ∀ (Ω γ ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Fintype ι] (r a : ℕ) (y : γ → Ω)
  (t : Fin r → Ω) (ξ : ι → Ω) (v : Fin r → Derivation ℚ Ω Ω), card ι ≤ a → (∀ i k, v i (t k) = 0 ↔ i ≠ k) →
  (∀ i k, v i (y k) = 0) → MvPolyBddDegreeCond_4 a y t ξ → ∃ S : Finset (MvPolynomial γ ℤ), S.card ≤ logAux_15 r a ∧
    (∀ s ∈ S, BddDegA (logAux_15 r a) s) ∧ ∀ (O : ValuationSubring Ω) (𝒲 : ValSubringNeZeroUnitGermData O (logAux_15 r a))
      (D : Derivation ℚ Ω Ω), (∀ P, BddDegA (logAux_15 r a) P →
        MvPolynomial.aeval (Sum.elim y t) P = 0 ∨ MvPolynomial.aeval (Sum.elim y t) P ∈ 𝒲.H) →
      (∀ s ∈ S, 𝒲.SuccH D (MvPolynomial.aeval y s)) → ∃ c : Fin r → Ω, ∀ l, 𝒲.SuccH (D + ∑ i, c i • v i) (ξ l)
/-- 要求存在 O 等，使所列约束同时成立。 -/ def CharZeroPointCond_6 : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [CharZero F] (z : PtA K F) (n q : ℕ) (ρ : ℚ)
  (w : AbsoluteValue F ℝ), EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z → q.Prime → n < q → IsNonarchimedean w → w q < 1 → w ρ ≤ 1 →
    ∃ (O : ValuationSubring (AlgebraicClosure K)) (𝒲 : ValSubringNeZeroUnitGermData O n), (∀ y, ∃ e : ℚ, 𝒲.ch y = e) ∧ ∀ f ∈ z.A,
      let f' := algebraMap K (AlgebraicClosure K) f
      (w (z.val f) ≤ 1 ↔ f' ∈ O) ∧ (w (z.val f) < 1 ↔ O.valuation f' < 1) ∧
        ∀ e : ℤ, w (z.val f) = w q ^ e → f' ∈ 𝒲.H ∧ 𝒲.ch f' = (ρ * e : ℚ)
/-- 规定所列各项幂条件。 -/ def Germ.AbsCast {F : Type} [Field F] (𝒢 : Germ F) (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K)
    (f : μ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.mvPIffEval u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.mvPIffEval v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → ((∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1) ∧
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
/-- 要求存在 N 等，使所列约束同时成立。 -/ def CharZeroGermCond_3 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type) [Fintype ι]
  [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (u : β → Derivation ℚ 𝒢.K 𝒢.K), logAux_15 r a ^ 2 ≤ a' → 𝒢.s ≤ a → 𝒢.MidMask a' X L 6 → 𝒢.NormalizedUnitProximity a X L ξ →
  𝒢.Eval2 X L v u → card γ ≤ a → (∀ k, 𝒢.CoeffEvalH X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) →
  (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) → (∀ i k, v i (y k) = 0) → matrixDet_2 v (ξ ∘ I) ≠ 0 →
  LinearIndependent F (𝒢.mvPIffEval u y).row → MvPolyBddDegreeCond_4 a y (ξ ∘ I) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, BddDegA (logAux_15 r a) (τ l)) ∧ 𝒢.NormalizedUnitProximity (2 * logAux_15 r a) X (L + dimA a' 1) f ∧
        LinearIndependent F (𝒢.mvPIffEval u f).row ∧ 𝒢.AbsCast a' (X ^ size (L + dimA a' 6)) ξ f v u
/-- 规定条件 CharZeroIsAlgClosedCond_52。 -/ def ArithCond_143 : Prop := CharZeroValSubringCond_17 → CharZeroIsAlgClosedCond_52
/-- 规定条件 CharZeroValSubringCond_29。 -/ def ArithCond_258 : Prop := CharZeroValSubringCond_17 → CharZeroValSubringCond_18 → CharZeroValSubringCond_29
/-- 规定条件 CharZeroIsAlgClosedCond_73。 -/ def ArithCond_314 : Prop := CharZeroValSubringCond_17 → CharZeroIsAlgClosedCond_85 → CharZeroIsAlgClosedCond_73
/-- 规定条件 CharZeroIsAlgClosedCond_21。 -/ def ArithCond_56 : Prop := CharZeroDerivationCond_10 → CharZeroIsAlgClosedCond_85 → CharZeroIsAlgClosedCond_73 → CharZeroIsAlgClosedCond_21
/-- 规定条件 CharZeroGermCond_3。 -/ def ArithCond_128 : Prop := SpaceAt.CharZeroDerivationCond_2 → CharZeroValSubringCond_7 → CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_2 → CharZeroGermCond_7 →
  CharZeroIsAlgClosedCond_21 → CharZeroPointCond_6 → CharZeroGermCond_3
end Arithmetic.V.SharpForm
end
end

/- P.M38007 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)
/-- 规定 𝒢.GenElim a X L J f 等条件。 -/ def LinearIndependentRowCond : Prop := 𝒢.GenElim a X L J f ∧ LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f).row ∧ 𝒢.Eval2 X L v u ∧
  ArithCond_18 (Submodule.span 𝒢.K (Set.range v))
/-- 规定 ComputableFactorialCond 的适用条件。 -/ def GermCond_3 (G : ℝ) : Prop := ComputableFactorialCond (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) (𝒢.mvPIffEval u f) G
/-- 要求存在 I 等，使所列约束同时成立。 -/ def DerivationLamCond : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), matrixDet_2 v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.CoeffEvalH X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ MvPolyBddDegreeCond_4 a y (f ∘ I) f
/-- 要求存在满足所列约束的 n。 -/ def ElimExpCond_2 (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.GenElim a X L J (Sum.elim f f') ∧
  ArithDepthCond (𝒢.z.val ∘ Sum.elim f f') (𝒢.mvPIffEval v (Sum.elim f f')) (Real.exp Λ)
end Germ
/-- 取值为 (a + 3) ^ (40 * (r + 1) ^ 2)。 -/ def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)
/-- 按构造子分别给出 finInf 的值。 -/ def finInf : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (dimA (logAux_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6)
/-- 规定 ElimExpCond_2 的适用条件。 -/ def GermDerivationCond : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.DisjointSubgroupEquivCond a' X L (L + dimA a' 7) J → 𝒢.LinearIndependentRowCond a X L J f v u →
    𝒢.ElimExpCond_2 a' X (L + dimA a' 7) J f v (J / k) ∨ 𝒢.DerivationLamCond a' X (L + dimA a' 7) J f v
/-- 排除 𝒢.GermCond_3 f v u (2 * J / k)。 -/ def DerivationCond_2 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  logAux_15 r a ^ 4 ≤ a' → 𝒢.DisjointSubgroupEquivCond a' X L (dimA a' 11 * L) J → 𝒢.LinearIndependentRowCond a X L J f v u →
  𝒢.DerivationLamCond a X L J f v → ¬ 𝒢.GermCond_3 f v u (2 * J / k)
/-- 要求存在满足所列约束的 𝒢'。 -/ def GermDerivationCond_3 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → dimA a' 10 ≤ A → 𝒢.DisjointSubgroupEquivCond a' X L (A ^ (2 * r + 3) * L) J → 𝒢.LinearIndependentRowCond a X L J f v u → 0 ≤ G →
  𝒢.GermCond_3 f v u G → -J ≤ Λ → ArithDepthCond (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.DisjointSubgroupEquivCond a' X' L' (A * L') J ∧ 𝒢'.LinearIndependentRowCond a' X' L' J f' v' u' ∧
        𝒢'.GermCond_3 f' v' u' (G + min Λ (r * Λ) - 2 * J / k)
/-- 排除指定的函数芽条件。 -/ def GermDerivationCond_8 : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.DisjointSubgroupEquivCond a X L (finInf n a * L) J → 𝒢.LinearIndependentRowCond a X L J f v u → ¬ 𝒢.GermCond_3 f v u ((n + 2) ^ 2 * J / k)
/-- 规定 MatrixDetCond_3 的适用条件。 -/ def GermFinInfCond : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.DisjointSubgroupEquivCond a X L (finInf (s + 1) a * L) J → 𝒢.GenElim a X L J f → LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f).row →
    MatrixDetCond_3 (𝒢.z.val ∘ f) (𝒢.mvPIffEval 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))
/-- 规定所列各项幂条件。 -/ def LogFinInfCond : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ logAux_15 r a ∧
    logAux_15 r a ≤ logAux_15 r' a' ∧ 0 < finInf r a ∧ finInf r a ≤ finInf r' a') ∧
  ∀ r a, finInf r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))
/-- 规定条件 DerivationCond_2。 -/ def LiftCond_10 : Prop := ModularFormHeights.NumFieldPlaceCond → PrimesMatrixCond_2 → CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_2 → CharZeroDerivationCond_10 →
  LogFinInfCond → CharZeroGermCond_3 → MatFld → DerivationCond_2
/-- 规定条件 GermDerivationCond_8。 -/ def DerivationCondSubmod : Prop := MatrixCond_19 → CharZeroGermCond → LogFinInfCond → GermDerivationCond → DerivationCond_2 → GermDerivationCond_3 → GermDerivationCond_8
/-- 规定条件 GermFinInfCond。 -/ def SubmodCondCond_41 : Prop := MatrixCond_19 → SubmodCond_12 → CharZeroGermCond → LogFinInfCond → GermDerivationCond_3 → GermDerivationCond_8 → GermFinInfCond
end Arithmetic.V.SharpForm
end
end

/- P.M31523 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 用对数高度定义 logHeightSubmatrix。 -/ def logHeightSubmatrix {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ) : ℝ :=
  logHeight fun I : Fin m → ν => (B.submatrix id I).det
/-- 要求存在 m 等，使所列约束同时成立。 -/ def MatrixLinearIndependentCond_6 {ν : Type} [Fintype ν] (W : Submodule ℚ (ν → ℚ)) (h : ℝ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row ∧ Submodule.span ℚ (Set.range B.row) = W ∧
    logHeightSubmatrix B ≤ h
/-- 由 foldr 构造 foldrAux_4。 -/ def foldrAux_4 {K κ : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (ℓ : List κ) (g : K) : K :=
  ℓ.foldr (fun i x => v i x) g
/-- 用子模定义 normStrictBound。 -/ def normStrictBound {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K) (j : ℕ) : Submodule K (ν → K) :=
  Submodule.span K {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = foldrAux_4 v ℓ ∘ Ψ}
namespace Germ
variable (𝒢 : Germ ℚ) {ι κ ν : Type} [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (j : ℕ)
/-- 用子模定义 submodAux_206。 -/ def submodAux_206 : Submodule ℚ (ν → ℚ) := Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = 𝒢.z.val ∘ foldrAux_4 v ℓ ∘ Ψ}
/-- 要求存在 m 等，使所列约束同时成立。 -/ def MatrixCardCond_3 : Prop := ∀ w, ∃ (m : ℕ) (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ), m ≤ card ν ∧
  (∀ x ∈ normStrictBound v Ψ j, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b) ∧ (∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.submodAux_206 v Ψ j) ∧
  (∀ i l, ∃ (k : ι) (c : ℤ), b i l + c = f k ∧ elimPadicNorm w (𝒢.z.val (f k)) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
end Germ
/-- 要求存在 i 使 i ≤ n ^ 2。 -/ def MatrixLinearIndependentCond_3 : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (B : Matrix (Fin m) (Fin n) k), LinearIndependent k B.row →
  (∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) →
    ∃ i : ℕ, i ≤ n ^ 2 ∧ (B * Matrix.of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * (i : k) ^ (l : ℕ)).det ≠ 0
/-- 要求存在满足所列约束的 𝒬。 -/ def MatrixLinearIndependentCondition : Prop := ∀ (ν : Type) [Fintype ν] (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row →
  ∃ 𝒬 : Finset (Matrix ν (Fin m) ℤ), 𝒬.card ≤ 2 * card ν ^ 2 + 2 ∧
    (∀ Q ∈ 𝒬, (∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2)) ∧ (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ i l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ logHeightSubmatrix B + 5 * card ν ^ 3) ∧
    ∀ w, ∃ Q ∈ 𝒬, (∀ i l, elimPadicNorm w (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
/-- 规定所列各项系数条件。 -/ def GermDerivationCond_4 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.MidMask a X L 4 → card ν ≤ a → j ≤ a → 𝒢.LeadInlCarrier X L v →
  (∀ l, 𝒢.CoeffEvalH X L (Ψ l)) → (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, 𝒢.CoeffEvalH X (L + dimA a 3) (foldrAux_4 v ℓ (Ψ l))) ∧
    ∃ (m : ℕ) (ℓ : Fin m → List κ), (∀ i, (ℓ i).length < j) ∧
      Submodule.span 𝒢.K (Set.range fun i => foldrAux_4 v (ℓ i) ∘ Ψ) = normStrictBound v Ψ j ∧
      (LinearIndependent ℚ fun i => 𝒢.z.val ∘ foldrAux_4 v (ℓ i) ∘ Ψ) ∧
      Submodule.span ℚ (Set.range fun i => 𝒢.z.val ∘ foldrAux_4 v (ℓ i) ∘ Ψ) = 𝒢.submodAux_206 v Ψ j
/-- 要求存在 n 等，使所列约束同时成立。 -/ def GermDerivationCond_5 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.MidMask a X L 5 → 4 * card ν ^ 4 ≤ a → j ≤ a → 𝒢.LeadInlCarrier X L v →
  (∀ l, 𝒢.CoeffEvalH X L (Ψ l)) → MatrixLinearIndependentCond_6 (𝒢.submodAux_206 v Ψ j) h → ∃ (n : ℕ) (f : Fin n → 𝒢.K),
    𝒢.NormalizedUnitProximity (4 * card ν ^ 4) X (L + dimA a 5) f ∧ (∀ k, logHeight₁ (𝒢.z.val (f k)) ≤ h + 5 * card ν ^ 3) ∧
      𝒢.MatrixCardCond_3 f v Ψ j
/-- 要求存在满足所列约束的 x。 -/ def GermDerivationCond_12 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, foldrAux_4 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.MatrixCardCond_3 f v Ψ i) → 0 ≤ ε →
  (∀ i, CoeffCond_6 w ε (𝒢.z.val ∘ f) ((E * 𝒢.mvPIffEval v f) i)) → (∀ l, elimPadicNorm w (𝒢.z.val (Ψ l)) ≤ M) →
  ∀ ℓ : List κ, ℓ.length ≤ j → ∃ x : ν → ℚ,
    x - 𝒢.z.val ∘ foldrAux_4 (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.submodAux_206 v Ψ ℓ.length ∧
      ∀ l, elimPadicNorm w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length
/-- 要求存在 m 等，使所列约束同时成立。 -/ def SubmodSpanCond_52 : Prop := ∀ (ν τ : Type) [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (ψ : ν → ℚ) (δ : ℝ), ψ ≠ 0 →
  0 < δ → (∀ w M, (∀ l, elimPadicNorm w (ψ l) ≤ M) → ∀ t, n t < j → ∃ y : ν → ℚ,
    y - x t ∈ Submodule.span ℚ (x '' {t' | n t' < n t}) ∧ ∀ l, elimPadicNorm w (y l) ≤ M * (w.elim δ fun _ => 1) ^ n t) →
  ∃ (m : ℕ) (t : Fin m → τ), (∀ i, n (t i) < j) ∧ LinearIndependent ℚ (x ∘ t) ∧
    Submodule.span ℚ (Set.range (x ∘ t)) = Submodule.span ℚ (x '' {t' | n t' < j}) ∧
      logHeightSubmatrix (Matrix.of (x ∘ t)) ≤ m * logHeight ψ + (∑ i, n (t i) : ℕ) * Real.log δ + card ν ^ 2
/-- 规定符合约束的对象存在。 -/ def GermDerivationCond_14 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (ε : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, foldrAux_4 v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.MatrixCardCond_3 f v Ψ i) → 0 < ε →
  (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.z.val ∘ Ψ ≠ 0 → MatrixDetCond_3 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) ε →
    let m := Module.finrank ℚ (𝒢.submodAux_206 v Ψ (j + 1))
    ∃ p : ℕ, (∀ j₀, (m - j₀ ^ card κ) * j₀ ≤ p) ∧
      MatrixLinearIndependentCond_6 (𝒢.submodAux_206 v Ψ (j + 1)) (m * logHeight (𝒢.z.val ∘ Ψ) + p * Real.log (card ν * ε) + card ν ^ 2)
/-- 要求存在 y 使 y ≠ 0。 -/ def GermDerivationCond_13 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.MidMask a X L 5 → card ν ≤ a → 0 < j → j < a → 𝒢.LeadInlCarrier X L v →
  (∀ l, 𝒢.CoeffEvalH X L (Ψ l)) → MatrixLinearIndependentCond_6 (𝒢.submodAux_206 v Ψ j) h → 𝒢.submodAux_206 v Ψ j = 𝒢.submodAux_206 v Ψ (j + 1) → 𝒢.submodAux_206 v Ψ j ≠ ⊤ →
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧
      ∀ l, 𝒢.CoeffEvalH X (L + dimA a 5) (y l) ∧ logHeight₁ (𝒢.z.val (y l)) ≤ h ∧ ∀ i, v i (y l) = 0
/-- 规定所列各项对数高度条件。 -/ def GermDerivationCond_9 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k h j₀ X L r : ℕ) (J : ℝ) (ι ν : Type) [Fintype ι] [Fintype ν] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 0 < k → k ≤ a → a + 16 * card ν ^ 6 * (h + 1) ≤ a' →
  2 * j₀ ^ r ≤ card ν → 2 * h * k < j₀ → 𝒢.DisjointSubgroupEquivCond a' X L (L + dimA a' 6) J → 𝒢.GenElim a X L J f → 𝒢.LeadInlCarrier X L v →
  LinearIndependent ℚ (𝒢.mvPIffEval v f).row → (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.NormalizedUnitProximity a' X L Ψ →
  logHeight (𝒢.z.val ∘ Ψ) ≤ h * J → 𝒢.ElimExpCond_2 a' X (L + dimA a' 6) J f v (J / k) ∨
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧ ∀ l, 𝒢.CoeffEvalH X (L + dimA a' 6) (y l) ∧
      logHeight₁ (𝒢.z.val (y l)) ≤ (card ν * h + 1 : ℕ) * J ∧ ∀ i, v i (y l) = 0
/-- 规定条件 MatrixLinearIndependentCondition。 -/ def GermCond : Prop := ModularFormHeights.NumFieldPlaceCond → CharZeroValSubringCond_7 → MatrixLinearIndependentCond_3 → MatrixLinearIndependentCondition
/-- 规定条件 GermDerivationCond_4。 -/ def GermCond_4 : Prop := CharZeroGermCond → PrimeCharPCond_4 → GermDerivationCond_4
/-- 规定条件 GermDerivationCond_5。 -/ def SubmodCondCond_35 : Prop := CharZeroGermCond → PrimeCharPCond_4 → MatrixLinearIndependentCondition → GermDerivationCond_4 → GermDerivationCond_5
/-- 规定条件 GermDerivationCond_12。 -/ def SubmodCondCond_32 : Prop := ModularFormHeights.NumFieldPlaceCond → PrimesMatrixCond_2 → GermDerivationCond_12
/-- 规定条件 SubmodSpanCond_52。 -/ def SubmodCondCond_38 : Prop := ModularFormHeights.NumFieldPlaceCond → SubmodSpanCond_52
/-- 规定条件 GermDerivationCond_14。 -/ def SubmodCondCond_42 : Prop := GermDerivationCond_12 → SubmodSpanCond_52 → GermDerivationCond_14
/-- 规定条件 GermDerivationCond_13。 -/ def SubmodCondCond_40 : Prop := CharZeroGermCond → PrimeCharPCond_4 → GermDerivationCond_4 → GermDerivationCond_13
/-- 规定条件 GermDerivationCond_9。 -/ def SubmodCondCond_39 : Prop := SubmodCond_12 → CharZeroGermCond → GermDerivationCond_4 → GermDerivationCond_5 → GermDerivationCond_14 → GermDerivationCond_13 → GermDerivationCond_9
/-- 规定条件 GermDerivationCond。 -/ def GermCond_2 : Prop := CharZeroValSubringCond_7 → CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_2 → GermDerivationCond_9 → GermDerivationCond
end Arithmetic.V.SharpForm
end
end

/- P.M00670 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
namespace ArithCond_143
variable {Ω : Type} [Field Ω] {c : ℕ}
/-- 取值为 ∑ j, (α j : Ω) * ρ j。 -/ def cMulXEqMonom (ρ : Fin c → Ω) (α : Fin c →₀ ℕ) : Ω := ∑ j, (α j : Ω) * ρ j
/-- 给出 cMulXEqMonom ρ (a + b) 的等价表达式。 -/ lemma depAux_22 (ρ : Fin c → Ω) (a b : Fin c →₀ ℕ) :
    cMulXEqMonom ρ (a + b) = cMulXEqMonom ρ a + cMulXEqMonom ρ b := by
  simp [cMulXEqMonom, add_mul, Finset.sum_add_distrib]
/-- 证明 cMulXEqMonom ρ (Finsupp.single j 1) = ρ j。 -/ lemma finsuppEq_30 (ρ : Fin c → Ω) (j : Fin c) : cMulXEqMonom ρ (Finsupp.single j 1) = ρ j := by
  simp [cMulXEqMonom, Finsupp.single_apply]
/-- 证明 cMulXEqMonom ρ 0 = 0。 -/ lemma valEqZero103 (ρ : Fin c → Ω) : cMulXEqMonom ρ 0 = 0 := by simp [cMulXEqMonom]
/-- 用系数定义 residualPow。 -/ def residualPow [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    MvPolynomial (Fin c) Ω →+ MvPolynomial (Fin c) Ω :=
  (Finsupp.liftAddHom fun α =>
    (monomial α).toAddMonoidHom.comp
      (D.toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (cMulXEqMonom ρ α))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
/-- 给出 residualPow D ρ (monomial α x) 的等价表达式。 -/ lemma residualByPowEqMonom [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (α : Fin c →₀ ℕ)
    (x : Ω) :
    residualPow D ρ (monomial α x) = monomial α (D x + cMulXEqMonom ρ α * x) := by
  simp [residualPow, MvPolynomial.monomial]
/-- 证明 residualPow D ρ (C x) = C (D x)。 -/ lemma residualByPowEq_7 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (x : Ω) :
    residualPow D ρ (C x) = C (D x) := by
  rw [C_apply, residualByPowEqMonom, valEqZero103, zero_mul, add_zero, ← C_apply]
/-- 化简左端为 0。 -/ lemma residualByPowEqZero [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    residualPow D ρ (1 : MvPolynomial (Fin c) Ω) = 0 := by
  rw [← C_1, C_apply, residualByPowEqMonom, Derivation.map_one_eq_zero, valEqZero103]
  simp
/-- 给出 residualPow D ρ (f * g) 的等价表达式。 -/ lemma residualByPowEq_8 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f g : MvPolynomial (Fin c) Ω) :
    residualPow D ρ (f * g) = f * residualPow D ρ g + g * residualPow D ρ f := by
  refine MvPolynomial.induction_on' f (fun a x => ?_) (fun p q hp hq => ?_)
  · refine MvPolynomial.induction_on' g (fun b y => ?_) (fun p q hp hq => ?_)
    · rw [monomial_mul_monomial, residualByPowEqMonom, residualByPowEqMonom, residualByPowEqMonom,
        monomial_mul_monomial, monomial_mul_monomial,
        (add_comm) b a, ← map_add, depAux_22, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    · rw [mul_add, map_add, hp, hq, map_add]
      ring
  · rw [add_mul, map_add, hp, hq, map_add]
    ring
/-- 给出 residualPow D ρ (∏ l ∈ s, f l) 的等价表达式。 -/ lemma residualByPowEq_2 [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) {ι : Type}
    [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin c) Ω) :
    residualPow D ρ (∏ l ∈ s, f l) = ∑ l ∈ s, residualPow D ρ (f l) * ∏ k ∈ s.erase l, f k := by
  induction s using Finset.induction_on with
  | empty => simp [residualByPowEqZero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, residualByPowEq_8, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
/-- 给出 (residualPow D ρ f).coeff α 的等价表达式。 -/ lemma residualByPowEqCoeff [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) : (residualPow D ρ f).coeff α = D (f.coeff α) + cMulXEqMonom ρ α * f.coeff α := by
  classical
  refine MvPolynomial.induction_on' f (fun b x => ?_) (fun p q hp hq => ?_)
  · rw [residualByPowEqMonom, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · simp [hp, hq]
    ring
/-- 取值为 C b₀ + ∑ j, C (b j) * X j。 -/ def mvPolyAux_343 {R : Type} [CommRing R] (b₀ : R) (b : Fin c → R) : MvPolynomial (Fin c) R :=
  C b₀ + ∑ j, C (b j) * X j
/-- 给出 map f (mvPolyAux_343 b₀ b) 的等价表达式。 -/ lemma mvPolyEq_28 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₀ : R)
    (b : Fin c → R) :
    map f (mvPolyAux_343 b₀ b) = mvPolyAux_343 (f b₀) (fun j => f (b j)) := by
  simp [mvPolyAux_343]
/-- 给出 residualPow 的计算公式。 -/ lemma residualByPowEqMvPoly [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (b₀ : Ω)
    (b : Fin c → Ω) :
    residualPow D ρ (mvPolyAux_343 b₀ b) = mvPolyAux_343 (D b₀) (fun j => D (b j) + ρ j * b j) := by
  simp only [mvPolyAux_343, map_add, map_sum, C_mul_X_eq_monomial, residualByPowEqMonom, finsuppEq_30, residualByPowEq_7]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, C_mul_X_eq_monomial, C_mul_X_eq_monomial]
/-- 证明两侧 mvPolyAux_343 的值相同。 -/ lemma mvPolyEq_186 (b₀ e₀ cMulXEqMonom_3 t : Ω) (b e b' : Fin c → Ω) :
    mvPolyAux_343 b₀ b + C t * mvPolyAux_343 e₀ e - mvPolyAux_343 cMulXEqMonom_3 b' =
      mvPolyAux_343 (b₀ + t * e₀ - cMulXEqMonom_3) (fun j => b j + t * e j - b' j) := by
  simp only [mvPolyAux_343, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring
section Valued
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)
/-- 证明 O.valuation (a * b) < 1。 -/ lemma valuationLtOne_17 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b := by gcongr
    _ = O.valuation b := one_mul _
    _ < 1 := hb
/-- 证明两组条件等价。 -/ lemma valuationIffIsLocalRing_3 (x : O) :
    O.valuation (x : Ω) < 1 ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
variable {O} {N : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N)
open Classical in
/-- 区分条件成立与否，分段定义 cMulXEqMonom_2。 -/ def cMulXEqMonom_2 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N) (y : Ω) : O :=
  if h : 𝒲.ch y ∈ O then ⟨𝒲.ch y, h⟩ else 0
/-- 证明 (cMulXEqMonom_2 𝒲 y : Ω) = 𝒲.ch y。 -/ lemma unfoldAbsurdEq {y : Ω} (hy : y ∈ 𝒲.H) : (cMulXEqMonom_2 𝒲 y : Ω) = 𝒲.ch y := by
  unfold cMulXEqMonom_2
  split_ifs with h
  · rfl
  · exact absurd (𝒲.integral y hy) h
/-- 由 residue 构造 isLocalRingResidueField_3。 -/ def isLocalRingResidueField_3 {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N) (y : Ω) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (cMulXEqMonom_2 𝒲 y)
/-- 证明 y 非零。 -/ lemma yNeZero {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 := fun h => 𝒲.ne_zero (h ▸ hy)
/-- 证明 y ∈ 𝒲.H 等条件。 -/ lemma valueEqZero_293 {y : Ω} (hy : O.valuation y = 1) : y ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 y = 0 := by
  obtain ⟨hH, hs⟩ := 𝒲.unit y hy
  refine ⟨hH, (valuationIffIsLocalRing_3 O _).1 ?_⟩
  rwa [unfoldAbsurdEq 𝒲 hH]
/-- 证明 y * y' ∈ 𝒲.H 等条件。 -/ lemma mulEqAdd_63 {y y' : Ω} (hy : y ∈ 𝒲.H) (hy' : y' ∈ 𝒲.H) :
    y * y' ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (y * y') = isLocalRingResidueField_3 𝒲 y + isLocalRingResidueField_3 𝒲 y' := by
  obtain ⟨hm, hs⟩ := 𝒲.mul y hy y' hy'
  refine ⟨hm, ?_⟩
  have h0 : IsLocalRing.residue O (cMulXEqMonom_2 𝒲 (y * y') - cMulXEqMonom_2 𝒲 y - cMulXEqMonom_2 𝒲 y') = 0 := by
    refine (valuationIffIsLocalRing_3 O _).1 ?_
    simpa [unfoldAbsurdEq 𝒲 hm, unfoldAbsurdEq 𝒲 hy, unfoldAbsurdEq 𝒲 hy'] using hs
  simp only [map_sub] at h0
  unfold isLocalRingResidueField_3
  linear_combination h0
/-- 证明所列各项条件。 -/ lemma one_mem' : (1 : Ω) ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 1 = 0 := valueEqZero_293 𝒲 (map_one _)
/-- 证明所列各项条件。 -/ lemma valueEqZero_449 : (-1 : Ω) ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (-1) = 0 :=
  valueEqZero_293 𝒲 (by rw [Valuation.map_neg, map_one])
/-- 证明 y⁻¹ ∈ 𝒲.H 等条件。 -/ lemma mulInvCancelOneMemMem {y : Ω} (hy : y ∈ 𝒲.H) : y⁻¹ ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 y⁻¹ = -isLocalRingResidueField_3 𝒲 y := by
  have hi := 𝒲.inv y hy
  refine ⟨hi, ?_⟩
  have h := (mulEqAdd_63 𝒲 hy hi).2
  rw [mul_inv_cancel₀ (yNeZero 𝒲 hy), (one_mem' 𝒲).2] at h
  linear_combination -h
/-- 归纳得 y ^ k ∈ 𝒲.H 等条件。 -/ lemma powEqMul_34 {y : Ω} (hy : y ∈ 𝒲.H) (k : ℕ) :
    y ^ k ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (y ^ k) = k * isLocalRingResidueField_3 𝒲 y := by
  induction k with
  | zero => simpa using one_mem' 𝒲
  | succ k ih =>
    obtain ⟨hm, he⟩ := mulEqAdd_63 𝒲 ih.1 hy
    rw [pow_succ]
    refine ⟨hm, ?_⟩
    rw [he, ih.2]
    push_cast
    ring
/-- 归纳得所列各项有限和条件。 -/ lemma prodEqSum_15 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ 𝒲.H) :
    (∏ i ∈ s, f i) ∈ 𝒲.H ∧ isLocalRingResidueField_3 𝒲 (∏ i ∈ s, f i) = ∑ i ∈ s, isLocalRingResidueField_3 𝒲 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' 𝒲
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm, he⟩ := mulEqAdd_63 𝒲 (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨hm, by rw [he, ih'.2]⟩
/-- 证明 O.valuation (b * 𝒲.ch b) < 1。 -/ lemma valuationLtOne_188 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) : O.valuation (b * 𝒲.ch b) < 1 := by
  have hle := (O.valuation_le_one_iff b).2 hb
  rcases hle.lt_or_eq with hlt | heq
  · rw [mul_comm]
    exact valuationLtOne_17 O ((O.valuation_le_one_iff _).2 (𝒲.integral b hH)) hlt
  · exact valuationLtOne_17 O hle (𝒲.unit b heq).2
/-- 证明 O.valuation (b * T) < 1。 -/ lemma valuationLtOne_68 {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) (T : O)
    (hT : IsLocalRing.residue O T = isLocalRingResidueField_3 𝒲 b) : O.valuation (b * T) < 1 := by
  have h1 : O.valuation ((T : Ω) - 𝒲.ch b) < 1 := by
    rw [← unfoldAbsurdEq 𝒲 hH]
    refine (valuationIffIsLocalRing_3 O (T - cMulXEqMonom_2 𝒲 b)).2 ?_
    rw [map_sub, hT, isLocalRingResidueField_3, sub_self]
  have h2 : b * T = b * ((T : Ω) - 𝒲.ch b) + b * 𝒲.ch b := by ring
  rw [h2]
  exact Valuation.map_add_lt _ (valuationLtOne_17 O ((O.valuation_le_one_iff b).2 hb) h1)
    (valuationLtOne_188 𝒲 hb hH)
end Valued
section cMulXEqMonom_4
variable {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω)
/-- 证明 D (x * y) / (x * y) = D x / x + D y / y。 -/ lemma mulEqAdd_11 {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
/-- 证明 D x⁻¹ / x⁻¹ = -(D x / x)。 -/ lemma derivationLeibnizInvEq_2 {x : Ω} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
/-- 归纳得 D (x ^ k) / x ^ k = k * (D x / x)。 -/ lemma powEqMul_15 {x : Ω} (hx : x ≠ 0) (k : ℕ) : D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mulEqAdd_11 D (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
/-- 化简左端为 ∑ i ∈ s, D (f i) / f i。 -/ lemma prodEqSum_12 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      mulEqAdd_11 D (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih']
end cMulXEqMonom_4
section DepDegDep
variable {K : Type} [Field K] {c : ℕ}
/-- 给出 aeval y (mvPolyAux_343 b₀ b) 的等价表达式。 -/ lemma eval103 (y : Fin c → K) (b₀ : K) (b : Fin c → K) :
    aeval y (mvPolyAux_343 b₀ b) = b₀ + ∑ j, b j * y j := by
  simp [mvPolyAux_343]
/-- 给出 ∑ l ∈ s, mvPolyAux_343 0 (a l) 的等价表达式。 -/ lemma aevalEqSum_3 {ι : Type} (s : Finset ι) (a : ι → Fin c → K) :
    ∑ l ∈ s, mvPolyAux_343 0 (a l) = mvPolyAux_343 0 (fun j => ∑ l ∈ s, a l j) := by
  simp only [mvPolyAux_343, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact Finset.sum_comm
/-- 区分条件成立与否，分段定义 mvPolyAux_904。 -/ def mvPolyAux_904 (κ : Fin c → K) (j₀ : Fin c) (j : Fin c) : MvPolynomial (Fin c) K :=
  if j = j₀ then C (-(κ j₀)⁻¹) * (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') else X j
/-- 化简左端为 0。 -/ lemma aevalEqZero_196 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) :
    aeval (mvPolyAux_904 κ j₀) (mvPolyAux_343 1 κ) = 0 := by
  rw [mvPolyAux_343, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hs : ∑ j ∈ Finset.univ.erase j₀, aeval (mvPolyAux_904 κ j₀) (C (κ j) * X j) =
      ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [mvPolyAux_904, Finset.ne_of_mem_erase hj]
  rw [hs]
  have hC : C (κ j₀) * C (-(κ j₀)⁻¹) = (-1 : MvPolynomial (Fin c) K) := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hκ, map_neg, map_one]
  simp only [mvPolyAux_904, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq, map_one]
  linear_combination (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') * hC
/-- 证明 b j = b₀ * κ j。 -/ lemma mulEq_930 (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) (b₀ : K)
    (b : Fin c → K) (h : aeval (mvPolyAux_904 κ j₀) (mvPolyAux_343 b₀ b) = 0) : ∀ j, b j = b₀ * κ j := by
  classical
  have hx : ∀ x : Fin c → K,
      b₀ + b j₀ * (-(κ j₀)⁻¹ * (1 + ∑ j' ∈ Finset.univ.erase j₀, κ j' * x j'))
      + ∑ j ∈ Finset.univ.erase j₀, b j * x j = 0 := by
    intro x
    have h1 := congrArg (aeval x) h
    rw [← AlgHom.comp_apply, comp_aeval, eval103, map_zero] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1
    have hs : ∑ j ∈ Finset.univ.erase j₀, b j * aeval x (mvPolyAux_904 κ j₀ j) =
        ∑ j ∈ Finset.univ.erase j₀, b j * x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [mvPolyAux_904, Finset.ne_of_mem_erase hj]
    rw [hs] at h1
    simpa [mvPolyAux_904, ← add_assoc] using h1
  have h0 := hx 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
  have hb₀ : b j₀ = b₀ * κ j₀ := by
    field_simp at h0
    linear_combination -h0
  intro j
  by_cases hj : j = j₀
  · subst hj; exact hb₀
  have h1 := hx (Pi.single j 1)
  have hs1 : ∑ j' ∈ Finset.univ.erase j₀, κ j' * (Pi.single j (1 : K) : Fin c → K) j' = κ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  have hs2Aux : ∑ j' ∈ Finset.univ.erase j₀, b j' * (Pi.single j (1 : K) : Fin c → K) j' = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  rw [hs1, hs2Aux, hb₀] at h1
  field_simp at h1
  linear_combination h1
/-- 证明 ∑ l ∈ S, a l j₀ = 0。 -/ lemma sumEqZero_17 {n : ℕ} (L : Fin n → MvPolynomial (Fin c) K) (a : Fin n → Fin c → K)
    (S : Finset (Fin n)) (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0)
    (hS : ∀ l ∈ S, L l = mvPolyAux_343 1 κ)
    (hT : ∀ l ∉ S, ∃ b₀ b, L l = mvPolyAux_343 b₀ b ∧ ¬ ∀ j, b j = b₀ * κ j)
    (hsum : ∑ l, mvPolyAux_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = 0) :
    ∑ l ∈ S, a l j₀ = 0 := by
  classical
  have hLbImpl : mvPolyAux_343 1 κ ≠ 0 := fun h => by
    have := congrArg (aeval (0 : Fin c → K)) h
    rw [eval103, map_zero] at this
    simp at this
  have hSubmodEq_7 : ∀ l ∉ S, aeval (mvPolyAux_904 κ j₀) (L l) ≠ 0 := by
    intro l hl h
    obtain ⟨b₀, b, hL, hb⟩ := hT l hl
    rw [hL] at h
    exact hb (mulEq_930 κ j₀ hκ b₀ b h)
  have hLogBd47 : ∀ l ∉ S, L l ≠ 0 := fun l hl h => hSubmodEq_7 l hl (by rw [h, map_zero])
  set m := S.card
  have hprodA : ∏ k, L k = mvPolyAux_343 1 κ ^ m * ∏ k ∈ Sᶜ, L k := by
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl hS, Finset.prod_const]
  rcases S.eq_empty_or_nonempty with hS0 | hNeA
  · simp [hS0]
  have hpowA : mvPolyAux_343 1 κ ^ m = mvPolyAux_343 1 κ ^ (m - 1) * mvPolyAux_343 1 κ := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 hNeA)]
  have hIdealEqProdPos : ∀ l ∈ S,
      ∏ k ∈ Finset.univ.erase l, L k = mvPolyAux_343 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k := by
    intro l hl
    apply mul_right_cancel₀ hLbImpl
    have h1 : (∏ k ∈ Finset.univ.erase l, L k) * L l = ∏ k, L k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ l)
    rw [hS l hl, hprodA, hpowA] at h1
    rw [h1]
    ring
  have hIdealEqProdPos_2 : ∀ l ∈ Sᶜ,
      ∏ k ∈ Finset.univ.erase l, L k = mvPolyAux_343 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k := by
    intro l hl
    apply mul_right_cancel₀ (hLogBd47 l (Finset.mem_compl.1 hl))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l), hprodA, mul_assoc,
      Finset.prod_erase_mul _ _ hl]
  have hsplit : ∑ l, mvPolyAux_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = mvPolyAux_343 1 κ ^ (m - 1) *
      (mvPolyAux_343 0 (fun j => ∑ l ∈ S, a l j) * ∏ k ∈ Sᶜ, L k +
        mvPolyAux_343 1 κ * ∑ l ∈ Sᶜ, mvPolyAux_343 0 (a l) * ∏ k ∈ Sᶜ.erase l, L k) := by
    have e1 : ∑ l ∈ S, mvPolyAux_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ S, mvPolyAux_343 0 (a l) * (mvPolyAux_343 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [hIdealEqProdPos l hl]
    have e2 : ∑ l ∈ Sᶜ, mvPolyAux_343 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ Sᶜ, mvPolyAux_343 0 (a l) * (mvPolyAux_343 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [hIdealEqProdPos_2 l hl]
    rw [← Finset.sum_add_sum_compl S, e1, e2, ← aevalEqSum_3, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by rw [hpowA]; ring
  rw [hsplit] at hsum
  have h2 := (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hLbImpl)
  have h3 := congrArg (aeval (mvPolyAux_904 κ j₀)) h2
  rw [map_add, map_mul, map_mul, aevalEqZero_196 κ j₀ hκ, zero_mul, add_zero, map_zero] at h3
  have hR : aeval (mvPolyAux_904 κ j₀) (∏ k ∈ Sᶜ, L k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => hSubmodEq_7 l (Finset.mem_compl.1 hl)
  have h4 := (mul_eq_zero.1 h3).resolve_right hR
  simpa using mulEq_930 κ j₀ hκ 0 _ h4 j₀
end DepDegDep
end ArithCond_143
end Arithmetic.V.SharpForm
end
end

end
