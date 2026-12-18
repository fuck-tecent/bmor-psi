import Conjectures.Goldbach.AlreadRationalInjection.Foundation.FieldTransfer3

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
对齐次线性式的高度求界，并控制例外子空间。
-/

/- P.M47247 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 取infiniteNorm为⨆ i : Fin n, w (x i)。 -/
def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)
/-- 取finiteNorm为⨆ i : Fin n, v (x i)。 -/
def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)
/-- 以乘积定义relativeLogHeight。 -/
def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x
/-- 取对数定义affHt。 -/
def affHt (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)
/-- 由affHt构造formHeight。 -/
def formHeight (l : Fin n → K) : ℝ := affHt (Fin.cons 1 l : Fin (n + 1) → K)
/-- 用上确界定义listHeight。 -/
def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)
/-- 以乘积定义idealAbsNorm。 -/
def idealAbsNorm (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
/-- 取对数定义prodMemF。 -/
def prodMemF {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)
/-- 以乘积定义lhs。 -/
def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (submoduleZMod_2 v i) ⬝ᵥ x) / finiteNorm v x
/-- 要求LinearIndependent等条件同时成立。 -/
def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (infinitePlaceAux_42 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (submoduleZMod_2 v i)
/-- 要求所需的y存在。 -/
def NumFieldFinrankCond_245 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceAux_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * prodMemF L T < affHt x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affHt y ≤ A * prodMemF L T
/-- 要求所需的A存在。 -/
def ArithRothCond_18 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_245 n R d t A
/-- 要求该结论。 -/
def ArithRothCond_6 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_245 n R d t (A n R d t)
/-- 要求所需的A存在。 -/
def ComputableCond_18 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ArithRothCond_6 fun n R d t => A (n, R, d, t)
/-- 要求所需的y存在。 -/
def NumFieldFinrankCond_248 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceAux_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceAux_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * prodMemF L T < affHt x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affHt y ≤ B * (1 + listHeight L)
/-- 要求所需的B存在。 -/
def ArithRothCond_27 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_248 n R d t A (B n)
/-- 要求该结论。 -/
def ArithRothCond_10 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_248 n R d t (A n R d t) (B n)
/-- 要求所需的A存在。 -/
def ComputableCond_19 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    ArithRothCond_10 (fun n R d t => A (n, R, d, t)) B
/-- 取arithmeticRoth_4为⨆ i : Fin n, |(x i : ℝ)|。 -/
def arithmeticRoth_4 (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|
/-- 取对数定义listHeightLog_2。 -/
def listHeightLog_2 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight L + Real.log |(discr F : ℝ)|
/-- 要求所需的y存在。 -/
def NumFieldFinrankCond_115 (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ arithmeticRoth_4 x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * listHeightLog_2 L < Real.log (arithmeticRoth_4 x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (arithmeticRoth_4 y) ≤ A * listHeightLog_2 L
/-- 要求所需的A存在。 -/
def ArithRothCond_31 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_115 n R d t A
/-- 要求该结论。 -/
def ArithRothCond_4 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_115 n R d t (A n R d t)
/-- 要求所需的A存在。 -/
def ComputableCond_15 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ArithRothCond_4 fun n R d t => A (n, R, d, t)
end Arithmetic.Roth.Subspace
end
end

/- P.M41196 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 取对数定义listHeightLog。 -/
def listHeightLog {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + listHeight L + Real.log |(discr K : ℝ)|
/-- 以求和定义infinitePlaceMult_4。 -/
def infinitePlaceMult_4 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (infinitePlaceAux_42 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (submoduleZMod_2 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)
/-- 要求infinitePlaceMult_4的上界。 -/
def NumFieldFinrankCond_228 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affHt y ≤ A * listHeightLog L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * listHeightLog L < affHt x →
      ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R),
        Frames L T infinitePlaceAux_42 submoduleZMod_2 →
        infinitePlaceMult_4 L T infinitePlaceAux_42 submoduleZMod_2 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affHt x +
          (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))
/-- 要求所需的A存在。 -/
def ComputableCond_29 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_228 n R d t A
/-- 要求该结论。 -/
def ComputableCond_12 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_228 n R d t (A n R d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_2 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_12 fun n R d t => A (n, R, d, t)
/-- 要求infinitePlaceMult_4的上界。 -/
def NumFieldFinrankCond_263 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affHt y ≤ B * (1 + listHeight L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * listHeightLog L < affHt x →
      ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R),
        Frames L T infinitePlaceAux_42 submoduleZMod_2 →
        infinitePlaceMult_4 L T infinitePlaceAux_42 submoduleZMod_2 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affHt x +
          (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))
/-- 要求所需的B存在。 -/
def ComputableCond_26 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_263 n R d t A (B n)
/-- 要求该结论。 -/
def ComputableCond_11 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → NumFieldFinrankCond_263 n R d t (A n R d t) (B n)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_3 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    ComputableCond_11 (fun n R d t => A (n, R, d, t)) B
/-- 按条件分段定义logRadical。 -/
def logRadical (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)
/-- 要求属于给定集合。 -/
def NoVanishingSubsum (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0
/-- 按条件分段定义succAux。 -/
def succAux (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0
/-- 要求infinitePlaceMult_4的上界。 -/
def NumFieldFinrankCond_260 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      (A : ℝ) * listHeightLog (succAux (K := K) n) < affHt (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin (n + 1))
        (submoduleZMod_2 : FinitePlace K → Fin n → Fin (n + 1)), Frames (succAux n) T infinitePlaceAux_42 submoduleZMod_2 →
        infinitePlaceMult_4 (succAux n) T infinitePlaceAux_42 submoduleZMod_2 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affHt (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))
/-- 要求所需的A存在。 -/
def ComputableCond_41 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_260 n d t A
/-- 要求该结论。 -/
def ComputableCond_6 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → NumFieldFinrankCond_260 n d t (A n d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_6 fun n d t => A (n, d, t)
/-- 要求LinearIndependent。 -/
def InjectiveLinearIndependentCond {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)
/-- 以求和定义finitePlaceMin。 -/
def finitePlaceMin {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)
/-- 要求乘积的上界。 -/
def NumFieldFinrankCond_255 (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, InjectiveLinearIndependentCond L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affHt y ≤ A * listHeightLog L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * listHeightLog L < affHt x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * affHt x ≤ finitePlaceMin L x
/-- 要求所需的A存在。 -/
def ComputableCond_42 : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_255 n q d t A
/-- 要求该结论。 -/
def ComputableCond_7 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → NumFieldFinrankCond_255 n q d t (A n q d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_6 : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_7 fun n q d t => A (n, q, d, t)
/-- 要求affHt的上界。 -/
def ManyTermAbcBound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      affHt x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical x + A * (1 + Real.log |(discr K : ℝ)|)
/-- 要求所需的A存在。 -/
def ManyTermAbcExists : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, ManyTermAbcBound n d t A
/-- 要求ManyTermAbcBound。 -/
def ManyTermAbcWith (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → ManyTermAbcBound n d t (A n d t)
/-- 要求所需的A存在。 -/
def ManyTermAbcComputable : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ManyTermAbcWith fun n d t => A (n, d, t)
end Arithmetic.Roth.Subspace
end
end

/- P.M44426 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 取对数定义formHeightLog。 -/
def formHeightLog (α : Fin n → K) : ℝ := 1 + formHeight α + Real.log |(discr K : ℝ)|
/-- 要求指数的上界。 -/
def NumFieldWeierstrassCurveCond_17 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * formHeightLog α)) * arithmeticRoth_4 x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖
/-- 要求所需的A存在。 -/
def ComputableCond_81 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, NumFieldWeierstrassCurveCond_17 n d t A
/-- 要求该结论。 -/
def ComputableCond_24 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, NumFieldWeierstrassCurveCond_17 n d t (A n d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_10 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_24 fun n d t => A (n, d, t)
/-- 由round构造roundAux。 -/
def roundAux (r : ℝ) : ℝ := |r - round r|
/-- 要求指数的上界。 -/
def NumFieldFinrankCond_331 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * formHeightLog α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, roundAux (q * σ (α i))
/-- 要求所需的A存在。 -/
def ComputableCond_85 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, NumFieldFinrankCond_331 n d t A
/-- 要求该结论。 -/
def ComputableCond_35 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, NumFieldFinrankCond_331 n d t (A n d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_11 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_35 fun n d t => A (n, d, t)
/-- 要求指数的上界。 -/
def NumFieldFinrankCond_318 (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * formHeightLog ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖
/-- 要求所需的A存在。 -/
def ComputableCond_70 : Prop := ∀ k d t : ℕ, ∃ A : ℕ, NumFieldFinrankCond_318 k d t A
/-- 要求该结论。 -/
def ComputableCond_37 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, NumFieldFinrankCond_318 k d t (A k d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_14 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_37 fun k d t => A (k, d, t)
/-- 要求FinitePlace不等。 -/
def FinitePlaceCond (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1
/-- 要求formHeight的上界。 -/
def NumFieldFinrankCond_324 (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, FinitePlaceCond T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      formHeight x ≤ A * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T))
/-- 要求所需的A存在。 -/
def ComputableCond_32 : Prop := ∀ n d : ℕ, ∃ A : ℕ, NumFieldFinrankCond_324 n d A
/-- 要求该结论。 -/
def ComputableCond_23 (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, NumFieldFinrankCond_324 n d (A n d)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_15 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_23 fun n d => A (n, d)
/-- 取primeFactorsAux为∏ p ∈ m.primeFactors, p。 -/
def primeFactorsAux (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
/-- 要求乘积的上界。 -/
def UnivGcdCond_21 (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (primeFactorsAux (∏ j, (a j).natAbs) : ℝ)) ^ A
/-- 要求所需的A存在。 -/
def ComputableCond_31 : Prop := ∀ n : ℕ, ∃ A : ℕ, UnivGcdCond_21 n A
/-- 要求UnivGcdCond_21。 -/
def ComputableCond_20 (A : ℕ → ℕ) : Prop := ∀ n : ℕ, UnivGcdCond_21 n (A n)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_9 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ ComputableCond_20 A
/-- 要求维数恒等式。 -/
def IntermediateFieldSubmodCond {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))
/-- 要求对数的上界。 -/
def NumFieldFinrankCond_304 (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → IntermediateFieldSubmodCond (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (arithmeticRoth_4 z) ≤
        A * (1 + formHeight (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)
/-- 要求所需的A存在。 -/
def ComputableCond_140 : Prop := ∀ r d : ℕ, ∃ A : ℕ, NumFieldFinrankCond_304 r d A
/-- 要求该结论。 -/
def ComputableCond_130 (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, NumFieldFinrankCond_304 r d (A r d)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_17 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_130 fun r d => A (r, d)
/-- 以求和定义formHeightCoeff。 -/
def formHeightCoeff (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  formHeight α + ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j)
/-- 要求两项条件等条件同时成立。 -/
def ArithRothCond (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1
/-- 要求对数的上界。 -/
def NumFieldFinrankCond_236 (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    ArithRothCond α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|)
/-- 要求所需的A存在。 -/
def ComputableCond_71 : Prop := ∀ n e d : ℕ, ∃ A : ℕ, NumFieldFinrankCond_236 n e d A
/-- 要求该结论。 -/
def ComputableCond_10 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, NumFieldFinrankCond_236 n e d (A n e d)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_7 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_10 fun n e d => A (n, e, d)
/-- 要求指数的上界。 -/
def NumFieldFinrankCond_314 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    ArithRothCond α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affHt α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)
/-- 要求所需的A存在。 -/
def ComputableCond_48 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_314 n e d t A
/-- 要求该结论。 -/
def ComputableCond_9 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n → NumFieldFinrankCond_314 n e d t (A n e d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_5 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_9 fun n e d t => A (n, e, d, t)
/-- 要求指数的上界。 -/
def NumFieldFinrankCond_321 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    ArithRothCond α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affHt α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)
/-- 要求所需的A存在。 -/
def ComputableCond_90 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_321 n e d t A
/-- 要求该结论。 -/
def ComputableCond_53 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → NumFieldFinrankCond_321 n e d t (A n e d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_12 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_53 fun n e d t => A (n, e, d, t)
/-- 要求affHt的上界。 -/
def NumFieldFinrankCond_309 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      NoVanishingSubsum (fun i => a i * x i) →
      affHt x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + affHt a)
/-- 要求所需的A存在。 -/
def ComputableCond_64 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, NumFieldFinrankCond_309 n d t A
/-- 要求该结论。 -/
def ComputableCond_45 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → NumFieldFinrankCond_309 n d t (A n d t)
/-- 要求所需的A存在。 -/
def ComputableComputableCond_8 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ComputableCond_45 fun n d t => A (n, d, t)
/-- 要求对数的上界。 -/
def NumFieldFinrankCond_334 (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + formHeight α)
/-- 要求所需的C存在。 -/
def ComputableCond_94 : Prop := ∀ n d : ℕ, ∃ C : ℕ, NumFieldFinrankCond_334 n d C
/-- 要求该结论。 -/
def ComputableCond_8 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, NumFieldFinrankCond_334 n d (C n d)
/-- 要求所需的C存在。 -/
def ComputableComputableCond_13 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ ComputableCond_8 fun n d => C (n, d)
end Arithmetic.Roth.Subspace
end
end

/- P.M96122 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求对数为正。 -/
def NumFieldFinitePlaceCond_49 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T infinitePlaceAux_42 submoduleZMod_2 x ∧
        Real.log (lhs L T infinitePlaceAux_42 submoduleZMod_2 x) = -((Module.finrank ℚ K : ℝ) * infinitePlaceMult_4 L T infinitePlaceAux_42 submoduleZMod_2 x)
/-- 要求relativeLogHeight为正。 -/
def NumFieldRelativeLogHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeLogHeight x
/-- 要求对数非负。 -/
def NumFieldFinitePlaceCond_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (idealAbsNorm T) ∧ ∀ r, affHt (L r) ≤ listHeight L
/-- 要求所需的T存在。 -/
def NumFieldUnivCondCond : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x → ∃ (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin (n + 1))
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin (n + 1)), Frames (succAux n) T infinitePlaceAux_42 submoduleZMod_2 ∧
      Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) = logRadical x ∧
      ((n : ℝ) + 1) * affHt x - n * Real.log n ≤ infinitePlaceMult_4 (succAux n) T infinitePlaceAux_42 submoduleZMod_2 (fun j : Fin n => x j.succ)
/-- 要求affHt的上界。 -/
def NumFieldUnivCondCond_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x →
      affHt (fun j : Fin n => x j.succ) ≤ affHt x ∧ affHt x ≤ affHt (fun j : Fin n => x j.succ) + Real.log n
/-- 要求listHeightLog恒等式。 -/
def NumFieldSuccCond : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), listHeightLog (succAux (K := K) n) = 1 + Real.log |(discr K : ℝ)|
/-- 由max构造maxAux_59。 -/
def maxAux_59 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)
/-- 由n.choose构造kappa40。 -/
def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n
end Arithmetic.Roth.Subspace
end
end

/- P.M48537 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求指数的上界。 -/
def NumFieldExpCond_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * formHeight ![β])) ≤ ‖σ β‖
/-- 要求和式的上界。 -/
def NumFieldFormHeightCond_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    formHeight ![∑ i, α i * (x i : F)] ≤ formHeight α + Real.log (n * arithmeticRoth_4 x)
/-- 要求所需的α'存在。 -/
def NumFieldFormHeightCond_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ arithmeticRoth_4 x' ≤ arithmeticRoth_4 x ∧
        formHeight α' ≤ formHeight α + Real.log (2 * arithmeticRoth_4 y)
/-- 逐点定义consSingle_2。 -/
def consSingle_2 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1
/-- 按条件分段定义succAux_6。 -/
def succAux_6 {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ
/-- 要求LinearIndependent等条件同时成立。 -/
def NumFieldLinearIndependent_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => consSingle_2 α (succAux_6 i₀ i)) ∧ listHeightLog_2 (consSingle_2 α) = formHeightLog α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (consSingle_2 α (succAux_6 i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * arithmeticRoth_4 x ^ (n - 1)
/-- 要求Field等条件同时成立。 -/
def NumFieldFormHeightCond : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ formHeight α ∧ 1 + formHeight α ≤ formHeightLog α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ arithmeticRoth_4 x
/-- 定义maxAux_31的取值规则。 -/
def maxAux_31 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (maxAux_31 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))
end Arithmetic.Roth.Subspace
end
end

/- P.M50044 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 逐点定义arithmeticRoth_66。 -/
def arithmeticRoth_66 {F : Type} [Field F] (k : ℕ) (α : F) : Fin (k + 1) → F := fun j => α ^ (j : ℕ)
/-- 逐点定义formCoeffs。 -/
def formCoeffs (k : ℕ) (P : Polynomial ℤ) : Fin (k + 1) → ℤ := fun j => P.coeff j
/-- 要求formHeight的上界。 -/
def NumFieldFormHeightCond_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (α : F), formHeight (arithmeticRoth_66 k α) ≤ k * formHeight ![α]
/-- 要求求值恒等式。 -/
def PolyNatDegreeCond_11 : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (k : ℕ) (α : F) (P : Polynomial ℤ), P.natDegree ≤ k →
    Polynomial.aeval (σ α) P = ∑ j, σ (arithmeticRoth_66 k α j) * (formCoeffs k P j : ℂ)
/-- 要求幂至少为一。 -/
def PolyNatDegreeCond_13 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k →
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      arithmeticRoth_4 (formCoeffs k P) ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure
/-- 要求范数的上界。 -/
def PolyNatDegreeCond_17 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P.natDegree ≤ k → ∀ a β : ℂ, Polynomial.aeval β P = 0 →
    ‖Polynomial.aeval a P‖ ≤ ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure
/-- 要求范数的上界。 -/
def NumFieldMaxCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (α : F),
    max 1 ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight ![α])
/-- 要求指数的上界。 -/
def PolyNatDegreeCond_9 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℂ, Polynomial.aeval a P = 0 →
    Polynomial.aeval b P = 0 → a ≠ b →
      Real.exp (-((k : ℝ) * (k + 2))) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-(k : ℝ)) ≤ ‖a - b‖
/-- 定义arithmeticRoth_48的取值规则。 -/
def arithmeticRoth_48 (A : ℕ → ℕ → ℕ → ℕ) (k d t : ℕ) : ℕ := A (k + 1) d t * (k + 1) + k * d + 2 * k * (k + 2) + 1
end Arithmetic.Roth.Subspace
end
end

/- P.M14934 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Polynomial
/-- 由le_max_left推出范数的上界。 -/
private lemma maxBound_150 (x : ℂ) : (1 : ℝ) ≤ max 1 ‖x‖ := le_max_left _ _
/-- 由多项式不等式推出范数的上界。 -/
private lemma normLeMax_6 (x β : ℂ) : ‖x - β‖ ≤ 2 * max 1 ‖x‖ * max 1 ‖β‖ := by
  have h1 : ‖x - β‖ ≤ ‖x‖ + ‖β‖ := norm_sub_le x β
  have hx : ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
  have hb : ‖β‖ ≤ max 1 ‖β‖ := le_max_right _ _
  have hx1 := maxBound_150 x
  have hb1 := maxBound_150 β
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hb1)]
/-- 用归纳法证明范数恒等式。 -/
private lemma prodEq_89 (t : Multiset ℂ) (x : ℂ) :
    ‖(t.map fun β => x - β).prod‖ = (t.map fun β => ‖x - β‖).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons β t ih => simp [norm_mul, ih]
/-- 由定义得范数非负。 -/
private lemma maxNonneg_8 (t : Multiset ℂ) : 0 ≤ (t.map fun β => max 1 ‖β‖).prod :=
  Multiset.prod_nonneg fun _ hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
    exact zero_le_one.trans (maxBound_150 z)
/-- 由定义得范数非负。 -/
private lemma prodNonneg_2 (t : Multiset ℂ) (x : ℂ) : 0 ≤ (t.map fun β => ‖x - β‖).prod :=
  Multiset.prod_nonneg fun _ hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
    exact norm_nonneg _
/-- 用归纳法证明范数的上界。 -/
private lemma prodLeMultiset_6 (t : Multiset ℂ) (x : ℂ) :
    (t.map fun β => ‖x - β‖).prod ≤
      2 ^ Multiset.card t * max 1 ‖x‖ ^ Multiset.card t * (t.map fun β => max 1 ‖β‖).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons β t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h2 : 0 ≤ 2 * max 1 ‖x‖ * max 1 ‖β‖ := by
      have := maxBound_150 x; have := maxBound_150 β; positivity
    calc ‖x - β‖ * (t.map fun β => ‖x - β‖).prod
        ≤ (2 * max 1 ‖x‖ * max 1 ‖β‖) * (2 ^ Multiset.card t * max 1 ‖x‖ ^ Multiset.card t *
            (t.map fun β => max 1 ‖β‖).prod) :=
          mul_le_mul (normLeMax_6 x β) ih (prodNonneg_2 t x) h2
      _ = _ := by ring
/-- 借助单调性证明范数的上界。 -/
private lemma prodLeMultiset_8 (t : Multiset ℂ) (x : ℂ) {b : ℂ} (hb : b ∈ t) :
    (t.map fun β => ‖x - β‖).prod ≤
      ‖x - b‖ * (2 ^ Multiset.card t * max 1 ‖x‖ ^ Multiset.card t *
        (t.map fun β => max 1 ‖β‖).prod) := by
  rw [← Multiset.cons_erase hb]
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := prodLeMultiset_6 (t.erase b) x
  have hx := maxBound_150 x
  have hb1 := maxBound_150 b
  have hP := maxNonneg_8 (t.erase b)
  calc _ ≤ _ := h
    _ ≤ 2 ^ (Multiset.card (t.erase b) + 1) * max 1 ‖x‖ ^ (Multiset.card (t.erase b) + 1) *
        (max 1 ‖b‖ * ((t.erase b).map fun β => max 1 ‖β‖).prod) := by
      gcongr
      all_goals first
        | exact one_le_two
        | exact Nat.le_succ _
        | exact hx
        | exact le_mul_of_one_le_left hP hb1
/-- 由splits推出求值恒等式。 -/
private lemma evalEqLeadingCoeff_3 (p : ℂ[X]) (x : ℂ) :
    p.eval x = p.leadingCoeff * (p.roots.map fun β => x - β).prod :=
  (IsAlgClosed.splits p).eval_eq_prod_roots x
/-- 整理多项式得范数的上界。 -/
private lemma evalLeMultiset (p : ℂ[X]) (x : ℂ) :
    ‖p.eval x‖ ≤ 2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots * p.mahlerMeasure := by
  rw [evalEqLeadingCoeff_3, norm_mul, prodEq_89, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  calc _ ≤ ‖p.leadingCoeff‖ * (2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots *
        (p.roots.map fun β => max 1 ‖β‖).prod) :=
      mul_le_mul_of_nonneg_left (prodLeMultiset_6 _ _) (norm_nonneg _)
    _ = _ := by ring
/-- 整理多项式得范数的上界。 -/
private lemma evalLeMultiset_2 (p : ℂ[X]) (x : ℂ) {b : ℂ} (hb : b ∈ p.roots) :
    ‖p.eval x‖ ≤ ‖x - b‖ *
      (2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots * p.mahlerMeasure) := by
  rw [evalEqLeadingCoeff_3, norm_mul, prodEq_89, mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  calc _ ≤ ‖p.leadingCoeff‖ * (‖x - b‖ * (2 ^ Multiset.card p.roots * max 1 ‖x‖ ^ Multiset.card p.roots *
        (p.roots.map fun β => max 1 ‖β‖).prod)) :=
      mul_le_mul_of_nonneg_left (prodLeMultiset_8 _ _ hb) (norm_nonneg _)
    _ = _ := by ring
/-- 改写后证明求值恒等式。 -/
private lemma derivativeEqLeadingCoeff (p : ℂ[X]) {α : ℂ} (hα : α ∈ p.roots) :
    (derivative p).eval α = p.leadingCoeff * ((p.roots.erase α).map fun β => α - β).prod := by
  classical
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hα]
/-- 借助单调性证明范数的上界。 -/
private lemma derivativeLeMultiset_2 (p : ℂ[X]) {α b : ℂ} (hα : α ∈ p.roots)
    (hb : b ∈ p.roots.erase α) :
    ‖(derivative p).eval α‖ ≤ ‖α - b‖ *
      (2 ^ Multiset.card p.roots * max 1 ‖α‖ ^ Multiset.card p.roots * p.mahlerMeasure) := by
  rw [derivativeEqLeadingCoeff p hα, norm_mul, prodEq_89]
  have hM : ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod ≤ p.mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    conv_rhs => rw [← Multiset.cons_erase hα]
    rw [Multiset.map_cons, Multiset.prod_cons]
    have := maxNonneg_8 (p.roots.erase α)
    have := maxBound_150 α
    calc _ = ‖p.leadingCoeff‖ * (1 * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) := by ring
      _ ≤ _ := by gcongr
  have hc : Multiset.card (p.roots.erase α) ≤ Multiset.card p.roots := Multiset.card_le_card (Multiset.erase_le _ _)
  have hx := maxBound_150 α
  have hP := maxNonneg_8 (p.roots.erase α)
  calc ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => ‖α - β‖).prod
      ≤ ‖p.leadingCoeff‖ * (‖α - b‖ * (2 ^ Multiset.card (p.roots.erase α) *
          max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod)) :=
        mul_le_mul_of_nonneg_left (prodLeMultiset_8 _ _ hb) (norm_nonneg _)
    _ = ‖α - b‖ * (2 ^ Multiset.card (p.roots.erase α) * max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) *
          (‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod)) := by ring
    _ ≤ _ := by
      gcongr
      all_goals first
        | exact one_le_two
        | exact hx
        | exact hc
        | exact hM
/-- 借助单调性证明范数的上界。 -/
private lemma derivativeLeMultiset (p : ℂ[X]) {α : ℂ} (hα : α ∈ p.roots) :
    ‖(derivative p).eval α‖ ≤
      2 ^ Multiset.card p.roots * max 1 ‖α‖ ^ Multiset.card p.roots * p.mahlerMeasure := by
  rw [derivativeEqLeadingCoeff p hα, norm_mul, prodEq_89]
  have hM : ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod ≤ p.mahlerMeasure := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    conv_rhs => rw [← Multiset.cons_erase hα]
    rw [Multiset.map_cons, Multiset.prod_cons]
    have := maxNonneg_8 (p.roots.erase α)
    have := maxBound_150 α
    calc _ = ‖p.leadingCoeff‖ * (1 * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) := by ring
      _ ≤ _ := by gcongr
  have hc : Multiset.card (p.roots.erase α) ≤ Multiset.card p.roots :=
    Multiset.card_le_card (Multiset.erase_le _ _)
  have hx := maxBound_150 α
  calc ‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => ‖α - β‖).prod
      ≤ ‖p.leadingCoeff‖ * (2 ^ Multiset.card (p.roots.erase α) *
          max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) *
          ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) :=
        mul_le_mul_of_nonneg_left (prodLeMultiset_6 _ _) (norm_nonneg _)
    _ = 2 ^ Multiset.card (p.roots.erase α) * max 1 ‖α‖ ^ Multiset.card (p.roots.erase α) *
          (‖p.leadingCoeff‖ * ((p.roots.erase α).map fun β => max 1 ‖β‖).prod) := by ring
    _ ≤ _ := by
      gcongr
      all_goals first
        | exact one_le_two
        | exact hx
        | exact hc
        | exact hM
        | exact mul_nonneg (norm_nonneg _) (maxNonneg_8 _)
/-- 用归纳法证明范数恒等式。 -/
private lemma prodEq_194 (s : Multiset ℂ) (h : ℂ → ℂ) :
    ‖(s.map h).prod‖ = (s.map fun α => ‖h α‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih => simp [norm_mul, ih]
/-- 用归纳法证明范数恒等式。 -/
private lemma maxEqMultiset (s : Multiset ℂ) (c : ℝ) (n : ℕ) :
    (s.map fun α => c * max 1 ‖α‖ ^ n).prod =
      c ^ Multiset.card s * (s.map fun α => max 1 ‖α‖).prod ^ n := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    ring
/-- 整理多项式得s.map的上界。 -/
private lemma prodBound_49 {s : Multiset ℂ} {a : ℂ} (ha : a ∈ s) (F G : ℂ → ℝ) (c : ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ F x) (hle : ∀ x ∈ s, F x ≤ G x) (ha' : F a ≤ c * G a) :
    (s.map F).prod ≤ c * (s.map G).prod := by
  classical
  have hr : ((s.erase a).map F).prod ≤ ((s.erase a).map G).prod :=
    Multiset.prod_map_le_prod_map₀ F G (fun x hx => h0 x (Multiset.mem_of_mem_erase hx))
      (fun x hx => hle x (Multiset.mem_of_mem_erase hx))
  have hr0 : 0 ≤ ((s.erase a).map F).prod :=
    Multiset.prod_nonneg fun _ hy => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact h0 z (Multiset.mem_of_mem_erase hz)
  have hc : 0 ≤ c * G a := (h0 a ha).trans ha'
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
    Multiset.prod_cons]
  calc F a * ((s.erase a).map F).prod ≤ (c * G a) * ((s.erase a).map G).prod :=
        mul_le_mul ha' hr hr0 hc
    _ = _ := by ring
/-- 整理多项式得s.map的上界。 -/
private lemma prodBound_39 {s : Multiset ℂ} {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s.erase a)
    (F G : ℂ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h0 : ∀ x ∈ s, 0 ≤ F x) (hle : ∀ x ∈ s, F x ≤ G x) (ha' : F a ≤ c * G a)
    (hb' : F b ≤ c * G b) :
    (s.map F).prod ≤ c ^ 2 * (s.map G).prod := by
  classical
  have h0Aux : ∀ x ∈ s.erase a, 0 ≤ F x := fun x hx => h0 x (Multiset.mem_of_mem_erase hx)
  have hle' : ∀ x ∈ s.erase a, F x ≤ G x := fun x hx => hle x (Multiset.mem_of_mem_erase hx)
  have hr := prodBound_49 hb F G c h0Aux hle' hb'
  have hPolyEqZero_2 : 0 ≤ G a := (h0 a ha).trans (hle a ha)
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
    Multiset.prod_cons]
  have hr0 : 0 ≤ ((s.erase a).map F).prod :=
    Multiset.prod_nonneg fun _ hy => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact h0Aux z hz
  calc F a * ((s.erase a).map F).prod ≤ (c * G a) * (c * ((s.erase a).map G).prod) :=
        mul_le_mul ha' hr hr0 (mul_nonneg hc hPolyEqZero_2)
    _ = _ := by ring
/-- 用归纳法证明乘积恒等式。 -/
private lemma prodEqMultiset (s : Multiset ℂ) (c : ℂ) (h : ℂ → ℂ) :
    (s.map fun α => c * h α).prod = c ^ Multiset.card s * (s.map h).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    ring
/-- 整理多项式得resultant恒等式。 -/
private lemma resultantEqCastRingHom (f g : ℤ[X]) :
    ((resultant f g : ℤ) : ℂ) = (f.map (Int.castRingHom ℂ)).leadingCoeff ^ g.natDegree *
      ((f.map (Int.castRingHom ℂ)).roots.map fun α => (g.map (Int.castRingHom ℂ)).eval α).prod := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hmainA : ((resultant f g : ℤ) : ℂ) =
      resultant (f.map (Int.castRingHom ℂ)) (g.map (Int.castRingHom ℂ)) f.natDegree g.natDegree := by
    rw [resultant_map_map, eq_intCast]
  rw [hmainA]
  set F := f.map (Int.castRingHom ℂ) with hArgEq
  set G := g.map (Int.castRingHom ℂ) with hGdef
  have hHcoordEachEq : F.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hDLeCard : G.natDegree = g.natDegree := natDegree_map_eq_of_injective hinj g
  set F₁ := (F.roots.map fun a => X - C a).prod with hF₁
  set G₁ := (G.roots.map fun a => X - C a).prod with hG₁
  have hSubEq_3 : F = C F.leadingCoeff * F₁ := (IsAlgClosed.splits F).eq_prod_roots
  have logSc : G = C G.leadingCoeff * G₁ := (IsAlgClosed.splits G).eq_prod_roots
  have hcF : Multiset.card F.roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hHcoordEachEq]
  have rangeConst : Multiset.card G.roots = g.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hDLeCard]
  have hMatrixEqUnivMembership : F₁.natDegree = f.natDegree := by
    rw [hF₁, natDegree_multiset_prod_X_sub_C_eq_card, hcF]
  have hNatDegreeEq_54 : G₁.natDegree = g.natDegree := by
    rw [hG₁, natDegree_multiset_prod_X_sub_C_eq_card, rangeConst]
  have h1 : resultant F G f.natDegree g.natDegree =
      F.leadingCoeff ^ g.natDegree * G.leadingCoeff ^ f.natDegree *
        resultant F₁ G₁ f.natDegree g.natDegree := by
    conv_lhs => rw [hSubEq_3, logSc]
    rw [resultant_C_mul_left, resultant_C_mul_right]
    ring
  have h2 : resultant F₁ G₁ f.natDegree g.natDegree =
      ((F.roots ×ˢ G.roots).map fun ijA => ijA.1 - ijA.2).prod := by
    have := resultant_eq_prod_roots_sub F₁ G₁ (monic_multisetProd_X_sub_C _)
      (monic_multisetProd_X_sub_C _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
    rwa [hMatrixEqUnivMembership, hNatDegreeEq_54, hF₁, hG₁, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  have h3 : (F.roots.map fun α => G.eval α).prod =
      G.leadingCoeff ^ f.natDegree * (F.roots.map fun α => (G.roots.map fun β => α - β).prod).prod := by
    rw [← hcF]
    simp_rw [evalEqLeadingCoeff_3 G]
    exact prodEqMultiset _ _ _
  rw [h1, h2, h3, Multiset.prod_map_product_eq_prod_prod]
  ring
/-- 改写后证明范数至少为一。 -/
private lemma oneLeCastRingHom (f g : ℤ[X])
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    1 ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ g.natDegree *
      ((f.map (Int.castRingHom ℂ)).roots.map fun α => ‖(g.map (Int.castRingHom ℂ)).eval α‖).prod := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hR : resultant f g ≠ 0 := by
    intro h0
    have h1 := resultant_ne_zero _ _ hc
    simp only [natDegree_map_eq_of_injective hinj, resultant_map_map, h0, map_zero] at h1
    exact h1 rfl
  have h3 : (1 : ℝ) ≤ ‖((resultant f g : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hR
  rwa [resultantEqCastRingHom, norm_mul, norm_pow, prodEq_194] at h3
/-- 改写后证明p.map至少为一。 -/
private lemma oneLeCastRingHom_2 {p : ℤ[X]} (hp : p ≠ 0) :
    1 ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
  rw [leadingCoeff_map_of_injective Int.cast_injective, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
/-- 改写后证明p.map的上界。 -/
private lemma castRingHomBound_5 {p P : ℤ[X]} (hP : P ≠ 0) (h : p ∣ P) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨q, rfl⟩ := h
  have hq : q ≠ 0 := right_ne_zero_of_mul hP
  rw [Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _) (oneLeCastRingHom_2 hq)
/-- 改写后证明属于f.map。 -/
private lemma aMemCastRingHom {f : ℤ[X]} (hf : f ≠ 0) {a : ℂ} (ha : aeval a f = 0) :
    a ∈ (f.map (Int.castRingHom ℂ)).roots := by
  rw [mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hf), IsRoot.def, eval_map,
    ← algebraMap_int_eq, ← aeval_def]
  exact ha
/-- 改写后证明所需的f存在。 -/
private lemma aevalEqZero_154 {P : ℤ[X]} (hP : P ≠ 0) {a : ℂ} (ha : aeval a P = 0) :
    ∃ f ∈ UniqueFactorizationMonoid.normalizedFactors P, aeval a f = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hP
  rw [← hu, map_mul, map_multiset_prod] at ha
  rcases mul_eq_zero.mp ha with h | h
  · obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
    exact ⟨x, hx, hx0⟩
  · exact absurd h (u.isUnit.map (aeval a)).ne_zero
/-- 改写后证明f.natDegree非零。 -/
private lemma natDegreeNeZero_4 {f : ℤ[X]} (hf : f ≠ 0) {a : ℂ} (ha : aeval a f = 0) :
    f.natDegree ≠ 0 := by
  intro h
  rw [eq_C_of_natDegree_eq_zero h, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at ha
  exact hf (by rw [eq_C_of_natDegree_eq_zero h, ha, C_0])
/-- 改写后证明f.IsPrimitive。 -/
private lemma isPrimitiveAux_4 {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    f.IsPrimitive := by
  intro r ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with h | h
  · exact isUnit_C.mp h
  · exfalso
    have h1 := natDegree_C_mul_le r q
    rw [natDegree_eq_zero_of_isUnit h, ← hq] at h1
    exact hd (Nat.le_zero.mp h1)
/-- 由hirr推出IsCoprime。 -/
private lemma isCoprimeCastRingHom {P f g : ℤ[X]}
    (hf : f ∈ UniqueFactorizationMonoid.normalizedFactors P)
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors P) (hfp : f.IsPrimitive) (hNeA : f ≠ g)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  refine (Irreducible.coprime_iff_not_dvd hirr).mpr fun hd => hNeA ?_
  have h1 : f ∣ g := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hfp).mpr hd
  exact ((UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf).associated_of_dvd
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg) h1).eq_of_normalized
    (UniqueFactorizationMonoid.normalize_normalized_factor f hf)
    (UniqueFactorizationMonoid.normalize_normalized_factor g hg)
/-- 由多项式不等式推出指数的上界。 -/
private lemma expLeD {D M : ℝ} (hD : 0 ≤ D) (hM : 1 ≤ M) (k j : ℕ) (hj : 1 ≤ j)
    (h : 1 ≤ D ^ j * 2 ^ (k ^ 2) * M ^ (j * k)) :
    Real.exp (-((k : ℝ) * (k + 2))) * M ^ (-(k : ℝ)) ≤ D := by
  have hM0Aux : 0 < M := lt_of_lt_of_le one_pos hM
  have hPowEqPowPos_24 : 0 < M ^ k := pow_pos hM0Aux k
  have hMk : M ^ (-(k : ℝ)) = (M ^ k)⁻¹ := by rw [Real.rpow_neg hM0Aux.le, Real.rpow_natCast]
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (2 : ℝ) ^ (k ^ 2) ≤ Real.exp ((k : ℝ) * (k + 2)) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ (k ^ 2) ≤ Real.exp 1 ^ (k ^ 2) := pow_le_pow_left₀ zero_le_two he _
      _ = Real.exp (((k ^ 2 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (k ^ 2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; nlinarith)
  set e := Real.exp (-((k : ℝ) * (k + 2))) with he
  have he0 : 0 ≤ e := Real.exp_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he2Impl : e * 2 ^ (k ^ 2) ≤ 1 := by
    calc e * 2 ^ (k ^ 2) ≤ e * Real.exp ((k : ℝ) * (k + 2)) := mul_le_mul_of_nonneg_left h2 he0
      _ = 1 := by rw [he, ← Real.exp_add]; simp
  have hej : e ^ j ≤ e := pow_le_of_le_one he0 he1 (by omega)
  set T := e * M ^ (-(k : ℝ)) with hT
  have hT0Aux : 0 ≤ T := mul_nonneg he0 (by rw [hMk]; positivity)
  have hQ : 0 < (2 : ℝ) ^ (k ^ 2) * M ^ (j * k) := by positivity
  have hMaxNonnegLeM : M ^ (j * k) = (M ^ k) ^ j := by rw [mul_comm, pow_mul]
  have hLogLePow_16 : T ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k)) ≤ 1 := by
    have hX : (M ^ k) ^ j ≠ 0 := by positivity
    calc T ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k))
        = e ^ j * 2 ^ (k ^ 2) * (((M ^ k) ^ j)⁻¹ * (M ^ k) ^ j) := by
          rw [hT, hMk, hMaxNonnegLeM, mul_pow, inv_pow]; ring
      _ = e ^ j * 2 ^ (k ^ 2) := by rw [inv_mul_cancel₀ hX, mul_one]
      _ ≤ e * 2 ^ (k ^ 2) := by gcongr
      _ ≤ 1 := he2Impl
  have conjAux_3 : T ^ j ≤ D ^ j := by
    refine le_of_mul_le_mul_right ?_ hQ
    calc T ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k)) ≤ 1 := hLogLePow_16
      _ ≤ D ^ j * 2 ^ (k ^ 2) * M ^ (j * k) := h
      _ = D ^ j * ((2 : ℝ) ^ (k ^ 2) * M ^ (j * k)) := by ring
  exact (pow_le_pow_iff_left₀ hT0Aux hD (by omega)).mp conjAux_3
/-- 分情形证明PolyNatDegreeCond_9。 -/
theorem uniqueFactorMonoidAux_4 : PolyNatDegreeCond_9 := by
  classical
  intro k P hP hk a b ha hb hab
  have hMLeP := oneLeCastRingHom_2 hP
  obtain ⟨f, hfP, hfaAux⟩ := aevalEqZero_154 hP ha
  obtain ⟨g, hgPImpl, hgb⟩ := aevalEqZero_154 hP hb
  have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hfP
  have hgi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgPImpl
  have rEqZero : f ≠ 0 := hfi.ne_zero
  have hg0 : g ≠ 0 := hgi.ne_zero
  have hfd := natDegreeNeZero_4 rEqZero hfaAux
  have hfp := isPrimitiveAux_4 hfi hfd
  have hfq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfp).mp hfi
  have haF := aMemCastRingHom rEqZero hfaAux
  have hMf := oneLeCastRingHom_2 rEqZero
  have hCastRingHomEqZeroLeOne : 0 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure := zero_le_one.trans hMf
  have hCastRingHomEqZeroLeOne_3 : 0 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := zero_le_one.trans hMLeP
  have hcF : Multiset.card (f.map (Int.castRingHom ℂ)).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective Int.cast_injective]
  have hlc : ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ *
      ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod =
        (f.map (Int.castRingHom ℂ)).mahlerMeasure :=
    (mahlerMeasure_eq_leadingCoeff_mul_prod_roots _).symm
  have hLeadingCoeffEqMapOne : 1 ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective Int.cast_injective, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr rEqZero)
  have hUniqueFactorMonoidEq_3 : f ∣ P := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hfP
  have hMahlerMeasure := castRingHomBound_5 hP hUniqueFactorMonoidEq_3
  have hfkImpl : f.natDegree ≤ k := (Polynomial.natDegree_le_of_dvd hUniqueFactorMonoidEq_3 hP).trans hk
  have hCastRingHomEq_4 : 0 ≤ ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod :=
    maxNonneg_8 _
  by_cases hfg : f = g
  ·
    subst hfg
    have hbF := aMemCastRingHom rEqZero hgb
    have hCastRingHomEq_2 : b ∈ (f.map (Int.castRingHom ℂ)).roots.erase a :=
      (Multiset.mem_erase_of_ne (Ne.symm hab)).mpr hbF
    have hCastRingHomEq_13 : a ∈ (f.map (Int.castRingHom ℂ)).roots.erase b :=
      (Multiset.mem_erase_of_ne hab).mpr haF
    have hc : IsCoprime (f.map (Int.castRingHom ℚ)) ((derivative f).map (Int.castRingHom ℚ)) := by
      rw [← derivative_map]
      exact (separable_def _).mp hfq.separable
    have h1 := oneLeCastRingHom f (derivative f) hc
    rw [← derivative_map] at h1
    set m := Multiset.card (f.map (Int.castRingHom ℂ)).roots with hm
    have hn' : (derivative f).natDegree ≤ m := by
      rw [hcF]; exact (natDegree_derivative_le f).trans (Nat.sub_le _ _)
    have hmkImpl : m ≤ k := hcF ▸ hfkImpl
    set Mf := (f.map (Int.castRingHom ℂ)).mahlerMeasure with castRingHomMahlerMeasure_2
    have hprodA := prodBound_39 haF hCastRingHomEq_2
      (fun α => ‖(derivative (f.map (Int.castRingHom ℂ))).eval α‖)
      (fun α => (2 ^ m * Mf) * max 1 ‖α‖ ^ m) ‖a - b‖ (norm_nonneg _)
      (fun _ _ => norm_nonneg _)
      (fun α hα => (derivativeLeMultiset _ hα).trans_eq (by ring))
      ((derivativeLeMultiset_2 _ haF hCastRingHomEq_2).trans_eq (by ring))
      ((derivativeLeMultiset_2 _ hbF hCastRingHomEq_13).trans_eq (by rw [norm_sub_rev]; ring))
    rw [maxEqMultiset, ← hm] at hprodA
    have hF0 : 0 ≤ ((f.map (Int.castRingHom ℂ)).roots.map
        fun α => ‖(derivative (f.map (Int.castRingHom ℂ))).eval α‖).prod :=
      Multiset.prod_nonneg fun _ hy => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg _
    have e1 : ((2 : ℝ) ^ m) ^ m ≤ 2 ^ (k ^ 2) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have e2 : Mf ^ m ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k :=
      (pow_le_pow_right₀ hMf hmkImpl).trans (pow_le_pow_left₀ hCastRingHomEqZeroLeOne hMahlerMeasure k)
    have key : 1 ≤ ‖a - b‖ ^ 2 * 2 ^ (k ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (2 * k) := by
      calc (1 : ℝ) ≤ _ := h1
        _ ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ m *
              (‖a - b‖ ^ 2 * ((2 ^ m * Mf) ^ m *
                ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod ^ m)) :=
            mul_le_mul (pow_le_pow_right₀ hLeadingCoeffEqMapOne hn') hprodA hF0 (by positivity)
        _ = ‖a - b‖ ^ 2 * ((2 ^ m) ^ m * (Mf ^ m * (‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ *
              ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod) ^ m)) := by ring
        _ = ‖a - b‖ ^ 2 * ((2 ^ m) ^ m * (Mf ^ m * Mf ^ m)) := by rw [hlc]
        _ ≤ ‖a - b‖ ^ 2 * (2 ^ (k ^ 2) * ((P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k *
              (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact mul_le_mul e1 (mul_le_mul e2 e2 (pow_nonneg hCastRingHomEqZeroLeOne _) (pow_nonneg hCastRingHomEqZeroLeOne_3 _))
              (mul_nonneg (pow_nonneg hCastRingHomEqZeroLeOne _) (pow_nonneg hCastRingHomEqZeroLeOne _)) (by positivity)
        _ = _ := by ring
    exact expLeD (norm_nonneg _) hMLeP k 2 (by norm_num) key
  ·
    have hgd := natDegreeNeZero_4 hg0 hgb
    have hbG := aMemCastRingHom hg0 hgb
    have hMg := oneLeCastRingHom_2 hg0
    have hCastRingHomEqZeroLeOne_2 : 0 ≤ (g.map (Int.castRingHom ℂ)).mahlerMeasure := zero_le_one.trans hMg
    have rangeConst : Multiset.card (g.map (Int.castRingHom ℂ)).roots = g.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective Int.cast_injective]
    have hc := isCoprimeCastRingHom hfP hgPImpl hfp hfg hfq
    have h1 := oneLeCastRingHom f g hc
    have hUniqueFactorMonoidEq_4 : g ∈ (UniqueFactorizationMonoid.normalizedFactors P).erase f :=
      (Multiset.mem_erase_of_ne (Ne.symm hfg)).mpr hgPImpl
    have hIntermediateFieldEq_12 : f * g ∣ P := by
      refine dvd_trans ⟨((UniqueFactorizationMonoid.normalizedFactors P).erase f).erase g |>.prod, ?_⟩
        (UniqueFactorizationMonoid.prod_normalizedFactors hP).dvd
      rw [← Multiset.prod_erase hfP, ← Multiset.prod_erase hUniqueFactorMonoidEq_4, mul_assoc]
    have hdegAux : f.natDegree + g.natDegree ≤ k := by
      rw [← natDegree_mul rEqZero hg0]; exact (Polynomial.natDegree_le_of_dvd hIntermediateFieldEq_12 hP).trans hk
    have hCastRingHomBound : (f.map (Int.castRingHom ℂ)).mahlerMeasure * (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤
        (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
      rw [← mahlerMeasure_mul, ← Polynomial.map_mul]; exact castRingHomBound_5 hP hIntermediateFieldEq_12
    set m := Multiset.card (f.map (Int.castRingHom ℂ)).roots with hm
    set n := Multiset.card (g.map (Int.castRingHom ℂ)).roots with hn
    have hmkImpl : m ≤ k := by omega
    have hnk : n ≤ k := by omega
    set Mf := (f.map (Int.castRingHom ℂ)).mahlerMeasure with castRingHomMahlerMeasure_2
    set AbsNatAbsMaxNoIndexClass := (g.map (Int.castRingHom ℂ)).mahlerMeasure with castRingHomMahlerMeasure_3
    have hprodA := prodBound_49 haF
      (fun α => ‖(g.map (Int.castRingHom ℂ)).eval α‖)
      (fun α => (2 ^ n * AbsNatAbsMaxNoIndexClass) * max 1 ‖α‖ ^ n) ‖a - b‖
      (fun _ _ => norm_nonneg _)
      (fun α _ => (evalLeMultiset _ α).trans_eq (by ring))
      ((evalLeMultiset_2 _ a hbG).trans_eq (by ring))
    rw [maxEqMultiset, ← hm] at hprodA
    have hF0 : 0 ≤ ((f.map (Int.castRingHom ℂ)).roots.map
        fun α => ‖(g.map (Int.castRingHom ℂ)).eval α‖).prod :=
      Multiset.prod_nonneg fun _ hy => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg _
    have e1 : ((2 : ℝ) ^ n) ^ m ≤ 2 ^ (k ^ 2) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have e2 : AbsNatAbsMaxNoIndexClass ^ m * Mf ^ n ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k := by
      calc AbsNatAbsMaxNoIndexClass ^ m * Mf ^ n ≤ AbsNatAbsMaxNoIndexClass ^ k * Mf ^ k :=
            mul_le_mul (pow_le_pow_right₀ hMg hmkImpl) (pow_le_pow_right₀ hMf hnk) (pow_nonneg hCastRingHomEqZeroLeOne _)
              (pow_nonneg hCastRingHomEqZeroLeOne_2 _)
        _ = (Mf * AbsNatAbsMaxNoIndexClass) ^ k := by ring
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hCastRingHomEqZeroLeOne hCastRingHomEqZeroLeOne_2) hCastRingHomBound k
    have key : 1 ≤ ‖a - b‖ ^ 1 * 2 ^ (k ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (1 * k) := by
      calc (1 : ℝ) ≤ _ := h1
        _ ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ n *
              (‖a - b‖ * ((2 ^ n * AbsNatAbsMaxNoIndexClass) ^ m *
                ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod ^ n)) := by
            rw [← rangeConst]
            exact mul_le_mul_of_nonneg_left hprodA (by positivity)
        _ = ‖a - b‖ * ((2 ^ n) ^ m * (AbsNatAbsMaxNoIndexClass ^ m * (‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ *
              ((f.map (Int.castRingHom ℂ)).roots.map fun α => max 1 ‖α‖).prod) ^ n)) := by ring
        _ = ‖a - b‖ * ((2 ^ n) ^ m * (AbsNatAbsMaxNoIndexClass ^ m * Mf ^ n)) := by rw [hlc]
        _ ≤ ‖a - b‖ * (2 ^ (k ^ 2) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact mul_le_mul e1 e2 (mul_nonneg (pow_nonneg hCastRingHomEqZeroLeOne_2 _) (pow_nonneg hCastRingHomEqZeroLeOne _)) (by positivity)
        _ = _ := by ring
    exact expLeD (norm_nonneg _) hMLeP k 1 le_rfl key
end Arithmetic.Roth.Subspace
end
end

/- P.M52458 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明relativeLogHeight至少为一。 -/
theorem relativeLogHeightCons_2 {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight x := by
  unfold relativeLogHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w x := fun w => by
    unfold infiniteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm v x := fun v => by
    unfold finiteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)
/-- 化简后证明formHeight非负。 -/
theorem formHeightNonneg {n : ℕ} (α : Fin n → K) : 0 ≤ formHeight α := by
  unfold formHeight affHt
  exact div_nonneg (Real.log_nonneg (relativeLogHeightCons_2 _ 0 (by simp))) (Nat.cast_nonneg _)
/-- 改写后证明对数非负。 -/
theorem logNonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h
/-- 改写后证明arithmeticRoth_4至少为一。 -/
theorem oneBound_181 {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ arithmeticRoth_4 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold arithmeticRoth_4
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1
/-- 由线性关系推出该结论。 -/
theorem unfoldLogNonneg : NumFieldFormHeightCond :=
  ⟨fun F _ _ _ α => ⟨formHeightNonneg α, by
      unfold formHeightLog
      linarith [logNonneg (K := F)]⟩,
    fun _ x hx => oneBound_181 x hx⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M26198 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明和式至少为一。 -/
theorem infiniteNormCons (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold infiniteNorm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp
/-- 化简后证明和式至少为一。 -/
theorem finiteNormCons (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold finiteNorm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp
/-- 由h1推出和式至少为一。 -/
theorem relativeLogHeightCons {m : ℕ} (l : Fin m → F) : 1 ≤ relativeLogHeight (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold relativeLogHeight
  have h1 : 1 ≤ ∏ w : InfinitePlace F, infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormCons w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => finiteNormCons v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2
/-- 分情形证明和式为一。 -/
theorem oneEq_238 (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    infiniteNorm w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (infiniteNormCons w _)
  unfold infiniteNorm
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]
/-- 分情形证明和式为一。 -/
theorem oneEq_323 (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    finiteNorm v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (finiteNormCons v _)
  unfold finiteNorm
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]
/-- 化简后证明formHeight为零。 -/
theorem formHeightEqHeight {m : ℕ} (j : Fin m) : formHeight (Pi.single j 1 : Fin m → F) = 0 := by
  unfold formHeight affHt relativeLogHeight
  simp [oneEq_238, oneEq_323]
/-- 改写后证明listHeight恒等式。 -/
theorem listHeightEqFormHeight {n : ℕ} (α : Fin n → F) : listHeight (consSingle_2 α) = formHeight α := by
  unfold listHeight
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [consSingle_2]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [consSingle_2]
  · simp only [consSingle_2, Fin.cons_succ]
    rw [formHeightEqHeight]
    exact formHeightNonneg α
/-- 改写后证明listHeightLog_2恒等式。 -/
theorem unfoldEqAux_33 {n : ℕ} (α : Fin n → F) : listHeightLog_2 (consSingle_2 α) = formHeightLog α := by
  unfold listHeightLog_2 formHeightLog
  rw [listHeightEqFormHeight]
/-- 化简后证明consSingle_2恒等式。 -/
theorem consSingleEq {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    consSingle_2 α (succAux_6 i₀ i₀) = α := by
  simp [consSingle_2, succAux_6]
/-- 化简后证明consSingle_2恒等式。 -/
theorem singleEq_145 {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    consSingle_2 α (succAux_6 i₀ i) = Pi.single i 1 := by
  simp [consSingle_2, succAux_6, h]
/-- 分情形证明LinearIndependent。 -/
theorem linearIndependentGt_16 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => consSingle_2 α (succAux_6 i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * consSingle_2 α (succAux_6 i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * consSingle_2 α (succAux_6 i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, consSingleEq]
      · intro i _ hi
        rw [singleEq_145 α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * consSingle_2 α (succAux_6 i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, singleEq_145 α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases hk0Aux : k = i₀
        · rw [hk0Aux, hc0, zero_mul]
        · rw [singleEq_145 α hk0Aux, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1
/-- 改写后证明和式恒等式。 -/
theorem mulEq_1341 (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn
/-- 由le_ciSup推出arithmeticRoth_4的上界。 -/
theorem unfoldLeCiSupLe_2 {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ arithmeticRoth_4 x := by
  unfold arithmeticRoth_4
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i
/-- 逐步推得和式的上界。 -/
theorem sumBound_213 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (consSingle_2 α (succAux_6 i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * arithmeticRoth_4 x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [consSingleEq]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (consSingle_2 α (succAux_6 i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, arithmeticRoth_4 x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [singleEq_145 α (Finset.ne_of_mem_erase hi), mulEq_1341,
          Complex.norm_intCast]
        exact unfoldLeCiSupLe_2 x i
    _ = arithmeticRoth_4 x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
/-- 由i₀推出该结论。 -/
theorem unfoldEqSumBound : NumFieldLinearIndependent_6 := fun _ _ _ _ α i₀ h =>
  ⟨linearIndependentGt_16 α i₀ h, unfoldEqAux_33 α, fun σ x => sumBound_213 α i₀ σ x⟩
end Arithmetic.Roth.Subspace
end
end

/- P.M31977 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 逐点定义consSingle。 -/
def consSingle {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)
/-- 逐点定义consRound。 -/
def consRound {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))
/-- 要求LinearIndependent等条件同时成立。 -/
def NumFieldLinearIndependent_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => consSingle α (id i)) ∧ listHeightLog_2 (consSingle α) ≤ formHeightLog α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α (id i) j) *
          (consRound σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, roundAux (q * σ (α i))
/-- 要求arithmeticRoth_4的上界。 -/
def NumFieldConsRoundCond : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    arithmeticRoth_4 (consRound σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) * |(q : ℝ)|
/-- 要求对数的上界。 -/
def NumFieldLinearIndependent_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (formHeight α + Real.log (2 * arithmeticRoth_4 (consRound σ α q))))) ≤
        roundAux (q * σ (α i))
/-- 要求对数的上界。 -/
def NumFieldLinearIndependent_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ consRound σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (arithmeticRoth_4 y) +
        (Module.finrank ℚ F : ℝ) * (formHeight α + Real.log (((n : ℝ) + 1) * arithmeticRoth_4 y))
/-- 定义arithmeticRoth_47的取值规则。 -/
def arithmeticRoth_47 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))
end Arithmetic.Roth.Subspace
end
end

/- P.M36319 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 要求formHeight等条件同时成立。 -/
def NumFieldFormHeightCond_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ a b : K, formHeight ![a * b] ≤ formHeight ![a] + formHeight ![b]) ∧
    (∀ (a : K) (i : ℤ), a ≠ 0 → formHeight ![a ^ i] = |(i : ℝ)| * formHeight ![a]) ∧
    (∀ a b : K, formHeight ![a + b] ≤ formHeight ![a] + formHeight ![b] + Real.log 2) ∧
    (∀ (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 → formHeight ![x i / x j] ≤ affHt x) ∧
    (∀ a : K, a ≠ 0 → (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight ![a])
/-- 要求所需的I存在。 -/
def CardCond_42 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (y : Fin k → K), ∑ i, y i = 0 → y ≠ 0 →
    ∃ I : Finset (Fin k), 2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧
      ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0
/-- 取该量为logRadical ![1, u, v]。 -/
def instIsUltrametricDistMat {K : Type} [Field K] [NumberField K] (u v : K) : ℝ := logRadical ![1, u, v]
/-- 逐点定义rangeSup。 -/
def rangeSup (A : ℕ → ℕ → ℕ → ℕ) (k d : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0
/-- 要求所需的m存在。 -/
def NumFieldFinrankCond_266 (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (k : ℕ) (u v : K), u ≠ 0 → v ≠ 0 → ∀ (e : Fin k → ℤ × ℤ), Function.Injective e →
    ∀ c : Fin k → K, c ≠ 0 → ∑ m, c m * u ^ (e m).1 * v ^ (e m).2 = 0 →
      ∃ m m', m ≠ m' ∧
        formHeight ![u ^ ((e m).1 - (e m').1) * v ^ ((e m).2 - (e m').2)] ≤
          ((k : ℝ) ^ 2 / 2) * instIsUltrametricDistMat u v + ((k : ℝ) ^ 3 + 1) * affHt c +
            rangeSup A k d * (1 + Real.log |(discr K : ℝ)|)
/-- 要求该结论。 -/
def ComputableCondCond_25 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, ManyTermAbcWith A → NumFieldFinrankCond_266 A
end Arithmetic.Roth.Subspace
end
end

/- P.M62835 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 逐点验证FinitePlace。 -/
theorem finitePlaceFiniteNorm_3 {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (finiteNormCons v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one
/-- 由hR推出formHeight的上界。 -/
theorem formHeightBound_2 {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) ≤ infiniteNorm w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) ≤ finiteNorm v (Fin.cons 1 α : Fin (k + 1) → F)) :
    formHeight l ≤ formHeight α := by
  have hR : relativeLogHeight (Fin.cons 1 l : Fin (m + 1) → F) ≤ relativeLogHeight (Fin.cons 1 α : Fin (k + 1) → F) := by
    unfold relativeLogHeight
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (infiniteNormCons w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (infiniteNormCons w l)) (hI w) _)
    · exact finprod_le_finprod₀ (finitePlaceFiniteNorm_3 l)
        (fun v => zero_le_one.trans (finiteNormCons v l))
        (finitePlaceFiniteNorm_3 α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (finiteNormCons v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (infiniteNormCons w α)) _
  unfold formHeight affHt
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (relativeLogHeightCons l)) hR) (Nat.cast_nonneg _)
/-- 分情形证明上确界的上界。 -/
theorem consConsSingle (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (consSingle α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have honeA : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using honeA
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [consSingle])
    · by_cases hj : j = i
      · subst hj
        simpa [consSingle] using hm.trans honeA
      · simpa [consSingle, Pi.single_apply, hj] using h0.trans honeA
/-- 由多项式不等式推出至多为一。 -/
theorem oneBound_374 {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]
/-- 化简后证明formHeight的上界。 -/
theorem formHeightBound_8 {n : ℕ} (α : Fin n → F) (i : Fin n) :
    formHeight (consSingle α i.succ) ≤ formHeight α := by
  refine formHeightBound_2 _ _ (fun w => ?_) (fun v => ?_)
  · exact consConsSingle (fun y => w y) (by simp) (oneBound_374 w) (by simp) α i
  · exact consConsSingle (fun y => v y) (by simp) (oneBound_374 v) (by simp) α i
/-- 改写后证明listHeight的上界。 -/
theorem listHeightLeFormHeight {n : ℕ} (α : Fin n → F) : listHeight (consSingle α) ≤ formHeight α := by
  unfold listHeight
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : consSingle α 0 = Pi.single 0 1 := by simp [consSingle]
    rw [h0, formHeightEqHeight]
    exact formHeightNonneg α
  · exact formHeightBound_8 α i
/-- 由线性关系推出listHeightLog_2的上界。 -/
theorem consSingleBound {n : ℕ} (α : Fin n → F) : listHeightLog_2 (consSingle α) ≤ formHeightLog α := by
  unfold listHeightLog_2 formHeightLog
  linarith [listHeightLeFormHeight α]
/-- 改写后证明LinearIndependent。 -/
theorem linearIndependentGtConsSingle {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => consSingle α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * consSingle α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [consSingle, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [consSingle, hs] using h
  intro r
  exact Fin.cases h0 hs r
/-- 改写后证明和式恒等式。 -/
theorem ofRealHomEq_2 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α 0 j) * (consRound σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [consSingle, consRound]
/-- 整理多项式得和式恒等式。 -/
theorem ofRealHomEqRound (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α i.succ j) * (consRound σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (consSingle α i.succ j.succ) *
      (consRound σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [consSingle, consRound]
    · intro j _ hj
      simp [consSingle, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [consSingle, consRound, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring
/-- 改写后证明和式恒等式。 -/
theorem ofRealHomEqRound_2 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α (id i) j) *
        (consRound σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, roundAux (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [ofRealHomEq_2, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofRealHomEqRound, Complex.norm_real, Real.norm_eq_abs, roundAux]
/-- 由consSingleBound推出该结论。 -/
theorem arithmeticRoth_89 : NumFieldLinearIndependent_3 := fun _ _ _ _ α σ q =>
  ⟨linearIndependentGtConsSingle α, consSingleBound α, ofRealHomEqRound_2 σ α q⟩
end Arithmetic.Roth.Subspace
end
end
