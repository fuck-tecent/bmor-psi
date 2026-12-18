import Conjectures.Goldbach.AlreadFieldsFixed.EffectivePointCounts

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 比较数域的混合嵌入与实格的余体积，利用行列式估计有序参数的乘积。 -/

/- P.M54040 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.One (lead)
open Arithmetic.AllDegreesForm (cfAux_2 NumFieldAbcStatementCond)
open AbcStatement (ht)
open Fintype (card)
section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}
/-- 由FinitePlace构造addSubgroupAux_7。 -/
def addSubgroupAux_7 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}
/-- 用上确界定义infinitePlaceAux_2。 -/
def infinitePlaceAux_2 (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)
/-- 要求Function.Injective等条件同时成立。 -/
def InjectiveMulVecCond (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)
/-- 要求C.det不等。 -/
def DetAddSubgroupCond (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ addSubgroupAux_7 V Φ ∧ ∀ a ∈ addSubgroupAux_7 V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      infinitePlaceAux_2 V (fun i => C i k) ≤ infinitePlaceAux_2 V a
end Defs
/-- 要求所需的N存在。 -/
def NumFieldMatrixCond_7 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ addSubgroupAux_7 V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)
/-- 要求addSubgroupAux_7。 -/
def NumFieldMatrixCond_56 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond V Φ S →
  ∀ R : ℝ, {a | a ∈ addSubgroupAux_7 V Φ ∧ infinitePlaceAux_2 V a ≤ R}.Finite
/-- 要求所需的C存在。 -/
def NumFieldMatrixCond_53 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond V Φ S → ∃ C, DetAddSubgroupCond V Φ C
/-- 要求InfinitePlace等条件同时成立。 -/
def NumFieldMatrixCond_13 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ infinitePlaceAux_2 V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < infinitePlaceAux_2 V a)
/-- 要求Monotone。 -/
def NumFieldMatrixCond_21 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), DetAddSubgroupCond V Φ C →
  Monotone fun k => infinitePlaceAux_2 V (fun i => C i k)
/-- 要求infinitePlaceAux_2的上界。 -/
def NumFieldMatrixCond_39 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond V Φ S → ∀ C, DetAddSubgroupCond V Φ C → ∀ k,
  infinitePlaceAux_2 V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * cfAux_2 F)
/-- 要求和式的上界。 -/
def NumFieldMatrixCond_14 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond V Φ S → ∀ C, DetAddSubgroupCond V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (infinitePlaceAux_2 V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfAux_2 F)
/-- 要求该结论。 -/
def ArithFixedDegreeCond_5 : Prop := NumFieldMatrixCond_7 → NumFieldMatrixCond_56
/-- 要求该结论。 -/
def ArithFixedDegreeCond_11 : Prop := NumFieldMatrixCond_56 → NumFieldMatrixCond_53
/-- 要求该结论。 -/
def ArithFixedDegreeCond_15 : Prop := NumFieldAbcStatementCond → NumFieldMatrixCond_39
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.AllDegreesForm (cfAux_2)
open Arithmetic.Roth.Subspace (mvPolyIdeal)
open Fintype (card)
open scoped Classical
section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}
/-- 由submatrix构造matrixAux_306。 -/
def matrixAux_306 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)
/-- 要求属于addSubgroupAux_7。 -/
def SingleSubmodCond_3 (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ addSubgroupAux_7 M Φ ∧ ∀ a ∈ addSubgroupAux_7 M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      infinitePlaceAux_2 M (Pi.single k 1) ≤ infinitePlaceAux_2 M a
/-- 用上确界定义infinitePlaceAux_3。 -/
def infinitePlaceAux_3 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (r : Fin n), w ((G w *ᵥ z) r)
/-- 定义mixedEmbeddingIndex的取值规则。 -/
def mixedEmbeddingIndex : mixedEmbedding.index F → InfinitePlace F
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1
variable (F n) in
/-- 由carrier构造addSubgroupAux_13。 -/
def addSubgroupAux_13 : AddSubgroup (Fin n → F) :=
  { carrier := {a | ∀ k, IsIntegral ℤ (a k)}
  , add_mem' ha hb k := (ha k).add (hb k)
    zero_mem' _ := isIntegral_zero
    neg_mem' ha k := (ha k).neg }
/-- 定义defsAux的取值规则。 -/
def defsAux (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) : Set (Fin n → F) :=
  {a | (∀ w ∈ T, ∀ l, w (((Φ w * M) *ᵥ a) l) ≤ 1) ∧ ∀ w ∉ T, ∀ k, w (a k) ≤ 1}
end Defs
/-- 要求AddSubgroup等条件同时成立。 -/
def NumFieldMatrixCond_16 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)),
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = addSubgroupAux_7 M Φ) ∧
    ∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = defsAux M Φ T
/-- 要求InjectiveMulVecCond等条件同时成立。 -/
def NumFieldMatrixCond_25 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond V Φ S → ∀ C, DetAddSubgroupCond V Φ C →
  ∀ j : Fin (s + 1), InjectiveMulVecCond (matrixAux_306 V C j) Φ S ∧ SingleSubmodCond_3 (matrixAux_306 V C j) Φ ∧
    ∀ k : Fin j, infinitePlaceAux_2 (matrixAux_306 V C j) (Pi.single k 1) =
      infinitePlaceAux_2 V (fun i => C i (Fin.castLE j.is_le k))
/-- 要求对数的上界。 -/
def NumFieldMatrixCond_43 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond M Φ S → SingleSubmodCond_3 M Φ →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) (τ : Fin n → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k, Real.log (infinitePlaceAux_2 M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfAux_2 F)
/-- 要求所需的τ存在。 -/
def MatrixInjectiveCond : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι] (n : ℕ)
  (M : Matrix ι (Fin n) L), Function.Injective M.mulVec →
  ∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0
/-- 要求所需的τ存在。 -/
def AbsValMatrixCond_5 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι]
  (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L),
  (∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0) → ∃ τ : Fin n → ι,
    (M.submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w (M.submatrix τ' id).det ≤ w (M.submatrix τ id).det) ∧
    ∀ l, ∃ c : Fin n → L, (∀ r, w (c r) ≤ 1) ∧ ∀ k, M l k = ∑ r, c r * M (τ r) k
/-- 要求所需的Ψ存在。 -/
def NumFieldInfinitePlaceCond_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixedEmbeddingIndex p = w → |(Ψ *ᵥ mvPolyIdeal F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ
/-- 要求乘积的上界。 -/
def NumFieldInfinitePlaceCond_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ infinitePlaceAux_3 G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = mvPolyIdeal F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L
/-- 要求所需的L存在。 -/
def NumFieldMatrixCond_51 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCond M Φ S → (∀ k, Pi.single k 1 ∈ addSubgroupAux_7 M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ addSubgroupAux_7 M Φ, y = mvPolyIdeal F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)
/-- 要求所需的L存在。 -/
def NumFieldAddSubgroupCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → addSubgroupAux_13 F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = mvPolyIdeal F n z) ∧
    ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L *
      ((addSubgroupAux_13 F n).addSubgroupOf Λ).index ≤
      Real.sqrt |(NumberField.discr F : ℝ)| ^ n
/-- 要求指数的上界。 -/
def NumFieldMatrixCond_17 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (G : AddSubgroup (Fin n → F)) (w : FinitePlace F) (o : ℝ),
  (G : Set (Fin n → F)) = defsAux M Φ {w} → Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) →
  (∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o)) →
  Real.exp (-o) ≤ ((addSubgroupAux_13 F n).addSubgroupOf G).index
/-- 要求乘积的上界。 -/
def NumFieldMatrixCond_20 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)) (w : FinitePlace F) (G₁ G₂ G₃ : AddSubgroup (Fin n → F)),
  w ∉ T → (∀ v ∈ insert w T, ∀ i l, v ((Φ v * M) i l) ≤ 1) →
  (G₁ : Set (Fin n → F)) = defsAux M Φ T → (G₂ : Set (Fin n → F)) = defsAux M Φ {w} →
  (G₃ : Set (Fin n → F)) = defsAux M Φ (insert w T) →
  ((addSubgroupAux_13 F n).addSubgroupOf G₃).index ≠ 0 →
  ((addSubgroupAux_13 F n).addSubgroupOf G₁).index * ((addSubgroupAux_13 F n).addSubgroupOf G₂).index ≤
    ((addSubgroupAux_13 F n).addSubgroupOf G₃).index
/-- 要求addSubgroupAux_13的上界。 -/
def NumFieldMatrixCond_18 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S T : Finset (FinitePlace F)) (G G' : AddSubgroup (Fin n → F)),
  InjectiveMulVecCond M Φ S → (∀ k, Pi.single k 1 ∈ addSubgroupAux_7 M Φ) →
  (G : Set (Fin n → F)) = addSubgroupAux_7 M Φ → (G' : Set (Fin n → F)) = defsAux M Φ T →
  addSubgroupAux_13 F n ≤ G' ∧ G' ≤ G ∧ ((addSubgroupAux_13 F n).addSubgroupOf G).index ≠ 0
/-- 要求对数的上界。 -/
def NumFieldLogCond_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * cfAux_2 F)
/-- 要求该结论。 -/
def ArithFixedDegreeCond_45 : Prop := NumFieldMatrixCond_25 → NumFieldMatrixCond_43 → NumFieldMatrixCond_14
/-- 要求该结论。 -/
def ArithFixedDegreeCond_48 : Prop := NumFieldMatrixCond_13 → MatrixInjectiveCond → AbsValMatrixCond_5 → NumFieldInfinitePlaceCond_30 →
  NumFieldMatrixCond_51 → NumFieldLogCond_18 → NumFieldMatrixCond_43
/-- 要求该结论。 -/
def ArithFixedDegreeCond_23 : Prop := NumFieldInfinitePlaceCond_19 → NumFieldInfinitePlaceCond_30
/-- 要求该结论。 -/
def ArithFixedDegreeCond_35 : Prop := NumFieldMatrixCond_7 → NumFieldMatrixCond_16 →
  NumFieldMatrixCond_18 → NumFieldMatrixCond_17 → NumFieldMatrixCond_20 → NumFieldAddSubgroupCond →
  NumFieldMatrixCond_51
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.Roth.Subspace (mvPolyIdeal)
open scoped Classical
section Defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (n) in
/-- 由carrier构造addSubgroupAux_17。 -/
def addSubgroupAux_17 (w : FinitePlace F) : AddSubgroup (Fin n → F) :=
  { carrier := {a | ∀ k, w (a k) ≤ 1}
  , add_mem' ha hb k := (FinitePlace.add_le w _ _).trans (max_le (ha k) (hb k))
    zero_mem' k := by simp
    neg_mem' ha k := by simpa using ha k }
/-- 由addSubgroupAux_17构造addSubgroupAux_19。 -/
def addSubgroupAux_19 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : AddSubgroup (Fin n → F) :=
  (addSubgroupAux_17 n w).comap (Matrix.mulVecLin B).toAddMonoidHom
/-- 由addSubgroupAux_17构造equivFinInfinitePlace。 -/
def equivFinInfinitePlace (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  ((addSubgroupAux_17 n w).addSubgroupOf (addSubgroupAux_19 w B)).index
/-- 要求两项条件等条件同时成立。 -/
def DetCond_4 (w : FinitePlace F) (U : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i k, w (U i k) ≤ 1) ∧ w U.det = 1
/-- 逐点定义matrixAux_251。 -/
def matrixAux_251 (d : F) (B : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0 : Fin (n + 1) → F)
    (fun i => (Fin.cons 0 (B i) : Fin (n + 1) → F)))
end Defs
/-- 要求所需的a存在。 -/
def NumFieldFinitePlaceCond_16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (x : F), ∃ a : F, w (x - a) ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1
/-- 要求两项恒等式。 -/
def NumFieldFinitePlaceCond_20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (d : F), d ≠ 0 → w d ≤ 1 → (equivFinInfinitePlace w !![d] : ℝ) = (w d)⁻¹
/-- 要求乘积恒等式。 -/
def NumFieldFinitePlaceCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), DetCond_4 w U →
  equivFinInfinitePlace w (U * B) = equivFinInfinitePlace w B ∧ equivFinInfinitePlace w (B * U) = equivFinInfinitePlace w B
/-- 要求matrixAux_251恒等式。 -/
def NumFieldFinitePlaceCond_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  equivFinInfinitePlace w (matrixAux_251 d B) = equivFinInfinitePlace w !![d] * equivFinInfinitePlace w B
/-- 要求所需的U存在。 -/
def CharZeroMvPolyCond_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    DetCond_4 w U ∧ DetCond_4 w V ∧ U * B * V = matrixAux_251 d B' ∧
      ∀ i k, w (B' i k) ≤ 1
/-- 要求B.det恒等式。 -/
def NumFieldFinitePlaceCond_51 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (equivFinInfinitePlace w B : ℝ) = (w B.det)⁻¹
/-- 要求B.det的上界。 -/
def NumFieldMatrixCond_49 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (B : Matrix (Fin n) (Fin n) F) (w : FinitePlace F) (G : AddSubgroup (Fin n → F)),
  (G : Set (Fin n → F)) = {a | (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1} →
  B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (w B.det)⁻¹ ≤ ((addSubgroupAux_13 F n).addSubgroupOf G).index
/-- 要求所需的τ存在。 -/
def NumFieldMatrixCond_48 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (w : FinitePlace F), Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) → ∃ τ : Fin n → ι,
    ((Φ w * M).submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w ((Φ w * M).submatrix τ' id).det ≤ w ((Φ w * M).submatrix τ id).det) ∧
    defsAux M Φ {w} =
      {a | (∀ r, w (((Φ w * M).submatrix τ id *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1}
/-- 要求所需的Ψ存在。 -/
def NumFieldInfinitePlaceCond_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ((∀ w, (G w).det ≠ 0) → Ψ.det ≠ 0) ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixedEmbeddingIndex p = w → |(Ψ *ᵥ mvPolyIdeal F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ
/-- 要求该结论。 -/
def ArithFixedDegreeCond_49 : Prop := NumFieldInfinitePlaceCond_27 → NumFieldInfinitePlaceCond_30
/-- 要求该结论。 -/
def ArithFixedDegreeCond_25 : Prop := NumFieldFinitePlaceCond_20 → NumFieldFinitePlaceCond_17 → NumFieldFinitePlaceCond_15 →
  CharZeroMvPolyCond_14 → NumFieldFinitePlaceCond_51
/-- 要求该结论。 -/
def ArithFixedDegreeCond_24 : Prop := NumFieldFinitePlaceCond_16 → NumFieldFinitePlaceCond_51 → NumFieldMatrixCond_49
/-- 要求该结论。 -/
def ArithFixedDegreeCond_20 : Prop := MatrixInjectiveCond → AbsValMatrixCond_5 → NumFieldMatrixCond_48
/-- 要求该结论。 -/
def ArithFixedDegreeCond_19 : Prop := NumFieldMatrixCond_48 → NumFieldMatrixCond_49 → NumFieldMatrixCond_17
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由hBallMembership推出该结论。 -/
theorem arithmeticFixedDegree_13 (hA : NumFieldFinitePlaceCond_16) (hP : NumFieldFinitePlaceCond_20)
    (hU : NumFieldFinitePlaceCond_17) (hB : NumFieldFinitePlaceCond_15) (hE : CharZeroMvPolyCond_14)
    (loc62 : ArithFixedDegreeCond_25) (hSqImpl : ArithFixedDegreeCond_24) (hIM : MatrixInjectiveCond)
    (subfieldInvFun : AbsValMatrixCond_5) (hBoundaryEqCanonicalHeights : ArithFixedDegreeCond_20) (hBallMembership : ArithFixedDegreeCond_19) :
    NumFieldMatrixCond_17 :=
  hBallMembership (hBoundaryEqCanonicalHeights hIM subfieldInvFun) (hSqImpl hA (loc62 hP hU hB hE))
/-- 由hB推出该结论。 -/
theorem arithmeticFixedDegree_20 (hF : NumFieldInfinitePlaceCond_27) (hB : ArithFixedDegreeCond_49) :
    ArithFixedDegreeCond_23 :=
  fun _ => hB hF
end Arithmetic.FixedDegree
end

/- P.M95267 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.AllDegreesForm (cfAux_2 logRootDiscr)
open Arithmetic.Roth.Subspace (mvPolyIdeal)
open Fintype (card)
open scoped Classical
namespace ArithFixedDegreeCond_48
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {n : ℕ}
/-- 由线性关系推出cfAux_2非负。 -/
theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h1 := Real.log_nonneg hd
  have h2 := div_nonneg (Real.log_nonneg hD) (by positivity : (0 : ℝ) ≤ finrank ℚ F)
  simp only [Arithmetic.AllDegreesForm.cfAux_2, Arithmetic.AllDegreesForm.logRootDiscr]
  linarith
omit [NumberField F] [Fintype ι] [DecidableEq ι] in
/-- 由iSup_nonneg推出infinitePlaceAux_2非负。 -/
theorem valueNonneg_269 (M : Matrix ι (Fin n) F) (z : Fin n → F) : 0 ≤ infinitePlaceAux_2 M z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg w.1 _
omit [NumberField F] in
/-- 由iSup_nonneg推出infinitePlaceAux_3非负。 -/
theorem infinitePlaceNonneg_3 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) :
    0 ≤ infinitePlaceAux_3 G z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg w.1 _
/-- 由le_ciSup推出infinitePlaceAux_3的上界。 -/
theorem infinitePlaceBound_2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F)
    (w : InfinitePlace F) (r : Fin n) : w ((G w *ᵥ z) r) ≤ infinitePlaceAux_3 G z :=
  (le_ciSup (f := fun r => w ((G w *ᵥ z) r)) (Finite.bddAbove_range _) r).trans
    (le_ciSup (f := fun w => ⨆ r, w ((G w *ᵥ z) r)) (Finite.bddAbove_range _) w)
omit [NumberField F] [Fintype ι] [DecidableEq ι] in
/-- 由Real.iSup_le推出infinitePlaceAux_3的上界。 -/
theorem infinitePlaceBound_3 (M : Matrix ι (Fin n) F) (τ : InfinitePlace F → Fin n → ι)
    (z : Fin n → F) (hb : ∀ (w : InfinitePlace F) l, w ((M *ᵥ z) l) ≤ infinitePlaceAux_2 M z) :
    infinitePlaceAux_3 (fun w => M.submatrix (τ w) id) z ≤ infinitePlaceAux_2 M z :=
  Real.iSup_le (fun w => Real.iSup_le (fun r => hb w (τ w r)) (valueNonneg_269 M z))
    (valueNonneg_269 M z)
omit [Fintype ι] [DecidableEq ι] in
/-- 整理多项式得infinitePlaceAux_2的上界。 -/
theorem infinitePlaceBound_5 (M : Matrix ι (Fin n) F) (τ : InfinitePlace F → Fin n → ι)
    (hc : ∀ (w : InfinitePlace F) l, ∃ c : Fin n → F, (∀ r, w.1 (c r) ≤ 1) ∧
      ∀ k, M l k = ∑ r, c r * M (τ w r) k) (z : Fin n → F) :
    infinitePlaceAux_2 M z ≤ n * infinitePlaceAux_3 (fun w => M.submatrix (τ w) id) z := by
  have h0 : 0 ≤ (n : ℝ) * infinitePlaceAux_3 (fun w => M.submatrix (τ w) id) z :=
    mul_nonneg (Nat.cast_nonneg _) (infinitePlaceNonneg_3 _ z)
  refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) h0) h0
  obtain ⟨c, hc1, hcM⟩ := hc w l
  have key : (M *ᵥ z) l = ∑ r, c r * ((M.submatrix (τ w) id) *ᵥ z) r := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, hcM, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
  calc w ((M *ᵥ z) l) = w.1 (∑ r, c r * ((M.submatrix (τ w) id) *ᵥ z) r) := by rw [key]; rfl
    _ ≤ ∑ r, w.1 (c r * ((M.submatrix (τ w) id) *ᵥ z) r) := AbsoluteValue.sum_le _ _ _
    _ ≤ ∑ _r : Fin n, infinitePlaceAux_3 (fun w => M.submatrix (τ w) id) z := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [AbsoluteValue.map_mul]
        have h1 := infinitePlaceBound_2 (fun w => M.submatrix (τ w) id) z w r
        have h2 : 0 ≤ w.1 (((M.submatrix (τ w) id) *ᵥ z) r) := AbsoluteValue.nonneg _ _
        calc w.1 (c r) * w.1 (((M.submatrix (τ w) id) *ᵥ z) r)
            ≤ 1 * w.1 (((M.submatrix (τ w) id) *ᵥ z) r) := mul_le_mul_of_nonneg_right (hc1 r) h2
          _ ≤ _ := by rw [one_mul]; exact h1
    _ = _ := by simp
/-- 改写后证明不属于Submodule.span。 -/
theorem singleSubmod_4 {k k' : Fin n} (h : k ≤ k') :
    (Pi.single k' 1 : Fin n → F) ∉
      Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' {j | j < k}) := by
  intro hmem
  have hle : Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' {j | j < k}) ≤
      LinearMap.ker (LinearMap.proj k' : (Fin n → F) →ₗ[F] F) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hNeA : k' ≠ j := (lt_of_lt_of_le hj h).ne'
    simp [hNeA]
  have := hle hmem
  simp at this
omit [DecidableEq ι] in
/-- 由线性关系推出对数的上界。 -/
theorem finrankLeInfinitePlace (M : Matrix ι (Fin 0) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ)
    (hT : ∀ w ∈ T, ∀ τ : Fin 0 → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w))
    (hI : ∀ (w : InfinitePlace F) (τ : Fin 0 → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) :
    finrank ℚ F * ∑ k, Real.log (infinitePlaceAux_2 M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfAux_2 F) := by
  have h1 : 0 ≤ ∑ w ∈ T, o w := Finset.sum_nonneg fun w hw => by
    have := hT w hw Fin.elim0
    rw [Matrix.det_isEmpty, map_one, Real.one_le_exp_iff] at this
    exact this
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * o' w := Finset.sum_nonneg fun w _ => by
    have := hI w Fin.elim0
    rw [Matrix.det_isEmpty, map_one, Real.one_le_exp_iff] at this
    exact mul_nonneg (Nat.cast_nonneg _) this
  have h3 : 0 ≤ (finrank ℚ F : ℝ) * (2 * (card ι + 1) ^ 2 * cfAux_2 F) := by
    have := valueNonneg_47 F
    positivity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  linarith
end ArithFixedDegreeCond_48
open ArithFixedDegreeCond_48 in
/-- 用反证法证明该结论。 -/
theorem eqZeroOrPosInjective : ArithFixedDegreeCond_48 := by
  intro modelCond_11 hx'UAux_2 localizationAux shift6 hOneEqBy realAux_64 F ι _ _ _ _ n M Φ S hS hU T o o' hT hI
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact finrankLeInfinitePlace M Φ T o o' hT hI
  have hinj := hS.1
  obtain ⟨τ₀, isSymm32⟩ := hx'UAux_2 F ι n M hinj
  have hInjectiveEqBy_17 : Function.Injective τ₀ := by
    intro r r' h
    by_contra hNeA
    exact isSymm32 (Matrix.det_zero_of_row_eq hNeA (by funext k; simp [h]))
  have hnm : n ≤ card ι := by simpa using Fintype.card_le_of_injective τ₀ hInjectiveEqBy_17
  choose τ hMatrixDistinct_4 _ hCardLeG using fun w : InfinitePlace F => localizationAux F ι w.1 n M ⟨τ₀, isSymm32⟩
  set G : InfinitePlace F → Matrix (Fin n) (Fin n) F := fun w => M.submatrix (τ w) id
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ k : Fin n, 0 < infinitePlaceAux_2 M (Pi.single k 1) := fun k =>
    (modelCond_11 F ι n M _).2 hinj (by intro h; simpa using congr_fun h k)
  set lam : Fin n → ℝ := fun k => infinitePlaceAux_2 M (Pi.single k 1) / n with hlam
  have hmono : Monotone lam := fun k k' h =>
    div_le_div_of_nonneg_right ((hU k).2 _ (hU k').1 (singleSubmod_4 h)) hnR.le
  have hLamNonneg_2 : ∀ k, 0 ≤ lam k := fun k => div_nonneg (valueNonneg_269 _ _) hnR.le
  have hAddSubgroupMembership_2 : ∀ k, ∀ z ∈ addSubgroupAux_7 M Φ,
      z ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {i | i < k}) →
      lam k ≤ infinitePlaceAux_3 G z := fun k z hz hns => by
    have h1 := (hU k).2 z hz hns
    have h2 := infinitePlaceBound_5 M τ hCardLeG z
    simp only [hlam]
    rw [div_le_iff₀ hnR]
    linarith
  obtain ⟨L, _, _, hL, hcov⟩ := hOneEqBy F ι n M Φ S hS (fun k => (hU k).1) T o hT
  have hlinAux : LinearIndependent F (fun k : Fin n => (Pi.single k 1 : Fin n → F)) := by
    convert (Pi.basisFun F (Fin n)).linearIndependent using 1
    funext k
    exact (Pi.basisFun_apply F (Fin n) k).symm
  have prodMulDistribHprod := shift6 F n (addSubgroupAux_7 M Φ) G (fun k => Pi.single k 1) lam L hn hMatrixDistinct_4 hlinAux
    hmono hLamNonneg_2 hAddSubgroupMembership_2 hL
  set c : ℝ := 2 * n * n * 2 ^ n with hc
  have hc0 : 0 < c := by positivity
  have hprodA : ∏ k, lam k / (2 * n * 2 ^ n) = (∏ k, infinitePlaceAux_2 M (Pi.single k 1)) / c ^ n := by
    have h : ∀ k, lam k / (2 * n * 2 ^ n) = infinitePlaceAux_2 M (Pi.single k 1) / c := fun k => by
      simp only [hlam, hc]
      rw [div_div]
      congr 1
      ring
    simp only [h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP : 0 < ∏ k, infinitePlaceAux_2 M (Pi.single k 1) := Finset.prod_pos fun k _ => hpos k
  have hdetAux : ∏ w : InfinitePlace F, w (G w).det ^ w.mult ≤
      Real.exp (∑ w : InfinitePlace F, w.mult * o' w) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _)
      fun w _ => ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) (hI w (τ w)) _
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.2 (discr_ne_zero F)
  have hD : 0 < Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w) := by positivity
  have hmainA : ((∏ k, infinitePlaceAux_2 M (Pi.single k 1)) / c ^ n) ^ finrank ℚ F ≤
      Real.exp (∑ w : InfinitePlace F, w.mult * o' w) *
        (Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)) := by
    rw [← hprodA]
    refine prodMulDistribHprod.trans ?_
    have hA : 0 ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult :=
      Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
    calc _ ≤ (∏ w : InfinitePlace F, w (G w).det ^ w.mult) *
          (Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)) :=
          mul_le_mul_of_nonneg_left hcov hA
      _ ≤ _ := mul_le_mul_of_nonneg_right hdetAux hD.le
  have diffExp := Real.log_le_log (pow_pos (div_pos hP (pow_pos hc0 _)) _) hmainA
  rw [Real.log_pow, Real.log_div hP.ne' (pow_pos hc0 _).ne', Real.log_pow,
    Real.log_prod (fun k _ => (hpos k).ne'), Real.log_mul (Real.exp_pos _).ne' hD.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    Real.log_pow, Real.log_sqrt (abs_nonneg _)] at diffExp
  have hErrBd := realAux_64 F n (card ι) hn hnm
  rw [← hc] at hErrBd
  have e1 : (finrank ℚ F : ℝ) * (∑ k, Real.log (infinitePlaceAux_2 M (Pi.single k 1)) - n * Real.log c) =
      finrank ℚ F * ∑ k, Real.log (infinitePlaceAux_2 M (Pi.single k 1)) -
        finrank ℚ F * n * Real.log c := by ring
  have e2 : (n : ℝ) * (Real.log |(discr F : ℝ)| / 2) = n / 2 * Real.log |(discr F : ℝ)| := by ring
  linarith
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix Finset MeasureTheory
open Arithmetic.Roth.Subspace (mvPolyIdeal)
open scoped Classical
namespace ArithFixedDegreeCond_23
section Box
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 由多项式不等式推出volume恒等式。 -/
theorem volumeEqTop (Ψ : Matrix ι ι ℝ) (hdetAux : Ψ.det = 0) (ρ : ι → ℝ)
    (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) = ⊤ := by
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetAux
  set s : Set (ι → ℝ) := Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have hopen : IsOpen s :=
    (isOpen_set_pi Set.finite_univ fun p _ => isOpen_Ioo).preimage
      (LinearMap.continuous_of_finiteDimensional _)
  have h0 : (0 : ι → ℝ) ∈ s := by
    simp only [hs, Set.mem_preimage, map_zero, Set.mem_pi, Set.mem_univ, Pi.zero_apply,
      Set.mem_Ioo, true_implies]
    exact fun p => ⟨neg_lt_zero.2 (hρ p), hρ p⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have submodZMod_125 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0Aux
  set u : ι → ℝ := (3 * δ / ‖v‖) • v with hu
  have hunImpl : ‖u‖ = 3 * δ := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ submodZMod_125]
  have hMatrixEq_35 : ∀ k : ℕ, Matrix.toLin' Ψ ((k : ℝ) • u) = 0 := by
    intro k
    rw [Matrix.toLin'_apply, hu, smul_smul, Matrix.mulVec_smul, hvAux, smul_zero]
  have hsub : (⋃ k : ℕ, Metric.ball ((k : ℝ) • u) δ) ⊆ s := by
    intro y hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
    have hy' : y - (k : ℝ) • u ∈ s := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
      exact hk)
    have he : Matrix.toLin' Ψ (y - (k : ℝ) • u) = Matrix.toLin' Ψ y := by
      rw [map_sub, hMatrixEq_35, sub_zero]
    simpa only [hs, Set.mem_preimage, he] using hy'
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Metric.ball ((k : ℝ) • u) δ) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, ← sub_smul, norm_smul, hunImpl, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith
  refine eq_top_mono (measure_mono hsub) ?_
  rw [measure_iUnion hdisj fun _ => measurableSet_ball]
  simp only [Measure.addHaar_ball_center]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (Metric.measure_ball_pos volume 0 hδ).ne'
/-- 用外延性验证Ψ.det非零。 -/
theorem detNeZero_32 (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ψ : Matrix ι ι ℝ) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(Ψ *ᵥ y) p| < ρ p) → y = 0) : Ψ.det ≠ 0 := by
  intro hdetAux
  set s : Set (ι → ℝ) := Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have hVolumeNeTop : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' Ψ)
  have hlt : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, volumeEqTop Ψ hdetAux ρ hρ]
    exact ENNReal.mul_lt_top hVolumeNeTop.lt_top (ENNReal.pow_lt_top (by simp))
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv hlt
  apply hx0
  have prodMulDistribHprod : ∀ p, |(Ψ *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 prodMulDistribHprod)
end Box
section Field
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
/-- 取matrixAux_658为(G w).map w.embedding。 -/
def matrixAux_658 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (w : InfinitePlace F) :
    Matrix (Fin n) (Fin n) ℂ :=
  (G w).map w.embedding
/-- 逐点定义equivPerm_16。 -/
def equivPerm_16 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F)
    (w : InfinitePlace F) : Equiv.Perm (Fin n) :=
  Classical.choose (Arithmetic.Roth.Subspace.eqZeroOrPosEquiv n (matrixAux_658 G w)
    fun i j => w.embedding (x i j))
/-- 改写后证明范数恒等式。 -/
theorem matrixEq_730 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (w : InfinitePlace F) (z : Fin n → F) (r : Fin n) :
    ‖(matrixAux_658 G w *ᵥ fun l => w.embedding (z l)) r‖ = w ((G w *ᵥ z) r) := by
  have h : (matrixAux_658 G w *ᵥ fun l => w.embedding (z l)) r = w.embedding ((G w *ᵥ z) r) := by
    simp only [matrixAux_658, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  rw [h, InfinitePlace.norm_embedding_eq]
/-- 用反证法证明所需的m存在。 -/
theorem submodLtLam (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (x : Fin n → Fin n → F) (hx : LinearIndependent F x) (lam : Fin n → ℝ) (hmono : Monotone lam)
    (hlam : ∀ k, 0 ≤ lam k) (z : Fin n → F) (hz0Aux : z ≠ 0)
    (prodMulDistribHprod : ∀ (w : InfinitePlace F) i, w ((G w *ᵥ z) (equivPerm_16 G x w i)) < lam i / (n * 2 ^ n)) :
    ∃ m : Fin n, z ∉ Submodule.span F (x '' {i | i < m}) ∧ infinitePlaceAux_3 G z < lam m := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hz0Aux (funext fun i => i.elim0)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let powInj : Module.Basis (Fin n) F (Fin n → F) :=
    basisOfLinearIndependentOfCardEqFinrank hx (by simp)
  have hbx : ⇑powInj = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := powInj.repr z with ht
  have ht0Aux : t ≠ 0 := fun h => hz0Aux (by
    have := powInj.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 ht0Aux
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have hTargetEqMapSource : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have hSubmodEqBy_8 : z ∉ Submodule.span F (x '' {i | i < m}) := by
    rw [← hbx, Module.Basis.mem_span_image]
    intro h
    exact lt_irrefl m (h (Finsupp.mem_support_iff.2 htm))
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have hzlImpl : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (powInj.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have hallAux : ∀ (w : InfinitePlace F) j, w ((G w *ᵥ z) j) < lam m := by
    intro w j
    set π := equivPerm_16 G x w with hπ
    have hspec := Classical.choose_spec (Arithmetic.Roth.Subspace.eqZeroOrPosEquiv n
      (matrixAux_658 G w) fun i j => w.embedding (x i j))
    set U := matrixAux_658 G w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzlImpl, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [hTargetEqMapSource i (Fin.lt_def.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, matrixEq_730]
      calc _ < lam i / (n * 2 ^ n) := prodMulDistribHprod w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono hi) hc.le
    have hclosedAux : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by simp only [Nat.lt_add_one, ↓reduceIte]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have hIsLtEq_2 := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left hclosedAux (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push Not at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self (hlam m) hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, matrixEq_730] at h
  refine ⟨m, hSubmodEqBy_8, ?_⟩
  unfold infinitePlaceAux_3
  obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace F =>
    ⨆ r : Fin n, w ((G w *ᵥ z) r))
  rw [← hw₀]
  obtain ⟨j₀, hMulLeAdd⟩ := exists_eq_ciSup_of_finite (f := fun r : Fin n => w₀ ((G w₀ *ᵥ z) r))
  rw [← hMulLeAdd]
  exact hallAux w₀ j₀
/-- 改写后证明基数恒等式。 -/
theorem cardEqFinrank_4 : Fintype.card (mixedEmbedding.index F) = Module.finrank ℚ F := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F),
    NumberField.mixedEmbedding.finrank (K := F)]
end Field
end ArithFixedDegreeCond_23
set_option maxHeartbeats 360000 in
open ArithFixedDegreeCond_23 in
/-- 用反证法证明该结论。 -/
theorem lamHmono : ArithFixedDegreeCond_23 := by
  intro hFLeM_2 F _ _ n Λ G x lam L _ _ hn hG hx hmono hlam hlowAux hL
  by_cases h0 : ∃ k, lam k = 0
  · obtain ⟨k, hk⟩ := h0
    have hp : ∏ k, lam k / (2 * n * 2 ^ n) = 0 := prod_eq_zero (mem_univ k) (by simp [hk])
    rw [hp, zero_pow Module.finrank_pos.ne']
    exact mul_nonneg (prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (ZLattice.covolume_pos L _).le
  push Not at h0
  have hpos : ∀ k, 0 < lam k := fun k => (hlam k).lt_of_ne (h0 k).symm
  set π := equivPerm_16 G x with hπ
  set G' : InfinitePlace F → Matrix (Fin n) (Fin n) F := fun w => (G w).submatrix (π w) id
    with hG'
  obtain ⟨Ψ, hEmbedding_3, hΨ⟩ := hFLeM_2 F n G'
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have hCeilPosEq : 0 < c0 := by positivity
  set ρ : mixedEmbedding.index F × Fin n → ℝ := fun p => lam p.2 / c0 with hρ
  have hDominantModulusEqLtOfLeOfNe : ∀ p, 0 < ρ p := fun p => div_pos (hpos _) hCeilPosEq
  have prodMulDistribHprod : ∀ y ∈ L, (∀ p, |(Ψ *ᵥ y) p| < ρ p) → y = 0 := by
    intro y hy hb
    obtain ⟨z, hEmbedding_2, rfl⟩ := hL y hy
    by_contra hy0
    have hz0Aux : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    obtain ⟨m, hm, hlt⟩ := submodLtLam G x hx lam hmono hlam z hz0Aux fun w i => by
      have h := hΨ z w i (lam i / c0) fun p _ => hb (p, i)
      have he : (G' w *ᵥ z) i = (G w *ᵥ z) (π w i) := rfl
      rw [he] at h
      calc _ < 2 * (lam i / c0) := h
        _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp
    exact absurd (hlowAux m z hEmbedding_2 hm) (not_le.2 hlt)
  have hXEq_4 : Ψ.det ≠ 0 := detNeZero_32 L Ψ ρ hDominantModulusEqLtOfLeOfNe prodMulDistribHprod
  have hmainA := Arithmetic.Roth.Subspace.prodLeDet L Ψ hXEq_4 ρ hDominantModulusEqLtOfLeOfNe prodMulDistribHprod
  have hprodA : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ F := by
    rw [Fintype.prod_prod_type]
    simp only [hρ]
    rw [prod_const, card_univ, cardEqFinrank_4]
  have hdetAux : ∏ w : InfinitePlace F, w (G' w).det ^ w.mult =
      ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
    refine prod_congr rfl fun w _ => ?_
    rw [hG', Matrix.det_permute, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π w)) with h | h
    · simp [h]
    · have h1 : w (-1 : F) = 1 := by rw [← InfinitePlace.norm_embedding_eq w (-1)]; simp
      simp [h, h1]
  rw [← hprodA]
  rw [hdetAux] at hEmbedding_3
  exact le_trans hmainA (mul_le_mul_of_nonneg_right hEmbedding_3 (ZLattice.covolume_pos L volume).le)
end Arithmetic.FixedDegree
end
end

/- P.M66038 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open Arithmetic.Roth.Subspace (mvPolyIdeal mixedEmbeddingEq)
open scoped Classical Kronecker
namespace NumFieldAddSubgroupCond
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
/-- 由equivOfCardEq构造freeChooseBasisIndex_2。 -/
def freeChooseBasisIndex_2 : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])
/-- 由stdBasis构造matrixIndex。 -/
def matrixIndex : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (freeChooseBasisIndex_2 F))
/-- 改写后证明matrixIndex恒等式。 -/
theorem matrixIndexDet :
    |(matrixIndex F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (freeChooseBasisIndex_2 F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [matrixIndex, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]
/-- 由线性关系推出matrixIndex非零。 -/
theorem matrixIndexNeZero : (matrixIndex F).det ≠ 0 := by
  intro h
  have h1 := matrixIndexDet F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith
/-- 由mvPolyIdeal构造indexAux_2。 -/
def indexAux_2 (p : index F × Fin n) : index F × Fin n → ℝ :=
  mvPolyIdeal F n (Pi.single p.2 (integralBasis F ((freeChooseBasisIndex_2 F).symm p.1)))
/-- 分情形证明Matrix.of恒等式。 -/
theorem matrixEqMatrixIndex :
    Matrix.of (indexAux_2 F n) = (matrixIndex F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, indexAux_2, mixedEmbeddingEq, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, matrixIndex, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]
/-- 改写后证明Matrix.of恒等式。 -/
theorem matrixEqMatrixIndex_2 : (Matrix.of (indexAux_2 F n)).det = (matrixIndex F).det ^ n := by
  rw [matrixEqMatrixIndex, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]
/-- 由Pi.basisFun构造basisIndex。 -/
def basisIndex : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (indexAux_2 F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, matrixEqMatrixIndex_2]
      exact (pow_ne_zero _ (matrixIndexNeZero F)).isUnit)))
/-- 改写后证明basisIndex恒等式。 -/
theorem basisIndexEqIndex (p : index F × Fin n) : basisIndex F n p = indexAux_2 F n p := by
  rw [basisIndex, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (indexAux_2 F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp
/-- 用外延性验证ZLattice.covolume恒等式。 -/
theorem zLatticeEqMatrixIndex :
    ZLattice.covolume (Submodule.span ℤ (Set.range (basisIndex F n))) = |(matrixIndex F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (basisIndex F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(basisIndex F n) = Matrix.of (indexAux_2 F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, basisIndexEqIndex]
  rw [h, matrixEqMatrixIndex_2, abs_pow]
/-- 由mvPolyIdeal构造indexAux_3。 -/
def indexAux_3 : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((mvPolyIdeal F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
/-- 由定义得indexAux_3恒等式。 -/
theorem indexEqAlgebraMap (y : Fin n → 𝓞 F) :
    indexAux_3 F n y = mvPolyIdeal F n fun k => algebraMap (𝓞 F) F (y k) := rfl
omit [NumberField F] in
/-- 分情形证明algebraMap恒等式。 -/
theorem singleEq_50 (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]
/-- 改写后证明LinearMap.range恒等式。 -/
theorem linearMapEqSubmod :
    LinearMap.range (indexAux_3 F n) = Submodule.span ℤ (Set.range (basisIndex F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let subAux_39 := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← subAux_39.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(freeChooseBasisIndex_2 F q.2, q.1), ?_⟩)
    rw [basisIndexEqIndex, indexAux_2, indexEqAlgebraMap, Pi.basis_apply, singleEq_50,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((freeChooseBasisIndex_2 F).symm p.1)), ?_⟩
    rw [basisIndexEqIndex, indexAux_2, indexEqAlgebraMap, singleEq_50, integralBasis_apply]
/-- 逐点验证Function.Injective。 -/
theorem injectiveAux_86 : Function.Injective (mvPolyIdeal F n) := by
  refine (injective_iff_map_eq_zero (mvPolyIdeal F n)).2 fun z hz => ?_
  funext k
  have hMatGt2 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [mixedEmbeddingEq] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 hMatGt2
/-- 用外延性验证Submodule.span恒等式。 -/
theorem submodEqAddSubgroup :
    (Submodule.span ℤ (Set.range (basisIndex F n))).toAddSubgroup =
      (addSubgroupAux_13 F n).map (mvPolyIdeal F n) := by
  rw [← linearMapEqSubmod]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩
end NumFieldAddSubgroupCond
open NumFieldAddSubgroupCond in
/-- 用外延性验证该结论。 -/
theorem submodSpanAux_12 : NumFieldAddSubgroupCond := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (basisIndex F n)) with hnGe
  set L := (Λ.map (mvPolyIdeal F n)).toIntSubmodule with hL
  have hByEq_330 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [hnGe, submodEqAddSubgroup] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • mvPolyIdeal F n z ∈ L₀.toAddSubgroup := by
      rw [hnGe, submodEqAddSubgroup, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono hByEq_330⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((addSubgroupAux_13 F n).addSubgroupOf Λ).index := by
      rw [submodEqAddSubgroup]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (injectiveAux_86 F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L hByEq_330
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, zLatticeEqMatrixIndex, matrixIndexDet]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
namespace NumFieldMatrixCond_7
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明至多为一。 -/
theorem oneBound_12 (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)
/-- 改写后证明IsIntegral。 -/
theorem isIntegralAux_20 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F u
    fun v => by
      have h := hu (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a
/-- 化简后证明至多为一。 -/
theorem submodLeOne (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using oneBound_12 w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))
/-- 用归纳法证明和式至多为一。 -/
theorem sumLeOne {κ : Type} (w : FinitePlace F) (t : Finset κ) (f : κ → F)
    (hf : ∀ j ∈ t, w (f j) ≤ 1) : w (∑ j ∈ t, f j) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine (FinitePlace.add_le w _ _).trans (max_le (hf j (Finset.mem_insert_self j t)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
/-- 改写后证明所需的N存在。 -/
theorem isIntegralPos_2 (t : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ t, IsIntegral ℤ ((N : F) * x) := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ t
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun x hx => ?_⟩
  have hyx : IsIntegral ℤ ((y : F) * x) := by simpa [zsmul_eq_mul] using h x hx
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hyx
    simpa using hyx
  · rw [e] at hyx
    simpa using hyx.neg
omit [NumberField F] in
/-- 改写后证明所需的U存在。 -/
theorem aEq_18 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (V : Matrix ι (Fin s) F)
    (hV : Function.Injective V.mulVec) : ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' V)
    (LinearMap.ker_eq_bot.2 fun x y h => hV (by simpa [Matrix.toLin'_apply] using h))
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simpa [Matrix.toLin'_apply] using LinearMap.congr_fun hg a
/-- 分情形证明乘积至多为一。 -/
theorem mulLeOne_11 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
    {V : Matrix ι (Fin s) F} {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)}
    (hst : InjectiveMulVecCond V Φ S) {N : ℕ} (hN : ∀ w ∈ S, ∀ i j, IsIntegral ℤ ((N : F) * (Φ w)⁻¹ i j))
    {a : Fin s → F} (ha : a ∈ addSubgroupAux_7 V Φ) (w : FinitePlace F) (l : ι) :
    w ((N : F) * (V *ᵥ a) l) ≤ 1 := by
  have ha' : ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1 := ha
  obtain ⟨hdetAux, -, hS⟩ := hst.2 w
  by_cases hw : w ∈ S
  · have e : V *ᵥ a = (Φ w)⁻¹ *ᵥ ((Φ w * V) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetAux), Matrix.one_mul]
    have hb : ∀ j, w (((Φ w * V) *ᵥ a) j) ≤ 1 := ha' w
    rw [e]
    generalize (Φ w * V) *ᵥ a = b at hb ⊢
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine sumLeOne w _ _ fun j _ => ?_
    rw [← mul_assoc, map_mul]
    simpa using mul_le_mul (oneBound_12 w (hN w hw l j)) (hb j) (apply_nonneg w _)
      zero_le_one
  · have h1 := ha' w l
    rw [hS hw, Matrix.one_mul] at h1
    rw [map_mul]
    simpa using mul_le_mul (submodLeOne w N) h1 (apply_nonneg w _) zero_le_one
end NumFieldMatrixCond_7
open NumFieldMatrixCond_7 in
/-- 整理多项式得NumFieldMatrixCond_7。 -/
theorem aEqInlInr : NumFieldMatrixCond_7 := by
  intro F ι _ _ _ _ s V Φ S hst
  classical
  obtain ⟨U, hU⟩ := aEq_18 V hst.1
  obtain ⟨N, inlInr, hN⟩ := isIntegralPos_2
    (Finset.univ.image (fun p : Fin s × ι => U p.1 p.2) ∪
      S.biUnion fun w => Finset.univ.image fun p : ι × ι => (Φ w)⁻¹ p.1 p.2)
  refine ⟨N * N, Nat.mul_pos inlInr inlInr, fun a ha k => ?_⟩
  have hVa : ∀ l, IsIntegral ℤ ((N : F) * (V *ᵥ a) l) := fun l =>
    isIntegralAux_20 fun w => mulLeOne_11 hst
      (fun w hw i j => hN _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))) ha w l
  have hUkImpl : ∀ l, IsIntegral ℤ ((N : F) * U k l) := fun l =>
    hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))
  have e : ((N * N : ℕ) : F) * a k = ∑ l, ((N : F) * U k l) * ((N : F) * (V *ᵥ a) l) := by
    conv_lhs => rw [← hU a]
    generalize V *ᵥ a = b
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact IsIntegral.sum _ fun l _ => (hUkImpl l).mul (hVa l)
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
open NumberField Module
/-- 改写后证明对数非负。 -/
private lemma logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h
/-- 由多项式不等式推出对数的上界。 -/
private lemma logLePow_4 {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogLeAdd_2 : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have hexpAux : Real.log (2 * n * n * 2 ^ n) =
      Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [hexpAux]
  nlinarith
/-- 清分母后证明NumFieldLogCond_18。 -/
theorem finrankLogDiscr : NumFieldLogCond_18 := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with hSubEqD
  set logDiscr : ℝ := Real.log |(NumberField.discr F : ℝ)| with hOneLeLogDiscr
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [hSubEqD]; exact_mod_cast this
  have hLogEqBy : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ logDiscr := logNonneg F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have prodMulDistribHprod := logLePow_4 hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left prodMulDistribHprod (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * logDiscr ≤ 2 * ((m : ℝ) + 1) ^ 2 * logDiscr :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * Arithmetic.AllDegreesForm.cfAux_2 F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * logDiscr := by
    simp only [Arithmetic.AllDegreesForm.cfAux_2, Arithmetic.AllDegreesForm.logRootDiscr]
    rw [← hSubEqD, ← hOneLeLogDiscr]
    field_simp
  rw [hrhs]
  linarith
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open scoped Classical
namespace ArithFixedDegreeCond_35
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}
/-- 化简后证明乘积至多为一。 -/
theorem mulLeOne_9 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ addSubgroupAux_7 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h
variable [DecidableEq ι]
omit [NumberField F] in
/-- 由hNeA推出addSubgroupAux_13非零。 -/
theorem addSubgroupNeZero {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (hNeA : ((addSubgroupAux_13 F n).addSubgroupOf G).index ≠ 0) :
    ((addSubgroupAux_13 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => hNeA (AddSubgroup.relIndex_eq_zero_of_le_right hle h)
/-- 用归纳法证明指数的上界。 -/
theorem defsEq (addSubgroupOfAux_3 : NumFieldMatrixCond_16) (hfin : NumFieldMatrixCond_18)
    (hsingle : NumFieldMatrixCond_17) (addSubgroupOfAux_4 : NumFieldMatrixCond_20) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : InjectiveMulVecCond M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ addSubgroupAux_7 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = addSubgroupAux_7 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = defsAux M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((addSubgroupAux_13 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', hNeA⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((addSubgroupAux_13 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (addSubgroupNeZero hle' hNeA)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ hOneBd47
    obtain ⟨G₁, hG₁⟩ := (addSubgroupOfAux_3 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (addSubgroupOfAux_3 F ι n M Φ {w}).2
    have h₁ := ih (fun v hvAux => ho v (Finset.mem_insert_of_mem hvAux)) G₁ hG₁
    have h₂ := hsingle F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (mulLeOne_9 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', hNeA⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG hOneBd47
    have h₃ := addSubgroupOfAux_4 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => mulLeOne_9 hunit v) hG₁ hG₂
      hOneBd47 (addSubgroupNeZero hle' hNeA)
    have h₃' : (((addSubgroupAux_13 F n).addSubgroupOf G₁).index : ℝ) *
        ((addSubgroupAux_13 F n).addSubgroupOf G₂).index ≤ ((addSubgroupAux_13 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'
end ArithFixedDegreeCond_35
open ArithFixedDegreeCond_35 in
/-- 改写后证明该结论。 -/
theorem hsingleHunit : ArithFixedDegreeCond_35 := by
  intro hden addSubgroupOfAux_3 hfin hsingle addSubgroupOfAux_4 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := addSubgroupOfAux_3 F ι n M Φ T
  obtain ⟨N, hN, hENNRealEqBy_2⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', hNeA⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, smSpan52, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => hENNRealEqBy_2 a (hG ▸ ha) k)
  refine ⟨L, hdisc, smSpan52, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := defsEq addSubgroupOfAux_3 hfin hsingle addSubgroupOfAux_4 hst hunit G hG o T ho G' hG'
    have hmono : (((addSubgroupAux_13 F n).addSubgroupOf G').index : ℝ) ≤
        ((addSubgroupAux_13 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' hNeA
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key
end Arithmetic.FixedDegree
end
end

/- P.M35502 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
namespace NumFieldMatrixCond_20
variable {F : Type} [Field F] [NumberField F]
/-- 用归纳法证明和式至多为一。 -/
theorem sumLeOne {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
/-- 改写后证明至多为一。 -/
theorem oneBound_76 {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)
/-- 改写后证明至多为一。 -/
theorem oneBound_12 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y
/-- 改写后证明IsIntegral。 -/
theorem isIntegralAux_22 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have hvAux := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hvAux
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast hvAux)
  exact RingOfIntegers.isIntegral_coe y
end NumFieldMatrixCond_20
open scoped Classical in
open NumFieldMatrixCond_20 in
/-- 分情形证明该结论。 -/
theorem defsMemCoe : NumFieldMatrixCond_20 := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ defsAux M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ defsAux M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ defsAux M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have hwTImpl : ∀ v ∈ T, v ≠ w := fun v hvAux h => hw (h ▸ hvAux)
  have hContinuousWithinAtGt := hΦ w (Finset.mem_insert_self w T)
  have hGetEq : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v hvAux =>
    hΦ v (Finset.mem_insert_of_mem hvAux)
  have hint : ∀ a ∈ addSubgroupAux_13 F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    oneBound_12 v (ha k)
  have hA₁ : addSubgroupAux_13 F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v hvAux l => oneBound_76 v _ a (hGetEq v hvAux) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : addSubgroupAux_13 F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v hvAux l => by
      rw [Finset.mem_singleton.1 hvAux]
      exact oneBound_76 w _ a hContinuousWithinAtGt (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨hinAux, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v hvAux l => ?_, fun v hvAux k => hout v (fun h => hvAux
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 hvAux with rfl | hvAux
    · exact oneBound_76 v _ a hContinuousWithinAtGt (hout v hw) l
    · exact hinAux v hvAux l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨hinAux, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v hvAux l => ?_, fun v hvAux k => hout v (fun h => hvAux
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 hvAux with rfl | hvAux
    · exact hinAux v (Finset.mem_singleton_self v) l
    · exact oneBound_76 v _ a (hGetEq v hvAux)
        (hout v fun h => hwTImpl v hvAux (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = addSubgroupAux_13 F n := by
    refine le_antisymm (fun a ha k => isIntegralAux_22 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, hRelIndex_2⟩ := (m₂ a).1 ha.1
    obtain ⟨-, idealAux_72⟩ := (m₁ a).1 ha.2
    by_cases hvAux : v ∈ T
    · exact hRelIndex_2 v (fun h => hwTImpl v hvAux (Finset.mem_singleton.1 h)) k
    · exact idealAux_72 v hvAux k
  change (addSubgroupAux_13 F n).relIndex G₁ * (addSubgroupAux_13 F n).relIndex G₂ ≤
    (addSubgroupAux_13 F n).relIndex G₃
  have e₁ : (addSubgroupAux_13 F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (addSubgroupAux_13 F n).relIndex G₁ * (addSubgroupAux_13 F n).relIndex G₂
      = (addSubgroupAux_13 F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (addSubgroupAux_13 F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明algebraMap至多为一。 -/
private lemma algebraMapLeOne_6 (v : FinitePlace F) (r : 𝓞 F) :
    v (algebraMap (𝓞 F) F r) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal v) r
/-- 改写后证明至多为一。 -/
private lemma oneBound_212 (v : FinitePlace F) {z : F} {s t : 𝓞 F}
    (hs : s ∉ (FinitePlace.maximalIdeal v).asIdeal)
    (h : z * algebraMap (𝓞 F) F s = algebraMap (𝓞 F) F t) : v z ≤ 1 := by
  have hs1 : v (algebraMap (𝓞 F) F s) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := FinitePlace.maximalIdeal v) s).2 hs
  have ht := algebraMapLeOne_6 v t
  rwa [← h, map_mul, hs1, mul_one] at ht
/-- 用反证法证明所需的e存在。 -/
private lemma idealEqAsIdeal (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊤) {m : 𝓞 F}
    (hm : m ≠ 0) : ∃ (e : ℕ) (I : Ideal (𝓞 F)), Ideal.span {m} = P ^ e * I ∧ ¬ I ≤ P := by
  have hex : ∃ n, m ∉ P ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hmem : m ∈ ⨅ n, P ^ n := (Submodule.mem_iInf (fun n : ℕ => P ^ n)).2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP] at hmem
    exact hm (Ideal.mem_bot.1 hmem)
  classical
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top (R := 𝓞 F)
  have hme : m ∈ P ^ e := by
    have := Nat.find_min hex (show e < Nat.find hex by omega)
    simpa using this
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hme)
  refine ⟨e, I, hI, fun hle => Nat.find_spec hex ?_⟩
  rw [he, pow_succ]
  have hle' : Ideal.span {m} ≤ P ^ e * P := hI ▸ Ideal.mul_mono_right hle
  exact hle' (Ideal.mem_span_singleton_self m)
/-- 用外延性验证该结论。 -/
theorem isFractionRingDivSurjective_2 : NumFieldFinitePlaceCond_16 := by
  intro F _ _ w x
  obtain ⟨y, m, hm0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hm : m ≠ 0 := nonZeroDivisors.ne_zero hm0
  have isHomogGt : algebraMap (𝓞 F) F m ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hm
  set sm12 := FinitePlace.maximalIdeal w with hMvPolyEqZero_2
  have hmax : sm12.asIdeal.IsMaximal := sm12.isMaximal
  obtain ⟨e, I, hI, hIP⟩ := idealEqAsIdeal sm12.asIdeal hmax.ne_top hm
  have hsup : I ⊔ sm12.asIdeal = ⊤ :=
    hmax.out.2 _ (lt_of_le_not_ge le_sup_right fun h => hIP (le_sup_left.trans h))
  have hLeTransEq_33 : I ⊔ sm12.asIdeal ^ e = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hsup).pow_right)
  obtain ⟨c, hc, p, hp, hcp⟩ :=
    Submodule.mem_sup.1 (show (1 : 𝓞 F) ∈ I ⊔ sm12.asIdeal ^ e by rw [hLeTransEq_33]; trivial)
  have hmul : ∀ q ∈ sm12.asIdeal ^ e, ∀ i ∈ I, ∃ t, q * i = t * m := by
    intro q hq i hi
    have hDegreeOfNeZero : q * i ∈ Ideal.span {m} := hI ▸ Ideal.mul_mem_mul hq hi
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hDegreeOfNeZero
    exact ⟨t, ht.symm⟩
  refine ⟨algebraMap (𝓞 F) F c * (algebraMap (𝓞 F) F y / algebraMap (𝓞 F) F m), ?_, ?_⟩
  · obtain ⟨i, hi, hHomogEq⟩ := Set.not_subset.1 hIP
    obtain ⟨t, ht⟩ := hmul p hp i hi
    refine oneBound_212 w (s := i) (t := t * y) hHomogEq ?_
    have hp' : algebraMap (𝓞 F) F p = 1 - algebraMap (𝓞 F) F c := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, hcp, map_one]
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul, hp'] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'
  · intro v hvAux
    have hnle : ¬ sm12.asIdeal ^ e ≤ (FinitePlace.maximalIdeal v).asIdeal := by
      intro hle
      have hle' := Ideal.IsPrime.le_of_pow_le hle
      have heq := hmax.eq_of_le (FinitePlace.maximalIdeal v).isPrime.ne_top hle'
      apply hvAux
      rw [← FinitePlace.maximalIdeal_inj, ← hMvPolyEqZero_2]
      exact (HeightOneSpectrum.ext heq).symm
    obtain ⟨q, hq, hqv⟩ := Set.not_subset.1 hnle
    obtain ⟨t, ht⟩ := hmul q hq c hc
    refine oneBound_212 v (s := q) (t := t * y) hqv ?_
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField IsDedekindDomain HeightOneSpectrum Matrix
namespace NumFieldFinitePlaceCond_20
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明赋值的上界。 -/
theorem maximalIdealIff_6 (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).le_iff_le
/-- 改写后证明赋值的上界。 -/
theorem maximalIdealIff_5 (w : FinitePlace F) (x y : F) :
    w x < w y ↔ w.maximalIdeal.valuation F x < w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).lt_iff_lt
/-- 化简后证明赋值的上界。 -/
theorem finitePlaceIff (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  simpa using maximalIdealIff_6 w x 1
/-- 化简后证明赋值至少为一。 -/
theorem maximalIdealIff_12 (w : FinitePlace F) (x : F) :
    1 ≤ w x ↔ 1 ≤ w.maximalIdeal.valuation F x := by
  simpa using maximalIdealIff_6 w 1 x
/-- 由finitePlaceIff推出至多为一。 -/
theorem oneBound_135 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 :=
  (finitePlaceIff w _).2 (valuation_le_one (K := F) _ x)
/-- 改写后证明幂的上界。 -/
theorem maximalIdealIff_10 (w : FinitePlace F) (x n : 𝓞 F) (hn : n ≠ 0) :
    w (x : F) ≤ w (n : F) ↔ x ∈ w.maximalIdeal.asIdeal ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {n}) := by
  rw [maximalIdealIff_6]
  change w.maximalIdeal.valuation F (algebraMap (𝓞 F) F x) ≤
    w.maximalIdeal.valuation F (algebraMap (𝓞 F) F n) ↔ _
  rw [valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_exp_neg_multiplicity _ hn, intValuation_le_pow_iff_mem]
/-- 化简后证明属于addSubgroupAux_17。 -/
theorem iffForallFinOne (w : FinitePlace F) (a : Fin 1 → F) :
    a ∈ addSubgroupAux_17 1 w ↔ w (a 0) ≤ 1 := by
  change (∀ k, w (a k) ≤ 1) ↔ _
  simp [Fin.forall_fin_one]
/-- 化简后证明属于addSubgroupAux_19。 -/
theorem mulIff_27 (w : FinitePlace F) (d : F) (a : Fin 1 → F) :
    a ∈ addSubgroupAux_19 w !![d] ↔ w (d * a 0) ≤ 1 := by
  change (∀ k, w ((!![d] *ᵥ a) k) ≤ 1) ↔ _
  simp [Matrix.mulVec, dotProduct]
end NumFieldFinitePlaceCond_20
open NumFieldFinitePlaceCond_20 in
/-- 用归纳法证明该结论。 -/
theorem maximalIdealVal : NumFieldFinitePlaceCond_20 := by
  intro F _ _ w d hd hWLeD
  set v := w.maximalIdeal
  have hValPoly : v.valuation F d ≤ 1 := (finitePlaceIff w d).1 hWLeD
  obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer d hValPoly
  have hs1 : w (s : F) = 1 := by
    have h := (valuation_eq_one_iff_notMem (K := F) (v := v)).2 hs
    exact le_antisymm (oneBound_135 w s) ((maximalIdealIff_12 w _).2 h.ge)
  have hwn : w (n : F) = w d := by
    change w (algebraMap (𝓞 F) F n) = w d
    rw [← hns, map_mul]
    change w d * w (s : F) = w d
    rw [hs1, mul_one]
  have hn0Aux : n ≠ 0 := by
    rintro rfl
    have : w ((0 : 𝓞 F) : F) = 0 := by simp
    rw [hwn] at this
    exact hd (by simpa using this)
  let g : 𝓞 F →+ addSubgroupAux_19 w !![d] :=
    { toFun := fun x => ⟨fun _ => (x : F) / d, by
        rw [mulIff_27, mul_div_cancel₀ _ hd]
        exact oneBound_135 w x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_div] }
  let H := (addSubgroupAux_17 1 w).addSubgroupOf (addSubgroupAux_19 w !![d])
  let Φ : 𝓞 F →+ addSubgroupAux_19 w !![d] ⧸ H := (QuotientAddGroup.mk' H).comp g
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (x := d * (a : Fin 1 → F) 0)
      ((finitePlaceIff w _).1 ((mulIff_27 w d a).1 a.2))
      (Units.mk0 (v.valuation F d) (by simpa using hd))
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk (g x) : addSubgroupAux_19 w !![d] ⧸ H) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, iffForallFinOne]
    have hlt : w ((x : F) - d * (a : Fin 1 → F) 0) < w d :=
      (maximalIdealIff_5 w _ _).2 (by simpa using hx)
    have hDPos : 0 < w d := FinitePlace.pos_iff.2 hd
    have heq : -((x : F) / d) + (a : Fin 1 → F) 0 = (d * (a : Fin 1 → F) 0 - x) / d := by
      field_simp; ring
    change w (-((x : F) / d) + (a : Fin 1 → F) 0) ≤ 1
    rw [heq, map_div₀, div_le_one hDPos, map_sub_rev]
    exact hlt.le
  have hkerAux : Φ.ker = (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← maximalIdealIff_10 w x n hn0Aux, hwn]
    change (QuotientAddGroup.mk (g x) : addSubgroupAux_19 w !![d] ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, iffForallFinOne]
    change w ((x : F) / d) ≤ 1 ↔ _
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.2 hd)]
  have hidx : equivFinInfinitePlace w !![d] =
      Ideal.absNorm (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})) := by
    rw [equivFinInfinitePlace, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv, hkerAux,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [hidx, map_pow, Nat.cast_pow, ← hwn]
  exact eq_inv_of_mul_eq_one_right (FinitePlace.apply_mul_absNorm_pow_eq_one w hn0Aux)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical
namespace NumFieldFinitePlaceCond_17
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
/-- 由carrier构造subringAux_162。 -/
def subringAux_162 (w : FinitePlace F) : Subring F :=
  { carrier := {x | w x ≤ 1}
    mul_mem' {a b} ha hb := by
      change w (a * b) ≤ 1
      rw [map_mul]
      exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
    one_mem' := by simp
  , add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
    zero_mem' := by simp
    neg_mem' ha := by simpa using ha }
/-- 逐点定义matrixSubring_27。 -/
def matrixSubring_27 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (subringAux_162 w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩
/-- 用外延性验证subringAux_162恒等式。 -/
lemma subringEqM (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (subringAux_162 w).subtype.mapMatrix (matrixSubring_27 w M hM) = M := by
  ext i k; rfl
/-- 改写后证明M.adjugate至多为一。 -/
lemma adjugateLeOne (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← subringEqM w M hM, ← RingHom.map_adjugate]
  exact ((matrixSubring_27 w M hM).adjugate i k).2
/-- 改写后证明U.det非零。 -/
lemma matNeZero4 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCond_4 w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this
/-- 改写后证明至多为一。 -/
lemma oneBound_85 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCond_4 w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact adjugateLeOne w U hU.1 i k
/-- 化简后证明属于addSubgroupAux_17。 -/
lemma matrixMulVecMem {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ addSubgroupAux_17 n w) :
    M *ᵥ y ∈ addSubgroupAux_17 n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (subringAux_162 w).sum_mem fun j _ => (subringAux_162 w).mul_mem (hM i j) (hy j)
/-- 由matrixMulVecMem推出属于addSubgroupAux_17。 -/
lemma iffOneBoundMulVecMulVec {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCond_4 w U) {y : Fin n → F} : U *ᵥ y ∈ addSubgroupAux_17 n w ↔ y ∈ addSubgroupAux_17 n w := by
  refine ⟨fun h => ?_, matrixMulVecMem hU.1⟩
  have := matrixMulVecMem (oneBound_85 hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matNeZero4 hU)),
    one_mulVec] at this
end NumFieldFinitePlaceCond_17
open NumFieldFinitePlaceCond_17 in
/-- 用外延性验证该结论。 -/
theorem hunitIsUnit : NumFieldFinitePlaceCond_17 := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (matNeZero4 hU)
  constructor
  · have hpre : addSubgroupAux_19 w (U * B) = addSubgroupAux_19 w B := by
      ext a
      simp only [addSubgroupAux_19, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact iffOneBoundMulVecMulVec hU
    show (addSubgroupAux_17 n w).relIndex (addSubgroupAux_19 w (U * B)) = (addSubgroupAux_17 n w).relIndex (addSubgroupAux_19 w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : addSubgroupAux_19 w (B * U) = (addSubgroupAux_19 w B).comap f := by
      ext a
      simp [addSubgroupAux_19, f, mulVec_mulVec]
    have hint : addSubgroupAux_17 n w = (addSubgroupAux_17 n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (iffOneBoundMulVecMulVec hU).symm
    show (addSubgroupAux_17 n w).relIndex (addSubgroupAux_19 w (B * U)) = (addSubgroupAux_17 n w).relIndex (addSubgroupAux_19 w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]
end Arithmetic.FixedDegree
end
end

/- P.M39858 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
namespace ArithFixedDegreeCond_25
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
omit [NumberField F] in
/-- 改写后证明matrixAux_251恒等式。 -/
theorem detEq_44 (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (matrixAux_251 d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [matrixAux_251, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1
/-- 改写后证明乘积至多为一。 -/
theorem mulLeOne_10 (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine NumFieldMatrixCond_7.sumLeOne w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one
/-- 改写后证明两项为一。 -/
theorem oneEq_121 (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    equivFinInfinitePlace w B = 1 := by
  rw [equivFinInfinitePlace, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0
end ArithFixedDegreeCond_25
open ArithFixedDegreeCond_25 in
/-- 用归纳法证明该结论。 -/
theorem oneEqMatrix : ArithFixedDegreeCond_25 := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [oneEq_121, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B hdetAux hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : equivFinInfinitePlace w B = equivFinInfinitePlace w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have hDetEq_18 : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have hU0Aux : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have hEvalLeSingle : d * B'.det = U.det * B.det * V.det := by
      rw [← detEq_44, ← heq, hDetEq_18]
    have hprodA : d * B'.det ≠ 0 := by
      rw [hEvalLeSingle]; exact mul_ne_zero (mul_ne_zero hU0Aux hdetAux) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul hprodA
    have hMulNonneg_3 : B'.det ≠ 0 := right_ne_zero_of_mul hprodA
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      mulLeOne_10 w (mulLeOne_10 w hU'.1 hint) hV'.1
    have hDistBound_9 : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have hDetEq_20 : w B.det = w d * w B'.det := by
      rw [← map_mul, hEvalLeSingle, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd hDistBound_9, ih w B' hMulNonneg_3 hB', hDetEq_20, mul_inv]
end Arithmetic.FixedDegree
end
end

/- P.M15526 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
namespace Arithmetic.Variants.PrAxioms.MatFld
open Arithmetic.V.SubIffFam Arithmetic.One
namespace ArithVariantsCond_3
/-- 由hB推出幂的上界。 -/
theorem spanBd2 {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h
/-- 由hc.trans推出幂的上界。 -/
theorem xLePow_9 {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)
/-- 化简后证明幂的上界。 -/
theorem powBoundAux_45 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using spanBd2 hB hk
/-- 由整数约束推出幂的上界。 -/
theorem cardLeAnalyticAt {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have e3A : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_377 {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := cardLeAnalyticAt h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega
/-- 由整数约束推出arithmeticVariants_3的上界。 -/
theorem powBoundAux_479 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    arithmeticVariants_3 N s' W ≤ B ^ (6 * a + 4) := by
  unfold arithmeticVariants_3
  have hB1 : 1 ≤ B := by omega
  have hPowEqPowBound_12 : 2 * W + 1 ≤ B ^ 4 := by have := powBoundAux_377 hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left hPowEqPowBound_12 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := spanBd2 hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := spanBd2 hB1 (by omega)
  have h6Aux : 6 ≤ B ^ 3 := xLePow_9 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h6Aux h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf
/-- 由整数约束推出arithmeticVariants_5的上界。 -/
theorem powBoundAux_491 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    arithmeticVariants_5 N s' W ≤ B ^ (6 * a + 10) := by
  unfold arithmeticVariants_5
  have hc := powBoundAux_479 hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : arithmeticVariants_3 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have exp148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (arithmeticVariants_3 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ exp148
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf
/-- 由整数约束推出l'的上界。 -/
theorem sizeLeTower_2 {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticAbelianHeights_6 N W D l' ≤ B ^ 8 := by
  unfold arithmeticAbelianHeights_6
  have h2 : W + N + 2 ≤ B ^ 3 := by have := cardLeAnalyticAt hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := powBoundAux_377 hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring
/-- 由整数约束推出arithmeticVariants_2的上界。 -/
theorem powBoundAux_456 {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : arithmeticVariants_2 N g ≤
    B ^ 3 := by
  unfold arithmeticVariants_2
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring
/-- 由整数约束推出arithmeticVariants的上界。 -/
theorem powBoundAux_366 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticVariants N g W D l' ≤ B ^ 12 := by
  unfold arithmeticVariants
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsAux := powBoundAux_456 hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have coreCond_54 : B ^ 3 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have pointsAux_14 : B ^ 2 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have zMod_269 : 4 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have exp148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 4 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ exp148
    _ = B ^ 12 := by ring
/-- 由整数约束推出arithmeticVariants_4的上界。 -/
theorem powBoundAux_486 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : arithmeticVariants_4 N g W D l' ≤ B ^ 23 := by
  unfold arithmeticVariants_4
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsAux := powBoundAux_456 hB hN
  have coreCond_54 : B ^ 3 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have zMod_269 : 3 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have h1 : arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : arithmeticVariants_2 N g + g + 2 ≤ 2 * B ^ 3 := by
    have := powBoundAux_45 hB1 (by norm_num : 1 ≤ 3)
    omega
  have hPowEqPowLePowRight_10 : 600 ≤ B ^ 10 := xLePow_9 10 (by omega) (by norm_num)
  calc 100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2 * (arithmeticVariants_2 N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ hPowEqPowLePowRight_10
    _ = B ^ 23 := by ring
end ArithVariantsCond_3
open ArithVariantsCond_3 in
/-- 由多项式不等式推出ArithVariantsCond_3。 -/
theorem unfoldHBdef : ArithVariantsCond_3 := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold arithmeticVariants_6 arithmeticAux
  obtain ⟨B, hBdefA⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [hBdefA]
  have hB : a + g + 2 ≤ B := hBdefA.le
  have hALeB : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hvc := powBoundAux_491 hALeB hN hs hW
  have hvs := powBoundAux_486 hB hN hW hD hl
  have elimSym_2 := powBoundAux_366 hB hN hW hD hl
  have hcc := powBoundAux_479 hALeB hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h8Aux : 8 ≤ B ^ 3 := xLePow_9 3 hB2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := spanBd2 hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ hB2
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB2
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := spanBd2 hB1 (by omega)
    omega
  · exact hvs.trans (spanBd2 hB1 (by omega))
  ·
    have h1 : arithmeticVariants N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (arithmeticVariants N g W D l' + 1) * (arithmeticVariants_5 N s' W * arithmeticVariants_4 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h8Aux
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := spanBd2 hB1 (by omega)
    have := hpos 2
    calc arithmeticVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h8Aux
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    have hc := cardLeAnalyticAt hALeB
    have ht := powBoundAux_377 hALeB
    have hW3 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := xLePow_9 2 hB2 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 hW3) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    exact spanBd2 hB1 (by nlinarith)
end Arithmetic.Variants.PrAxioms.MatFld
end
end

/- P.M10645 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
namespace ArithFixedDegreeCond_5
/-- 由le_ciSup推出infinitePlaceAux_2的上界。 -/
theorem leCiSupFiniteRangeLe_2 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infinitePlaceAux_2 V a :=
  (le_ciSup (Set.finite_range fun l => w ((V *ᵥ a) l)).bddAbove l).trans
    (le_ciSup (Set.finite_range fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l)).bddAbove w)
/-- 改写后证明所需的U存在。 -/
theorem aEq_18 {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin V)
    (LinearMap.ker_eq_bot.2 hV)
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg (fun f => f a) hg
/-- 改写后证明和式的上界。 -/
theorem maximalIdealIff_3 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (U : Matrix (Fin s) ι F)
    (hU : ∀ a, U *ᵥ (V *ᵥ a) = a) (a : Fin s → F) (R : ℝ) (ha : infinitePlaceAux_2 V a ≤ R)
    (w : InfinitePlace F) (k : Fin s) :
    w (a k) ≤ (∑ l, w (U k l)) * max R 0 := by
  have hk : a k = ∑ l, U k l * (V *ᵥ a) l := by
    conv_lhs => rw [← hU a]
    rfl
  rw [hk, Finset.sum_mul]
  refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (((leCiSupFiniteRangeLe_2 V a w l).trans ha).trans (le_max_left _ _))
    (AbsoluteValue.nonneg _ _)
end ArithFixedDegreeCond_5
open ArithFixedDegreeCond_5 in
/-- 逐点验证该结论。 -/
theorem aEqInfinitePlace : ArithFixedDegreeCond_5 := by
  intro hden F ι _ _ _ _ s V Φ S hst R
  obtain ⟨N, hN, hint⟩ := hden F ι s V Φ S hst
  obtain ⟨U, hU⟩ := aEq_18 V hst.1
  set B : ℝ := N * ∑ k, ∑ φ : F →+* ℂ, (∑ l, InfinitePlace.mk φ (U k l)) * max R 0
  have hfin : (Set.univ.pi fun _ : Fin s =>
      {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B}).Finite :=
    Set.Finite.pi fun _ => Embeddings.finite_of_norm_le F ℂ B
  have inlInr : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinj : Function.Injective fun a : Fin s → F => fun k => (N : F) * a k := fun a b h =>
    funext fun k => mul_left_cancel₀ inlInr (congrFun h k)
  refine (hfin.preimage hinj.injOn).subset fun a ⟨hai, haR⟩ => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro k
  refine ⟨hint a hai k, fun φ => ?_⟩
  have hnn : ∀ k' (φ' : F →+* ℂ), 0 ≤ (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => AbsoluteValue.nonneg _ _)
      (le_max_right _ _)
  have h1 : ‖φ (a k)‖ ≤ (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 := by
    rw [← InfinitePlace.apply]
    exact maximalIdealIff_3 V U hU a R haR _ k
  have h2 : (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 ≤
      ∑ k', ∑ φ' : F →+* ℂ, (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    (Finset.single_le_sum (f := fun φ' : F →+* ℂ => (∑ l, InfinitePlace.mk φ' (U k l)) * max R 0)
      (fun φ' _ => hnn k φ') (Finset.mem_univ φ)).trans
      (Finset.single_le_sum (f := fun k' => ∑ φ' : F →+* ℂ,
        (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0)
        (fun k' _ => Finset.sum_nonneg fun φ' _ => hnn k' φ') (Finset.mem_univ k))
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.Roth.Subspace (submodAux_213 finrankEqK submodEq_53)
namespace ArithFixedDegreeCond_11
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}
/-- 改写后证明至多为一。 -/
theorem oneBound_12 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h
/-- 分情形证明所需的c存在。 -/
theorem aevalDistinct_10 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact oneBound_12 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))
/-- 用反证法证明所需的z存在。 -/
theorem zNotMemW (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ addSubgroupAux_7 V Φ, z ∉ W := by
  obtain ⟨c, hc, hclAux⟩ := aevalDistinct_10 V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact hclAux w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'
/-- 分情形证明所需的y存在。 -/
theorem existsSubsetExistsMinImage_2 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ addSubgroupAux_7 V Φ ∧ infinitePlaceAux_2 V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ addSubgroupAux_7 V Φ, y ∉ W ∧
      ∀ z ∈ addSubgroupAux_7 V Φ, z ∉ W → infinitePlaceAux_2 V y ≤ infinitePlaceAux_2 V z := by
  obtain ⟨z₀, hz₀, hFinitePlace_25⟩ := zNotMemW V Φ S hΦ hW
  have hf : {z | (z ∈ addSubgroupAux_7 V Φ ∧ z ∉ W) ∧ infinitePlaceAux_2 V z ≤ infinitePlaceAux_2 V z₀}.Finite :=
    (hfin (infinitePlaceAux_2 V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hyWImpl⟩, hFinitePlace_24⟩, hminAux⟩ :=
    Set.exists_min_image _ (infinitePlaceAux_2 V) hf ⟨z₀, ⟨hz₀, hFinitePlace_25⟩, le_rfl⟩
  refine ⟨y, hy, hyWImpl, fun z hz hzWImpl => ?_⟩
  by_cases h : infinitePlaceAux_2 V z ≤ infinitePlaceAux_2 V z₀
  · exact hminAux z ⟨⟨hz, hzWImpl⟩, h⟩
  · exact hFinitePlace_24.trans (not_le.mp h).le
end ArithFixedDegreeCond_11
open ArithFixedDegreeCond_11 in
/-- 用外延性验证该结论。 -/
theorem submodAux_233 : ArithFixedDegreeCond_11 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ addSubgroupAux_7 V Φ, y ∉ U ∧
      ∀ z ∈ addSubgroupAux_7 V Φ, z ∉ U → infinitePlaceAux_2 V y ≤ infinitePlaceAux_2 V z :=
    fun U hU => existsSubsetExistsMinImage_2 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU finitePlace_25 using hex
  set x : Fin s → Fin s → F := fun i => g (submodAux_213 g i.val)
  have hrank := finrankEqK g hgU
  have hToBlocksEqSym := submodEq_53 g
  have hNeA : ∀ k < s, submodAux_213 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : submodAux_213 g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← hToBlocksEqSym s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := hNeA k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => finitePlace_25 _ hk z hz ?_⟩
    rw [← hToBlocksEqSym k.val k.isLt.le]
    exact hzf
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
/-- 由hC推出该结论。 -/
theorem hkkLinearIndependent : NumFieldMatrixCond_21 := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨hdetAux, hminAux⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdetAux
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (hminAux k).2 _ (hminAux k').1 (hind.notMem_span_image hout)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.AllDegreesForm (cfAux_2 NumFieldAbcStatementCond)
open AbcStatement (ht)
namespace ArithFixedDegreeCond_15
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明至多为一。 -/
theorem oneBound_9 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x
/-- 化简后证明和式至多为一。 -/
theorem sumLeOne_6 (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_2 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (Arithmetic.modularCard.varLocalHeight x) := by
  rw [Arithmetic.modularCard.varLocalHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _
end ArithFixedDegreeCond_15
/-- 用反证法证明该结论。 -/
theorem univHm : ArithFixedDegreeCond_15 := by
  intro hB F ι _ _ _ _ s V Φ S hS C hC k
  obtain ⟨m, y, hm, -, hy⟩ := hB F (ι × Fin s) Finset.univ (fun p => V p.1 p.2)
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
  have hsum : ∑ p ∈ (Finset.univ : Finset (ι × Fin s)), ht (V p.1 p.2) =
      ∑ l, ∑ a, ht (V l a) := Fintype.sum_prod_type _
  have hmul : ∀ i, V *ᵥ Pi.single i (m : F) = fun l => (y (l, i) : F) := by
    intro i
    ext l
    rw [(hy (l, i) (Finset.mem_univ _)).1, mulVec_single]
    simp [mul_comm]
  have hint : ∀ i, Pi.single i (m : F) ∈ addSubgroupAux_7 V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine ArithFixedDegreeCond_15.sumLeOne_6 w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (ArithFixedDegreeCond_15.oneBound_9 w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, infinitePlaceAux_2 V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * cfAux_2 F) := by
    intro i
    rw [infinitePlaceAux_2, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine (ArithFixedDegreeCond_15.houseBound_2 w _).trans
      ((ArithFixedDegreeCond_15.houseLeExp _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra hNeA
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => hNeA ⟨i, hi⟩
    set W := Submodule.span F ((fun k' i => C i k') '' {k' | k' < k})
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : Pi.basisFun F (Fin s) j = (m : F)⁻¹ • Pi.single j (m : F) := by
        ext l
        by_cases hl : l = j <;> simp [hl, hm']
      rw [e]
      exact W.smul_mem _ (h j)
    have hle : finrank F W ≤ k := by
      have h1 := finrank_span_finset_le_card (R := F)
        ((Finset.Iio k).image (fun k' (i : Fin s) => C i k'))
      have h2 : (((Finset.Iio k).image (fun k' (i : Fin s) => C i k') : Finset (Fin s → F)) :
          Set (Fin s → F)) = (fun k' i => C i k') '' {k' | k' < k} := by
        rw [Finset.coe_image, Finset.coe_Iio]
        rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_image_le.trans (Fin.card_Iio k).le)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd k.isLt (not_lt.2 hle)
  exact ((hC.2 k).2 _ (hint i) hi).trans (hsize i)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.One (lead)
namespace ArithFixedDegreeCond_45
variable {F ι : Type} [Field F] {s : ℕ}
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEqSubmatrix_2 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrixAux_306 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrixAux_306, Matrix.mul_apply]
/-- 逐点验证所需的τ'存在。 -/
theorem appEqRel (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]
/-- 分情形证明Nonempty。 -/
theorem eqZeroOrPosExfalsoMap [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have hNeA : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact hNeA (hV (funext fun i => (hι ⟨i⟩).elim))
/-- 化简后证明和式恒等式。 -/
theorem castLEEqSum (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl
end ArithFixedDegreeCond_45
open ArithFixedDegreeCond_45 in
/-- 改写后证明该结论。 -/
theorem hclosureHo : ArithFixedDegreeCond_45 := by
  intro hclosureImpl submodFrame_2 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨hHclosure, extAux_24, htLeRk⟩ := hclosureImpl F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := eqZeroOrPosExfalsoMap V hSt.1
  have key := submodFrame_2 F ι j (matrixAux_306 V C j) Φ S hHclosure extAux_24 T o o' ?_ ?_
  · rw [← castLEEqSum j (fun k => Real.log (infinitePlaceAux_2 V (fun i => C i k)))]
    simpa only [htLeRk] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := appEqRel τ₀ j τ
    have h := ho w hw τ'
    rw [matrixEqSubmatrix_2, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := appEqRel τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrixAux_306, Matrix.submatrix_submatrix] using h
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
open Module Matrix
namespace MatrixInjectiveCond
variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}
/-- 改写后证明Submodule.span恒等式。 -/
theorem submodEqTop_11 (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h
end MatrixInjectiveCond
open MatrixInjectiveCond in
/-- 改写后证明MatrixInjectiveCond。 -/
theorem hspanExistsLinearIndependent_2 : MatrixInjectiveCond := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, hspanA, hli⟩ := exists_linearIndependent' L M.row
  rw [submodEqTop_11 M h] at hspanA
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli hspanA.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
namespace NumFieldMatrixCond_13
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
/-- 由le_ciSup推出infinitePlaceAux_2的上界。 -/
theorem leCiSupFiniteRangeLe_2 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infinitePlaceAux_2 V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)
/-- 改写后证明infinitePlaceAux_2为正。 -/
theorem valuePos_110 (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < infinitePlaceAux_2 V a := by
  have hVa : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hVa
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (leCiSupFiniteRangeLe_2 V a w l)
end NumFieldMatrixCond_13
/-- 由valuePos_110推出该结论。 -/
theorem valuePos_47 : NumFieldMatrixCond_13 := fun _ _ _ _ _ _ _ V a =>
  ⟨NumFieldMatrixCond_13.leCiSupFiniteRangeLe_2 V a, NumFieldMatrixCond_13.valuePos_110 V a⟩
end Arithmetic.FixedDegree
end
end

/- P.M95314 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open NumberField Module
namespace ArithCond_105
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_20 (w : FinitePlace F) (x : 𝓞 F) (k : ℕ)
    (h₁ : x ∈ w.maximalIdeal.asIdeal ^ k)
    (h₂ : x ∉ w.maximalIdeal.asIdeal ^ (k + 1)) :
    w (x : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k)⁻¹ := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h₂ (Ideal.zero_mem _)
  have hm : multiplicity w.maximalIdeal.asIdeal (Ideal.span {x}) = k := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [emultiplicity_eq_coe, Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]
    exact ⟨h₁, h₂⟩
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  rw [hm] at h
  exact eq_inv_of_mul_eq_one_left h
/-- 由Ideal.add_mem推出属于给定集合。 -/
theorem bMemPow {R : Type} [CommRing R] (P : Ideal R) (k : ℕ) {a b : R} (ha : a ∈ P ^ k)
    (ha' : a ∉ P ^ (k + 1)) (hab : b - a ∈ P ^ (k + 1)) : b ∈ P ^ k ∧ b ∉ P ^ (k + 1) := by
  constructor
  · have h := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ k) hab) ha
    rwa [sub_add_cancel] at h
  · intro hb
    apply ha'
    have h := Ideal.sub_mem _ hb hab
    rwa [sub_sub_cancel] at h
/-- 由hlt推出所需的a存在。 -/
theorem aMemMaximalIdeal (w : FinitePlace F) (k : ℕ) :
    ∃ a : 𝓞 F, a ∈ w.maximalIdeal.asIdeal ^ k ∧ a ∉ w.maximalIdeal.asIdeal ^ (k + 1) := by
  have hlt : w.maximalIdeal.asIdeal ^ (k + 1) < w.maximalIdeal.asIdeal ^ k :=
    Ideal.pow_right_strictAnti _ w.maximalIdeal.ne_bot w.maximalIdeal.isPrime.ne_top
        (Nat.lt_succ_self k)
  obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt hlt
  exact ⟨a, ha, ha'⟩
/-- 由one_lt_absNorm推出绝对范数的上界。 -/
theorem idealBound_3 (w : FinitePlace F) : 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
/-- 由Real.log_nonneg推出对数非负。 -/
theorem logNonneg : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h
/-- 由整数约束推出对数为正。 -/
theorem logPos_4 (w : FinitePlace F) :
    0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  apply Real.log_pos
  have h := idealBound_3 w
  exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
/-- 清分母后证明乘积的上界。 -/
theorem oneLeLog_7 {x L : ℝ} {A : ℕ} (hA : 0 < A) (hx : 0 < x) (hL : 0 < L) :
    x ≤ A * (⌈x / (A * L)⌉₊ * L) ∧ (L ≤ x → (⌈x / (A * L)⌉₊ + 1) * L ≤ 3 * x) ∧
      (2 ≤ ⌈x / (A * L)⌉₊ → ⌈x / (A * L)⌉₊ * L ≤ 2 * x / A) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hCoeffMemL : 0 < (A : ℝ) * L := by positivity
  have hle := Nat.le_ceil (x / (A * L))
  have hlt := Nat.ceil_lt_add_one (div_nonneg hx.le hCoeffMemL.le)
  set k : ℕ := ⌈x / (A * L)⌉₊
  have hq : x / (A * L) * L = x / A := by field_simp
  refine ⟨?_, fun hOneLeLog => ?_, fun hk => ?_⟩
  · rw [div_le_iff₀ hCoeffMemL] at hle
    nlinarith
  · have h1 : (k : ℝ) * L < x / A * 1 + L := by nlinarith
    have h2 : x / A ≤ x := div_le_self hx.le hA'
    nlinarith
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (k : ℝ) ≤ 2 * (x / (A * L)) := by linarith
    have h2 : (k : ℝ) * L ≤ 2 * (x / (A * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
    rw [mul_assoc, hq] at h2
    rwa [mul_div_assoc]
end ArithCond_105
end Arithmetic.LeadInlCarrier
end
end
