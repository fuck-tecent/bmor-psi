import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent2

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

/-! 比较函数芽的深度与表示所需的规模。 -/

/- P.M48580 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
open Fintype (card)
namespace TowerCondTowerCond_2
/-- 归纳得 tower (h + k) x = tower h (tower k x)。 -/ private theorem towerEq (h k x : ℕ) : tower (h + k) x = tower h (tower k x) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement.tower, ih, AbcStatement.tower]
/-- 归纳得 (tower h) 单调。 -/ private theorem monotoneTower (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)
/-- 归纳得 x ≤ tower h x。 -/ private theorem yLeTower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le
/-- 归纳得 tower h x + 1 ≤ tower h (x + 1)。 -/ private theorem towerBoundAux_31 (h x : ℕ) : tower h x + 1 ≤ tower h (x + 1) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih =>
    rw [AbcStatement.tower, AbcStatement.tower]
    calc 2 ^ tower h x + 1 ≤ 2 ^ tower h x * 2 := by have := Nat.one_le_two_pow (n := tower h x); omega
      _ = 2 ^ (tower h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih
/-- 估计 2 * tower (h + 1) x 的上界。 -/ private theorem towerBoundAux_23 (h x : ℕ) : 2 * tower (h + 1) x ≤ tower (h + 1) (x + 1) := by
  rw [AbcStatement.tower, AbcStatement.tower]
  calc 2 * 2 ^ tower h x = 2 ^ (tower h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right (by norm_num) (towerBoundAux_31 h x)
/-- 取值为 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)。 -/ private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)
/-- 估计 towerAux (n + d) β 的上界。 -/ private theorem addLeTower_5 (n d β : ℕ) : towerAux (n + d) β ≤ tower 5 (top n d β) := by
  unfold towerAux top
  rw [show (5 : ℕ) = 4 + 1 from rfl, towerEq]
  refine monotoneTower 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = tower 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl
/-- 估计 top n d (2 * (g + 1)) + 2 的上界。 -/ private theorem topLePow_4 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith
/-- 估计 towerAux (n + d) (2 * (g + 1)) 的上界。 -/ private theorem addBound_121 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    towerAux (n + d) (2 * (g + 1)) ≤ towerAux_2 g :=
  (addLeTower_5 n d _).trans (monotoneTower 5 (by have := topLePow_4 hn hd; omega))
/-- 以 towerAux_2 g 作为左端的上界。 -/ private theorem addBound_179 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + towerAux (n + d) (2 * (g + 1))) ≤ towerAux_2 g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := addLeTower_5 n d (2 * (g + 1))
  rw [← hA] at hT
  have finsuppSingle_53 : d * (n + 1) ≤ tower 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (yLeTower 5 A)
  have h4 : 4 * tower 5 A ≤ tower 5 (A + 2) := by
    have h1 := towerBoundAux_23 4 A
    have h2 := towerBoundAux_23 4 (A + 1)
    have h3 : 2 * tower 5 A ≤ tower 5 (A + 1) := h1
    have h3Aux : 2 * tower 5 (A + 1) ≤ tower 5 (A + 2) := h2
    omega
  have hB : tower 5 (A + 2) ≤ towerAux_2 g := monotoneTower 5 (topLePow_4 hn hd)
  set T := tower 5 A
  set S := towerAux (n + d) (2 * (g + 1))
  omega
/-- 估计有限和的上界。 -/ private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _
/-- 给出有限和的等价表达式。 -/ private theorem supportEq_4 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]
/-- 以 n + 1 作为有限和的上界。 -/ private theorem mvPolyLeAdd {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (supportBound) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := supportBound _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]
/-- 以 1 作为左端的上界。 -/ private theorem mvPolyLeOne_45 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_11 {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    BddDegA b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(mvPolyLeOne_45 f).trans (by omega),
    (mvPolyLeAdd f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : BddDegA b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow
/-- 证明左端非零。 -/ private theorem mvPolyNeZero_6 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this
/-- 用有限和定义 mvPolyEmpty_2。 -/ private def mvPolyEmpty_2 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)
/-- 取值为 X none - mvPolyEmpty_2 n k。 -/ private def existsMvPolyAeval_2 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - mvPolyEmpty_2 n k
/-- 证明 (existsMvPolyAeval_2 n k) 满足规模界 b。 -/ private theorem boundedDegree_101 {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : BddDegA b (existsMvPolyAeval_2 n k) := by
  classical
  have hdegAux : (mvPolyEmpty_2 n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact mvPolyLeOne_45 _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (mvPolyEmpty_2 n k).support, ((mvPolyEmpty_2 n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact mvPolyLeAdd _
    | some i => simp [mvPolyEmpty_2, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold existsMvPolyAeval_2
  rw [sub_eq_add_neg]
  refine (supportBound _ _).trans ?_
  rw [supportEq_4]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le
/-- 取值为 k.elim (1 + ∑ i, x i) x。 -/ private def algMapIff {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x
/-- 区分条件成立与否，分段定义 arithmeticPoints。 -/ private def arithmeticPoints {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t
/-- 由 elim 构造 elimAux_33。 -/ private def elimAux_33 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0
/-- 化简左端为 1。 -/ private theorem matrixEqOne_28 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (elimAux_33 s (arithmeticPoints k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (elimAux_33 s (arithmeticPoints none t) : F)) = 1 := by
      ext s t
      simp [elimAux_33, arithmeticPoints, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (elimAux_33 s (arithmeticPoints (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [elimAux_33, arithmeticPoints, Matrix.mul_apply]
        · simp [elimAux_33, arithmeticPoints, Matrix.mul_apply, hs]
      · simp [elimAux_33, arithmeticPoints, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)
/-- 化简左端为 z k / ∏ k', z k'。 -/ private theorem elimEqProd {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : matrixDet_3 z elimAux_33 (arithmeticPoints k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => elimAux_33 s (arithmeticPoints k t) / z (arithmeticPoints k t)) =
      (Matrix.of fun s t : Fin n => (elimAux_33 s (arithmeticPoints k t) : F)) *
        Matrix.diagonal fun t => (z (arithmeticPoints k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [matrixDet_3, hM, Matrix.det_mul, matrixEqOne_28, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [arithmeticPoints, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (arithmeticPoints (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [arithmeticPoints]
      · exact Finset.prod_congr rfl fun t ht => by simp [arithmeticPoints, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]
/-- 证明 logHeight y = 0。 -/ private theorem logHeightEqZero {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have hNeA : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have hvAux : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq hNeA]
  simp [hvAux]
/-- 区分条件成立与否，分段定义 elimSucc。 -/ private def elimSucc {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0
/-- 比较对数高度与维数。 -/ private theorem finrankBound_15 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (algMapIff x) := by
  have hA : logHeight (elimSucc (F := F) n) = 0 := by
    refine logHeightEqZero _ (fun e => ?_) (0, none) (by simp [elimSucc])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [elimSucc, hj]
    · by_cases hj : j = 0
      · simp [elimSucc, hj]
      · by_cases h : j = i.succ <;> simp [elimSucc, hj, h]
  have hy : (fun j => ∑ k, elimSucc n (j, k) * algMapIff x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [elimSucc, algMapIff, Fintype.sum_option]
    | succ i => simp [elimSucc, algMapIff, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (elimSucc (F := F) n) (algMapIff x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith
/-- 证明 logNorm 非负。 -/ private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ MatrixLinearIndependentCondition.logNorm w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
/-- 证明集合的有限性。 -/ private theorem heightOneSpectrumMemAsIdeal {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, algMapIff x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩
/-- 选取 a 等，使所列约束同时成立。 -/ private theorem existsCardGen {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, algMapIff x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, matrixDet_3 (algMapIff x) elimAux_33 (a w) ≠ 0) ∧ (∀ w, matrixDet_3 (algMapIff x) elimAux_33 (b w) ≠ 0) ∧
      logHeight (algMapIff x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        MatrixLinearIndependentCondition.logNorm w ≤ infinitePlaceMult (matrixDet_3 (algMapIff x) elimAux_33) (fun I s => algMapIff x (I s)) a b := by
  set z := algMapIff x with ratFunc_83
  set P := ∏ k, z k with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with hJdef
  have hJA : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, matrixDet_3 z elimAux_33 (arithmeticPoints k) = J k := elimEqProd z hz
  choose submatEqMul hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw complexAux_8 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => arithmeticPoints (submatEqMul v), fun w => arithmeticPoints (kw w), fun v => by rw [hJ']; exact hJA _,
    fun w => by rw [hJ']; exact hJA _, ?_⟩
  have hfin := heightOneSpectrumMemAsIdeal x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), MatrixLinearIndependentCondition.logNorm w =
      ∑ w ∈ S, MatrixLinearIndependentCondition.logNorm w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have hgood : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have hFinitePlaceEq_3 : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [hPdef, map_prod]; exact Finset.prod_eq_one fun k _ => hgood w hw k
    simp [hJdef, map_div₀, hgood w hw, hwP]
  have hInfinitePlace_2 : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (hJA none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have hFinitePlace_3 : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (hJA none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have hJz : J = P⁻¹ • z := funext fun k => by simp [hJdef, div_eq_inv_mul]
    have hJ0Aux : J ≠ 0 := fun h => hJA none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← hJz, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hJ0Aux, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hInfinitePlace_2 v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (hFinitePlace_3 w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (hInfinitePlace_2 v).ne'), Real.log_prod (fun w _ => (hFinitePlace_3 w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra hwS
      exact hw (hFinitePlaceEq_3 w hwS)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ MatrixLinearIndependentCondition.logNorm w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, MatrixLinearIndependentCondition.logNorm w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra hwS
      exact hw (by simp [hFinitePlaceEq_3 w hwS, hc0 w hwS])
  rw [infinitePlaceMult]
  simp only [hJ', hkv, complexAux_8]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact logNonneg_3 w
  · simp [hgood w hw]
/-- 估计 logHeight₁ (x i) 的上界。 -/ private theorem logHeightCons_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _
/-- 给出 dualNum3 (existsMvPolyAeval_2 n) k 的等价表达式。 -/ private theorem dualNumberEqInr {n : ℕ} (k : Option (Fin n)) : dualNum3 (existsMvPolyAeval_2 n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [dualNum3, existsMvPolyAeval_2, mvPolyEmpty_2, map_sum]
/-- 证明条件 Tangent。 -/ private theorem tangentGtElim_2 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    Tangent (dualNum3 (existsMvPolyAeval_2 n)) (Sum.elim x (algMapIff x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => elimAux_33 s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [dualNumberEqInr, algMapIff, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (algMapIff x)) (pderiv (Sum.inr j) (dualNum3 (existsMvPolyAeval_2 n) i))) = 1 := by
      ext i j
      cases i <;> simp [dualNumberEqInr, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [dualNumberEqInr, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      elimAux_33, Finset.sum_ite_eq, Finset.filter_eq']
/-- 证明 H 满足规模界 e'。 -/ private theorem boundedDegree {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : BddDegA e H) (he : e ≤ e') :
    BddDegA e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
/-- 证明 Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c。 -/ private theorem expBd8 {g n d : ℕ} {Y N L S T sumFinite s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (hlowAux : T - N ≤ sumFinite)
    (hupAux : sumFinite ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (realAux_179 : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have diffExp : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with hLogEq_17
  have hα0 : 0 ≤ α := by positivity
  have hPowBound_88 : α * n ≤ 1 / (g + 2) := by
    rw [hLogEq_17, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hLogHeightEq_4 : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hPowBound_88 hY)
  set K : ℝ := d * Real.log (n + 1) + s with hLog4
  have hLogNonneg : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have hAddEq_21 : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have hOneEq_12 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have hidAux : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [hidAux]
    exact mul_le_mul_of_nonneg_left hAddEq_21 (by positivity)
  have hFinrankLeFactorial : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left diffExp (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have hCardEqBy_11 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [hLog4]; linarith
      _ ≤ c := hC
  rw [mul_add] at hOneEq_12
  linarith
end TowerCondTowerCond_2
open TowerCondTowerCond_2 in
/-- 证明条件 TowerCondTowerCond_2。 -/ theorem unfoldLeSelfPow : TowerCondTowerCond_2 := by
  intro _ hD g n hn F _ _ hHcoordEachEq x
  have hMaxEqAdd : g + 2 ≤ towerAux_2 g := by
    unfold towerAux_2
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (yLeTower 5 _)
  by_cases hz : ∃ k, algMapIff x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize towerAux_2 g = c at hMaxEqAdd
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, mvPolyNeZero_6 id, boundedDegreeMvPoly_11 (by omega) id, ?_⟩
      simpa [algMapIff] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, boundedDegreeMvPoly (by omega) i, by simpa [algMapIff] using hk⟩
  push Not at hz
  clear hMaxEqAdd
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have realAux_179 : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (existsMvPolyAeval_2 n) (by simp) (by simp; omega) (boundedDegree_101 hn2) F
    (Sum.elim x (algMapIff x)) _ (tangentGtElim_2 x)
  clear hD
  rcases hQ with hE | hallAux
  · left
    obtain ⟨H, hH0, boundedDegree_138, hAevalEq_5⟩ := hE
    exact ⟨H, hH0, boundedDegree boundedDegree_138 (addBound_121 hn hHcoordEachEq), hAevalEq_5⟩
  right
  obtain ⟨a, b, ha, hb, hlowAux⟩ := existsCardGen x hz
  have hupAux := hallAux (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear hallAux
  change infinitePlaceMult (matrixDet_3 (algMapIff x) elimAux_33) (fun I s => algMapIff x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (towerAux (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at hupAux
  have hC := addBound_179 hn hHcoordEachEq
  generalize towerAux (n + finrank ℚ F) (2 * (g + 1)) = s at hC hupAux
  generalize towerAux_2 g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => logHeightCons_2 x i
  exact expBd8 (logHeight_nonneg _) hS1 (finrankBound_15 x) hlowAux hupAux (by exact_mod_cast realAux_179)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)
end Arithmetic.V.SharpForm
end
end

/- P.M28238 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Fintype (card)
namespace LangCond_3
section Norms
variable (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F)
include hL
/-- 证明 1 ≤ w.bound N。 -/ private theorem oneLeBound (N : ℕ+) : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1
/-- 证明 Real.log (w.bound N) 非负。 -/ private theorem logNonneg_62 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg (oneLeBound hL w N)
/-- 给出 Real.log (w.bound (N * M)) 的等价表达式。 -/ private theorem logEq_127 (N M : ℕ+) :
    Real.log (w.bound (N * M)) = Real.log (w.bound N) + Real.log (w.bound M) := by
  rw [((hL F).2.1 w N M).2.1, Real.log_mul (zero_lt_one.trans_le (oneLeBound hL w N)).ne'
    (zero_lt_one.trans_le (oneLeBound hL w M)).ne']
/-- 给出 Real.log (w.bound (N ^ k)) 的等价表达式。 -/ private theorem logEq_53 (N : ℕ+) (k : ℕ) :
    Real.log (w.bound (N ^ k)) = k * Real.log (w.bound N) := by
  induction k with
  | zero =>
    have h := logEq_127 hL w 1 1
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ k ih =>
    rw [pow_succ, logEq_127 hL w, ih]
    push_cast
    ring
/-- 证明 w.bound N ≤ w.bound N'。 -/ private theorem boundBound {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (oneLeBound hL w N)) (oneLeBound hL w _)
/-- 估计 Real.log (w.bound (logA N S)) 的上界。 -/ private theorem logBound_504 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') :
    Real.log (w.bound (logA N S)) ≤ Real.log (w.bound (logA N S')) := by
  refine Real.log_le_log (zero_lt_one.trans_le (oneLeBound hL w _)) (boundBound hL w ?_)
  simp only [logA, PNat.pow_coe, PNat.mul_coe]
  refine (pow_dvd_pow_of_dvd (mul_dvd_mul_left _ ?_) S).trans (pow_dvd_pow _ h)
  simp only [factorial, PNat.mk_coe]
  exact Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 w.norm (∏ i, f i) = ∏ i, w.norm (f i)。 -/ private theorem normEq_25 {ι : Type} [Fintype ι] (f : ι → F) :
    w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ
/-- 证明 w.norm x 为正。 -/ private theorem normPos {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x 1).2.2.1 fun h => hx ((((hL F).1 w x 1).2.2.2.1).1 h.symm)
/-- 证明 normNormFinrank w x ≤ w.logNorm。 -/ private theorem unfoldLeRflLe_3 {ι : Type} (x : ι → F) : normNormFinrank w x ≤ w.logNorm := by
  unfold normNormFinrank
  split_ifs
  · exact le_rfl
  · exact ((hL F).2.1 w 1 1).2.2.1
end Norms
/-- 证明 v (1 + y) = 1。 -/ private theorem addEqOne_4 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F}
    (hy : v y < 1) : v (1 + y) = 1 := by
  have h1 : v 1 = 1 := by rw [FinitePlace.coe_apply]; exact map_one _
  have hn : v (-y) = v y := by
    rw [FinitePlace.coe_apply, FinitePlace.coe_apply]
    exact AbsoluteValue.map_neg _ y
  have hle : v (1 + y) ≤ 1 :=
    (FinitePlace.add_le v 1 y).trans (by rw [h1]; exact max_le le_rfl hy.le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h2 := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, h1, hn] at h2
  exact absurd (h2.trans_lt (max_lt hlt hy)) (lt_irrefl 1)
/-- 选取满足所列约束的 S。 -/ private theorem logBd8 (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F)
    (N : ℕ+) {n : ℕ} (y : Fin n → F) (hy : ∀ i, w.norm (y i) ≤ w.bound N) (hy0 : ∀ i, y i ≠ 0) :
    ∃ S : Finset (Fin n), (∀ i, (if i ∈ S then 1 + y i else y i) ≠ 0) ∧
      ∑ i, Real.log (w.norm (if i ∈ S then 1 + y i else y i)) +
        normNormFinrank w (fun i => if i ∈ S then 1 + y i else y i) ≤ (n + 1) * Real.log (w.bound N) := by
  have hB := logNonneg_62 hL w N
  by_cases hc : ∃ v : FinitePlace F, w = Sum.inr v ∧ w.bound N = 1
  · obtain ⟨v, rfl, hb1⟩ := hc
    set S : Finset (Fin n) := Finset.univ.filter fun i => v (y i) < 1 with hS
    have honeA : ∀ i, v (if i ∈ S then 1 + y i else y i) = 1 := by
      intro i
      by_cases hi : v (y i) < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hS] using hi))]
        exact addEqOne_4 v hi
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hS] using hi))]
        have h := hy i
        rw [hb1] at h
        exact le_antisymm h (not_lt.1 hi)
    refine ⟨S, fun i => FinitePlace.pos_iff.1 (by rw [honeA i]; exact one_pos), ?_⟩
    have hch : normNormFinrank (Sum.inr v : PlaceA F) (fun i => if i ∈ S then 1 + y i else y i) = 0 := by
      unfold normNormFinrank
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_exists.2 fun i h => h (honeA i)))]
    have hsum :
        ∑ i, Real.log (PlaceA.norm (Sum.inr v : PlaceA F) (if i ∈ S then 1 + y i else y i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [show PlaceA.norm (Sum.inr v : PlaceA F) _ = v _ from rfl, honeA i, Real.log_one]
    rw [hsum, hch]
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hB
    linarith
  · refine ⟨∅, fun i => by simpa using hy0 i, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hsum : ∑ i, Real.log (w.norm (y i)) ≤ n * Real.log (w.bound N) := by
      calc ∑ i, Real.log (w.norm (y i)) ≤ ∑ _i : Fin n, Real.log (w.bound N) :=
            Finset.sum_le_sum fun i _ => Real.log_le_log (normPos hL w (hy0 i)) (hy i)
        _ = n * Real.log (w.bound N) := by simp
    have hch : normNormFinrank w (fun i => y i) ≤ Real.log (w.bound N) := by
      by_cases hb1 : w.bound N = 1
      · rcases w with v | v
        · unfold normNormFinrank
          split_ifs
          · exact hB
          · exact hB
        · exact absurd ⟨v, rfl, hb1⟩ hc
      · exact (unfoldLeRflLe_3 hL w _).trans (((hL F).2.1 w N 1).2.2.2 hb1)
    linarith
/-- 给出 matrixDet_2 D u * ∏ i, u i 的等价表达式。 -/ private theorem prodEq_174 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    matrixDet_2 D u * ∏ i, u i = arithmeticEqMvPoly D u := by
  have hj : arithmeticEqMvPoly D u = (Matrix.of fun a i => D a (u i)).det := by
    rw [arithmeticEqMvPoly, ← Matrix.det_transpose]
    rfl
  have h : (Matrix.of fun a i => D a (u i)) = Matrix.of fun a i => u i * (D a (u i) / u i) := by
    ext a i
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_row u (Matrix.of fun a i => D a (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [hj, h, h', matrixDet_2, mul_comm]
/-- 证明 1000 * dimA a k ≤ dimA a (k + 1)。 -/ private theorem dimBound_31 (a k : ℕ) : 1000 * dimA a k ≤ dimA a (k + 1) := by
  rw [dimEq_5]
  exact Nat.mul_le_mul_right _ (by omega)
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem sizeLeRfl_2 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.MidMask a X L k) (hALeL : a ≤ L') (hle : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' :=
  ⟨h.1, hALeL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (sizeAux_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hle) hs)⟩
section PairComm
variable (hR : CharZeroGermCond) {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {a L : ℕ}
include hR
/-- 证明函数属于指定子环且规模受控。 -/ private theorem leRfl_28 {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {f : 𝒢.K} (hf : 𝒢.CoeffEvalH 2 L₁ f) :
    𝒢.CoeffEvalH 2 L₂ f :=
  (hR F 𝒢 0 2 L₁).1 2 L₂ f (by norm_num) le_rfl h hf
/-- 证明函数属于指定子环且规模受控。 -/ private theorem dimAux_15 (pNat_3 : 𝒢.MidMask a 2 L 3) {f : 𝒢.K} (hf : 𝒢.CoeffEvalH 2 L f)
    (k : Fin 𝒢.s) : 𝒢.CoeffEvalH 2 (L + dimA a 2) (𝒢.D k f) :=
  (hR F 𝒢 a 2 L).2.2.2.2.2.1 f (𝒢.D k) (𝒢.sizeDim (by norm_num) pNat_3) hf
    fun i => ((hR F 𝒢 a 2 L).2.1 le_rfl).1.2 k i
/-- 证明函数属于指定子环且规模受控。 -/ private theorem dimAux_26 (hsa : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalH 2 L f) (hg : 𝒢.CoeffEvalH 2 L g) : 𝒢.CoeffEvalH 2 (L + dimA a 1) (f * g) :=
  polynomialEq_5 𝒢 (hR F 𝒢 a 2 L).2.2.2.1 hsa ha hALeL le_rfl hf hg
omit hR in
/-- 证明函数属于指定子环且规模受控。 -/ private theorem isRegularDet_2 (hgateAux : PrimeCharPCond_4) (pNat_3 : 𝒢.MidMask a 2 L 3)
    (M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K) (hM : ∀ i j, 𝒢.CoeffEvalH 2 (L + dimA a 2 + dimA a 1) (M i j)) :
    𝒢.CoeffEvalH 2 (L + dimA a 2 + dimA a 1 + dimA a 2) M.det := by
  have c2 : 1000 * dimA a 2 ≤ dimA a 3 := dimBound_31 a 2
  have c1 : 1000 * dimA a 1 ≤ dimA a 2 := dimBound_31 a 1
  have hALeL := pNat_3.2.1
  have h := hgateAux F 𝒢 a 2 (L + dimA a 2 + dimA a 1) (sizeLeRfl_2 pNat_3 (by omega) (by omega))
  exact (h.2.1 (Fin 𝒢.s) M (by simpa using pNat_3.1) hM).1
/-- 证明函数属于指定子环且规模受控。 -/ private theorem dimAux_22 (hgateAux : PrimeCharPCond_4) (pNat_3 : 𝒢.MidMask a 2 L 3) (ha : 0 < a)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.CoeffEvalH 2 L (u i)) :
    𝒢.CoeffEvalH 2 (L + dimA a 2 + dimA a 1 + dimA a 2) (matrixDet_2 𝒢.D u) := by
  have hc := dimPos a 2
  have hALeL := pNat_3.2.1
  have h := isRegularDet_2 𝒢 hgateAux pNat_3 (Matrix.of fun k i => 𝒢.D k (u i) / u i) fun k i => by
    have hinv := ((hR F 𝒢 a 2 L).2.2.2.2.1 (u i) (𝒢.sizeDim (by norm_num) pNat_3) (hu i)).2
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact dimAux_26 hR 𝒢 pNat_3.1 ha (by omega) (dimAux_15 hR 𝒢 pNat_3 (hu i) k)
      (leRfl_28 hR 𝒢 (by omega) hinv)
  exact h
/-- 证明函数属于指定子环且规模受控。 -/ private theorem dimAux_20 (hgateAux : PrimeCharPCond_4) (pNat_3 : 𝒢.MidMask a 2 L 3)
    {u : Fin 𝒢.s → 𝒢.K} (hu : ∀ i, 𝒢.CoeffEvalH 2 L (u i)) :
    𝒢.CoeffEvalH 2 (L + dimA a 2 + dimA a 1 + dimA a 2) (arithmeticEqMvPoly 𝒢.D u) := by
  have h := isRegularDet_2 𝒢 hgateAux pNat_3 (Matrix.of fun i k => 𝒢.D k (u i)) fun i k =>
    leRfl_28 hR 𝒢 (by omega) (dimAux_15 hR 𝒢 pNat_3 (hu i) k)
  exact h
end PairComm
end LangCond_3
open LangCond_3 in
/-- 证明条件 LangCond_3。 -/ theorem langCond_7 : LangCond_3 := by
  intro hPL hR hgateAux hPdimT F _ _ 𝒢 a L s t b w N pNat_3 ht hb htwAux
  dsimp only
  unfold Germ.LogNormCond
  have hsa : 𝒢.s ≤ a := pNat_3.1
  have hALeL : a ≤ L := pNat_3.2.1
  have c1 : 1000 * dimA a 1 ≤ dimA a 2 := dimBound_31 a 1
  have c2 : 1000 * dimA a 2 ≤ dimA a 3 := dimBound_31 a 2
  have c3A : 1000 * dimA a 3 ≤ dimA a 4 := dimBound_31 a 3
  have ofNatH : 1000 * dimA a 4 ≤ dimA a 5 := dimBound_31 a 4
  have c0 := dimPos a 1
  have hc0 : dimA a 0 = 1 := by simp [dimA]
  have hDimEq_20 : 𝒢.MidMask a 2 (L + dimA a 2 + dimA a 1 + dimA a 2 + dimA a 1) 0 :=
    sizeLeRfl_2 pNat_3 (by omega) (by omega)
  have hPowLeJ_5 := logBound_504 hPL w N (sizeBound_2
    (show L + dimA a 2 + dimA a 1 + dimA a 2 + dimA a 1 + dimA a 4 ≤ L + dimA a 5 by omega))
  have hN' : Real.log (w.bound (N ^ (𝒢.s + 1) * logA N (size (L + dimA a 5)))) =
      (𝒢.s + 1) * Real.log (w.bound N) + Real.log (w.bound (logA N (size (L + dimA a 5)))) := by
    rw [logEq_127 hPL w, logEq_53 hPL w]
    push_cast
    ring
  have hB := logNonneg_62 hPL w N
  have hB' := mul_nonneg (by positivity : (0 : ℝ) ≤ 𝒢.s + 1) hB
  have hΛ := oneLeBound hPL w
    (logA N (size (L + dimA a 2 + dimA a 1 + dimA a 2 + dimA a 1 + dimA a 4)))
  have htT : ∀ j, 𝒢.CoeffEvalH 2 (L + dimA a 2 + dimA a 1 + dimA a 2 + dimA a 1) (t j) :=
    fun j => leRfl_28 hR 𝒢 (by omega) (ht j)
  have hMem_21 : b ∈ 𝒢.z.A := hb.1
  have htA : ∀ j, t j ∈ 𝒢.z.A := fun j => (ht j).1
  have hl1Aux := (hPL F).1 w
  have hIdealEq_5 : w.norm 0 = 0 := ((hl1Aux 0 0).2.2.2.1).2 rfl
  refine ⟨fun Φ hΦ hcountA hByEq_146 hcountAux_3 => ?_, fun hcountA hO => ?_⟩
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at hcountA
      omega
    have : Fintype Φ := hΦ.fintype
    have hcard : card (Fin s) + card (Fin 𝒢.s → Φ) ≤ a := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.toFinset_card,
        ← Set.ncard_eq_toFinset_card']
      exact hcountA
    have hsize : ∀ j : Fin 𝒢.s → Φ, 𝒢.CoeffEvalH 2 (L + dimA a 2 + dimA a 1 + dimA a 2 + dimA a 1)
        (b * matrixDet_2 𝒢.D fun i => (j i : 𝒢.K)) := fun j =>
      dimAux_26 hR 𝒢 hsa ha (by omega) (leRfl_28 hR 𝒢 (by omega) hb)
        (dimAux_22 hR 𝒢 hgateAux pNat_3 ha fun i => hByEq_146 _ (j i).2)
    obtain ⟨j, hj0, hj⟩ := hPdimT F (Fin s) (Fin 𝒢.s → Φ) 𝒢 a _ t
      (fun j => b * matrixDet_2 𝒢.D fun i => (j i : 𝒢.K)) hDimEq_20 hcard htT hsize
      (fun O hO => by
        obtain ⟨u, hu, h1⟩ := hcountAux_3 O hO
        exact ⟨fun i => ⟨u i, hu i⟩, h1⟩) w N htwAux
    set u : Fin 𝒢.s → 𝒢.K := fun i => (j i : 𝒢.K) with hu
    have hJA : matrixDet_2 𝒢.D u ∈ 𝒢.z.A := (dimAux_22 hR 𝒢 hgateAux pNat_3 ha fun i => hByEq_146 _ (j i).2).1
    have hJ0Aux : matrixDet_2 𝒢.D u ≠ 0 := right_ne_zero_of_mul hj0
    rw [algMap2 𝒢.z hMem_21 hJA, (hl1Aux _ _).1] at hj
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val (matrixDet_2 𝒢.D u)) := by
      by_contra h
      push Not at h
      exact absurd (hj.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have hb0Aux : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (hl1Aux _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hFractionalIdealDistinct_3 : 0 < w.norm (𝒢.z.val (matrixDet_2 𝒢.D u)) := lt_of_le_of_ne (hl1Aux _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have diffExp := Real.log_le_log one_pos hj
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul hb0Aux.ne' hFractionalIdealDistinct_3.ne']
      at diffExp
    refine ⟨u, fun i => (j i).2, hJ0Aux, ?_⟩
    have hch := unfoldLeRflLe_3 hPL w (𝒢.z.val ∘ u)
    rw [hN']
    linarith
  · have ha : 0 < a := by
      by_contra h0
      have h1 : 𝒢.s = 0 := by omega
      rw [h1, pow_zero] at hcountA
      omega
    have hcard : card (Fin s) + card (Fin 𝒢.s → Fin s) ≤ a := by
      simpa [Fintype.card_fun, Fintype.card_fin] using hcountA
    obtain ⟨I, hI0, hI⟩ := hPdimT F (Fin s) (Fin 𝒢.s → Fin s) 𝒢 a _ t
      (fun I => b * arithmeticEqMvPoly 𝒢.D (t ∘ I)) hDimEq_20 hcard htT
      (fun I => dimAux_26 hR 𝒢 hsa ha (by omega) (leRfl_28 hR 𝒢 (by omega) hb)
        (dimAux_20 hR 𝒢 hgateAux pNat_3 fun i => ht (I i))) hO w N htwAux
    set J := arithmeticEqMvPoly 𝒢.D (t ∘ I) with hJdef
    have hJA : J ∈ 𝒢.z.A := (dimAux_20 hR 𝒢 hgateAux pNat_3 fun i => ht (I i)).1
    have hJ0Aux : J ≠ 0 := right_ne_zero_of_mul hI0
    have ht0Aux : ∀ i, t (I i) ≠ 0 := fun i h0 => hJ0Aux (by
      rw [hJdef, arithmeticEqMvPoly]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun k => by simp [h0])
    rw [algMap2 𝒢.z hMem_21 hJA, (hl1Aux _ _).1] at hI
    have hpos : 0 < w.norm (𝒢.z.val b) * w.norm (𝒢.z.val J) := by
      by_contra h
      push Not at h
      exact absurd (hI.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hΛ) h))
        (by norm_num)
    have hb0Aux : 0 < w.norm (𝒢.z.val b) := lt_of_le_of_ne (hl1Aux _ 1).2.2.1 fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hFractionalIdealDistinct_3 : 0 < w.norm (𝒢.z.val J) := lt_of_le_of_ne (hl1Aux _ 1).2.2.1 fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have diffExp := Real.log_le_log one_pos hI
    rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_mul hb0Aux.ne' hFractionalIdealDistinct_3.ne']
      at diffExp
    have hzJ : 𝒢.z.val J ≠ 0 := fun h => by rw [h, hIdealEq_5] at hFractionalIdealDistinct_3; exact lt_irrefl _ hFractionalIdealDistinct_3
    have hMatrixDetEq_14 : matrixDet_2 𝒢.D (t ∘ I) ∈ 𝒢.z.A :=
      (dimAux_22 hR 𝒢 hgateAux pNat_3 ha fun i => ht (I i)).1
    have hy0 : ∀ i, 𝒢.z.val (t (I i)) ≠ 0 := by
      have hprodA : 𝒢.z.val J = 𝒢.z.val (matrixDet_2 𝒢.D (t ∘ I)) * ∏ i, 𝒢.z.val (t (I i)) := by
        rw [hJdef, ← prodEq_174 𝒢.D (t ∘ I) ht0Aux,
          algMap2 𝒢.z hMatrixDetEq_14 (prodEq_4 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).1,
          (prodEq_4 𝒢.z Finset.univ (t ∘ I) fun i _ => htA _).2]
        rfl
      rw [hprodA] at hzJ
      exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hzJ) i (Finset.mem_univ i)
    obtain ⟨S, hS0, hclosedAux⟩ := logBd8 hPL w N (fun i => 𝒢.z.val (t (I i)))
      (fun i => htwAux (I i)) hy0
    set u : Fin 𝒢.s → 𝒢.K := fun i => if i ∈ S then 1 + t (I i) else t (I i) with hu
    have hMem_23 : ∀ i, u i ∈ 𝒢.z.A := fun i => by
      simp only [hu]
      split_ifs
      · exact 𝒢.z.A.add_mem 𝒢.z.A.one_mem (htA _)
      · exact htA _
    have hvalAux : 𝒢.z.val ∘ u =
        fun i => if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)) := by
      funext i
      simp only [Function.comp_apply, hu]
      split_ifs
      · rw [addNeRat 𝒢.z 𝒢.z.A.one_mem (htA _), valEqOne]
      · rfl
    have hDetDistinct : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => by
      have h := congrFun hvalAux i
      simp only [Function.comp_apply] at h
      rw [h]
      exact hS0 i
    have hu0 : ∀ i, u i ≠ 0 := fun i h0 => hDetDistinct i (by rw [h0, valEqZero2])
    have hjacImpl : arithmeticEqMvPoly 𝒢.D u = J := by
      rw [hJdef, arithmeticEqMvPoly, arithmeticEqMvPoly]
      congr 1
      ext i k
      simp only [Matrix.of_apply, hu, Function.comp_apply]
      split_ifs <;> simp
    have hkeyAux : matrixDet_2 𝒢.D u * ∏ i, u i = J := (prodEq_174 𝒢.D u hu0).trans hjacImpl
    have hGenNeMulNeZero : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hu0 i
    have hLogLeAdd_3 : matrixDet_2 𝒢.D u ∈ 𝒢.z.A := by
      rw [eq_div_of_mul_eq hGenNeMulNeZero hkeyAux, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      exact 𝒢.z.A.mul_mem hJA (𝒢.z.A.prod_mem fun i _ => 𝒢.isLocal _ (hMem_23 i) (hDetDistinct i))
    have hLogNonneg : matrixDet_2 𝒢.D u ≠ 0 := fun h0 => hJ0Aux (by rw [← hkeyAux, h0, zero_mul])
    have hSmId5 : 𝒢.z.val J = 𝒢.z.val (matrixDet_2 𝒢.D u) * ∏ i, 𝒢.z.val (u i) := by
      rw [← hkeyAux, algMap2 𝒢.z hLogLeAdd_3 (prodEq_4 𝒢.z Finset.univ _ fun i _ => hMem_23 i).1,
        (prodEq_4 𝒢.z Finset.univ _ fun i _ => hMem_23 i).2]
    have hzlImpl : 𝒢.z.val (matrixDet_2 𝒢.D u) ≠ 0 := fun h => hzJ (by rw [hSmId5, h, zero_mul])
    have real56 : Real.log (w.norm (𝒢.z.val J)) = Real.log (w.norm (𝒢.z.val (matrixDet_2 𝒢.D u))) +
        ∑ i, Real.log (w.norm (𝒢.z.val (u i))) := by
      rw [hSmId5, (hl1Aux _ _).1, normEq_25 hPL w, Real.log_mul (normPos hPL w hzlImpl).ne'
        (Finset.prod_ne_zero_iff.2 fun i _ => (normPos hPL w (hDetDistinct i)).ne'),
        Real.log_prod fun i _ => (normPos hPL w (hDetDistinct i)).ne']
    have hsum : ∑ i, Real.log (w.norm (𝒢.z.val (u i))) =
        ∑ i, Real.log (w.norm (if i ∈ S then 1 + 𝒢.z.val (t (I i)) else 𝒢.z.val (t (I i)))) :=
      Finset.sum_congr rfl fun i _ => by rw [← Function.comp_apply (f := 𝒢.z.val), hvalAux]
    refine ⟨u, fun i => ?_, hLogNonneg, ?_⟩
    · simp only [hu]
      split_ifs
      · exact Or.inr ⟨I i, rfl⟩
      · exact Or.inl ⟨I i, rfl⟩
    · rw [hvalAux, hN']
      linarith
end Arithmetic.V.SharpForm
end
end

/- P.M78574 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.IsComplete
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
/-- 证明 1 ≤ O.valuation c。 -/ private theorem oneLeVal_2 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _
/-- 归纳得 z.val (x ^ m) = z.val x ^ m。 -/ private theorem powEq_90 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x : K}
    (hx : x ∈ z.A) (m : ℕ) : z.val (x ^ m) = z.val x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, valEqOne]
  | succ k ih => rw [pow_succ, algMap2 z (pow_mem hx k) hx, ih, pow_succ]
/-- 证明 z.val x⁻¹ = (z.val x)⁻¹ 等条件。 -/ private theorem algebraMapMulInvCancelEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x : K}
    (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← algMap2 z hx hx', mul_inv_cancel₀ h0, valEqOne]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩
/-- 证明 w.bound N ≤ w.bound N'。 -/ private theorem boundBound {F : Type} [Field F] [NumberField F] (hl : NumFieldPlaceCond)
    (w : PlaceA F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith
/-- 证明 logA N S ∣ logA N S'。 -/ private theorem logDivisibility_2 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') : logA N S ∣ logA N S' := by
  unfold logA
  have h1 : factorial (2 ^ S) ∣ factorial (2 ^ S') :=
    PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h))
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left N h1) S).trans (pow_dvd_pow _ h)
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem sizeBoundPowLePowRight {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ}
    (h : 𝒢.MidMask a X L k) (hL : L ≤ L') (hle : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs => h.2.2.2 H hH
    (sizeAux_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hle) hs)⟩
/-- 证明 L < size L。 -/ private theorem lLtSize (L : ℕ) : L < size L :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
/-- 以 w.bound (logA N (size (L + dimA a 5))) 作为左端的上界。 -/ private theorem normLeBound_3 (hl : NumFieldPlaceCond) (updateAux_19 : CharZeroGermCond) (hT : NumFieldGermCond)
    {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) {a L s m : ℕ} {t : Fin s → 𝒢.K}
    {f σ : 𝒢.K} (hP : 𝒢.MidMask a 2 L 3) (hs : s < a) (charZeroSubEqZero : m ≤ a) (ht : ∀ j, 𝒢.CoeffEvalH 2 L (t j))
    (hf : 𝒢.CoeffEvalH 2 L f) (hσ : 𝒢.CoeffEvalH 2 L σ)
    (hsecImpl : ∀ O : ValuationSubring 𝒢.K, ArithCond_2 O t → σ * f ^ m ∈ O) (w : PlaceA F) (N : ℕ+)
    (hw : ∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) :
    w.norm (𝒢.z.val σ * 𝒢.z.val f ^ m) ≤ w.bound (logA N (size (L + dimA a 5))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  have ha : 0 < a := by omega
  have hALeL : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) = m + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have finsuppSingle_53 : MatDer 2 (size L) (monomial d (1 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial d one_ne_zero, hd]
      have := lLtSize L
      omega
    · simp only [supportCoeff, support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        coeff_monomial, ite_true, Int.natAbs_one]
      exact Nat.one_le_two_pow
  have hden : aeval ![σ, f] (monomial d (1 : ℤ)) = σ * f ^ m := by
    simp [d, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hb : 𝒢.CoeffEvalH 2 (L + dimA a 1) (σ * f ^ m) := by
    have h := (updateAux_19 F 𝒢 a 2 L).2.2.2.1 (Fin 2) ![σ, f] (monomial d 1) hsa hALeL le_rfl
      (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
      (fun l => by fin_cases l <;> simpa) finsuppSingle_53
    rwa [hden] at h
  have hvalAux : 𝒢.z.val (σ * f ^ m) = 𝒢.z.val σ * 𝒢.z.val f ^ m := by
    rw [algMap2 𝒢.z hσ.1 (pow_mem hf.1 m), powEq_90 𝒢.z hf.1]
  rw [← hvalAux]
  by_cases hb0Aux : σ * f ^ m = 0
  · rw [hb0Aux, valEqZero2, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  have hc1 := dimPos a 1
  have hMaxEqLeMaxRight_4 : 2 * dimA a 1 ≤ dimA a 2 := dimBound_6 a 1
  have hPowEqPowLePowRight_16 : 2 * dimA a 2 ≤ dimA a 3 := dimBound_6 a 2
  have hDimEqDimBound : 2 * dimA a 3 ≤ dimA a 4 := dimBound_6 a 3
  have hDimEqHj : 2 * dimA a 4 ≤ dimA a 5 := dimBound_6 a 4
  have hR1 : 𝒢.MidMask a 2 (L + dimA a 1) 0 := sizeBoundPowLePowRight 𝒢 hP (by omega) (by rw [dimEqOne]; omega)
  have hAevalEqMapInv : 𝒢.CoeffEvalH 2 (L + dimA a 1 + 1) (σ * f ^ m)⁻¹ :=
    ((updateAux_19 F 𝒢 a 2 (L + dimA a 1)).2.2.2.2.1 _ hR1 hb).2
  have hR2Impl : 𝒢.MidMask a 2 (L + dimA a 1 + 1) 0 :=
    sizeBoundPowLePowRight 𝒢 hP (by omega) (by rw [dimEqOne]; omega)
  obtain ⟨-, -, hT'⟩ := hT F (Fin s) (Fin 1) 𝒢 a (L + dimA a 1 + 1) t (fun _ => (σ * f ^ m)⁻¹) hR2Impl
    (by simp only [Fintype.card_fin]; omega)
    (fun j => 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) (ht j)) (fun _ => hAevalEqMapInv)
    (fun O hO => ⟨0, oneLeVal_2 O (inv_ne_zero hb0Aux)
      (by rw [inv_inv]; exact hsecImpl O hO)⟩) w N hw
  obtain ⟨hinv, hNeA⟩ := algebraMapMulInvCancelEq 𝒢.z hb.1 hAevalEqMapInv.1 hb0Aux
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (𝒢.z.val (σ * f ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => hNeA (((hN w _ 0).2.2.2.1).1 h.symm)
  rw [← div_eq_mul_inv, one_le_div hpos] at hT'
  exact hT'.trans (boundBound hl w (logDivisibility_2 N
    (sizeBound_2 (show L + dimA a 1 + 1 + dimA a 4 ≤ L + dimA a 5 by omega))))
/-- 给出 optionEquivLeft ℤ σ (pderiv none P) 的等价表达式。 -/ private theorem optionEquivLeftEqPoly_2 {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [Derivation.leibniz, hp, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some] <;> ring
/-- 归纳得含多项式取值的等式。 -/ private theorem optionEquivLeftEqAeval_4 {σ F : Type} [Field F] (w : σ → F) (y : F)
    (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
/-- 估计 logHeight₁ (𝒢.z.val (𝒢.T i)) 的上界。 -/ private theorem logHeightLeSize (updateAux_19 : CharZeroGermCond) (integralNormalizationAux : InrInlCarrier) (hBd : MvPolyBddDegreeCond)
    {G : ℕ → ℕ} (hR : Lang.NumFieldPolyCond G) {F : Type} [Field F] [NumberField F] (𝒢 : Germ F)
    {a L : ℕ} (hP : 𝒢.MidMask a 2 L 3) (ha : 0 < a) {σ : Fin (𝒢.s + 1) → 𝒢.K}
    (hσ : ∀ l, 𝒢.CoeffEvalH 2 L (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) (i : Fin 𝒢.s) :
    logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      G (size (L + 1 + dimA a 1 + dimA a 2)) *
        (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) := by
  classical
  set r : Fin 𝒢.s → 𝒢.K := fun l => σ l.succ / σ 0 with maxAux_116
  have hALeL : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  have hc1 := dimPos a 1
  have hMaxEqLeMaxRight_4 : 2 * dimA a 1 ≤ dimA a 2 := dimBound_6 a 1
  have hPowEqPowLePowRight_16 : 2 * dimA a 2 ≤ dimA a 3 := dimBound_6 a 2
  have hR0Aux : 𝒢.MidMask a 2 L 0 := 𝒢.sizeDim (by norm_num) hP
  have hDivPosEq := (updateAux_19 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) hR0Aux (hσ 0)
  have hr : ∀ l, 𝒢.CoeffEvalH 2 (L + 1 + dimA a 1) (r l) := fun l => by
    have h := polynomialEq_5 𝒢 (updateAux_19 F 𝒢 a 2 (L + 1)).2.2.2.1 hsa ha (by omega) le_rfl
      (𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) (hσ l.succ)) hDivPosEq.2
    simpa [maxAux_116, div_eq_mul_inv] using h
  have hR3 : 𝒢.MidMask a 2 (L + 1 + dimA a 1) 2 := sizeBoundPowLePowRight 𝒢 hP (by omega) (by omega)
  have hLeRflEq_24 : 𝒢.CoeffEvalH 2 (L + 1 + dimA a 1) (𝒢.T i) :=
    𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) (((updateAux_19 F 𝒢 a 2 L).2.1 le_rfl).2 i)
  have hderAux : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (r b) = 0) → d (𝒢.T i) = 0 := by
    intro d hd
    have hli : LinearIndependent 𝒢.K fun b j => 𝒢.D j (r b) := ((integralNormalizationAux F 𝒢 (Fin 𝒢.s) r).1).1 hind
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b j => 𝒢.D j (r b)
    have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hM
    have hsum := (updateAux_19 F 𝒢 a 2 L).2.2.1 d
    have hvAux : M.mulVec (fun j => d (𝒢.T j)) = M.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext b
      have h : d (r b) = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
        have h1 : ⇑(∑ j, d (𝒢.T j) • 𝒢.D j) = ∑ j, ⇑(d (𝒢.T j) • 𝒢.D j) :=
          map_sum Derivation.coeFnAddMonoidHom _ _
        calc d (r b) = (∑ j, d (𝒢.T j) • 𝒢.D j) (r b) := by rw [← hsum]
          _ = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
            rw [h1, Finset.sum_apply]
            simp [Derivation.smul_apply]
      rw [hd b] at h
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact congrFun (hinj hvAux) i
  obtain ⟨P, hPs, hPe, hNatDegreeLeN⟩ := (integralNormalizationAux F 𝒢 (Fin 𝒢.s) r).2 a 2 (L + 1 + dimA a 1) (𝒢.T i) hR3 hind hr
    hLeRflEq_24 hderAux
  set g₀ := size (L + 1 + dimA a 1 + dimA a 2) with hg₀
  have hbdd : BddDegA g₀ P := ⟨hPs.1, hPs.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hopt, -⟩ :=
    hBd (Fin 𝒢.s) (Fin 𝒢.s) g₀ g₀ 0 0
  set R := optionEquivLeft ℤ (Fin 𝒢.s) P
  set w : Fin 𝒢.s → F := 𝒢.z.val ∘ r with starAux_8
  set x := 𝒢.z.val (𝒢.T i)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim (𝒢.T i) r ∈ 𝒢.z.A := by
    rintro (_ | l)
    · exact 𝒢.mem i
    · exact (hr l).1
  have hfunAux : (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (𝒢.T i) r)) = fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  have oneLeExpExp : R.eval₂ (aeval w).toRingHom x = 0 := by
    rw [optionEquivLeftEqAeval_4, ← hfunAux]
    have h := (mvPolyEq_3 𝒢.z _ hmem P).2
    rw [hPe, valEqZero2] at h
    exact h.symm
  have hcoefA : ∃ k, aeval w (R.coeff k) ≠ 0 := by
    by_contra hallAux
    push Not at hallAux
    apply hNatDegreeLeN
    rw [hfunAux, ← optionEquivLeftEqAeval_4, optionEquivLeftEqPoly_2, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := hallAux (k + 1)
    rw [Polynomial.coeff_derivative]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hk, zero_mul, zero_mul]
  have h := hR g₀ F (Fin 𝒢.s) w x R (hopt P hbdd) hcoefA oneLeExpExp
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hG : (0 : ℝ) ≤ G g₀ := Nat.cast_nonneg _
  simp only [AbcStatement.ht, ← Finset.sum_div] at h
  have h' : logHeight₁ x ≤ G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ x ≤ G g₀ * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (𝒢.z.val ∘ σ) := fun l => by
    have hq : w l = 𝒢.z.val (σ l.succ) / 𝒢.z.val (σ 0) := by
      simp only [starAux_8, maxAux_116, Function.comp_apply, div_eq_mul_inv]
      rw [algMap2 𝒢.z (hσ l.succ).1 hDivPosEq.2.1, (algebraMapMulInvCancelEq 𝒢.z (hσ 0).1 hDivPosEq.2.1 h0).1]
    rw [hq, logHeight₁_div_eq_logHeight]
    have he : ![𝒢.z.val (σ l.succ), 𝒢.z.val (σ 0)] = (𝒢.z.val ∘ σ) ∘ ![l.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin 𝒢.s, logHeight (𝒢.z.val ∘ σ) :=
          Finset.sum_le_sum fun l _ => hw l
      _ = 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by simp
  exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hG)
/-- 证明 n * k * (n * m + 1) ≤ size (L + dimA a 3)。 -/ private theorem cardBd18 {a L n m k : ℕ} (hALeL : a ≤ L) (hn : n ≤ a) (hm : m ≤ a)
    (hk : k ≤ (size (L + 1 + dimA a 1 + dimA a 2) + 2) ^ 11 ^ 18) :
    n * k * (n * m + 1) ≤ size (L + dimA a 3) := by
  set M := L + 1 + dimA a 1 + dimA a 2 with hMdefA
  have hMBound_9 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hE : size M + 2 ≤ 2 ^ (2 ^ M + 1) := by
    have h2 : 2 ≤ 2 ^ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hMBound_9
    unfold size
    rw [pow_succ]
    omega
  have h11Aux : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  have hk' : k ≤ 2 ^ 2 ^ (M + 64) := by
    have hexpAux : (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 64) := by
      calc (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 1) * 2 ^ 63 :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) h11Aux
        _ = 2 ^ (M + 64) := by rw [← pow_add]
    calc k ≤ (2 ^ (2 ^ M + 1)) ^ 11 ^ 18 := hk.trans (Nat.pow_le_pow_left hE _)
      _ = 2 ^ ((2 ^ M + 1) * 11 ^ 18) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) hexpAux
  have hnm : n * (n * m + 1) ≤ 2 ^ (3 * a) := by
    have ha2Aux : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n * (n * m + 1) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (a + 1) ^ 3 := by ring
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left ha2Aux 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have h3a : 3 * a ≤ 2 ^ (M + 64) := by
    have haM : a ≤ M := by omega
    have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 2 ^ M * 4 ≤ 2 ^ (M + 64) := by
      calc 2 ^ M * 4 = 2 ^ (M + 2) := by rw [pow_add 2 M 2]; norm_num
        _ ≤ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : M + 65 ≤ L + dimA a 3 := by
    have hMaxEqLeMaxRight_4 : 2 * dimA a 1 ≤ dimA a 2 := dimBound_6 a 1
    have hPowEqPowLePowRight_16 : 2 * dimA a 2 ≤ dimA a 3 := dimBound_6 a 2
    have hc1 : 1000 ≤ dimA a 1 := by
      simp only [dimA, pow_one]
      omega
    omega
  calc n * k * (n * m + 1) = n * (n * m + 1) * k := by ring
    _ ≤ 2 ^ (3 * a) * 2 ^ 2 ^ (M + 64) := Nat.mul_le_mul hnm hk'
    _ = 2 ^ (3 * a + 2 ^ (M + 64)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ (M + 65) := by
        have hPowEqOneLeMulOfOneLeOfOneLe : 2 ^ (M + 65) = 2 ^ (M + 64) * 2 := pow_succ 2 (M + 64)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = size (M + 65) := rfl
    _ ≤ size (L + dimA a 3) := sizeBound_2 hM
/-- 证明 A ≤ S * (Λ + d * (1 + 2 * ℓ))。 -/ private theorem eNNRealLeM {A H Λ d ℓ m s Q S : ℝ} (hsum : A ≤ s * (Q * (d + s * H)))
    (h₁ : H ≤ m * Λ + 2 * d * ℓ) (h₂ : -(2 * d * ℓ) ≤ m * Λ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hS : s * Q * (s * m + 1) ≤ S) :
    A ≤ S * (Λ + d * (1 + 2 * ℓ)) := by
  have hFinrankEqMulDivCancel : 0 ≤ d * ℓ := mul_nonneg hd hℓ
  have hu : 0 ≤ Λ + 2 * d * ℓ := by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hΛ.le)]
  have hH : H ≤ m * (Λ + 2 * d * ℓ) := by nlinarith [mul_nonneg hFinrankEqMulDivCancel (sub_nonneg.2 hm)]
  have hSMemQ : 0 ≤ s * Q := mul_nonneg hs hQ
  have hsmImpl : 0 ≤ s * m := mul_nonneg hs (by linarith)
  have hAddLeS : s * Q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s * m + 1) hSMemQ]
  have hSizeEq_9 : s * Q * (s * m) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s * m ≤ s * m + 1) hSMemQ]
  calc A ≤ s * (Q * (d + s * H)) := hsum
    _ = s * Q * d + s * Q * s * H := by ring
    _ ≤ s * Q * d + s * Q * s * (m * (Λ + 2 * d * ℓ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg hSMemQ hs)]
    _ = s * Q * d + s * Q * (s * m) * (Λ + 2 * d * ℓ) := by ring
    _ ≤ S * d + S * (Λ + 2 * d * ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right hAddLeS hd, mul_le_mul_of_nonneg_right hSizeEq_9 hu]
    _ = S * (Λ + d * (1 + 2 * ℓ)) := by ring
/-- 证明条件 LangErrCond。 -/ theorem placeNorm : LangErrCond := by
  intro hl hF hBd hR updateAux_19 integralNormalizationAux hT F _ _ 𝒢 a L q s m t f σ hP hs hm₀ charZeroSubEqZero ht hf hσ algMap146 hind hsecImpl c N
    hc
  classical
  have ha : 0 < a := by omega
  have hb : ∀ (w : PlaceA F) l, w.norm ((𝒢.z.val ∘ σ) l * (fun i => 𝒢.z.val (f i)) (c w) ^ m) ≤
      w.bound (logA N (size (L + dimA a 5))) := fun w l =>
    normLeBound_3 hl updateAux_19 hT 𝒢 hP hs charZeroSubEqZero (ht (c w)) (hf (c w)).2 (hσ l)
      (fun O hO => hsecImpl (c w) O hO l) w N (hc w)
  have hR0Aux : 𝒢.MidMask a 2 L 0 := 𝒢.sizeDim (by norm_num) hP
  have hNegNeZeroDistinct : 𝒢.z.val (σ 0) ≠ 0 := ((updateAux_19 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) hR0Aux (hσ 0)).1 algMap146
  have hβ : ∀ i, 𝒢.z.val (f i) ≠ 0 := fun i =>
    ((updateAux_19 F 𝒢 a 2 L).2.2.2.2.1 (f i) hR0Aux (hf i).2).1 (hf i).1
  obtain ⟨h₁, h₂⟩ := Arithmetic.IsComplete.LangErrCond.logHeightLePlace hl (𝒢.z.val ∘ σ)
    (fun i => 𝒢.z.val (f i)) c _ hNegNeZeroDistinct hβ hb
  have isOfOrder5 : Lang.NumFieldPolyCond (arithmeticAux 0)^[9] := hR 0 (arithmeticAux 0) (arithmeticAux 0)^[9] ⟨(hF 0).1, fun _ => le_rfl⟩
  have hcoord := fun i => logHeightLeSize updateAux_19 integralNormalizationAux hBd isOfOrder5 𝒢 hP ha hσ algMap146 hind i
  have hk := (hF 0).2.1 9 (size (L + 1 + dimA a 1 + dimA a 2))
  rw [zero_add, zero_add, show 2 * 9 = 18 from rfl] at hk
  have hnum := cardBd18 (n := 𝒢.s) hP.2.1 hP.1 charZeroSubEqZero hk
  have hNumEqDen := (Nat.cast_le (α := ℝ)).2 hnum
  push_cast at hNumEqDen
  generalize (arithmeticAux 0)^[9] (size (L + 1 + dimA a 1 + dimA a 2)) = Q at hcoord hNumEqDen
  clear hk hnum isOfOrder5 hb
  have hsum : ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      𝒢.s * ((Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ))) := by
    calc ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
          ∑ _i : Fin 𝒢.s, (Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact eNNRealLeM hsum h₁ h₂ (by exact_mod_cast hm₀) (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hNumEqDen
end Arithmetic.V.SharpForm
end
end

/- P.M21110 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.EffectiveForm Arithmetic.IsComplete
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
namespace ErrCond_4
/-- 证明 z.val x⁻¹ = (z.val x)⁻¹。 -/ private theorem algebraMapMulInvCancelEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := algMap2 z hx hi
  rw [mul_inv_cancel₀ h0, valEqOne] at h
  exact eq_inv_of_mul_eq_one_right h.symm
/-- 给出 d (aeval g P) 的等价表达式。 -/ private theorem aevalEq_42 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      (add_comm)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
/-- 证明 1 ≤ dimA a 2 等条件。 -/ private theorem oneLeDim_2 (a : ℕ) : 1 ≤ dimA a 2 ∧ dimA a 2 + dimA a 2 + 1 ≤ dimA a 3 := by
  unfold dimA
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith
/-- 证明 size L ≤ size L'。 -/ private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem sizeBoundPowLePowRight {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.MidMask a X L k) (hL : L ≤ L') (hc : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H hNeA hS => hH H hNeA ⟨hS.1.trans (sizeBound_2 hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (sizeBound_2 hc))
/-- 给出 matrixDet_2 D u 的等价表达式。 -/ private theorem matrixEq_251 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : matrixDet_2 D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold matrixDet_2
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]
end ErrCond_4
open ErrCond_4 in
/-- 证明条件 ErrCond_4。 -/ theorem hlengthErr : ErrCond_4 := by
  intro hPL injectiveAlgebraMap_25 hlength integralNormalizationAux e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨hc2Aux, hc3⟩ := oneLeDim_2 a
  have hsa : 𝒢.s ≤ a := hR.1
  have hR2Impl : 𝒢.MidMask a 2 L 2 :=
    ErrCond_4.sizeBoundPowLePowRight hR le_rfl (by have := dimBound_2 a (show 2 ≤ 3 by norm_num); omega)
  have hR0Aux : 𝒢.MidMask a 2 L 0 := ErrCond_4.sizeBoundPowLePowRight hR le_rfl (by simp only [dimEqOne]; omega)
  have hDepthEqBy_2 : 𝒢.MidMask a 2 (L + dimA a 2) 2 := ErrCond_4.sizeBoundPowLePowRight hR (by omega) (by omega)
  have hValueNonneg_79 : 𝒢.MidMask a 2 (L + dimA a 2 + dimA a 2) 0 :=
    ErrCond_4.sizeBoundPowLePowRight hR (by omega) (by simp only [dimEqOne]; omega)
  have hFinrankEq_32 := injectiveAlgebraMap_25 F 𝒢 a 2 L
  have hLeRflEq_24 : ∀ i, 𝒢.CoeffEvalH 2 L (𝒢.T i) := (hFinrankEq_32.2.1 le_rfl).2
  have hbalanced : ∀ s i, 𝒢.CoeffEvalH 2 L (𝒢.D s (𝒢.T i)) := (hFinrankEq_32.2.1 le_rfl).1.2
  have sumCond_5 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have hDimEq_17 : ∀ s (f : 𝒢.K), 𝒢.CoeffEvalH 2 L f → 𝒢.CoeffEvalH 2 (L + dimA a 2) (𝒢.D s f) :=
    fun s f hf => hFinrankEq_32.2.2.2.2.2.1 f (𝒢.D s) hR2Impl hf (hbalanced s)
  have aevalEqEvalEval : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, MatDer 2 (size (L + dimA a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (integralNormalizationAux F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u hR2Impl 𝒢.basis.1 hLeRflEq_24 (hreg u u.2) fun d hd => ?_
    rw [hFinrankEq_32.2.2.1 d]
    simp [hd]
  choose P hchainAux_3 hAevalAevalEq_3 hchainAux_2 using aevalEqEvalEval
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact sumCond_5 t
  have hvalAux : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (mvPolyEq_3 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, dualNum3 P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (dualNum3 P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have hpd0 : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (dualNum3 P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have hzeroA : 𝒢.z.val 0 = 0 := valEqZero2 𝒢.z
  have htan : Tangent (dualNum3 P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, hvalAux, hAevalAevalEq_3, hzeroA]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (dualNum3 P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, hpd0 i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact hchainAux_2 i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [hpd0 l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (dualNum3 P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (dualNum3 P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, hvalAux]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := aevalEq_42 (𝒢.D s) g (P l)
      rw [hAevalAevalEq_3 l, map_zero, Fintype.sum_option] at hchain
      have hDualEq_2 : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, hDualEq_2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (mvPolyEq_3 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (mvPolyEq_3 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (hDimEq_17 s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [hzeroA, addNeRat 𝒢.z (mul_mem hA1 hDA) hA2, algMap2 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(hchainAux_3 l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (hchainAux_3 l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | hmainA
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U hchainAux_4 hLe_75 hchainAux_7 using hfr
  have hkeyAux : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), matrixDet_2 𝒢.D u ≠ 0 →
      matrixDet_3 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (matrixDet_2 𝒢.D u) ∧
        matrixDet_3 x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu hJA
    have hHchain_3 : ∀ i, 𝒢.CoeffEvalH 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply hJA
      unfold matrixDet_2
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.CoeffEvalH 2 (L + 1) (u i)⁻¹ := fun i => (hFinrankEq_32.2.2.2.2.1 (u i) hR0Aux (hHchain_3 i)).2
    have hDetDistinct : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (hFinrankEq_32.2.2.2.2.1 (u i) hR0Aux (hHchain_3 i)).1 (hu0 i)
    have hValEqOne : ∀ b i, 𝒢.CoeffEvalH 2 (L + dimA a 2) (𝒢.D b (u i)) := fun b i => hDimEq_17 b _ (hHchain_3 i)
    have hCoeffEqMulPos : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (hValEqOne b i).1 (hinv i).1
    have heq : matrixDet_3 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (matrixDet_2 𝒢.D u) := by
      unfold matrixDet_3 matrixDet_2
      rw [(detEqMatrix 𝒢.z _ hCoeffEqMulPos).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [algMap2 𝒢.z (hValEqOne b i).1 (hinv i).1, ErrCond_4.algebraMapMulInvCancelEq 𝒢.z (hHchain_3 i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have hdetAux := (hlength F 𝒢 a 2 (L + dimA a 2) hDepthEqBy_2).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => hValEqOne b i
    have hJ' := hJA
    rw [matrixEq_251] at hJ'
    have hdet0 : 𝒢.z.val M.det ≠ 0 :=
      ((injectiveAlgebraMap_25 F 𝒢 a 2 (L + dimA a 2 + dimA a 2)).2.2.2.2.1 _ hValueNonneg_79 hdetAux.1).1 (left_ne_zero_of_mul hJ')
    have hprodA := prodEq_4 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, matrixEq_251, algMap2 𝒢.z hdetAux.1.1 hprodA.1, hprodA.2]
    refine mul_ne_zero hdet0 (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [ErrCond_4.algebraMapMulInvCancelEq 𝒢.z (hHchain_3 i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (hDetDistinct i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // matrixDet_3 x v I ≠ 0}
  let c : PlaceA F → B := fun w => ⟨fun t => .inr ⟨U w t, hchainAux_4 w t⟩, (hkeyAux (U w) (hchainAux_4 w) (hLe_75 w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold matrixDet_3
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := LiftLangCondCond.sumLeInl hPL (fun I : B => matrixDet_3 x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := hchainAux_7 w
      rw [← (hkeyAux (U w) (hchainAux_4 w) (hLe_75 w)).1] at h
      exact h
  have hF := hmainA (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have hfsImpl : infinitePlaceMult (fun I : B => matrixDet_3 x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith
end Arithmetic.V.SharpForm
end
end

/- P.M97265 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
/-- 取值为 m.update none (N - m none)。 -/ private def updateAux_14 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)
/-- 用有限和定义 mvPolyAux_847。 -/ private def mvPolyAux_847 {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (updateAux_14 N m) (P.coeff m)
/-- 证明 updateAux_14 N m none = N - m none。 -/ private theorem updateEqSub {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    updateAux_14 N m none = N - m none := by
  classical
  simp [updateAux_14, Finsupp.update_apply]
/-- 由外延性得 m = m'。 -/ private theorem mEq_51 {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : updateAux_14 N m = updateAux_14 N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [updateEqSub] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [updateAux_14, Finsupp.update_apply] using this
/-- 证明给定的和界。 -/ private theorem updateLeSum {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((updateAux_14 N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [updateEqSub]
  simp only [updateAux_14, Finsupp.some_update_none]
  omega
/-- 证明含幂的等式。 -/ private theorem updateEqProd {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((updateAux_14 N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [updateEqSub]
  simp only [updateAux_14, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp
/-- 证明两侧 aeval 的值相同。 -/ private theorem aevalEq_830 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (mvPolyAux_847 N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [mvPolyAux_847, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    updateEqProd f hf y m ((Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.totalDegreeBound P hm none).trans hP)]
/-- 化简左端为 P.coeff m。 -/ private theorem mvPolyEqCoeff_51 {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (mvPolyAux_847 N P).coeff (updateAux_14 N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.totalDegreeBound P hm' none).trans hP
  rw [mvPolyAux_847, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeA
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => hNeA (mEq_51 (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h
/-- 证明 mvPolyAux_847 N P 非零。 -/ private theorem mvPolyNeZero_68 {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : mvPolyAux_847 N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := mvPolyEqCoeff_51 P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)
/-- 证明 2 * size L ≤ size (L + 1)。 -/ private theorem sizeBound_14 (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := sizeBound_4P2377 L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2
/-- 证明多项式的次数及系数界。 -/ private theorem sizeMvPoly_2 {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : MatDer X (size L) P) : MatDer X (size (L + 1)) (mvPolyAux_847 (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((updateLeSum _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := sizeBound_14 L
    omega
  · refine (Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound _ _).trans ?_
    simp only [Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    exact hP.2.trans (Nat.pow_le_pow_right hX (sizeBound_2 (Nat.le_succ L)))
/-- 证明条件 GermCond_12。 -/ theorem germCond_4 : GermCond_12 := by
  intro F _ 𝒢 X L f hX hf hvalAux
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      sizeAux_2 hX le_rfl (Nat.one_le_iff_ne_zero.mpr (sizePos _).ne') (mvPolyAux_245 hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (hvalAux h0), mvPolyAux_847 (size L) P, mvPolyNeZero_68 hPs.1 hP0,
      sizeMvPoly_2 hX hPs, ?_⟩
    have := aevalEq_830 f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)
end Arithmetic.V.SharpForm
end
end

/- P.M96685 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Arithmetic.IsComplete
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer NatDegreeCoeffCond supportCoeff)
namespace LangCond_2
variable {F μ : Type} [Field F] (v : AbsoluteValue F ℝ) {x : μ → F} {M : ℝ} {e : ℕ}
/-- 以 v (q.coeff s : ℤ) * M ^ e 作为左端的上界。 -/ theorem depBd2 (hM : 1 ≤ M) (hx : ∀ m, v (x m) ≤ M) {q : MvPolynomial μ ℤ} (hq : q.totalDegree ≤ e) {s : μ →₀ ℕ}
    (hs : s ∈ q.support) : v (algebraMap ℤ F (q.coeff s) * ∏ i ∈ s.support, x i ^ s i) ≤ v (q.coeff s : ℤ) * M ^ e := by
  rw [v.map_mul, v.map_prod, eq_intCast]
  refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ =>
    (v.map_pow _ _).trans_le (pow_le_pow_left₀ (v.nonneg _) (hx i) _)).trans ?_) (v.nonneg _)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hM ((le_totalDegree hs).trans hq)
/-- 证明 v (∑ i ∈ s, f i) ≤ B。 -/ theorem infLeHt (hvAux : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (v · ≤ B) (fun a b ha hb => (hvAux a b).trans (max_le ha hb)) (v.map_zero.trans_le hB) h
/-- 证明 v N * v β ≤ κ * c。 -/ theorem normLeRange [CharZero F] {P : Polynomial (MvPolynomial μ ℤ)} {N : ℕ} {β : F} {κ c : ℝ} (hN : 0 < N)
    (lc : P.leadingCoeff = C (N : ℤ)) (root : P.eval₂ (aeval x).toRingHom β = 0) (hc : ∀ k, v (aeval x (P.coeff k)) ≤ c)
    (hκ : ∀ (f : ℕ → F) (B : ℝ), 0 ≤ B → (∀ i ∈ Finset.range P.natDegree, v (f i) ≤ B) →
      v (∑ i ∈ Finset.range P.natDegree, f i) ≤ κ * B) (hβ : 1 < v β) : v N * v β ≤ κ * c := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, lc, add_eq_zero_iff_eq_neg] at root
  have top : (aeval x).toRingHom (C (N : ℤ)) = (N : F) := by simp
  have key := hκ (fun i => (aeval x).toRingHom (P.coeff i) * β ^ i) (c * v β ^ (P.natDegree - 1))
    (mul_nonneg ((v.nonneg _).trans (hc 0)) (pow_nonneg (v.nonneg _) _)) fun i hi => by
      rw [v.map_mul, v.map_pow]
      exact mul_le_mul (hc i) (pow_le_pow_right₀ hβ.le (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)))
        (pow_nonneg (v.nonneg _) _) ((v.nonneg _).trans (hc 0))
  rw [root, top, v.map_neg, v.map_mul, v.map_pow] at key
  generalize P.natDegree = n at root key
  cases n with
  | zero => simp [hN.ne'] at root
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc, ← mul_assoc] at key
    exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hβ) n)
/-- 证明 w.norm β ≤ w.bound (logA N S)。 -/ theorem normLeB [NumberField F] (bGt : NumFieldPlaceCond) (w : PlaceA F) {P : Polynomial (MvPolynomial μ ℤ)} {N' S : ℕ}
    {N : ℕ+} {β : F} (hN : 0 < N') (lc : P.leadingCoeff = C (N' : ℤ)) (small : NatDegreeCoeffCond 2 e P) (he : 0 < e) (hS : 2 * e ≤ S)
    (root : P.eval₂ (aeval x).toRingHom β = 0) (hx : ∀ m, w.norm (x m) ≤ w.bound N) : w.norm β ≤ w.bound (logA N S) := by
  have one := fun N => ((bGt F).2.1 w N 1).1
  have hN' : N' ≤ 2 ^ S := (((congrArg supportCoeff lc).trans (DualCondLiftCondCond.supportCoeffLeNatAbs_4 N')).ge.trans
    (small.2 P.natDegree).2).trans (Nat.pow_le_pow_right two_pos (by omega))
  have value : ((logA N S : ℕ+) : ℕ) = N ^ S * (2 ^ S).factorial ^ S := by
    rw [logA, PNat.pow_coe, PNat.mul_coe, mul_pow]
    rfl
  have expand := fun k => (aeval_def x (P.coeff k)).trans (eval₂_eq _ _ _)
  rcases w with w | w
  · refine (le_or_gt (w β) 1).elim (fun h => (pow_le_one₀ (apply_nonneg _ _) h).trans (one _)) fun hβ => ?_
    have submoduleMatrix : (1 : ℝ) ≤ (N : ℕ) := Nat.one_le_cast.2 N.pos
    have hx' : ∀ m, w.1 (x m) ≤ (N : ℕ) := fun m => by
      have := hx m
      simp only [PlaceA.bound, PlaceA.norm, InfinitePlace.map_natCast] at this
      rw [max_eq_left ((inv_le_one_of_one_le₀ (one_le_pow₀ submoduleMatrix)).trans (one_le_pow₀ submoduleMatrix))] at this
      exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (Nat.cast_nonneg _) InfinitePlace.mult_pos.ne').1 this
    have key := normLeRange w.1 (κ := e) (c := 2 ^ e * ((N : ℕ) : ℝ) ^ e) hN lc root (fun k => by
      rw [expand]
      refine ((w.1.sum_le _ _).trans (Finset.sum_le_sum fun s hs => (depBd2 w.1 submoduleMatrix hx' (small.2 k).1 hs).trans
        (mul_le_mul_of_nonneg_right (DualCondLiftCondCond.natAbsIsNonarchimedean_2 w.1 _) (by positivity)))).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (small.2 k).2) (by positivity))
      (fun f B hB h => ((w.1.sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ B h)).trans (by
        rw [Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 small.1) hB)) hβ
    have mulEqCard : e * (2 ^ e * (N : ℕ) ^ e) ≤ N ^ S * (2 ^ S).factorial ^ S := by
      rw [← mul_assoc, mul_comm]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right N.pos (by omega)) (le_trans ?_ ((Nat.self_le_factorial _).trans
        (Nat.le_self_pow (by omega) _)))
      exact (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans ((pow_add 2 e e).ge.trans
        (Nat.pow_le_pow_right two_pos (by omega)))
    refine le_max_of_le_left (pow_le_pow_left₀ (apply_nonneg _ _) ?_ _)
    rw [InfinitePlace.map_natCast, value]
    refine ((le_mul_of_one_le_left (apply_nonneg _ _) ?_).trans key).trans (by exact_mod_cast mulEqCard)
    exact (Nat.one_le_cast.2 hN).trans (InfinitePlace.map_natCast w N').ge
  · refine (le_or_gt (w β) 1).elim (fun h => h.trans (one _)) fun hβ => ?_
    have non : IsNonarchimedean w.1 := FinitePlace.add_le w
    have int : ∀ m : ℤ, w.1 m ≤ 1 := fun _ => non.apply_intCast_le_one (by simp) w.1.map_one w.1.map_neg
    have nat : ∀ m : ℕ, w.1 m ≤ 1 := fun m => by simpa using int m
    have pos : ∀ m : ℕ, 0 < m → 0 < w.1 m := fun m hm => w.1.pos (Nat.cast_ne_zero.2 hm.ne')
    have submoduleMatrix : 1 ≤ (w.1 (N : ℕ))⁻¹ := (one_le_inv₀ (pos _ N.pos)).2 (nat _)
    have key := normLeRange w.1 (κ := 1) (c := (w.1 (N : ℕ))⁻¹ ^ e) hN lc root (fun k => by
      rw [expand]
      exact infLeHt w.1 non _ _ (by positivity) fun s hs => (depBd2 w.1 submoduleMatrix
        (fun m => (hx m).trans (max_le ((nat _).trans submoduleMatrix) le_rfl)) (small.2 k).1 hs).trans
        (mul_le_of_le_one_left (by positivity) (int _)))
      (fun f B hB h => (infLeHt w.1 non _ f hB h).trans (one_mul B).ge) hβ
    obtain ⟨k, hk⟩ := (Nat.dvd_factorial hN hN').trans (dvd_pow_self _ (by omega : S ≠ 0))
    have mvPA : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pow_pos (Nat.factorial_pos _) S)
    refine le_max_of_le_right (show w.1 β ≤ (w.1 ((logA N S : ℕ+) : ℕ))⁻¹ from ?_)
    rw [value, hk, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, w.1.map_mul, w.1.map_mul, w.1.map_pow, mul_inv, ← inv_pow,
      le_mul_inv_iff₀ (mul_pos (pos _ hN) (pos _ mvPA)), ← mul_assoc, mul_comm (w.1 β)]
    exact (mul_le_of_le_one_right (by positivity) (nat k)).trans (key.trans ((one_mul _).trans_le
      (pow_le_pow_right₀ submoduleMatrix (by omega))))
end LangCond_2
open LangCond_2 in
/-- 证明条件 LangCond_2。 -/ theorem langCond_5 : LangCond_2 := by
  intro bGt reg equation F α β _ _ _ _ 𝒢 a L y b ready card hy hb cover w N hw
  have norm := (bGt F).1 w
  have unit := fun j => (reg F 𝒢 a 2 L).2.2.2.2.1 (b j) ready (hb j)
  obtain ⟨j₁, h₁⟩ := cover ⊤ ⟨fun _ => trivial, fun _ => trivial⟩
  obtain ⟨j₀, -, top⟩ := Finset.univ.exists_max_image (fun j => w.norm (𝒢.z.val (b j))) ⟨j₁, Finset.mem_univ _⟩
  have pos : 0 < w.norm (𝒢.z.val (b j₀)) := lt_of_lt_of_le ((norm _ 0).2.2.1.lt_of_ne' fun h =>
    (unit j₁).1 (fun h₀ => by simp [h₀] at h₁) ((norm _ 0).2.2.2.1.1 h)) (top j₁ (Finset.mem_univ _))
  have ne : b j₀ ≠ 0 := fun h => pos.ne' ((norm _ 0).2.2.2.1.2 (by rw [h, valEqZero2]))
  have inv : 𝒢.z.val (b j₀)⁻¹ = (𝒢.z.val (b j₀))⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← algMap2 _ (hb j₀).1 (unit j₀).2.1, mul_inv_cancel₀ ne, valEqOne])
  have a1 : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨j₀⟩
    omega
  have ratio : ∀ j, 𝒢.CoeffEvalH 2 (L + 1 + dimA a 1) (b j * (b j₀)⁻¹) := fun j => by
    have := (reg F 𝒢 a 2 (L + 1)).2.2.2.1 Bool (fun t => cond t (b j) (b j₀)⁻¹) (monomial (.single true 1 + .single false 1) 1)
      ready.1 (ready.2.1.trans (Nat.le_succ _)) le_rfl (Nat.pow_le_pow_right two_pos a1)
      (Bool.rec (unit j₀).2 (𝒢.sizedAux_2 one_le_two le_rfl (Nat.le_succ _) (hb j)))
      ⟨(totalDegree_monomial_le _ _).trans (le_trans (by simp [Finsupp.sum_add_index']) (sizeBound_4P2377 _)),
        le_trans (by simp [supportCoeff, support_monomial]) Nat.one_le_two_pow⟩
    rwa [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ← X, ← X, aeval_X, aeval_X] at this
  have gen : ∀ m, 𝒢.CoeffEvalH 2 (L + 1 + dimA a 1) (Sum.elim y (fun j => b j * (b j₀)⁻¹) m) :=
    Sum.rec (fun i => 𝒢.sizedAux_2 one_le_two le_rfl (by omega) (hy i)) ratio
  have integral : IsIntegral (Algebra.adjoin ℚ (Set.range (Sum.elim y fun j => b j * (b j₀)⁻¹))) (b j₀)⁻¹ := by
    set R := Algebra.adjoin ℚ (Set.range (Sum.elim y fun j => b j * (b j₀)⁻¹))
    have mem : (b j₀)⁻¹ ∈ (integralClosure (Subring.closure (R.toSubring : Set 𝒢.K)) 𝒢.K).toSubring := by
      rw [← iInf_valuationSubring_superset]
      refine Subring.mem_iInf.2 fun O => ?_
      obtain ⟨j, hj⟩ := cover O.1 ⟨fun q => O.2 (R.algebraMap_mem q), fun i => O.2 (Algebra.subset_adjoin ⟨.inl i, rfl⟩)⟩
      have := (O.1.valuation_le_one_iff _).2 (O.2 (Algebra.subset_adjoin ⟨.inr j, rfl⟩))
      exact (O.1.valuation_le_one_iff _).1 ((le_mul_of_one_le_left' hj).trans ((map_mul _ _ _).ge.trans this))
    rw [Subring.closure_eq] at mem
    exact mem
  obtain ⟨P, N', hN', lc, small, root⟩ := equation a 2 _ 𝒢.s 𝒢.K _ 𝒢.T _ _ 𝒢.basis ready.1 (ready.2.1.trans (by omega)) le_rfl
    (Fintype.card_sum.trans_le card) (fun m => (gen m).2) (𝒢.sizedAux_2 one_le_two le_rfl (Nat.le_add_right _ _) (unit j₀).2).2
    integral
  have logBd : 2 * size (L + 1 + dimA a 1 + dimA a 3) ≤ size (L + dimA a 4) := by
    have : 2 * dimA a 3 ≤ dimA a 4 := dimBound_6 a 3
    have : 2 * dimA a 2 ≤ dimA a 3 := dimBound_6 a 2
    have : 2 * dimA a 1 ≤ dimA a 2 := dimBound_6 a 1
    have := dimPos a 1
    refine (Nat.mul_le_mul_right _ (sizeBound_4P2377 (L + 1 + dimA a 1 + dimA a 3))).trans (le_trans (le_of_eq ?_)
      (sizeBound_2 (show L + 1 + dimA a 1 + dimA a 3 + 1 ≤ L + dimA a 4 by omega)))
    unfold size
    rw [pow_succ, pow_mul, sq]
  have key := normLeB bGt w hN' lc small (sizePos _) logBd
    (DualCondLiftCondCond.evalEq_87 𝒢.z _ (fun m => (gen m).1) (unit j₀).2.1 P root) (Sum.rec hw fun j => by
      refine le_trans (show w.norm (𝒢.z.val (b j * (b j₀)⁻¹)) ≤ 1 from ?_) ((bGt F).2.1 w N 1).1
      rw [algMap2 _ (hb j).1 (unit j₀).2.1, inv, (norm _ _).1, (norm _ 0).2.1, mul_inv_le_iff₀ pos, one_mul]
      exact top j (Finset.mem_univ _))
  rw [inv, (norm _ 0).2.1, inv_le_iff_one_le_mul₀ pos] at key
  exact ⟨j₀, ne, key⟩
end Arithmetic.V.SharpForm
end
end

/- P.M36603 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open AlgebraicGeometry Arithmetic.IsComplete Arithmetic.V.SchemeSetting
namespace NumFieldPointCond_3
variable {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F]
/-- 用结构映射定义 localRingAux_4。 -/ def localRingAux_4 (P : V.PtA F) : localRing P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (injectiveAlgebraMap_3 P.pt))).symm.toRingHom
/-- 证明 localRingAux_4 P ⟨_, h⟩ = P.eval a。 -/ theorem localRingEqEval (P : V.PtA F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ localRing P.pt) : localRingAux_4 P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (injectiveAlgebraMap_3 P.pt) a]
/-- 取值为 ⟨localRing P.pt, localRingAux_4 P⟩。 -/ def arithmeticPoint_3 (P : V.PtA F) : Arithmetic.V.PtA V.K F := ⟨localRing P.pt, localRingAux_4 P⟩
/-- 逐点证明 (arithmeticPoint_3 P).val = P.valueAux。 -/ theorem arithmeticPointEqValue (P : V.PtA F) : (arithmeticPoint_3 P).val = P.valueAux := by
  funext y
  rw [Arithmetic.V.PtA.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [Variety.PtA.valueEqEval]
    exact localRingEqEval P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm
/-- 证明条件 SubmonoidEtaleCoordinatesIsOpenData。 -/ theorem arithmeticPoint_4 (P : V.PtA F) : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData (arithmeticPoint_3 P) := by
  intro f _ hf
  rw [arithmeticPointEqValue] at hf
  exact (P.valueIff.1 hf).2.2
/-- 化简左端为 ⊤。 -/ theorem subfieldEqTop_3 (x : V.X) : Subfield.closure (localRing x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)
end NumFieldPointCond_3
/-- 证明条件 NumFieldPointCond_3。 -/ theorem arithmeticPointIff : NumFieldPointCond_3 := by
  intro k _ _ V F _ _ P
  exact ⟨NumFieldPointCond_3.arithmeticPoint_3 P, NumFieldPointCond_3.arithmeticPointEqValue P, fun _ => Iff.rfl,
    NumFieldPointCond_3.arithmeticPoint_4 P, NumFieldPointCond_3.subfieldEqTop_3 P.pt⟩
end Arithmetic.V.SharpForm
end
end

end
