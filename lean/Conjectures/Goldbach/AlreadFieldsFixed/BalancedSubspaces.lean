import Conjectures.Goldbach.AlreadFieldsFixed.CoefficientSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 以张成空间刻画消失条件，在有限维空间中构造满足平衡条件的子模。 -/

/- P.M58209 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)
namespace NumFieldRelativeInequalityAt_2
/-- 由整数约束推出Monotone。 -/
theorem monotoneAux_53 : Monotone (arithmeticAux 0) := fun a b h => by
  unfold arithmeticAux
  exact Nat.pow_le_pow_left (by omega) _
/-- 由整数约束推出arithmeticAux的上界。 -/
theorem bBound_19 (b : ℕ) : b ≤ arithmeticAux 0 b := by
  unfold arithmeticAux
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))
/-- 由monotoneAux_53推出幂的上界。 -/
theorem powBoundAux_6 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (arithmeticAux 0)^[i] b ≤ (arithmeticAux 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map monotoneAux_53 (bBound_19 b) h
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_641 (g : ℕ) : (g + 1) ^ 3 ≤ arithmeticAux 0 g := by
  unfold arithmeticAux
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_792 (g : ℕ) : exLogCard 0 1 ((g + 1) ^ 3) ≤ (arithmeticAux 0)^[10] g := by
  unfold exLogCard
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact monotoneAux_53.iterate 9 (powBoundAux_641 g)
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_397 (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ arithmeticAux 0 X := by
  unfold arithmeticAux
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_670 {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (exLogCard 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ exLogCard 0 2 g := by
  set X := (arithmeticAux 0)^[10] g with hX
  have hSmSF2 : g ≤ X := powBoundAux_6 (i := 0) g (Nat.zero_le 10)
  have h₁ : exLogCard 0 1 ((g + 1) ^ 3) ≤ X := powBoundAux_792 g
  calc k * (N * (exLogCard 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ arithmeticAux 0 X := addBound_397 X
    _ = (arithmeticAux 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ exLogCard 0 2 g := powBoundAux_6 g (by norm_num)
/-- 改写后证明至多为一。 -/
theorem oneBound_43 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t
/-- 改写后证明指数的上界。 -/
theorem expBound_149 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (modularCard.varLocalHeight t) := by
  unfold modularCard.varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)
/-- 借助单调性证明商的上界。 -/
theorem logBound_11 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold AbcStatement.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])
/-- 由线性关系推出cfAux_2非负。 -/
theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ cfAux_2 F := by
  unfold cfAux_2
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]
/-- 由AbcStatement.ht推出ht非负。 -/
theorem valNonneg2 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold AbcStatement.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)
end NumFieldRelativeInequalityAt_2
open NumFieldRelativeInequalityAt_2 in
/-- 用反证法证明该结论。 -/
theorem notExistsNotLe : NumFieldRelativeInequalityAt_2 := by
  intro _ finitePlace_29 quotAux_4 F _ _ k s r g 𝓛 c x V A J hk hs hKLeG hsr _ hV hJA finsuppSingle_53
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply finsuppSingle_53
  have coreA : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((exLogCard 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (exLogCard 0 2 g : ℕ) := by exact_mod_cast powBoundAux_670 hKLeG hsr
  have hMatrixEq_2 : 0 < ((exLogCard 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < arithmeticAux 0 g := by unfold arithmeticAux; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (powBoundAux_6 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((exLogCard 0 2 g : ℕ) : ℝ) with hGdef
  set G₁ : ℝ := ((exLogCard 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with finitePlace_30
  set N : ℝ := ((s + r : ℕ) : ℝ) with hXEq_2
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := valueNonneg_47 F
  have hContDiffOnEq : 1 ≤ height c := by
    unfold height
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valNonneg2 (c k)]
  rw [mul_add] at hJA
  have hHeightEq_7 : G * height c ≤ J := by nlinarith
  have hMulLeJ_2 : G * cfAux_2 F ≤ J := by nlinarith
  have hJ0Aux : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [hXEq_2]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (height c + ∑ l, ht (x l)) := by
    intro l
    have h := quotAux_4 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← finitePlace_30] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (height c + ∑ l, ht (x l)) := by unfold height; ring
  have uniformPoints_2 : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := logBound_11 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (height c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * height c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => uniformPoints_2 l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [hXEq_2]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * cfAux_2 F) ≤ J := by
    have branchAux_26 : G * (∑ l, ht (V i₀ l / x l) + 2 * cfAux_2 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * cfAux_2 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * cfAux_2 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ hMatrixEq_2
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * cfAux_2 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * cfAux_2 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have top63 : ∑ l, ht (V i₀ l / x l) + 2 * cfAux_2 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := finitePlace_29 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have hcoord : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [hcoord, zero_mul, sub_zero]
    exact oneBound_43 w _
  · intro w l
    rw [hcoord]
    exact le_trans (expBound_149 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 top63))
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)
/-- 由div_nonneg推出ht非负。 -/
private theorem valNonneg2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出height非负。 -/
private theorem heightNonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height c := by
  unfold height
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valNonneg2 (c j)]
/-- 改写后证明logRootDiscr非负。 -/
private theorem valueNonneg_11 (K : Type) [Field K] [NumberField K] : 0 ≤ logRootDiscr K := by
  unfold logRootDiscr
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)
/-- 由线性关系推出cfAux_2非负。 -/
private theorem valueNonneg_47 (K : Type) [Field K] [NumberField K] : 0 ≤ cfAux_2 K := by
  unfold cfAux_2
  linarith [Real.log_natCast_nonneg (finrank ℚ K), valueNonneg_11 K]
/-- 化简后证明幂的上界。 -/
private theorem nLePow_15 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))
/-- 整理多项式得幂的上界。 -/
private theorem kLeFactorial (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring
/-- 由hK推出该结论。 -/
theorem mulNonnegCastNonneg : NumFieldFactorialCond := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK hTSubsetIcc hKW hT hTotalDegreeLeG hJA
  refine ⟨(kLeFactorial k K s y).trans (hT.trans (hTSubsetIcc.trans hTotalDegreeLeG)),
    hK.trans ((nLePow_15 K).trans (hKW.trans hTotalDegreeLeG)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (heightNonneg c) (valueNonneg_47 F))).trans hJA
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open Matrix
namespace NumFieldMatrixCond_19
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}
/-- 用外延性验证d.fldE非零。 -/
theorem fieldEqNeZero (d : NumFieldMatrixInfinitePlaceData F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = matrixAux_153 d.x V * C) :
    ((d.fldE finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have hSumEqZero : ((d.fldE finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [NumFieldMatrixInfinitePlaceData.fldE, hν, matrixAux_153, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [NumFieldMatrixInfinitePlaceData.fldE]
    · simp [NumFieldMatrixInfinitePlaceData.fldE]
    · simp [NumFieldMatrixInfinitePlaceData.fldE, Matrix.one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, hSumEqZero, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC
/-- 用反证法证明所需的π'存在。 -/
theorem fieldEqNeZero_2 (d : NumFieldMatrixInfinitePlaceData F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.fldE π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.fldE π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.fldE π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.fldE (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, NumFieldMatrixInfinitePlaceData.fldE, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, NumFieldMatrixInfinitePlaceData.fldE, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi
end NumFieldMatrixCond_19
open NumFieldMatrixCond_19 in
/-- 用归纳法证明该结论。 -/
theorem keyFieldEq : NumFieldMatrixCond_19 := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.fldE π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using fieldEqNeZero d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact fieldEqNeZero_2 d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.RelativeForm Arithmetic.RelativeForm.NumFieldMatrixCond_4
namespace NumFieldInfinitePlaceCond_6
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
/-- 按条件分段定义matrixAux_286。 -/
def matrixAux_286 (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀
/-- 分情形证明Matrix.updateCol恒等式。 -/
theorem matrixEqAdd_14 (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]
/-- 分情形证明乘积为一。 -/
theorem matrixEqOne_25 {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * matrixAux_286 i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => matrixAux_286 i₀ e u k j) i = _
  rw [matrixEqAdd_14]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [matrixAux_286]
      field_simp
    · simp [matrixAux_286, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [matrixAux_286, hi, hj, hj', Matrix.one_apply]
variable [NumberField F]
/-- 由线性关系推出order恒等式。 -/
theorem orderEqK {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (onePosFinrank : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := logIdealPos w
  have pyA : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul pyA.ne' (by positivity), Real.log_zpow, logEqVAdd w hy, logEqVAdd w hu, onePosFinrank] at a₁
  rw [Real.log_div (by positivity) pyA.ne', Real.log_zpow, logEqVAdd w hy, logEqVAdd w hu, onePosFinrank] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_62 {w : FinitePlace F} {u : F} (hu : u ≠ 0) (onePosFinrank : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have filterEq : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := logEqVAdd w hu
  rw [onePosFinrank, Int.cast_one, one_mul, logIdeal_10, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 filterEq) h
end NumFieldInfinitePlaceCond_6
open NumFieldInfinitePlaceCond_6
/-- 分情形证明该结论。 -/
theorem infinitePlaceKind : NumFieldInfinitePlaceCond_6 := by
  intro F ι _ _ _ _ K D W x J u infPlace κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, hValueNeZero_21⟩, -, hS, huw, hexpAux, honeA⟩ := h₁ w
  have minimalPeriodA := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (hValueNeZero_21 hk)
    obtain ⟨onePosFinrank, hwe⟩ := honeA hk
    have hM := matrixEqOne_25 he minimalPeriodA
    show (matrixAux_138 (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [matrixAux_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v hvAux => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [matrixAux_286, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact oneBound_27 w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (matrixAux_286 (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← matrixEqAdd_14 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, idealEq_62 minimalPeriodA onePosFinrank, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hvAux _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          orderEqK (hx l) minimalPeriodA onePosFinrank (hexpAux l).1 (by simpa [hk] using (hexpAux l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact hvAux l
  · have h1 : matrixAux_138 (κ₁ w) (u false) = 1 := by simp [matrixAux_138, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v hvAux =>
        ⟨0, by simp, fun l => by simpa using hvAux l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.RelativeForm
open AbcStatement (ht)
/-- 整理多项式得FinrankCond_4。 -/
theorem finrankCond_2 : FinrankCond_4 := by
  intro hend F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isInt181, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have hshapeImpl : ∀ κ, κ.ShiftCond d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := hend F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.infPlace d.κ₁ S ch.shape
    (d.clsInfinitePlace ch) (d.clsMatrix ch) ch.l₁ e d.t isInt181.ne_zero hK
    (fun w => hshapeImpl _ (hK.2.1 w).1 _) (fun w => hshapeImpl _ (hK.2.2.1 w).1 _)
  have hJA : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left hJA hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum
end Arithmetic.FixedDegree
end
end

/- P.M26124 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section erwAux
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]
/-- 逐点定义depAux_2。 -/
private def depAux_2 (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => p ^ v.1.2) a
/-- 逐点定义depPoly。 -/
private def depPoly (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    psIdl K dep →ₐ[K] Polynomial (psIdl K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)
/-- 逐点定义baseChangeToAffine。 -/
private def baseChangeToAffine (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    Pt p ν (psIdl K fun _ : ν ⊕ ν => m + 1) :=
  fun i => aevalId p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + aevalId p (fun _ : ν ⊕ ν => m + 1) K (.inr i)
/-- 逐点定义equivSumCompl。 -/
private def equivSumCompl (m : ℕ) (K σ ν : Type) [Field K] :
    (psIdl K fun _ : ν ⊕ ν => m + 1) →ₐ[K] psIdl (psIdl K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩
omit [Fact p.Prime] in
/-- 清分母后证明幂恒等式。 -/
private theorem powEqFinsupp [Fact p.Prime] {κ : Type} (a : ProjH fun _ : κ => m + 1) :
    idlEqP p 1 a * (p : ℝ) ^ m = depAux_2 p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_apply, depAux_2, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvAux : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp
/-- 改写后证明幂的上界。 -/
private theorem powLeDep_5 {κ : Type} {t k : ℕ} {M : psIdl K fun _ : κ => m + 1}
    (hM : M ∈ smDep3 p (fun _ : κ => m + 1) K 1 t ⊓ smDep p (fun _ : κ => m + 1) K 1 k)
    {a : ProjH fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ depAux_2 p _ a ∧ depAux_2 p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ idlEqP p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : idlEqP p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := powEqFinsupp (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this
/-- 改写后证明属于smDep3。 -/
private theorem monomialMemSubmodDep_4 {κ : Type} {k : ℕ} {a : ProjH fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ depAux_2 p _ a) (h2 : depAux_2 p _ a ≤ k * p ^ m) :
    monomial a c ∈ smDep3 p (fun _ : κ => m + 1) K 1 1 ⊓ smDep p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := powEqFinsupp (p := p) a
  have h1Impl : (1 : ℝ) * (p : ℝ) ^ m ≤ idlEqP p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : idlEqP p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h1Impl hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos
omit [Fact p.Prime] in
/-- 整理多项式得depPoly恒等式。 -/
private theorem depPolyEqPoly {κ : Type} {dep : κ → ℕ} (b : ProjH dep) (c : K) :
    depPoly p K dep (monomial b c) =
      Polynomial.monomial (depAux_2 p dep b) (monomial b c) := by
  classical
  rw [depPoly, aeval_monomial, monomial_eq, depAux_2, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring
omit [Fact p.Prime] in
/-- 用归纳法证明系数恒等式。 -/
private theorem depPolyEqDep {κ : Type} {dep : κ → ℕ} (P : psIdl K dep) (e : ℕ)
    (a : ProjH dep) :
    ((depPoly p K dep P).coeff e).coeff a = if depAux_2 p dep a =
        e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [depPolyEqPoly, Polynomial.coeff_monomial, Finsupp.single_apply, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : depAux_2 p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEq_125 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (depPoly p K dep).toRingHom (aevalId p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (aevalId p dep K l) := by
  ext n
  rw [WVD.wittEqCoeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, depPoly]
    erw [aeval_X]
  · simp
/-- 用反证法证明inrE。 -/
private theorem isWeightedHomogGtAeval {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : inrE dep => p ^ v.1.2)
      ((aevalId p dep K l + aevalId p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : depPoly p K dep ((aevalId p dep K l + aevalId p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((aevalId p dep K l + aevalId p dep K l').coeff j) := by
    have h := WittVector.map_coeff (depPoly p K dep).toRingHom (aevalId p dep K l + aevalId p dep K l') j
    rw [map_add, wittVectorEq_125, wittVectorEq_125, ← mul_add, ← map_add,
      WVD.wittEqCoeff, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := depPolyEqDep (p := p) ((aevalId p dep K l + aevalId p dep K l').coeff j)
    (depAux_2 p dep b) b
  rw [key, Polynomial.coeff_monomial, Finsupp.single_apply, if_pos rfl] at h
  by_contra hNeA
  rw [if_neg fun h' => hNeA (h'.symm)] at h
  exact hb (by simpa using h.symm)
/-- 改写后证明inrE。 -/
private theorem isWeightedHomogGtMonom {ν : Type} (a : ProjH fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : inrE fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) (monomial a c)) (depAux_2 p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, depAux_2, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (isWeightedHomogGtAeval _ _ _ _).pow _
/-- 改写后证明所需的a存在。 -/
private theorem depEq_58 {ν : Type} {M : MatCoeffCarrier K (m + 1) ν}
    {b : ProjH fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) M).support) :
    ∃ a ∈ M.support, depAux_2 p _ b = depAux_2 p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, isWeightedHomogGtMonom a _ hNeA⟩
/-- 用归纳法证明所需的I存在。 -/
private theorem monomialEq_17 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : ProjH fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : ProjH fun _ : σ ⊕ ν => m + 1) (a : ProjH fun _ : ν => m + 1),
      equivSumCompl m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      depAux_2 p _ b = depAux_2 p _ a + ∑ i, domDeg p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [depAux_2, domDeg]⟩ ?_
  rintro ⟨⟨i | i, j⟩, hvAux⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), hvAux⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, equivSumCompl]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [depAux_2, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), hvAux⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, equivSumCompl]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [depAux_2, domDeg, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : inrE (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), hvAux⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring
/-- 改写后证明所需的I存在。 -/
private theorem monomialEq_13 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : ProjH fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : ProjH fun _ : σ ⊕ ν => m + 1) (a : ProjH fun _ : ν => m + 1),
      equivSumCompl m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      depAux_2 p _ b = depAux_2 p _ a + ∑ i, domDeg p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := monomialEq_17 (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : psIdl K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]
/-- 由整数约束推出属于smDep3。 -/
private theorem coeffMemSubmodDep_15 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : MatCoeffCarrier K (m + 1) ν}
    (hM : M ∈ smDep3 p (fun _ : ν => m + 1) K 1 t ⊓ smDep p (fun _ : ν => m + 1) K 1 k)
    (I : ProjH fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, domDeg p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (equivSumCompl m K σ ν (ev K _ (baseChangeToAffine p m K ν) M)).coeff I ∈
      smDep3 p (fun _ : ν => m + 1) K 1 1 ⊓ smDep p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := monomialEq_13 (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with hIooEq
  · subst hIooEq
    obtain ⟨a', ha', hwa⟩ := depEq_58 (p := p) hb
    obtain ⟨h1, h2⟩ := powLeDep_5 hM ha'
    have e1 : depAux_2 p _ a + ∑ i, domDeg p I' (Sum.inr i) = depAux_2 p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, domDeg p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact monomialMemSubmodDep_4 _ (by omega) (by omega)
  · exact Submodule.zero_mem _
/-- 用外延性验证系数恒等式。 -/
private theorem coeffEq_34 {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have intermediateFieldAdjoin_54 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, intermediateFieldAdjoin_54])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h
end erwAux
/-- 逐点验证PrimeCharPCond_67。 -/
theorem mapAlgHomElimInr : PrimeCharPCond_67 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (psIdl K fun _ : ν ⊕ ν => m + 1) →ₐ[K] psIdl S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (equivSumCompl m K σ ν) with hχ
  have hfunAux : ∀ v : inrE fun _ : ν => m + 1,
      χ ((baseChangeToAffine p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + aevalId p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff
            v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((baseChangeToAffine p m K ν i).coeff j) =
      (WittVector.map C (r i) + aevalId p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((baseChangeToAffine p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (baseChangeToAffine p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, baseChangeToAffine, map_add]
    refine coeffEq_34 j (fun j' hHyDistinct => ?_) (fun j' hHyDistinct => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [aevalId, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, equivSumCompl]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [aevalId, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, equivSumCompl]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + aevalId p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext hfunAux]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (coeffMemSubmodDep_15 hM I hI)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace PrimeCondCond_7
/-- 由2推出乘积的上界。 -/
private lemma mulBoundAux_174 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
/-- 由2推出乘积的上界。 -/
private lemma submodBound_43 (hS : UniformlyEncardCond.PrimeCharPCond_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    submodAux_17 p K n w a * submodAux_17 p K n w b ≤ submodAux_17 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz
/-- 改写后证明乘积的上界。 -/
private lemma submodBound_53 (hS : UniformlyEncardCond.PrimeCharPCond_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * submodAux_17 p K n w a * submodAux_17 p K n w b ≤ A * submodAux_17 p K n w c := by
  rw [mul_assoc]
  exact mulBoundAux_174 le_rfl ((submodBound_43 hS p K n w a b).trans ((hS p K n η S w).1 h))
/-- 由sup_le推出并的上界。 -/
private lemma submodBound_68 (hS : UniformlyEncardCond.PrimeCharPCond_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * submodAux_17 p K n w a ⊔ R ≤ (A ⊔ R) * submodAux_17 p K n w a := by
  refine sup_le (mulBoundAux_174 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx)
      ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h
/-- 由hj推出OfEquivEquivCond。 -/
private lemma gcongrAux (hS : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n w c a) (hc : c ≤ c') : OfEquivEquivCond p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)
/-- 由线性关系推出幂的上界。 -/
private lemma powBoundAux_740 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤
    a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith
/-- 由整数约束推出幂的上界。 -/
private lemma powBoundAux_945 {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := powBoundAux_740 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂
end PrimeCondCond_7
open PrimeCondCond_7 in
/-- 分情形证明PrimeCondCond_7。 -/
theorem hcomapEqSubmod : PrimeCondCond_7 := by
  intro hS hU hW hTop hCS hcomapEq p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc
      hΓ hk finrankLog_3
    hj₁ isAbovePlace_4
  set R := submodAux_161 p m k ρ z
  set J := submodAux_17 p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have hPj : ∀ I' : ProjH fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, domDeg p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (filter3 p m z.x (P.matrixAux_75 z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := hcomapEq p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (isAbovePlace_4 (j + 1) (by omega) (by omega)) I' hI' hn
      exact mulBoundAux_174 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have hLeAntisymmEq : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [hLeAntisymmEq, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk finrankLog_3 hI' hn
      have hcs : P.matrixAux_75 z (j : ℕ) = P.matrixAux_75 z s := by rw [hLeAntisymmEq]
      rw [hcs]
      have h' := mulBoundAux_174 (submodBound_68 hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine submodBound_53 hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ domDeg p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ smDep p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, domDeg p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.primeCharP_3.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, OfEquivEquivCond p K (m + 1) w (g : ℝ) (P.fldE z j l a) := by
      intro l a
      unfold ShapeKind.fldE
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact gcongrAux hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact gcongrAux hS h (by positivity)
    have hcols : ∀ l a, OfEquivEquivCond p K (m + 1) w ((g + g : ℕ) : ℝ) (P.matrixAux_75 z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have hspecA : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.normLePow
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.matrixAux_75 z j) w _ I i (by omega)
          (by have := hc.size; have := hc.hGLtP; omega) hspecA hQ hc.aevalPderiv
      hcols finrankLog_3 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := mulBoundAux_174 (mulBoundAux_174 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine submodBound_53 hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have hbalanced := hc.degree_lt
    exact_mod_cast powBoundAux_945 ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := powBoundAux_740 ha4 hba
      refine Submodule.mem_sup_right (mulBoundAux_174 le_rfl (hmono ?_) (hPj I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have hSubmodEqBy_5 : SmH p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        mulBoundAux_174 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (finrankLog_3 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk hSubmodEqBy_5 hPj hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.evalE2 z (some j) f)).1
      have hb := powBoundAux_740 ha4 hba
      refine sup_le_sup (mulBoundAux_174 le_rfl (hE ?_)) (submodBound_53 hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
namespace FinrankBoundCond_3
/-- 借助单调性证明维数的上界。 -/
theorem unfoldGcongrLe (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    finrankBound_11 d n L ≤ finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialAux_16
  gcongr
end FinrankBoundCond_3
/-- 用归纳法证明FinrankBoundCond_3。 -/
theorem succMaxLe : FinrankBoundCond_3 := by
  intro d n s
  induction s with
  | zero => intro L; simp [maxFinrankBound]
  | succ s ih =>
    intro L
    have hL : L + arithmeticFixedDegree_3 d + s * arithmeticFixedDegree_3 d = L + (s + 1) * arithmeticFixedDegree_3 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (FinrankBoundCond_3.unfoldGcongrLe d n (by omega))
    · simpa [hL] using ih (L + arithmeticFixedDegree_3 d)
end Arithmetic.FixedDegree
end

/- P.M45145 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.RelativeForm.NumFieldMatrixCond_4 NumFieldInfinitePlaceCond_6
open AbcStatement (ht)
open Fintype (card)
namespace CardBoundCond_2
variable {F : Type} [Field F] [NumberField F]
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 化简后证明ht为零。 -/
theorem valueEqZero_19 : ht (0 : F) = 0 := by simp [ht]
/-- 化简后证明ht为零。 -/
theorem singleEq_7 : ht (1 : F) = 0 := by simp [ht]
/-- 改写后证明ht恒等式。 -/
theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by rw [ht, ht, Height.logHeight₁_inv]
/-- 改写后证明ht恒等式。 -/
theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by rw [ht, ht, Height.logHeight₁_neg]
/-- 改写后证明幂恒等式。 -/
theorem powEqMul_3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)
/-- 改写后证明商的上界。 -/
theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← unfoldLogHeightEq y]
  exact mulLeAdd_2 x y⁻¹
/-- 由线性关系推出和式的上界。 -/
theorem addLeLog_2 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith
/-- 用归纳法证明和式的上界。 -/
theorem sumLeCard_2 {ι : Type} (t : Finset ι) (f : ι → F) :
    ht (∑ i ∈ t, f i) ≤ ∑ i ∈ t, ht (f i) + t.card * Real.log 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [valueEqZero_19]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := addLeLog_2 (f a) (∑ i ∈ t, f i)
    push_cast
    linarith
/-- 化简后证明幂的上界。 -/
theorem powLeNatAbs (x : F) (m : ℤ) : ht (x ^ m) ≤ m.natAbs * ht x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp [powEqMul_3]
  · simp [unfoldLogHeightEq, powEqMul_3]
/-- 用归纳法证明ht的上界。 -/
theorem logBound_10 (n : ℕ) : ht (n : F) ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  induction n with
  | zero => simp [valueEqZero_19]
  | succ n ih =>
    push_cast
    have := addLeLog_2 (n : F) 1
    rw [singleEq_7] at this
    linarith
/-- 化简后证明ht的上界。 -/
theorem abcStatementLeLog (n : ℤ) : ht (n : F) ≤ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using logBound_10 (F := F) m
  · simpa [unfoldLogHeightEq_2] using logBound_10 (F := F) m
/-- 改写后证明ht的上界。 -/
theorem logBound_318 (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    simpa using oneBound_27 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  have hvAux (v : InfinitePlace F) : v (n : F) = n := by simp
  simp only [hfin, finsum_zero, add_zero, hvAux, Real.log_of_nat_eq_posLog]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ hd.ne']
/-- 改写后证明Real.posLog恒等式。 -/
theorem posLogEq {a : ℝ} (ha : 0 ≤ a) : Real.posLog (max 1 a) = Real.posLog a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, Real.posLog_one, eq_comm, Real.posLog_eq_zero_iff, abs_of_nonneg ha]
    exact h
  · rw [max_eq_right h]
/-- 由线性关系推出ht的上界。 -/
theorem addBound_305 {x u : F} {B : ℝ} (hu : u ≠ 0) (hB : 0 ≤ B)
    (hinf : ∀ w : InfinitePlace F, w x ≤ Real.exp B)
    (hfin : ∀ w : FinitePlace F, w x ≤ max 1 (w u⁻¹)) : ht x ≤ B + ht u := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) ≤ finrank ℚ F * B := by
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * B :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            ((Real.posLog_le_posLog (by linarith [apply_nonneg v x]) (hinf v)).trans
              (by rw [Real.posLog_eq_log
                    (by rw [abs_of_pos (Real.exp_pos B)]; exact Real.one_le_exp hB),
                Real.log_exp])) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  have hle : ∀ w : FinitePlace F, Real.posLog (w x) ≤ Real.posLog (w u⁻¹) := fun w =>
    (Real.posLog_le_posLog (by linarith [apply_nonneg w x]) (hfin w)).trans
      (le_of_eq (posLogEq (apply_nonneg w _)))
  have hg : (fun w : FinitePlace F => Real.posLog (w u⁻¹)).HasFiniteSupport := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hu)).subset fun w hw => ?_
    intro h1
    apply hw
    simp only [h1, Real.posLog_one]
  have hf : (fun w : FinitePlace F => Real.posLog (w x)).HasFiniteSupport := by
    refine hg.subset fun w hw => ?_
    intro h0
    apply hw
    exact le_antisymm (h0 ▸ hle w) Real.posLog_nonneg
  have hF := finsum_le_finsum hf hg hle
  have hU : ∑ᶠ w : FinitePlace F, Real.posLog (w u⁻¹) ≤ Height.logHeight₁ u⁻¹ := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v u⁻¹) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  rw [← unfoldLogHeightEq u, ht, ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne',
    NumberField.logHeight₁_eq]
  linarith
/-- 由多项式不等式推出幂的上界。 -/
theorem powLeAdd_12 (hF : MonotoneCondCond) (g : ℕ) :
    1000 ≤ (arithmeticAux 0)^[10] g ∧ g ≤ (arithmeticAux 0)^[10] g ∧ exLogCard 0 1 ((g + 1) ^ 3) ≤ (arithmeticAux 0)^[10] g ∧
      ((arithmeticAux 0)^[10] g) ^ 16 ≤ exLogCard 0 2 g := by
  obtain ⟨hcastAux, -, hPowEqMatrix⟩ := hF 0
  obtain ⟨hmono, hpowA, hmul, -⟩ := hPowEqMatrix (arithmeticAux 0) hcastAux
  have hQ : ∀ i j, i ≤ j → (arithmeticAux 0)^[i] g ≤ (arithmeticAux 0)^[j] g := fun i j h =>
    hmono i j g g h le_rfl
  have hsq : ∀ i x, x ≤ (arithmeticAux 0)^[i] g → x ^ 2 ≤ (arithmeticAux 0)^[i + 1] g := fun i x hx => by
    have h := (hmul i g x x hx hx).1
    have : x ^ 2 ≤ 1000 * (x + x + x * x + 1) := by nlinarith
    exact this.trans h
  have hPowEqLeTrans_2 : 1000 ≤ (arithmeticAux 0)^[1] g := by
    have h := (hmul 0 g 0 0 (Nat.zero_le _) (Nat.zero_le _)).1
    have e : 1000 * (0 + 0 + 0 * 0 + 1) = 1000 := by norm_num
    rw [e] at h
    exact h
  have toIntegerAux : (g + 1) ^ 3 ≤ (arithmeticAux 0)^[1] g := by
    refine hpowA 0 g (g + 1) 3 ?_ (by norm_num)
    rw [Function.iterate_zero, id]
    omega
  have hH : exLogCard 0 1 ((g + 1) ^ 3) ≤ (arithmeticAux 0)^[10] g := by
    calc exLogCard 0 1 ((g + 1) ^ 3) = (arithmeticAux 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (arithmeticAux 0)^[9] ((arithmeticAux 0)^[1] g) := hmono _ _ _ _ le_rfl toIntegerAux
      _ = (arithmeticAux 0)^[9 + 1] g := (Function.iterate_add_apply _ 9 1 g).symm
  refine ⟨hPowEqLeTrans_2.trans (hQ 1 10 (by norm_num)), hQ 0 10 (by norm_num), hH, ?_⟩
  have exp148 := hsq 13 _ (hsq 12 _ (hsq 11 _ (hsq 10 _ le_rfl)))
  have e : ((arithmeticAux 0)^[10] g) ^ 16 = (((((arithmeticAux 0)^[10] g) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  exact exp148.trans (hQ 14 81 (by norm_num))
omit [NumberField F] in
/-- 清分母后证明乘积的上界。 -/
theorem mulLeAdd_49 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (⌈a / b⌉₊ : ℝ) * b ≤ a + b := by
  rcases hb.eq_or_lt with h | h
  · subst h; simp [ha]
  · have := Nat.ceil_lt_add_one (div_nonneg ha hb)
    calc (⌈a / b⌉₊ : ℝ) * b ≤ (a / b + 1) * b := mul_le_mul_of_nonneg_right this.le hb
      _ = a + b := by field_simp
/-- 由线性关系推出ht等条件同时成立。 -/
theorem cardBound_172 (hQ : NumFieldQuotOfSizeCond (exLogCard 0 1)) (leadAux_7 : MatrixLeadCond) {n : ℕ} {ι : Type}
    [Fintype ι] (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ l k, ht (M l k) ≤ B) :
    (∀ l i, ht ((mulEqFactorial M τ).1 l i) ≤ exLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B) ∧
      ∀ i k, ht ((mulEqFactorial M τ).2 i k) ≤ exLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := by
  have hG : (0 : ℝ) ≤ exLogCard 0 1 ((n + 1) ^ 2) := Nat.cast_nonneg _
  have hsum : ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ card ι * n * B := by
    calc ∑ q : ι × Fin n, ht (M q.1 q.2) ≤ ∑ _q : ι × Fin n, B :=
          Finset.sum_le_sum fun q _ => hM q.1 q.2
      _ = card ι * n * B := by simp [Fintype.card_prod]
  have hquot : ∀ x : F, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) x →
      ht x ≤ exLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B := fun x hx =>
    ((hQ _ F (ι × Fin n) _ x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hG)).trans
      (le_add_of_nonneg_right hB)
  have hCBd2 : (0 : ℝ) ≤ 1 + card ι * n * B := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card ι)) (Nat.cast_nonneg n)) hB
    linarith
  have hlowAux : ∀ x : F, ht x ≤ B → ht x ≤ exLogCard 0 1 ((n + 1) ^ 2) * (1 + card ι * n * B) + B :=
    fun x hx => hx.trans (le_add_of_nonneg_left (mul_nonneg hG hCBd2))
  unfold mulEqFactorial
  split_ifs with h
  · obtain ⟨Y, B', hSubmodDepMembership⟩ := leadAux_7 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
      ComputableMatrixCond M τ p.1 p.2) ⟨(Y, B'), hSubmodDepMembership⟩
    exact ⟨fun l i => hquot _ (hF.2.2.2.1 l i), fun i k => hquot _ (hF.2.2.2.2.1 i k)⟩
  · refine ⟨fun l i => hlowAux _ (hM l i), fun i k => hlowAux _ ?_⟩
    change ht ((1 : Matrix (Fin n) (Fin n) F) i k) ≤ B
    rw [Matrix.one_apply]
    split_ifs <;> simp [singleEq_7, valueEqZero_19, hB]
/-- 分情形证明ht的上界。 -/
theorem addBound_448 {ι : Type} [Fintype ι] [DecidableEq ι] {κ : DepTauDep ι} {u : F} {W : ℕ}
    (hu : u ≠ 0) (hValueNeZero_21 : κ.ShiftCond W) (a b : ι) : ht (matrixAux_138 κ u a b) ≤ ht u + 2 * W := by
  have hu0 := valNonneg2 u
  have he : ∀ l, ht (κ.e l : F) ≤ W := fun l =>
    (abcStatementLeLog _).trans (by exact_mod_cast hValueNeZero_21.1 l)
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have honeA : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ ht u + 2 * W := by
    rintro x (rfl | rfl) <;> simp [valueEqZero_19, singleEq_7] <;> positivity
  by_cases hk : κ.kind = 1
  · have hM := matrixEqOne_25 (Int.cast_ne_zero.2 (hValueNeZero_21.2.2 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixAux_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixAux_286,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · linarith [logBound_11 u (κ.e κ.i₀ : F), he κ.i₀]
    · linarith [logBound_11 (-(κ.e a : F)) (κ.e κ.i₀ : F), unfoldLogHeightEq_2 (κ.e a : F), he a, he κ.i₀]
    · rw [Matrix.one_apply]
      exact honeA _ (by split_ifs <;> simp)
  · simp only [matrixAux_138, hk, ↓reduceIte, Matrix.one_apply]
    exact honeA _ (by split_ifs <;> simp)
variable {s r : ℕ} {φ : Type}
/-- 由线性关系推出对数非负。 -/
theorem logNonneg_28 (d : NumFieldMatrixInfinitePlaceData F s r) (hJA : 0 ≤ d.J) (hOneLeMul_2 : 1 ≤ 10 * (d.K : ℝ) * d.T) :
    0 ≤ d.logEvalIff ∧ d.logEvalIff ≤ d.J + Real.log 2 := by
  have hy0 : 0 ≤ d.J / (10 * d.K * d.T) := div_nonneg hJA (by linarith)
  have hyJImpl : d.J / (10 * d.K * d.T) ≤ d.J := div_le_self hJA hOneLeMul_2
  have hpos : 0 < d.evalIff := Nat.ceil_pos.2 (Real.exp_pos _)
  have hle : (d.evalIff : ℝ) ≤ 2 * Real.exp (d.J / (10 * d.K * d.T)) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (d.J / (10 * d.K * d.T))).le
    have h2 := Real.one_le_exp hy0
    unfold NumFieldMatrixInfinitePlaceData.evalIff
    linarith
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  unfold NumFieldMatrixInfinitePlaceData.logEvalIff
  calc Real.log d.evalIff ≤ Real.log (2 * Real.exp (d.J / (10 * d.K * d.T))) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = Real.log 2 + d.J / (10 * d.K * d.T) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ d.J + Real.log 2 := by linarith
/-- 由线性关系推出幂的上界。 -/
theorem sizeLeLog (d : NumFieldMatrixInfinitePlaceData F s r) (b : Bool) (j : ℕ) (k : Fin (s + r)) {Λ : ℝ}
    (hΛ : ∀ a, d.L a ≤ Λ) (hValueNonneg_23 : 0 ≤ Λ) (hS : 0 ≤ d.logEvalIff) :
    ht (d.factorialAux_19 b ^ d.size j k) ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
  have hl2Aux : 0 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  cases b
  · simp only [NumFieldMatrixInfinitePlaceData.factorialAux_19, Bool.false_eq_true, ↓reduceIte, one_pow, singleEq_7]
    linarith
  · simp only [NumFieldMatrixInfinitePlaceData.factorialAux_19, ↓reduceIte]
    rw [powEqMul_3, unfoldLogHeightEq]
    have hscAux : ht (d.evalIff : F) ≤ d.logEvalIff := logBound_318 (F := F) d.evalIff
    have htLeRk : (d.size j k : ℝ) * d.logEvalIff ≤ Λ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
      unfold NumFieldMatrixInfinitePlaceData.size
      split_ifs with h
      · refine (mulLeAdd_49 (add_nonneg (le_max_right _ _) hl2Aux) hS).trans ?_
        have := max_le (hΛ ⟨k, h.2⟩) hValueNonneg_23
        linarith
      · exact (mulLeAdd_49 hl2Aux hS).trans (by linarith)
    calc (d.size j k : ℝ) * ht (d.evalIff : F) ≤ d.size j k * d.logEvalIff :=
          mul_le_mul_of_nonneg_left hscAux (Nat.cast_nonneg _)
      _ ≤ _ := htLeRk
/-- 由fldE推出ht的上界。 -/
theorem fieldEqLeB (d : NumFieldMatrixInfinitePlaceData F s r) (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hν : ∀ l a, ht (d.ν l a) ≤ B) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.fldE π j l k) ≤ B := by
  unfold NumFieldMatrixInfinitePlaceData.fldE
  split_ifs
  · exact hν _ _
  · rwa [singleEq_7]
  · rwa [valueEqZero_19]
/-- 由线性关系推出ht的上界。 -/
theorem logBound_455 (d : NumFieldMatrixInfinitePlaceData F s r) (ch : ShapeOrderClsShapeData s r φ)
    (κ : DepTauDep (Fin s ⊕ Fin r)) (j : ℕ) {BsA shapeAux_6 ElimInlCond : ℝ} (hValueNonneg_115 : 0 ≤ shapeAux_6)
    (hs : ∀ a b, ht (matrixAux_138 κ (d.u κ.real) a b) ≤ BsA) (hν : ∀ l a, ht (d.ν l a) ≤ shapeAux_6)
    (hvAux : ∀ k, ht (d.factorialAux_19 κ.real ^ d.size j k) ≤ ElimInlCond) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    ht (d.matrixAux_173 ch κ j l k) ≤ (s + r) * (BsA + shapeAux_6 + Real.log 2) + ElimInlCond := by
  unfold NumFieldMatrixInfinitePlaceData.matrixAux_173
  rw [Matrix.mul_diagonal]
  refine (mulLeAdd_2 _ _).trans (add_le_add ?_ (hvAux k))
  rw [Matrix.mul_apply]
  refine (sumLeCard_2 _ _).trans ?_
  have h : ∑ m, ht (matrixAux_138 κ (d.u κ.real) l m * d.fldE (ch.π j) j m k) ≤
      ∑ _m : Fin s ⊕ Fin r, (BsA + shapeAux_6) := Finset.sum_le_sum fun m _ =>
    (mulLeAdd_2 _ _).trans (add_le_add (hs l m) (fieldEqLeB d _ j hValueNonneg_115 hν m k))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith
/-- 分情形证明ht的上界。 -/
theorem addBound_307 {ι : Type} [Fintype ι] [DecidableEq ι] {m K D W : ℕ} {x : ι → F} {J : ℝ}
    {u : Bool → F} {infPlace : InfinitePlace F → DepTauDep ι} {κ₁ : FinitePlace F → DepTauDep ι}
    {S : Finset (FinitePlace F)} {V : Matrix (Fin m) ι F} {ν : Matrix ι (Fin m) F}
    {L : Fin m → ℝ} (hK : InfinitePlaceShiftCondCond K D W x J u infPlace κ₁ S)
    (hMin : MatrixDetCond_13 x V (fun w => matrixAux_138 (κ₁ w) (u false)) ν L) (hL : ∀ a, 0 ≤ L a)
    (l : ι) (a : Fin m) : ht (ν l a) ≤ L a + ht (u false) := by
  obtain ⟨hu, -, hfin, -⟩ := hK
  have hu0 := (hu false).1
  refine addBound_305 hu0 (hL a) (fun w => (hMin.2.2.1 l a).2 w) fun w => ?_
  obtain ⟨hValueNeZero_21, -, -, -, -, -⟩ := hfin w
  have hΦ : ∀ i, w ((matrixAux_138 (κ₁ w) (u false) * ν) i a) ≤ 1 := fun i => (hMin.2.2.1 i a).1 w
  by_cases hk : (κ₁ w).kind = 1
  · have hM := matrixEqOne_25
      (Int.cast_ne_zero.2 (hValueNeZero_21.2.2 hk) : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0) hu0
    have hs : matrixAux_138 (κ₁ w) (u false) = matrixAux_286 (κ₁ w).i₀ (κ₁ w).e (u false) := by
      simp only [matrixAux_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    rw [hs] at hΦ
    have hν : ν = Matrix.updateCol 1 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) *
        (matrixAux_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) := by
      rw [← Matrix.mul_assoc, hM, Matrix.one_mul]
    have hl : ν l a = (if l = (κ₁ w).i₀ then 0 else
        (matrixAux_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) l a) +
        ((κ₁ w).e l : F) / u false * (matrixAux_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν)
            (κ₁ w).i₀ a := by
      conv_lhs => rw [hν]
      exact matrixEqAdd_14 _ _ (fun i =>
          (matrixAux_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) i a) l
    rw [hl]
    refine (w.add_le _ _).trans (max_le_max ?_ ?_)
    · split_ifs
      · simp
      · exact hΦ l
    · rw [map_mul, map_div₀, div_eq_mul_inv, ← map_inv₀]
      calc w ((κ₁ w).e l : F) * w (u false)⁻¹ *
            w ((matrixAux_286 (κ₁ w).i₀ (κ₁ w).e (u false) * ν) (κ₁ w).i₀ a)
          ≤ 1 * w (u false)⁻¹ * 1 := by
            gcongr
            · exact oneBound_27 w _
            · exact hΦ _
        _ = w (u false)⁻¹ := by ring
  · have hs : matrixAux_138 (κ₁ w) (u false) = 1 := by simp [matrixAux_138, hk]
    rw [hs] at hΦ
    simpa using (hΦ l).trans (le_max_left _ _)
omit [NumberField F] in
/-- 由线性关系推出幂的上界。 -/
theorem valueEqZero_342 {N J : ℝ} (hN : 1000 ≤ N) (hJA : 0 ≤ J) (a : ℕ) :
    1000 * (N ^ a * J) ≤ N ^ (a + 1) * J := by
  have h0 : 0 ≤ N ^ a * J := mul_nonneg (pow_nonneg (by linarith) a) hJA
  rw [pow_succ, mul_comm (N ^ a) N, mul_assoc]
  exact mul_le_mul_of_nonneg_right hN h0
end CardBoundCond_2
open CardBoundCond_2
/-- 由线性关系推出CardBoundCond_2。 -/
theorem hbalancedSubmod : CardBoundCond_2 := by
  intro hF hQ leadAux_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨hk, hs, -, hK, hbalanced, -, hKW, -, -, hTotalDegreeLeG, -, -, hJA, hsum, -, hAevalEq_26, hHbalanced, hMin, hL, -⟩ := hP
  obtain ⟨hPowEqLeTrans_2, hCoeffLeN, hHN, hMulBound_25⟩ := powLeAdd_12 hF g
  generalize (arithmeticAux 0)^[10] g = submodAux_35 at hPowEqLeTrans_2 hCoeffLeN hHN hMulBound_25
  obtain ⟨N, hXEq_2⟩ : ∃ N : ℝ, N = submodAux_35 := ⟨_, rfl⟩
  have hN : (1000 : ℝ) ≤ N := by rw [hXEq_2]; exact_mod_cast hPowEqLeTrans_2
  have inlInr : (0 : ℝ) ≤ N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hG : N ^ 16 ≤ (exLogCard 0 2 g : ℝ) := by rw [hXEq_2]; exact_mod_cast hMulBound_25
  have hGenusEqG : d.K ≤ g := (Nat.lt_pow_self (by omega : 1 < d.K + 1)).le.trans (hKW.trans hTotalDegreeLeG)
  have hKN : (d.K : ℝ) ≤ N := by rw [hXEq_2]; exact_mod_cast hGenusEqG.trans hCoeffLeN
  have hWDvdN : (d.W : ℝ) ≤ N := by rw [hXEq_2]; exact_mod_cast hTotalDegreeLeG.trans hCoeffLeN
  have hnN : (s : ℝ) + r ≤ N := by rw [hXEq_2]; exact_mod_cast (hK.trans hGenusEqG).trans hCoeffLeN
  have hn0Aux : (0 : ℝ) ≤ s + r := add_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg r)
  have hsN : (s : ℝ) ≤ N := by
    have : (s : ℝ) ≤ s + r := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    linarith
  have hPowEq_153 : (exLogCard 0 1 ((g + 1) ^ 3) : ℝ) ≤ N := by rw [hXEq_2]; exact_mod_cast hHN
  have hLog3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfe : 0 ≤ cfAux_2 F := by
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have h2 : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg hD') (Nat.cast_nonneg _)
    unfold cfAux_2
    positivity
  have hc1 : 1 ≤ height c := by
    have h : 0 ≤ ∑ i, ht (c i) := Finset.sum_nonneg fun i _ => valNonneg2 (c i)
    unfold height
    linarith
  have hG1Aux : (1 : ℝ) ≤ exLogCard 0 2 g := le_trans (one_le_pow₀ hN1) hG
  have hcJ : height c + cfAux_2 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) hG1Aux) hJA
  have hJ1 : 1 ≤ d.J := by linarith
  have hJ0Aux : 0 ≤ d.J := by linarith
  have hst : ∀ a b : ℕ, a + 1 = b → 1000 * (N ^ a * d.J) ≤ N ^ b * d.J := fun a b h =>
    h ▸ valueEqZero_342 hN hJ0Aux a
  have hmo : ∀ {a b : ℕ}, a ≤ b → N ^ a * d.J ≤ N ^ b * d.J := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 h) hJ0Aux
  have hP0 : ∀ a : ℕ, 0 ≤ N ^ a * d.J := fun a => mul_nonneg (pow_nonneg inlInr a) hJ0Aux
  have hIdealEqBy_2 : ∀ a : ℕ, d.J ≤ N ^ a * d.J := fun a => by simpa using hmo (Nat.zero_le a)
  have hxs : ∑ l, ht (d.x l) ≤ N ^ 1 * d.J :=
    hsum.trans (by rw [pow_one]; exact mul_le_mul_of_nonneg_right hKN hJ0Aux)
  have hx : ∀ l, ht (d.x l) ≤ N ^ 1 * d.J := fun l =>
    (Finset.single_le_sum (fun i _ => valNonneg2 (d.x i)) (Finset.mem_univ l)).trans hxs
  have hu : ∀ a, ht (d.u a) ≤ N ^ 2 * d.J := by
    intro a
    have h := (hHbalanced.1 a).2
    have h6Aux := mul_le_mul_of_nonneg_right hKN hJ0Aux
    have e : (6 * (d.K : ℝ) + 1) * d.J = 6 * (d.K * d.J) + d.J := by ring
    linarith [hst 1 2 rfl, hP0 1, hIdealEqBy_2 1]
  have hVbAux : ∀ a l, ht (V a l) ≤ N ^ 3 * d.J := by
    intro a l
    have hq := hQ _ F _ _ _ (hAevalEq_26 a l)
    rw [Fintype.sum_sum_type] at hq
    simp only [Sum.elim_inl, Sum.elim_inr] at hq
    have hc : 1 + ∑ i, ht (c i) ≤ d.J := by unfold height at hcJ; linarith
    have hB : 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) ≤ N ^ 1 * d.J + N ^ 1 * d.J := by
      linarith [hIdealEqBy_2 1]
    have h0 : 0 ≤ 1 + (∑ i, ht (c i) + ∑ l, ht (d.x l)) := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valNonneg2 (c i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valNonneg2 (d.x i)]
    have h1 := mul_le_mul hPowEq_153 hB h0 inlInr
    have h2 : N * (N ^ 1 * d.J + N ^ 1 * d.J) = 2 * (N ^ 2 * d.J) := by ring
    linarith [hst 2 3 rfl, hP0 2]
  have hlc : ∀ l b, ht (matrixAux_153 d.x V l b) ≤ N ^ 4 * d.J := fun l b => by
    have := logBound_11 (V b l) (d.x l)
    unfold matrixAux_153
    linarith [hVbAux b l, hx l, hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hP0 3]
  have hL0Aux : ∀ a, 0 ≤ d.L a := fun a =>
    le_trans (div_nonneg hJ0Aux (Nat.cast_nonneg k)) (hL a).le
  have hLbImpl : ∀ a, d.L a ≤ N ^ 7 * d.J := by
    intro a
    have h := hMin.2.2.2.1 a
    have hs1 : ∀ l, ∑ b, ht (matrixAux_153 d.x V l b) ≤ N * (N ^ 4 * d.J) := fun l =>
      (Finset.sum_le_sum fun b _ => hlc l b).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hsN (hP0 4))
    have hs2Aux : ∑ l, ∑ b, ht (matrixAux_153 d.x V l b) ≤ N * (N * (N ^ 4 * d.J)) :=
      (Finset.sum_le_sum fun l _ => hs1 l).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right hnN (mul_nonneg inlInr (hP0 4)))
    have e6 : N * (N * (N ^ 4 * d.J)) = N ^ 6 * d.J := by ring
    linarith [hst 6 7 rfl, hIdealEqBy_2 6, hP0 6]
  have hν : ∀ l a, ht (d.ν l a) ≤ N ^ 8 * d.J := fun l a => by
    have := addBound_307 hHbalanced hMin hL0Aux l a
    linarith [hLbImpl a, hu false, hmo (show 2 ≤ 7 by norm_num), hst 7 8 rfl, hP0 7]
  have hOneLeMul_2 : 1 ≤ 10 * (d.K : ℝ) * d.T := by
    have h1 : (1 : ℝ) ≤ d.K := by exact_mod_cast (show 1 ≤ d.K by omega)
    have h2 : (1 : ℝ) ≤ d.T := by exact_mod_cast (show 1 ≤ d.T by omega)
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    linarith
  obtain ⟨hS0, hS1⟩ := CardBoundCond_2.logNonneg_28 d hJ0Aux hOneLeMul_2
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hvAux : ∀ b, ht (d.factorialAux_19 b) ≤ N ^ 1 * d.J := by
    intro b
    cases b
    · simp only [NumFieldMatrixInfinitePlaceData.factorialAux_19, Bool.false_eq_true, ↓reduceIte, singleEq_7]; exact hP0 1
    · simp only [NumFieldMatrixInfinitePlaceData.factorialAux_19, ↓reduceIte, unfoldLogHeightEq]
      have := logBound_318 (F := F) d.evalIff
      have : Real.log d.evalIff = d.logEvalIff := rfl
      linarith [hIdealEqBy_2 0, hst 0 1 rfl, hP0 0]
  have hvp : ∀ b j kkA, ht (d.factorialAux_19 b ^ d.size j kkA) ≤ N ^ 8 * d.J := by
    intro b j kkA
    have h := sizeLeLog d b j kkA hLbImpl (hP0 7) hS0
    have hsq : (((s + r) ^ 2 : ℕ) : ℝ) ≤ N ^ 2 := by
      push_cast; exact pow_le_pow_left₀ hn0Aux hnN 2
    have h2 : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ N ^ 2 * d.J :=
      mul_le_mul hsq (hl2Aux.trans hJ1) (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [hmo (show 2 ≤ 7 by norm_num), hIdealEqBy_2 7, hst 7 8 rfl, hP0 7]
  have hsF : ∀ f a b, ht (matrixAux_138 (ch.shape f) (d.u (ch.shape f).real) a b) ≤ N ^ 3 * d.J := by
    intro f a b
    have := addBound_448 (hHbalanced.1 (ch.shape f).real).1 (hC.1 f) a b
    have hW2Impl : 2 * (d.W : ℝ) ≤ 2 * (N ^ 1 * d.J) := by
      have h := mul_le_mul_of_nonneg_right hWDvdN hJ0Aux
      have h' : (d.W : ℝ) ≤ d.W * d.J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
      linarith
    linarith [hu (ch.shape f).real, hmo (show 1 ≤ 2 by norm_num), hst 2 3 rfl, hP0 2]
  have hM : ∀ f j l kkA, ht (d.matrixAux_173 ch (ch.shape f) j l kkA) ≤ N ^ 10 * d.J := by
    intro f j l kkA
    have h := logBound_455 d ch (ch.shape f) j (hP0 8) (hsF f) hν (hvp _ j) l kkA
    have hB : N ^ 3 * d.J + N ^ 8 * d.J + Real.log 2 ≤ 3 * (N ^ 8 * d.J) := by
      linarith [hmo (show 3 ≤ 8 by norm_num), hIdealEqBy_2 8]
    have h1 := mul_le_mul hnN hB (by linarith [hP0 3, hP0 8, hLog3]) inlInr
    have intermediateFieldIndepConditionMap : N * (3 * (N ^ 8 * d.J)) = 3 * (N ^ 9 * d.J) := by ring
    linarith [hmo (show 8 ≤ 9 by norm_num), hst 9 10 rfl, hP0 9]
  have hfac : ∀ f (j : ℕ), (∀ l i, ht ((d.matrixAux_155 ch f j).1 l i) ≤ N ^ 14 * d.J) ∧
      ∀ i kkA, ht ((d.matrixAux_155 ch f j).2 i kkA) ≤ N ^ 14 * d.J := by
    intro f j
    have h := cardBound_172 hQ leadAux_7 (d.matrixAux_173 ch (ch.shape f) j)
      (ch.order f (Fin.ofNat _ j)) (hP0 10) (hM f j)
    have hlv : (exLogCard 0 1 ((s + r + 1) ^ 2) : ℝ) ≤ N := by
      refine le_trans ?_ hPowEq_153
      have : (s + r + 1) ^ 2 ≤ (g + 1) ^ 3 := by
        have h1 : s + r + 1 ≤ g + 1 := by omega
        calc (s + r + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      exact_mod_cast ((hF 0).2.2 (arithmeticAux 0) (hF 0).1).1 (9 ^ 1) (9 ^ 1) _ _ le_rfl this
    have hcard : (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
        N ^ 12 * d.J := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      have := mul_le_mul (mul_le_mul hnN hnN hn0Aux inlInr) (le_refl (N ^ 10 * d.J))
        (hP0 10) (mul_nonneg inlInr inlInr)
      have e : N * N * (N ^ 10 * d.J) = N ^ 12 * d.J := by ring
      linarith
    have hB : (exLogCard 0 1 ((s + r + 1) ^ 2) : ℝ) *
        (1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J)) + N ^ 10 * d.J ≤
        N ^ 14 * d.J := by
      have h1 : 1 + (card (Fin s ⊕ Fin r) : ℝ) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) ≤
          2 * (N ^ 12 * d.J) := by linarith [hIdealEqBy_2 12, hP0 12]
      have hc0 : (0 : ℝ) ≤ 1 + card (Fin s ⊕ Fin r) * ((s + r : ℕ) : ℝ) * (N ^ 10 * d.J) := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (card (Fin s ⊕ Fin r)))
          (Nat.cast_nonneg (s + r))) (hP0 10)
        linarith
      have h2 := mul_le_mul hlv h1 hc0 inlInr
      have e : N * (2 * (N ^ 12 * d.J)) = 2 * (N ^ 13 * d.J) := by ring
      linarith [hmo (show 10 ≤ 13 by norm_num), hst 13 14 rfl, hP0 13]
    unfold NumFieldMatrixInfinitePlaceData.matrixAux_155
    exact ⟨fun l i => (h.1 l i).trans hB, fun i kkA => (h.2 i kkA).trans hB⟩
  have key : ∀ a : ℕ, a ≤ 14 → ∀ y : F, ht y ≤ N ^ a * d.J → ht y ≤ exLogCard 0 2 g * d.J :=
    fun a ha y hy => hy.trans ((hmo (ha.trans (by norm_num : 14 ≤ 16))).trans
      (mul_le_mul_of_nonneg_right hG hJ0Aux))
  refine ⟨fun l => ⟨key 1 (by norm_num) _ (hx l), fun kkA => key 8 (by norm_num) _ (hν l kkA)⟩,
    fun a => ⟨key 2 (by norm_num) _ (hu a), key 1 (by norm_num) _ (hvAux a)⟩, fun j f i => ?_⟩
  have hValueNeZero_21 := hC.1 f
  have hu' : ∀ l, ht (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)) ≤ N ^ 4 * d.J := by
    intro l
    have h1 := mulLeAdd_2 (d.x l) (d.u (ch.shape f).real ^ (-(ch.shape f).e l))
    have h2 := powLeNatAbs (d.u (ch.shape f).real) (-(ch.shape f).e l)
    have h3 : ((-(ch.shape f).e l).natAbs : ℝ) ≤ N := by
      rw [Int.natAbs_neg]; exact le_trans (by exact_mod_cast hValueNeZero_21.1 l) hWDvdN
    have h4 := mul_le_mul h3 (hu (ch.shape f).real) (valNonneg2 _) inlInr
    have e3A : N * (N ^ 2 * d.J) = N ^ 3 * d.J := by ring
    linarith [hmo (show 1 ≤ 3 by norm_num), hst 3 4 rfl, hx l, hP0 3]
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · refine key 2 (by norm_num) _ ?_
    simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hu (ch.shape f).real
  · refine key 4 (by norm_num) _ ?_
    simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hu' l
  · refine key 5 (by norm_num) _ ?_
    simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, Sum.elim_inl, Sum.elim_inr]
    refine (logBound_11 _ _).trans ?_
    have h1 : ht (d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0)) ≤
        N ^ 2 * d.J := by
      split_ifs
      · rw [pow_one]; exact hu _
      · rw [pow_zero, singleEq_7]; exact hP0 2
    linarith [hu' l, hmo (show 2 ≤ 4 by norm_num), hst 4 5 rfl, hP0 4]
  · refine key 14 le_rfl _ ?_
    simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact (hfac f _).1 _ _
    · rw [valueEqZero_19]; exact hP0 14
  · refine key 14 le_rfl _ ?_
    simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · rw [valueEqZero_19]; exact hP0 14
    · exact (hfac f _).1 _ _
  · refine key 1 (by norm_num) _ ?_
    simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hvAux (ch.shape f).real
  · refine key 14 le_rfl _ ?_
    simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight] using (hfac f _).2 q.1 q.2
end Arithmetic.FixedDegree
end
end

/- P.M24834 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead AbsValMatrixCond)
open AbcStatement (ht)
namespace ArithFixedDegreeCond_22
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出height至少为一。 -/
theorem oneLeHeight {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ height c := by
  unfold height
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valNonneg2 (c j)]
omit [NumberField F] in
/-- 改写后证明logRootDiscr非负。 -/
theorem valueNonneg_11 (K : Type) [Field K] [NumberField K] : 0 ≤ logRootDiscr K := by
  unfold logRootDiscr
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)
omit [NumberField F] in
/-- 由线性关系推出cfAux_2非负。 -/
theorem valueNonneg_47 (K : Type) [Field K] [NumberField K] : 0 ≤ cfAux_2 K := by
  unfold cfAux_2
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), valueNonneg_11 K]
/-- 由hg.trans_le推出exLogCard为正。 -/
theorem valuePos_15 (bGt : MonotoneCondCond) {g : ℕ} (hg : 0 < g) : 0 < exLogCard 0 2 g :=
  hg.trans_le (((bGt 0).2.2 (arithmeticAux 0) (bGt 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)
/-- 由Nat.ceil_pos.2推出d.evalIff至少为一。 -/
theorem oneLeLam_4 (d : NumFieldMatrixInfinitePlaceData F s r) : 1 ≤ d.evalIff :=
  Nat.ceil_pos.2 (Real.exp_pos _)
/-- 改写后证明d.logEvalIff为正。 -/
theorem valuePos_115 (d : NumFieldMatrixInfinitePlaceData F s r) (hJA : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.logEvalIff := by
  unfold NumFieldMatrixInfinitePlaceData.logEvalIff NumFieldMatrixInfinitePlaceData.evalIff
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_108 {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)
/-- 由div_le_iff₀推出乘积的上界。 -/
theorem aLeMul_3 {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)
/-- 分情形证明d.matrixAux_173的上界。 -/
theorem powBoundAux_859 {φ : Type} (d : NumFieldMatrixInfinitePlaceData F s r) (ch : ShapeOrderClsShapeData s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.logEvalIff) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : DepTauDep (Fin s ⊕ Fin r)} (hk1Aux : κ.kind ≠ 1) (hRealEqTrue : κ.real = true) (jjImpl : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.matrixAux_173 ch κ jjImpl l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [NumFieldMatrixInfinitePlaceData.matrixAux_173, matrixAux_138]
  simp only [hk1Aux, NumFieldMatrixInfinitePlaceData.factorialAux_19, hRealEqTrue, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have hscAux : (0 : ℝ) < d.evalIff := by exact_mod_cast oneLeLam_4 d
  by_cases hk : (k : ℕ) < jjImpl ∧ (k : ℕ) < s
  · refine powBoundAux_108 (A := max (d.L ⟨k, hk.2⟩) 0) ?_ hscAux ?_
    · simp only [NumFieldMatrixInfinitePlaceData.fldE, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [NumFieldMatrixInfinitePlaceData.size, hk, and_self, ↓reduceDIte]
      exact aLeMul_3 hℓ
  · refine powBoundAux_108 (A := 0) ?_ hscAux ?_
    · simp only [NumFieldMatrixInfinitePlaceData.fldE, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [NumFieldMatrixInfinitePlaceData.size, hk, ↓reduceDIte, zero_add]
      exact aLeMul_3 hℓ
omit [NumberField F] in
/-- 改写后证明mulEqFactorial等条件同时成立。 -/
theorem oneBound_112 (leadAux_8 : AbsValMatrixCond) (leadAux_7 : MatrixLeadCond) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold mulEqFactorial
  split_ifs with h
  · set τ := epsilonFinSumFinEquiv w M
    obtain ⟨Y, B, hSubmodDepMembership⟩ := leadAux_7 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => ComputableMatrixCond M τ p.1 p.2) ⟨(Y, B), hSubmodDepMembership⟩
    have hτ : ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := leadAux_8 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp
end ArithFixedDegreeCond_22
open ArithFixedDegreeCond_22
/-- 由多项式不等式推出该结论。 -/
theorem bGtHbalanced : ArithFixedDegreeCond_22 := by
  intro bGt leadAux_8 leadAux_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, hbalanced, -, hKW, -, -, hTotalDegreeLeG, -, -, hJA, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨hInlEq_17, hRealEqTrue, hSubalgebraMemArith, huw, hexpAux⟩ := hinf w
  have minimalPeriodA := (hu true).1
  obtain ⟨hshapeImpl, horder⟩ := hC.2.1 (d.infPlace w) hInlEq_17
    fun j => epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j)
  replace hshapeImpl : ch.shape (d.clsInfinitePlace ch w) = d.infPlace w := hshapeImpl
  replace horder : ch.order (d.clsInfinitePlace ch w) =
      fun j : Fin (s + 1) => epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans hTotalDegreeLeG)
  have hlev : (1 : ℝ) ≤ exLogCard 0 2 g := by exact_mod_cast valuePos_15 bGt hg
  have hIdealEqBy : 0 < d.J := by
    have h1 := oneLeHeight c
    have h2 := valueNonneg_47 F
    nlinarith
  have hℓ := valuePos_115 d hIdealEqBy (by omega) (by omega)
  have hk1Aux : (d.infPlace w).kind ≠ 1 := by rw [hSubalgebraMemArith]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixAux_155 ch (d.clsInfinitePlace ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixAux_155 ch (d.clsInfinitePlace ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumFieldMatrixInfinitePlaceData.matrixAux_155, hshapeImpl, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact oneBound_112 leadAux_8 leadAux_7
      (powBoundAux_859 d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) hk1Aux hRealEqTrue j₀)
  have hFEqMvPoly := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using huw
  · simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using (hexpAux l).1
  · simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, hSubalgebraMemArith, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (hexpAux l).2 using 2
    simp only [pow_one, zpow_add₀ minimalPeriodA, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPoly.1 _ _ | simp
  · simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPoly.1 _ _ | simp
  · simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, NumFieldMatrixInfinitePlaceData.factorialAux_19, hshapeImpl, hRealEqTrue,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast oneLeLam_4 d)
  · simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hFEqMvPoly.2 q.1 q.2
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.RelativeForm Arithmetic.RelativeForm.NumFieldMatrixCond_4 NumFieldInfinitePlaceCond_6
open Arithmetic.One (lead AbsValMatrixCond)
namespace FinitePlaceCardBoundCond
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}
/-- 分情形证明matrixAux_138至多为一。 -/
theorem oneBound_234 {w : FinitePlace F} {κ : DepTauDep (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (hValueNeZero_21 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (matrixAux_138 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := matrixEqOne_25 (Int.cast_ne_zero.2 (hValueNeZero_21 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixAux_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixAux_286,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact oneBound_27 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [matrixAux_138, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp
omit [NumberField F] in
/-- 改写后证明mulEqFactorial等条件同时成立。 -/
theorem oneBound_112 (leadAux_8 : AbsValMatrixCond) (leadAux_7 : MatrixLeadCond) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).2 i k) ≤ 1 := by
  unfold mulEqFactorial
  split_ifs with h
  · set τ := epsilonFinSumFinEquiv w M
    obtain ⟨Y, B, hSubmodDepMembership⟩ := leadAux_7 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => ComputableMatrixCond M τ p.1 p.2) ⟨(Y, B), hSubmodDepMembership⟩
    have hτ : ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := leadAux_8 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp
end FinitePlaceCardBoundCond
open FinitePlaceCardBoundCond
/-- 分情形证明该结论。 -/
theorem hshapeHorder : FinitePlaceCardBoundCond := by
  intro leadAux_8 leadAux_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨hInlEq_17, hRealEqTrue, -, huw, hexpAux, honeA⟩ := hfin w
  have minimalPeriodA := (hu false).1
  obtain ⟨hshapeImpl, horder⟩ := hC.2.1 (d.κ₁ w) hInlEq_17
    fun j => epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.κ₁ w) j)
  replace hshapeImpl : ch.shape (d.clsMatrix ch w) = d.κ₁ w := hshapeImpl
  replace horder : ch.order (d.clsMatrix ch w) =
      fun j : Fin (s + 1) => epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (matrixAux_138 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    oneBound_234 minimalPeriodA huw hInlEq_17.2.2 fun h => (honeA h).2
  have hM : ∀ (jjImpl : ℕ) l kkA, w (d.matrixAux_173 ch (d.κ₁ w) jjImpl l kkA) ≤ 1 := by
    intro jjImpl l kkA
    simp only [NumFieldMatrixInfinitePlaceData.matrixAux_173, hRealEqTrue, NumFieldMatrixInfinitePlaceData.factorialAux_19, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (kkA : ℕ) < jjImpl ∧ (kkA : ℕ) < s
    · simpa [Matrix.mul_apply, NumFieldMatrixInfinitePlaceData.fldE, hk] using (hMin.2.2.1 l ⟨kkA, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, NumFieldMatrixInfinitePlaceData.fldE, hk] using hΦ l (ch.π jjImpl kkA)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixAux_155 ch (d.clsMatrix ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixAux_155 ch (d.clsMatrix ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumFieldMatrixInfinitePlaceData.matrixAux_155, hshapeImpl, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact oneBound_112 leadAux_8 leadAux_7 (fun x y => w.add_le x y) (hM j₀)
  have hFEqMvPoly := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using huw
  · simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using (hexpAux l).1
  · simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (hexpAux l).2 using 2
    by_cases hk2Aux : (d.κ₁ w).kind = 2 <;>
      simp only [hk2Aux, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ minimalPeriodA, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPoly.1 _ _ | simp
  · simp only [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPoly.1 _ _ | simp
  · simp [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, NumFieldMatrixInfinitePlaceData.factorialAux_19, hshapeImpl, hRealEqTrue]
  · simpa [ShapeKind.evalE2, NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hFEqMvPoly.2 q.1 q.2
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)
namespace FinrankCond_3
variable {F : Type} [Field F]
/-- 改写后证明mulEqFactorial非零。 -/
theorem valueNeZero_117 (hD : MatrixLeadCond) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (mulEqFactorial M τ).2 i i ≠ 0 := by
  unfold mulEqFactorial
  split_ifs with h
  · obtain ⟨Y, B, hSubmodDepMembership⟩ := hD F ι n M τ h
    have hF : ComputableMatrixCond M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => ComputableMatrixCond M τ p.1 p.2)
      ⟨(Y, B), hSubmodDepMembership⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp
/-- 改写后证明对数恒等式。 -/
theorem logEq_116 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (hvAux : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos hvAux).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
/-- 改写后证明属于给定集合。 -/
theorem hasSumGtSum_2 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
/-- 用反证法证明对数为零。 -/
theorem logEqZero_10 [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]
/-- 由线性关系推出和式的上界。 -/
theorem addBound_270 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]
/-- 清分母后证明乘积恒等式。 -/
theorem mulEq_649 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp
end FinrankCond_3
open FinrankCond_3 in
/-- 用反证法证明FinrankCond_3。 -/
theorem neZeroFinrank : FinrankCond_3 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isInt181, -, hRkE, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, valuationWithZero_4⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := isInt181.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.matrixAux_155 ch f j).2 i i ≠ 0 := fun f i =>
    valueNeZero_117 hD _ _ i
  have hBNotMemRoots : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixAux_155 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have evalEqNatDegree : (0 : ℕ) < d.evalIff := Nat.ceil_pos.2 (Real.exp_pos _)
  have hvAux : ∀ a, d.factorialAux_19 a ≠ 0 := by
    intro a
    cases a
    · simp [NumFieldMatrixInfinitePlaceData.factorialAux_19]
    · simp [NumFieldMatrixInfinitePlaceData.factorialAux_19, evalEqNatDegree.ne']
  have diffExp : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.finrankEqLogHeight ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.polyMvP2 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixAux_155 ch f j).2 i i)) -
        ((ch.shape f).valuationEqOne_2 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.exSubalgAlgIndep j * Real.log (w (d.factorialAux_19 (ch.shape f).real))) := by
    intro w f
    have h1 := logEq_116 w hX (hBNotMemRoots f) (hu (ch.shape f).real).1 (hvAux (ch.shape f).real) d.D
      (d.T - 2 * d.polyMvP2 j - 1) ((ch.shape f).valuationEqOne_2 d.D d.W) (d.exSubalgAlgIndep j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixAux_155 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixAux_155 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have hShapeEqInfinitePlace : ∀ v, ch.shape (d.clsInfinitePlace ch v) = d.infPlace v := fun v =>
    (hC.2.1 (d.infPlace v) (hinf v).1 _).1
  have hShapeEq_3 : ∀ w, ch.shape (d.clsMatrix ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have hLogEq_143 : ∀ v : InfinitePlace F,
      Real.log (v ((d.finrankEqLogHeight ch e).β (some j) (d.clsInfinitePlace ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.polyMvP2 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.matrixAux_155 ch (d.clsInfinitePlace ch v) j).2 i i)) -
          ((d.infPlace v).valuationEqOne_2 d.D d.W * Real.log (v (d.u true)) + d.exSubalgAlgIndep j * -d.logEvalIff) := by
    intro v
    have h1 := diffExp v.1 (d.clsInfinitePlace ch v)
    have h2 : v.1 (d.factorialAux_19 true) = ((d.evalIff : ℕ) : ℝ)⁻¹ := by
      simp only [NumFieldMatrixInfinitePlaceData.factorialAux_19, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.evalIff)
    rw [hShapeEqInfinitePlace v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have hLogEq_83 : ∀ w : FinitePlace F,
      Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.polyMvP2 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i)) -
          (d.κ₁ w).valuationEqOne_2 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := diffExp w.1 (d.clsMatrix ch w)
    have h2 : w.1 (d.factorialAux_19 false) = 1 := by simp [NumFieldMatrixInfinitePlaceData.factorialAux_19]
    rw [hShapeEq_3 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have hFDvd : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.hasFiniteMulSupport hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.matrixAux_155 ch f j).2 i i)).Finite := fun f i => FinitePlace.hasFiniteMulSupport (hb f i)
  let T : Finset (FinitePlace F) := S ∪ hFDvd.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have isometryAux_8 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hFDvd.mem_toFinset.2 hw)))
  have hEqAux_35 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.matrixAux_155 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have hShape_3 : ∀ w ∉ S, (((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [DepTauDep.valuationEqOne_2, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => logEqZero_10 (hEqAux_35 _ i) hw
  have hLogEq_21 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) =
      ∑ w ∈ T, Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hwTImpl => hw ?_
    beta_reduce
    rw [hLogEq_83 w, logEqZero_10 isometryAux_8 hwTImpl, hGf w hwTImpl,
      hShape_3 w fun h => hwTImpl (hST h)]
    ring
  have hFinitePlaceBound_2 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hwTImpl => hw (hGf w hwTImpl)
  have E1Impl := hasSumGtSum_2 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.finrankEqLogHeight ch e).β (some j) (d.clsInfinitePlace ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.matrixAux_155 ch (d.clsInfinitePlace ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.infPlace v).valuationEqOne_2 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.polyMvP2 j - 1 : ℕ) : ℝ) (d.exSubalgAlgIndep j * d.logEvalIff)
    (fun v _ => by rw [hLogEq_143 v]; ring)
  have E2 := hasSumGtSum_2 T
    (fun w : FinitePlace F => Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.polyMvP2 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [hLogEq_83 w]; ring)
  have submodZMod_23 : ∑ w ∈ T, ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ hwS => by rw [hShape_3 w hwS, zero_mul]).symm
  have SpecialClosureComplexity : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ isometryAux_8, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have AdicIndexBounds : d.mvP4 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.matrixAux_155 ch (d.clsInfinitePlace ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i))) := by
    rw [NumFieldMatrixInfinitePlaceData.mvP4, hFinitePlaceBound_2]
  have GaloisRepresentations : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hR0Aux : 0 ≤ isLocalRingMaximalIdeal d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : isLocalRingMaximalIdeal d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : isLocalRingMaximalIdeal d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.infPlace d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left hRkE (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have hSphereMem := addBound_270 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have hCastNonnegEq := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (isLocalRingMaximalIdeal d S / finrank ℚ F)
    (d.mvP4 ch j / finrank ℚ F) hR0Aux hR1 (by linarith [hSphereMem])
  have hMulLeMulOfNonnegLeftEq_26 := mul_le_mul_of_nonneg_left hCastNonnegEq hd.le
  rw [mulEq_649 hd.ne'] at hMulLeMulOfNonnegLeftEq_26
  have frameAux_9 := congrArg (fun z : ℝ => (d.D : ℝ) * z) SpecialClosureComplexity
  have ext11 := congrArg (fun z : ℝ => ((d.T - 2 * d.polyMvP2 j - 1 : ℕ) : ℝ) * z) AdicIndexBounds
  simp only [mul_add, mul_zero, mul_neg] at frameAux_9 ext11
  rw [infinitePlaceMult_2, hLogEq_21, E1Impl, E2, submodZMod_23, GaloisRepresentations]
  unfold isLocalRingMaximalIdeal at hMulLeMulOfNonnegLeftEq_26
  linarith
end Arithmetic.FixedDegree
end
end
