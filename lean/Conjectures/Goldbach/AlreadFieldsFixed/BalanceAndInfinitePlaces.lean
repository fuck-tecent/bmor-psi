import Conjectures.Goldbach.AlreadFieldsFixed.CoefficientSpecialization
import Conjectures.Goldbach.AlreadFieldsFixed.SupportFiltrations

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 验证平衡条件的单调性，整理无穷位上的对数估计。 -/

/- P.M60499 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}
/-- 清分母后证明乘积的上界。 -/
private theorem aLeAdd_6 {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp
/-- 由多项式不等式推出乘积的上界。 -/
private theorem logNonneg_28 (d : NumFieldMatrixInfinitePlaceData F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.logEvalIff ∧ d.logEvalIff ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with hxdef
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hupAux : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold NumFieldMatrixInfinitePlaceData.logEvalIff NumFieldMatrixInfinitePlaceData.evalIff
  rw [← hxdef]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans hupAux)
      _ = x + 1 := Real.log_exp _
/-- 按条件分段定义该量。 -/
private def arithmeticFixedDegree_19 (d : NumFieldMatrixInfinitePlaceData F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0
/-- 用外延性验证和式的上界。 -/
private theorem sumEqRange_6 (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
/-- 改写后证明和式的上界。 -/
private theorem sumEqRange_5 (d : NumFieldMatrixInfinitePlaceData F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, arithmeticFixedDegree_19 d i := by
  rw [← sumEqRange_6 (arithmeticFixedDegree_19 d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [arithmeticFixedDegree_19, k.2]
/-- 改写后证明对数的上界。 -/
private theorem logLeSize (d : NumFieldMatrixInfinitePlaceData F s r) (hl : 0 < d.logEvalIff) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logEvalIff ∧
      (d.size j i : ℝ) * d.logEvalIff ≤ d.L ⟨i, his⟩ +
          ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold NumFieldMatrixInfinitePlaceData.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact aLeAdd_6 (add_nonneg (hL _).le hN) hl
/-- 改写后证明对数的上界。 -/
private theorem logLeSize_2 (d : NumFieldMatrixInfinitePlaceData F s r) (hl : 0 < d.logEvalIff) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logEvalIff ∧
      (d.size j i : ℝ) * d.logEvalIff ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold NumFieldMatrixInfinitePlaceData.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact aLeAdd_6 hN hl
/-- 分情形证明乘积的上界。 -/
private theorem cardLePow (d : NumFieldMatrixInfinitePlaceData F s r) (hl : 0 < d.logEvalIff) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.logEvalIff ≤
      (if i.val < j then arithmeticFixedDegree_19 d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (logLeSize d hl hL    i hij his).2
    simp only [ite_eq_left hij, arithmeticFixedDegree_19, dite_eq_left his]
    linarith
  · have := (logLeSize_2 d hl i hij).2
    simp only [ite_eq_right hij]
    linarith
/-- 用反证法证明基数的上界。 -/
private theorem univLeM_2 (d : NumFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra injRingHom
        exact absurd (h.trans (hmono (not_lt.mp injRingHom))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m
/-- 逐步推得和式的上界。 -/
private theorem addLeUniv (d : NumFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h
/-- 用反证法证明乘积的上界。 -/
private theorem mulBoundAux_183 (d : NumFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := addLeUniv d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega
/-- 分情形证明d.L的上界。 -/
private theorem mulEqZero_48 (d : NumFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := univLeM_2 d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_286 (d : NumFieldMatrixInfinitePlaceData F s r) (j : ℕ) : d.polyMvP2 (j + 1) ≤ d.polyMvP2 j := by
  conv_rhs => rw [NumFieldMatrixInfinitePlaceData.polyMvP2]
  split_ifs with h
  · rw [NumFieldMatrixInfinitePlaceData.polyMvP2, ite_eq_left (by omega)]
  · omega
/-- 由整数约束推出差恒等式。 -/
private theorem subEqAdd_5 (d : NumFieldMatrixInfinitePlaceData F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.polyMvP2 (j - 1) = d.polyMvP2 j + (2 * d.polyMvP2 j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, NumFieldMatrixInfinitePlaceData.polyMvP2, ite_eq_right (by omega)]
/-- 用归纳法证明乘积的上界。 -/
private theorem addEqFactorial_2 (d : NumFieldMatrixInfinitePlaceData F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.polyMvP2 j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.polyMvP2 (j + 0) = d.y := by rw [NumFieldMatrixInfinitePlaceData.polyMvP2, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have hdefAux : d.polyMvP2 j = d.polyMvP2 (j + 1) + (2 * d.polyMvP2 (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [NumFieldMatrixInfinitePlaceData.polyMvP2, ite_eq_right (by omega)]
    have hz : d.polyMvP2 j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.polyMvP2 (j + 1) + 6 * (d.K + 1)) := by
      rw [hdefAux]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.polyMvP2 j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.polyMvP2 (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.polyMvP2 (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring
/-- 由整数约束推出乘积的上界。 -/
private theorem addLeFactorial_4 (d : NumFieldMatrixInfinitePlaceData F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.polyMvP2 j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := addEqFactorial_2 d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.polyMvP2 j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.polyMvP2 j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr
/-- 改写后证明cfAux_2非负。 -/
private theorem valueNonneg_165 (F : Type) [Field F] [NumberField F] : 0 ≤ cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold cfAux_2
  positivity
/-- 由线性关系推出height至少为一。 -/
private theorem oneLeHeight {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ height c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height
  linarith
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_920 (hF : MonotoneCondCond) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ exLogCard 0 2 g := by
  have h := ((hF 0).2.2 (arithmeticAux 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = arithmeticAux 0 g := by simp only [arithmeticAux]; ring
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeJ {T y K J l N2 submodAux_35 n j ringHomEqMatrix G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * ringHomEqMatrix) (hN2 : 0 ≤ N2) (hN2LeSubmod : N2 ≤ submodAux_35) (hAlgNeZero : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (hn0Aux : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (hsmImpl : 3 * K * T * submodAux_35 + 3 * K * T + T * submodAux_35 ≤ 7 * P) (hsm2 : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (hGLeJ : G ≤ J) (hMulLeJ_2 : G * ringHomEqMatrix ≤ J) (hfe : 0 ≤ ringHomEqMatrix) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hsm2
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn hn0Aux (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have hCc : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by linarith only [a1, a2, a3, hj, hn]
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right hCc hc0
  have e1 : K * T * N2 ≤ K * T * submodAux_35 := mul_le_mul_of_nonneg_left hN2LeSubmod (by positivity)
  have e2 : T * N2 ≤ T * submodAux_35 := mul_le_mul_of_nonneg_left hN2LeSubmod (by linarith)
  have e3A : T * (n + 1) ^ 2 * ringHomEqMatrix ≤ P * ringHomEqMatrix := mul_le_mul_of_nonneg_right hsm2 hfe
  have e4 : 1000 * P * ringHomEqMatrix ≤ G * ringHomEqMatrix := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  linarith only [hGLeJ, hMulLeJ_2, hP0, hsmImpl, hl, e0, e1, e2, e3A, e4, hP]
/-- 由多项式不等式推出幂的上界。 -/
private theorem jLeMatrix {T y D K J R Γ SL U Q PrimrecConstCond E c n j matrixAux_25 mat19 : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hR0Aux : 0 ≤ R) (hR : R ≤ 2 * K * J) (hLLeM : 2 * K * J ≤ matrixAux_25)
    (hSLImpl : SL ≤ j * matrixAux_25) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (hAevalEqZero : PrimrecConstCond ≤ Q + U)
    (isCoprimeAlgebraMap_2 : matrixAux_25 ≤ mat19) (hbalanced : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (hJA : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + PrimrecConstCond + y * mat19 - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * mat19) := by
  have hMatrixEqLeTrans_2 : 0 ≤ matrixAux_25 := le_trans (by positivity) hLLeM
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have p3A : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have primrecGtPair : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have primrecGt : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hR0Aux
  have mulVecAddMulVecSmul : (2 * y + 1) * R ≤ (2 * y + 1) * matrixAux_25 :=
      mul_le_mul_of_nonneg_left (hR.trans hLLeM) (by linarith)
  have baseA : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * matrixAux_25) := mul_le_mul_of_nonneg_left hSLImpl (by linarith)
  have powBoundAux_23 : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * matrixAux_25 ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * mat19 :=
          mul_le_mul_of_nonneg_left isCoprimeAlgebraMap_2 (by positivity)
  have hSqrtEqMulNonneg_2 : j * matrixAux_25 ≤ K * matrixAux_25 := mul_le_mul_of_nonneg_right hj hMatrixEqLeTrans_2
  have hLowerE : (K + 1) * (2 * K * J) ≤ (K + 1) * matrixAux_25 := mul_le_mul_of_nonneg_left hLLeM (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith only [hK]) hJA
  linarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_690 {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem jLePow_2 {T y D K J R Γ SL U Q PrimrecConstCond E c n j hLNonneg A0A k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hR0Aux : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (hSLImpl : SL ≤ K * (hLNonneg + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (hAevalEqZero : PrimrecConstCond ≤ Q + U)
    (hA0Aux : hLNonneg ≤ A0A) (hL0Aux : J ≤ k * hLNonneg) (hk : 1 ≤ k) (ncardAux_5 : k * Z ≤ T)
    (hZImpl : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 *
             (K + 1) ^ 2 + 2 ≤ Z)
    (hbalanced : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (hJA : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + PrimrecConstCond + (y + 3) * A0A - T * A0A) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have hPointEq : w ≤ Z := by nlinarith only [hZImpl, hw, hK, hy0, mul_nonneg hy0 (sq_nonneg K)]
  have hZ0 : 0 ≤ Z := hw0.trans hPointEq
  have updateAux_20 : Z ≤ T := le_trans (le_mul_of_one_le_left hZ0 hk) ncardAux_5
  have hAddNonnegEq_2 : 0 ≤ hLNonneg := by nlinarith only [hJA, hL0Aux, hk]
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith only [hw, hK, hy0, hPointEq, updateAux_20])
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have p3A : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have primrecGtPair : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have primrecGt : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hR0Aux
  have mulVecAddMulVecSmul : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) :=
      mul_le_mul_of_nonneg_left hR (by linarith)
  have baseA : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (hLNonneg + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left hSLImpl (by linarith)
  have powBoundAux_23 : (T - y - 3) * hLNonneg ≤ (T - y - 3) * A0A := mul_le_mul_of_nonneg_left hA0Aux (by nlinarith only [hw, hK, hy0, hPointEq, updateAux_20])
  have hSqrtEqMulNonneg_2 : 0 ≤ (T - w - k * (Z - w)) * hLNonneg := mul_nonneg (by nlinarith only [ncardAux_5, hk, hw0]) hAddNonnegEq_2
  have hLowerE : 0 ≤ (Z - w) * (k * hLNonneg - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) hJA
  nlinarith
/-- 分情形证明该结论。 -/
theorem hbalancedHmono : ArithFixedDegreeCond_26 := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ hR0Aux hR hΓ
  obtain ⟨hk, hs, hr, hHbalanced_3, hbalanced, hTSubsetIcc, hKW, -, logAux_164, hTotalDegreeLeG, -, -, hHbalanced_2, -, -, -, -, hMin, fieldRangeAux_3,
      -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have hGenusEqG : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have hExp3 : d.T ≤ g := hTSubsetIcc.trans hTotalDegreeLeG
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have hLeTransEq_22 : 6 * (d.polyMvP2 j + 6 * (d.K + 1)) ≤ Y := by
    refine (addLeFactorial_4 d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have hRingHomEq_3 : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := logAux_164
  have hZY : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have hPowEqLeTrans_75 : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) hRingHomEq_3
  have hLogLePow_14 : 2 * d.polyMvP2 j + 1 ≤ d.T := by omega
  have hG := powBoundAux_920 hF g
  generalize exLogCard 0 2 g = sg3 at hG hHbalanced_2
  have hOneLeMul_4 : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (sg3 : ℝ) := by exact_mod_cast hG
  have hSubgroupEqCastNonneg : (0 : ℝ) ≤ sg3 := Nat.cast_nonneg _
  have hfe := valueNonneg_165 F
  have hh := oneLeHeight c
  have hGLeJ : (sg3 : ℝ) ≤ d.J := by nlinarith only [hHbalanced_2, hSubgroupEqCastNonneg, hh, hfe]
  have hMulLeJ_2 : (sg3 : ℝ) * cfAux_2 F ≤ d.J := by nlinarith only [hHbalanced_2, hSubgroupEqCastNonneg, hh]
  have hIdealEqBy : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hOneLeMul_4) hGLeJ
  have hMulEqBy_99 : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos hIdealEqBy hMulEqBy_99).le
  obtain ⟨hl1Aux, hl2Aux⟩ := logNonneg_28 d hx
  have hLogEqMulPos : 0 < d.logEvalIff := lt_of_lt_of_le (div_pos hIdealEqBy hMulEqBy_99) hl1Aux
  have hl : 10 * (d.K : ℝ) * d.T * d.logEvalIff ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left hl2Aux hMulEqBy_99.le
    rwa [mul_add, mul_div_cancel₀ _ hMulEqBy_99.ne', mul_one] at this
  have hkAux : (0 : ℝ) < k := by exact_mod_cast hk
  have hJLeLog : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := fieldRangeAux_3 a
    rw [div_lt_iff₀ hkAux] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos hIdealEqBy hkAux) (fieldRangeAux_3 a)
  set l := d.logEvalIff with starAux_9
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with sizeAux_17
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with hQEqAdd
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with hUdef
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [hQEqAdd, hUdef, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have hSize_2 := sumEqRange_5 d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then arithmeticFixedDegree_19 d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => cardLePow d hLogEqMulPos hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then arithmeticFixedDegree_19 d n else 0) + cc) :=
          sumEqRange_6 (fun n => (if n < j.val then arithmeticFixedDegree_19 d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, sizeAux_17, hSize_2, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (logLeSize_2 d hLogEqMulPos i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤
              (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have hAevalEqZero : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hLogEqMulPos.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hSizeEq_8 : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.polyMvP2 j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * cfAux_2 F) ≤ d.J := by
    have hN2LeSubmod : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have dotProductAux : d.K ≤ g + 1 := by omega
    have dualNumberModel : d.T ≤ g + 1 := by omega
    have hAddEq_187 : s + r ≤ g + 1 := by omega
    have hAddEq_139 : s + r + 1 ≤ g + 1 := by omega
    have hsmImpl : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤
        7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul dotProductAux dualNumberModel) (Nat.pow_le_pow_left hAddEq_187 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul dotProductAux dualNumberModel
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul dualNumberModel (Nat.pow_le_pow_left hAddEq_187 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      linarith only [h1, h2, h3]
    have hsm2 : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
            Nat.mul_le_mul dualNumberModel (Nat.pow_le_pow_left hAddEq_139 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine addLeJ (T := d.T) (y := d.polyMvP2 j) (K := d.K) (l := l)
        (submodAux_35 := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (sg3 : ℝ)) rfl rfl (by positivity) hN2LeSubmod hLogEqMulPos.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast hHbalanced_3) (by exact_mod_cast hLogLePow_14) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ hOneLeMul_4 hGLeJ hMulLeJ_2 hfe
    · exact_mod_cast hsmImpl
    · exact_mod_cast hsm2
  have hAddEq_30 : ((d.T - 2 * d.polyMvP2 j - 1 : ℕ) : ℝ) = d.T - 2 * d.polyMvP2 j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hLogLePow_14]; push_cast; ring
  rw [hAddEq_30]
  have hAddEqHbalanced : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast hbalanced
  have hy0 : (0 : ℝ) ≤ d.polyMvP2 j := Nat.cast_nonneg _
  have hAddEq_102 : 2 * (d.polyMvP2 j : ℝ) + 1 ≤ d.T := by exact_mod_cast hLogLePow_14
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * cfAux_2 F := by positivity
  have hSize_3 : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have hJLeK : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have hNBd4 : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases castGt_2 : j.val = d.first
  ·
    have hb : d.T * d.sizeAux_6 j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.polyMvP2 j + 3) * d.sizeAux_6 j := by
      have h1 : d.sizeAux_6 j ≤ ∑ i, d.size j i := by
        unfold NumFieldMatrixInfinitePlaceData.sizeAux_6; rw [dite_eq_left hs0]; exact hSizeEq_8 _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hpowA : (d.exSubalgAlgIndep j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.polyMvP2 j + 3) * ((d.sizeAux_6 j : ℝ) * l) - d.T * ((d.sizeAux_6 j : ℝ) * l) := by
      rw [NumFieldMatrixInfinitePlaceData.exSubalgAlgIndep, ite_eq_left castGt_2, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have hA0Aux : d.L ⟨0, hs⟩ ≤ (d.sizeAux_6 j : ℝ) * l := by
      unfold NumFieldMatrixInfinitePlaceData.sizeAux_6; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (logLeSize d hLogEqMulPos hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, hNBd4]
    have hSLImpl : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have hL0Aux := hL ⟨0, hs⟩
      have hMulNonneg_4 : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [sizeAux_17, hSize_2]
      calc ∑ n ∈ Finset.range j.val, arithmeticFixedDegree_19 d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold arithmeticFixedDegree_19; rw [dite_eq_left hns]
            rcases mulEqZero_48 d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right hJLeK (by positivity)
    have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ncardAux_5 : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast hRingHomEq_3
    have hElimEqBy : 6 * ((d.polyMvP2 j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast hLeTransEq_22
    have key := jLePow_2 hΓ hR0Aux hR hSLImpl hQ hU hAevalEqZero hA0Aux (hJLeLog _) hk1Aux ncardAux_5
      (powBoundAux_690 hy0 hSize_3 hElimEqBy) hAddEqHbalanced hy0 hE hSize_3 hB hIdealEqBy.le
    rw [← hpowA] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm castGt_2)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have hAddEq_54 : j.val - 1 < s + r := by omega
    have hSubEq_19 : j.val - 1 < s := by omega
    have hlast : d.sizeAux_7 j = d.size j ⟨j.val - 1, hAddEq_54⟩ := by
      unfold NumFieldMatrixInfinitePlaceData.sizeAux_7; rw [dite_eq_left hAddEq_54]
    have hYLeP : 6 * (d.polyMvP2 (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (addLeFactorial_4 d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have hdpImpl := subEqAdd_5 d hj1 hjs
    have hb : d.polyMvP2 (j.val - 1) * d.sizeAux_7 j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.polyMvP2 j * d.sizeAux_7 j := by
      have h1 : d.polyMvP2 (j.val - 1) ≤ d.T := by omega
      have h2 : d.sizeAux_7 j ≤ ∑ i, d.size j i := by rw [hlast]; exact hSizeEq_8 _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hpowA : (d.exSubalgAlgIndep j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.polyMvP2 j * ((d.sizeAux_7 j : ℝ) * l) - (d.polyMvP2 j +
            ((2 * d.polyMvP2 j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.sizeAux_7 j : ℝ) * l) := by
      rw [NumFieldMatrixInfinitePlaceData.exSubalgAlgIndep, ite_eq_right castGt_2, Nat.cast_sub hb, hdpImpl]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have hLLeM : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, hSubEq_19⟩ :=
      mulBoundAux_183 d hmono _ (by show d.first ≤ j.val - 1; omega)
    have isCoprimeAlgebraMap_2 : d.L ⟨j.val - 1, hSubEq_19⟩ ≤ (d.sizeAux_7 j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, hSubEq_19⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, hAddEq_54⟩ : ℝ) * l :=
        (logLeSize d hLogEqMulPos hL (j := j.val) ⟨j.val - 1, hAddEq_54⟩ (by show j.val - 1 < j.val; omega)
          hSubEq_19).1
      linarith only [h0, hNBd4]
    have hSLImpl : SL ≤ j.val * d.L ⟨j.val - 1, hSubEq_19⟩ := by
      rw [sizeAux_17, hSize_2]
      calc ∑ n ∈ Finset.range j.val, arithmeticFixedDegree_19 d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, hSubEq_19⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold arithmeticFixedDegree_19; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, hSubEq_19⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := jLeMatrix hΓ hR0Aux hR hLLeM hSLImpl hQ hU hAevalEqZero isCoprimeAlgebraMap_2 hAddEqHbalanced hy0 hAddEq_102 hE
        (Nat.cast_nonneg _) hJLeK hSize_3 hB
      hIdealEqBy.le
    rw [← hpowA] at key
    exact key
end Arithmetic.FixedDegree
end
end

/- P.M84622 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module
open Arithmetic.One (lead AbsValMatrixCond)
section MatrixDetCarrier
variable {R ι : Type} [CommRing R] {n : ℕ}
/-- 用外延性验证乘积恒等式。 -/
private lemma leadEq_6 (N : Matrix ι (Fin n) R) (D : Fin n → R) (τ : Fin n → ι)
    (i : Fin (n + 1)) :
    lead (N * Matrix.diagonal D) τ i = lead N τ i * ∏ k : Fin i, D (Fin.castLE i.is_le k) := by
  unfold lead
  rw [show (N * Matrix.diagonal D).submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) =
      N.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) *
        Matrix.diagonal fun k => D (Fin.castLE i.is_le k) by
    ext a b; simp [Matrix.mul_diagonal]]
  rw [Matrix.det_mul, Matrix.det_diagonal]
/-- 用外延性验证lead恒等式。 -/
private lemma leadEq_10 {s : ℕ} (N : Matrix ι (Fin n) R) (ν : Matrix ι (Fin s) R)
    (hsn : s ≤ n) (j : Fin (s + 1))
    (hN : ∀ l (k : Fin n) (hk : (k : ℕ) < j), N l k = ν l ⟨k, by omega⟩) (τ : Fin n → ι) :
    lead N τ ⟨j, by omega⟩ = lead ν (τ ∘ Fin.castLE hsn) j :=
  congrArg Matrix.det (Matrix.ext fun _ q => hN _ _ q.isLt)
/-- 逐点验证Fin恒等式。 -/
private lemma castLEEq_2 {s : ℕ} (hsn : s ≤ n) (τ' : Fin s → ι) (τ₀ : Fin n → ι) :
    (fun i : Fin n => if h : (i : ℕ) < s then τ' ⟨i, h⟩ else τ₀ i) ∘ Fin.castLE hsn = τ' := by
  funext k; simp [k.isLt]
/-- 用外延性验证和式恒等式。 -/
private lemma mulEqSupp2 (f : Fin n → ℝ) (j : ℕ) (h : j ≤ n) :
    ∑ i, f i = ∑ k : Fin j, f (Fin.castLE h k) + ∑ i : Fin n with j ≤ i.val, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => j ≤ i.val),
    (add_comm)]
  congr 1
  refine (Finset.sum_bij (fun k _ => Fin.castLE h k) (by simp) (fun a _ b _ hab =>
    Fin.castLE_injective h hab) ?_ (by simp)).symm
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
/-- 化简后证明乘积恒等式。 -/
private lemma equivEq_12 {L : Type} [Field L] (w : AbsoluteValue L ℝ) (u : ℤˣ) (x : L) :
    w (((u : ℤ) : L) * x) = w x := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]
/-- 用外延性验证lead恒等式。 -/
private lemma leadEqSubmatrix_2 {L : Type} [Field L] [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue L ℝ) (M : Matrix ι (Fin n) L) (τ e : Fin n ≃ ι) :
    w (lead M τ (Fin.last n)) = w (M.submatrix e id).det := by
  have h : M.submatrix τ id = (M.submatrix e id).submatrix (τ.trans e.symm) id := by
    ext a b; simp
  change w (M.submatrix τ id).det = _
  rw [h, Matrix.det_permute, equivEq_12]
/-- 用外延性验证和式的上界。 -/
private lemma logEq_100 {L : Type} [Field L] (w : AbsoluteValue L ℝ) {M : Matrix ι (Fin n) L}
    {τ : Fin n ≃ ι} {Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    (hF : ComputableMatrixCond M τ Y B) (hl : ∀ i, lead M τ i ≠ 0) (j : ℕ) (hj : j ≤ n) :
    ∑ i : Fin n with j ≤ i.val, Real.log (w (B i i)) =
      Real.log (w (lead M τ (Fin.last n))) - Real.log (w (lead M τ ⟨j, by omega⟩)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => Real.log (w (lead M τ ⟨min m n, by omega⟩)) :=
    ⟨_, rfl⟩
  have key : ∀ i : Fin n, Real.log (w (B i i)) = f (i + 1) - f i := by
    intro i
    have h1 : B i i = lead M τ i.succ / lead M τ i.castSucc := by
      rw [eq_div_iff (hl _)]; exact hF.2.2.1 i
    have e1 : (⟨min (i + 1) n, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp)
    have e2 : (⟨min i n, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp)
    simp only [hf, e1, e2, h1, map_div₀]
    exact Real.log_div (w.pos (hl _)).ne' (w.pos (hl _)).ne'
  have e3A : f n = Real.log (w (lead M τ (Fin.last n))) := by
    have h3 : (⟨min n n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (min_self n)
    rw [hf]; dsimp only; rw [h3]
  have e4 : f j = Real.log (w (lead M τ ⟨j, by omega⟩)) := by
    have h4 : (⟨min j n, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (min_eq_left hj)
    rw [hf]; dsimp only; rw [h4]
  rw [← e3A, ← e4, Finset.sum_filter]
  calc ∑ i : Fin n, (if j ≤ (i : ℕ) then Real.log (w (B i i)) else 0)
      = ∑ i : Fin n, (f (max ((i : ℕ) + 1) j) - f (max (i : ℕ) j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [key, max_eq_left (by omega), max_eq_left h]
        · rw [max_eq_right (by omega), max_eq_right (by omega), sub_self]
    _ = f (max n j) - f (max 0 j) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => f (max (m + 1) j) - f (max m j)) n]
        exact Finset.sum_range_sub (fun m => f (max m j)) n
    _ = f n - f j := by rw [max_eq_left hj, max_eq_right (Nat.zero_le _)]
end MatrixDetCarrier
section Point
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type} (d : NumFieldMatrixInfinitePlaceData F s r)
omit [NumberField F] in
/-- 改写后证明matrixAux_138恒等式。 -/
private lemma detEqKind (κ : DepTauDep (Fin s ⊕ Fin r)) (u : F) :
    (matrixAux_138 κ u).det = if κ.kind = 1 then ((κ.e κ.i₀ : F) / u)⁻¹ else 1 := by
  unfold matrixAux_138
  split_ifs
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h := Matrix.det_updateCol_sum (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) κ.i₀
      fun l => (κ.e l : F) / u
    simp only [Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.det_one] at h
    rw [h]
  · exact Matrix.det_one
/-- 改写后证明matrixAux_138非零。 -/
private lemma detNeZero_24 {κ : DepTauDep (Fin s ⊕ Fin r)} {W : ℕ} (hκ : κ.ShiftCond W) {u : F}
    (hu : u ≠ 0) : (matrixAux_138 κ u).det ≠ 0 := by
  rw [detEqKind]
  split_ifs with h1
  · exact inv_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr (hκ.2.2 h1)) hu)
  · exact one_ne_zero
/-- 由mpr推出d.evalIff为正。 -/
private lemma lamPos : 0 < d.evalIff := Nat.ceil_pos.mpr (Real.exp_pos _)
/-- 由factorialAux_19推出d.factorialAux_19非零。 -/
private lemma valueNeZero_124 (b : Bool) : d.factorialAux_19 b ≠ 0 := by
  unfold NumFieldMatrixInfinitePlaceData.factorialAux_19; split_ifs
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (lamPos d).ne')
  · exact one_ne_zero
/-- 改写后证明d.matrixAux_173恒等式。 -/
private lemma submatrixEqReal (ch : ShapeOrderClsShapeData s r φ) (κ : DepTauDep (Fin s ⊕ Fin r)) (j : ℕ) :
    ((d.matrixAux_173 ch κ j).submatrix finSumFinEquiv.symm id).det =
      (matrixAux_138 κ (d.u κ.real)).det *
        ((d.fldE (ch.π j) j).submatrix finSumFinEquiv.symm id).det *
        ∏ k, d.factorialAux_19 κ.real ^ d.size j k := by
  unfold NumFieldMatrixInfinitePlaceData.matrixAux_173
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _ finSumFinEquiv.symm.bijective,
    Matrix.submatrix_id_id, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_diagonal]
/-- 由整数约束推出乘积恒等式。 -/
private lemma fieldEqEqMul_2 (ch : ShapeOrderClsShapeData s r φ) (Φ : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F)
    (j : ℕ) (hjs : j ≤ s) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) (hk : (k : ℕ) < j) :
    (Φ * d.fldE (ch.π j) j) l k = (Φ * d.ν) l ⟨k, by omega⟩ := by
  have mul8 : (k : ℕ) < s := by omega
  simp [Matrix.mul_apply, NumFieldMatrixInfinitePlaceData.fldE, hk, mul8]
/-- 改写后证明对数恒等式。 -/
private lemma logEq_121 (ch : ShapeOrderClsShapeData s r φ) (w : AbsoluteValue F ℝ)
    (κ : DepTauDep (Fin s ⊕ Fin r)) (j : ℕ) (τ : Fin (s + r) ≃ Fin s ⊕ Fin r)
    (h1 : (matrixAux_138 κ (d.u κ.real)).det ≠ 0)
    (h2 : ((d.fldE (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    Real.log (w (lead (d.matrixAux_173 ch κ j) τ (Fin.last _))) =
      Real.log (w (matrixAux_138 κ (d.u κ.real)).det) +
        Real.log (w ((d.fldE (ch.π j) j).submatrix finSumFinEquiv.symm id).det) +
        ∑ k, (d.size j k : ℝ) * Real.log (w (d.factorialAux_19 κ.real)) := by
  have hA := (w.pos h1).ne'
  have hB := (w.pos h2).ne'
  have hC : ∀ k, w (d.factorialAux_19 κ.real ^ d.size j k) ≠ 0 :=
    fun k => (w.pos (pow_ne_zero _ (valueNeZero_124 d _))).ne'
  rw [leadEqSubmatrix_2 w _ τ finSumFinEquiv.symm, submatrixEqReal, map_mul, map_mul, map_prod,
    Real.log_mul (mul_ne_zero hA hB) (Finset.prod_ne_zero_iff.mpr fun k _ => hC k),
    Real.log_mul hA hB, Real.log_prod fun k _ => hC k]
  simp only [map_pow, Real.log_pow]
/-- 改写后证明lead等条件同时成立。 -/
private lemma leadNeArith (leadAux_8 : AbsValMatrixCond) (leadAux_7 : MatrixLeadCond) {g : ℕ}
    {ch : ShapeOrderClsShapeData s r φ} (hC : ShapeClsCond d g ch) (w : AbsoluteValue F ℝ)
    {κ : DepTauDep (Fin s ⊕ Fin r)} (hκ : κ.ShiftCond d.W) (hu : d.u κ.real ≠ 0) (j : Fin (s + 1)) :
    (∀ i, lead (d.matrixAux_173 ch κ j) (epsilonFinSumFinEquiv w (d.matrixAux_173 ch κ j)) i ≠ 0) ∧
    (∀ i l, w (Arithmetic.One.adjugateEqPerm (d.matrixAux_173 ch κ j) (epsilonFinSumFinEquiv w (d.matrixAux_173 ch κ j)) i l) ≤
      w (lead (d.matrixAux_173 ch κ j) (epsilonFinSumFinEquiv w (d.matrixAux_173 ch κ j)) i.succ)) ∧
    ComputableMatrixCond (d.matrixAux_173 ch κ j) (epsilonFinSumFinEquiv w (d.matrixAux_173 ch κ j))
      (d.matrixAux_155 ch (ch.cls κ fun j => epsilonFinSumFinEquiv w (d.matrixAux_173 ch κ j)) j).1
      (d.matrixAux_155 ch (ch.cls κ fun j => epsilonFinSumFinEquiv w (d.matrixAux_173 ch κ j)) j).2 := by
  set M := d.matrixAux_173 ch κ j with hM
  have hdetAux : lead M finSumFinEquiv.symm (Fin.last _) ≠ 0 := by
    change (M.submatrix finSumFinEquiv.symm id).det ≠ 0
    rw [hM, submatrixEqReal]
    exact mul_ne_zero (mul_ne_zero (detNeZero_24 hκ hu) (hC.2.2.1 j))
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (valueNeZero_124 d _))
  obtain ⟨τ, hτ, hInrEq_2⟩ := leadAux_8 F _ w _ M _ hdetAux
  have hspec : (∀ i, lead M (epsilonFinSumFinEquiv w M) i ≠ 0) ∧
      ∀ i l, w (Arithmetic.One.adjugateEqPerm M (epsilonFinSumFinEquiv w M) i l) ≤ w (lead M (epsilonFinSumFinEquiv w M) i.succ) :=
    Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
      (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (Arithmetic.One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ))
      ⟨τ, hτ, fun i l => (hInrEq_2 i).1 l⟩
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hordAux : ch.order (ch.cls κ fun j => epsilonFinSumFinEquiv w (d.matrixAux_173 ch κ j))
      (Fin.ofNat _ (j : ℕ)) = epsilonFinSumFinEquiv w M := by
    rw [(hC.2.1 κ hκ _).2]
    simp [hM]
  unfold NumFieldMatrixInfinitePlaceData.matrixAux_155
  rw [(hC.2.1 κ hκ _).1, hordAux, ← hM]
  unfold mulEqFactorial
  rw [ite_eq_left_of_eq_true _ _ (eq_true hspec.1)]
  obtain ⟨Y, B, hSubmodDepMembership⟩ := leadAux_7 F _ _ M _ hspec.1
  exact Classical.epsilon_spec (p := fun p : _ × _ => ComputableMatrixCond M (epsilonFinSumFinEquiv w M) p.1 p.2)
    ⟨(Y, B), hSubmodDepMembership⟩
/-- 用反证法证明属于Real.log。 -/
private lemma infinitePlaceEqZero_2 {x : F} (hx : x ≠ 0) (T : Finset (FinitePlace F))
    (hT : ∀ w ∉ T, w x = 1) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) + ∑ w ∈ T, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun w hw => by
    by_contra h'; exact hw (hT w h')] at h
  have hI : ∀ w : InfinitePlace F, w x ^ w.mult ≠ 0 := fun w => pow_ne_zero _ (w.1.pos hx).ne'
  have hF : ∀ w : FinitePlace F, w x ≠ 0 := fun w => (w.1.pos hx).ne'
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => hI w)
    (Finset.prod_ne_zero_iff.mpr fun w _ => hF w), Real.log_prod fun w _ => hI w,
    Real.log_prod fun w _ => hF w, Real.log_one] at this
  simpa [Real.log_pow] using this
end Point
/-- 用反证法证明FinrankSizeCond。 -/
theorem infinit : FinrankSizeCond := by
  classical
  intro leadAux_8 leadAux_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -, -⟩ := hP
  obtain ⟨hu, hInfinitePlaceNonneg, hκ₁, -⟩ := hK
  have hjn : (j : ℕ) ≤ s + r := by omega
  have hjs : (j : ℕ) ≤ s := by omega
  have hδ := hC.2.2.1 j
  have hI := fun w : InfinitePlace F => leadNeArith d leadAux_8 leadAux_7 hC w.1 (hInfinitePlaceNonneg w).1 (hu _).1 j
  have hF := fun w : FinitePlace F => leadNeArith d leadAux_8 leadAux_7 hC w.1 (hκ₁ w).1 (hu _).1 j
  obtain ⟨T, hST, hT⟩ : ∃ T : Finset (FinitePlace F), S ⊆ T ∧ ∀ w ∉ T,
      ∀ τ i, lead (d.fldE (ch.π j) j) τ i ≠ 0 → w (lead (d.fldE (ch.π j) j) τ i) = 1 := by
    have hX : (⋃ p : (Fin (s + r) → Fin s ⊕ Fin r) × Fin (s + r + 1),
        {w : FinitePlace F | lead (d.fldE (ch.π j) j) p.1 p.2 ≠ 0 ∧
          w (lead (d.fldE (ch.π j) j) p.1 p.2) ≠ 1}).Finite := by
      refine Set.finite_iUnion fun p => ?_
      by_cases h : lead (d.fldE (ch.π j) j) p.1 p.2 = 0
      · simp [h]
      · exact (FinitePlace.hasFiniteMulSupport h).subset fun w hw => hw.2
    refine ⟨S ∪ hX.toFinset, Finset.subset_union_left, fun w hw τ i hNeA => ?_⟩
    by_contra h
    exact hw (Finset.mem_union_right _
      (hX.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨(τ, i), hNeA, h⟩)))
  have conjAux_2 : ∀ w : FinitePlace F, d.matrixAux_173 ch (d.κ₁ w) j =
      matrixAux_138 (d.κ₁ w) (d.u false) * d.fldE (ch.π j) j := by
    intro w; simp [NumFieldMatrixInfinitePlaceData.matrixAux_173, NumFieldMatrixInfinitePlaceData.factorialAux_19, (hκ₁ w).2.1]
  have submodFrame_2 : ∀ w : FinitePlace F, w ∉ S → d.matrixAux_173 ch (d.κ₁ w) j = d.fldE (ch.π j) j := by
    intro w hw
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    rw [conjAux_2, matrixAux_138]; simp [h0]
  have hMI : ∀ w : InfinitePlace F, d.matrixAux_173 ch (d.infPlace w) j =
      (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.fldE (ch.π j) j * Matrix.diagonal fun k =>
          ((d.evalIff : F)⁻¹) ^ d.size j k := by
    intro w
    have h2 : (d.infPlace w).kind ≠ 1 := by rw [(hInfinitePlaceNonneg w).2.2.1]; decide
    simp [NumFieldMatrixInfinitePlaceData.matrixAux_173, matrixAux_138, h2, NumFieldMatrixInfinitePlaceData.factorialAux_19, (hInfinitePlaceNonneg w).2.1]
  obtain ⟨memOfValLeOne_3, hLMemI⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixAux_173 ch (d.infPlace w) j) (epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨memOfValLeOne_2, hnI⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixAux_173 ch (d.infPlace w) j) (epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  obtain ⟨lF, hOutDistinct⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixAux_173 ch (d.κ₁ w) j) (epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.κ₁ w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨hLamEqSm, hAddBound_16⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.matrixAux_173 ch (d.κ₁ w) j) (epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.κ₁ w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  have hSphereMem : d.mvP4 ch j =
      -(∑ w : InfinitePlace F, (w.mult : ℝ) * (memOfValLeOne_2 w - memOfValLeOne_3 w) + ∑ w ∈ T, (hLamEqSm w - lF w)) := by
    have hgIImpl : ∀ w : InfinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixAux_155 ch (d.clsInfinitePlace ch w) j).2 i i)) = memOfValLeOne_2 w - memOfValLeOne_3 w := by
      intro w; rw [hnI, hLMemI]; exact logEq_100 w.1 (hI w).2.2 (hI w).1 j hjn
    have constantH : ∀ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixAux_155 ch (d.clsMatrix ch w) j).2 i i)) = hLamEqSm w - lF w := by
      intro w; rw [hAddBound_16, hOutDistinct]; exact logEq_100 w.1 (hF w).2.2 (hF w).1 j hjn
    have hsupp : ∀ w ∉ T, hLamEqSm w - lF w = 0 := by
      intro w hw
      have hl := (hF w).1
      rw [submodFrame_2 w fun h => hw (hST h)] at hl
      rw [hAddBound_16, hOutDistinct]; dsimp only
      rw [submodFrame_2 w fun h => hw (hST h), hT w hw _ _ (hl _), hT w hw _ _ (hl _), Real.log_one,
        sub_self]
    unfold NumFieldMatrixInfinitePlaceData.mvP4
    simp_rw [hgIImpl, constantH]
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun w hw => ?_]
    by_contra h; exact hw (hsupp w h)
  obtain ⟨δ, hAddEq_8⟩ : ∃ x : F, x = ((d.fldE (ch.π j) j).submatrix finSumFinEquiv.symm id).det :=
    ⟨_, rfl⟩
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hInfinitePlace_3 : ∀ w : InfinitePlace F,
      memOfValLeOne_2 w = Real.log (w δ) - ∑ k, (d.size j k : ℝ) * d.logEvalIff := by
    intro w
    have h2 : (d.infPlace w).kind ≠ 1 := by rw [(hInfinitePlaceNonneg w).2.2.1]; decide
    have hs : w.1 (d.factorialAux_19 true) = (d.evalIff : ℝ)⁻¹ := by
      simp only [NumFieldMatrixInfinitePlaceData.factorialAux_19, ↓reduceIte, map_inv₀]; exact congrArg _ (w.map_natCast _)
    rw [hnI, hAddEq_8]; dsimp only
    refine (logEq_121 d ch w.1 _ _ _ (detNeZero_24 (hInfinitePlaceNonneg w).1 (hu _).1) hδ).trans ?_
    rw [detEqKind, (hInfinitePlaceNonneg w).2.1, hs]
    simp [h2, Real.log_inv, NumFieldMatrixInfinitePlaceData.logEvalIff]
    rfl
  have hFinitePlace : ∀ w : FinitePlace F, hLamEqSm w =
      (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) + Real.log (w δ) := by
    intro w
    rw [hAddBound_16, hAddEq_8]; dsimp only
    refine (logEq_121 d ch w.1 _ _ _ (detNeZero_24 (hκ₁ w).1 (hu _).1) hδ).trans ?_
    rw [detEqKind, (hκ₁ w).2.1]
    simp only [NumFieldMatrixInfinitePlaceData.factorialAux_19, Bool.false_eq_true, ite_false, map_one, Real.log_one,
      mul_zero, Finset.sum_const_zero, add_zero]
    congr 1
    split_ifs with h1
    · have he : w.1 ((d.κ₁ w).e (d.κ₁ w).i₀ : F) = 1 := ((hκ₁ w).2.2.2.2.2 h1).2
      show Real.log (w.1 _) = Real.log (w.1 _)
      rw [map_inv₀, map_div₀, he, one_div, inv_inv]
    · simp
  have hprodA := infinitePlaceEqZero_2 (hAddEq_8 ▸ hδ) T fun w hw => by
    rw [hAddEq_8]; exact hT w hw finSumFinEquiv.symm (Fin.last _) hδ
  have hradAux : ∑ w ∈ T, (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) =
      -isLocalRingMaximalIdeal d S := by
    unfold isLocalRingMaximalIdeal
    rw [neg_neg, Finset.sum_filter]
    refine (Finset.sum_subset hST fun w _ hw => ?_).symm
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    simp [h0]
  have hN : ∑ w : InfinitePlace F, (w.mult : ℝ) * memOfValLeOne_2 w + ∑ w ∈ T, hLamEqSm w =
      -(finrank ℚ F * ∑ k, (d.size j k : ℝ) * d.logEvalIff) - isLocalRingMaximalIdeal d S := by
    simp only [hInfinitePlace_3, hFinitePlace, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hradAux]
    rw [← Finset.sum_mul, hm]
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) := ⟨_, rfl⟩
  have hfin : ∀ w ∈ T, ∀ τ : Fin s → Fin s ⊕ Fin r,
      w (lead (matrixAux_138 (d.κ₁ w) (d.u false) * d.ν) τ j) ≤ Real.exp (lF w) := by
    intro w _ τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j), d.matrixAux_173 ch (d.κ₁ w) j l k =
        (matrixAux_138 (d.κ₁ w) (d.u false) * d.ν) l ⟨k, by omega⟩ := by
      intro l k hk; rw [conjAux_2]; exact fieldEqEqMul_2 d ch _ j hjs l k hk
    have hle := ((hF w).2.2.2.2.2.2.2 w.1 (hF w).2.1 1
      (Or.inr ⟨le_rfl, fun a b => map_add_le_max w a b⟩)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.κ₁ w) j) i) ⟨j, by omega⟩
    rw [leadEq_10 _ _ (Nat.le_add_right s r) j hcol, castLEEq_2, one_mul] at hle
    rw [hOutDistinct]; dsimp only
    exact hle.trans_eq (Real.exp_log (w.1.pos ((hF w).1 _))).symm
  have hinf : ∀ (w : InfinitePlace F) (τ : Fin s → Fin s ⊕ Fin r), w (lead d.ν τ j) ≤
      Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + memOfValLeOne_3 w + Q * d.logEvalIff) := by
    intro w τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j),
        ((1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.fldE (ch.π j) j) l k =
          d.ν l ⟨k, by omega⟩ := by
      intro l k hk; rw [fieldEqEqMul_2 d ch 1 j hjs l k hk, Matrix.one_mul]
    have hle := ((hI w).2.2.2.2.2.2.2 w.1 (hI w).2.1 ((2 : ℝ) ^ (s + r) ^ 2)
      (Or.inl le_rfl)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j) i) ⟨j, by omega⟩
    have hlead : lead (d.matrixAux_173 ch (d.infPlace w) j)
        (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
          epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j) i) ⟨j, by omega⟩ =
        lead d.ν τ j * ∏ k : Fin j, ((d.evalIff : F)⁻¹) ^ d.size j (Fin.castLE hjn k) := by
      rw [hMI w, leadEq_6, leadEq_10 _ _ (Nat.le_add_right s r) j hcol,
        castLEEq_2]
    have evalEqNatDegree : (0 : ℝ) < d.evalIff := Nat.cast_pos.mpr (lamPos d)
    have hP : w.1 (∏ k : Fin j, ((d.evalIff : F)⁻¹) ^ d.size j (Fin.castLE hjn k)) =
        Real.exp (-(Q * d.logEvalIff)) := by
      have hs : w.1 ((d.evalIff : F)⁻¹) = (d.evalIff : ℝ)⁻¹ := by
        rw [map_inv₀]; exact congrArg _ (w.map_natCast _)
      rw [map_prod, hQ, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_pow, hs, NumFieldMatrixInfinitePlaceData.logEvalIff, ← mul_neg, ← Real.log_inv, Real.exp_nat_mul,
        Real.exp_log (inv_pos.mpr evalEqNatDegree)]
    rw [hlead, map_mul, hP] at hle
    have hb : Real.exp (memOfValLeOne_3 w) = w.1 (lead (d.matrixAux_173 ch (d.infPlace w) j)
        (epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j)) ⟨j, by omega⟩) := by
      rw [hLMemI]; exact Real.exp_log (w.1.pos ((hI w).1 _))
    have h2 : Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2) = 2 ^ (s + r) ^ 2 := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [Real.exp_add, Real.exp_add, h2, hb]
    calc w (lead d.ν τ j)
        = w.1 (lead d.ν τ j) * Real.exp (-(Q * d.logEvalIff)) * Real.exp (Q * d.logEvalIff) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have matrixCond_94 := hMin.2.2.2.2 j T lF _ hfin hinf
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at matrixCond_94
  have hexpAux : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + memOfValLeOne_3 w + Q * d.logEvalIff) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * memOfValLeOne_3 w +
        finrank ℚ F * ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + Q * d.logEvalIff) := by
    rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsplit := mulEqSupp2 (fun k => (d.size j k : ℝ) * d.logEvalIff) j hjn
  have hQs : ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) * d.logEvalIff = Q * d.logEvalIff := by
    rw [hQ, Finset.sum_mul]
  rw [hQs] at hsplit
  rw [hSphereMem]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hexpAux] at matrixCond_94
  rw [hsplit] at hN
  linarith
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module
open AbcStatement (ht)
namespace NumFieldInfinitePlaceCond_9
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出属于Real.log。 -/
theorem infinitePlaceLeFinrank (S : Finset (FinitePlace F)) {y : F} (hy : y ≠ 0) :
    ∑ w ∈ S, |Real.log (w y)| ≤ 2 * Height.logHeight₁ y := by
  have key : ∀ z : F, z ≠ 0 → ∑ w ∈ S, Real.posLog (w z) ≤ Height.logHeight₁ z := by
    intro z hz
    classical
    have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w z)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hz).subset ?_
      intro w hw
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      intro h1
      exact hw (by rw [h1]; simp)
    have h1 : ∑ w ∈ S, Real.posLog (w z) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w z) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset) (by
        intro w hw; simpa using Or.inr hw)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Real.posLog_nonneg)
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    linarith
  have e : ∑ w ∈ S, |Real.log (w y)| =
      ∑ w ∈ S, Real.posLog (w y) + ∑ w ∈ S, Real.posLog (w y⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀]
  rw [e, two_mul]
  have := key y hy
  have := key y⁻¹ (inv_ne_zero hy)
  rw [Height.logHeight₁_inv] at this
  linarith
/-- 由线性关系推出对数的上界。 -/
theorem logBound_270 (w : FinitePlace F) {y u : F} (hy : y ≠ 0) (hu : u ≠ 0) {e : ℤ}
    (he : e ≠ 0) (h₁ : w (y * u ^ (-e)) ≤ 1) (h₂ : w (u ^ e / y) ≤ 1) :
    -Real.log (w u) ≤ |Real.log (w y)| := by
  have hy' : 0 < w y := w.pos_iff.mpr hy
  have hu' : 0 < w u := w.pos_iff.mpr hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have l₁ := Real.log_le_log (by positivity) h₁
  have l₂ := Real.log_le_log (by positivity) h₂
  rw [Real.log_one, Real.log_mul hy'.ne' (zpow_pos hu' _).ne', Real.log_zpow] at l₁
  rw [Real.log_one, Real.log_div (zpow_pos hu' _).ne' hy'.ne', Real.log_zpow] at l₂
  have diffExp : Real.log (w y) = e * Real.log (w u) := by push_cast at l₁; linarith
  have hE : (1 : ℝ) ≤ |(e : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he
  rw [diffExp, abs_mul]
  calc -Real.log (w u) ≤ |Real.log (w u)| := neg_le_abs _
    _ = 1 * |Real.log (w u)| := (one_mul _).symm
    _ ≤ |(e : ℝ)| * |Real.log (w u)| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)
end NumFieldInfinitePlaceCond_9
open NumFieldInfinitePlaceCond_9 in
/-- 清分母后证明该结论。 -/
theorem infinitePlaceFilter : NumFieldInfinitePlaceCond_9 := by
  intro F ι _ _ _ _ K D W x J u infPlace κ₁ S hx hK
  obtain ⟨hu, -, h1, -⟩ := hK
  have hloc : ∀ w ∈ S.filter (fun w => (κ₁ w).kind = 1),
      -Real.log (w (u false)) ≤ ∑ l, |Real.log (w (x l))| := by
    intro w hw
    have hk := (Finset.mem_filter.mp hw).2
    obtain ⟨⟨-, -, hValueNeZero_21⟩, -, -, -, hb, -⟩ := h1 w
    obtain ⟨b₁, b₂⟩ := hb (κ₁ w).i₀
    calc -Real.log (w (u false)) ≤ |Real.log (w (x (κ₁ w).i₀))| :=
          logBound_270 w (hx _) (hu false).1 (hValueNeZero_21 hk) b₁ (by simpa [hk] using b₂)
      _ ≤ ∑ l, |Real.log (w (x l))| :=
          Finset.single_le_sum (f := fun l => |Real.log (w (x l))|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false)))
      = ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (u false)) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ w ∈ S with (κ₁ w).kind = 1, ∑ l, |Real.log (w (x l))| := Finset.sum_le_sum hloc
    _ ≤ ∑ w ∈ S, ∑ l, |Real.log (w (x l))| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ l, ∑ w ∈ S, |Real.log (w (x l))| := Finset.sum_comm
    _ ≤ ∑ l, 2 * Height.logHeight₁ (x l) :=
        Finset.sum_le_sum fun l _ => infinitePlaceLeFinrank S (hx l)
    _ = 2 * finrank ℚ F * ∑ l, ht (x l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [AbcStatement.ht]
        field_simp
end Arithmetic.FixedDegree
end
end

/- P.M46998 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)
/-- 由div_nonneg推出ht非负。 -/
private theorem valueNonneg_18 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 借助单调性证明商的上界。 -/
private theorem addBound_250 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x / y) ≤ ht x + ht y := by
  unfold AbcStatement.ht
  rw [← add_div, div_eq_mul_inv x y]
  gcongr
  calc Height.logHeight₁ (x * y⁻¹) ≤ Height.logHeight₁ x + Height.logHeight₁ y⁻¹ :=
        Height.logHeight₁_mul_le _ _
    _ = Height.logHeight₁ x + Height.logHeight₁ y := by rw [Height.logHeight₁_inv]
/-- 由线性关系推出cfAux_2至少为一。 -/
private theorem oneBound_11 (F : Type) [Field F] [NumberField F] : 1 ≤ cfAux_2 F := by
  unfold cfAux_2 logRootDiscr
  have h1 : 0 ≤ Real.log (finrank ℚ F) :=
    Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have h2 : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  linarith
/-- 由整数约束推出所需的N存在。 -/
private theorem sizeBound_13 (hF : MonotoneCondCond) (g : ℕ) : ∃ N : ℕ, g ≤ N ∧
    exLogCard 0 1 ((g + 1) ^ 3) ≤ N ∧ ∀ x, x ≤ (N + 2) ^ 14 → x ≤ exLogCard 0 2 g := by
  obtain ⟨hcastAux, -, hframesAux⟩ := hF 0
  obtain ⟨hmono, hpowA, -, -⟩ := hframesAux (arithmeticAux 0) hcastAux
  have h1 : (g + 1) ^ 3 ≤ (arithmeticAux 0)^[0 + 1] g :=
    hpowA 0 g (g + 1) 3 (by simp only [Function.iterate_zero, id_eq]; omega) (by norm_num)
  refine ⟨(arithmeticAux 0)^[10] g, hmono 0 10 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc exLogCard 0 1 ((g + 1) ^ 3) = (arithmeticAux 0)^[9] ((g + 1) ^ 3) := rfl
      _ ≤ (arithmeticAux 0)^[9] ((arithmeticAux 0)^[1] g) := hmono 9 9 _ _ le_rfl h1
      _ = (arithmeticAux 0)^[10] g := (Function.iterate_add_apply _ 9 1 g).symm
  · intro x hx
    have h2 := hpowA 10 g ((arithmeticAux 0)^[10] g + 2) 14 (by omega) (by norm_num)
    calc x ≤ _ := hx
      _ ≤ (arithmeticAux 0)^[11] g := h2
      _ ≤ (arithmeticAux 0)^[81] g := hmono 11 81 g g (by norm_num) le_rfl
      _ = exLogCard 0 2 g := rfl
/-- 由多项式不等式推出幂的上界。 -/
private theorem factorialBound_10 (N : ℕ) :
    (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) ≤
      (N + 2) ^ 14 := by
  have hm : 2 ≤ N + 2 := by omega
  calc (N * N + 1 + N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)
      ≤ ((N + 2) * (N + 2)) * ((2 * ((N + 2) * (N + 2) * (N + 2) * (N + 2))) * 10 *
          (N + 2) * (N + 2)) := by
        gcongr ?_ * ((?_ * 10) * ?_ * ?_)
        · nlinarith
        · have ha : N * N * (N + 1) * (N + 1) ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            gcongr <;> omega
          have hb : 2 + N ^ 2 ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by
            have : 2 + N ^ 2 ≤ (N + 2) * (N + 2) := by nlinarith
            calc 2 + N ^ 2 ≤ (N + 2) * (N + 2) * 1 * 1 := by simpa using this
              _ ≤ _ := by gcongr <;> omega
          omega
        · omega
        · omega
    _ = 20 * (N + 2) ^ 8 := by ring
    _ ≤ 64 * (N + 2) ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (N + 2) ^ 6 * (N + 2) ^ 8 := by
        apply Nat.mul_le_mul_right
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left hm 6
    _ = (N + 2) ^ 14 := by ring
section Data
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumFieldMatrixInfinitePlaceData F s r)
/-- 改写后证明d.polyMvP2恒等式。 -/
private theorem arithmeticFixedDegreeEq : d.polyMvP2 s = d.y := by
  rw [NumFieldMatrixInfinitePlaceData.polyMvP2]
  simp
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_388 {j : ℕ} (hj : j < s) :
    d.polyMvP2 j + 12 * (d.K + 1) ≤ 2 * (j + 3) * (d.polyMvP2 (j + 1) + 12 * (d.K + 1)) := by
  have hn : ¬ s ≤ j := by omega
  conv_lhs => rw [NumFieldMatrixInfinitePlaceData.polyMvP2]
  simp only [hn, ↓reduceIte]
  nlinarith [Nat.zero_le (j * d.K), Nat.zero_le (d.polyMvP2 (j + 1))]
/-- 用归纳法证明乘积的上界。 -/
private theorem jLeFactorial (n : ℕ) : ∀ j, s - j = n → j ≤ s →
    (j + 2).factorial * (d.polyMvP2 j + 12 * (d.K + 1)) ≤
      2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
  induction n with
  | zero =>
    intro j hn hj
    obtain rfl : j = s := by omega
    rw [arithmeticFixedDegreeEq]
    simp
  | succ n ih =>
    intro j hn hj
    have hjs : j < s := by omega
    have h := ih (j + 1) (by omega) (by omega)
    calc (j + 2).factorial * (d.polyMvP2 j + 12 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.polyMvP2 (j + 1) + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ (addBound_388 d hjs)
      _ = 2 * ((j + 1 + 2).factorial * (d.polyMvP2 (j + 1) + 12 * (d.K + 1))) := by
          rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ (j + 2)]
          ring
      _ ≤ 2 * (2 ^ n * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ h
      _ = 2 ^ (n + 1) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by ring
/-- 逐步推得d.polyMvP2的上界。 -/
private theorem distLeMul8 {k : ℕ} (hk : 0 < k)
    (hT : 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T)
    (j : ℕ) : d.polyMvP2 j ≤ d.T := by
  have key : d.polyMvP2 j ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
    rcases le_or_gt s j with h | h
    · rw [NumFieldMatrixInfinitePlaceData.polyMvP2]
      simp only [h, ↓reduceIte]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by positivity))
    · have h1 := jLeFactorial d (s - j) j rfl h.le
      calc d.polyMvP2 j ≤ (j + 2).factorial * (d.polyMvP2 j + 12 * (d.K + 1)) :=
            le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
        _ ≤ 2 ^ (s - j) * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := h1
        _ ≤ 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
  calc d.polyMvP2 j ≤ _ := key
    _ ≤ 20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) :=
        Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d.T := hT
/-- 逐步推得乘积的上界。 -/
private theorem mulBoundAux_143 : d.J / (10 * d.K * d.T) ≤ d.logEvalIff := by
  unfold NumFieldMatrixInfinitePlaceData.logEvalIff NumFieldMatrixInfinitePlaceData.evalIff
  calc d.J / (10 * d.K * d.T) = Real.log (Real.exp (d.J / (10 * d.K * d.T))) :=
        (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
/-- 清分母后证明商的上界。 -/
private theorem mulBoundAux_163 {x : ℝ} {C : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (hJA : 0 < d.J)
    (hx : x ≤ C * d.J) : ⌈x / d.logEvalIff⌉₊ ≤ C * 10 * d.K * d.T := by
  have hK' : (0 : ℝ) < d.K := by exact_mod_cast hK
  have hT' : (0 : ℝ) < d.T := by exact_mod_cast hT
  have hq : 0 < d.J / (10 * d.K * d.T) := by positivity
  have hs := mulBoundAux_143 d
  have hpos : 0 < d.logEvalIff := lt_of_lt_of_le hq hs
  rw [Nat.ceil_le, div_le_iff₀ hpos]
  push_cast
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc x ≤ C * d.J := hx
    _ = C * 10 * d.K * d.T * (d.J / (10 * d.K * d.T)) := by field_simp
    _ ≤ C * 10 * d.K * d.T * d.logEvalIff := by gcongr
/-- 由线性关系推出d.size的上界。 -/
private theorem matrixCardLePow {B : ℕ} (hK : 0 < d.K) (hT : 0 < d.T) (hJA : 1 ≤ d.J)
    (hsr : s + r ≤ d.K) (hL : ∀ a, d.L a ≤ B * d.J) (j : ℕ) (k : Fin (s + r)) :
    d.size j k ≤ (B + d.K ^ 2) * 10 * d.K * d.T := by
  have hJ0Aux : (0 : ℝ) < d.J := by linarith
  have hB : (0 : ℝ) ≤ B * d.J := by positivity
  have diffExp : (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.K : ℝ) ^ 2 * d.J := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (((s + r) ^ 2 : ℕ) : ℝ) ≤ (d.K : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hsr 2
    have h0 : (0 : ℝ) ≤ ((s + r) ^ 2 : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (d.K : ℝ) ^ 2 := by positivity
    calc (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ (d.K : ℝ) ^ 2 * 1 := by linarith
      _ ≤ (d.K : ℝ) ^ 2 * d.J := by gcongr
  unfold NumFieldMatrixInfinitePlaceData.size
  split_ifs with h
  · apply mulBoundAux_163 d hK hT hJ0Aux
    have hm : max (d.L ⟨k, h.2⟩) 0 ≤ B * d.J := max_le (hL _) hB
    push_cast at diffExp ⊢
    linarith
  · apply mulBoundAux_163 d hK hT hJ0Aux
    push_cast at diffExp ⊢
    linarith
/-- 由整数约束推出d.exSubalgAlgIndep的上界。 -/
private theorem addBound_105 {Z : ℕ} (hZImpl : ∀ j k, d.size j k ≤ Z) (hy : ∀ j, d.polyMvP2 j ≤ d.T)
    (j : ℕ) : d.exSubalgAlgIndep j ≤ d.T * ((s + r) * Z) + Z + (d.T + 3) * Z := by
  have hsum : ∑ i, d.size j i ≤ (s + r) * Z := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (d.size j) Z (fun i _ => hZImpl j i)
  have hsup : Finset.univ.sup (d.size j) ≤ Z := Finset.sup_le fun i _ => hZImpl j i
  have hOneBd24 : d.sizeAux_6 j ≤ Z := by
    unfold NumFieldMatrixInfinitePlaceData.sizeAux_6
    split_ifs
    · exact hZImpl _ _
    · exact Nat.zero_le _
  have hlast : d.sizeAux_7 j ≤ Z := by
    unfold NumFieldMatrixInfinitePlaceData.sizeAux_7
    split_ifs
    · exact hZImpl _ _
    · exact Nat.zero_le _
  have h1 : d.T * ∑ i, d.size j i ≤ d.T * ((s + r) * Z) := Nat.mul_le_mul_left _ hsum
  have hyjImpl := hy j
  unfold NumFieldMatrixInfinitePlaceData.exSubalgAlgIndep
  split_ifs
  · have : (d.polyMvP2 j + 3) * d.sizeAux_6 j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hOneBd24
    omega
  · have : d.polyMvP2 j * d.sizeAux_7 j ≤ (d.T + 3) * Z :=
      Nat.mul_le_mul (by omega) hlast
    omega
end Data
/-- 由多项式不等式推出d.L的上界。 -/
private theorem powBoundAux_610 {F : Type} [Field F] [NumberField F] {s r g : ℕ} (d : NumFieldMatrixInfinitePlaceData F s r)
    {γ : Type} [Fintype γ] (c : γ → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    {G : ℕ → ℕ} (diteEqLeftOfEqTrue : NumFieldQuotOfSizeCond G)
    (hQ : ∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c d.x) (V a l))
    (hx : ∑ l, ht (d.x l) ≤ d.K * d.J) (hsr : s + r ≤ d.K)
    (hJA : height c + cfAux_2 F ≤ d.J)
    (hLe : ∀ a, d.L a ≤ ∑ l, ∑ b, ht (matrixAux_153 d.x V l b) + 2 * cfAux_2 F) (a : Fin s) :
    d.L a ≤ ((d.K * d.K * (G ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 : ℕ) : ℝ) * d.J := by
  set M : ℕ := G ((g + 1) ^ 3) with hMdefA
  have hfe := oneBound_11 F
  have hc0 : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => valueNonneg_18 _
  have hx0 : ∀ l, 0 ≤ ht (d.x l) := fun l => valueNonneg_18 _
  have hxl : ∀ l, ht (d.x l) ≤ d.K * d.J := fun l =>
    (Finset.single_le_sum (fun l _ => hx0 l) (Finset.mem_univ l)).trans hx
  have hJcAux : ∑ q, ht (c q) + 1 + cfAux_2 F ≤ d.J := by
    unfold height at hJA; linarith
  have hJ1 : 1 ≤ d.J := by linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ d.K := Nat.cast_nonneg _
  have htermA : ∀ l b, ht (matrixAux_153 d.x V l b) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by
    intro l b
    have h1 := diteEqLeftOfEqTrue ((g + 1) ^ 3) F _ (Sum.elim c d.x) (V b l) (hQ b l)
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 := addBound_250 (V b l) (d.x l)
    have h3 : ht (V b l) ≤ M * (d.J + d.K * d.J) := by
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    show ht (V b l / d.x l) ≤ _
    have h4 := hxl l
    push_cast
    nlinarith
  have hsum : ∑ l, ∑ b, ht (matrixAux_153 d.x V l b) ≤
      (((s + r) * s : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) := by
    calc ∑ l, ∑ b, ht (matrixAux_153 d.x V l b)
        ≤ ∑ _l : Fin s ⊕ Fin r, ∑ _b : Fin s, (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun b _ => htermA l b
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hss : (((s + r) * s : ℕ) : ℝ) ≤ ((d.K * d.K : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hsr (by omega)
  have hP0 : (0 : ℝ) ≤ (((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J := by positivity
  have h5 := mul_le_mul_of_nonneg_right hss hP0
  have h6Aux : cfAux_2 F ≤ d.J := by linarith
  calc d.L a ≤ _ := hLe a
    _ ≤ ((d.K * d.K : ℕ) : ℝ) * ((((M + 1) * (d.K + 1) : ℕ) : ℝ) * d.J) + 2 * d.J := by
        linarith
    _ = _ := by push_cast; ring
/-- 由线性关系推出CardBoundCond。 -/
theorem hbalancedHmono_2 : CardBoundCond := by
  intro hF diteEqLeftOfEqTrue F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC
  obtain ⟨hk, hs, hr, hsr, hbalanced, hTSubsetIcc, hKW, hθ, logAux_164, hTotalDegreeLeG, -, -, hJA, hx, -, hQ, -, hMin, -, -⟩ :=
    hP
  obtain ⟨-, hmono, -, hLe, -⟩ := hMin
  obtain ⟨hDiteEqLeftOfEqTrue, -, -, -⟩ := hC
  have hK : 0 < d.K := by omega
  have hT : 0 < d.T := by omega
  obtain ⟨N, hCoeffLeN, hMN, hN⟩ := sizeBound_13 hF g
  have hlev : (1 : ℝ) ≤ exLogCard 0 2 g := by
    have : 1 ≤ exLogCard 0 2 g := hN 1 (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hfe := oneBound_11 F
  have hc1 : 1 ≤ height c := by
    unfold height
    have : 0 ≤ ∑ q, ht (c q) := Finset.sum_nonneg fun q _ => valueNonneg_18 _
    linarith
  have hJ' : height c + cfAux_2 F ≤ d.J :=
    le_trans (le_mul_of_one_le_left (by linarith) hlev) hJA
  have hL := powBoundAux_610 d c V diteEqLeftOfEqTrue hQ hx hsr hJ' hLe
  have hZImpl := matrixCardLePow d hK hT (by linarith) hsr hL
  have hy := distLeMul8 d hk logAux_164
  have hKInclusion : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow hK.ne' _
  have hKN : d.K ≤ N := by omega
  have hadmAux : d.T ≤ N := by omega
  have hZN : (d.K * d.K * (exLogCard 0 1 ((g + 1) ^ 3) + 1) * (d.K + 1) + 2 + d.K ^ 2) * 10 * d.K *
      d.T ≤ (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N := by
    gcongr
  have aevalEqEvalEval := factorialBound_10 N
  have hLeMaxLeftEq_10 : 1 ≤ d.first := le_max_left _ _
  have hByEq_184 : d.first ≤ s := by
    refine max_le hs ?_
    calc _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := by simp
  have evalEqNatDegree : 0 ≤ d.logEvalIff := by
    have := mulBoundAux_143 d
    have : 0 ≤ d.J / (10 * d.K * d.T) := by
      apply div_nonneg (by linarith)
      positivity
    linarith
  simp only [ShapeKind.NumHt, NumFieldMatrixInfinitePlaceData.cardBd3]
  refine ⟨hLeMaxLeftEq_10, hByEq_184, by rw [arithmeticFixedDegreeEq]; exact hθ, hDiteEqLeftOfEqTrue, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hN _ ?_, fun i => hN _ ?_⟩
    · refine le_trans (addBound_105 d hZImpl hy j) (le_trans ?_ aevalEqEvalEval)
      calc d.T * ((s + r) * _) + _ + (d.T + 3) * _
          ≤ N * (N * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N)) +
            (N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N +
            (N + 3) * ((N * N * (N + 1) * (N + 1) + 2 + N ^ 2) * 10 * N * N) := by
            gcongr
            omega
        _ = _ := by ring
    · refine le_trans (hZImpl j i) (le_trans hZN (le_trans ?_ aevalEqEvalEval))
      exact Nat.le_mul_of_pos_left _ (by omega)
  · intro i hi1 hi2Aux
    have hNeA : (i : ℕ) + 1 ≠ d.first := by omega
    have hlast : d.sizeAux_7 (i + 1) = d.size (i + 1) i := by
      unfold NumFieldMatrixInfinitePlaceData.sizeAux_7
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1
    unfold NumFieldMatrixInfinitePlaceData.exSubalgAlgIndep
    rw [ite_eq_right_of_eq_false _ _ (eq_false hNeA), hlast, Nat.add_sub_cancel]
    exact le_tsub_add
  · refine ⟨d.sizeAux_6 d.first, ?_, ?_⟩
    · intro i hi
      have h0 : 0 < s + r := by omega
      unfold NumFieldMatrixInfinitePlaceData.sizeAux_6
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      unfold NumFieldMatrixInfinitePlaceData.size
      have ha : ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < d.first ∧ ((⟨0, h0⟩ : Fin (s + r)) : ℕ) < s :=
        ⟨hLeMaxLeftEq_10, hs⟩
      have hb : (i : ℕ) < d.first ∧ (i : ℕ) < s := ⟨hi, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ evalEqNatDegree
      gcongr
      exact hmono (Fin.mk_le_mk.2 (Nat.zero_le _))
    · unfold NumFieldMatrixInfinitePlaceData.exSubalgAlgIndep
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact le_tsub_add
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.RelativeForm
namespace CardBoundCond_4
variable {F : Type} [Field F]
/-- 用外延性验证Matrix恒等式。 -/
theorem matrixEq_735 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F) :
    ((1 : Matrix ι ι F).updateCol i₀ c).det = c i₀ := by
  have h : c = fun k => ∑ i, c i • (1 : Matrix ι ι F) k i := by
    ext k; simp [Matrix.one_apply]
  conv_lhs => rw [h]
  rw [Matrix.det_updateCol_sum, Matrix.det_one]
  simp
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqAdd_19 {ι κ : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (c : ι → F)
    (M : Matrix ι κ F) (l : ι) (k : κ) :
    ((1 : Matrix ι ι F).updateCol i₀ c * M) l k = c l * M i₀ k + if l = i₀ then 0 else M l k := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [Matrix.updateCol_self]
  congr 1
  rw [Finset.sum_congr rfl fun m hm => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hm)]]
  simp [Matrix.one_apply]
/-- 清分母后证明乘积恒等式。 -/
theorem mulEqSum_10 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (i₀ : ι) (a : ι → F)
    (u : F) (hu : u ≠ 0) (ha : a i₀ ≠ 0) (N : Matrix ι κ F) (Y : Matrix ι κ F)
    (B : Matrix κ κ F)
    (h : ((1 : Matrix ι ι F).updateCol i₀ fun l => a l / u)⁻¹ * N = Y * B) (l : ι) (k : κ) :
    u * N l k = ∑ i, (u * (if l = i₀ then 0 else Y l i) + a l * Y i₀ i) * B i k := by
  set A := (1 : Matrix ι ι F).updateCol i₀ fun l => a l / u with hA
  have hdetAux : IsUnit A.det := by
    rw [hA, matrixEq_735]
    exact (div_ne_zero ha hu).isUnit
  have hN : N = A * (Y * B) := by
    rw [← h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetAux, Matrix.one_mul]
  rw [hN, hA, matrixEqAdd_19]
  simp only [Matrix.mul_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  split_ifs
  · simp
    field_simp
  · field_simp
    ring
/-- 由mulEqFactorial推出乘积恒等式。 -/
theorem valueEqZero_804 (hD : MatrixLeadCond) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) :
    M = (mulEqFactorial M τ).1 * (mulEqFactorial M τ).2 ∧ ∀ i k, k < i → (mulEqFactorial M τ).2 i k = 0 := by
  unfold mulEqFactorial
  split_ifs with h
  · have hex : ∃ p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F, ComputableMatrixCond M τ p.1 p.2 := by
      obtain ⟨Y, B, hSubmodDepMembership⟩ := hD F ι n M τ h
      exact ⟨(Y, B), hSubmodDepMembership⟩
    have := Classical.epsilon_spec hex
    exact ⟨this.1, this.2.1⟩
  · exact ⟨(Matrix.mul_one M).symm, fun i k hik => Matrix.one_apply_ne hik.ne'⟩
end CardBoundCond_4
open CardBoundCond_4 in
/-- 分情形证明CardBoundCond_4。 -/
theorem neZeroUnfold : CardBoundCond_4 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  have hx : ∀ l, d.x l ≠ 0 := hP.2.2.2.2.2.2.2.2.2.2.2.1.ne_zero
  have hu : ∀ a, d.u a ≠ 0 := fun a => (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 a).1
  have hvAux : ∀ b, d.factorialAux_19 b ≠ 0 := by
    intro b
    unfold NumFieldMatrixInfinitePlaceData.factorialAux_19
    split_ifs
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne')
    · exact one_ne_zero
  refine ⟨by simp [NumFieldMatrixInfinitePlaceData.finrankEqLogHeight, NumFieldMatrixInfinitePlaceData.factorialAux_19], fun f => ?_⟩
  dsimp only [NumFieldMatrixInfinitePlaceData.cardBd3, NumFieldMatrixInfinitePlaceData.finrankEqLogHeight]
  refine ⟨fun l => ⟨?_, ?_⟩, rfl, fun j => ⟨?_, ?_, fun l k' => ?_, ?_⟩⟩
  · have hz : d.u (ch.shape f).real ^ (-((ch.shape f).e l)) =
        d.u (ch.shape f).real ^ (-((ch.shape f).e l)).toNat /
          d.u (ch.shape f).real ^ ((ch.shape f).e l).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hu _)]
      congr 1
      omega
    rw [hz]
    have := pow_ne_zero ((ch.shape f).e l).toNat (hu (ch.shape f).real)
    field_simp
  · exact div_mul_cancel₀ _ (mul_ne_zero (hx l) (zpow_ne_zero _ (hu _)))
  · intro h i
    simp [h]
  · intro q hq
    exact (valueEqZero_804 hD _ _).2 _ _ hq
  · have hfr : (d.cardBd3 ch).fldE (d.finrankEqLogHeight ch e) j l k' = d.fldE (ch.π j) j l k' := rfl
    change _ * _ * (d.cardBd3 ch).fldE (d.finrankEqLogHeight ch e) j l k' = _
    rw [hfr]
    have hM : d.matrixAux_173 ch (ch.shape f) j =
        (d.matrixAux_155 ch f j).1 * (d.matrixAux_155 ch f j).2 :=
      (valueEqZero_804 hD _ _).1
    unfold NumFieldMatrixInfinitePlaceData.matrixAux_173 at hM
    rw [Matrix.mul_assoc] at hM
    by_cases hk : (ch.shape f).kind = 1
    · simp only [matrixAux_138, hk, ↓reduceIte] at hM
      have mulLeAdd := mulEqSum_10 (ch.shape f).i₀ (fun l => ((ch.shape f).e l : F)) _ (hu _)
        (by exact_mod_cast (hC.1 f).2.2 hk) _ _ _ hM l k'
      rw [Matrix.mul_diagonal] at mulLeAdd
      simp only [hk, true_and, ↓reduceIte]
      linear_combination mulLeAdd
    · simp only [matrixAux_138, hk, ↓reduceIte, Matrix.one_mul] at hM
      have h3 := congrFun (congrFun hM l) k'
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h3
      simp only [hk, false_and, ↓reduceIte, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum, ← h3]
      ring
  · rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hvAux _)))
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField
/-- 改写后证明mulEqFactorial非零。 -/
private lemma valueNeZero_117 (hD : MatrixLeadCond) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (mulEqFactorial M τ).2 i i ≠ 0 := by
  unfold mulEqFactorial
  split_ifs with h
  · obtain ⟨Y, B, hSubmodDepMembership⟩ := hD F ι n M τ h
    have hs : ComputableMatrixCond M τ (Classical.epsilon fun p :
        Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        ComputableMatrixCond M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => ComputableMatrixCond M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        ComputableMatrixCond M τ p.1 p.2) ⟨(Y, B), hSubmodDepMembership⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp
/-- 化简后证明d.factorialAux_19非零。 -/
private lemma matrixValueNeZero {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumFieldMatrixInfinitePlaceData F s r)
    (b : Bool) : d.factorialAux_19 b ≠ 0 := by
  have evalEqNatDegree : d.evalIff ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [NumFieldMatrixInfinitePlaceData.factorialAux_19, evalEqNatDegree]
/-- 由hD推出CardBoundCond_3。 -/
theorem neZeroAux_8 : CardBoundCond_3 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isInt181, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => isInt181.ne_zero l, fun a => ⟨(hK.1 a).1, matrixValueNeZero d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact valueNeZero_117 hD _ _ i
end Arithmetic.FixedDegree
end
end

/- P.M79487 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
namespace Arithmetic.FixedDegree.KindCardBoolTheory
open Fintype (card)
/-- 由Fin构造EquivPermCarrier。 -/
abbrev EquivPermCarrier (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))
/-- 按条件分段定义stageMultiplicity。 -/
def EquivPermCarrier.stageMultiplicity {s r W : ℕ} (c : EquivPermCarrier s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W
/-- 按条件分段定义kind。 -/
def EquivPermCarrier.kind {s r W : ℕ} (c : EquivPermCarrier s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.stageMultiplicity c.2.2.2.1 = 0 then 2 else c.1
/-- 组合各分量定义cNePoly。 -/
def EquivPermCarrier.cNePoly {s r W : ℕ} (c : EquivPermCarrier s r W) : DepTauDep (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.stageMultiplicity, c.2.2.2.1⟩
/-- 逐点验证c.cNePoly.ShiftCond。 -/
theorem EquivPermCarrier.isLtKind {s r W : ℕ} (c : EquivPermCarrier s r W) : c.cNePoly.ShiftCond W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [cNePoly, stageMultiplicity]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [cNePoly, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [stageMultiplicity, h]
  · simp only [cNePoly, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩
/-- 化简后证明card恒等式。 -/
theorem cardEqFactorial (s r W : ℕ) :
    card (EquivPermCarrier s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [EquivPermCarrier, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]
/-- 用归纳法证明乘积的上界。 -/
private theorem mulLePow_49 (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega
/-- 由多项式不等式推出card的上界。 -/
theorem cardLePow_30 {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (EquivPermCarrier s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [cardEqFactorial]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have perm11 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have h6Aux : 6 * K ≤ A ^ (2 * K - 2) :=
      (mulLePow_49 K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase perm11)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ h6Aux
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
end Arithmetic.FixedDegree.KindCardBoolTheory
namespace Arithmetic.FixedDegree
open Fintype (card)
namespace CardShiftCondCond
/-- 逐点定义cardIffValEq。 -/
private def cardIffValEq {s r W : ℕ} (c : KindCardBoolTheory.EquivPermCarrier s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm
/-- 逐点验证所需的c存在。 -/
private theorem filterE2 {s r W : ℕ} (κ : DepTauDep (Fin s ⊕ Fin r)) (hκ : κ.ShiftCond W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : KindCardBoolTheory.EquivPermCarrier s r W, c.cNePoly = κ ∧ cardIffValEq c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have hexpAux : KindCardBoolTheory.EquivPermCarrier.stageMultiplicity
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : KindCardBoolTheory.EquivPermCarrier s r W) = κ.e := by
      funext l
      simp only [KindCardBoolTheory.EquivPermCarrier.stageMultiplicity]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [KindCardBoolTheory.EquivPermCarrier.cNePoly, KindCardBoolTheory.EquivPermCarrier.kind, hexpAux]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [cardIffValEq]
end CardShiftCondCond
/-- 由hs推出CardShiftCondCond。 -/
theorem filterEq_11 : CardShiftCondCond := by
  intro s r K W hs hK hW
  refine ⟨KindCardBoolTheory.EquivPermCarrier s r W, inferInstance, KindCardBoolTheory.EquivPermCarrier.cNePoly,
    CardShiftCondCond.cardIffValEq, KindCardBoolTheory.cardLePow_30 hs hK hW,
    KindCardBoolTheory.EquivPermCarrier.isLtKind, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := CardShiftCondCond.filterE2 κ hκ τ
  exact ⟨c, hc, hτ⟩
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
open Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm Arithmetic.RelativeForm NumberField Module
open AbcStatement (ht)
/-- 改写后证明cfAux_2非负。 -/
private theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold cfAux_2
  positivity
/-- 由线性关系推出height非负。 -/
private theorem heightNonneg {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ height c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height
  linarith
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_779 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ arithmeticAux 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = arithmeticAux 0 b := by simp only [arithmeticAux]; ring
/-- 改写后证明arithmeticAux的上界。 -/
private theorem leRflIterateOneLe (hF : MonotoneCondCond) (b : ℕ) : arithmeticAux 0 b ≤ exLogCard 0 2 b := by
  have h := ((hF 0).2.2 (arithmeticAux 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_906 (hF : MonotoneCondCond) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ exLogCard 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ arithmeticAux 0 g := powBoundAux_779 g
    _ ≤ exLogCard 0 2 g := leRflIterateOneLe hF g
/-- 由线性关系推出该结论。 -/
theorem powBoundValueNonneg : ArithFixedDegreeCond_21 := by
  intro hF F _ _ K W g γ _ c J hK hW hJA
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (exLogCard 0 2 g : ℝ) := by
    exact_mod_cast powBoundAux_906 hF hK hW
  have he := valueNonneg_47 F
  have hh := heightNonneg c
  have hL : (0 : ℝ) ≤ (exLogCard 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * cfAux_2 F
      ≤ (exLogCard 0 2 g : ℝ) * cfAux_2 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (exLogCard 0 2 g : ℝ) * (height c + cfAux_2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := hJA
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
/-- 由hs推出该结论。 -/
theorem keyMatrix_2 : NumFieldMatrixCond_11 :=
  fun _ _ _ _ _ _ _ hs hX hx hV => CardCondLenCondCond.primeAlgNumbers.keyMatrix_3 hs hx hV hX
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.RelativeForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace NumFieldFinitePlaceCond_12
/-- 用归纳法证明求值恒等式。 -/
theorem mvPolyEq_31 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = derivationAux_2 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, derivationAux_2]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [derivationAux_2]
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]
end NumFieldFinitePlaceCond_12
open NumFieldFinitePlaceCond_12 in
/-- 清分母后证明该结论。 -/
theorem elimEval : NumFieldFinitePlaceCond_12 := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isInt181, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [evalEqZero_4, Option.elim]
    rw [mvPolyEq_31]
    exact isInt181.zero i
  · simp only [evalEqZero_4, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [matrixAux_153]
      field_simp [isInt181.ne_zero l]
    simp_rw [hcol, NumFieldFinitePlaceCond_12.pderivEqAeval_2, mvPolyEq_31, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := isInt181.tangent b i
    calc ∑ l, derivationAux_2 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, derivationAux_2 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由norm_num推出幂的上界。 -/
private theorem powBoundAux_762 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 由整数约束推出维数的上界。 -/
private theorem unfoldGcongrLe (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    finrankBound_11 d n L ≤ finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialAux_16
  exact Nat.mul_le_mul_left _ (by omega)
/-- 由整数约束推出维数的上界。 -/
private theorem lLtFinrankBound (d n L : ℕ) : L < finrankBound_11 d n L := by
  unfold finrankBound_11 factorialAux_16
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_663 (stepsA : ArithFixedDegreeCond_36) (d L : ℕ) :
    (arithmeticFixedDegree_5 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (stepsA d L)
/-- 由整数约束推出维数的上界。 -/
private theorem finrankBoundLePow (powLePowRight_3 : ArithFixedDegreeCond_28) (stepsA : ArithFixedDegreeCond_36) (n d L : ℕ) :
    finrankBound_23 d n 0 L ≤ 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) := by
  have h : finrankBound_23 d n 0 L ≤ arithmeticFixedDegree_5 d L := by
    rw [finrankBound_23]
    exact powLePowRight_3 d _ _ (powBoundAux_762 (Nat.le_add_right L (8 * (d + 3))))
  calc finrankBound_23 d n 0 L ≤ arithmeticFixedDegree_5 d L + 2 := by omega
    _ ≤ (arithmeticFixedDegree_5 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := stepsA d L
/-- 由整数约束推出乘积的上界。 -/
private theorem mulLeR_2 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have hclosedAux : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 用归纳法证明FactorialCondCond_3。 -/
theorem powBoundSucc : FactorialCondCond_3 := by
  intro powLePowRight_3 stepsA d n s
  induction s with
  | zero =>
    intro L
    have h := lLtFinrankBound d n (L + (0 + 1) * arithmeticFixedDegree_3 d)
    exact (finrankBoundLePow powLePowRight_3 stepsA n d L).trans (powBoundAux_762 (by omega))
  | succ s ih =>
    intro L
    have dualAux_77 : L + arithmeticFixedDegree_3 d + (s + 1) * arithmeticFixedDegree_3 d = L + (s + 1 + 1) * arithmeticFixedDegree_3 d := by
      ring
    have hAddEq_69 := ih (L + arithmeticFixedDegree_3 d)
    rw [dualAux_77] at hAddEq_69
    have argumentAux_4 : L + arithmeticFixedDegree_3 d ≤ L + (s + 1 + 1) * arithmeticFixedDegree_3 d := by nlinarith
    have hRootHzero_2 := lLtFinrankBound d n (L + (s + 1 + 1) * arithmeticFixedDegree_3 d)
    rw [finrankBound_23]
    exact mulLeR_2 (powBoundAux_762 (unfoldGcongrLe d n (by omega)))
      ((powBoundAux_663 stepsA d L).trans (powBoundAux_762 (by omega))) hAddEq_69
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
/-- 用归纳法证明幂的上界。 -/
private theorem powLeFactorial_5 (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_905 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring
/-- 由多项式不等式推出乘积的上界。 -/
private theorem dLeFactorial (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_794 (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega
/-- 由整数约束推出该结论。 -/
theorem unfoldFinrankBound : FinrankBoundFactorialCond := by
  intro d n hd
  unfold finrankBound_11 factorialAux_16 Arithmetic.One.factorialAux_3 arithmeticFixedDegree_3
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have hD3EqAdd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((powLeFactorial_5 d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (dLeFactorial d n).trans (by gcongr)
  exact powBoundAux_794 d n _ _ _ _ hf hD3EqAdd (powBoundAux_905 _ (by omega)) hB hC
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
namespace ArithFixedDegreeCond_44
/-- 由hP.1.trans推出BddDegA。 -/
theorem boundedDegree {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩
end ArithFixedDegreeCond_44
/-- 由g'推出该结论。 -/
theorem boundedDegree_36 : ArithFixedDegreeCond_44 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => ArithFixedDegreeCond_44.boundedDegree hg (h.2.1 i),
    fun i => ArithFixedDegreeCond_44.boundedDegree hg (h.2.2 i)⟩
end Arithmetic.FixedDegree
end
