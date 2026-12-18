import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants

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
逐层估计辅助常数，累积各步骤的幂塔开销。
-/

/- P.M13970 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
namespace Arithmetic.Roth.Subspace
/-- 由kappa38构造matrixBlockSize。 -/
def matrixBlockSize (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  kappa38 (kappa37 IsUnitSubmonoidCond C₃ finitePlace_24) C₃ C₇ Cₛ naturalAux_49
/-- 由adjoinMembership构造adjoinMembership_6。 -/
def adjoinMembership_6 (IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalAux_49 adjoinMembership_36 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  adjoinMembership (matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49) adjoinMembership_36
/-- 由schemeAux_22推出ArithRothCond_6。 -/
theorem arithmeticRoth_40 {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalAux_49 : ℕ → ℕ}
    (hH : NumFieldFinrankCond_19 IsUnitSubmonoidCond) (argumentAux_4 : ArithRothCond_15) (schemeAux_22 : ArithRothCond_24) (h₁ : NumFieldFinitePlaceCond_7) (h₃ : NumFieldFinrankCond_30 C₃)
    (h₄ : NumFieldFinrankCond_39 finitePlace_24) (hCB : MatrixMatrixCond_5) (hclosedAux_2 : AbsValMatrixCond_3) (hDU : AbsValMaxCond)
    (argumentAux_12 : NumFieldLinearIndependent_2) (h₇ : NumFieldFinrankCond_34 C₇) (nhdsAux : NumFieldSubmodCond_13) (hN : NumFieldSubmodCond_3) (hS : NumFieldFinrankCond_52 Cₛ)
    (hP : NumFieldFinrankCond_42 naturalAux_49) : ArithRothCond_6 (matrixBlockSize IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49) :=
  schemeAux_22 _ C₃ C₇ Cₛ naturalAux_49 h₁ h₃ h₇ nhdsAux hN hS hP (argumentAux_4 IsUnitSubmonoidCond C₃ finitePlace_24 hH h₃ h₄ hCB hclosedAux_2 hDU argumentAux_12)
/-- 由hQ推出ArithRothCond_4。 -/
theorem adjoinMembership_7 {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalAux_49 adjoinMembership_36 : ℕ → ℕ}
    (hH : NumFieldFinrankCond_19 IsUnitSubmonoidCond) (argumentAux_4 : ArithRothCond_15) (schemeAux_22 : ArithRothCond_24) (h₁ : NumFieldFinitePlaceCond_7) (h₃ : NumFieldFinrankCond_30 C₃)
    (h₄ : NumFieldFinrankCond_39 finitePlace_24) (hCB : MatrixMatrixCond_5) (hclosedAux_2 : AbsValMatrixCond_3) (hDU : AbsValMaxCond)
    (argumentAux_12 : NumFieldLinearIndependent_2) (h₇ : NumFieldFinrankCond_34 C₇) (nhdsAux : NumFieldSubmodCond_13) (hN : NumFieldSubmodCond_3) (hS : NumFieldFinrankCond_52 Cₛ)
    (hP : NumFieldFinrankCond_42 naturalAux_49) (hQ : AdjoinMembershipCond) (hG : NumFieldFinrankCond_128 adjoinMembership_36) (hB : NumFieldAffineHeightCond_4)
    (hGH : NumFieldAffineHeightCond_6) (hT : NumFieldLogCond_19) : ArithRothCond_4 (adjoinMembership_6 IsUnitSubmonoidCond C₃ finitePlace_24 C₇ Cₛ naturalAux_49 adjoinMembership_36) :=
  hQ _ adjoinMembership_36 (arithmeticRoth_40 hH argumentAux_4 schemeAux_22 h₁ h₃ h₄ hCB hclosedAux_2 hDU argumentAux_12 h₇ nhdsAux hN hS hP) hG hB hGH hT
/-- 由hn推出ArithRothCond_18。 -/
theorem arithmeticRoth_130 {IsUnitSubmonoidCond : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {naturalAux_49 : ℕ → ℕ} (hH : NumFieldFinrankCond_19 IsUnitSubmonoidCond) (argumentAux_4 : ArithRothCond_15) (schemeAux_22 : ArithRothCond_24) (h₁ : NumFieldFinitePlaceCond_7)
    (h₃ : NumFieldFinrankCond_30 C₃) (h₄ : NumFieldFinrankCond_39 finitePlace_24) (hCB : MatrixMatrixCond_5) (hclosedAux_2 : AbsValMatrixCond_3)
    (hDU : AbsValMaxCond) (argumentAux_12 : NumFieldLinearIndependent_2) (h₇ : NumFieldFinrankCond_34 C₇) (nhdsAux : NumFieldSubmodCond_13) (hN : NumFieldSubmodCond_3)
    (hS : NumFieldFinrankCond_52 Cₛ) (hP : NumFieldFinrankCond_42 naturalAux_49) : ArithRothCond_18 := fun n R d t hn =>
  ⟨_, arithmeticRoth_40 hH argumentAux_4 schemeAux_22 h₁ h₃ h₄ hCB hclosedAux_2 hDU argumentAux_12 h₇ nhdsAux hN hS hP n R d t hn⟩
end Arithmetic.Roth.Subspace
end

/- P.M37775 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由整数约束推出idealAbsNorm_2的上界。 -/
theorem idealAbsNormLe (v : FinitePlace K) : (2 : ℝ) ≤ idealAbsNorm_2 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold idealAbsNorm_2
  exact_mod_cast h2
/-- 改写后证明至多为一。 -/
theorem oneBound_89 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h
/-- 由dotProduct推出IsIntegral。 -/
theorem isIntegralAux_40 {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)
/-- 整理多项式得指数的上界。 -/
theorem expBound_18 (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infiniteNorm w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infiniteNorm w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infiniteNorm w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infiniteNorm w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
/-- 取对数定义logAux_38。 -/
def logAux_38 (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (idealAbsNorm_2 v)⌋₊
/-- 由线性关系推出对数的上界。 -/
theorem logBound_271 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (logAux_38 v y : ℝ) * Real.log (idealAbsNorm_2 v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (idealAbsNorm_2 v) := Real.log_pos (by linarith [idealAbsNormLe v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (idealAbsNorm_2 v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold logAux_38
  calc (⌊-Real.log (v y) / Real.log (idealAbsNorm_2 v)⌋₊ : ℝ) * Real.log (idealAbsNorm_2 v)
      ≤ -Real.log (v y) / Real.log (idealAbsNorm_2 v) * Real.log (idealAbsNorm_2 v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'
/-- 由线性关系推出对数的上界。 -/
theorem logBound_440 (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (idealAbsNorm_2 v) ≤ (logAux_38 v y : ℝ) * Real.log (idealAbsNorm_2 v) := by
  have hN : 0 < Real.log (idealAbsNorm_2 v) := Real.log_pos (by linarith [idealAbsNormLe v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (idealAbsNorm_2 v))
  unfold logAux_38
  have h2 : (-Real.log (v y) / Real.log (idealAbsNorm_2 v) - 1) * Real.log (idealAbsNorm_2 v) ≤
      (⌊-Real.log (v y) / Real.log (idealAbsNorm_2 v)⌋₊ : ℝ) * Real.log (idealAbsNorm_2 v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2
/-- 由线性关系推出幂的上界。 -/
theorem logBound_263 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ idealAbsNorm_2 v ^ (-(logAux_38 v y : ℤ)) := by
  have inlInr : 0 < idealAbsNorm_2 v := by linarith [idealAbsNormLe v]
  have hvAux : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff hvAux (zpow_pos inlInr _), Real.log_zpow]
  have := logBound_271 v hy hy1
  push_cast
  linarith
/-- 化简后证明FCS.infMatrix恒等式。 -/
theorem infMatrixEq {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w *ᵥ z) i = L (infinitePlaceAux_42 w i) ⬝ᵥ z := by
  simp [FCS.infMatrix, Matrix.mulVec, dotProduct]
/-- 化简后证明FCS.infMatrix恒等式。 -/
theorem infMatrixEq_2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).fin v *ᵥ z) i = L (submoduleZMod_2 v i) ⬝ᵥ z := by
  simp [FCS.infMatrix, Matrix.mulVec, dotProduct]
/-- 改写后证明属于weierstrassPE。 -/
theorem xMemInfMatrix {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (isInt182 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    x ∈ weierstrassPE (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) (fun v i => logAux_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v hvAux i => ?_⟩
  rw [infMatrixEq_2]
  exact logBound_263 v (hT v hvAux i)
    (oneBound_89 v (isIntegralAux_40 (isInt182 _) hxi))
/-- 改写后证明对数为一。 -/
theorem infMatrixEqOne {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x ≠ 0) :
    infinitePlaceExp (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2)
      (fun (w : InfinitePlace K) i => Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x))) *
      w (((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (infinitePlaceAux_42 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [infMatrixEq, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold infinitePlaceExp
  simp only [key, ciSup_const]
/-- 用外延性验证和式恒等式。 -/
theorem sumEq_378 {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]
/-- 由多项式不等式推出属于Real.log。 -/
theorem infinitePlaceLeFinrank_7 {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v hvAux => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hvAux))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => oneBound_89 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have hAevalGtElim : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' hAevalGtElim.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h6Aux := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at h6Aux
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith
/-- 分情形证明对数的上界。 -/
theorem infMatrixLeFinrank {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (hF : Frames L T infinitePlaceAux_42 submoduleZMod_2) {x : Fin n → K} (isInt182 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) (fun v i => logAux_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have hInjectiveEq_28 : ∀ w, Function.Injective (infinitePlaceAux_42 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := infinitePlaceAux_42 w) (hF.1 w).injective
  have hInjectiveEqAlgebraMap_3 : ∀ v ∈ T, Function.Injective (submoduleZMod_2 v) := fun v hvAux =>
    Function.Injective.of_comp (f := L) (g := submoduleZMod_2 v) (hF.2 v hvAux).injective
  have ha : ∀ v ∈ T, ∀ i, (logAux_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
      -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) := fun v hvAux i =>
    logBound_271 v (hT v hvAux i)
      (oneBound_89 v (isIntegralAux_40 (isInt182 _) hxi))
  have step1A : -infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) (fun v i => logAux_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (logAux_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v hvAux => Finset.sum_le_sum fun i _ => ha v hvAux i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [infinitePlaceMult_3, FCS.infMatrix]
    linarith
  have infinitePlaceAux_43 : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, infinitePlaceAux_42 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sumEq_378 (infinitePlaceAux_42 w) (hInjectiveEq_28 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have equivFinAux : ∀ v ∈ T, ∑ i, -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, submoduleZMod_2 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v hvAux =>
    sumEq_378 (submoduleZMod_2 v) (hInjectiveEqAlgebraMap_3 v hvAux) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => infinitePlaceAux_43 w, Finset.sum_congr rfl equivFinAux, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at step1A
  have mapsToE : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, infinitePlaceAux_42 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, submoduleZMod_2 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact infinitePlaceLeFinrank_7 h0 (isIntegralAux_40 (isInt182 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, infinitePlaceAux_42 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => mapsToE r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith
/-- 由hj推出infiniteNorm为正。 -/
theorem infiniteNormPos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)
/-- 由hj推出finiteNorm为正。 -/
theorem finiteNormPos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)
/-- 由hAddBound_16推出lhs为正。 -/
theorem lhsPosAux {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T infinitePlaceAux_42 submoduleZMod_2 x := by
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (infiniteNormPos w hx)) _)
    (Finset.prod_pos fun v hvAux => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v hvAux i)) (hAddBound_16 v))
/-- 改写后证明对数恒等式。 -/
theorem logEqInfinitePlace {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T infinitePlaceAux_42 submoduleZMod_2 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => infiniteNormPos w hx
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  have idealValSubring : ∀ w i, 0 < (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have morGt_2 : ∀ v ∈ T, ∀ i, 0 < v (L (submoduleZMod_2 v i) ⬝ᵥ x) / finiteNorm v x := fun v hvAux i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v hvAux i)) (hAddBound_16 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => idealValSubring w i).ne'
      (Finset.prod_pos fun v hvAux => Finset.prod_pos fun i _ => morGt_2 v hvAux i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => idealValSubring w i).ne'),
    Real.log_prod (fun v hvAux => (Finset.prod_pos fun i _ => morGt_2 v hvAux i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (idealValSubring w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v hvAux => ?_
    rw [Real.log_prod (fun i _ => (morGt_2 v hvAux i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v hvAux i)).ne' (hAddBound_16 v).ne']
/-- 改写后证明两项恒等式。 -/
theorem mEq_4 (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
/-- 化简后证明IsIntegral。 -/
theorem isIntegralAux_35 (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))
/-- 由线性关系推出对数的上界。 -/
theorem infMatrixLeLog {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    infinitePlaceMult_3 (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) (fun v i => logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T infinitePlaceAux_42 submoduleZMod_2 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Real.log (idealAbsNorm T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => infiniteNormPos w hx
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  have hFiniteNormEq : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => oneBound_89 v (hxi j)) zero_le_one
  have hElim : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have hMinpolyEq : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have rkEqSm : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
          (Real.log (infiniteNorm w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (infinitePlaceAux_42 w i) := by exact_mod_cast hm _
      rw [hElim, map_mul, mEq_4,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (infinitePlaceAux_42 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have idealSpan : ∀ v ∈ T, -∑ i, (logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
      ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (idealAbsNorm_2 v) := by
    intro v hvAux
    have h1 : ∀ i, -((logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v)) ≤
        (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (idealAbsNorm_2 v) := by
      intro i
      have hy : 0 < v (L (submoduleZMod_2 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hvAux i)
      have hy' : 0 < v (L' (submoduleZMod_2 v i) ⬝ᵥ x) := by
        rw [hElim]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (hMinpolyEq _) (hT v hvAux i))
      have hle : v (L' (submoduleZMod_2 v i) ⬝ᵥ x) ≤ v (L (submoduleZMod_2 v i) ⬝ᵥ x) := by
        rw [hElim, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (oneBound_89 v (isIntegralAux_35 _))
      have h2 := logBound_440 v (L' (submoduleZMod_2 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (hAddBound_16 v).le (hFiniteNormEq v)
      linarith
    calc -∑ i, (logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v)
        = ∑ i, -((logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (idealAbsNorm_2 v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (idealAbsNorm_2 v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have equivPerm := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => rkEqSm w
  have mvP9 := Finset.sum_le_sum idealSpan
  rw [Finset.sum_add_distrib] at equivPerm mvP9
  rw [Finset.sum_neg_distrib] at mvP9
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have e3A : ∑ v ∈ T, (n : ℝ) * Real.log (idealAbsNorm_2 v) = n * Real.log (idealAbsNorm T) := by
    have e5 : idealAbsNorm T = ∏ v ∈ T, idealAbsNorm_2 v := rfl
    rw [← Finset.mul_sum, e5,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (idealAbsNormLe v)).ne']
  have e4 := logEqInfinitePlace L T infinitePlaceAux_42 submoduleZMod_2 hx hI hT
  simp only [infinitePlaceMult_3, FCS.infMatrix]
  rw [e1] at equivPerm
  rw [e3A] at mvP9
  linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M28148 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由线性关系推出对数恒等式。 -/
theorem logEq_73 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (logAux_38 v y : ℝ) * Real.log (idealAbsNorm_2 v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * idealAbsNorm_2 v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (idealAbsNorm_2 v) := Real.log_pos (by linarith [idealAbsNormLe v])
  have inlInr : 0 < idealAbsNorm_2 v := by linarith [idealAbsNormLe v]
  have hValEqZeroLtIff_3 : 0 < v y := FinitePlace.pos_iff.mpr hy
  have hvAux : Real.log (v y) = -((m : ℝ) * Real.log (idealAbsNorm_2 v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul hValEqZeroLtIff_3.ne' (pow_pos inlInr m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : logAux_38 v y = m := by
    unfold logAux_38
    rw [hvAux, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, hvAux, neg_neg]
/-- 由线性关系推出对数的上界。 -/
theorem infMatrixLeLog_2 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (isIntegralAux_190 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (infinitePlaceAux_42 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    infinitePlaceMult_3 (FCS.infMatrix L' T infinitePlaceAux_42 submoduleZMod_2) (fun v i => logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T infinitePlaceAux_42 submoduleZMod_2 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  have hFiniteNormEq : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => oneBound_89 v (hxi j)) zero_le_one
  have hMinpolyEq : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hElim : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have rkEqSm : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (infinitePlaceAux_42 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (infinitePlaceAux_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
          (Real.log (infiniteNorm w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (infinitePlaceAux_42 w i) := by exact_mod_cast hm _
      rw [hElim, map_mul, mEq_4,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (infinitePlaceAux_42 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have idealSpan : ∀ v ∈ T, -∑ i, (logAux_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
      ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v hvAux
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (submoduleZMod_2 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hvAux i)
    have hy0 : L' (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0 := by
      rw [hElim]
      exact mul_ne_zero (hMinpolyEq _) (hT v hvAux i)
    have hy' : 0 < v (L' (submoduleZMod_2 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (submoduleZMod_2 v i) ⬝ᵥ x) ≤ v (L (submoduleZMod_2 v i) ⬝ᵥ x) := by
      rw [hElim, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (oneBound_89 v (isIntegralAux_35 _))
    have h2 := logEq_73 v hy0 (isIntegralAux_40 (fun j => isIntegralAux_190 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (hAddBound_16 v).le (hFiniteNormEq v)
    linarith
  have equivPerm := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => rkEqSm w
  have mvP9 := Finset.sum_le_sum idealSpan
  rw [Finset.sum_add_distrib] at equivPerm
  rw [Finset.sum_neg_distrib] at mvP9
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have e4 := logEqInfinitePlace L T infinitePlaceAux_42 submoduleZMod_2 hx hI hT
  simp only [infinitePlaceMult_3, FCS.infMatrix]
  rw [e1] at equivPerm
  linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M00859 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 改写后证明Monotone。 -/
theorem LinearIndependentLamCond.monotoneLam {A : FCS K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (h : LinearIndependentLamCond A a b x lam) : Monotone lam := by
  intro i j hij
  obtain ⟨hli, hx⟩ := h
  rw [(hx j).2.1]
  refine (hx i).2.2 (x j) (hx j).1 fun hmem => ?_
  have hj : j ∉ {l : Fin n | l.val < i.val} := fun hl =>
    absurd hl (not_lt.mpr (Fin.le_iff_val_le_val.mp hij))
  exact hli.notMem_span_image hj hmem
/-- 由le_ciSup推出指数的上界。 -/
theorem expBound_147 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) : Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ infinitePlaceExp A b z := by
  unfold infinitePlaceExp
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove w)
  exact le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    (Set.finite_range _).bddAbove i
/-- 用外延性验证IsIntegral。 -/
theorem isIntegralDet {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin m) (Fin m) (𝓞 K) := fun i j => ⟨M i j, h i j⟩
  have hM : M = (algebraMap (𝓞 K) K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeFactorial {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (E : ℝ) (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := Matrix.det_le (abv := NumberField.place φ) (x := E) (A := M) fun i j => by
    rw [NumberField.place_apply]
    exact (norm_embedding_le_house _ φ).trans (hE i j)
  rw [NumberField.place_apply] at h
  simpa [Fintype.card_fin, nsmul_eq_mul] using h
/-- 由线性关系推出维数的上界。 -/
theorem finrankBound_77 {δ : K} (hδ : IsIntegral ℤ δ) (hValueNonneg : δ ≠ 0) {H : ℝ} (exp149 : 1 ≤ H)
    (hH : house δ ≤ H) (w : InfinitePlace K) : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ := by
  classical
  let α : 𝓞 K := ⟨δ, hδ⟩
  have hα : α ≠ 0 := fun h => hValueNonneg (congrArg (fun y : 𝓞 K => (y : K)) h)
  have hN : (1 : ℝ) ≤ ∏ w' : InfinitePlace K, w' δ ^ w'.mult := by
    have h1 : (1 : ℝ) ≤ |Algebra.norm ℚ ((α : 𝓞 K) : K)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα)
    rw [InfinitePlace.prod_eq_abs_norm]
    exact_mod_cast h1
  have hle : ∀ w' : InfinitePlace K, w' δ ≤ H := fun w' => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (norm_embedding_le_house δ _).trans hH
  have hrestA : ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult
        ≤ ∏ w' ∈ Finset.univ.erase w, H ^ w'.mult :=
          Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (apply_nonneg _ _) _)
            fun w' _ => pow_le_pow_left₀ (apply_nonneg _ _) (hle w') _
      _ = H ^ ∑ w' ∈ Finset.univ.erase w, w'.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ Module.finrank ℚ K := by
          refine pow_le_pow_right₀ exp149 ?_
          rw [← InfinitePlace.sum_mult_eq]
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at hN
  have differentiableOnBall_4 : 0 < H ^ Module.finrank ℚ K := pow_pos (by linarith) _
  have hpowA : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ ^ w.mult := by
    rw [inv_le_iff_one_le_mul₀ differentiableOnBall_4]
    calc (1 : ℝ) ≤ _ := hN
      _ ≤ w δ ^ w.mult * H ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left hrestA (pow_nonneg (apply_nonneg _ _) _)
  rcases le_or_gt 1 (w δ) with h1 | h1
  · exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ exp149)) h1
  · exact hpowA.trans (pow_le_of_le_one (apply_nonneg _ _) h1.le (InfinitePlace.mult_ne_zero))
/-- 改写后证明matrixAux_120非零。 -/
theorem matrixNeZero_14 (hCB : MatrixMatrixCond_5) (s : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (hM : M.det ≠ 0) : (matrixAux_120 s M).det ≠ 0 := by
  have h := (hCB K n s M M⁻¹).1
  rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), (hCB K n s M M⁻¹).2.1] at h
  exact det_ne_zero_of_right_inverse h.symm
/-- 由mp推出M.det非零。 -/
theorem detNeZero_5 {M : Matrix (Fin n) (Fin n) K} (h : LinearIndependent K fun i => M i) :
    M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
/-- 用反证法证明指数的上界。 -/
theorem expLeInfMatrix (hclosedAux_2 : AbsValMatrixCond_3) {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : IsIntegralHouseCond L h₁) (hh₁ : 0 ≤ h₁) (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
    (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (hLinearIndependentGt : ∀ w, LinearIndependent K fun i => L (infinitePlaceAux_42 w i))
    (b : InfinitePlace K → Fin n → ℝ) (β : ℝ) (hb : ∀ w i, b w i ≤ β) (z : Fin n → K)
    (hz : ∀ j, IsIntegral ℤ (z j)) (hz0Aux : z ≠ 0) :
    Real.exp (-β) * (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (Module.finrank ℚ K + 1))⁻¹ ≤
      infinitePlaceExp (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) b z := by
  classical
  set A := FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2
  set m := infinitePlaceExp A b z
  set H : ℝ := (n.factorial : ℝ) * Real.exp (n * h₁)
  have hh1Impl : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  have exp149 : 1 ≤ H := by
    have : 1 ≤ Real.exp (n * h₁) := Real.one_le_exp (by positivity)
    have hf : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact one_le_mul_of_one_le_of_one_le hf this
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hz0Aux (funext hc)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨z j, hz j⟩)
    (fun h => hj (congrArg (fun y : 𝓞 K => (y : K)) h))
  set w := InfinitePlace.mk σ
  have hwz : 1 ≤ w (z j) := by
    rw [InfinitePlace.apply]
    exact hσ
  set M := A.inf w
  have hMatrixEq_38 : LinearIndependent K fun i => M i := hLinearIndependentGt w
  have hdetAux : M.det ≠ 0 := detNeZero_5 hMatrixEq_38
  have hIsIntegralEqBy_11 : ∀ r c, IsIntegral ℤ (M r c) := fun r c => (hL _ _).1
  have hValEqBy_2 : ∀ y : K, w y ≤ house y := fun y => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_embedding_le_house y _
  have hHouseEq_3 : ∀ r c, house (M r c) ≤ Real.exp h₁ := fun r c => (hL _ _).2
  have hHouseEqBy_4 : house M.det ≤ H := by
    calc house M.det ≤ _ := houseLeFactorial M _ hHouseEq_3
      _ = H := by simp only [H, Real.exp_nat_mul]
  have hInlEq_4 := finrankBound_77 (isIntegralDet M hIsIntegralEqBy_11) hdetAux exp149 hHouseEqBy_4 w
  have hm0 : 0 ≤ m :=
    le_trans (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) (expBound_147 A b z w j)
  have mulLeAdd : ∀ r, w ((M *ᵥ z) r) ≤ Real.exp β * m := fun r => by
    have h1 := expBound_147 A b z w r
    have h2 : w ((M *ᵥ z) r) ≤ Real.exp (b w r) * m := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb w r)) hm0)
  have hcrAux : M.det * z j = (M.updateCol j (M *ᵥ z)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul]
  set C := max (Real.exp h₁) (Real.exp β * m)
  set toAffPt : Fin n → ℝ := fun c => if c = j then Real.exp β * m else Real.exp h₁
  have hValDistinct_2 : ∀ c, 0 ≤ toAffPt c := fun c => by
    simp only [toAffPt]
    split_ifs <;> positivity
  have hPlaceApply : ∀ c, toAffPt c ≤ C := fun c => by
    simp only [toAffPt]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hD := hclosedAux_2 K w.1 n (M.updateCol j (M *ᵥ z)) (fun _ => 1) (fun _ => C) toAffPt 1 zero_le_one
    (fun _ => zero_le_one) (fun _ => le_trans (hValDistinct_2 j) (hPlaceApply j)) hValDistinct_2 (fun r c => by
      rw [one_mul, one_mul, min_eq_right (hPlaceApply c), updateCol_apply]
      simp only [toAffPt]
      split_ifs with hc
      · exact mulLeAdd r
      · exact (hValEqBy_2 _).trans (hHouseEq_3 r c))
  have hprodA : ∏ c, toAffPt c ≤ Real.exp β * m * Real.exp h₁ ^ n := by
    rw [Fintype.prod_eq_mul_prod_compl j toAffPt]
    have : ∏ c ∈ ({j}ᶜ : Finset (Fin n)), toAffPt c ≤ Real.exp h₁ ^ n := by
      calc ∏ c ∈ ({j}ᶜ : Finset (Fin n)), toAffPt c
          = ∏ c ∈ ({j}ᶜ : Finset (Fin n)), Real.exp h₁ := Finset.prod_congr rfl fun c hc => by
            simp only [toAffPt, if_neg (Finset.mem_compl.mp hc ∘ Finset.mem_singleton.mpr)]
        _ = Real.exp h₁ ^ ({j}ᶜ : Finset (Fin n)).card := Finset.prod_const _
        _ ≤ Real.exp h₁ ^ n := by
          refine pow_le_pow_right₀ hh1Impl ?_
          simpa using Finset.card_le_univ ({j}ᶜ : Finset (Fin n))
    simp only [toAffPt, if_pos rfl]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have key : (H ^ Module.finrank ℚ K)⁻¹ ≤ H * Real.exp β * m := by
    calc (H ^ Module.finrank ℚ K)⁻¹ ≤ w M.det := hInlEq_4
      _ ≤ w M.det * w (z j) := le_mul_of_one_le_right (apply_nonneg _ _) hwz
      _ = w.1 (M.updateCol j (M *ᵥ z)).det := by rw [← hcrAux, map_mul]; rfl
      _ ≤ (n.factorial : ℝ) * 1 ^ n * (∏ _i : Fin n, (1 : ℝ)) *
            min (∏ _i : Fin n, C) (∏ c, toAffPt c) := hD
      _ ≤ (n.factorial : ℝ) * (Real.exp β * m * Real.exp h₁ ^ n) := by
          simp only [one_pow, mul_one, Finset.prod_const_one]
          exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hprodA) (by positivity)
      _ = H * Real.exp β * m := by
          simp only [H, Real.exp_nat_mul]
          ring
  have realAux_46 : 0 < H := by linarith
  calc Real.exp (-β) * (H ^ (Module.finrank ℚ K + 1))⁻¹
      = (H ^ Module.finrank ℚ K)⁻¹ * (Real.exp (-β) * H⁻¹) := by
        rw [pow_succ, mul_inv]
        ring
    _ ≤ (H * Real.exp β * m) * (Real.exp (-β) * H⁻¹) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = m := by
        rw [Real.exp_neg]
        field_simp
end Arithmetic.Roth.Subspace
end
end

/- P.M43767 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 逐点定义oneMod19。 -/
def oneMod19 {R : ℕ} (L : Fin R → Fin n → K) (φ : Fin n → Fin R) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => L (φ i) j
/-- 逐点定义matrixAux_579。 -/
def matrixAux_579 {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    Matrix (Fin m) (Fin m) (𝓞 K) :=
  fun i j => ⟨M i j, h i j⟩
/-- 用外延性验证algebraMap恒等式。 -/
theorem algebraMapEqM {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    (algebraMap (𝓞 K) K).mapMatrix (matrixAux_579 M h) = M := by
  ext i j
  rfl
/-- 由isIntegralDet推出IsIntegral。 -/
theorem isIntegralMatrix_2 (s : ℕ) (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, IsIntegral ℤ (M i j))
    (I J : Fin (n.choose s)) : IsIntegral ℤ (matrixAux_120 s M I J) :=
  isIntegralDet _ fun _ _ => h _ _
open Classical in
/-- 按条件分段定义matrixAux_302。 -/
def matrixAux_302 {R : ℕ} (L : Fin R → Fin n → K) (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) :
    Fin (R ^ n) → Matrix (Fin (n.choose s)) (Fin (n.choose s)) (𝓞 K) := fun f =>
  if (matrixAux_120 s (oneMod19 L (finFunctionFinEquiv.symm f))).det ≠ 0 then
    matrixAux_579 (matrixAux_120 s (oneMod19 L (finFunctionFinEquiv.symm f)))
      (isIntegralMatrix_2 s _ fun _ _ => hL _ _)
  else 1
/-- 改写后证明matrixAux_302非零。 -/
theorem matrixNeZero_12 {R : ℕ} (L : Fin R → Fin n → K) (hL : ∀ r j, IsIntegral ℤ (L r j))
    (s : ℕ) (f : Fin (R ^ n)) : (matrixAux_302 L hL s f).det ≠ 0 := by
  unfold matrixAux_302
  split_ifs with hd
  · intro h0
    apply hd
    have h1 := congrArg (algebraMap (𝓞 K) K) h0
    rw [RingHom.map_det, algebraMapEqM, map_zero] at h1
    exact h1
  · simp
/-- 改写后证明arithmeticRoth_3恒等式。 -/
theorem matrixEq_186 (hCB : MatrixMatrixCond_5) {R : ℕ} (L : Fin R → Fin n → K)
    (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) (φ : Fin n → Fin R) (hφ : (oneMod19 L φ).det ≠ 0)
    (i : Fin (n.choose s)) (z : Fin (n.choose s) → K) :
    arithmeticRoth_3 (matrixAux_302 L hL s) (finFunctionFinEquiv φ) i z = (matrixAux_120 s (oneMod19 L φ) *ᵥ z) i := by
  have hd : (matrixAux_120 s (oneMod19 L φ)).det ≠ 0 := matrixNeZero_14 hCB s _ hφ
  have hf : (matrixAux_120 s (oneMod19 L (finFunctionFinEquiv.symm (finFunctionFinEquiv φ)))).det ≠ 0 := by
    rw [Equiv.symm_apply_apply]
    exact hd
  have h : arithmeticRoth_3 (matrixAux_302 L hL s) (finFunctionFinEquiv φ) i z =
      (matrixAux_120 s (oneMod19 L (finFunctionFinEquiv.symm (finFunctionFinEquiv φ))) *ᵥ z) i := by
    unfold arithmeticRoth_3 matrixAux_302
    rw [if_pos hf]
    rfl
  rw [h, Equiv.symm_apply_apply]
/-- 由线性关系推出maxHouse的上界。 -/
theorem maxHouseLeFactorial {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ} (hL : IsIntegralHouseCond L h₁)
    (hh₁ : 0 ≤ h₁) (s : ℕ) :
    maxHouse (matrixAux_302 L (fun r j => (hL r j).1) s) ≤ s.factorial * Real.exp (s * h₁) := by
  have exp149 : (1 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by
    have h1 : (1 : ℝ) ≤ s.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero s)
    have h2 : 1 ≤ Real.exp (s * h₁) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have h0 : (0 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by linarith
  have hz : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have ho : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  refine max_le exp149 (Real.iSup_le (fun f => Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) h0) h0) h0)
  unfold matrixAux_302
  split_ifs with hd
  · show house (matrixAux_120 s (oneMod19 L (finFunctionFinEquiv.symm f)) i j) ≤ _
    calc house (matrixAux_120 s (oneMod19 L (finFunctionFinEquiv.symm f)) i j)
        ≤ s.factorial * Real.exp h₁ ^ s := houseLeFactorial _ _ fun _ _ => (hL _ _).2
      _ = s.factorial * Real.exp (s * h₁) := by rw [Real.exp_nat_mul]
  · rw [Matrix.one_apply]
    split_ifs
    · simpa [ho] using exp149
    · simpa [hz] using h0
/-- 逐点验证dim4恒等式。 -/
theorem dimEq_7 {x g : Fin n → Fin n → K}
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i)
    (k : ℕ) (hk : k ≤ n) : dim4 (castLEAux g k hk) = dim4 (castLEAux x k hk) := by
  classical
  choose t ht hgt using hg
  funext I
  unfold dim4 castLEAux
  set U : Matrix (Fin k) (Fin k) K := 1 + Matrix.of fun i b => t (Fin.castLE hk b) (Fin.castLE hk i)
  have hU : U.det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [U, ht (Fin.castLE hk i) (Fin.castLE hk i) le_rfl]
    · intro i b hbiAux
      have hCastLEEqLeIffValLeVal : Fin.castLE hk b ≤ Fin.castLE hk i := Fin.le_iff_val_le_val.mpr (by
        simp only [Fin.coe_castLE]; exact (Fin.lt_iff_val_lt_val.mp hbiAux).le)
      have hNeA : i ≠ b := fun h => by subst h; exact lt_irrefl _ hbiAux
      simp [U, Matrix.one_apply, ht _ _ hCastLEEqLeIffValLeVal, hNeA]
  have hsum : ∀ (b : Fin k) (r : Fin n), ∑ i : Fin n, t (Fin.castLE hk b) i * x i r =
      ∑ i : Fin k, t (Fin.castLE hk b) (Fin.castLE hk i) * x (Fin.castLE hk i) r := by
    intro b r
    have hsub : ∑ i ∈ Finset.univ.image (Fin.castLE hk), t (Fin.castLE hk b) i * x i r =
        ∑ i, t (Fin.castLE hk b) i * x i r := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hik : ¬ i.val < k := fun hlt =>
        hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [ht _ _ (Fin.le_iff_val_le_val.mpr (by simp only [Fin.coe_castLE]; omega)), zero_mul]
    rw [← hsub, Finset.sum_image fun a _ c _ h => Fin.castLE_injective hk h]
  have hprodA : (Matrix.of fun a b => g (Fin.castLE hk b) (cardFin n k I a)) =
      (Matrix.of fun a b => x (Fin.castLE hk b) (cardFin n k I a)) * U := by
    ext a b
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      hgt, Pi.add_apply, Finset.sum_apply]
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hprodA, Matrix.det_mul, hU, mul_one]
/-- 用外延性验证LinearIndependent。 -/
theorem linearIndependentAux_3 {x g : Fin n → Fin n → K} (hx : LinearIndependent K x)
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i) :
    LinearIndependent K g := by
  classical
  choose t ht hgt using hg
  set V : Matrix (Fin n) (Fin n) K := 1 + Matrix.of fun j i => t j i
  have hV : V.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [V, ht i i le_rfl]
    · intro j i hji
      have hlt : j < i := hji
      have hNeA : j ≠ i := ne_of_lt hlt
      simp [V, Matrix.one_apply, ht j i (le_of_lt hlt), hNeA]
  have hX : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  have hG : Matrix.of g = V * Matrix.of x := by
    ext j c
    rw [Matrix.of_apply, hgt, Matrix.mul_apply]
    simp [V, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_apply]
  have hOneEq_15 : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (by rw [hV]; exact isUnit_one)
  have : IsUnit (Matrix.of g) := by rw [hG]; exact hOneEq_15.mul hX
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr this
end Arithmetic.Roth.Subspace
end
end

/- P.M31308 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField NumberField.mixedEmbedding
namespace SpanFinsetEqZeroLtOfLeOfLtTheory
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明判别式至少为一。 -/
theorem discrBound : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)
/-- 取minkowskiBoundToReal_2为(minkowskiBound K 1).toReal。 -/
def minkowskiBoundToReal_2 (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal
/-- 由比值定义convexBodyLTFactorAux。 -/
def convexBodyLTFactorAux (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowskiBoundToReal_2 K + 1) / (convexBodyLTFactor K : ℝ)
/-- 改写后证明判别式恒等式。 -/
theorem infinitePlaceEq_9 : minkowskiBoundToReal_2 K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [minkowskiBoundToReal_2, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]
/-- 借助单调性证明判别式的上界。 -/
theorem finrankBound_59 : minkowskiBoundToReal_2 K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [infinitePlaceEq_9]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring
/-- 由toReal_nonneg推出该量非负。 -/
theorem valueNonneg_246 : 0 ≤ minkowskiBoundToReal_2 K := ENNReal.toReal_nonneg
/-- 由positivity推出convexBodyLTFactor为正。 -/
theorem convexBodyLTFactorPos : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity
/-- 由valueNonneg_246推出该量为正。 -/
theorem valuePos_165 : 0 < convexBodyLTFactorAux K := by
  unfold convexBodyLTFactorAux
  have := convexBodyLTFactorPos (K := K)
  have := valueNonneg_246 (K := K)
  positivity
/-- 由多项式不等式推出对数的上界。 -/
theorem expBound_120 : convexBodyLTFactorAux K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := discrBound (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := valueNonneg_246 (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : convexBodyLTFactorAux K ≤ minkowskiBoundToReal_2 K + 1 := div_le_self (by linarith) hfac
  have h2 : minkowskiBoundToReal_2 K + 1 ≤ 2 ^ (e + 1) * D := by
    have := finrankBound_59 (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have h2Aux_5 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) h2Aux_5 _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc convexBodyLTFactorAux K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf
/-- 改写后证明minkowskiBound恒等式。 -/
theorem minkowskiBoundEqENNReal_2 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]
/-- 由h1推出绝对范数为正。 -/
theorem fractionalIdealPos (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this
/-- 由多项式不等式推出所需的a存在。 -/
theorem infinitePlaceDistinct_2 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowskiBoundToReal_2 K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [minkowskiBoundEqENNReal_2, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (minkowskiBoundToReal_2 K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := fractionalIdealPos I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      minkowskiBoundToReal_2 K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowskiBoundToReal_2 K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := valueNonneg_246 (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h
/-- 清分母后证明所需的a存在。 -/
theorem aNeInfinitePlace (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (convexBodyLTFactorAux K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := convexBodyLTFactorAux K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := fractionalIdealPos I
  have hK := valuePos_165 (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have hXPos : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with hMaxSqrtEqMax
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hXPos _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hNatBd2 : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow hXPos.le hd
  have hcondImpl : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (minkowskiBoundToReal_2 K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have hprodA : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        convexBodyLTFactorAux K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hNatBd2, hX]
      field_simp
    rw [hprodA]
    apply le_of_eq
    have := convexBodyLTFactorPos (K := K)
    unfold convexBodyLTFactorAux
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := infinitePlaceDistinct_2 I (fun w => (ρ / g w).toNNReal) hcondImpl
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this
/-- 改写后证明所需的a存在。 -/
theorem aDistinct_6 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ convexBodyLTFactorAux K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := aNeInfinitePlace I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := fractionalIdealPos I
  have hK := valuePos_165 (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((convexBodyLTFactorAux K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1
/-- 改写后证明属于spanFinset。 -/
theorem submodIff_16 {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]
/-- 化简后证明属于spanFinset。 -/
theorem fractionalIdealMembership {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (submodIff_16 x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩
/-- 逐点验证spanFinset非零。 -/
theorem fractionalIdealNeZero_2 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))
omit [NumberField K] in
/-- 由hj推出infiniteNorm为正。 -/
theorem infiniteNormPos_2 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)
omit [NumberField K] in
/-- 改写后证明infiniteNorm恒等式。 -/
theorem infiniteNormEq_3 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    infiniteNorm w (t • x) = w t * infiniteNorm w x := by
  unfold infiniteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
/-- 改写后证明finiteNorm恒等式。 -/
theorem finiteNormEq_2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    finiteNorm v (t • x) = v t * finiteNorm v x := by
  unfold finiteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
/-- 由iSup_nonneg推出finiteNorm非负。 -/
theorem finiteNormNonneg {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)
/-- 由le_ciSup推出finiteNorm的上界。 -/
theorem finiteNormCons_2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i
/-- 改写后证明algebraMap至多为一。 -/
theorem algebraMapLeOne_16 (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c
/-- 用归纳法证明和式的上界。 -/
theorem sumLeFiniteNorm {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ finiteNorm v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ finiteNorm v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [finiteNormNonneg]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (algebraMapLeOne_16 v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ finiteNorm v x := finiteNormCons_2 v x j
  exact key Finset.univ
/-- 用反证法证明HasFiniteMulSupport。 -/
theorem mulSupportGtFiniteNorm {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => finiteNorm v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => finiteNorm v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v hvAux
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply hvAux
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact finiteNormCons_2 v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub
/-- 改写后证明和式至少为一。 -/
theorem oneLeNorm_13 {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (mulSupportGtFiniteNorm x hx) (fun v => sumLeFiniteNorm v x c)
/-- 整理多项式得所需的μ存在。 -/
theorem isIntegralDistinct_7 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * infiniteNorm w x ≤ (convexBodyLTFactorAux K ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < relativeLogHeight x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := fractionalIdealNeZero_2 x hx
  set auImpl : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set mulEq_60 : ℝ := (FractionalIdeal.absNorm a : ℝ) with mulEqFractionalIdeal
  have hNa : 0 < mulEq_60 := fractionalIdealPos auImpl
  set P : ℝ := ∏ᶠ v : FinitePlace K, finiteNorm v x with hPdef
  have hP : 0 ≤ P := finprod_nonneg (fun v => finiteNormNonneg v x)
  set m : InfinitePlace K → ℝ := fun w => infiniteNorm w x with hMEqAdd
  have hm : ∀ w, 0 < m w := fun w => infiniteNormPos_2 w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := valuePos_165 (K := K)
  have h1 : 1 ≤ convexBodyLTFactorAux K * mulEq_60 * P := by
    obtain ⟨z, hz, hz0Aux, integerAux_16⟩ := aDistinct_6 auImpl
    obtain ⟨c, rfl⟩ := (submodIff_16 x z).1 hz
    exact (oneLeNorm_13 x c hz0Aux).trans (mul_le_mul_of_nonneg_right integerAux_16 hP)
  have hPosOfMulPosRightEq : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK hNa).le
  have hLinearMapEqInfEqRight : relativeLogHeight x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, ht0Aux, htwAux⟩ := aNeInfinitePlace auImpl⁻¹ m hm
  have hSubringEq_4 : (FractionalIdeal.absNorm
      ((auImpl⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = mulEq_60⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [hSubringEq_4] at htwAux
  set X := convexBodyLTFactorAux K * mulEq_60⁻¹ * ∏ w, m w ^ w.mult with hX
  have hXPos : 0 < X := mul_pos (mul_pos hK (inv_pos.2 hNa)) hG
  have hXLeMax : X ≤ convexBodyLTFactorAux K ^ 2 * relativeLogHeight x := by
    rw [hLinearMapEqInfEqRight]
    have hinv : mulEq_60⁻¹ ≤ convexBodyLTFactorAux K * P := by
      rw [inv_eq_one_div, div_le_iff₀ hNa]
      calc 1 ≤ convexBodyLTFactorAux K * mulEq_60 * P := h1
        _ = convexBodyLTFactorAux K * P * mulEq_60 := by ring
    calc X = convexBodyLTFactorAux K * (∏ w, m w ^ w.mult) * mulEq_60⁻¹ := by rw [hX]; ring
      _ ≤ convexBodyLTFactorAux K * (∏ w, m w ^ w.mult) * (convexBodyLTFactorAux            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = convexBodyLTFactorAux K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((auImpl⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (auImpl : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (fractionalIdealMembership x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, ht0Aux, hint, fun w => ?_, by rw [hLinearMapEqInfEqRight]; exact mul_pos hG hPosOfMulPosRightEq⟩
  exact (htwAux w).le.trans (Real.rpow_le_rpow hXPos.le hXLeMax (by positivity))
end SpanFinsetEqZeroLtOfLeOfLtTheory
/-- 由线性关系推出kappa36。 -/
theorem logDiscr_8 : NumFieldFinrankCond_42 kappa36 := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := SpanFinsetEqZeroLtOfLeOfLtTheory.isIntegralDistinct_7 x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := SpanFinsetEqZeroLtOfLeOfLtTheory.convexBodyLTFactorAux K with hLog6
  have hValueNonneg_22 : 0 < κ := SpanFinsetEqZeroLtOfLeOfLtTheory.valuePos_165
  have hD1 := SpanFinsetEqZeroLtOfLeOfLtTheory.discrBound (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have hExp8 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    SpanFinsetEqZeroLtOfLeOfLtTheory.expBound_120
  have hC : ((kappa36 (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [kappa36]
    push_cast
    ring
  have hCardBd13 : κ ^ 2 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul hExp8 hExp8 hValueNonneg_22.le (Real.exp_pos _).le
  have hE1 : 1 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have hd1Aux : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormEq_3, Real.exp_add]
    have hRelativeLogHeightEqExp : relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (affHt x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold affHt
      rw [div_eq_mul_inv]
    have hNNRealEq_3 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hCardBd13 (by positivity)
        _ ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hE1 (inv_le_one_of_one_le₀ hd1Aux)
        _ = Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * infiniteNorm w x ≤ (κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (affHt x) * Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq hRelativeLogHeightEqExp) hNNRealEq_3 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      simp_rw [SpanFinsetEqZeroLtOfLeOfLtTheory.finiteNormEq_2]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => finiteNorm v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (SpanFinsetEqZeroLtOfLeOfLtTheory.mulSupportGtFiniteNorm x hx)
    have hpf := prod_abs_eq_one hμ0
    have hG0Aux : 0 < ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x :=
      finprod_nonneg fun v => SpanFinsetEqZeroLtOfLeOfLtTheory.finiteNormNonneg v x
    have hq0Aux : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have hRelativeLogHeightEqInfinitePlace_2 : relativeLogHeight x = (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v x := rfl
    have hMulBound_25 : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
        κ ^ 2 * relativeLogHeight x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * infiniteNorm w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w x hx).le) (hw w) _)
        _ = κ ^ 2 * relativeLogHeight x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos hValueNonneg_22 2) hR).le Module.finrank_pos.ne']
    have hNle : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      refine le_of_mul_le_mul_right ?_ hG0Aux
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          ≤ κ ^ 2 * relativeLogHeight x := hMulBound_25
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) *
            ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult := by rw [hRelativeLogHeightEqInfinitePlace_2]; ring
    have hE : Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left hCardBd13 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNle hq0Aux) (Real.exp_pos _).le
      _ = (Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 hq0Aux)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by ring
end Arithmetic.Roth.Subspace
end
end

/- P.M26817 -/
/- 通过数域的混合嵌入转到实向量空间，估算限制格在指定局部条件下的体积。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField NumberField.mixedEmbedding Matrix Finset MeasureTheory
open scoped Classical Kronecker
section EtaleCoordinates_2
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
/-- 由stdBasis构造mvPolyIdeal。 -/
def mvPolyIdeal : (Fin n → K) →+ (index K × Fin n → ℝ) where
  toFun z p := (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp
/-- 由定义得mvPolyIdeal恒等式。 -/
theorem mixedEmbeddingEq (z : Fin n → K) (p : index K × Fin n) :
    mvPolyIdeal K n z p = (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1 := rfl
/-- 由equivOfCardEq构造freeChooseBasisIndex_2。 -/
private def freeChooseBasisIndex_2 : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ index K :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := K), Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K)])
/-- 由stdBasis构造matrixIndex。 -/
private def matrixIndex : Matrix (index K) (index K) ℝ :=
  (mixedEmbedding.stdBasis K).toMatrix ((latticeBasis K).reindex (freeChooseBasisIndex_2 K))
/-- 改写后证明matrixIndex恒等式。 -/
private theorem matrixIndexDet :
    |(matrixIndex K).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis K).reindex (freeChooseBasisIndex_2 K))
    volume (mixedEmbedding.stdBasis K)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [matrixIndex, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]
/-- 由线性关系推出matrixIndex非零。 -/
private theorem matrixIndexNeZero : (matrixIndex K).det ≠ 0 := by
  intro h
  have h1 := matrixIndexDet K
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr K : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := K))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith
/-- 由mvPolyIdeal构造indexAux_2。 -/
private def indexAux_2 (p : index K × Fin n) : index K × Fin n → ℝ :=
  mvPolyIdeal K n (Pi.single p.2 (integralBasis K ((freeChooseBasisIndex_2 K).symm p.1)))
/-- 分情形证明Matrix.of恒等式。 -/
private theorem matrixEqMatrixIndex :
    Matrix.of (indexAux_2 K n) = (matrixIndex K)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, indexAux_2, mixedEmbeddingEq, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, matrixIndex, Module.Basis.toMatrix_apply, Module.Basis.reindex_apply,
    latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]
/-- 改写后证明Matrix.of恒等式。 -/
private theorem matrixEqMatrixIndex_2 : (Matrix.of (indexAux_2 K n)).det = (matrixIndex K).det ^ n := by
  rw [matrixEqMatrixIndex, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]
/-- 由Pi.basisFun构造basisIndex。 -/
private def basisIndex : Module.Basis (index K × Fin n) ℝ (index K × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (indexAux_2 K n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, matrixEqMatrixIndex_2]
      exact (pow_ne_zero _ (matrixIndexNeZero K)).isUnit)))
/-- 改写后证明basisIndex恒等式。 -/
private theorem basisIndexEqIndex (p : index K × Fin n) : basisIndex K n p = indexAux_2 K n p := by
  rw [basisIndex, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (indexAux_2 K n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp
/-- 用外延性验证ZLattice.covolume恒等式。 -/
private theorem zLatticeEqMatrixIndex :
    ZLattice.covolume (Submodule.span ℤ (Set.range (basisIndex K n))) = |(matrixIndex K).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (basisIndex K n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(basisIndex K n) = Matrix.of (indexAux_2 K n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, basisIndexEqIndex]
  rw [h, matrixEqMatrixIndex_2, abs_pow]
/-- 由mvPolyIdeal构造indexAux_3。 -/
private def indexAux_3 : (Fin n → 𝓞 K) →ₗ[ℤ] (index K × Fin n → ℝ) :=
  ((mvPolyIdeal K n).comp ((algebraMap (𝓞 K) K).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
/-- 由定义得indexAux_3恒等式。 -/
private theorem indexEqAlgebraMap (y : Fin n → 𝓞 K) :
    indexAux_3 K n y = mvPolyIdeal K n fun k => algebraMap (𝓞 K) K (y k) := rfl
/-- 逐点验证Function.Injective。 -/
private theorem injectiveIndex_2 : Function.Injective (indexAux_3 K n) := by
  refine (injective_iff_map_eq_zero (indexAux_3 K n)).2 fun y hy => ?_
  funext k
  have hMatGt2 : mixedEmbedding K (algebraMap (𝓞 K) K (y k)) = 0 := by
    apply (mixedEmbedding.stdBasis K).repr.injective
    ext τ
    have := congrFun hy (τ, k)
    simpa [indexEqAlgebraMap, mixedEmbeddingEq] using this
  have h0 : algebraMap (𝓞 K) K (y k) = 0 := by
    rwa [map_eq_zero_iff _ (mixedEmbedding K).injective] at hMatGt2
  exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).1 h0
/-- 分情形证明algebraMap恒等式。 -/
private theorem singleEq_50 (k : Fin n) (x : 𝓞 K) :
    (fun j => algebraMap (𝓞 K) K ((Pi.single k x : Fin n → 𝓞 K) j)) =
      Pi.single k (algebraMap (𝓞 K) K x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]
/-- 改写后证明LinearMap.range恒等式。 -/
private theorem linearMapEqSubmod :
    LinearMap.range (indexAux_3 K n) = Submodule.span ℤ (Set.range (basisIndex K n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let subAux_39 := Pi.basis fun _ : Fin n => RingOfIntegers.basis K
    rw [← subAux_39.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(freeChooseBasisIndex_2 K q.2, q.1), ?_⟩)
    rw [basisIndexEqIndex, indexAux_2, indexEqAlgebraMap, Pi.basis_apply, singleEq_50,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis K ((freeChooseBasisIndex_2 K).symm p.1)), ?_⟩
    rw [basisIndexEqIndex, indexAux_2, indexEqAlgebraMap, singleEq_50, integralBasis_apply]
end EtaleCoordinates_2
section stdBasisAux
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 逐点定义matrixAux_600。 -/
private def matrixAux_600 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    Matrix (Fin n) (Fin n) (𝓞 K) :=
  Matrix.of fun i j => ⟨M i j, hM i j⟩
/-- 用外延性验证matrixAux_600恒等式。 -/
private theorem matrixEqM_3 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    (matrixAux_600 M hM).map (algebraMap (𝓞 K) K) = M := by
  ext i j
  rfl
/-- 由Ideal.Quotient.mk构造maximalIdealAsIdeal_2。 -/
private def maximalIdealAsIdeal_2 (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (Fin n → 𝓞 K) →+ ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) where
  toFun z p := Ideal.Quotient.mk _ ((matrixAux_600 (A.fin p.1.1) (hA p.1.1 p.1.2) *ᵥ z) p.2)
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp [Matrix.mulVec_add]
/-- 改写后证明algebraMap的上界。 -/
private theorem maxBound_21 (v : FinitePlace K) (y : 𝓞 K) (a : ℕ)
    (hy : y ∈ v.maximalIdeal.asIdeal ^ a) :
    v (algebraMap (𝓞 K) K y) ≤ idealAbsNorm_2 v ^ (-(a : ℤ)) := by
  have he : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int]
  have h1 : v.maximalIdeal.intValuation y ≤ WithZero.exp (-(a : ℤ)) :=
    (v.maximalIdeal.intValuation_le_pow_iff_mem y a).2 hy
  have h2 := (WithZeroMulInt.toNNReal_strictMono he).monotone h1
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp] at h2
  unfold idealAbsNorm_2
  exact_mod_cast h2
/-- 改写后证明属于weierstrassPE。 -/
private theorem algebraMapMembership_22 (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) (z : Fin n → 𝓞 K)
    (hz : z ∈ (maximalIdealAsIdeal_2 A a hA).ker) : (fun k => algebraMap (𝓞 K) K (z k)) ∈ weierstrassPE A a := by
  refine ⟨fun j => RingOfIntegers.isIntegral_coe (z j), fun v hvAux i => ?_⟩
  have h := congrFun ((maximalIdealAsIdeal_2 A a hA).mem_ker.1 hz) ⟨⟨v, hvAux⟩, i⟩
  simp only [maximalIdealAsIdeal_2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h
  have hmem : (matrixAux_600 (A.fin v) (hA v hvAux) *ᵥ z) i ∈ v.maximalIdeal.asIdeal ^ a v i :=
    Ideal.Quotient.eq_zero_iff_mem.1 h
  have algMap147 : (A.fin v *ᵥ fun k => algebraMap (𝓞 K) K (z k)) i =
      algebraMap (𝓞 K) K ((matrixAux_600 (A.fin v) (hA v hvAux) *ᵥ z) i) := by
    rw [RingHom.map_mulVec, matrixEqM_3]
    rfl
  rw [algMap147]
  exact maxBound_21 v _ _ hmem
/-- 改写后证明基数恒等式。 -/
private theorem cardEqIdeal_2 (v : FinitePlace K) (e : ℕ) :
    Nat.card (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) = Ideal.absNorm v.maximalIdeal.asIdeal ^ e := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]
/-- 改写后证明Finite。 -/
private theorem maximalIdealAsIdeal_3 (v : FinitePlace K) (e : ℕ) :
    Finite (𝓞 K ⧸ v.maximalIdeal.asIdeal ^ e) :=
  Nat.finite_of_card_ne_zero (by
    rw [cardEqIdeal_2]
    exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp v.maximalIdeal.ne_bot))
/-- 逐步推得hA的上界。 -/
private theorem kerLeIdeal (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (maximalIdealAsIdeal_2 A a hA).ker.index ≤ ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => maximalIdealAsIdeal_3 _ _
  rw [AddSubgroup.index_ker]
  calc Nat.card (maximalIdealAsIdeal_2 A a hA).range ≤
        Nat.card ((p : A.T × Fin n) → 𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = ∏ p : A.T × Fin n, Ideal.absNorm p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2 := by
        rw [Nat.card_pi]
        exact prod_congr rfl fun p _ => cardEqIdeal_2 _ _
    _ = ∏ v ∈ A.T, ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i := by
        rw [Fintype.prod_prod_type]
        exact prod_coe_sort A.T fun v => ∏ i, Ideal.absNorm v.maximalIdeal.asIdeal ^ a v i
/-- 改写后证明hA非零。 -/
private theorem kerNeZero (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    (maximalIdealAsIdeal_2 A a hA).ker.index ≠ 0 := by
  have hfin : ∀ p : A.T × Fin n, Finite (𝓞 K ⧸ p.1.1.maximalIdeal.asIdeal ^ a p.1.1 p.2) :=
    fun p => maximalIdealAsIdeal_3 _ _
  rw [AddSubgroup.index_ker]
  have : Finite (maximalIdealAsIdeal_2 A a hA).range := Finite.of_injective _ Subtype.val_injective
  exact Nat.card_pos.ne'
/-- 用外延性验证所需的L存在。 -/
theorem discreteTopologyLeSqrt (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (hA : ∀ v ∈ A.T, ∀ i j, IsIntegral ℤ (A.fin v i j)) :
    ∃ L : Submodule ℤ (index K × Fin n → ℝ), ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
      (∀ y ∈ L, ∃ z ∈ weierstrassPE A a, y = mvPolyIdeal K n z) ∧
      ZLattice.covolume L ≤
        (∏ v ∈ A.T, ∏ i, idealAbsNorm_2 v ^ a v i) * Real.sqrt |(discr K : ℝ)| ^ n := by
  set L₂ := Submodule.span ℤ (Set.range (basisIndex K n)) with hL₂
  set Λ₀ := (maximalIdealAsIdeal_2 A a hA).ker with hRestrictScalarsEqBy
  set L₁ := Λ₀.toIntSubmodule.map (indexAux_3 K n) with hL₁
  have hle : L₁ ≤ L₂ := by
    rw [hL₁, hL₂, ← linearMapEqSubmod]
    exact LinearMap.map_le_range
  haveI hd : DiscreteTopology L₁ := DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
    (Submodule.inclusion_injective hle)
  have hidx := kerNeZero A a hA
  haveI hz : IsZLattice ℝ L₁ := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₂ : Set (index K × Fin n → ℝ)) = ⊤)]
    refine Submodule.span_le.2 fun x hx => ?_
    have hx' : x ∈ LinearMap.range (indexAux_3 K n) := by rw [linearMapEqSubmod]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    have hmem : (Λ₀.index : ℝ) • indexAux_3 K n y ∈
        Submodule.span ℝ (L₁ : Set (index K × Fin n → ℝ)) := by
      apply Submodule.subset_span
      refine Submodule.mem_map.2 ⟨Λ₀.index • y, Λ₀.nsmul_index_mem y, ?_⟩
      rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    have h2 := Submodule.smul_mem _ ((Λ₀.index : ℝ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hidx), one_smul] at h2⟩
  refine ⟨L₁, hd, hz, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨_, algebraMapMembership_22 A a hA x hx, indexEqAlgebraMap K n x⟩
  · have hrel : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = Λ₀.index := by
      have h2 : L₂.toAddSubgroup = (⊤ : AddSubgroup (Fin n → 𝓞 K)).map
          (indexAux_3 K n).toAddMonoidHom := by
        rw [hL₂, ← linearMapEqSubmod]
        ext x
        simp [LinearMap.mem_range]
      rw [h2]
      show (Λ₀.map (indexAux_3 K n).toAddMonoidHom).relIndex _ = _
      rw [AddSubgroup.relIndex_map_map_of_injective _ _ (injectiveIndex_2 K n),
        AddSubgroup.relIndex_top_right]
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ hle
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L₂ volume).ne'] at hcov
    rw [hcov, hL₂, zLatticeEqMatrixIndex, matrixIndexDet]
    have hIndexEqBy_2 : (Λ₀.index : ℝ) ≤ ∏ v ∈ A.T, ∏ i, idealAbsNorm_2 v ^ a v i := by
      have := kerLeIdeal A a hA
      unfold idealAbsNorm_2
      exact_mod_cast this
    have hD : ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|) ^ n ≤
        Real.sqrt |(discr K : ℝ)| ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul hIndexEqBy_2 hD (by positivity)
      (prod_nonneg fun v _ => prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
end stdBasisAux
end Arithmetic.Roth.Subspace
end
end
