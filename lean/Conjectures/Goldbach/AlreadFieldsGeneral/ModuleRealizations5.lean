import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M25169 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open NumberField Module Arithmetic.modularCard Arithmetic.AdditivePointCond_2 Arithmetic.AdditivePointCond_2.PlaceSubmCond
open scoped nonZeroDivisors
namespace ArithAllDegreesFormCond_61
variable {F : Type} {ζ : Type} [Fintype ζ]
/-- 取intCoeff为∏ i, max (f (z i)) 1。 -/
def intCoeff (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1
omit [Fintype ζ] in
/-- 由prod_induction推出乘积至少为一。 -/
theorem oneLeMax_3 (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _
/-- 由oneLeMax_3推出intCoeff至少为一。 -/
theorem oneBound_179 (f : F → ℝ) (z : ζ → F) : 1 ≤ intCoeff f z := oneLeMax_3 _ f z
/-- 由trans_le推出intCoeff为正。 -/
theorem valuePos_132 (f : F → ℝ) (z : ζ → F) : 0 < intCoeff f z := one_pos.trans_le (oneBound_179 f z)
/-- 逐步推得intCoeff的上界。 -/
theorem mulProdEraseMemUnivLe (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ intCoeff f z := by
  classical
  rw [intCoeff, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (oneLeMax_3 _ f z)
/-- 由prod_eq_one推出intCoeff为一。 -/
theorem oneEq_188 {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : intCoeff f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)
/-- 由Real.log_prod推出对数恒等式。 -/
theorem logEq_124 (f : F → ℝ) (z : ζ → F) : Real.log (intCoeff f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'
/-- 改写后证明y.posLog恒等式。 -/
theorem posLogEqLog_3 {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]
variable [Field F] [NumberField F]
/-- 以求和定义kindAux。 -/
def kindAux (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat
/-- 改写后证明幂恒等式。 -/
theorem toNatEqMax_2 {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]
/-- 分情形证明幂恒等式。 -/
theorem powEq_335 (z : ζ → F) (v : FinitePlace F) :
    idealAbsNorm_6 v ^ kindAux z v = intCoeff v z := by
  rw [kindAux, ← Finset.prod_pow_eq_pow_sum, intCoeff]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [toNatEqMax_2 (NumberFieldFinitePlaceCond_18.oneStrictBound_16 v), ← NumberFieldFinitePlaceCond_18.idealEq_11 v hz]
/-- 用反证法证明kindAux为零。 -/
theorem valueEqZero_600 {z : ζ → F} {v : FinitePlace F} (h : intCoeff v z = 1) :
    kindAux z v = 0 := by
  by_contra hNeA
  have := one_lt_pow₀ (NumberFieldFinitePlaceCond_18.oneStrictBound_16 v) hNeA
  rw [powEq_335, h] at this
  exact lt_irrefl _ this
/-- 用反证法证明所需的T存在。 -/
theorem valuationDistinct_4 (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v hvAux => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at hvAux
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v hvAux => ne_of_gt hvAux
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v hvAux i => ?_⟩
  by_contra h
  exact hvAux ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))
/-- 用反证法证明所需的y存在。 -/
theorem normEqLog {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [NumberFieldFinitePlaceCond_18.heightOneSpectrumIff one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have hvAux := h (FinitePlace.mk v)
    rw [NumberFieldFinitePlaceCond_18.idealEq_11 _ hx, FinitePlace.maximalIdeal_mk] at hvAux
    by_contra hlt
    have := one_lt_zpow₀ (NumberFieldFinitePlaceCond_18.oneStrictBound_16 (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩
/-- 改写后证明共轭绝对值的上界。 -/
theorem normLeHeight {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 改写后证明localHeight的上界。 -/
theorem logBound_127 {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    localHeight x ≤ ν := by
  rw [localHeight, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (normLeHeight (Real.exp_pos ν).le h))
/-- 改写后证明所需的n存在。 -/
theorem existsNumberFieldValuationEq {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * intCoeff v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * intCoeff w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ localHeight n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        localHeight (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (oneBound_179 v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := normEqLog hfin
  have hfin' : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (mulProdEraseMemUnivLe v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => normEqLog (hfin' i)
  refine ⟨n, m, ?_, hn, logBound_127 hν fun w => ?_, fun i => ⟨by rw [hm, hn], logBound_127 hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (oneBound_179 w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (mulProdEraseMemUnivLe w z i) (by positivity)).trans (hw w)
/-- 改写后证明所需的u存在。 -/
theorem uNeIdeal (hB : NumberFieldFractionalIdealCond) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * finrankExp F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h
/-- 由线性关系推出两项非零。 -/
theorem uNeZero_2 {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]
/-- 整理多项式得对数恒等式。 -/
theorem infinitePlaceEqFinrank_9 (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (intCoeff w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (intCoeff w z) := by
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← hmult, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring
omit [NumberField F] in
/-- 清分母后证明乘积的上界。 -/
theorem mulLeExp_8 {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (intCoeff w z))) (hc : c ≤ ν - Real.log M) : x * intCoeff w z ≤
        Real.exp ν := by
  have he := valuePos_132 w z
  calc x * intCoeff w z ≤ M * Real.exp (c - Real.log (intCoeff w z)) * intCoeff w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)
/-- 改写后证明logRootDiscriminant非负。 -/
theorem valueNonneg_11 : 0 ≤ logRootDiscriminant F := by
  rw [logRootDiscriminant]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_241 : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith
/-- 改写后证明维数为正。 -/
theorem valuePos_38 : 0 < finrankExp F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [finrankExp]
  positivity
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeMul_13 : Real.log (3 * finrankExp F) ≤ 2 * cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := valueNonneg_11 (F := F)
  have hd0Aux : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * finrankExp F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + logRootDiscriminant F := by
    rw [finrankExp, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 hd0Aux),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, cfAux_2]
  nlinarith [logBound_241, mul_nonneg hl hr]
end ArithAllDegreesFormCond_61
open ArithAllDegreesFormCond_61 in
/-- 用反证法证明该结论。 -/
theorem valuationDistinctOneEq : ArithAllDegreesFormCond_61 := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := valuationDistinct_4 z
  have hexc : ∀ v ∉ T, intCoeff (⇑v) z = 1 := fun v hvAux => oneEq_188 (hT v hvAux)
  have hsupp : (Function.support fun v : FinitePlace F => (kindAux z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v hvAux => ?_
    by_contra h
    exact hvAux (by simp [valueEqZero_600 (hexc v h)])
  obtain ⟨I, hIdealIff, hKindHsupp⟩ := hcountFractionalIdeal F (fun v => (kindAux z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * intCoeff v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ idealAbsNorm_6 v ^ (-(kindAux z v : ℤ)) := (hIdealIff a).1 ha v
    rw [zpow_neg, zpow_natCast, powEq_335] at h
    calc v a * intCoeff v z ≤ (intCoeff v z)⁻¹ * intCoeff v z :=
          mul_le_mul_of_nonneg_right h (valuePos_132 _ _).le
      _ = 1 := inv_mul_cancel₀ (valuePos_132 _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have hA0Core : 0 < A := by rw [hA, hKindHsupp]; exact Real.exp_pos _
  have hLogLeAdd_3 : Real.log A = ∑ v ∈ T, Real.log (intCoeff v z) := by
    rw [hA, hKindHsupp, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, powEq_335]
    · intro v hvAux
      by_contra h
      exact hvAux (by simp [valueEqZero_600 (hexc v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (intCoeff w z) :=
      ⟨_, rfl⟩
  have carrier15 : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [hLogLeAdd_3, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => posLogEqLog_3 (by positivity)
      · intro v hvAux
        by_contra h
        exact hvAux (by
          show (v (z i)).posLog = 0
          rw [posLogEqLog_3 (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [posLogEqLog_3 (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, logEq_124, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < finrankExp F := valuePos_38
  have h3μ : 0 < 3 * finrankExp F := by positivity
  have hcov := logLeMul_13 (F := F)
  have absoluteValueAux_13 : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * finrankExp F)) := by
    rw [← carrier15]
    have hsum : ∑ i, AbcStatement.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [AbcStatement.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * finrankExp F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have real32 : 0 ≤ ν := by
    have hfe : 0 ≤ cfAux_2 F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [cfAux_2]
      linarith [valueNonneg_11 (F := F)]
    have hFinrankEq : 0 ≤ ∑ i, AbcStatement.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have hLogEqDivLeIff_2 : c₀ ≤ ν - Real.log (3 * finrankExp F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have hInfinitePlaceEqLog : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (intCoeff w z)) = Real.log A := by
    rw [infinitePlaceEqFinrank_9, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, hLogAux_12, minimalPeriodA⟩ := uNeIdeal hB I (fun w => c₀ - Real.log (intCoeff w z))
    (by rw [← hA, hInfinitePlaceEqLog, Real.exp_log hA0Core])
  have hMulPosDistinct_2 : u₀ ≠ 0 := uNeZero_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (minimalPeriodA w).1
  obtain ⟨n₀, m₀, hFractionalIdeal_6, hn₀, hl₀, hm₀⟩ := existsNumberFieldValuationEq hmem hLogAux_12 hMulPosDistinct_2 real32 fun w =>
    mulLeExp_8 h3μ (minimalPeriodA w).2 hLogEqDivLeIff_2
  obtain ⟨u₁, hLogFinrankExp, hu₁⟩ := uNeIdeal hB I
      (fun w => ν - Real.log (3 * finrankExp F) - Real.log (intCoeff w z))
    (by
      rw [← hA, infinitePlaceEqFinrank_9, ← hP, ← Real.exp_log hA0Core]
      exact Real.exp_le_exp.2 (by linarith))
  have hMulPosDistinct : u₁ ≠ 0 := uNeZero_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, hAddValuation, hn₁, hl₁, hm₁⟩ := existsNumberFieldValuationEq hmem hLogFinrankExp hMulPosDistinct real32 fun w =>
    mulLeExp_8 h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨hFractionalIdeal_6, hl₀, hm₀⟩
    · exact ⟨hAddValuation, hl₁, hm₁⟩
  · intro v hvAux
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [oneEq_188 hvAux, Real.log_one, sub_zero] at h
    have hpos : 0 < finrankExp F * Real.exp (ν - Real.log (3 * finrankExp F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have diffExp := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at diffExp
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        logBound_241
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr hMulPosDistinct_2
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport hMulPosDistinct_2).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v hvAux; simp [hvAux]
    have hTU : T ⊆ U := by rw [hU]; intro v hvAux; simp [hvAux]
    have hprodA : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one hMulPosDistinct_2
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v hvAux => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hvAux)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr hMulPosDistinct_2).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hMulPosDistinct_2).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have hexcU : ∑ v ∈ U, Real.log (intCoeff v z) = Real.log A := by
      rw [hLogLeAdd_3]
      refine (Finset.sum_subset hTU fun v _ hvAux => ?_).symm
      rw [hexc v hvAux, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * finrankExp F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * finrankExp F) + c₀) - Real.log (intCoeff w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (minimalPeriodA w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr hMulPosDistinct_2) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * finrankExp F) + Real.log A := by
            rw [infinitePlaceEqFinrank_9, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * intCoeff v z) := by
          refine Finset.sum_congr rfl fun v hvAux => ?_
          rw [oneEq_188 (hS v hvAux), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * intCoeff v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (valuePos_132 _ _)).le
              (hmem u₀ hLogAux_12 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (intCoeff v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (valuePos_132 _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * cfAux_2 F) := by
          rw [hprodA, hexcU, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
end
end

/- P.M37724 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCore Arithmetic.V.TaylorExpansionCore
  Arithmetic.V.TaylorExpansionCore.EvalAddOfSqEqZeroIdeals Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
/-- 用反证法证明所需的ρ存在。 -/
private theorem monomialEqWittVector (hfix : PrimeMvPolyCond) (hlift : PolyMonicCond_2)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : AevalCondIsUnitCond 𝓜 I) (hC : AevalCondIsUnitCond_2 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : AevalCond_2 I c) :
    ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (univSup_7 𝓜 * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
        (v : Pt p Φ A), IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧
          ∀ f, rowAux n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, ringHomEqMatrix, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set hDifferentiableAtEqBy := dep4 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have hNatDegreeLeG : Monotone hDifferentiableAtEqBy.F := WVD.monotoneMvP _
  set v₀ : Pt p Φ (MatCoeffCarrier K (m + 1) Φ) := aevalId p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (MatCoeffCarrier K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (MatCoeffCarrier K (m + 1) Φ)) (c g) with wittVectorAlgebraMap_4
  have hv₀ : ∀ f, v₀ f ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun f =>
    (depMem3 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).ofeqA
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun g =>
    monotoneWittVector_2 hNatDegreeLeG m zero_le_one (WVD.AnalyticAtH.coeffEqSupp (S := MatCoeffCarrier K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun i => hv₀ _
  have cardAux_129 : v₀ fa - v₀ fa' ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hcoefCore : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ)),
      N ∈ (mvPolyAux_29 (wittVector_33 hDifferentiableAtEqBy m) (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) →
        ∀ a, WVD.AnalyticAtH hDifferentiableAtEqBy (maxSupportSup 𝓜) m (N.coeff a) := fun N hN a => by
    have := (mvPolyIffCoeff _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolyAux_144 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ ringHomEqMatrix)) hNatDegreeLeG
    (fun _ => hcoefCore _ (mvPolyMembership_11 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ cardAux_129
      (hv₀ ringHomEqMatrix)))
    (fun _ a ha => mvPolyMembership_10 𝓜 _ _ _ _ a ha)
  obtain ⟨η', existsCongr⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolyAux_152 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) hNatDegreeLeG
    (fun _ => hcoefCore _ (mvPolyMembership_9 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => mvPolyMembership_8 𝓜 _ _ _ a ha)
  set isUnitAux_125 := aevalId p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) with aevalEq_911
  set toAffinePoint_15 : WittVector p (MatCoeffCarrier K (m + 1) Φ) →+*
      WittVector p (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with hWittVectorEqToRingHom
  set ρ : Pt p Φ (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => matZMod 𝓜 (toAffinePoint_15 ∘ c₀)
    (fun i => toAffinePoint_15 (v₀ (𝓜.fr 𝓜.root i))) (toAffinePoint_15 (v₀ fa - v₀ fa')) (toAffinePoint_15 (v₀ fb)) (toAffinePoint_15 ∘ v₀) isUnitAux_125
    (η ()) (η' ()) f
    with faAux_2
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := mvPolyAux_29 hDifferentiableAtEqBy (EvalAddOfSqEqZeroIdeals.depAux_2 p : inrE (fun _ : Fin s => m + 1) → ℕ) (2 * (maxSupportSup 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := monotoneMvPoly_2 hNatDegreeLeG _ _
    have hC' : ∀ {w γ'}, w ∈ (wittVector_33 hDifferentiableAtEqBy m).F γ' → toAffinePoint_15 w ∈ (wittVector_33 Ψ m).F γ' := fun hw j hj => by
      change (toAffinePoint_15 _).coeff j ∈ Ψ.F _
      rw [hWittVectorEqToRingHom, WittVector.map_coeff]; exact mvPolyMembership_4 _ _ (hw j hj)
    have hWittVectorEq_6 : ∀ i, isUnitAux_125 i ∈ (wittVector_33 Ψ m).F 0 := fun i j hj => by
      have h : (isUnitAux_125 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [aevalEq_911, aevalId, hj]
      change (isUnitAux_125 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact mvPolyMembership_3 hNatDegreeLeG _ (by positivity) _
    have hFaAux_2 : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ hDifferentiableAtEqBy.F (2 * (maxSupportSup 𝓜 : ℤ) * ∑ k, (domDeg p J k : ℤ))) →
          ζ () ∈ (wittVector_33 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (domDeg p J k : ℤ)) = (Finsupp.weight (EvalAddOfSqEqZeroIdeals.depAux_2 p) J : ℤ) := by
        rw [← sumEqFinsupp, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have hWittVectorEq_7 : ∀ f, ρ f ∈ (wittVector_33 Ψ m).F (1 + (supportSup_3 (𝓜.el f) + 1)) := fun f =>
      matrixZModMemSupportSup 𝓜 (wittVector_33 Ψ m) (monotoneWittVector_2 hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' cardAux_129)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) hWittVectorEq_6 (hFaAux_2 η fun j hj => (hη () j hj).2.1)
        (hFaAux_2 η' fun j hj => (existsCongr () j hj).2.1) f
    set G := depAux_28 p (MatCoeffCarrier K (m + 1) Φ) (Fin s) (m + 1) with circleMapAux_7
    have htop : ∀ w, w ∈ (wittVector_33 (p := p) G m).F 0 := fun w j _ => by
      simpa using pMemDep_2 (w.coeff j)
    set idealWittVector_3 := idealAux_14 (wittVector_33 G m) htop (-1)
    have hIntegerEq_2 : ∀ i, isUnitAux_125 i ∈ idealWittVector_3 := fun i j hj => aevalEqMemDep_2 i hj
    have hFaAux : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ idealWittVector_3 := fun ζ h j hj => pMemDep_3 (h j hj)
    have hMulEqMulMem : ∀ f, ρ f ∈ idealWittVector_3 := fun f => matrixZModMemI 𝓜 idealWittVector_3 _ _ _ _ _ hIntegerEq_2
      (hFaAux η fun j hj => (hη () j hj).1) (hFaAux η' fun j hj => (existsCongr () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (EvalAddOfSqEqZeroIdeals.depAux_2 p) a := by
      have h1 := hMulEqMulMem f j hj'
      have h2 : (ρ f).coeff j ∈ (WVD.mvP14 (MatCoeffCarrier K (m + 1) Φ) fun v : inrE (fun _ : Fin s => m + 1) =>
          -(EvalAddOfSqEqZeroIdeals.depAux_2 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [circleMapAux_7, depAux_28] using h1
      exact (WVD.mvPolyIff_3).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hJA : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hJA]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (EvalAddOfSqEqZeroIdeals.depAux_2 p) J : ℤ) := by
        exact_mod_cast hG J hJA
      have hjd : (supportSup_3 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => supportSup_3 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          hDifferentiableAtEqBy.F ((univSup_7 𝓜 * Finsupp.weight (EvalAddOfSqEqZeroIdeals.depAux_2 p) J : ℕ) : ℤ) := by
        refine hNatDegreeLeG ?_ (hWittVectorEq_7 f j hj' J)
        push_cast at hw ⊢
        simp only [univSup_7]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (supportSup_3 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (supportSup_3 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (EvalAddOfSqEqZeroIdeals.depAux_2 p) J : ℤ))
        nlinarith
      have hValuationEqBy_2 := (WVD.mvPolyIffPolyCond (w := dep3 p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [smDep, mem_restrictSupport_iff]
      intro a ha
      have h1 := hValuationEqBy_2 a (Finset.mem_coe.1 ha)
      have h2 := finsuppEqPow (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := powEqFinsupp (p := p) J
      have hind : valLtOne2 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [valLtOne2]
      rw [hind] at h2
      change idlEqP p 1 a ≤ (univSup_7 𝓜 : ℝ) * idlEqP p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (dep3 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          univSup_7 𝓜 * (Finsupp.weight (EvalAddOfSqEqZeroIdeals.depAux_2 p) J : ℝ) := by exact_mod_cast h1
      have h5 : idlEqP p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((univSup_7 𝓜 : ℝ) * idlEqP p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set isAdicCompleteIdeal_2 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hCNotMemAdjoin
    set aevalEqEval_4 : MatCoeffCarrier K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with hMulEqMapMul_3
    set E : (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom aevalEqEval_4 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hsatAux : AevalCond_2 I isAdicCompleteIdeal_2 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hH (WittVector p A) isAdicCompleteIdeal_2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    obtain ⟨hPowEqMulLeMulOfNonnegRight, hb, he⟩ := hC (WittVector p A) isAdicCompleteIdeal_2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (toAffinePoint_15 w) = WittVector.map aevalEqEval_4 w := fun w =>
      WittVector.ext fun j => by simp [hE, hWittVectorEqToRingHom, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map aevalEqEval_4 (c₀ g) = isAdicCompleteIdeal_2 g := fun g =>
      WittVector.ext fun j => by simp [wittVectorAlgebraMap_4, hCNotMemAdjoin, hMulEqMapMul_3, WittVector.map_coeff]
    have s3A : ∀ f, tr (WittVector.map aevalEqEval_4 (v₀ f)) = tr (v f) := fun f =>
      wittVecE2 (K := K) (dep := fun _ : Φ => m + 1) v f
    have s4A : ∀ i, tr (WittVector.map E (isUnitAux_125 i)) = tr (ε i) := fun i =>
      wittVectorEq_10 aevalEqEval_4 ε i
    have synthInstanceCheckSynthOrder : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, hPowEqMulLeMulOfNonnegRight]
    have hkill : ∀ P ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hJA => ?_
      have hdegAux : (t : ℝ) ≤ idlEqP p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hJA)
      have h0 := hε J hdegAux
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have isNilpotentAux_21 : ∀ x : inrE (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      isNilpotentCoeff (K := K) ε hε
    have hSupportDistinct : ∀ P : psIdl (MatCoeffCarrier K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hspanA : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (isNilpotentAux_21 x)
      exact mem_nilradical.1 (hle hspanA)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have isNilpotentCoeff_2 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine hSupportDistinct _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hd0Aux : idlEqP p 1 (0 : ProjH fun _ : Fin s => m + 1) = 0 := by simp [idlEqP]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hd0Aux] at h
      linarith
    have hSubmMatrixEqBy : ∀ (ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitAux_125) N).coeff j ∈ smDep3 p _ (MatCoeffCarrier K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp toAffinePoint_15)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ isUnitAux_125 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitAux_125) N)) = tr 0 :=
          WVD.wittIffCoeff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hkill _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have algebraMapAux_165 : tr (WittVector.map E (η ())) = tr (-v ringHomEqMatrix * (evalOver isAdicCompleteIdeal_2 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - evalOver isAdicCompleteIdeal_2 T Θ 𝓜.W -
        evalOver isAdicCompleteIdeal_2 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [hSubmMatrixEqBy η _ fun j hj => (hη () j hj).2.2, evalEqMatrix_2]
      simp only [map_mul, map_neg, map_sub, map_add, elimEq, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp, synthInstanceCheckSynthOrder]
    have hWittVectorEqDerivation : tr (WittVector.map E (η' ())) = tr (-v fb * (evalAt isAdicCompleteIdeal_2 (fun i => T i + ε i) 𝓜.dl -
        evalAt isAdicCompleteIdeal_2 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [hSubmMatrixEqBy η' _ fun j hj => (existsCongr () j hj).2.2, evalEqDerivation_2]
      simp only [map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp]
    have hMem_27 : ∀ f, tr (WittVector.map E (ρ f)) = tr (matZMod 𝓜 isAdicCompleteIdeal_2 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [faAux_2, matrixZModEq_7, Function.comp_def, s1, s2, s3A, s4A, oneLeExpExp, map_sub, synthInstanceCheckSynthOrder]
    obtain ⟨carrierA, v', hP', hEqCore⟩ := existsWittVectorIsPoint 𝓜 hlift m fb ringHomEqMatrix hP hinv hb he
      (fun i => isNilpotentAux_21 ⟨(i, 0), Nat.succ_pos m⟩) isNilpotentCoeff_2 algebraMapAux_165 hWittVectorEqDerivation
    refine ⟨carrierA, v', hP', fun f => ?_⟩
    have h := hEqCore f
    rw [addIffWittVector] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, hMem_27]
/-- 由整数约束推出supportSup_3的上界。 -/
private theorem mulBoundAux_67 {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : PolyDegreeBound g a) : supportSup_3 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega
/-- 由整数约束推出supportSup_3的上界。 -/
private theorem polynomialLeMul_2 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : PolyDegreeBound g a) :
    supportSup_3 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hNeA : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hNeA
    have h3 := h.1
    omega
/-- 由整数约束推出univSup_7的上界。 -/
private theorem addBound_97 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : BinGauss γ s Φ B} (h : CardBoundedDegreeCond g 𝓜) : univSup_7 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, hOneEq_13, -⟩ := h
  have he : Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => mulBoundAux_67 (hOneEq_13 f)
  have hf : maxSupportSup 𝓜 ≤ 2 * g + 2 := by
    have := mulBoundAux_67 hW
    have := polynomialLeMul_2 hW
    have := hdl.1
    simp only [maxSupportSup]
    omega
  simp only [univSup_7]
  omega
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_89 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := hG
  have toIntegerAux : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hcastAux b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (toIntegerAux b)
  have hPowEqHmono : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have aevalEqEvalEval : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := aevalEqEvalEval
    _ ≤ G g := toIntegerAux g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hPowEqHmono
    _ ≤ G' g := hitAux g
/-- 由G'推出ModelIdealCond。 -/
theorem HeightResidueShortCoversData.addBoundNatDegree : IntermediateFieldSubmMatrixData ModelIdealCond := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨univSup_7 𝓜, (addBound_97 hB).trans (addBound_89 hG g),
    monomialEqWittVector hsuppWittVector PolyMonicCond_2.natDegreeAux 𝓜 I hH hC⟩
end Arithmetic.V.SubIffFam
end
end
end

/- P.M36765 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace ArithAllDegreesFormCond_65
/-- 逐步推得Algebra.norm。 -/
theorem normDivisibility_2 {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hNeA : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ hNeA)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by
          rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx
/-- 由线性关系推出商的上界。 -/
theorem subLeLog_4 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ}
    {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith
/-- 用反证法证明对数的上界。 -/
theorem logBound_309 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ normFinrank (s - (c : 𝓞 F)) ∧ normFinrank (s - (c : 𝓞 F)) ≤
        Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F,
      w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => subLeLog_4 w h1 h2 hs
  have hpowA : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← hpowA]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤
      (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← hpowA]
    gcongr with w
    linarith [(hb w).2]
  unfold normFinrank Arithmetic.intHt
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity)
        (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
/-- 由2推出radius的上界。 -/
theorem filterLeB {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y ≤ R :=
  (suppMonomialIff.2 hy).exComputableCase.filterLeB R.cast_nonneg A.mass.le
/-- 由L2F.rBd2推出radius的上界。 -/
theorem rBd2 {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y.negShift ≤ R :=
  (L2F.rBd2 (L := A.M.Sub Unit) A.mass y).trans (filterLeB hy)
/-- 由sqEqNonnegLe推出y.mom1的上界。 -/
theorem rBd5 {A : SmMask} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : |y.mom1| ≤ R :=
  (L2F.sqEqNonnegLe (L := A.M.Sub Unit) A.mass y).trans (filterLeB hy)
/-- 由线性关系推出和式的上界。 -/
theorem sumBound_129 {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L)
    (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith
/-- 由多项式不等式推出属于Finset.range。 -/
theorem logBd9 (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K),
        logFinrank_10 F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * lamBinEnt (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with starAux_9
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have hmgCore : 0 ≤ lamBinEnt (4 * K + 1) := by
    unfold lamBinEnt
    exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), logFinrank_10 F (j + 2) 1 + logFinrank_10 F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * lamBinEnt (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have hJLeK : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := monotone4 (show j + 2 ≤ 4 * K + 1 by omega)
    have prodEqMul := monotone4 (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold logFinrank_10 logFinrank_6
    push_cast
    rw [← starAux_9]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left hJLeK (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have a4A := mul_le_mul_of_nonneg_left hJLeK (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLeLog_17 (K : ℕ) : (K : ℝ) * lamBinEnt (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEnt (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [lamBinEnt, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith
/-- 用反证法证明IsCoprime。 -/
theorem isCoprime2 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ}
    (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (hCLeH : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have isRelBind : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at hCLeH; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (isRelBind.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _
/-- 改写后证明A.B.realize恒等式。 -/
theorem subEqBot (A : SmMask) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] :
    A.B.realize ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
end ArithAllDegreesFormCond_65
open ArithAllDegreesFormCond_65 in
/-- 由多项式不等式推出该结论。 -/
theorem cardCond_21 : ArithAllDegreesFormCond_65 := by
  intro hclosedAux midAux_2 hDiv hVolumeBound cardCond htraceAux hRed A hA
  refine ⟨fun C s Q hs hQ => ⟨(cardCond A C s Q hs hQ).1, (cardCond A C s Q hs hQ).2.1⟩, ?_, fun C =>
      hRed A C⟩
  intro k R H N z C q m R' s y hy hyR mvPolyEval_43 hN hcop logMax_18
  set Q : ℕ := (q : ℕ) ^ m with hQEqAdd
  set n := (A.natNeEval2 q).isUnitIffEval y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have negYAux : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQc : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [hQEqAdd]
  have hn0Aux : (A.natNeEval2 q).intE n = 0 := ((A.natNeEval2 q).intgIdL y y).2.1
  have hst : A.B.MatrixCond_4 q n := hA.1.nu q y hy
  have listHeightLog := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.psIdl) * (Q : A.psIdl) : A.psIdl) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYAux] at h1
    rw [← hQc] at logMax_18
    nlinarith
  have hIsCoprimeEq : IsCoprime s (Q : A.psIdl) := by simpa [hQEqAdd] using hcop
  have listHeightLog_2 : house (s : A.F) ≤ Q := by rw [hQc]; linarith
  have injectiveWord : ∀ e, A.B.toGsGeo.StepGen (C.E.sections e) :=
      fun e => (C.E.submSys2 (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, lab, mean, steps, hFinLab⟩ := cardCond A C s Q hs hQ
  obtain ⟨𝔓, x, hIdealMembership, hx, tor⟩ := htraceAux A C s Q hA hs hQ hIsCoprimeEq
  have hEmbedding : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, hvAux⟩ := hIdealMembership q hq
    have hu : s - (N v : A.psIdl) * (Q : A.psIdl) ≠ 0 := sub_ne_zero.2 (hs v)
    refine normDivisibility_2 q.2 hu ?_ hvAux
    exact isCoprime2 q.2 mvPolyEval_43 (hN v) (C.le v) hcop logMax_18
  have hsum := hclosedAux A q n (arFm2 C s Q) (k * R) hn0Aux fin lab
  have hsecCore := midAux_2 A C.E q n hn0Aux
  have ev := fun j => hVolumeBound A q n s Q j (C.E.sections (j + 1)) 𝔓 hA hst hQ hIsCoprimeEq listHeightLog_2 (injectiveWord _) hEmbedding
  have natBd := fun j => hDiv A q n s Q j (C.E.sections j) hA hst hQ hIsCoprimeEq listHeightLog_2 (injectiveWord _)
  have step : ∀ j : ℕ, -degLog A q n ((arFm2 C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      degLog A q n (C.E.sections j) - degLog A q n (C.E.sections (j + 1)) -
      Real.log Q * (FMS.rank (C.E.sections j) - j * FMS.rank
          ((arFm2 C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))
          (C.E.sections (j + 1))).toReal +
      (logFinrank_10 A.F (j + 2) 1 + logFinrank_10 A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := natBd j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at A1
  have addLeMultiplicative : ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections j) -
      ∑ j ∈ Finset.range (2 * (k * R)), degLog A q n (C.E.sections (j + 1)) =
      degLog A q n (C.E.sections 0) - degLog A q n (C.E.sections (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at hFinLab
  rw [← hsum, addLeMultiplicative, hFinLab] at A1
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  rw [hCardLeR, C.diteEqLeftConstEq] at hsecCore
  simp only [C.lab, Finset.sum_neg_distrib] at hsecCore
  have gamEqZero_6 : degLog A q n (C.E.sections 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (injectiveWord 0)
    have b0A : A.B.grpPrimes q (C.E.sections 0) n = 0 := by
      rw [SMS.Sub.sId2 (C.E.sections 0) ⊥, NumberFieldPrimesPlaceDegData.grpPrimes, subEqBot, CSys.subEqZero2 n.pt.2]
    unfold degLog
    rw [b0A, mul_zero, add_zero]
    exact d0
  have hsRange := logBd9 A.F (k * R)
  have hMulEq_132 := addLeLog_17 (k * R)
  set f := arFm2 C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with hLdef
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at hsecCore hsRange hMulEq_132
  have hSupportMonomialEq_3 : ∀ v, BinFm.IntStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab, C.range] at this
  have hmf := rBd5 lab
  have hnfCore := rBd2 lab
  rw [hK] at hmf hnfCore
  have hL0Aux : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR0Aux : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hdel : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have aevalAux_81 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have hNsubH : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have two_le_l : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYAux]
      exact le_mul_of_one_le_left negYAux.le aevalAux_81
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos negYAux]
      exact mul_le_mul_of_nonneg_right hNsubH negYAux.le
    obtain ⟨lo, hi⟩ := logBound_309 (s := s) hQ h1 h2 (by rw [hQc]; exact logMax_18)
    have cast : s - ((N v * Q : ℤ) : A.psIdl) = s - (N v : A.psIdl) * (Q : A.psIdl) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, x2Aux⟩ := hx v
    have := mul_nonneg hk0Aux hL0Aux
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.mom1) * (R - (z v).mom1) - radius f.negShift * radius (z v).negShift| ≤
      5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.mom1| ≤ 2 * (k * R) :=
        (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).mom1| ≤ 2 * R :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hR0Aux]; linarith [rBd5 (hSupportMonomialEq_3 v)])
    have a3 := rBd2 (hSupportMonomialEq_3 v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hnfCore a3 (valNN _) (by positivity)
    have p3A := mul_nonneg (valNN f.negShift) (valNN (z v).negShift)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg p3A]
    linarith
  have key := sumBound_129 t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.mom1) * (R - (z v).mom1) - radius f.negShift * radius (z v).negShift) hdel hM
  have aEqSum : ∑ v, ((k * R + f.mom1) * (R - (z v).mom1) - radius f.negShift * radius (z v).negShift) =
      (k * R + f.mom1) * (k * R - f.mom1) - radius f.negShift * ∑ v, radius (z v).negShift := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [aEqSum] at key
  have sqrtLog_7 := L2F.pow3 (L := A.M.Sub Unit) A.mass f
  have alg : -t * (radius f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.mom1) * (k * R - f.mom1) -
      radius f.negShift * ∑ v, radius (z v).negShift) = t * (radius f.negShift * (∑ v, radius (z v).negShift - radius f.negShift)) := by
    rw [show radius f ^ 2 = radius f.negShift ^ 2 + f.mom1 ^ 2 by linarith]
    ring
  have hLogLePow_12 : t = m * Real.log (q : ℕ) := by rw [ht, hQc, Real.log_pow]
  have hk2Aux : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 hk2Aux) (mul_nonneg (sq_nonneg (R : ℝ)) hL0Aux)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) =
        5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have hLogEqBy_115 : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) hL0Aux
      rw [this]
      linarith
    · have hk1Aux : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, hk1Aux⟩)).trans (C.le ⟨0, hk1Aux⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [hLdef, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) :=
          Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hk2Aux (mul_nonneg (sq_nonneg (R : ℝ)) hL0Aux)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have hErrBd : 0 ≤ log7 2000 k R H := by unfold log7; positivity
  have hAddEqLeMulOfOneLeLeft : log7 2000 k R H ≤ (k + 1) * log7 2000 k R H :=
      le_mul_of_one_le_left hErrBd (by linarith)
  have toIntegerAux : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F := by unfold logFinrank_5; positivity
  have hLogEq_88 : log7 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 *
      (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold log7; ring
  have hPowEqLog_4 : ((k : ℝ) * R) ^ 2 * logFinrank_5 A.F =
      100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold logFinrank_5; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at hMulEq_132
  rw [← hLogLePow_12]
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M51222 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open NumberField UniqueFactorizationMonoid
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
section Dedekind
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
/-- 改写后证明normalizedFactors。 -/
private lemma normalizedFactorsDvdI (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R} (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ∣ I := by
  have h := prod_normalizedFactors hI
  rw [associated_iff_eq] at h
  conv_rhs => rw [← h]
  exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
/-- 由hq推出normalizedFactors恒等式。 -/
private lemma normalizedFactorsEq (p : Ideal R → Prop) [DecidablePred p] (I : Ideal R) :
    normalizedFactors ((normalizedFactors I).filter p).prod = (normalizedFactors I).filter p :=
  normalizedFactors_prod_of_prime fun q hq =>
      prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)
/-- 由hI推出normalizedFactors非零。 -/
private lemma normalizedFactorsNeZero (p : Ideal R → Prop) [DecidablePred p] {I : Ideal R}
    (hI : I ≠ 0) :
    ((normalizedFactors I).filter p).prod ≠ 0 :=
  ne_zero_of_dvd_ne_zero hI (normalizedFactorsDvdI p hI)
/-- 改写后证明该结论。 -/
private lemma idealIsPrime (p : Ideal R → Prop) [DecidablePred p] {I 𝔪 : Ideal R}
    (hIdealDivisibility : 𝔪.IsMaximal)
    (h : ((normalizedFactors I).filter p).prod ≤ 𝔪) : p 𝔪 := by
  obtain ⟨q, hq, hIdealIsPrime_2⟩ := (Ideal.IsPrime.multiset_prod_le hIdealDivisibility.isPrime).1 h
  have hprime := prime_of_normalized_factor q (Multiset.mem_of_mem_filter hq)
  have hmax : q.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
  rw [← hmax.eq_of_le hIdealDivisibility.ne_top hIdealIsPrime_2]
  exact Multiset.of_mem_filter hq
variable {k : ℕ} [DecidableEq (Ideal R)] (U : Fin k → Ideal R) (hU : ∀ v, U v ≠ 0)
  (w : Ideal R → Fin k)
  (hw : ∀ 𝔭 v, (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U (w 𝔭))).count 𝔭)
include hU hw
/-- 改写后证明normalizedFactors。 -/
private lemma normalizedFactorsDvdG {v v' : Fin k} {G : Ideal R} (hG : G ≤ U v ⊔ U v') :
    ((normalizedFactors (U v)).filter (w · = v')).prod ∣ G := by
  rw [Ideal.dvd_iff_le]
  refine hG.trans (sup_le (Ideal.le_of_dvd (normalizedFactorsDvdI _ (hU v))) (Ideal.le_of_dvd ?_))
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (normalizedFactorsNeZero _ (hU v)) (hU v'),
    normalizedFactorsEq, Multiset.le_iff_count]
  intro 𝔭
  rw [Multiset.count_filter]
  split_ifs with h
  · rw [← h]
    exact hw 𝔭 v
  · exact Nat.zero_le _
/-- 改写后证明属于Finset.univ.erase。 -/
private lemma normalizedFactorsDivisibility (G : Fin k → Fin k → Ideal R) (hG0Aux : ∀ v v', G v v' ≠ 0)
    (hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v') (v : Fin k) :
    U v ∣ ((normalizedFactors (U v)).filter (w · = v)).prod * ∏ v' ∈ Finset.univ.erase v,
        G v v' := by
  have ha := normalizedFactorsNeZero (w · = v) (hU v)
  have hP : ∏ v' ∈ Finset.univ.erase v, G v v' ≠ 0 := Finset.prod_ne_zero_iff.2 fun v' _ => hG0Aux v v'
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (hU v) (mul_ne_zero ha hP),
      normalizedFactors_mul ha hP,
    normalizedFactorsEq, Multiset.le_iff_count]
  intro 𝔭
  rw [Multiset.count_add, Multiset.count_filter]
  split_ifs with h
  · exact Nat.le_add_right _ _
  · have hmem : w 𝔭 ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
    have h2 := (normalizedFactorsDvdG U hU w hw (hG v (w 𝔭) (Ne.symm h))).trans
      (Finset.dvd_prod_of_mem (G v) hmem)
    have hc := Multiset.count_le_of_le 𝔭
      ((dvd_iff_normalizedFactors_le_normalizedFactors (normalizedFactorsNeZero _ (hU v)) hP).1 h2)
    simp only [normalizedFactorsEq, Multiset.count_filter, ↓reduceIte] at hc
    exact hc.trans (Nat.le_add_left _ _)
end Dedekind
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
private lemma idealEqNatAbs (D : ℤ) :
    Ideal.absNorm (Ideal.span {(D : 𝓞 F)}) = D.natAbs ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 F)) D, Algebra.norm_algebraMap,
    NumberField.RingOfIntegers.rank, Int.natAbs_pow]
/-- 改写后证明Ideal.span不等。 -/
private lemma idealNeTop_2 (ℓ : ℕ) [Fact ℓ.Prime] : Ideal.span {(ℓ : 𝓞 F)} ≠ ⊤ := by
  intro h
  have h1 := Ideal.absNorm_eq_one_iff.2 h
  rw [← Int.cast_natCast, idealEqNatAbs, Int.natAbs_natCast, pow_eq_one_iff] at h1
  rcases h1 with h1 | h1
  · exact (Fact.out : ℓ.Prime).one_lt.ne' h1
  · exact (Module.finrank_pos (R := ℚ) (M := F)).ne' h1
/-- 改写后证明Ideal.absNorm。 -/
private lemma idealDivisibility_3 (ℓ : ℕ) [Fact ℓ.Prime] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (h : I ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤) : ¬ ℓ ∣ Ideal.absNorm I := by
  intro hd
  have : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1
      (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ hd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : (ℓ : 𝓞 F) * y ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 F) ∈ I ⊔ Ideal.span {(ℓ : 𝓞 F)} := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hj
  have hyI : y ∈ I := by
    have e : y = y * i + c * ((ℓ : 𝓞 F) * y) := by linear_combination (-y) * hij
    rw [e]
    exact I.add_mem (I.mul_mem_left _ hi) (I.mul_mem_left _ hy)
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 hyI, addOrderOf_zero] at hx
  exact (Fact.out : ℓ.Prime).one_lt.ne hx
/-- 改写后证明所需的a存在。 -/
private lemma uNeIdeal_3 (ℓ : ℕ) [Fact ℓ.Prime] {𝔞 : Ideal (𝓞 F)} (hValBd : 𝔞 ≠ 0) :
    ∃ (a : 𝓞 F) (𝔟 : Ideal (𝓞 F)), a ≠ 0 ∧ 𝔟 ≠ ⊥ ∧ Ideal.span {a} = 𝔞 * 𝔟 ∧
      𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
  have hL : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq
      (Ideal.mul_le_left : 𝔞 * Ideal.span {(ℓ : 𝓞 F)} ≤ 𝔞)
    (mul_ne_zero hValBd hL)
  have hmem : a ∈ 𝔞 := by
    rw [← ha]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  obtain ⟨𝔟, hConstBd⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  have htop : 𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
    have e : 𝔞 * (Ideal.span {(ℓ : 𝓞 F)} ⊔ 𝔟) = 𝔞 * ⊤ := by
      rw [Ideal.mul_sup, ← hConstBd, ha, Ideal.mul_top]
    rw [sup_comm]
    exact mul_left_cancel₀ hValBd e
  have hb : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [bot_sup_eq] at htop
    exact idealNeTop_2 ℓ htop
  refine ⟨a, 𝔟, ?_, hb, hConstBd, htop⟩
  rintro rfl
  refine mul_ne_zero hValBd (by rwa [Ideal.zero_eq_bot]) ?_
  rw [← hConstBd, Ideal.span_singleton_eq_bot.2 rfl, Ideal.zero_eq_bot]
/-- 改写后证明秩恒等式。 -/
private lemma arithEqLog_2 {x : 𝓞 F} (hx : x ≠ 0) :
    Arithmetic.AllDegreesForm.normFinrank x = Real.log (Ideal.absNorm (Ideal.span {x})) / Module.finrank ℚ F := by
  have h0 : Algebra.norm ℤ x ≠ 0 := by
    rw [← Int.natAbs_ne_zero, ← Ideal.absNorm_span_singleton, Ne, Ideal.absNorm_eq_zero_iff,
      Ideal.span_singleton_eq_bot]
    exact hx
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs h0
  rw [Arithmetic.AllDegreesForm.normFinrank, Arithmetic.intHt, max_eq_right h1, Ideal.absNorm_span_singleton,
      Nat.cast_natAbs,
    Int.cast_abs]
end Field
/-- 逐点定义primesAux_17。 -/
private def primesAux_17 : Nat.Primes ↪ ℕ := ⟨fun ℓ => (ℓ : ℕ), fun _ _ h => Subtype.ext h⟩
/-- 逐步推得属于Real.log。 -/
private lemma infLeC (𝔓 : Finset Nat.Primes) (m : ℕ) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) ≤ Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) =
      ∑ p ∈ 𝔓.map primesAux_17, Real.log p * (m.factorization p : ℝ) := by
    rw [Finset.sum_map]
    rfl
  have hnn : ∀ p : ℕ, 0 ≤ Real.log p * (m.factorization p : ℝ) := fun p =>
    mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  rw [e, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc _ ≤ ∑ p ∈ 𝔓.map primesAux_17 ∪ m.primeFactors, Real.log p * (m.factorization p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => hnn p
    _ = ∑ p ∈ m.primeFactors, Real.log p * (m.factorization p : ℝ) := by
        refine (Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        simp [hp]
    _ = _ := Finset.sum_congr rfl fun p _ => mul_comm _ _
/-- 改写后证明属于Real.log。 -/
private lemma logE5 (𝔓 : Finset Nat.Primes) {m : ℕ}
    (h : ∀ p ∈ m.primeFactors, ∃ ℓ ∈ 𝔓, (ℓ : ℕ) = p) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) = Real.log m := by
  have e : ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (m.factorization ℓ : ℝ) =
      ∑ p ∈ 𝔓.map primesAux_17, Real.log p * (m.factorization p : ℝ) := by
    rw [Finset.sum_map]
    rfl
  rw [e, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hsub : m.primeFactors ⊆ 𝔓.map primesAux_17 := fun p hp => by
    obtain ⟨ℓ, hℓ, rfl⟩ := h p hp
    exact Finset.mem_map_of_mem _ hℓ
  rw [← Finset.sum_subset hsub fun p _ hp => ?_]
  · exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [hp]
/-- 改写后证明属于Real.log。 -/
private lemma logBound_350 (𝔓 : Finset Nat.Primes) {a b c : ℕ} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a ∣ b * c) :
    ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (a.factorization ℓ : ℝ) ≤
      ∑ ℓ ∈ 𝔓, Real.log (ℓ : ℕ) * (b.factorization ℓ : ℝ) + ∑ ℓ ∈ 𝔓,
          Real.log (ℓ : ℕ) * (c.factorization ℓ : ℝ) := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hb hc) h
  have hle := (Nat.factorization_le_iff_dvd ha (mul_ne_zero hb hc)).2 h
  rw [Nat.factorization_mul hb hc] at hle
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  exact_mod_cast hle ℓ
/-- 用反证法证明该结论。 -/
theorem isEmptyOrNonemptyIsEmptyElim_2 : NumberFieldPairwiseCond := by
  intro F _ _ k u X hu hX hD
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · exact ⟨∅, fun _ v => isEmptyElim v, fun ℓ hℓ => absurd hℓ (Finset.notMem_empty ℓ),
      fun _ v => isEmptyElim v, fun _ v => isEmptyElim v, fun v => isEmptyElim v⟩
  have hnpos : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set U : Fin k → Ideal (𝓞 F) := fun v => Ideal.span {u v} with hUdef
  have hU : ∀ v, U v ≠ 0 := fun v => by
    rw [hUdef, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hu v
  have hmax : ∀ 𝔭 : Ideal (𝓞 F), ∃ w, ∀ v,
      (normalizedFactors (U v)).count 𝔭 ≤ (normalizedFactors (U w)).count 𝔭 := fun 𝔭 => by
    obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ
        (fun v => (normalizedFactors (U v)).count 𝔭)
      Finset.univ_nonempty
    exact ⟨w, fun v => hw v (Finset.mem_univ v)⟩
  choose w hw using hmax
  have hD' : ∀ v v', ∃ D : ℤ, v ≠ v' → D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u v'} :=
    fun v v' => by
      by_cases h : v = v'
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨D, hD⟩ := hD h
        exact ⟨D, fun _ => hD⟩
  choose D hAdjoinMembership using hD'
  set G : Fin k → Fin k → Ideal (𝓞 F) :=
      fun v v' => if v = v' then 1 else Ideal.span {(D v v' : 𝓞 F)} with hGdef
  have hG0Aux : ∀ v v', G v v' ≠ 0 := fun v v' => by
    by_cases h : v = v'
    · simp [hGdef, h]
    · simp only [hGdef, h, ↓reduceIte, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot,
          Int.cast_eq_zero]
      exact (hAdjoinMembership v v' h).1
  have hG : ∀ v v', v ≠ v' → G v v' ≤ U v ⊔ U v' := fun v v' h => by
    simp only [hGdef, hUdef, h, ↓reduceIte]
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.span_insert]
    exact (hAdjoinMembership v v' h).2.2
  set A : Fin k → Ideal (𝓞 F) := fun v => ((normalizedFactors (U v)).filter (w · = v)).prod
  have hA0Core : ∀ v, A v ≠ 0 := fun v => normalizedFactorsNeZero _ (hU v)
  have hIdealEqBy_8 : ∀ v, A v ∣ U v := fun v => normalizedFactorsDvdI _ (hU v)
  have hUnivEq_13 : ∀ v, U v ∣ A v * ∏ v' ∈ Finset.univ.erase v, G v v' :=
    normalizedFactorsDivisibility U hU w hw G hG0Aux hG
  have hgen : ∀ (ℓ : Nat.Primes) v, ∃ (a : 𝓞 F) (𝔟 : Ideal (𝓞 F)), a ≠ 0 ∧ 𝔟 ≠ ⊥ ∧
      Ideal.span {a} = A v * 𝔟 ∧ 𝔟 ⊔ Ideal.span {((ℓ : ℕ) : 𝓞 F)} = ⊤ := fun ℓ v => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    exact uNeIdeal_3 (ℓ : ℕ) (hA0Core v)
  choose a 𝔟 ha0 hSubmDistinct_6 ha hConstBd using hgen
  set T : Finset ℕ := Finset.univ.biUnion fun v => (Algebra.norm ℤ (u v)).natAbs.primeFactors
  refine ⟨T.subtype Nat.Prime, a, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨v, -, hvAux⟩ := Finset.mem_biUnion.1 (Finset.mem_subtype.1 hℓ)
    exact ⟨v, Int.ofNat_dvd_left.2 (Nat.dvd_of_mem_primeFactors hvAux)⟩
  · intro ℓ v
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    refine ⟨ha0 ℓ v, Ideal.absNorm (𝔟 ℓ v), idealDivisibility_3 (ℓ : ℕ) (hSubmDistinct_6 ℓ v) (hConstBd ℓ v), ?_⟩
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
        ← Ideal.span_singleton_mul_span_singleton, ha,
      mul_comm (Ideal.span _)]
    exact mul_dvd_mul (hIdealEqBy_8 v) (Ideal.dvd_iff_le.2
        ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.absNorm_mem _)))
  · intro ℓ v v' hvv'
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    set J := Ideal.span {a ℓ v} ⊔ Ideal.span {a ℓ v'} with hJdef
    have hJ0Aux : J ≠ ⊥ := fun h => ha0 ℓ v (by
      rw [← Ideal.span_singleton_eq_bot]
      exact le_bot_iff.1 (h ▸ le_sup_left))
    have hJA : J ⊔ Ideal.span {((ℓ : ℕ) : 𝓞 F)} = ⊤ := by
      by_contra hNeA
      obtain ⟨𝔪, hIdealDivisibility, hle⟩ := Ideal.exists_le_maximal _ hNeA
      have key : ∀ v₀, Ideal.span {a ℓ v₀} ≤ 𝔪 → w 𝔪 = v₀ := fun v₀ h => by
        rw [ha] at h
        rcases hIdealDivisibility.isPrime.mul_le.1 h with h | h
        · exact idealIsPrime (w · = v₀) hIdealDivisibility h
        · refine absurd (top_le_iff.1 ?_) hIdealDivisibility.ne_top
          rw [← hConstBd ℓ v₀]
          exact sup_le h (le_sup_right.trans hle)
      exact hvv' ((key v (le_sup_left.trans (le_sup_left.trans hle))).symm.trans
        (key v' (le_sup_right.trans (le_sup_left.trans hle))))
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.1 (Ideal.absNorm_mem J)
    obtain ⟨x₁, rfl⟩ := Ideal.mem_span_singleton'.1 hy₁
    obtain ⟨x₂, rfl⟩ := Ideal.mem_span_singleton'.1 hy₂
    exact ⟨x₁, x₂, Ideal.absNorm J, idealDivisibility_3 (ℓ : ℕ) hJ0Aux hJA, hy⟩
  · intro v
    dsimp only
    have hIdealEqNorm : Ideal.absNorm (U v) = (Algebra.norm ℤ (u v)).natAbs :=
        Ideal.absNorm_span_singleton _
    have hAn : Ideal.absNorm (A v) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact hA0Core v
    have hSumMemRange : Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v') ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact Finset.prod_ne_zero_iff.2 fun v' _ => hG0Aux v v'
    have hpad : ∀ ℓ : Nat.Primes,
        padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) = (Ideal.absNorm (A v)).factorization ℓ :=
            fun ℓ => by
      have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      have hb : Ideal.absNorm (𝔟 ℓ v) ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact hSubmDistinct_6 ℓ v
      rw [padicValInt, ← Ideal.absNorm_span_singleton, ha, map_mul, ← Nat.factorization_def _ ℓ.2,
        Nat.factorization_mul hAn hb, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (idealDivisibility_3 (ℓ : ℕ) (hSubmDistinct_6 ℓ v) (hConstBd ℓ v)), add_zero]
    have hx : ∑ ℓ ∈ T.subtype Nat.Prime, Real.log ((ℓ : ℕ) : ℝ) *
          ((padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) : ℝ) / (Module.finrank ℚ F : ℝ)) =
        (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) *
            ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) /
          (Module.finrank ℚ F : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [hpad ℓ, mul_div_assoc]
    have diffExp : Arithmetic.AllDegreesForm.normFinrank (u v) =
        Real.log (Ideal.absNorm (U v)) / (Module.finrank ℚ F : ℝ) :=
      arithEqLog_2 (hu v)
    have wittVector_115 : Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) ≤
        k * ((Module.finrank ℚ F : ℝ) * X) := by
      rw [map_prod, Nat.cast_prod, Real.log_prod fun v' _ => by
        have h : Ideal.absNorm (G v v') ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact hG0Aux v v'
        exact_mod_cast h]
      calc ∑ v' ∈ Finset.univ.erase v, Real.log (Ideal.absNorm (G v v'))
          ≤ ∑ v' ∈ Finset.univ.erase v, (Module.finrank ℚ F : ℝ) * X :=
              Finset.sum_le_sum fun v' hv' => by
            have h := Ne.symm (Finset.ne_of_mem_erase hv')
            simp only [hGdef, h, ↓reduceIte]
            rw [idealEqNatAbs, Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
            exact mul_le_mul_of_nonneg_left (hAdjoinMembership v v' h).2.1 (Nat.cast_nonneg _)
        _ ≤ ∑ finrankAux_32 : Fin k, (Module.finrank ℚ F : ℝ) * X :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _) hX
        _ = k * ((Module.finrank ℚ F : ℝ) * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS : Real.log (Ideal.absNorm (U v)) ≤
        (∑ ℓ ∈ T.subtype Nat.Prime, Real.log (ℓ : ℕ) *
            ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) +
          Real.log (Ideal.absNorm (∏ v' ∈ Finset.univ.erase v, G v v')) := by
      rw [← logE5 (T.subtype Nat.Prime) (m := Ideal.absNorm (U v)) fun p hp => ?_]
      · refine (logBound_350 _ hAn hSumMemRange ?_).trans (add_le_add le_rfl (infLeC _ _))
        rw [← map_mul]
        exact map_dvd _ (hUnivEq_13 v)
      · rw [hIdealEqNorm] at hp
        have hp' : p ∈ T := Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hp⟩
        exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, Finset.mem_subtype.2 hp', rfl⟩
    have hupAux : (∑ ℓ ∈ T.subtype Nat.Prime,
        Real.log (ℓ : ℕ) * ((Ideal.absNorm (A v)).factorization ℓ : ℝ)) ≤
        Real.log (Ideal.absNorm (U v)) := by
      refine (infLeC _ _).trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast Nat.pos_of_ne_zero hAn
      · have hUn : Ideal.absNorm (U v) ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact hU v
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hUn) (map_dvd _ (hIdealEqBy_8 v))
    rw [diffExp]
    refine ⟨le_of_le_of_eq ?_ hx.symm, le_of_eq_of_le hx ?_⟩
    · rw [sub_le_iff_le_add, div_add' _ _ _ hnpos.ne', div_le_div_iff_of_pos_right hnpos]
      nlinarith
    · exact (div_le_div_iff_of_pos_right hnpos).2 hupAux
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end

/- P.M48404 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_12
/-- 由dvd_add推出u.RealZMODCond。 -/
theorem realZMODCondV {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : IsUnitRealZMODCondCarrier p} (huv : u.RealZMODCond n v)
    (hvw : v.RealZMODCond n w) : u.RealZMODCond n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h
end PrimeSubfieldCond_12
/-- 由subfieldAux_129推出PrimeSubfieldCond_12。 -/
theorem wordAux_3 : PrimeSubfieldCond_12 := by
  intro subfieldAux_129 hcardAux_6 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hcardAux_6 p m w hw
  exact (subfieldAux_129 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (PrimeSubfieldCond_12.realZMODCondV huw hc))
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_7
variable {p m : ℕ}
/-- 改写后证明两项为零。 -/
theorem cEqZero_9 {a : VecPow p m} (ha : SgRk a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • bVec 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0
/-- 化简后证明交恒等式。 -/
theorem aevalEqEqBot {a : VecPow p m} (h0 : a 0 = 0) (j : ℕ) : eval2 (bVec 0) ⊓ isHomMap a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]
variable [Fact p.Prime]
/-- 改写后证明交恒等式。 -/
theorem aevalEqEqAdd_2 {a : VecPow p m} (h0 : a 0 = 0) (ha : SgRk a) {j : ℕ} (hj : j ≤ m + 1) :
    eval2 (bVec 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ eval2 (bVec 0) = isHomMap (bVec 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, AddIsComplIff.zEqZero le_rfl, zero_smul]
  rw [isHomMap, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ eval2 (bVec 0) ⊓ isHomMap a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (bVec 0 : VecPow p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [aevalEqEqBot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := cEqZero_9 ha hcb
    rw [mul_comm, ← AddIsComplIff.zModIff3, AddIsComplIff.zModIff2 le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (eval2 (bVec 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this
/-- 整理多项式得mvPolyAux_30。 -/
theorem mvPolyZMod_3 (a : VecPow p m) (k : ℕ) :
    (mvPolyAux_30 ((p : ZMod (p ^ (m + 1))) ^ k • a)).RealZMODCond (m + 1) ((p : WittField p) ^ k • mvPolyAux_30 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : WittField p) = ((p ^ (m + 1) : ℕ) : WittField p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : WittField p) ^ k * ((a l).val : WittField p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : WittField p), ?_⟩
  simp only [mvPolyAux_30, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 用外延性验证X.rkEqSm恒等式。 -/
theorem subfieldEqTor {b : VecPow p m} (hb : b 0 = 0) (D : ℕ) :
    X.rkEqSm D (submSubfieldSubfield D [(b, 1)]) = X.ζ (eval2 (bVec 0 + b)) := by
  have h1 : Units.mk0 (1 : PFC p) one_ne_zero = 1 := Units.ext rfl
  have hr : subfieldAux_7 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PFC p) p D).symm
  simp only [submSubfieldSubfield, List.map_cons, List.map_nil, hr, SFModules.rkEqSm, SFModules.subA6, List.prod_cons,
      List.prod_nil, mul_one]
  rw [SFModules.gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfldEq _ (Or.inl (Submodule.fg_span_singleton _)), aevalId3L, smEqErase, Finsupp.single_eq_same,
        one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]
/-- 改写后证明幂恒等式。 -/
theorem wittVectorEq (hL : PrimeSubfieldCond_2) (O : WordSubmSubfieldSubfieldRule X) {a : VecPow p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : WittField p) ^ k • mvPolyAux_30 a) = X.ζ (eval2 (bVec 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with hbdAux
  have hb : b 0 = 0 := by simp [hbdAux, h0]
  have hw : (wittVectorTeichmuller [(b, (1 : PFC p))]).RealZMODCond (m + 1) ((p : WittField p) ^ k • mvPolyAux_30 a) := by
    simpa [wittVectorTeichmuller] using mvPolyZMod_3 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : AtTopCond_2 p (fun D => X.rkEqSm D (submSubfieldSubfield D [(b, 1)])) (X.ζ (eval2 (bVec 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [subfieldEqTor hb]; exact SuccH.reflA _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const
end PrimeSubfieldCond_7
open PrimeSubfieldCond_7 in
/-- 改写后证明PrimeSubfieldCond_7。 -/
theorem zModSubmSubfield : PrimeSubfieldCond_7 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hbdAux
  have fg : ∀ v : VecPow p m, ModulesH (eval2 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : isHomMap (bVec 0 : VecPow p m) (m + 1 - j) ≤ eval2 (bVec 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjointSpan := aevalEqEqBot h0 j
  refine ⟨SFModules.Over.zeta (X := X) (show RkH 1 0 (isHomMap a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (by simp [h0]))
  have hLE : isHomMap a j ⊓ isHomMap (bVec 0 : VecPow p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjointSpan ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j) ⊔ eval2 (bVec 0) = eval2 (bVec 0 + b) ⊔ eval2 (bVec 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (bVec 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (bVec 0 : VecPow p m)) :
          (bVec 0 : VecPow p m) ∈ eval2 (bVec 0 + b) ⊔ eval2 (bVec 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) ⊓ eval2 (bVec 0) =
      isHomMap (bVec 0 : VecPow p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjointSpan, sup_bot_eq]
  rw [X.bGt.mod (isHomMap a j) (isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) (fg _) (fg _), hLE, X.bGt.bot, boxEqTop,
    X.bGt.mod (isHomMap a j ⊔ isHomMap (bVec 0 : VecPow p m) (m + 1 - j)) (eval2 (bVec 0 : VecPow p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    wittVectorEq hL O h0, X.bGt.mod (eval2 (bVec 0 + b)) (eval2 (bVec 0 : VecPow p m)) (fg _) (fg _), hsup, hinf,
        aevalEqEqAdd_2 h0 ha hj]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_11
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明sumMvPoly恒等式。 -/
theorem finsuppSumSmulIndexEq (g : stabPow p m) (c : WittField p) (v : IsUnitRealZMODCondCarrier p) : sumMvPoly g (c • v) =
    c • sumMvPoly g v := by
  unfold sumMvPoly
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvPolyAux_30 (g.1 (bVec l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
/-- 改写后证明valStrictBd恒等式。 -/
theorem submSubfieldEq_5 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) (k : ℕ) : valStrictBd g (isHomMap (bVec 0) k) =
    isHomMap (bVec 0) k := by
  rw [spanSingletonEq, hg]
/-- 改写后证明valStrictBd恒等式。 -/
theorem aevalEqEq_50 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) : valStrictBd g (eval2 (bVec 0 : VecPow p m)) = eval2 (bVec 0) := by
  rw [eval2, span21, Set.image_singleton, hg]
/-- 改写后证明RkH。 -/
theorem hypEqMulEq {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {N : sr5 p m}
    (h : RkH 1 0 N) : RkH 1 0 (valStrictBd g N) := by
  have exMatFull := h.valStrictBd g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← mul72, hh]
  unfold RkH at exMatFull ⊢
  rw [hyp_eq] at exMatFull
  simp only [ResGeo.column, mul_one, hg] at exMatFull
  exact exMatFull
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 逐点验证isHomA恒等式。 -/
theorem actEq_4 (g : stabPow p m) {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (x : Ω.F) :
    isHomA h (X.a g • x) = isHomA ((X.act.coneStep g).comp h) x :=
  L2F.ext (funext fun _ => rfl)
/-- 改写后证明X.Over。 -/
theorem overAux_13 {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | RkH 1 0 N} y) : X.Over {N | RkH 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [actEq_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actEq_4, X.zModSubfldEq g (RkH.inlInr11 hN)]
  exact hn _ (hypEqMulEq hg hh hN)
end PrimeSubfieldCond_11
open PrimeSubfieldCond_11 in
/-- 改写后证明PrimeSubfieldCond_11。 -/
theorem overLineLaw : PrimeSubfieldCond_11 := by
  intro p _ m Ω κ X O g v j y hvAux hg hh hy
  obtain ⟨overLine, law⟩ := hy
  refine ⟨overAux_13 hg hh overLine, ?_⟩
  have off : ((p : WittField p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, hvAux, smul_zero]
  have isHomogeneousDvdCastRingHom := X.zModSubfldEq g (.inl (smSingleton (bVec 0) (m + 1 - j)))
  have logDetEqMax := X.zModSubfldEq g (.inl (Submodule.fg_span_singleton (bVec 0 : VecPow p m)))
  rw [submSubfieldEq_5 g hg] at isHomogeneousDvdCastRingHom
  rw [aevalEqEq_50 g hg] at logDetEqMax
  rw [← finsuppSumSmulIndexEq, ← O.move g _ off hg hh, ← isHomogeneousDvdCastRingHom, ← logDetEqMax, ← sg17.boxE, ← sg17.boxE,
      ← sg17.boxE, law]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 用外延性验证乘积恒等式。 -/
private theorem updateEq_15 (c s : WittField p) (v : IsUnitRealZMODCondCarrier p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]
/-- 改写后证明X.nlA。 -/
private theorem evalDistinctBotLe {a : ℕ} (ha : a ≠ 0) {N : sr5 p m} (hN : N.FG) (h : N ≤ eval2 (bVec 0)) :
    (X.nlA a).DifferentiableIcc (X.ζ N) := by
  have evalNe2 := SpanEqEqSelf.finsuppSingle8 (N := N) (N' := ⊥) (a := a)
    (h.trans (SpanEqEqSelf.evalIdBd 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at evalNe2
  exact X.powBd24 (.inl hN) evalNe2
/-- 改写后证明X.Over。 -/
private theorem overTor {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (PFC p)ˣ) {y : Ω.F}
    (hy : X.Over {N | RkH 1 0 N} y) :
    X.Over {N | RkH 1 0 N} (sgSub ((X.nlA a).tor p D r) • y) := by
  refine SFModules.Over.mvPE ?_ hy
  rw [MatMod.torEqPow]
  refine SFModules.SFIsHom.instMulIdCard ?_ ?_ _
  · rw [X.aevalId2L]
    exact SFModules.Over.zeta (SpanEqEqSelf.evalSF ha).1
  · rw [X.smBdEq]
    exact SFModules.Over.zeta (SpanEqEqSelf.evalSF ha).2
/-- 由线性关系推出PrimeSubfieldCond_13。 -/
theorem limCancel : PrimeSubfieldCond_13 := by
  intro lim cancel limCancel_2 p _ m Ω κ X O a t v j y ha hv0Aux hj ⟨hy, hmodAux⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hMono7 : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (isHomMap (bVec 0) (m + 1 - j)) =
      X.ζ (isHomMap (bVec 0) (m + 1 - j)) := fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (smSingleton _ _) (SpanEqEqSelf.evalIdBd2 _ _)) D _
  have starStarMulEq : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) :=
      fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (Submodule.fg_span_singleton _) le_rfl) D _
  have exMatFull : ∀ D, (APF.RMA.box (((APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0)))) =
      (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • O.pt ((p : WittField p) ^ (m + 1 - j) • v)) (X.ζ
          (eval2 (bVec 0)))) := by
    intro D
    calc _ = sgSub ((X.nlA a).tor p D (adjoinRoot D t)) •
          ((APF.RMA.box (((APF.RMA.box (y) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0))))) := by
          rw [sg17.boxE, sg17.boxE, hMono7, starStarMulEq]
      _ = _ := by rw [hmodAux, sg17.boxE, starStarMulEq]
  have h0 : ((p : WittField p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hv0Aux]
  obtain ⟨c, hc⟩ := O.smLeSum a t _ ha h0
  rw [updateEq_15] at hc
  have tendstoGtEval : ∀ᶠ D in atTop, SuccH ((APF.RMA.box (((APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ
      (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0))))) ((APF.RMA.box (O.pt ((p : WittField p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : PFC p) * v a))) (X.ζ (eval2 (bVec 0))))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [exMatFull]
    refine (hD.box (SuccH.reflA _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hFacE⟩ := eventually_atTop.1 tendstoGtEval
  have rangeBd2 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      SuccH (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y)
      (sgSub ((X.nlA a).tor p D' (adjoinRoot D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (overTor ha D _ hy) (overTor ha D' _ hy) ?_
    refine ((hFacE D hD).trans (hFacE D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 rangeBd2
  refine ⟨y', ⟨limCancel_2 p m Ω κ X _ _ y' (fun D => overTor ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tendstoGtEval⟩
  simpa using (hD.box (SuccH.reflA (X.ζ (isHomMap (bVec 0) (m + 1 - j))) le_rfl)).box
      (SuccH.reflA (X.ζ (eval2 (bVec 0))) le_rfl)
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_14
variable {p m : ℕ}
/-- 改写后证明g.1恒等式。 -/
theorem aEq_56 {g : stabPow p m} {i : ℕ} {a : VecPow p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : EquivSwapCond g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hAlgNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • bVec (p := p) (j := m) l := by simp [bVec]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hAlgNeZero hli]
/-- 改写后证明valStrictBd恒等式。 -/
theorem spanSingletonEq {g : stabPow p m} {i : ℕ} {a : VecPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCond g i)
    (j : ℕ) :
    valStrictBd g (isHomMap a j) = isHomMap a j := by
  rw [valStrictBd, isHomMap, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      aEq_56 h0 hi hg]
end PrimeSubfieldCond_14
/-- 改写后证明PrimeSubfieldCond_14。 -/
theorem inlAux_23 : PrimeSubfieldCond_14 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zModSubfldEq g (Or.inl (smSingleton a j)), PrimeSubfieldCond_14.spanSingletonEq h0 hi hg]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM
open APF.ResGeo (VecPow stabPow bVec)
variable {p m : ℕ}
/-- 由定义得属于hyp。 -/
private lemma submSubsetSpanMem_3 {k l : ℕ} (existsDenCast : k ≠ l) : (bVec k : VecPow p m) ∈ hyp (1 : stabPow p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 existsDenCast, rfl⟩
/-- 化简后证明两项为零。 -/
private lemma valueEqZero_405 {l : ℕ} {x : VecPow p m} (hx : x ∈ hyp (1 : stabPow p m) l) :
    x l = 0 := by
  have hle : hyp (1 : stabPow p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have existsDenCast : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [APF.ResGeo.column, bVec, existsDenCast]
  simpa using hle hx
/-- 改写后证明s.1恒等式。 -/
private lemma finsuppEq_47 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  rw [hk, map_smul, hs k]
  simp [bVec]
/-- 改写后证明s.1恒等式。 -/
private lemma xEq_79 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {x : VecPow p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0Aux : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [finsuppEq_47 hs, Equiv.swap_apply_of_ne_of_ne hk0Aux hki]
/-- 分情形证明s.1恒等式。 -/
private lemma equivSwapApplyLeftEq_2 {g s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) (hg0 : g.1 (bVec 0) = bVec 0)
    (hgi : g.1 (bVec i) = bVec i) (listHeightLog : valStrictBd g (hyp 1 0) = hyp 1 0) (hhi : valStrictBd g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (bVec k)) = g.1 (s.1 (bVec k)) := by
  by_cases hk0Aux : k = 0
  · subst hk0Aux
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hmem0 : g.1 (bVec k) ∈ hyp (1 : stabPow p m) 0 := by
    rw [← listHeightLog]; exact Submodule.mem_map_of_mem (submSubsetSpanMem_3 hk0Aux)
  have hSubmSubfieldEqBy : g.1 (bVec k) ∈ hyp (1 : stabPow p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submSubsetSpanMem_3 hki)
  rw [xEq_79 hs (valueEqZero_405 hmem0)
      (valueEqZero_405 hSubmSubfieldEqBy), hs k,
    Equiv.swap_apply_of_ne_of_ne hk0Aux hki]
/-- 用外延性验证该结论。 -/
theorem subtypeLinearEquiv : PrimeSubgroupZModCond := by
  intro p _ m g s i hs hg0 hgi listHeightLog hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [equivSwapApplyLeftEq_2 hs hg0 hgi listHeightLog hhi k]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end

/- P.M71241 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.PPM APF.ResGeo Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_9
section Witt
variable {A : Type} [CommRing A]
/-- 由MonoidAlgebra.lift构造matrixAux_320。 -/
private def matrixAux_320 (A : Type) [CommRing A] : monCol A →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A A (MonoidHom.id A)
/-- 化简后证明matrixAux_320恒等式。 -/
private theorem matrixEqT_2 (t : A) : matrixAux_320 A (colId t) = t := by simp [matrixAux_320, colId]
/-- 用归纳法证明两项恒等式。 -/
private theorem monoidAlgebraInductionOnEq {B : Type} [AddCommGroup B] (f g : monCol A →+ B)
    (h : ∀ t, f (colId t) = g (colId t))
    (χ : monCol A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]
/-- 逐点定义addMonoidHomMk_3。 -/
private def addMonoidHomMk_3 (A : Type) [CommRing A] : A →+ monCol A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colId t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matMem8 s t
/-- 改写后证明属于colLeSpan。 -/
private theorem keyIdealMem {χ : monCol A} (h : matrixAux_320 A χ = 0) : χ ∈ colLeSpan A := by
  have key : Ideal.Quotient.mk (colLeSpan A) χ = addMonoidHomMk_3 A (matrixAux_320 A χ) :=
    monoidAlgebraInductionOnEq (Ideal.Quotient.mk (colLeSpan A) : monCol A →+ monCol A ⧸ colLeSpan A)
      ((addMonoidHomMk_3 A).comp (matrixAux_320 A : monCol A →+ A)) (fun t => by
        change Ideal.Quotient.mk (colLeSpan A) (colId t) = addMonoidHomMk_3 A (matrixAux_320 A (colId t))
        rw [matrixEqT_2]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]
variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]
omit [Fact p.Prime] [PerfectRing A p] in
/-- 改写后证明属于colLeSpan。 -/
private theorem mapPMem : (p : monCol A) ∈ colLeSpan A :=
  keyIdealMem (by rw [map_natCast, CharP.cast_eq_zero])
/-- 改写后证明colLeSpan的上界。 -/
private theorem idealBd12 : colLeSpan A ≤ colLeSpan A * colLeSpan A ⊔ Ideal.span {(p : monCol A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (colId a) (colId b)
  obtain ⟨v, hvAux⟩ := exists_add_pow_prime_eq hp (mat73 a b) (colId (a + b))
  have hsum : mat73 a b + colId (a + b) = colId a + colId b := by rw [mat73, sub_add_cancel]
  have key : mat73 (frobenius A p a) (frobenius A p b) =
      mat73 a b ^ p + p * (mat73 a b * colId (a + b) * v - colId a * colId b * u) := by
    rw [mat73, ← map_add]
    simp only [frobenius_def, col2]
    rw [hsum] at hvAux
    linear_combination hvAux - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (matMem8 a b) p)
/-- 用归纳法证明colLeSpan的上界。 -/
private theorem idealBd11 (n : ℕ) : colLeSpan A ≤ colLeSpan A ^ n ⊔ Ideal.span {(p : monCol A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBd12 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _
omit [CharP A p] [PerfectRing A p] in
/-- 改写后证明系数恒等式。 -/
private theorem evalEqMat (χ : monCol A) : (eval4 p A χ).coeff 0 = matrixAux_320 A χ :=
  monoidAlgebraInductionOnEq ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (eval4 p A : monCol A →+ WittVector p A)) (matrixAux_320 A : monCol A →+ A) (fun t => by
      change (eval4 p A (colId t)).coeff 0 = matrixAux_320 A (colId t)
      rw [evalEqVec, matrixEqT_2, WittVector.teichmuller_coeff_zero]) χ
/-- 改写后证明WittVector。 -/
private theorem wittDvdEval {n : ℕ} {χ : monCol A} (h : χ ∈ colLeSpan A ^ n) :
    (p : WittVector p A) ^ n ∣ eval4 p A χ := by
  have h₁ : (colLeSpan A).map (eval4 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        evalEqMat]
    simp [mat73, matrixEqT_2]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h
/-- 用归纳法证明属于colLeSpan。 -/
theorem powMem8 {n : ℕ} {χ : monCol A} (h : (p : WittVector p A) ^ n ∣ eval4 p A χ) :
    χ ∈ colLeSpan A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ colLeSpan A := by
      refine keyIdealMem ?_
      rw [← evalEqMat p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
          Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (idealBd11 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (wittDvdEval p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : eval4 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (mapPMem p)
end Witt
section Swap
variable {p m : ℕ}
/-- 逐点定义finsuppDomLCongr_2。 -/
def finsuppDomLCongr_2 (a b : ℕ) : stabPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEq_18 (a b : ℕ) (v : VecPow p m) (l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 v l =
    v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEq_16 (a b l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec l) = bVec (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]
variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb
/-- 用反证法证明Equiv.swap恒等式。 -/
theorem equivIff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEqEquivEq_2 (v : VecPow p m) : (finsuppDomLCongr_2 a b : stabPow p m).1 v 0 = v 0 := by
  rw [equivEq_18, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
/-- 改写后证明finsuppDomLCongr_2恒等式。 -/
theorem equivEqEquivEq : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec 0) = bVec 0 := by
  rw [equivEq_16, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
/-- 分情形证明乘积恒等式。 -/
theorem submEq_84 (u : VecPow p m) :
    finsuppDomLCongr_2 a b * sm42 0 u = sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u) * finsuppDomLCongr_2 a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (finsuppDomLCongr_2 a b : stabPow p m).1 (u.erase 0) = ((finsuppDomLCongr_2 a b : stabPow p m).1 u).erase 0 := by
    ext l
    rw [equivEq_18, Finsupp.erase_apply, Finsupp.erase_apply, equivEq_18]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((equivIff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (equivIff ha hb l).1 hl)]
  rw [smEqErase, smEqErase, map_add, map_smul, e, equivEqEquivEq_2 ha hb]
/-- 分情形证明SrSF。 -/
theorem finsuppSingle_21 : SrSF (finsuppDomLCongr_2 a b : stabPow p m) (Finsupp.single 0 1)
    (Finsupp.single 0 1) := fun c => by
  have e : (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [valStrictBd, sr44, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (equivIff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (equivIff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap
section PhaseMapZeroEvenPhaseData
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type}
  {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb
/-- 逐步推得乘积恒等式。 -/
theorem gamEq_21 (u : VecPow p m) (D : ℕ) (t : PFC p) :
    X.a (finsuppDomLCongr_2 a b) * X.gam 0 u D t =
        X.gam 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u) D t * X.a (finsuppDomLCongr_2 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [SFModules.gamEqOne, SFModules.gamEqOne, mul_one, one_mul]
  · have c := UnitsIffRight.commuteBd X (finsuppSingle_21 (p := p) (m := m) ha hb) D t
    have hS : X.a (finsuppDomLCongr_2 a b) * X.a (sm42 0 u) =
        X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * X.a (finsuppDomLCongr_2 a b) := by
      rw [← map_mul, ← map_mul, submEq_84 ha hb]
    rw [SFModules.gam, SFModules.gam, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
        map_inv]
    set A := X.a (finsuppDomLCongr_2 a b)
    set T := sgSub ((X.nlA 0).tor p D t)
    have gam_2 : A * T = T * A := c.eq
    have hEncardEqTranscendental : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (sm42 0 u) * T) = (A * T⁻¹) * X.a (sm42 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (sm42 0 u)) * T := by rw [hEncardEqTranscendental]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * (A * T) := by
        rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * T * A := by
        rw [gam_2]; simp only [mul_assoc]
/-- 用归纳法证明乘积恒等式。 -/
theorem mulEq_488 (D : ℕ) (w : List (VecPow p m × PFC p)) :
    X.a (finsuppDomLCongr_2 a b) * X.subA6 D w =
      X.subA6 D (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) * X.a (finsuppDomLCongr_2 a b) := by
  induction w with
  | nil => simp [SFModules.subA6]
  | cons l w ih =>
    simp only [SFModules.subA6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamEq_21 X ha hb, mul_assoc, ih, mul_assoc]
/-- 改写后证明X.a恒等式。 -/
theorem aevalEqEq_54 : X.a (finsuppDomLCongr_2 a b) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) := by
  rw [X.zModSubfldEq _ (eval59 _), aevalId3L, equivEqEquivEq ha hb]
/-- 改写后证明X.a恒等式。 -/
theorem valuationBoundEq_32 (w : submSubfldSubfld2 p m ι) (D : ℕ) (i : ι) :
    X.a (finsuppDomLCongr_2 a b) • X.valBd13 w D i = X.valBd13
        (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) D i := by
  rw [SFModules.valBd13, SFModules.valBd13, SFModules.rkEqSm, SFModules.rkEqSm, ← mul_smul, mulEq_488 X ha hb, mul_smul,
      aevalEqEq_54 X ha hb]
  simp [submSubfldSubfld2.at, List.map_map, Function.comp_def]
omit ha hb in
/-- 用归纳法证明finAdj恒等式。 -/
theorem finsuppEq_49 (w : submSubfldSubfld2 p m ι) :
    finAdj (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom
          (finAdj w) := by
  induction w with
  | nil => simp [finAdj]
  | cons l w ih =>
    rw [List.map_cons, finsupp17, finsupp17, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl
/-- 改写后证明AtTopH。 -/
theorem finsuppGt (x : toAffPt9 p m ι) :
    AtTopH p (fun D i => X.a (finsuppDomLCongr_2 a b) • X.pxA x D i)
      (X.pxA (Finsupp.mapRange.addMonoidHom
          (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom x)) :=
  (AtTopH.ofeqA fun D i => by rw [SFModules.pxA, valuationBoundEq_32 X ha hb]).trans
    ((X.valBd35 _).trans (AtTopH.ofeqA fun D i => by rw [finsuppEq_49, xE44]))
end PhaseMapZeroEvenPhaseData
/-- 改写后证明AtTopH。 -/
theorem finsuppMapRange {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
    {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : monCol (ι → PFC p)} (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) :
    AtTopH p (X.pxA (smA δ (bVec a))) (X.pxA (0 : toAffPt9 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 1 a : stabPow p m).1.toLinearMap.toAddMonoidHom
      (smA δ (bVec 1)) =
      smA δ (bVec a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, coeff20, coeff20]
    change (finsuppDomLCongr_2 1 a : stabPow p m).1 (δ.coeff t • bVec 1) = _
    rw [map_zsmul, equivEq_16, Equiv.swap_apply_left]
  have h₁ := (X.smSF15 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ =>
      X.a (finsuppDomLCongr_2 1 a)
  rw [srMvPS3] at h₁
  have h₂ := finsuppGt X one_ne_zero ha (smA δ (bVec 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (AtTopH.ofeqA fun D i => ?_))
  rw [SFModules.evalE18, aevalEqEq_54 X one_ne_zero ha]
section DyadSample
variable {p m : ℕ} [Fact p.Prime]
/-- 逐点定义subfieldAux_42。 -/
def subfieldAux_42 (p : ℕ) [Fact p.Prime] : PFC p →+* (ℕ → PFC p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (PFC p) p i).symm : PFC p ≃+* PFC p).toRingHom
/-- 逐点定义subfieldAux_78。 -/
def subfieldAux_78 (u : List (VecPow p m × PFC p)) : submSubfldSubfld2 p m ℕ := u.map fun l => (l.1, subfieldAux_42 p l.2)
/-- 化简后证明X.rkEqSm恒等式。 -/
theorem valuationBoundEq_28 {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) (D : ℕ)
    (u : List (VecPow p m × PFC p)) :
    X.rkEqSm D (submSubfieldSubfield D u) = X.valBd13 (subfieldAux_78 u) D D := by
  simp only [SFModules.valBd13, submSubfldSubfld2.at, subfieldAux_78, submSubfieldSubfield, List.map_map, Function.comp_def]
  rfl
/-- 逐点定义subfieldAux_75。 -/
def subfieldAux_75 (a : ℕ) (u : List (VecPow p m × PFC p)) : monCol (ℕ → PFC p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • colId (subfieldAux_42 p l.2)).sum
/-- 用反证法证明属于val。 -/
theorem submSubfieldEqW (S : Finset ℕ) (w : VecPow p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (bVec a : VecPow p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)),
          smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))
/-- 用归纳法证明finAdj恒等式。 -/
theorem subfieldEq_10 (S : Finset ℕ) (u : List (VecPow p m × PFC p))
    (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    finAdj (subfieldAux_78 u) = ∑ a ∈ S, smA (subfieldAux_75 a u) (bVec a) := by
  induction u with
  | nil => simp [subfieldAux_78, finAdj, subfieldAux_75, srMvPS3]
  | cons l u ih =>
    have e : subfieldAux_78 (l :: u) = (l.1, subfieldAux_42 p l.2) :: subfieldAux_78 u := rfl
    rw [e, finsupp17, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, add37, Finset.sum_add_distrib, colEqFinsupp]
    rw [← Finsupp.single_finsetSum, submSubfieldEqW S l.1 (hS l List.mem_cons_self)]
/-- 用归纳法证明eval4恒等式。 -/
theorem subfieldEqWittVector (a : ℕ) (u : List (VecPow p m × PFC p)) :
    eval4 p (ℕ → PFC p) (subfieldAux_75 a u) = WittVector.map (subfieldAux_42 p) (wittVectorTeichmuller u a) := by
  induction u with
  | nil => simp [subfieldAux_75, wittVectorTeichmuller]
  | cons l u ih =>
    have e : wittVectorTeichmuller (l :: u) = WittVector.teichmuller p l.2 • mvPolyAux_30 l.1 + wittVectorTeichmuller u := by
      simp [wittVectorTeichmuller]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, evalEqVec, Finsupp.smul_apply, mvPolyAux_30,
        Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast,
          mul_comm]
end DyadSample
/-- 由PFC推出PerfectRing。 -/
private theorem perfectRingSubfield (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → PFC p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PFC p) (p := p)).comp_left⟩
/-- 改写后证明属于colLeSpan。 -/
theorem subfieldAux_80 {p m : ℕ} [Fact p.Prime] {u u' : List (VecPow p m × PFC p)}
    (h : (wittVectorTeichmuller u).RealZMODCond (m + 1) (wittVectorTeichmuller u')) (a : ℕ) :
    subfieldAux_75 a u - subfieldAux_75 a u' ∈ colLeSpan (ℕ → PFC p) ^ (m + 1) := by
  have := perfectRingSubfield p
  refine powMem8 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (subfieldAux_42 p) c, ?_⟩
  rw [map_sub, subfieldEqWittVector, subfieldEqWittVector, ← map_sub, hc, map_mul, map_pow, map_natCast]
section TopologicalSpaceIccCond
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type}
/-- 改写后证明AtTopH。 -/
theorem smulMvPoly (z : toAffPt9 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : monCol (ι → PFC p)}
    (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) : AtTopH p (X.pxA (z + smA δ (bVec a))) (X.pxA z) :=
  (X.mvPGt5 z _).symm.trans (((finsuppMapRange X ha hδ).smul fun D i => X.mvP10 z D i).trans
    ((X.mvPGt5 z 0).trans (AtTopH.ofeqA fun D i => by rw [add_zero])))
/-- 用归纳法证明AtTopH。 -/
theorem sumMembership_27 (z : toAffPt9 p m ι) (S : Finset ℕ) (δ : ℕ → monCol (ι → PFC p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ colLeSpan (ι → PFC p) ^ (m + 1)) :
    AtTopH p (X.pxA (z + ∑ a ∈ S, smA (δ a) (bVec a))) (X.pxA z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using AtTopH.reflA _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (smA _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (smulMvPoly X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end TopologicalSpaceIccCond
end ArithAllDegreesFormCond_9
open ArithAllDegreesFormCond_9 in
/-- 改写后证明该结论。 -/
theorem huToFinset : ArithAllDegreesFormCond_9 := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (VecPow p m × PFC p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hvAux l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hvAux l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : finAdj (subfieldAux_78 u) = finAdj (subfieldAux_78 u') + ∑ a ∈ S,
      smA (subfieldAux_75 a u - subfieldAux_75 a u') (bVec a) := by
    rw [subfieldEq_10 S u (hS u hu fun l hl => List.mem_append_left _ hl),
      subfieldEq_10 S u' (hS u' hu' fun l hl => List.mem_append_right _ hl),
          ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, add37, submSubfldSubfldEq]
    abel
  have opTgt := sumMembership_27 X (finAdj (subfieldAux_78 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, subfieldAux_80 hc a⟩
  rw [← e] at opTgt
  obtain ⟨c, hc⟩ := ((X.valBd35 _).trans opTgt).trans (X.valBd35 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [valuationBoundEq_28, valuationBoundEq_28]; exact hD D⟩
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M92178 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SupportMonomialDerivationCond
variable (A : SmMask)
/-- 由定义得A.B.derivationAux_8恒等式。 -/
theorem derivationEqStep (y : A.A₀.M.F) (a : ℝ) : (A.B.derivationAux_8 y).step a = A.B.ext (y.step a) := rfl
/-- 用外延性验证A.IsFinGenerated。 -/
theorem derivationAux_23 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.IsFinGenerated (A.B.derivationAux_8 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [derivationEqStep]
    exact A.B.hMap_44 _ (hy.2 a)
/-- 用外延性验证BinFm.IntStep。 -/
theorem derivationAux_60 {y : A.A₀.M.F} {R : ℕ} (h : BinFm.IntStep y R) : BinFm.IntStep (A.B.derivationAux_8 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (L2F.bot2 A.B.ext A.B.hEqAux_11)⟩
/-- 化简后证明A.D恒等式。 -/
theorem derivationEq_59 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.D (A.B.derivationAux_8 y) = A.d₀.D y := by
  simp only [SmMask.D, ArakDeg.D, SmMask.idlEqP, derivationEqStep]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.hDegEq _ (hy.2 a))
end SupportMonomialDerivationCond
/-- 由hy推出该结论。 -/
theorem derivationDerivationEq : SupportMonomialDerivationCond := fun A _ _ hy h =>
  ⟨SupportMonomialDerivationCond.derivationAux_23 A hy, SupportMonomialDerivationCond.derivationAux_60 A h, (SupportMonomialDerivationCond.derivationEq_59 A hy).le⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
