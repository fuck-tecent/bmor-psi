import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants
import Conjectures.Goldbach.AlreadRationalInjection.KappaConstants2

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

/- P.M52709 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_35 {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
    simp [h1]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))
/-- 逐步推得IsIntegral等条件同时成立。 -/
theorem isIntegralLeCard_2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {B : ℝ} (hM : ∀ i j, IsIntegral ℤ (M i j) ∧ house (M i j) ≤ B) :
    IsIntegral ℤ M.det ∧ house M.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  constructor
  · change _ ∈ integralClosure ℤ K
    refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (intCast_mem _ _) ?_
    exact Subalgebra.prod_mem _ fun i _ => (hM _ _).1
  · calc house (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
        ≤ ∑ σ : Equiv.Perm ι, house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hε : house ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rw [house_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          calc house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
              ≤ house ((Equiv.Perm.sign σ : ℤ) : K) * house (∏ i, M (σ i) i) := house_mul_le _ _
            _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact houseBound_35 _ _
            _ ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => (hM _ _).2
            _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
/-- 改写后证明至多为一。 -/
theorem oneBound_202 {z : K} (hz : IsIntegral ℤ z) (v : FinitePlace K) :
    v z ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h
/-- 改写后证明relativeLogHeight恒等式。 -/
theorem relativeLogHeightEqHeight {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
/-- 改写后证明affHt恒等式。 -/
theorem affineHeightEq_5 {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    affHt (c • x) = affHt x := by
  unfold affHt
  rw [relativeLogHeightEqHeight (smul_ne_zero hc hx), relativeLogHeightEqHeight hx,
    Height.mulHeight_smul_eq_mulHeight _ hc]
/-- 分情形证明affHt的上界。 -/
theorem affineHeightLeLog {N : ℕ} {x : Fin N → K} {B : ℝ} (hB1 : 1 ≤ B)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ house (x i) ≤ B) : affHt x ≤ Real.log B := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hinf : ∀ w : InfinitePlace K, infiniteNorm w x ≤ B := fun w =>
    Real.iSup_le (fun i => by
      rw [← w.norm_embedding_eq]
      exact (norm_embedding_le_house _ _).trans (h i).2) hB
  have hSumNonnegEq : ∀ w : InfinitePlace K, 0 ≤ infiniteNorm w x := fun w =>
    Real.iSup_nonneg fun i => by rw [← w.norm_embedding_eq]; exact norm_nonneg _
  have hFinrankEqSubmod : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun i => oneBound_202 (h i).1 v) zero_le_one
  have hToAffineEqSubset : ∀ v : FinitePlace K, 0 ≤ finiteNorm v x := fun v =>
    Real.iSup_nonneg fun i => by
      rw [← FinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have hfp : ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ 1 := by
    by_cases hs : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
    · calc ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ ∏ᶠ _v : FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ hs hToAffineEqSubset (by fun_prop) fun v => hFinrankEqSubmod v
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  have hFinitePlaceEqFinprodNonneg : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x := finprod_nonneg hToAffineEqSubset
  have hip : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤ B ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤ ∏ w : InfinitePlace K, B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hSumNonnegEq w) _)
            fun w _ => pow_le_pow_left₀ (hSumNonnegEq w) (hinf w) _
      _ = B ^ Module.finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hle : relativeLogHeight x ≤ B ^ Module.finrank ℚ K := by
    unfold relativeLogHeight
    calc (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x
        ≤ B ^ Module.finrank ℚ K * 1 :=
          mul_le_mul hip hfp hFinitePlaceEqFinprodNonneg (pow_nonneg hB _)
      _ = B ^ Module.finrank ℚ K := mul_one _
  have hrel0 : 0 ≤ relativeLogHeight x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (hSumNonnegEq w) _) hFinitePlaceEqFinprodNonneg
  unfold affHt
  rw [div_le_iff₀ hd]
  rcases hrel0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (Real.log_nonneg hB1) hd.le
  calc Real.log (relativeLogHeight x) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hpos hle
    _ = Real.log B * Module.finrank ℚ K := by rw [Real.log_pow]; ring
/-- 由多项式不等式推出对数的上界。 -/
theorem logLePow_16 {n k N : ℕ} (hk : 1 ≤ k) (hknAux : k ≤ n) (hN : 1 ≤ N)
    (hN2 : N ≤ 2 ^ n) {h₁ : ℝ} (hh : 0 ≤ h₁) :
    Real.log ((N.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ N) ≤
      (4 : ℝ) ^ n * n * (h₁ + n) := by
  have inlInr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  have hSuppHouseEqBy2 : (k : ℝ) ≤ n := by exact_mod_cast hknAux
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hknAux
  have hPowEqPowLePowRight_8 : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN2
  have hfN : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have hfkImpl : Real.log (k.factorial : ℝ) ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  have hLogBound_38 : Real.log N ≤ n := by
    have h2 : Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log inlInr hPowEqPowLePowRight_8
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    nlinarith
  have hLogEqMulNonneg : Real.log k ≤ n := (Real.log_le_sub_one_of_pos hk0Aux).trans (by linarith)
  have hLogEqLogNonneg_51 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hk.trans hknAux)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hA : Real.log (k.factorial : ℝ) + k * h₁ ≤ n * n + n * h₁ := by
    have : (k : ℝ) * Real.log k ≤ n * n := by nlinarith
    nlinarith
  calc Real.log (N.factorial : ℝ) + N * (Real.log (k.factorial : ℝ) + k * h₁)
      ≤ N * n + N * (n * n + n * h₁) := by
        have := mul_le_mul_of_nonneg_left hLogBound_38 inlInr.le
        have := mul_le_mul_of_nonneg_left hA inlInr.le
        linarith
    _ = N * (n * (1 + n + h₁)) := by ring
    _ ≤ 2 ^ n * (n * (1 + n + h₁)) := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_8 (by positivity)
    _ ≤ 2 ^ n * (n * (2 ^ n * (h₁ + n))) := by
        gcongr
        nlinarith
    _ = (4 : ℝ) ^ n * n * (h₁ + n) := by rw [h4]; ring
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 用归纳法证明该结论。 -/
theorem finrankDim_3 : NumFieldSubmodCond_13 := by
  intro n R K _ _ L h₁ hL hh T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := dim4 (finrankAux_2 T) with expAux_161
  have hknAux : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have hk1Aux : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos hknAux
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hNumFieldEq : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have hHouseEqHouseIntCast_2 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  unfold affineHeightDim
  rw [← expAux_161]
  by_cases hω : ω = 0
  · rw [hω]
    refine (affineHeightLeLog le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [hNumFieldEq]; exact zero_le_one
    · rw [Real.log_one]; positivity
  set B₁ : ℝ := (k.factorial : ℝ) * Real.exp h₁ ^ k with hB₁
  have hOneLeMulOfOneLeOfOneLeEq : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
    (one_le_pow₀ (Real.one_le_exp hh))
  have hToSubringMembership : ∀ (J : Fin k → Fin R) (I : Fin N),
      IsIntegral ℤ (dimAux_6 L J I) ∧ house (dimAux_6 L J I) ≤ B₁ := by
    intro J I
    have h := isIntegralLeCard_2
      (Matrix.of fun a b : Fin k => L (J b) (cardFin n k I a)) (B := Real.exp h₁)
      fun a b => hL (J b) (cardFin n k I a)
    rw [Fintype.card_fin] at h
    exact h
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => dimAux_6 L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => dimAux_6 L J.1
  have hmem : ∀ z, z ∈ submodAux_107 L ω ↔
      ∀ J : Fin k → Fin R, dimAux_6 L J ⬝ᵥ ω = 0 → dimAux_6 L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have hkerAux : LinearMap.ker F.mulVecLin = submodAux_107 L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J hJA
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJA⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have hFinrankEq_11 : Module.finrank K (submodAux_107 L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [hkerAux, hFinrankEq_11, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, hsWImpl, hFieldEq_2⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card hFieldEq_2
    rw [Subtype.range_coe, hsWImpl] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, hMulLeAdd⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨hFieldEq_2, by rw [Subtype.range_coe, hsWImpl]; exact hMulLeAdd⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have hdetAux : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have mulLeAdd : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [mulLeAdd, Equiv.apply_symm_apply] at h1
    have hNeA : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, hNeA] using h1
  have hvj : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [mulLeAdd, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have hv0Aux : v ≠ 0 := fun h => hdetAux (by rw [← hvj, h, Pi.zero_apply])
  have hvW : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have aevalPderiv_4 : v ∈ submodAux_107 L ω := by
    rw [hmem]
    intro J hJA
    apply hvW
    rw [hsWImpl]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJA⟩⟩, rfl⟩
  rw [hR] at aevalPderiv_4
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp aevalPderiv_4
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv0Aux (by rw [← hc, zero_smul])
  rw [← affineHeightEq_5 hω hc0, hc]
  have hIsIntegralEqBy_8 : ∀ x : K, (x = 0 ∨ x = 1) → IsIntegral ℤ x ∧ house x ≤ B₁ := by
    rintro x (rfl | rfl)
    · exact ⟨isIntegral_zero, by rw [hNumFieldEq]; linarith⟩
    · exact ⟨isIntegral_one, by rw [hHouseEqHouseIntCast_2]; exact hOneLeMulOfOneLeOfOneLeEq⟩
  have hgPImpl : ∀ o j, IsIntegral ℤ (g o j) ∧ house (g o j) ≤ B₁ := by
    rintro (_ | ⟨r, hr⟩) j
    · apply hIsIntegralEqBy_8
      by_cases hj : j = j₀
      · right; simp [g, hj]
      · left; simp [g, hj]
    · obtain ⟨J, rfl⟩ := hsF hr
      exact hToSubringMembership J.1 j
  have hIsIntegralEqBy_18 : ∀ j, IsIntegral ℤ (v j) ∧ house (v j) ≤ N.factorial * B₁ ^ N := by
    intro j
    have h := isIntegralLeCard_2 (A.updateCol j b) (B := B₁) fun i j' => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply hIsIntegralEqBy_8
        by_cases hi : i = e.symm none
        · right; simp [b, hi]
        · left; simp [b, hi]
      · exact hgPImpl (e i) j'
    rw [Fintype.card_fin] at h
    show IsIntegral ℤ (A.cramer b j) ∧ house (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply]
    exact h
  have hOneBound_30 : 1 ≤ (N.factorial : ℝ) * B₁ ^ N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLeEq)
  exact (affineHeightLeLog hOneBound_30 hIsIntegralEqBy_18).trans (logLePow_16 hk1Aux hknAux hN1 hN2 hh)
end Arithmetic.Roth.Subspace
end
end

/- P.M79348 -/
/- 先考察前 k 个向量的整系数组合，再把无穷位的行向量嵌入复空间，逐项控制矩阵作用。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.NormedAddCommGroupInnerProduct_5
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 以求和定义isIntegralAux_34。 -/
def isIntegralAux_34 (x : Fin n → Fin n → K) (k : ℕ) : Set (Fin n → K) :=
  {z | ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i : Fin n, k ≤ i.val → t i = 0) ∧
    z = ∑ i, t i • x i}
/-- 化简后证明属于isIntegralAux_34。 -/
theorem isIntegralMembership (x : Fin n → Fin n → K) (k : ℕ) : (0 : Fin n → K) ∈ isIntegralAux_34 x k :=
  ⟨0, fun _ => isIntegral_zero, fun _ _ => rfl, by simp⟩
/-- 化简后证明属于isIntegralAux_34。 -/
theorem addMemIsIntegral {x : Fin n → Fin n → K} {k : ℕ} {y z : Fin n → K}
    (hy : y ∈ isIntegralAux_34 x k) (hz : z ∈ isIntegralAux_34 x k) : y + z ∈ isIntegralAux_34 x k := by
  obtain ⟨t, ht, ht0Aux, rfl⟩ := hy
  obtain ⟨u, hu, hu0, rfl⟩ := hz
  refine ⟨t + u, fun i => (ht i).add (hu i), fun i hi => by simp [ht0Aux i hi, hu0 i hi], ?_⟩
  simp [add_smul, Finset.sum_add_distrib]
/-- 化简后证明属于isIntegralAux_34。 -/
theorem isIntegralMembership_2 {x : Fin n → Fin n → K} {k : ℕ} {c : K} (hc : IsIntegral ℤ c)
    {z : Fin n → K} (hz : z ∈ isIntegralAux_34 x k) : c • z ∈ isIntegralAux_34 x k := by
  obtain ⟨t, ht, ht0Aux, rfl⟩ := hz
  refine ⟨c • t, fun i => hc.mul (ht i), fun i hi => by simp [ht0Aux i hi], ?_⟩
  simp [Finset.smul_sum, smul_smul]
/-- 由sum_induction推出属于isIntegralAux_34。 -/
theorem sumMemIsIntegral {x : Fin n → Fin n → K} {k : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ isIntegralAux_34 x k) : ∑ i ∈ s, f i ∈ isIntegralAux_34 x k :=
  Finset.sum_induction f (· ∈ isIntegralAux_34 x k) (fun _ _ => addMemIsIntegral) (isIntegralMembership x k) h
/-- 由定义得isIntegralAux_34的包含关系。 -/
theorem isIntegralInclusion {x : Fin n → Fin n → K} {k k' : ℕ} (h : k ≤ k') :
    isIntegralAux_34 x k ⊆ isIntegralAux_34 x k' := by
  rintro z ⟨t, ht, ht0Aux, rfl⟩
  exact ⟨t, ht, fun i hi => ht0Aux i (h.trans hi), rfl⟩
/-- 分情形证明属于isIntegralAux_34。 -/
theorem isIntegralMembership_3 (x : Fin n → Fin n → K) (l : Fin n) : x l ∈ isIntegralAux_34 x (l.val + 1) := by
  refine ⟨Pi.single l 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = l
    · subst h; simpa using isIntegral_one
    · simpa [Pi.single_apply, h] using isIntegral_zero
  · have : i ≠ l := by rintro rfl; omega
    simp [Pi.single_apply, this]
  · simp [Pi.single_apply, ite_smul]
/-- 改写后证明该量非负。 -/
theorem valueNonneg_70 (v : FinitePlace K) (c : K) : 0 ≤ v c := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]; exact norm_nonneg _
/-- 改写后证明至多为一。 -/
theorem oneBound_25 (v : FinitePlace K) {c : K} (hc : IsIntegral ℤ c) :
    v c ≤ 1 := by
  obtain ⟨r, rfl⟩ : ∃ r : 𝓞 K, (r : K) = c := ⟨⟨c, hc⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K v.maximalIdeal r
/-- 化简后证明属于weierstrassPE。 -/
theorem isIntegralZeroMulVecZeroMem (A : FCS K n) (a : FinitePlace K → Fin n → ℕ) : (0 : Fin n → K) ∈ weierstrassPE A a := by
  refine ⟨fun _ => isIntegral_zero, fun v _ i => ?_⟩
  simp only [mulVec_zero, Pi.zero_apply, map_zero]
  exact zpow_nonneg (Nat.cast_nonneg _) _
/-- 改写后证明属于weierstrassPE。 -/
theorem addMembership_9 {A : FCS K n} {a : FinitePlace K → Fin n → ℕ} {y z : Fin n → K}
    (hy : y ∈ weierstrassPE A a) (hz : z ∈ weierstrassPE A a) : y + z ∈ weierstrassPE A a := by
  refine ⟨fun j => (hy.1 j).add (hz.1 j), fun v hvAux i => ?_⟩
  rw [mulVec_add, Pi.add_apply]
  exact (FinitePlace.add_le v _ _).trans (max_le (hy.2 v hvAux i) (hz.2 v hvAux i))
/-- 逐步推得属于weierstrassPE。 -/
theorem imageMembership {A : FCS K n} {a : FinitePlace K → Fin n → ℕ} {c : K} (hc : IsIntegral ℤ c)
    {z : Fin n → K} (hz : z ∈ weierstrassPE A a) : c • z ∈ weierstrassPE A a := by
  refine ⟨fun j => hc.mul (hz.1 j), fun v hvAux i => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  calc v c * v ((A.fin v *ᵥ z) i) ≤ 1 * v ((A.fin v *ᵥ z) i) :=
        mul_le_mul_of_nonneg_right (oneBound_25 v hc) (valueNonneg_70 v _)
    _ ≤ _ := by rw [one_mul]; exact hz.2 v hvAux i
/-- 由sum_induction推出属于weierstrassPE。 -/
theorem sumMembership_20 {A : FCS K n} {a : FinitePlace K → Fin n → ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ weierstrassPE A a) : ∑ i ∈ s, f i ∈ weierstrassPE A a :=
  Finset.sum_induction f (· ∈ weierstrassPE A a) (fun _ _ => addMembership_9) (isIntegralZeroMulVecZeroMem A a) h
/-- 由Submodule.span构造submodAux_282。 -/
def submodAux_282 (X : Fin n → Fin n → ℂ) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (X '' {i | i.val < k})
/-- 由span_mono推出submodAux_282的上界。 -/
theorem submodBound_46 (X : Fin n → Fin n → ℂ) {k k' : ℕ} (h : k ≤ k') :
    submodAux_282 X k ≤ submodAux_282 X k' :=
  Submodule.span_mono (Set.image_mono fun i (hi : i.val < k) => lt_of_lt_of_le hi h)
/-- 由定义得属于submodAux_282。 -/
theorem submodMembership_102 (X : Fin n → Fin n → ℂ) (l : Fin n) : X l ∈ submodAux_282 X (l.val + 1) :=
  Submodule.subset_span ⟨l, Nat.lt_succ_self _, rfl⟩
/-- 分情形证明属于submodAux_282。 -/
theorem sumMemSubmod_4 (X : Fin n → Fin n → ℂ) {k : ℕ} (c : Fin n → ℂ)
    (hc : ∀ i : Fin n, k ≤ i.val → c i = 0) : ∑ i, c i • X i ∈ submodAux_282 X k := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : i.val < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  · rw [hc i (not_lt.mp h), zero_smul]; exact Submodule.zero_mem _
/-- 由整数约束推出所需的c存在。 -/
theorem sumEq_143 {X : Fin n → Fin n → ℂ} {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ submodAux_282 X k) :
    ∃ c : Fin n → ℂ, (∀ i : Fin n, k ≤ i.val → c i = 0) ∧ u = ∑ i, c i • X i := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hu
  refine ⟨l, fun i hi => (Finsupp.mem_supported' ℂ l).mp hl i (by simp; omega), ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
/-- 用归纳法证明submodAux_282的上界。 -/
theorem submodBound_23 (X Y : Fin n → Fin n → ℂ)
    (h : ∀ l : Fin n, Y l - X l ∈ submodAux_282 X l.val) (k : ℕ) : submodAux_282 X k ≤ submodAux_282 Y k := by
  have key : ∀ m, ∀ l : Fin n, l.val = m → X l ∈ submodAux_282 Y (l.val + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hl
      have hsub : submodAux_282 X l.val ≤ submodAux_282 Y (l.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have hi' : i.val < l.val := hi
        exact submodBound_46 Y (by omega) (ih i.val (by omega) i rfl)
      have hXY : X l = Y l - (Y l - X l) := by abel
      rw [hXY]
      exact Submodule.sub_mem _ (submodMembership_102 Y l) (hsub (h l))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i.val < k := hi
  exact submodBound_46 Y (by omega) (key _ i rfl)
/-- 用指数函数定义matrixPoly。 -/
def matrixPoly (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => (Real.exp (-b w i) : ℂ)) * (A.inf w).map w.embedding
/-- 逐点定义embeddingAux_3。 -/
def embeddingAux_3 (w : InfinitePlace K) (z : Fin n → K) : Fin n → ℂ := fun k => w.embedding (z k)
/-- 改写后证明范数恒等式。 -/
theorem matrixPolyEqExp (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ‖(matrixPoly A b w *ᵥ embeddingAux_3 w z) i‖ = Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) := by
  have hz : embeddingAux_3 w z = w.embedding ∘ z := rfl
  rw [matrixPoly, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hz, ← RingHom.map_mulVec,
    InfinitePlace.norm_embedding_eq]
/-- 逐点验证和式恒等式。 -/
theorem embeddingEq_3 (w : InfinitePlace K) (y z : Fin n → K) :
    embeddingAux_3 w (y + z) = embeddingAux_3 w y + embeddingAux_3 w z := by
  funext k; simp [embeddingAux_3]
/-- 逐点验证差恒等式。 -/
theorem embeddingEq (w : InfinitePlace K) (y z : Fin n → K) :
    embeddingAux_3 w (y - z) = embeddingAux_3 w y - embeddingAux_3 w z := by
  funext k; simp [embeddingAux_3]
/-- 逐点验证和式恒等式。 -/
theorem embeddingEq_2 (w : InfinitePlace K) (t : Fin n → K) (x : Fin n → Fin n → K) :
    embeddingAux_3 w (∑ i, t i • x i) = ∑ i, w.embedding (t i) • embeddingAux_3 w (x i) := by
  funext k; simp [embeddingAux_3, Finset.sum_apply, map_sum]
/-- 改写后证明w.embedding为零。 -/
theorem embeddingEqZero {w : InfinitePlace K} (hw : w.IsReal) (c : K) :
    (w.embedding c).im = 0 := by
  rw [← InfinitePlace.embedding_of_isReal_apply hw]; exact Complex.ofReal_im _
/-- 改写后证明matrixPoly为零。 -/
theorem matrixPolyEqZero (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ)
    {w : InfinitePlace K} (hw : w.IsReal) (r k : Fin n) : (matrixPoly A b w r k).im = 0 := by
  rw [matrixPoly, diagonal_mul, Matrix.map_apply, Complex.mul_im, Complex.ofReal_im,
    embeddingEqZero hw]
  simp
/-- 改写后证明IsUnit。 -/
theorem isUnitMatrixPoly (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K)
    (hA : IsUnit (A.inf w)) : IsUnit (matrixPoly A b w) := by
  refine IsUnit.mul ?_ (hA.map w.embedding.mapMatrix)
  rw [isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
/-- 由h1推出LinearIndependent。 -/
theorem linearIndependentGtEmbedding {x : Fin n → Fin n → K} (hx : LinearIndependent K x)
    (w : InfinitePlace K) : LinearIndependent ℂ fun l => embeddingAux_3 w (x l) := by
  have h1 : IsUnit (Matrix.of x) := Matrix.linearIndependent_row_iff_isUnit.mp hx
  exact Matrix.linearIndependent_row_iff_isUnit.mpr (h1.map w.embedding.mapMatrix)
/-- 要求和式的上界。 -/
def ArithRothCond_30 (M : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    Prop :=
  ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
    ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • X i) (π j)‖ ≤
      2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • X l) (π i)‖ else 0
/-- 由定义得范数的上界。 -/
theorem ArithRothCond_30.subringBound_4 {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (h : ArithRothCond_30 M X π) {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ submodAux_282 X k) (j : Fin n) (hj : k ≤ j.val) :
    ‖(M *ᵥ u) (π j)‖ ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ u) (π i)‖ else 0 := by
  obtain ⟨c, hc, rfl⟩ := sumEq_143 hu
  exact h k c hc j hj
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 分情形证明所需的u存在。 -/
theorem evalE30 {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (hM : IsUnit M) (hX : LinearIndependent ℂ X) (hπ : ArithRothCond_30 M X π)
    (J : Fin n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ r, ‖(M *ᵥ X J) r‖ ≤ μ) :
    ∃ u ∈ submodAux_282 X J.val, (∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0) ∧
      ∀ i : Fin n, ‖(M *ᵥ (X J + u)) (π i)‖ ≤ (1 + 2 ^ n * n) * μ := by
  have hj : J.val ≤ n := J.isLt.le
  let e : Fin J.val → Fin n := Fin.castLE hj
  let Q : Matrix (Fin J.val) (Fin J.val) ℂ := fun i l => (M *ᵥ X (e l)) (π (e i))
  have hQ : ∀ (c : Fin J.val → ℂ) (i : Fin J.val),
      (Q *ᵥ c) i = (M *ᵥ ∑ l, c l • X (e l)) (π (e i)) := by
    intro c i
    show ∑ l, Q i l * c l = _
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmem : ∀ c : Fin J.val → ℂ, ∑ l, c l • X (e l) ∈ submodAux_282 X J.val := fun c =>
    Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e l, l.isLt, rfl⟩)
  have hz : ∀ c : Fin J.val → ℂ, Q *ᵥ c = 0 → c = 0 := by
    intro c hc
    set u := ∑ l, c l • X (e l)
    have h0 : ∀ i : Fin n, i.val < J.val → (M *ᵥ u) (π i) = 0 := by
      intro i hi
      have heiImpl : e ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← heiImpl, ← hQ, hc, Pi.zero_apply]
    have h1 : ∀ i : Fin n, (M *ᵥ u) (π i) = 0 := by
      intro i
      by_cases hi : i.val < J.val
      · exact h0 i hi
      · have hle := hπ.subringBound_4 (hmem c) i (not_lt.mp hi)
        have hs : (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) = 0 :=
          Finset.sum_eq_zero fun i' _ => by by_cases h : i'.val < J.val <;> simp [h, h0]
        rw [hs, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
    have h2 : M *ᵥ u = 0 := by
      funext r
      rw [← π.apply_symm_apply r]
      exact h1 _
    have h3 : u = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hM) (by rw [h2, mulVec_zero])
    funext i
    exact Fintype.linearIndependent_iff.mp (hX.comp e (Fin.castLE_injective hj)) c h3 i
  have hinj : Function.Injective Q.mulVec := fun c c' h =>
    sub_eq_zero.mp (hz _ (by rw [mulVec_sub, h, sub_self]))
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)) (fun i => -(M *ᵥ X J) (π (e i)))
  set u := ∑ l, c l • X (e l)
  have hlowAux : ∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0 := by
    intro i hi
    have heiImpl : e ⟨i.val, hi⟩ = i := Fin.ext rfl
    have h := congr_fun hc ⟨i.val, hi⟩
    rw [hQ, heiImpl] at h
    rw [mulVec_add, Pi.add_apply, h, add_neg_cancel]
  refine ⟨u, hmem c, hlowAux, fun i => ?_⟩
  have hC : 0 ≤ (1 + 2 ^ n * n : ℝ) * μ := by positivity
  by_cases hi : i.val < J.val
  · rw [hlowAux i hi, norm_zero]; exact hC
  have hs : (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) ≤ n * μ := by
    calc (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0)
        ≤ ∑ _i' : Fin n, μ := by
          refine Finset.sum_le_sum fun i' _ => ?_
          split_ifs with h
          · have h' := hlowAux i' h
            rw [mulVec_add, Pi.add_apply, add_eq_zero_iff_neg_eq] at h'
            rw [← h', norm_neg]; exact hμ _
          · exact hμ0
      _ = n * μ := by simp
  have hp : (2 : ℝ) ^ (i.val - J.val) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hu' := hπ.subringBound_4 (hmem c) i (not_lt.mp hi)
  rw [mulVec_add, Pi.add_apply]
  calc ‖(M *ᵥ X J) (π i) + (M *ᵥ u) (π i)‖ ≤ μ + 2 ^ n * (n * μ) := by
        refine (norm_add_le _ _).trans (add_le_add (hμ _) (hu'.trans ?_))
        exact mul_le_mul hp hs (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp)
          (by positivity)
    _ = (1 + 2 ^ n * n) * μ := by ring
/-- 用外延性验证和式恒等式。 -/
theorem sumEq_172 {M : Matrix (Fin n) (Fin n) ℂ} {Y : Fin n → ℂ} {V : Fin n → Fin n → ℂ}
    (τ : Fin n → ℂ) (hM : ∀ r k, (M r k).im = 0) (hY : ∀ k, (Y k).im = 0)
    (hV : ∀ l k, (V l k).im = 0) (r : Fin n) :
    (M *ᵥ (Y + ∑ l, ((τ l).re : ℂ) • V l)) r = (((M *ᵥ (Y + ∑ l, τ l • V l)) r).re : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Complex.mul_re, Complex.mul_im, hM, hY, hV,
      Complex.re_sum, Complex.im_sum]
end Arithmetic.Roth.Subspace.NormedAddCommGroupInnerProduct_5
end
end

/- P.M34399 -/
/- 按指标归纳，选取相差整系数组合的短向量。逐步累积的估计由判别式与常数 κ₃₃ 控制。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix NormedAddCommGroupInnerProduct_5
namespace NormedAddCommGroupInnerProduct_5
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由le_ciSup_of_le推出指数的上界。 -/
theorem expBound_20 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ infinitePlaceExp A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)
/-- 改写后证明infinitePlaceExp非负。 -/
theorem valueNonneg_182 (A : FCS K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ infinitePlaceExp A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)
/-- 由整数约束推出lam的上界。 -/
theorem lamBound_43 {A : FCS K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : LinearIndependentLamCond A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ maxIdealMem x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl
set_option maxHeartbeats 1500000 in
/-- 每一步只用较早的向量作整系数修正，使每个复嵌入处的坐标都受两个逐次极小值之较小者控制。 -/
theorem matrixPolyLeMin (A : FCS K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : LinearIndependentLamCond A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, ArithRothCond_30 (matrixPoly A b w) (fun l => embeddingAux_3 w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ weierstrassPE A a ∧ g l - x l ∈ isIntegralAux_34 x l.val ∧
      ∀ w i, ‖(matrixPoly A b w *ᵥ embeddingAux_3 w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have hLamNonneg_2 : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact valueNonneg_182 A b _
  have mulLeAdd : ∀ w r l, ‖(matrixPoly A b w *ᵥ embeddingAux_3 w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [matrixPolyEqExp, (hx.2 l).2.1]; exact expBound_20 A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have hq1Aux : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ weierstrassPE A a ∧ G l - x l ∈ isIntegralAux_34 x l.val ∧
      ∀ w i, ‖(matrixPoly A b w *ᵥ embeddingAux_3 w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have aevalElim_16 : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (matrixPoly A b w *ᵥ
            (embeddingAux_3 w (x J) + ∑ l, τ l • embeddingAux_3 w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(matrixPoly A b w *ᵥ (embeddingAux_3 w (x J) + ∑ l, τ l • embeddingAux_3 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, hlowAux, hbdAux⟩ := evalE30 (isUnitMatrixPoly A b w (hA w))
          (linearIndependentGtEmbedding hx.1 w) (hπ w) J (hLamNonneg_2 J) (fun r => mulLeAdd w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then embeddingAux_3 w (G l) else embeddingAux_3 w (x l) := ⟨_, fun _ => rfl⟩
        have htriAux : ∀ l : Fin n,
            Y l - embeddingAux_3 w (x l) ∈ submodAux_282 (fun l => embeddingAux_3 w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, ht0Aux, ht⟩ := (hG l hl).2.1
            rw [← embeddingEq, ht, embeddingEq_2]
            exact sumMemSubmod_4 _ _ fun i hi => by rw [ht0Aux i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, inl57, hτ⟩ :=
          sumEq_143 (submodBound_23 _ Y htriAux j hu)
        have inrAux_39 : ∑ l, τ l • Y l = ∑ l, τ l • embeddingAux_3 w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [inl57 l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, inl57, ?_, ?_⟩
        · rw [← inrAux_39, ← hτ]; exact hlowAux
        · rw [← inrAux_39, ← hτ]; exact hbdAux
      choose τ inl57 hsintAux_3 hsintAux using aevalElim_16
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have hIsReal : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint hsintAux_2 using fun l => hcov (ξ l) (hIsReal l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have hIsIntegralEq_33 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have hFinitePlaceEq_2 : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have aevalAux_80 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact hsintAux_2 l w
        · have hValueNeZero_17 : ξ l w = 0 := by
            rw [hξ, inl57 w l (not_lt.mp hl)]; simp
          rw [hFinitePlaceEq_2 l (not_lt.mp hl), hValueNeZero_17, map_zero, sub_zero, norm_zero]; exact hE
      have hGj : ∀ l : Fin n, l.val < j → G l ∈ isIntegralAux_34 x j := fun l hl => by
        have h1 := isIntegralInclusion (show l.val + 1 ≤ j by omega) (isIntegralMembership_3 x l)
        have h2 := isIntegralInclusion (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using addMemIsIntegral h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have hByEq_31 : g ∈ weierstrassPE A a := by
        refine addMembership_9 (hx.2 J).1 (sumMembership_20 _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact imageMembership (hIsIntegralEq_33 l) (hG l hl).1
        · rw [hFinitePlaceEq_2 l (not_lt.mp hl), zero_smul]; exact isIntegralZeroMulVecZeroMem A a
      have hIsIntegralEqBy_21 : g - x J ∈ isIntegralAux_34 x j := by
        rw [hg, add_sub_cancel_left]
        refine sumMemIsIntegral _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact isIntegralMembership_2 (hIsIntegralEq_33 l) (hGj l hl)
        · rw [hFinitePlaceEq_2 l (not_lt.mp hl), zero_smul]; exact isIntegralMembership x j
      have hMatrixPolyBound : ∀ w i, ‖(matrixPoly A b w *ᵥ embeddingAux_3 w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := matrixPoly A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (hLamNonneg_2 i) (hLamNonneg_2 J)
        obtain ⟨B, hBdefA⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [hBdefA]; positivity
        have hy : ‖(M *ᵥ (embeddingAux_3 w (x J) + ∑ l, ξ l w • embeddingAux_3 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (embeddingAux_3 w (x J) + ∑ l, ξ l w • embeddingAux_3 w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (embeddingAux_3 w (x J) + ∑ l, τ w l • embeddingAux_3 w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have hreImpl := sumEq_172 (M := M) (Y := embeddingAux_3 w (x J))
                (V := fun l => embeddingAux_3 w (G l)) (τ w) (matrixPolyEqZero A b hw)
                (fun k => embeddingEqZero hw _) (fun l k => embeddingEqZero hw _) (π w i)
              beta_reduce at hreImpl
              rw [hreImpl, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [hsintAux_3 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              lamBound_43 hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact hsintAux w i
        have hsplit : embeddingAux_3 w g = (embeddingAux_3 w (x J) + ∑ l, ξ l w • embeddingAux_3 w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • embeddingAux_3 w (G l) := by
          rw [hg, embeddingEq_3, embeddingEq_2]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have hErrBd : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embeddingAux_3 w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (aevalAux_80 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← hBdefA]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (lamBound_43 hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [hFinitePlaceEq_2 l (not_lt.mp hl), map_zero, zero_sub, hξ, inl57 w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (embeddingAux_3 w (x J) + ∑ l, ξ l w • embeddingAux_3 w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embeddingAux_3 w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            (add_le_add) hy (Finset.sum_le_sum fun l _ => hErrBd l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [hBdefA]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ hq1Aux)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [hBdefA, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases hLamEqDivEqMulInv : l = J
      · subst hLamEqDivEqMulInv
        rw [Function.update_self]
        exact ⟨hByEq_31, hIsIntegralEqBy_21, hMatrixPolyBound⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => hLamEqDivEqMulInv (Fin.ext h)
          omega
        rw [Function.update_of_ne hLamEqDivEqMulInv]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (hLamNonneg_2 i) (hLamNonneg_2 l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1Aux (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩
end NormedAddCommGroupInnerProduct_5
namespace NormedAddCommGroupInnerProduct_5
/-- 由Int.one_le_abs推出判别式的上界。 -/
theorem discrBound (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h
/-- 由多项式不等式推出对数的上界。 -/
theorem expBound_95 (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (kappa33 C n R d * logDiscr_5 K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (discrBound K)
  have hs1 : 1 ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  have hs2Aux : 1 + Real.log |(discr K : ℝ)| ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  obtain ⟨D, den12⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← den12] at hD hs2Aux ⊢
  obtain ⟨E, hBall2⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← hBall2]
  have hE1 : 1 ≤ E := by rw [hBall2]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← hBall2]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [kappa33]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * logDiscr_5 K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * logDiscr_5 K h₁ :=
        mul_le_mul_of_nonneg_left hs2Aux (by positivity)
      nlinarith [a1, a2]
end NormedAddCommGroupInnerProduct_5
/-- 改写后证明kappa33。 -/
theorem lamIsUnit {C : ℕ → ℕ} (hP : MatrixEquivCond) (hC : NumFieldFinrankCond_210 C) :
    NumFieldFinrankCond_39 (kappa33 C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T infinitePlaceAux_42 submoduleZMod_2 hF a b x lam hx
  have hA : ∀ w, IsUnit ((FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2).inf w) := fun w =>
    Matrix.linearIndependent_row_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (matrixPoly (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) b w) (fun l => embeddingAux_3 w (x l))
  obtain ⟨g, hg⟩ := matrixPolyLeMin (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, ht0Aux, hteqImpl⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => ht0Aux i (Fin.le_def.mp hi), by rw [← hteqImpl]; abel⟩
  · rw [← matrixPolyEqExp]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact expBound_95 C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact valueNonneg_182 _ _ _
    · rw [(hx.2 j).2.1]; exact valueNonneg_182 _ _ _
end Arithmetic.Roth.Subspace
end
end

/- P.M86300 -/
/- 对加权局部和取指数，化为所有无穷位及选定有限位上的乘积。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.CastNonneg
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明idealAbsNorm_2为正。 -/
private theorem valuePos_168 (v : FinitePlace K) : 0 < idealAbsNorm_2 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold idealAbsNorm_2
  exact_mod_cast Nat.pos_of_ne_zero h0
/-- 改写后证明指数恒等式。 -/
theorem expEq_51 {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (infinitePlaceAux_42 : InfinitePlace K → Fin n → Fin R)
    (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (infinitePlaceMult_3 (FCS.infMatrix L T infinitePlaceAux_42 submoduleZMod_2) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (valuePos_168 v),
      show ∀ (x : ℝ) (j : ℤ), x ^ (-j) = (x ^ j)⁻¹ from fun x j => zpow_neg x j, zpow_natCast]
end Arithmetic.Roth.Subspace.CastNonneg
end
end

/- P.M43552 -/
/- 从行列式的置换展开式，分别估计通常绝对值和非阿基米德绝对值。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix
variable {A : Type} [Field A]
/-- 化简后证明乘积恒等式。 -/
theorem equivEq_12 (v : AbsoluteValue A ℝ) {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : A) :
    v (((Equiv.Perm.sign σ : ℤ) : A) * x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
/-- 改写后证明和式的上界。 -/
theorem sumLeC_3 (v : AbsoluteValue A ℝ)
    (hvAux : ∀ p q : A, v (p + q) ≤ max (v p) (v q)) {ι : Type} (S : Finset ι) (f : ι → A)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, v (f i) ≤ c) : v (∑ i ∈ S, f i) ≤ c := by
  classical
  revert hf
  refine Finset.induction_on S ?_ ?_
  · intro _
    simpa using hc
  · intro i S hi ih hf
    rw [Finset.sum_insert hi]
    exact (hvAux _ _).trans (max_le (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))
/-- 整理多项式得AbsValMatrixCond_3。 -/
theorem matrixDetApply : AbsValMatrixCond_3 := by
  intro A _ v s P α a b E hE hα ha hb hP
  rw [Matrix.det_apply']
  have htermA : ∀ σ : Equiv.Perm (Fin s),
      v (((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) ≤
        E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
    intro σ
    rw [equivEq_12, map_prod]
    calc ∏ i, v (P (σ i) i) ≤ ∏ i, E * α (σ i) * min (a (σ i)) (b i) :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP _ _
      _ = E ^ s * (∏ i, α (σ i)) * ∏ i, min (a (σ i)) (b i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
          rw [Equiv.prod_comp σ α]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pow_nonneg hE s) (Finset.prod_nonneg fun i _ => hα i))
          refine le_min ?_ ?_
          · calc ∏ i, min (a (σ i)) (b i) ≤ ∏ i, a (σ i) :=
                  Finset.prod_le_prod₀ (fun i _ => le_min (ha _) (hb _)) fun i _ => min_le_left _ _
              _ = ∏ i, a i := Equiv.prod_comp σ a
          · exact Finset.prod_le_prod₀ (fun i _ => le_min (ha _) (hb _)) fun i _ => min_le_right _ _
  calc v (∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin s), v (((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) :=
        v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) :=
        Finset.sum_le_sum fun σ _ => htermA σ
    _ = (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring
/-- 逐步推得AbsValMaxCond。 -/
theorem matrixDetApply_2 : AbsValMaxCond := by
  intro A _ v hvAux s P β hP
  have hβ : ∀ i, 0 ≤ β i := fun i => (v.nonneg _).trans (hP i i)
  rw [Matrix.det_apply']
  refine sumLeC_3 v hvAux _ _ (Finset.prod_nonneg fun i _ => hβ i) fun σ _ => ?_
  rw [equivEq_12, map_prod]
  calc ∏ i, v (P (σ i) i) ≤ ∏ i, β (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP _ _
    _ = ∏ i, β i := Equiv.prod_comp σ β
end Arithmetic.Roth.Subspace
end
end
