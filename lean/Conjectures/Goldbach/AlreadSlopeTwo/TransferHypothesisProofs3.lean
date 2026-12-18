import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 -/

section -- P.M58982
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.NumFieldCond_7
open NumberField NumberField.mixedEmbedding Module Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.DerivationCharZeroCond
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 用carrier定义 submodAux_368。 -/ def submodAux_368 (hR : ArithAllDegreesFormCond_7) (m : ℕ) : Submodule ℤ (𝓞 F) :=
  { carrier := {x | RedBaseCond m x}
  , add_mem' hx hy := ((hR _ m).2.1 _ _ hx hy).1
    zero_mem' := by simpa using (hR (𝓞 F) m).1 0
    smul_mem' c x hx := by
      change RedBaseCond m (c • x)
      rw [zsmul_eq_mul]
      exact ((hR _ m).2.1 _ _ ((hR _ m).1 c) hx).2.2 }
/-- 用线性映射定义 euclideanMixedSpace_2。 -/ def euclideanMixedSpace_2 : 𝓞 F →+ euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp
    ((mixedEmbedding F).toAddMonoidHom.comp (algebraMap (𝓞 F) F).toAddMonoidHom)
/-- 求出 euclideanMixedSpace_2 a 的等价表达式。 -/ theorem euclideanEq (a : 𝓞 F) :
    euclideanMixedSpace_2 a = (euclidean.toMixed F).symm (mixedEmbedding F (a : F)) := rfl
/-- 给出 mixedSpaceAux_2 的逐点定义。 -/ private def mixedSpaceAux_2 (z : mixedSpace F) : mixedSpace F := (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)
/-- 求出 inner ℝ z ((euclidean.toMixed F).symm u) 的等价表达式。 -/ private theorem innerEqMixedSpace (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) = infinitePlaceIsReal_3 F (mixedSpaceAux_2 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infinitePlaceIsReal_3, mixedSpaceAux_2, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring
/-- 求出 infinitePlaceIsReal_3 F u (x * v) 的等价表达式。 -/ private theorem mulEq_427 (u x v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (x * v) = infinitePlaceIsReal_3 F (x * u) v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf
omit [NumberField F] in
/-- 逐点验证Function.Injective的等式。 -/ private theorem injectiveMixedSpace : Function.Injective (mixedSpaceAux_2 (F := F)) := by
  intro z z' h
  simp only [mixedSpaceAux_2, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this
/-- 求出 ‖(euclidean.toMixed F).symm m‖ ^ 2 的等价表达式。 -/ private theorem euclideanEqInfinitePlace (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 + ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
/-- 以 ‖z‖ 为上界。 -/ private theorem euclideanLeNorm (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixedSpaceAux_2 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  have hz : z = (euclidean.toMixed F).symm (euclidean.toMixed F z) := by simp
  conv_rhs => rw [hz]
  rw [euclideanEqInfinitePlace, euclideanEqInfinitePlace]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixedSpaceAux_2, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
/-- 给出 normAtPlace w m 的上界。 -/ private theorem normAtPlaceLeEuclidean (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [euclideanEqInfinitePlace]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨w, hw⟩ : {v : InfinitePlace F // v.IsReal}))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨w, hw'⟩ : {v : InfinitePlace F // v.IsComplex}))
/-- 给出 ‖(euclidean.toMixed F).symm (y * m)‖ 的上界。 -/ private theorem euclideanBound (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) : ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, euclideanEqInfinitePlace, euclideanEqInfinitePlace, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
/-- 给出 house (a : F) 的上界。 -/ theorem houseLeNorm_2 (a : 𝓞 F) : house (a : F) ≤ ‖euclideanMixedSpace_2 a‖ :=
  houseLeR fun w => by
    rw [← normAtPlace_apply w (a : F)]
    exact normAtPlaceLeEuclidean _ w
/-- 给出 ‖euclideanMixedSpace_2 a‖ 的上界。 -/ theorem normLeFinrank_8 (a : 𝓞 F) : ‖euclideanMixedSpace_2 a‖ ≤ finrank ℚ F * house (a : F) := by
  have h1 : ‖(euclidean.toMixed F).symm (1 : mixedSpace F)‖ ≤ finrank ℚ F := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 ?_
    rw [euclideanEqInfinitePlace]
    simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc := InfinitePlace.card_add_two_mul_card_eq_rank F
    have hd : 1 ≤ finrank ℚ F := finrank_pos
    have : Fintype.card {w : InfinitePlace F // w.IsReal} + Fintype.card {w : InfinitePlace F // w.IsComplex}
        ≤ finrank ℚ F ^ 2 := by
      unfold InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces at hc
      nlinarith
    exact_mod_cast this
  rw [euclideanEq, mul_comm]
  have h := euclideanBound (mixedEmbedding F (a : F)) 1 (house_nonneg _) fun w => by
    rw [normAtPlace_apply]
    exact houseBound w _
  rw [mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left h1 (house_nonneg _))
/-- 用反证法证明 1 ≤ ‖euclideanMixedSpace_2 a‖。 -/ theorem oneLeNorm_24 {a : 𝓞 F} (ha : a ≠ 0) : 1 ≤ ‖euclideanMixedSpace_2 a‖ := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  obtain ⟨w, hw⟩ := fractionalIdealLeFinrank (I := (1 : FractionalIdeal (𝓞 F)⁰ F))
    ((FractionalIdeal.mem_one_iff _).2 ⟨a, rfl⟩) ha'
  rw [FractionalIdeal.absNorm_one] at hw
  have hw1 : 1 ≤ w (a : F) := by
    by_contra h
    push_neg at h
    have : w (a : F) ^ finrank ℚ F < 1 := pow_lt_one₀ (by positivity) h finrank_pos.ne'
    norm_num at hw
    linarith
  rw [euclideanEq]
  exact hw1.trans ((normAtPlace_apply w (a : F)).symm.le.trans (normAtPlaceLeEuclidean _ w))
/-- 选取 M 使 0 < M。 -/ private theorem mulMemAdjoin_2 {L : Submodule ℤ (𝓞 F)} {Δ : 𝓞 F} (hValueNonneg_26 : Δ ≠ 0)
    (hΔ : ∀ t : 𝓞 F, Δ * t ∈ L) : ∃ M : ℕ, 0 < M ∧ ∀ t : 𝓞 F, (M : 𝓞 F) * t ∈ L := by
  refine ⟨Ideal.absNorm (Ideal.span {Δ}), ?_, fun t => ?_⟩
  · exact Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact hValueNonneg_26)
  · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {Δ}))
    rw [← hs, mul_comm s, mul_assoc]
    exact hΔ _
/-- 选取 k 使 k ≤ finrank ℚ F。 -/
theorem clogEq (hR : ArithAllDegreesFormCond_7) (reduced : NormedAddCommGroupInnerProduct_5) (m : ℕ) {Δ : 𝓞 F} (hValueNonneg_26 : Δ ≠ 0)
    (hΔ : ∀ t : 𝓞 F, RedBaseCond m (Δ * t)) : ∃ (k : ℕ) (β : Fin k → 𝓞 F), k ≤ finrank ℚ F ∧ (∀ j, RedBaseCond m (β j)) ∧ (∀ j, house ((β j : 𝓞 F) : F) ≤
        (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp (logRootDiscr F))) ∧ ∀ y : 𝓞 F, RedBaseCond m y → ∃ c : Fin k → ℤ, y = ∑ j, (c j : 𝓞 F) * β j ∧
        ∀ j, |(c j : ℝ)| ≤ (k : ℝ) ^ (Nat.clog 2 k + 1) * Real.exp (Real.log k * (1 + Real.log k / 2)) * (finrank ℚ F * house (y : F)) := by
  set L := submodAux_368 (F := F) hR m
  obtain ⟨k, v⟩ := Submodule.basisOfPid (RingOfIntegers.basis F) L
  have hk : k ≤ finrank ℚ F := by
    have h := Submodule.finrank_le L
    rwa [Module.finrank_eq_card_basis v, Fintype.card_fin, RingOfIntegers.rank] at h
  set ψ : 𝓞 F →+ euclidean.mixedSpace F := euclideanMixedSpace_2 with hDerivativeEqPow
  have injectiveAux_269 : Function.Injective ψ := by
    intro a a' h
    rw [hDerivativeEqPow, euclideanEq, euclideanEq] at h
    have h2 := (euclidean.toMixed F).symm.injective h
    exact RingOfIntegers.coe_injective ((mixedEmbedding_injective F) h2)
  set b : Fin k → euclidean.mixedSpace F := fun i => ψ (v i : 𝓞 F) with hBEqMat
  have hmem : ∀ z, z ∈ Submodule.span ℤ (Set.range b) ↔ ∃ p : L, ψ p = z := by
    intro z
    have h : (Set.range b) = (ψ.comp L.subtype.toAddMonoidHom).toIntLinearMap '' Set.range v := by
      rw [← Set.range_comp]
      rfl
    rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
    rfl
  set boundedDegreeRename_2 : Fin k → mixedSpace F := fun i => mixedEmbedding F ((v i : 𝓞 F) : F) with mixedSpaceMixedEmbedding
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range boundedDegreeRename_2) := by
    obtain ⟨M, hM, hML⟩ := mulMemAdjoin_2 hValueNonneg_26 (L := L) hΔ
    have hZImpl : ∀ p : L, mixedEmbedding F ((p : 𝓞 F) : F) ∈ Submodule.span ℝ (Set.range boundedDegreeRename_2) := by
      intro p
      let Φ : L →+ mixedSpace F := (mixedEmbedding F).toAddMonoidHom.comp
        ((algebraMap (𝓞 F) F).toAddMonoidHom.comp L.subtype.toAddMonoidHom)
      have hΦ : Φ p = ∑ i, v.repr p i • Φ (v i) := by
        conv_lhs => rw [← v.sum_repr p]
        rw [map_sum]
        simp only [map_zsmul]
      have hp : mixedEmbedding F ((p : 𝓞 F) : F) = ∑ i, (v.repr p i : ℝ) • boundedDegreeRename_2 i := by
        change Φ p = _
        rw [hΦ]
        exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
      rw [hp]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← (latticeBasis F).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj := hZImpl ⟨(M : 𝓞 F) * RingOfIntegers.basis F j, hML _⟩
    have he : mixedEmbedding F (((M : 𝓞 F) * RingOfIntegers.basis F j : 𝓞 F) : F) = (M : ℝ) • latticeBasis F j := by
      rw [latticeBasis_apply, integralBasis_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      simp
    simp only at hj
    rw [he] at hj
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have := Submodule.smul_mem _ (M : ℝ)⁻¹ hj
    rwa [smul_smul, inv_mul_cancel₀ hM', one_smul] at this
  have factorialAux_2 : finrank ℚ F ≤ k := by
    have h1 := finrank_range_le_card (R := ℝ) boundedDegreeRename_2
    rw [Fintype.card_fin] at h1
    unfold Set.finrank at h1
    have h2 : finrank ℝ (⊤ : Submodule ℝ (mixedSpace F)) ≤ finrank ℝ (Submodule.span ℝ (Set.range boundedDegreeRename_2)) := Submodule.finrank_mono htop
    rw [finrank_top, mixedEmbedding.finrank] at h2
    omega
  have hbmImpl : LinearIndependent ℝ boundedDegreeRename_2 := linearIndependent_of_top_le_span_of_card_eq_finrank htop
      (by rw [Fintype.card_fin, mixedEmbedding.finrank]; omega)
  have hb : LinearIndependent ℝ b := hbmImpl.map' (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr (euclidean.toMixed F).symm.injective)
  have smSpan52 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ 1 * ‖z‖ := by
    intro z hz hz0Aux
    obtain ⟨p, rfl⟩ := (hmem z).1 hz
    rw [one_mul]
    refine oneLeNorm_24 fun h => hz0Aux ?_
    rw [h, map_zero]
  set ρ' := house (Δ : F) * Real.exp (logRootDiscr F) with hLamBd4
  have hSpanGtWithLp : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    set p := mixedSpaceAux_2 (euclidean.toMixed F y)
    obtain ⟨α, hα, updateComm⟩ := mixedEmbeddingEqU (mixedEmbedding F (Δ : F) * p) fun t => by
      obtain ⟨q, hq⟩ := hy (ψ (Δ * t)) ((hmem _).2 ⟨⟨Δ * t, hΔ t⟩, rfl⟩)
      refine ⟨q, ?_⟩
      rw [← hq, hDerivativeEqPow, euclideanEq, innerEqMixedSpace, ← mulEq_427]
      push_cast
      rw [map_mul]
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [map_zero] at updateComm
      have hAlgebraMapEq_24 : (Δ : F) ≠ 0 := by exact_mod_cast hValueNonneg_26
      have hp0 : p = 0 := by
        have h1 : mixedEmbedding F ((Δ : F)⁻¹) * (mixedEmbedding F (Δ : F) * p) = p := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hAlgebraMapEq_24, map_one, one_mul]
        rw [← h1, ← updateComm, mul_zero]
      apply hy0
      have h2 : mixedSpaceAux_2 (euclidean.toMixed F y) = mixedSpaceAux_2 (euclidean.toMixed F 0) := by
        rw [map_zero]
        exact hp0.trans (by simp [mixedSpaceAux_2]; rfl)
      exact (euclidean.toMixed F).injective (injectiveMixedSpace h2)
    have hinAux : TraceHouseCond (id : 𝓞 F → 𝓞 F) α := by
      intro i
      obtain ⟨q, hq⟩ := (FractionalIdeal.mem_dual one_ne_zero).1 hα (i : F)
        ((FractionalIdeal.mem_one_iff _).2 ⟨i, rfl⟩)
      exact ⟨q, by simpa [Algebra.traceForm_apply] using hq.symm⟩
    have hlowAux := finrankFinrankPos_8 F α hinAux hα0
    have hupAux : house α ≤ house (Δ : F) * ‖y‖ := by
      refine houseLeR fun w => ?_
      rw [← normAtPlace_apply w α, updateComm]
      refine (normAtPlaceLeEuclidean _ w).trans ?_
      refine (euclideanBound _ p (house_nonneg (Δ : F)) fun w' => ?_).trans ?_
      · rw [normAtPlace_apply]
        exact houseBound w' _
      · exact mul_le_mul_of_nonneg_left (euclideanLeNorm y) (house_nonneg (Δ : F))
    have he : Real.exp (logRootDiscr F) * Real.exp (-logRootDiscr F) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 : ℝ) = Real.exp (logRootDiscr F) * Real.exp (-logRootDiscr F) := he.symm
      _ ≤ Real.exp (logRootDiscr F) * (house (Δ : F) * ‖y‖) := mul_le_mul_of_nonneg_left (hlowAux.trans hupAux) (Real.exp_pos _).le
      _ = ρ' * ‖y‖ := by rw [hLamBd4]; ring
  obtain ⟨b', hspan', hlen, hcoord⟩ := reduced (euclidean.mixedSpace F) k b 1 ρ' hb smSpan52 hSpanGtWithLp
  have hEuclidean : ∀ j, ∃ p : L, ψ p = b' j := fun j =>
    (hmem _).1 (hspan' ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose β hβ using hEuclidean
  refine ⟨k, fun j => (β j : 𝓞 F), hk, fun j => (β j).2, fun j => ?_, fun y hy => ?_⟩
  · exact (houseLeNorm_2 _).trans ((hβ j).symm ▸ hlen j)
  · have hyL : ψ y ∈ Submodule.span ℤ (Set.range b') := hspan' ▸ (hmem _).2 ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1 hyL
    refine ⟨c, injectiveAux_269 ?_, fun j => ?_⟩
    · rw [← hc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← zsmul_eq_mul, map_zsmul, hβ j]
    · have h := hcoord (fun j => (c j : ℝ)) j
      have hs : ∑ j, (c j : ℝ) • b' j = ψ y := by
        rw [← hc]
        exact Finset.sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℝ _ _
      rw [hs, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (normLeFinrank_8 y) (by positivity))
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.NumFieldCond_7
end
end

section -- P.M67713
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.NumFieldCond_7
open NumberField NumberField.mixedEmbedding Module Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.DerivationCharZeroCond
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 利用单调性证明与共轭绝对值有关的存在性结论。 -/ theorem finrankBound_62 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ / G + 1) ∧
      house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨tendsto16, b', hSpanGtWithLp, hb'⟩ := hb
  have hli : LinearIndependent ℚ (fun i => (b i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun z => Algebra.trace ℚ F (b' i * z)) hg
    simpa [Finset.mul_sum, map_sum, map_smul, hSpanGtWithLp] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  have hB : ∀ i, B i = (b i : F) := fun i => by simp [B]
  have hrepr : ∀ j, B.repr ξ j = Algebra.trace ℚ F (b' j * ξ) := by
    intro j
    conv_rhs => rw [← B.sum_repr ξ]
    simp [Finset.mul_sum, map_sum, hB, hSpanGtWithLp]
  have hG0Aux : 0 < G := by linarith
  refine ⟨fun i => ⌊B.repr ξ i⌋, fun i => ?_, ?_⟩
  · have hHouseEqBy_5 : house (b' i) ≤ 4 / G := by
      rw [le_div_iff₀ hG0Aux]
      exact hb' i
    have hr : |((B.repr ξ i : ℚ) : ℝ)| ≤ 4 * finrank ℚ F * house ξ / G := by
      rw [hrepr]
      calc _ ≤ finrank ℚ F * house (b' i * ξ) := traceFinrank _
        _ ≤ finrank ℚ F * (house (b' i) * house ξ) := by gcongr; exact house_mul_le _ _
        _ ≤ finrank ℚ F * (4 / G * house ξ) := by gcongr; exact house_nonneg _
        _ = 4 * finrank ℚ F * house ξ / G := by ring
    have h1 : (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) ≤ ((B.repr ξ i : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le (B.repr ξ i)
    have h2 : ((B.repr ξ i : ℚ) : ℝ) - 1 < (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast Int.sub_one_lt_floor (B.repr ξ i)
    have h3 : ((⌊B.repr ξ i⌋ : ℤ) : ℝ) = (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, abs_le]
    constructor <;> linarith [le_abs_self ((B.repr ξ i : ℚ) : ℝ), neg_abs_le ((B.repr ξ i : ℚ) : ℝ)]
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) = ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) := house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) := mul_le_mul ((houseBound_6 _).trans hq) (tendsto16 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _
/-- 选取 δ 使 δ ∈ differentIdeal ℤ (𝓞 F)。 -/ theorem differentIdealNeHouse : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscr F) := by
  set I : FractionalIdeal (𝓞 F)⁰ F := ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
  have hI : I ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    exact differentIdeal_ne_bot
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (logRootDiscr F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, logRootDiscr, mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    push_cast [Nat.cast_natAbs]
    rfl
  obtain ⟨u, hu, hubAux⟩ := hnormValuePos F I (fun _ => Real.exp (logRootDiscr F)) hI
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro rfl
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h := (hubAux w).1
    simp only [map_zero] at h
    have : 0 < finrankExp F * Real.exp (logRootDiscr F) := mul_pos hμ (Real.exp_pos _)
    linarith
  · refine houseLeR fun w => (hubAux w).2.trans (le_of_eq ?_)
    rw [finrankExp, show 2 * logRootDiscr F = logRootDiscr F + logRootDiscr F by ring, Real.exp_add]
    ring
/-- 给出 (Nat.clog 2 d : ℝ) 的上界。 -/ theorem clogLeLog_3 (d : ℕ) (hd : 1 ≤ d) : (Nat.clog 2 d : ℝ) ≤ 1 + 3 / 2 * Real.log d := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 1 := by omega
    subst this
    simp
  · have hc : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) h
    obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 d = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    have hlt := Nat.pow_pred_clog_lt_self 2 (x := d) (by omega)
    rw [ht] at hlt
    change 2 ^ t < d at hlt
    have hlt' : (2 : ℝ) ^ t < d := by exact_mod_cast hlt
    have diffExp : (t : ℝ) * Real.log 2 < Real.log d := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hlt'
    have h2 := Real.log_two_gt_d9
    rw [ht]
    push_cast
    have ht0Aux : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
/-- 给出 (d : ℝ) ^ (Nat.clog 2 d + j) 的上界。 -/ theorem clogLeExp_4 (d : ℕ) (hd : 1 ≤ d) (j : ℕ) :
    (d : ℝ) ^ (Nat.clog 2 d + j) ≤ Real.exp ((j + 1 + 3 / 2 * Real.log d) * Real.log d) := by
  have hd0Aux : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have he : (d : ℝ) ^ (Nat.clog 2 d + j) = Real.exp (((Nat.clog 2 d + j : ℕ) : ℝ) * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd0Aux]
  rw [he]
  apply Real.exp_le_exp.2
  have hc := clogLeLog_3 d hd
  push_cast
  nlinarith
/-- 利用单调性证明对数的比较关系。 -/ theorem clogLeExp_3 {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) {G z h : ℝ} (hG : 1 ≤ G)
    (hz : 2 * Real.log (2 * G) ≤ z) (listHeightLog : 0 ≤ h) (hh : h ≤ 2 * d * G) :
    (k : ℝ) ^ (Nat.clog 2 k + 1) * Real.exp (Real.log k * (1 + Real.log k / 2)) * (d * h) ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := by
  have hd0Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hLogEqLogNatCastNonneg_17 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hKStrictBound : Real.log k ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0Aux
    · simpa using hL
    · exact Real.log_le_log (by exact_mod_cast hk0Aux) (by exact_mod_cast hk)
  have hA : (k : ℝ) ^ (Nat.clog 2 k + 1) ≤ (d : ℝ) ^ (Nat.clog 2 d + 1) := (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) _).trans
      (pow_le_pow_right₀ hd0Aux (by have := Nat.clog_mono_right 2 hk; omega))
  have hB : Real.exp (Real.log k * (1 + Real.log k / 2)) ≤ Real.exp (Real.log d * (1 + Real.log d / 2)) := Real.exp_le_exp.2 (by nlinarith)
  have hC : (d : ℝ) * h ≤ 2 * d ^ 2 * G := by nlinarith
  have hP := clogLeExp_4 d hd 3
  push_cast at hP
  have hG2Aux : (0 : ℝ) < 2 * G := by linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc (k : ℝ) ^ (Nat.clog 2 k + 1) * Real.exp (Real.log k * (1 + Real.log k / 2)) * (d * h)
      ≤ (d : ℝ) ^ (Nat.clog 2 d + 1) * Real.exp (Real.log d * (1 + Real.log d / 2)) * (2 * d ^ 2 * G) :=
        mul_le_mul (mul_le_mul hA hB (Real.exp_pos _).le (by positivity)) hC
          (mul_nonneg (by positivity) listHeightLog) (by positivity)
    _ = 2 * G * ((d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp (Real.log d * (1 + Real.log d / 2))) := by
        rw [show Nat.clog 2 d + 3 = (Nat.clog 2 d + 1) + 2 by ring, pow_add]
        ring
    _ ≤ 2 * G * (Real.exp ((3 + 1 + 3 / 2 * Real.log d) * Real.log d) * Real.exp (Real.log d * (1 + Real.log d / 2))) := by
        gcongr
    _ = 2 * G * Real.exp ((3 + 1 + 3 / 2 * Real.log d) * Real.log d + Real.log d * (1 + Real.log d / 2)) := by rw [Real.exp_add]
    _ ≤ 2 * G * Real.exp (100 * (1 + Real.log d) ^ 2) := by
        gcongr
        nlinarith
    _ = Real.exp (Real.log (2 * G) + 100 * (1 + Real.log d) ^ 2) := by
        rw [Real.exp_add, Real.exp_log hG2Aux]
    _ ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := Real.exp_le_exp.2 (by linarith)
/-- 给出 4 * d * h / G + 1 的上界。 -/ theorem addLeExp_4 {d : ℕ} (hd : 1 ≤ d) {G z h : ℝ} (hG : 1 ≤ G)
    (hz : 2 * Real.log (2 * G) ≤ z) (hh : h ≤ Real.exp z) : 4 * d * h / G + 1 ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := by
  have hG0Aux : 0 < G := by linarith
  have hG2Aux : (0 : ℝ) < 2 * G := by linarith
  have hd0Aux : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have e2 : Real.exp (2 * Real.log (2 * G)) = (2 * G) ^ 2 := by
    rw [two_mul (Real.log _), Real.exp_add, Real.exp_log hG2Aux]
    ring
  have hValueEqZero_24 : (2 * G) ^ 2 ≤ Real.exp z := e2 ▸ Real.exp_le_exp.2 hz
  set t := Real.exp z / (2 * G) with ht
  have ht1Aux : 1 ≤ t := by
    rw [ht, le_div_iff₀ hG2Aux]
    nlinarith
  have hrhs : Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) = Real.exp (100 * (1 + Real.log d) ^ 2) * t := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hG2Aux, ht]
    field_simp
  have hlhs : 4 * d * h / G + 1 ≤ (8 * d + 1) * t := by
    have h1 : 4 * d * h / G ≤ 8 * d * t := by
      rw [ht, div_le_iff₀ hG0Aux]
      have : 8 * (d : ℝ) * (Real.exp z / (2 * G)) * G = 4 * d * Real.exp z := by
        field_simp
        ring
      rw [this]
      nlinarith
    nlinarith
  have hd' : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log hd0Aux).symm
  have hbig : 8 * (d : ℝ) + 1 ≤ Real.exp (100 * (1 + Real.log d) ^ 2) := by
    have hmarkedImpl : Real.exp (100 + Real.log d) ≤ Real.exp (100 * (1 + Real.log d) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_add, ← hd'] at hmarkedImpl
    have := Real.add_one_le_exp (100 : ℝ)
    have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  rw [hrhs]
  exact hlhs.trans (mul_le_mul_of_nonneg_right hbig (by linarith))
/-- 用多项式估计证明对数的比较关系。 -/ theorem cardLePow {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n) {l H : ℝ} (hl : 0 ≤ l) (hH : 1 ≤ H)
    (hLogBound_65 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l)) :
    3 * Real.log (2 * (32 * (d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp l * H)) ≤ 40 * (n : ℝ) ^ 3 * ((1 + Real.log d) ^ 2 + l) := by
  have hd0Aux : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hc := clogLeLog_3 d hd
  have hN : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have diffExp : Real.log (2 * (32 * (d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp l * H)) =
      6 * Real.log 2 + ((Nat.clog 2 d : ℝ) + 3) * Real.log d + l + Real.log H := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp, h32]
    push_cast
    ring
  rw [diffExp]
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  set N := (n : ℝ) ^ 3
  have p1 : Real.log d ≤ N * Real.log d := by nlinarith
  have p2 : Real.log d ^ 2 ≤ N * Real.log d ^ 2 := by nlinarith [sq_nonneg (Real.log d)]
  have p3A : l ≤ N * l := by nlinarith
  have primrecGtPair : (Nat.clog 2 d : ℝ) * Real.log d ≤ (1 + 3 / 2 * Real.log d) * Real.log d := mul_le_mul_of_nonneg_right hc hL
  have primrecGt : N * Real.log 2 ≤ 7 / 10 * N := by nlinarith
  nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.NumFieldCond_7
end
end

section -- P.M27612
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.NumFieldCond_7
variable {F : Type} [Field F] [NumberField F]
/-- 证明 logRootDiscr F 非负。 -/ private theorem valueNonneg_48 : 0 ≤ logRootDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 化简后得到 varLocalHeight (1 : 𝓞 F) = 0。 -/ private theorem valueEqZero_330 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [varLocalHeight, h]
/-- 化简后得到 varLocalHeight (0 : 𝓞 F) = 0。 -/ private theorem valueEqZero_390 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [varLocalHeight, h]
/-- 给出 house (x : F) 的上界。 -/ private theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _
/-- 证明 varLocalHeight a ≤ Real.log B。 -/ private theorem logBound_76 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    varLocalHeight a ≤ Real.log B := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)
/-- 选取 e 使 e none = ∅。 -/ private theorem emptyEq_7 {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩
/-- 借助整数运算证明 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d。 -/ private theorem clogLeMul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega
/-- 分情况证明条件 TypCondCond。 -/ theorem basisFinrank_2 : TypCondCond := by
  intro hR hcomapEq hENNRealBound reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, hNormLeD, hValueNonneg, hMinLeRightEq⟩ := differentIdealNeHouse (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with hPeriodPairEq_2
  have hValueNonneg_26 : Δ ≠ 0 := pow_ne_zero _ hValueNonneg
  have hMulEqHcomapEq : ∀ t : 𝓞 F, RedBaseCond n (Δ * t) := fun t => hcomapEq F n δ t hNormLeD
  obtain ⟨k, β, factorialAux_2, hFactorialClogEq, formHeightAux_10, hCStrictBound⟩ := clogEq hR reduced n hValueNonneg_26 hMulEqHcomapEq
  set d := finrank ℚ F with hdd
  set l := logRootDiscr F with hl
  have hAlgNeZero : 0 ≤ l := valueNonneg_48
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with hLog4
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ hd1Aux
  have exp149 : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp hAlgNeZero
  have hExpEq_93 : 1 ≤ K * Real.exp l * H := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) exp149
  have hG1Aux : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * finrankExp F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ hd1Aux (by omega)
    calc 16 * (d : ℝ) * finrankExp F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [finrankExp]
          ring
      _ ≤ 32 * K * Real.exp l * H := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨coeffEqSign, hbf, hHframe_3⟩ := hENNRealBound F Δ G hValueNonneg_26 hframe
  have hRem : ∀ i, RedBaseCond n (coeffEqSign i) := fun i => by
    obtain ⟨t, ht⟩ := hHframe_3 i
    rw [ht]
    exact hMulEqHcomapEq t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := emptyEq_7 (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := factorialAux_2
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim coeffEqSign β) with hm
  have hRem_2 : RedBaseCond n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have hflat0 : RedBaseCond n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have hByEq_570 : ∀ o, RedBaseCond n (m o) := by
    rintro (_ | i | j)
    · exact hRem_2
    · exact hRem i
    · exact hFactorialClogEq j
  have hByEq_511 : ∀ o, varLocalHeight (m o) ≤ x := by
    rintro (_ | i | j)
    · exact valueEqZero_330.trans_le hx0
    · exact logBound_76 (by linarith) (hbf.1 i)
    · refine logBound_76 (by linarith) ((formHeightAux_10 j).trans ?_)
      have hKBound : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast factorialAux_2) _).trans
          (pow_le_pow_right₀ hd1Aux (by have := Nat.clog_mono_right 2 factorialAux_2; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul hKBound (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have hLogBound_65 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1Aux) (Real.one_le_exp (by linarith))
      linarith
    have hAlgebraMapEqAeval_3 : house (δ : F) ≤ B := hMinLeRightEq.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have hHouseEqBy_8 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [hPeriodPairEq_2]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) hAlgebraMapEqAeval_3 _)
    have independentAux_2 : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) hHouseEqBy_8
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) independentAux_2
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, clogLeMul d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hByEq_570 o
    · rw [Function.extend_apply' _ _ _ h]
      exact hflat0
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hByEq_511 o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, valueEqZero_390]
      exact hx0
  · have := cardLePow (d := d) hd hn hAlgNeZero exp149 hLogBound_65
    simpa [logFinrank_4] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + logFinrank_5 F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, hrem⟩ := finrankBound_62 hG1Aux hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * coeffEqSign i with remAux_5
    have hRemEqSum : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (coeffEqSign i : F) := by
      rw [remAux_5]
      push_cast
      rfl
    have hRemEqBy : RedBaseCond n rem := by
      have hyL : y ∈ submodAux_368 hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * coeffEqSign i ∈ submodAux_368 hR n := Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show coeffEqSign i ∈ submodAux_368 hR n from hRem i)
      exact (submodAux_368 hR n).sub_mem hyL hs
    have hHouseEq_5 : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := hRemEqSum ▸ hrem
    obtain ⟨c', hc', hNormEqBy_2⟩ := hCStrictBound rem hRemEqBy
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map, Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * coeffEqSign i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', remAux_5]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (addLeExp_4 hd hG1Aux hxz
            ((houseLeExp y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (hNormEqBy_2 j).trans (clogLeExp_3 hd factorialAux_2 hG1Aux hxz (house_nonneg _) hHouseEq_5)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M74408
open NumberField
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
/-- 给出 100 * n ^ 2 * (6 * n * a + 1) * b 的上界。 -/ private theorem finsuppLeCardOfDepth {n Q V a b : ℕ} (hn : 0 < n) (hNLeQ : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hNLeQ 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring
set_option maxRecDepth 8192 in
/-- 逐步推得条件 CardCondCond_8。 -/ theorem hcountPar : CardCondCond_8 := by
  intro logNonneg_4 finrankAux_26 baseAux_25 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨hLogNonneg_6, hrUImpl, -⟩, -⟩ := logNonneg_4 h
  obtain ⟨⟨hQ, hn, hNLeQ, hV, htU⟩, ⟨-, hpU, -⟩, hcountA, -, ⟨hH, -, -, -, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := hcountA G.r G.r_le
  have hcnt : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (finsuppLeCardOfDepth hn hNLeQ hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ hcnt
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  have extAux : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans hLogNonneg_6
  have hSigma : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans hLogNonneg_6
  have hPowEqPowLePowRight_76 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ extAux (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ extAux (by norm_num)).trans hPowEqPowLePowRight_76
  have ht : (100 : ℝ) ≤ t := hSigma.trans hUt
  have hK : 4 ≤ E.WidthExpThry.max5 n * 530 := by
    unfold E.WidthExpThry.max5
    omega
  have hPowEqPowLePowRight_64 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have hT0Aux : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hParEq : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hJ0Aux : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans hPowEqPowLePowRight_64
  have hMulEq_104 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, hT0Aux, ?_⟩, ⟨?_, hcnt⟩, baseAux_25 h _ ?_, fun i hi => ?_⟩
  ·
    exact mul_le_mul hParEq ((le_mul_of_one_le_left hT0Aux (one_le_pow₀ hQ1Aux)).trans hJX) hT0Aux (by linarith)
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hrUImpl
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold insertRange
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have hrUImpl_2 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUImpl
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have hi0Aux : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hMulEqMulLeMulOfNonnegLeft_2 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have ht2Aux : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) ht2Aux
    have hptAux : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) ht2Aux]
    have addBd7 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have hVJ : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right hParEq hJ0Aux
    have hprodA : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := mul_nonneg (by linarith [hℓ.1]) hi0Aux
    refine hInt (expLogFinrank S V U J t) (finrankAux_26 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => baseAux_25 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold insertRange
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

section -- P.M47113
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 给出 house (x : F) 的上界。 -/ private theorem houseLeExpForCoordinate1 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (varLocalHeight x) := by
  unfold varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _
/-- 改写后证明 MatrixCond_2 P (fun _ : Unit => ω)。 -/ private theorem matrixCondGt_3 {A : SmMask} {C : Type} (ω : C → A.psIdl) (h : ∃ b, ω b = 1)
    (P : A.PrA) : MatrixCond_2 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1
/-- 给出 a * Real.exp (z + 2 * x) 的上界。 -/ private theorem evalLeMax {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (cardFinset : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) : a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e3A : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have e4 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have e5 : a * Real.exp (z + 2 * x) = a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [e5, e4]
  gcongr
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith
/-- 利用单调性证明基数的比较关系。 -/ private theorem univLePow_2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero, Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact univLePow_2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring
/-- 给出 Fintype.card (CardCarrier_2 m r) 的上界。 -/ private theorem cardLePow_22 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2 r m
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : NumFieldMatrixUnitHouseData s m ℓ H T)
/-- 以 m * (r + 1) ^ m 为上界。 -/ private theorem sumLePow_27 : ∑ I : NumFieldFinrankCond_17 Φ, cardFlag Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : NumFieldFinrankCond_17 Φ, cardFlag Φ I ≤ ∑ _I : NumFieldFinrankCond_17 Φ, m := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (NumFieldFinrankCond_17 Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m := Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (cardLePow_22 m r))
    _ = m * (r + 1) ^ m := mul_comm _ _
/-- 证明 cardFlagFlag Φ z 非负。 -/ private theorem valueNonneg_373 (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ cardFlagFlag Φ z := Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)
/-- 给出 cardFlagFlag Φ z 的上界。 -/ private theorem powBoundAux_1428 (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    cardFlagFlag Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc cardFlagFlag Φ z ≤ ∑ I : NumFieldFinrankCond_17 Φ, (cardFlag Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : NumFieldFinrankCond_17 Φ, cardFlag Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sumLePow_27 Φ) hb
/-- 改写后证明 matrixAux_292 Φ I ∅ = 0。 -/ private theorem matrixEqZero_172 (I : NumFieldFinrankCond_17 Φ) : matrixAux_292 Φ I ∅ = 0 := by
  unfold matrixAux_292
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [phaseAux, h1]
/-- 求出 ∑ J, matrixAux_292 Φ I J * (c J : 𝓞 F) 的等价表达式。 -/ private theorem matrixEqPhase (I : NumFieldFinrankCond_17 Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, matrixAux_292 Φ I J * (c J : 𝓞 F) = phaseAux_6 s Φ.g I.1 c := by
  unfold matrixAux_292 phaseAux_6
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring
/-- 逐点验证和的等式。 -/ private theorem elimEq_127 (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ NumFieldFinrankCond_17 Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (cardFlag Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]
end Flag
/-- 用归纳法证明和的比较关系。 -/ private theorem elimGt_35 (cardFinset_4 : NumFieldExpCond_2) (cardFinset_2 : BaseCardCond) {A : SmMask} {n : ℕ}
    (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : NumFieldMatrixUnitHouseData G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.psIdl) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z l)
    (hordAux : ∀ I, cardFlag Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, cardFlag Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hJA : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (realAux_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDU : 4 * D ≤ L.U * L.J)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (cardFlag Φ)) fun _ : Unit => j + 1) D c) : ∀ k ≤ j, L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
  have hByEq_244 : varLocalHeight (1 : A.psIdl) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have isCM4 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k succAux_15 =>
    intro hk
    have hValueEqZero_15 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have hLogEqBy_96 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) isCM4
      linarith
    have hValueEqZero_19 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) isCM4
      linarith
    have h := cardFinset_2 L hU hbase (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hcardS]; omega, hbig, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact hordAux I
        · simp only [Sum.elim_inr]
          omega, by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hLogEqBy_96]; linarith, by omega⟩
      (by rw [hcardS]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hByEq_244 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N, fun l => ?_, fun β => ?_⟩) (succAux_15 (by omega))
    · have hupd : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) = Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (cardFlag Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
        · simp [Function.update]
      rw [hupd] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) * Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [smE] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [natDeg, inlInr_4, Pi.single_apply, phaseAux]
      · simp [natDeg, inlInr_4, Pi.single_apply, matrixEqZero_172]
      · simp [natDeg, inlInr_4, Pi.single_apply]
/-- 逐点验证和的等式。 -/ private theorem elimGt_43 (cardFinset_3 : MatrixCondCond_2) {A : SmMask} {n : ℕ} (L : LiftData A n)
    (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : NumFieldMatrixUnitHouseData G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (cardFlag Φ)) fun _ : Unit => j + 1) D c) :
    L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (matrixAux_292 Φ) fun _ : Unit => ω)
      (Sum.elim (cardFlag Φ) fun _ : Unit => j + 1) D c := by
  have h := ((cardFinset_3 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := NumFieldFinrankCond_17 Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h
/-- 用线性估计证明 4 * (a - b) ≤ c。 -/ private theorem mulLeC_5 {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith
/-- 用线性估计证明 4 * |a| ≤ c。 -/ private theorem mulLeC_6 {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith
/-- 用多项式估计证明 (100 : ℝ) ≤ L.U 等条件。 -/ private theorem powBoundAux_652 {A : SmMask} {n : ℕ} (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧ 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have h6Aux : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨hSigma, by exact_mod_cast hU.arithmeticAllDegreesFormLe.2.1, by exact_mod_cast hU.arithmeticAllDegreesFormLe.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0
set_option maxHeartbeats 1000000 in
/-- 用归纳法证明条件 CardCondHeightTransferCond。 -/ theorem hcardPowBound : CardCondHeightTransferCond := by
  intro hFlatEqBy cardFinset_4 argumentAux_35 cardFinset_5 matrixCond_92 cardFinset_2 argumentAux_25 flagAux_4 cardFinset_3 A n L hU H T G c₀ hScEqBy C _ _
    ω z z₀ honeA hω hxz hcard hzJ
  obtain ⟨hSigma, hn1, hnU, hUx, hJx, hPowEqBy_27⟩ := powBoundAux_652 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have hPowEqMulNonneg_19 : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have realAux_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have hJ0Aux : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hSizeEq : 4 * H ≤ L.J := hScEqBy.size.1
  have hT0Aux : 0 ≤ T := hScEqBy.size.2.1
  have hderivPowAt : 8 * T ≤ L.J := hScEqBy.size.2.2
  have hn0Aux : 0 < n := hU.arithmeticAllDegreesFormLe.2.1
  have hFlag_2 : ∀ b, 0 ≤ varLocalHeight (ω b) := fun b => (cardFinset_4 (ω b) 1).1.trans (cardFinset_4 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := honeA
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, hFlag_2 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have hMulEqBy_253 : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hMulEqLeMulOfPosRight_2 : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have hMulEqLeMulOfPosLeft_6 : P ≤ n * P := Nat.le_mul_of_pos_left P hn0Aux
  have hMulEqLeMulOfPosLeft_5 : M ≤ n * M := Nat.le_mul_of_pos_left M hn0Aux
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := hScEqBy.count.2
  have asIdealAux_4 : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have hPowEq_73 : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have e12Impl : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have subNeZero : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have hSubmodZModEq_2 : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have hMulEq_535 : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have hResEq_5 : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast hMulEqLeMulOfPosRight_2
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have hDivLeIffEq : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have cardAux_137 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have maxNonneg_9 : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (cardAux_137 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (cardAux_137 I) hx0
    unfold smE
    nlinarith
  have hSubmodEqEqBy : ∀ I : Finset (Fin G.r), smE L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold smE
    linarith
  have hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [maxNonneg_9 I, (hxz b).1]
  have hLtAux_16 : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + varLocalHeight (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have cardFinset : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, hFlag_2 b]
  have hPowEq_223 : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have hMulEq_127 : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [hPowEq_73]
  intro j
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j with
  | zero =>
    intro _
    have h0 := (cardFinset_3 L hU z (fun _ : Unit => ω) 0 0 0).1 (matrixCondGt_3 ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have hjR : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := argumentAux_25 L hU G c₀ hScEqBy j hj'
    rw [e12Impl] at hX
    have hAddEqBy_212 : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have hUO : ∑ I : NumFieldFinrankCond_17 (G.flag j hj'), cardFlag (G.flag j hj') I ≤ n * P := by
      refine (sumLePow_27 (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have hFlagEqSubLe : ∀ I, cardFlag (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have hFlagEqValueNonneg : 0 ≤ cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) := valueNonneg_373
        _ _ fun I => hx0.trans (maxNonneg_9 I)
    have hFlagLeMul : cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (powBoundAux_1428 _ _ hJ0Aux hSubmodEqEqBy).trans (mul_le_mul_of_nonneg_right ?_ hJ0Aux)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have hFlagNonneg : 0 ≤ (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) := (add_nonneg) (add_nonneg (mul_nonneg (by linarith) hJ0Aux) hFlagEqValueNonneg) (mul_nonneg hj0 (by linarith))
    have hD2Aux : (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right hjR hJ0Aux
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) hJ0Aux
        linarith
      have a3 := mul_le_mul_of_nonneg_right hResEq_5 hJ0Aux
      have a4A := mul_le_mul_of_nonneg_right hMulEq_535 hJ0Aux
      linarith
    have hsum : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (Sum.elim (fun _ :
        Unit => phaseAux G.s ∅) (matrixAux_292 (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((cardFinset_3 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [hcardS]; omega, hbig, ?_, ?_, by omega⟩
      · refine ((argumentAux_35 L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact hFlagEqSubLe I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.logA ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold LiftData.logA
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) := mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ hInfinitePlaceEq_2.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ hFlagNonneg
        have hk' := mul_le_mul_of_nonneg_left hD2Aux (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extAux := mul_le_mul_of_nonneg_right hSigma hΛ
        unfold LiftData.top
        linarith
    have hAddBound_21 : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul hjR (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := hDivLeIffEq
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 hJ0Aux
      linarith
    have hAddEq_271 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have hAddBound_47 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤ j * (35 * M) + 35 * M := by omega
    have hDBound_2 : (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have hE0 : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      (add_nonneg) (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, cardFlag (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have hs2Aux : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have hAlgSz5 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have hLogEq_31 : 0 ≤ (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [hDBound_2]
      exact add_nonneg hFlagEqValueNonneg hE0
    have hFlagHj : 4 * ((((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      mulLeC_5 hD2Aux (hPowEqMulNonneg_19.trans hPowEq_223) (mul_nonneg (by positivity) hJ0Aux)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [hcardS]; omega
    have hR3 : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have matroidAux_2 : 4 * |(((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J := mulLeC_6 hFlagNonneg hD2Aux (mul_nonneg (by positivity) hJ0Aux)
    have ofComplexAux_7 : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have hElimGtFlag : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact hFlagEqSubLe I
      · simp only [Sum.elim_inr]
        omega
    have hCardEqBy_53 : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have hZAux := cardFinset_5 L hU (smE L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => phaseAux G.s
        ∅) (matrixAux_292 (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ NumFieldFinrankCond_17 (G.flag j hj'))) (fun _ : Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) hCardEqBy_53 (by
        intro N hN b
        have hfl : RedBaseCond (j + 1) ((N : A.psIdl) * ω b) :=
          (hFlatEqBy A.psIdl n).2.2 (j + 1) _ hj ((hFlatEqBy A.psIdl n).2.1 _ _ ((hFlatEqBy A.psIdl n).1 N) (hω b)).2.2
        obtain ⟨c, hvalAux, hupAux, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : varLocalHeight ((N : A.psIdl) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + varLocalHeight (ω b)
            := by
            have h1 := (cardFinset_4 (N : A.psIdl) (ω b)).2.2.1
            have h2 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 N _ (hPowEqMulNonneg_19.trans hPowEq_223) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact evalLeMax (hwt I) ((houseLeExpForCoordinate1 _).trans (Real.exp_le_exp.mpr hlh)) (hLtAux_16 b)
            (cardFinset b) hx1 (cardAux_137 I)
        · rcases α with ⟨⟩ | I
          · have h1 : natDeg (Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 (G.flag j hj')))
              (.inl ()) c = (N : A.psIdl) * ω b := by
              rw [← hvalAux]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : natDeg (Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← hupAux I.1 I.2]
              exact matrixEqPhase _ I c
            rw [h1]
            simp)
    have subringEq_58 : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have hElimSubmodEq : L.MatAlg (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (Sum.elim (fun _ :
        Unit => phaseAux G.s ∅) (matrixAux_292 (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ NumFieldFinrankCond_17 (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ NumFieldFinrankCond_17 (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := hZAux
    have hSphereMem := matrixCond_92 L hU (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (Sum.elim (fun _
        : Unit => phaseAux G.s ∅) (matrixAux_292 (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M + j * (35 * M) + 2)
      ⟨hR1, hbig, hElimGtFlag, hR3, matroidAux_2, ofComplexAux_7⟩
      subringEq_58 hElimSubmodEq hPowEq_223 hMulEq_127 hsum
    rw [elimEq_127 (G.flag j hj') j] at hSphereMem
    have hlowAux := elimGt_35 cardFinset_4 cardFinset_2 L hU G hScEqBy.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + cardFlagFlag (G.flag j hj') (smE L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard hbig hFlagEqSubLe hj hs1 hs2Aux hAlgSz5 hx0 realAux_118 hLogEq_31 hFlagHj hSphereMem j le_rfl
    have hdrop := elimGt_43 cardFinset_3 L hU G (G.flag j hj') ω z _ _ j hlowAux
    have hHjEq := flagAux_4 L hU G c₀ hScEqBy j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg hE0]; exact hAddBound_21) (by rw [hSubmodZModEq_2]; exact hAddEq_271) (by
        convert hdrop using 2
        rw [hDBound_2]
        ring)
    clear hdrop hlowAux hSphereMem hsum hZAux hElimSubmodEq hX hY
    rw [subNeZero] at hHjEq
    have hPowBound_74 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((cardFinset_3 L hU _ _ _ _ _).2 hHjEq).2.1
    refine ((cardFinset_3 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact hAddBound_47
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M32560
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 用归纳法证明 K v 的线性无关性。 -/ private theorem linearIndependentAux_3 {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ hNeA => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases hvAux : v i' i = 0
      · simp [hvAux]
      · rw [ih (c i') (hi ▸ ho i i' hNeA hvAux) i' rfl, zero_mul]
/-- 用反证法证明矩阵的包含关系。 -/ private theorem phaseGt {A : SmMask} {r : ℕ} (s : Fin r → A.psIdl) (T : Finset (Fin r))
    (P : A.PrA) : MatrixCond_2 P fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1 := by
  refine linearIndependentAux_3 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' hNeA hvAux => ?_)
  · simp [Matrix.of_apply, phaseAux]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact hvAux (by simp only [Matrix.of_apply, phaseAux, h, ↓reduceIte, map_zero, WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hNeA (Subtype.ext h)⟩)
/-- 用toFun定义 toFunSubset。 -/ private def toFunSubset (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm
/-- 用I定义 insertAux_6。 -/ private def insertAux_6 {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩
/-- 分情况证明 (insertAux_6 a T) 的双射性。 -/ private theorem bijectiveInsert {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (insertAux_6 a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [insertAux_6, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩, Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩
/-- 用Equiv.ofBijective定义 zModElim。 -/ private def zModElim {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} := Equiv.ofBijective _ (bijectiveInsert ha)
/-- 求出 phaseAux s I (insert a J) 的等价表达式。 -/ private theorem phaseEq_3 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) : phaseAux s I (insert a J) = s a * phaseAux s I J := by
  unfold phaseAux
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => hJA (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]
/-- 求出 phaseAux s (insert a I) (insert a J) 的等价表达式。 -/ private theorem phaseEq_4 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) : phaseAux s (insert a I) (insert a J) = phaseAux s I J := by
  simp only [phaseAux, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hJA]
/-- 化简后得到 phaseAux s (insert a I) J = 0。 -/ private theorem phaseEqZero_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hJA : a ∉ J) : phaseAux s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => hJA (h (Finset.mem_insert_self a I))
  simp only [phaseAux, h, ↓reduceIte]
/-- 化简后得到phaseAux的包含关系。 -/ private theorem phaseEqInl {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    phaseAux s (zModElim ha β).1 (zModElim ha l).1 = matrixAux_31 Sum.inl Sum.inr (fun _ => s a)
      (inlInr_4 (fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [zModElim, Equiv.ofBijective_apply, matrixAux_31]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [insertAux_6, inlInr_4, phaseEq_3 s (hI I) (hI J), phaseEq_4 s (hI I) (hI J), phaseEqZero_2 s (hI J)]
/-- 逐点验证 L.CosDist z' w' o' D c。 -/ private theorem unfoldInjective (hB : BaseLiftCond) {A : SmMask} {n : ℕ} {L : LiftData A n}
    (hU : L.FieldEqSubmatrixCond) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.CosDist z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.psIdl} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) : L.CosDist z' w' o' D c := by
  classical
  unfold LiftData.CosDist at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : cardIffValEq (n := n) o' = fun q => cardIffValEq o (f.symm q.1, q.2) := funext fun q => by simp only [cardIffValEq, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]
/-- 给出 (t + 1) ^ (j + 1) + (t + 1) ^ j 的上界。 -/ private theorem powBd35 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith
/-- 以 (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 为上界。 -/ private theorem factorialBoundPolyEqLe (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤ (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (powBd35 t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega
/-- 以 (T.card + 1) ^ j 为上界。 -/ private theorem powersetLeCard {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le, ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) = ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 := Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) = ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := powBd35 T.card j
      omega
/-- 给出 ∑ I : {I // I ⊆ S}, (j - I.1.card) 的上界。 -/ private theorem cardLePow_24 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) := fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) := Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (powersetLeCard S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))
/-- 改写后证明 Fintype.card {I // I ⊆ S} = 2 ^ S.card。 -/ private theorem cardEq_194 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]
/-- 给出 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) 的上界。 -/ private theorem finsuppLeCard {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega
/-- 逐步推得 G.r + 1 ≤ L.U。 -/ private theorem addBound_228 {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.arithmeticAllDegreesFormLe.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h
/-- 用多项式估计证明 L.x ≤ L.J - (G.ℓ + 4 * L.x) * m 等条件。 -/ private theorem smallBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have pointsAux_13 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right pointsAux_13 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSigma (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have hSizeEq := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast addBound_228 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith
/-- 改写后证明和的比较关系。 -/ private theorem submodEqBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) : L.x ≤ smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I = L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold smE
    push_cast
    ring
  rw [e]
  exact smallBound hU hF h
/-- 改写后证明 0 ≤ ∑ l, (o l : ℝ) * z l 等条件。 -/ private theorem addLeTop_2 {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (hJA : ∀ l, z l ≤ J) : 0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (hJA l) (Nat.cast_nonneg _)
/-- 给出 2 * (κ * D + c * (lam ^ 2 * J / U)) 的上界。 -/ private theorem lamBound_60 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (hJA : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) : 2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) hJA
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) := mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith
/-- 用归纳法证明条件 CardCondHeightTransferCond_4。 -/ theorem sizeCastNonneg : CardCondHeightTransferCond_4 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have hJ0Aux : 0 ≤ L.J := by
    have := (smallBound hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  -- 对 S 作归纳，分别处理初始情形与归纳步骤。
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) * smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (toFunSubset G.r).sum_comp]
      simp [toFunSubset, smE]
    rw [hc, hD]
    exact unfoldInjective hB hU (toFunSubset G.r) (toFunSubset G.r) h1
      (fun _ => by simp [toFunSubset, smE])
      (fun _ _ => by simp [toFunSubset, phaseAux]) fun _ => by simp [toFunSubset]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => phaseAux G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => phaseGt G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set realAux_2 := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with maxNonneg_9
      set hLeSupOfLeLeftEq := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with hMap_293
      set hAsIdealEq := fun I I' : {I // I ⊆ S} => phaseAux G.s I.1 I'.1 with hwS
      set hImMono := fun I : {I // I ⊆ S} => k + 1 - I.1.card with hPrimrecSuccEqZero_7
      set hRatFuncEq := fun I : {I // I ⊆ S} => k - I.1.card with hAboveEqAboveBound
      set hElimEq_18 := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * realAux_2 I with hDX
      set ErgodicHeights := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * hLeSupOfLeLeftEq I with hPowEqLtTwoPowSelf_2
      set mvPBd4 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with hcXImpl
      set ratFunc_6 := (c₀ + 3) * (S.card + 1) ^ k - 3 with hcY
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := finsuppLeCard hU.arithmeticAllDegreesFormLe.2.1 hP1 hF.count.2
      have hSumSupp : ∑ I, hImMono I ≤ n * (G.r + 1) ^ n := cardLePow_24 S (k + 1) (by omega) hj
      have hsY : ∑ I, hRatFuncEq I ≤ n * (G.r + 1) ^ n := cardLePow_24 S k (by omega) (by omega)
      have hNLeAdd : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have hSubLeMul : (S.card + 1) ^ k ≤ (G.r + 1) ^ n := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hPowEq_734 : mvPBd4 ≤ (c₀ + 3) * (G.r + 1) ^ n := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have hRatFuncEq_4 : ratFunc_6 ≤ (c₀ + 3) * (G.r + 1) ^ n := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hSubLeMul)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [cardEq_194]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hNBound_5 := hF.count.1
      have hRealEq_12 : ∀ I, L.x ≤ realAux_2 I ∧ realAux_2 I ≤ L.J := fun I =>
        submodEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hPowerset : ∀ I, L.x ≤ hLeSupOfLeLeftEq I ∧ hLeSupOfLeLeftEq I ≤ L.J := fun I =>
        submodEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hSumEq_66 : 0 ≤ hElimEq_18 ∧ hElimEq_18 ≤ L.J * ((∑ I, hImMono I : ℕ) : ℝ) :=
        addLeTop_2 hImMono realAux_2 L.J (fun I => hx0.trans (hRealEq_12 I).1) fun I => (hRealEq_12 I).2
      have hSumEq_88 : 0 ≤ ErgodicHeights ∧ ErgodicHeights ≤ L.J * ((∑ I, hRatFuncEq I : ℕ) : ℝ) :=
        addLeTop_2 hRatFuncEq hLeSupOfLeLeftEq L.J (fun I => hx0.trans (hPowerset I).1) fun I => (hPowerset I).2
      have hSumEqBy_10 : ((∑ I, hImMono I : ℕ) : ℝ) + ((∑ I, hRatFuncEq I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : hElimEq_18 + ErgodicHeights ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have unitAux_4 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have hU0Aux : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at unitAux_4
      have ep3 : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (cardIffValEq (Sum.elim hImMono hRatFuncEq))
          (L.S.κ * (hElimEq_18 + ErgodicHeights) + ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) * L.logA) (mvPBd4 + ratFunc_6) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · have h := (hO L.S (Sum.elim hImMono hRatFuncEq) (by rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ L.U by omega)
        · unfold LiftData.logA LiftData.top
          have hc : ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show mvPBd4 + ratFunc_6 + 1 ≤ L.U by omega)
          exact lamBound_60 hU.lam.2.2 hJ0Aux hU0Aux (add_nonneg hSumEq_66.1 hSumEq_88.1) hD hc
            (by push_cast; linarith)
        · omega
      have hclosedAux := ((hSB L hU realAux_2 hAsIdealEq hImMono hElimEq_18 mvPBd4).2 hX).2.2.2.2.2 hLeSupOfLeLeftEq hAsIdealEq hRatFuncEq ErgodicHeights ratFunc_6 ep3 hY
      have invLeInv : L.ParTest (Sum.elim realAux_2 hLeSupOfLeLeftEq) (Sum.elim hImMono hRatFuncEq) (hElimEq_18 + ErgodicHeights) (mvPBd4 + ratFunc_6 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg hSumEq_66.1 hSumEq_88.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) hJ0Aux
          push_cast at hD this
          nlinarith
        · omega
      have hPl : InjectiveElimCond (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim hImMono hRatFuncEq) := ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, hPrimrecSuccEqZero_7, hAboveEqAboveBound]; omega⟩
      have hZAux : L.MatAlg (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU realAux_2 hLeSupOfLeLeftEq hAsIdealEq hAsIdealEq id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x) := mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (realAux_2 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [maxNonneg_9, hMap_293, smE]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [natDeg, hwS, mul_comm]⟩
      have hlh : varLocalHeight (G.s a) ≤ G.ℓ := by
        unfold varLocalHeight
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.normLeHeight a)
      have hOneEq_12 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (smallBound hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r := le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have hElimEq_46 := hSp L hU (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) (Sum.elim hImMono hRatFuncEq) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (hElimEq_18 + ErgodicHeights) (mvPBd4 + ratFunc_6 + 2) invLeInv hPl hZAux (by linarith) hOneEq_12
        (fun v hvAux => G.off a v (by exact_mod_cast hvAux)) hclosedAux
      have hmono := ((hSB L hU _ _ _ _ _).2 hElimEq_46).1 (hElimEq_18 + ErgodicHeights)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (factorialBoundPolyEqLe c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (zModElim ha l).1 = Sum.elim realAux_2 hLeSupOfLeLeftEq l := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hMap_293, smE, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (zModElim ha β).1.card = Sum.elim hImMono hRatFuncEq β := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hAboveEqAboveBound, hI]
          omega
      have hbalanced : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = hElimEq_18 + ErgodicHeights := by
        rw [← (zModElim ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hbalanced]
      exact unfoldInjective hB hU (zModElim ha) (zModElim ha) hmono hz
        (fun β l => phaseEqInl G.s ha β l) ho
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M34662
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA Arithmetic.E
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond_2
/-- 利用外延性证明 (((q : ℕ) : ZMod ((P : ℕ) ^ k))) 的可逆性。 -/ theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeA : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) := Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeA)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _
/-- 根据条件分段定义 toFunInvFun_19。 -/ def toFunInvFun_19 (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]
end DepPrimesCond_2
/-- 用反证法证明条件 DepCondCond_6。 -/ theorem varArithDep_4 : DepCondCond_6 := by
  intro parAux_21 hNames hDepEq_6 coeUnitOfCoprime shift6 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar,
    -, -, -, -, submodCond_68, -, varArithVar_2, -⟩ := arithmeticElimInr
  have hFilterEq_6 : UnivFilterH.NeZeroSubmodCond_3 := UnivFilterH.WinWt.FilterPrimesPrimes.existsDisjointRenaming_2 arithmeticElimInr
  have pderivGt := hDepEq_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hHNames_3 := ResGeo.ExpDep.dependsSz
  have card : Fintype.card (mat2 dep) ≤ K.Q ^ 60 := pderivGt.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num))
  have hMatrixEq_217 := ((shift6 K hN).1 _ _ 1 (hDep_7 R.Z _ 0 R.hElimGt ⟨fun α : mat2 dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have hDepFilterEq := ((shift6 K hN).1 _ _ 1 (hDep_7 _ _ 0 R.depFilter (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : mat2 dep × K.C → sm16 := fun β ω => eNNRealId (updateTopUpdate (depAux_8 K dep τ u)) R.Z (algMap K dep τ β.1, β.2) ω
  have hDepGt : saMvP L (submodAux_21 g R.F) (K.π / 4) := submodCond_68 _ _ _ (hDep_8 _ _ _ hoff fun (β : mat2 dep × K.C) v => v (algMap K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = depAux_8 K dep τ u (fun x => R.Z (x, ∅) ω) (algMap K dep τ α) := fun _ _ => by
    simp [L, eNNRealId, updateTopUpdate]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.EvalGtNcard 1 _
  refine (parAux_21 K.S).mono ((parAux_21 K.S).ne q) le_rfl fun P hP realAux_31 => ?_
  obtain ⟨S₀, hCard4⟩ := hDepFilterEq P hP
  obtain ⟨S, J, hS₁, submodExpEq_5, zMod_16⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.disjointSpan.mono_left R.side.1).symm⟩) hCard4
  rw [Finset.disjoint_union_left] at submodExpEq_5
  obtain ⟨E₀, dist12⟩ := hMatrixEq_217 P hP
  obtain ⟨E, hE, hind⟩ := hFilterEq_6 _ _ (R.I ∪ J) R.I' E₀ _ R.dependsOnInr (Finset.disjoint_union_left.2 ⟨R.disjointSpan, submodExpEq_5.2.symm⟩) dist12
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := DepPrimesCond_2.isUnitZMod_3 realAux_31 n
  choose fs hfsImpl using sl.hDepEq_3 u
  let e : ResGeo.ExpDep.SzCarrier2 (R.I ∪ J) → (mat2 dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (mat2 dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.InrD.submatId α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (extendZero (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := ResGeo.Indep.mvPDvdEval hE.1 hind e
  -- 用 E₁ 代表上式，随后只需处理这个新变量。
  generalize hCoeffMemBd : (fun ω => e (ResGeo.smSz (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (extendZero (R.I ∪ J) (ResGeo.smSz (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => ResGeo.ExpDep.smSzE
            ((R.dependsOnInl x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, hfsImpl, ← hCoeffMemBd, ← hY]
      simp [e, u, h]
    · rw [L₀, ← hCoeffMemBd]
      exact h _
  have hIicEq : ResGeo.DetBy (fun ω l => S l ω) (ResGeo.smSz (R.I ∪ J)) := fun _ _ e => funext fun l =>
    smSz2 ((zMod_16 l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : mat2 dep × K.C → MSS → ZMod ((P.1 : ℕ) ^ n) := fun l ω => DepPrimesCond_2.toFunInvFun_19 _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : ZMod2 ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨ResGeo.ExpDep.smIndep (ResGeo.indepIff.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) hIicEq⟩)
      (DepPrimesCond_2.toFunInvFun_19 _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, DepPrimesCond_2.toFunInvFun_19] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have monic35 := resAux_22 _ _ _ H _ (K.π / 4) hH hDepGt
  have hloc : ∀ β, Loc (submodAux_21 g R.F β) := fun β => (R.hElimGt.1 (algMap K dep τ β.1, β.2)).locA g
  have hMonoE := hVarArithVar _ (submodAux_21 g R.F) H _ monic35 hloc g⁻¹
  have hback : submodAux_21 g⁻¹ (submodAux_21 g R.F) = R.F := by
    funext β
    change moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoE
  refine ⟨fun l => moveVar g⁻¹ (H l), varArithVar_2 _ _ _ _ _ hMonoE (by push_cast; linarith), _,
    ResGeo.pairV E₁ (ResGeo.smSz (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (smSz2 ((hHNames_3 _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (smSz2 ((hHNames_3 _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).elimA
      (ResGeo.indepA (hHNames_3 _) (hHNames_3 _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have hAddEqFromBlocks : DifferentiableIcc J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 submodExpEq_5.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show moveVar g (moveVar g⁻¹ (H l)) = H l from congrArg (moveVar · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (DepPrimesCond_2.toFunInvFun_19 _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (hAddEqFromBlocks.zId2 (zMod_16 s)) ω))
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
