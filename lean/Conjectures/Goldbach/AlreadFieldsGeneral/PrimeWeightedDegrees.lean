import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials
import Conjectures.Goldbach.AlreadFieldsGeneral.FiltrationHeights
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators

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

/- P.M00913 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors Classical InnerProductSpace ComplexConjugate
variable (F : Type) [Field F] [NumberField F]
/-- 逐点定义euclideanMixedSpace。 -/
def euclideanMixedSpace (N : InfinitePlace F → ℝ) : F →+ euclidean.mixedSpace F :=
  ((euclidean.toMixed F).symm.toLinearEquiv.toAddMonoidHom).comp
    ((AddMonoidHom.mulLeft ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F)).comp
      (mixedEmbedding F).toAddMonoidHom)
/-- 改写后证明范数恒等式。 -/
private theorem normEqInfinitePlace_4 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
/-- 化简后证明euclidean.toMixed恒等式。 -/
private theorem euclideanEqMixedSpace (N : InfinitePlace F → ℝ) (x : F) :
    euclidean.toMixed F (euclideanMixedSpace F N x) =
      ((fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ)) : mixedSpace F) * mixedEmbedding F x := by
  simp [euclideanMixedSpace]
/-- 改写后证明Algebra.trace恒等式。 -/
private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 整理多项式得范数恒等式。 -/
theorem normEqInfinitePlace_3 (N : InfinitePlace F → ℝ) (x : F) :
    ‖euclideanMixedSpace F N x‖ ^ 2 = ∑ w : InfinitePlace F, (w x / N w) ^ 2 := by
  rw [normEqInfinitePlace_4, euclideanEqMixedSpace, InfinitePlace.sum_eq_sum_add_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal,
      ← InfinitePlace.norm_embedding_of_isReal w.2, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  · rw [Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex, norm_mul,
      InfinitePlace.norm_embedding_eq, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          inv_pow, sq_abs]
    ring
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGt (N : InfinitePlace F → ℝ) (hN : ∀ w, N w ≠ 0) {ι : Type}
    (v : ι → F)
    (hvAux : LinearIndependent ℚ v) : LinearIndependent ℝ fun i => euclideanMixedSpace F N (v i) := by
  set b := integralBasis F
  set c : ι → Free.ChooseBasisIndex ℤ (𝓞 F) → ℚ := fun i => b.equivFun (v i)
  have hc : LinearIndependent ℚ c := hvAux.map' b.equivFun.toLinearMap b.equivFun.ker
  have hc' : LinearIndependent ℝ fun i => algebraMap ℚ ℝ ∘ c i :=
    linearIndependent_algebraMap_comp_iff.mpr hc
  set u : mixedSpace F := (fun w => (N w.1)⁻¹, fun w => ((N w.1)⁻¹ : ℂ))
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr
    ⟨(fun w => N w.1, fun w => (N w.1 : ℂ)), Prod.ext (funext fun w => by simp [u, hN])
      (funext fun w => by simp [u, hN])⟩
  let f : (Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) →ₗ[ℝ] euclidean.mixedSpace F :=
    (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft ℝ u ∘ₗ
      (latticeBasis F).equivFun.symm.toLinearMap
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr <|
    (euclidean.toMixed F).symm.injective.comp
        (hu.mul_right_injective.comp (latticeBasis F).equivFun.symm.injective)
  convert hc'.map' f hf using 1
  ext1 i
  have he : mixedEmbedding F (v i) = ∑ j, ((c i j : ℚ) : ℝ) • mixedEmbedding F (b j) := by
    conv_lhs => rw [← b.sum_equivFun (v i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_rat_smul, Rat.cast_smul_eq_qsmul]
  simp [f, euclideanMixedSpace, he, Basis.equivFun_symm_apply, latticeBasis_apply, u, Finset.mul_sum, b]
/-- 用外延性验证判别式的上界。 -/
theorem finrankLeNorm (I : FractionalIdeal (𝓞 F)⁰ F) (hI : I ≠ 0)
    (N : InfinitePlace F → ℝ)
    (hN : ∀ w, 0 < N w) (y : euclidean.mixedSpace F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (Submodule.span ℤ (euclideanMixedSpace F N '' (I : Set F))) y) :
    √(finrank ℚ F : ℝ) * ((∏ w, N w ^ w.mult) /
        (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|)) ^
      (finrank ℚ F : ℝ)⁻¹ ≤ ‖y‖ := by
  have inlInr : ∀ w, N w ≠ 0 := fun w => (hN w).ne'
  set d := finrank ℚ F
  set s := euclideanMixedSpace F N
  set b := basisOfFractionalIdeal F (Units.mk0 I hI)
  have hbICore : ∀ i, b i ∈ I := fun i => by
    rw [basisOfFractionalIdeal_apply]; exact (fractionalIdealBasis F _ i).2
  have hmem : ∀ a ∈ I, s a ∈ Submodule.span ℤ (s '' (I : Set F)) := fun a ha =>
    Submodule.subset_span ⟨a, ha, rfl⟩
  choose m hm using fun i => hSpanGtWithLp _ (hmem _ (hbICore i))
  have hnd := traceForm_nondegenerate ℚ F
  set β : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd b i
  have hβ : ∀ j, Algebra.trace ℚ F (β * b j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  let T : euclidean.mixedSpace F →ₗ[ℝ] ℝ :=
    (∑ w : {w : InfinitePlace F // w.IsReal}, (N w * (w.1.embedding β).re) •
      (LinearMap.proj w ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
          (euclidean.toMixed F).toLinearEquiv.toLinearMap)) +
    ∑ w : {w : InfinitePlace F // w.IsComplex}, (2 * N w) •
      (Complex.reLm ∘ₗ LinearMap.mulLeft ℝ
          (w.1.embedding β) ∘ₗ LinearMap.proj w ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
        (euclidean.toMixed F).toLinearEquiv.toLinearMap)
  have hT : ∀ z, T z = ∑ w : {w : InfinitePlace F // w.IsReal},
      N w * (w.1.embedding β).re * (euclidean.toMixed F z).1 w +
      ∑ w : {w : InfinitePlace F // w.IsComplex},
          2 * N w * (w.1.embedding β * (euclidean.toMixed F z).2 w).re := by
    intro z
    simp [T]
  have hTs : ∀ α, T (s α) = (Algebra.trace ℚ F (β * α) : ℝ) := by
    intro α
    rw [hT, traceEqInfinitePlace, InfinitePlace.sum_eq_sum_add_sum, euclideanEqMixedSpace]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, Prod.fst_mul, Pi.mul_apply, mixedEmbedding_apply_isReal,
          map_mul,
        ← InfinitePlace.embedding_of_isReal_apply w.2 α, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im]
      field_simp [inlInr w]
      ring
    · rw [InfinitePlace.mult_isComplex, Prod.snd_mul, Pi.mul_apply, mixedEmbedding_apply_isComplex,
          map_mul]
      dsimp only
      rw [mul_left_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      field_simp [inlInr w]
      push_cast
      ring
  have hli := linearIndependentGt F N inlInr b b.linearIndependent
  have := b.index_nonempty
  let evalIdentity := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [euclidean.finrank, finrank_eq_card_basis b])
  have hyT : ∀ z, ⟪y, z⟫_ℝ = T z := by
    have h : innerₛₗ ℝ y = T := evalIdentity.ext fun i => by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank, innerₛₗ_apply_apply]
      have h := hTs (b i)
      rw [hβ] at h
      push_cast at h
      exact (hm i).trans h.symm
    intro z
    rw [← h, innerₛₗ_apply_apply]
  have hWeightNotMem : β ∈ FractionalIdeal.dual ℤ ℚ I := by
    rw [FractionalIdeal.mem_dual hI]
    intro a ha
    obtain ⟨n, hn⟩ := hSpanGtWithLp _ (hmem a ha)
    rw [hyT, hTs] at hn
    exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩
  have filter54 : β ≠ 0 := by
    rintro h
    apply hy
    have := hyT y
    simp [hT, h] at this
    exact this
  set Q := ∑ w : InfinitePlace F, (w.mult : ℝ) * (N w * w β) ^ 2
  set z : euclidean.mixedSpace F := (euclidean.toMixed F).symm
    (fun w => N w * InfinitePlace.embedding_of_isReal w.2 β, fun w =>
        (N w : ℂ) * conj (w.1.embedding β))
  have submMatrix_216 : T z = Q := by
    simp only [Q]
    rw [hT, InfinitePlace.sum_eq_sum_add_sum]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.embedding_of_isReal_apply w.2,
          Complex.ofReal_re,
        ← InfinitePlace.norm_embedding_of_isReal w.2 β, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      ring
    · rw [InfinitePlace.mult_isComplex, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        InfinitePlace.norm_embedding_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      push_cast
      ring
  have hz : ‖z‖ ^ 2 ≤ Q := by
    simp only [Q]
    rw [normEqInfinitePlace_4, InfinitePlace.sum_eq_sum_add_sum]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
        (Finset.sum_le_sum fun w _ => ?_)
    · rw [InfinitePlace.mult_isReal, ← InfinitePlace.norm_embedding_of_isReal w.2 β,
          Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs]
      push_cast
      ring
    · rw [InfinitePlace.mult_isComplex, norm_mul, Complex.norm_conj,
          InfinitePlace.norm_embedding_eq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hN w)]
      push_cast
      nlinarith [sq_nonneg (N w.1 * w.1 β)]
  have hAevalGtElim : 0 ≤ Q := by positivity
  have hQ : Q ≤ ‖y‖ ^ 2 := by
    have h1 : Q ≤ ‖y‖ * ‖z‖ := by rw [← submMatrix_216, ← hyT]; exact real_inner_le_norm y z
    rcases hAevalGtElim.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h2 : Q * Q ≤ ‖y‖ ^ 2 * Q := calc
        Q * Q ≤ (‖y‖ * ‖z‖) ^ 2 := by rw [← sq]; exact pow_le_pow_left₀ hAevalGtElim h1 2
        _ = ‖y‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖y‖ ^ 2 * Q := by gcongr
      exact le_of_mul_le_mul_right h2 h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr finrank_pos
  set P := ∏ w : InfinitePlace F, (N w * w β) ^ w.mult
  have hGeomMeanLeArithMeanWeighted : (d : ℝ) * (P ^ (d : ℝ)⁻¹) ^ 2 ≤ Q := by
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun w => (w.mult : ℝ) / d)
      (fun w => (N w * w β) ^ 2) (fun w _ => by positivity)
      (by rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]; exact div_self hd.ne')
      (fun w _ => by positivity)
    have hl : ∏ w, ((N w * w β) ^ 2) ^ ((w.mult : ℝ) / d) = (P ^ (d : ℝ)⁻¹) ^ 2 := by
      rw [← Real.finsetProd_rpow _ _ (fun w _ => by have := hN w; positivity), ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ => ?_
      have ha : 0 ≤ N w * w β := by have := hN w; positivity
      rw [← Real.rpow_natCast (N w * w β) 2, ← Real.rpow_natCast (N w * w β) w.mult,
          ← Real.rpow_mul ha,
        ← Real.rpow_mul ha, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul ha]
      congr 1
      push_cast
      ring
    have hr : ∑ w, (w.mult : ℝ) / d * (N w * w β) ^ 2 = Q / d := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hl, hr, le_div_iff₀ hd] at h
    linarith
  have hnorm : (1 : ℚ) ≤ |Algebra.norm ℚ β| * FractionalIdeal.absNorm I * |(discr F : ℚ)| := by
    set D : FractionalIdeal (𝓞 F)⁰ F := ↑(differentIdeal ℤ (𝓞 F))
    have hD : D = (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
      coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
    have hd1Core : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    have hX : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≤ 1 := by
      have h := FractionalIdeal.spanSingleton_le_iff_mem.mpr hWeightNotMem
      rw [FractionalIdeal.dual_eq_mul_inv] at h
      calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * I⁻¹ * I * D := mul_le_mul' (mul_le_mul' h le_rfl) le_rfl
        _ = 1 := by
          rw [hD, mul_assoc (FractionalIdeal.dual ℤ ℚ 1), inv_mul_cancel₀ hI, mul_one,
              mul_inv_cancel₀ hd1Core]
    have hD0 : D ≠ 0 := by
      rw [hD]; exact inv_ne_zero hd1Core
    have hClosedBallMembership : FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I * D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr filter54) hI) hD0
    obtain ⟨K, hK⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hX
    have hK0 : K ≠ ⊥ := by
      rintro rfl
      exact hClosedBallMembership (by rw [← hK]; simp)
    have h1 : (1 : ℚ) ≤ Ideal.absNorm K := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hK0)
    rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hK, map_mul, map_mul,
      FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal F (𝓞 F)] at h1
    simpa [Nat.cast_natAbs] using h1
  have hP : P = (∏ w, N w ^ w.mult) * |Algebra.norm ℚ β| := by
    rw [← InfinitePlace.prod_eq_abs_norm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => mul_pow _ _ _
  have hA : 0 < ∏ w, N w ^ w.mult := Finset.prod_pos fun w _ => pow_pos (hN w) _
  have hB : 0 < ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
    have : (0 : ℝ) < |((Algebra.norm ℚ β : ℚ) : ℝ)| *
        ((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)| := by
      exact_mod_cast one_pos.trans_le hnorm
    rw [mul_assoc] at this
    exact pos_of_mul_pos_right this (abs_nonneg _)
  have hle : (∏ w, N w ^ w.mult) / (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F :
      ℝ)|) ≤ P := by
    rw [hP, div_le_iff₀ hB, mul_assoc]
    have : (1 : ℝ) ≤ |((Algebra.norm ℚ β : ℚ) : ℝ)| *
        (((FractionalIdeal.absNorm I : ℚ) : ℝ) * |(discr F : ℝ)|) := by
      rw [← mul_assoc]; exact_mod_cast hnorm
    push_cast at this ⊢
    nlinarith
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ =>
      pow_nonneg (mul_nonneg (hN w).le (apply_nonneg _ _)) _
  have key : √(d : ℝ) * P ^ (d : ℝ)⁻¹ ≤ ‖y‖ := by
    rw [← pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hP0 _))
        (norm_nonneg _)
      two_ne_zero, mul_pow,
      Real.sq_sqrt hd.le]
    linarith
  calc _ ≤ √(d : ℝ) * P ^ (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hA.le hB.le) hle (inv_nonneg.mpr hd.le)) (Real.sqrt_nonneg _)
    _ ≤ ‖y‖ := key
end Arithmetic.AllDegreesForm
end
end

/- P.M77753 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module InnerProductSpace
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeNorm (x : F) : house x ≤ ‖euclideanMixedSpace F 1 x‖ := by
  have h := normEqInfinitePlace_3 F 1 x
  unfold house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (euclideanMixedSpace F 1 x))).2 fun σ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h]
  simpa using Finset.single_le_sum (f := fun w : InfinitePlace F => (w x) ^ 2)
      (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (InfinitePlace.mk σ))
/-- 逐步推得范数的上界。 -/
private theorem normLeFinrank_2 (x : F) : ‖euclideanMixedSpace F 1 x‖ ≤ finrank ℚ F * house x := by
  have h := normEqInfinitePlace_3 F 1 x
  have hc : (Fintype.card (InfinitePlace F) : ℝ) ≤ finrank ℚ F := by
    rw [← Embeddings.card F ℂ]
    exact_mod_cast Fintype.card_le_of_surjective _ fun w : InfinitePlace F =>
        ⟨w.embedding, w.mk_embedding⟩
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2 ≤
      (finrank ℚ F * house x) ^ 2 := by
    calc ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2
        ≤ ∑ _w : InfinitePlace F, house x ^ 2 := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Pi.one_apply, div_one, ← w.norm_embedding_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_embedding_le_house x _) 2
      _ = Fintype.card (InfinitePlace F) * house x ^ 2 := by simp
      _ ≤ (finrank ℚ F * house x) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hc.trans (le_self_pow₀ hd two_ne_zero)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity [house_nonneg x]) two_ne_zero).1
      (h ▸ hs)
/-- 由多项式不等式推出对数的上界。 -/
private theorem clogLeExp (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2)) ≤
      Real.exp (4 * (1 + Real.log d) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hc : (Nat.clog 2 d : ℝ) ≤ 1 + 2 * Real.log d := by
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have h : ((2 : ℝ) ^ (Nat.clog 2 d).pred) < d := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
      have h' := Real.log_lt_log (by positivity) h
      rw [Real.log_pow] at h'
      have h2 := Real.log_two_gt_d9
      have h3 : (Nat.clog 2 d : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) + 1 := by
        exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 d ≤ (Nat.clog 2 d).pred + 1)
      have h4 : (0 : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) := Nat.cast_nonneg _
      nlinarith
    · obtain rfl : d = 1 := by omega
      simp
  have hpowA : (d : ℝ) ^ Nat.clog 2 d = Real.exp (Nat.clog 2 d * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd']
  rw [hpowA]
  nth_rewrite 1 [← Real.exp_log hd']
  nth_rewrite 2 [← Real.exp_log hd']
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hc hl]
/-- 用反证法证明NumberFieldCond_13。 -/
theorem finrankFinrankPos_4 : NumberFieldCond_13 := by
  intro F _ _
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := Module.finrank_pos
  have hd1Core : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let ψ : 𝓞 F →+ euclidean.mixedSpace F :=
      (euclideanMixedSpace F 1).comp (algebraMap (𝓞 F) F).toAddMonoidHom
  have honeA : ∀ a : 𝓞 F, a ≠ 0 → 1 ≤ ‖ψ a‖ := fun a ha =>
    (one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe a) (by simpa using ha)).trans
        (houseLeNorm _)
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a h => by
    by_contra ha
    have h1 := honeA a ha
    rw [h, norm_zero] at h1
    linarith
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin d :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (integralBasis F)).symm
  let v := (RingOfIntegers.basis F).reindex e
  have polynomialAeval_26 : (fun i => algebraMap (𝓞 F) F (v i)) = (integralBasis F).reindex e := by
    funext i
    simp [v, integralBasis_apply]
  have hvAux : LinearIndependent ℝ (ψ ∘ v) :=
    linearIndependentGt F 1 (fun _ => one_ne_zero) _
        (polynomialAeval_26 ▸ ((integralBasis F).reindex e).linearIndependent)
  obtain ⟨b, hb, hspanA, hLogLeZ_2⟩ := succNormBound _ d (ψ ∘ v) hvAux
  have hrange : Submodule.span ℤ (Set.range b) ≤ LinearMap.range ψ.toIntLinearMap := by
    rw [hspanA, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  have hupAux : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ d * Real.exp (logRootDiscriminant F) := by
    refine isLtLeDef _ d b _ hb hLogLeZ_2 fun y _ hy hSpanGtWithLp => ?_
    have hsub : Submodule.span ℤ (euclideanMixedSpace F 1 '' ((1 : FractionalIdeal (𝓞 F)⁰ F) : Set F)) ≤
        Submodule.span ℤ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).1 hx
      rw [hspanA]
      change ψ a ∈ _
      rw [← v.sum_repr a, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_zsmul]
        exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := ⇑ψ ∘ ⇑v) i)) _
    have h := finrankLeNorm F 1 one_ne_zero 1 (fun _ => one_pos) y hy fun x hx =>
        hSpanGtWithLp x (hsub hx)
    have hD : 0 < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, FractionalIdeal.absNorm_one,
        Rat.cast_one, one_mul] at h
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hD.ne', Real.log_one,
        zero_sub,
      neg_mul, ← div_eq_mul_inv, ← logRootDiscriminant] at h
    have hs : 1 ≤ √(finrank ℚ F : ℝ) := Real.one_le_sqrt.2 hd1Core
    have he := Real.exp_pos (-logRootDiscriminant F)
    calc (1 : ℝ) = Real.exp (logRootDiscriminant F) * Real.exp (-logRootDiscriminant F) := by
          rw [← Real.exp_add]; simp
      _ ≤ Real.exp (logRootDiscriminant F) * ‖y‖ := by gcongr; nlinarith
  have hΛ : 1 ≤ Real.exp (Real.log d * (1 + Real.log d / 2)) :=
    Real.one_le_exp (mul_nonneg (Real.log_nonneg hd1Core) (by linarith [Real.log_nonneg hd1Core]))
  have hlowAux : ∀ k, 1 / Real.exp (Real.log d * (1 + Real.log d / 2)) ≤ ‖gramSchmidt ℝ b k‖ := by
    intro k
    have h0 := gramSchmidt_def'' ℝ b ⟨0, hd⟩
    rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
        (Nat.not_lt_zero _), add_zero]
      at h0
    obtain ⟨a, ha⟩ := hrange (Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hb.ne_zero ⟨0, hd⟩ (by rw [← ha, map_zero])
    have h1 : 1 ≤ ‖gramSchmidt ℝ b ⟨0, hd⟩‖ := by
      rw [← h0, ← ha]
      exact honeA a ha0
    have h2 := logGramSchmidt _ d b hb hLogLeZ_2 ⟨0, hd⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_comm (‖gramSchmidt ℝ b k‖) (Real.exp (Real.log d * (1 + Real.log d / 2)))]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b (by positivity) hupAux hlowAux
  obtain ⟨ω, hω⟩ := sumEq_54 ψ hinj v b hb hspanA U hU
  have hS := clogLeExp d hd
  have hK : (0 : ℝ) ≤ (d : ℝ) ^ Nat.clog 2 d := by positivity
  refine ⟨ω, fun j => ?_, fun a i => ?_⟩
  · have h := (houseLeNorm _).trans ((le_of_eq (congrArg norm (hω j))).trans (mulLeAdd j))
    calc house (algebraMap (𝓞 F) F (ω j)) ≤
          d * (d : ℝ) ^ Nat.clog 2 d * (d * Real.exp (logRootDiscriminant F)) := h
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d) * 1 * Real.exp (logRootDiscriminant F) := by ring
      _ ≤ (d * d * (d : ℝ) ^ Nat.clog 2 d) * Real.exp (Real.log d * (1 + Real.log d / 2)) *
            Real.exp (logRootDiscriminant F) := by gcongr
      _ ≤ expLog F * Real.exp (logRootDiscriminant F) := by gcongr; exact hS
  · have hsum : ∑ k, (ω.repr a k : ℝ) • ∑ j, (U k j : ℝ) • b j = ψ a := by
      conv_rhs => rw [← ω.sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, hω k, Int.cast_smul_eq_zsmul]
    have h := hcoord (fun k => (ω.repr a k : ℝ)) i
    rw [hsum] at h
    have hn := normLeFinrank_2 (algebraMap (𝓞 F) F a)
    rw [← hSubEqD] at hn
    change ‖ψ a‖ ≤ _ at hn
    have hh := house_nonneg (algebraMap (𝓞 F) F a)
    calc |(ω.repr a i : ℝ)| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖ψ a‖ /
          (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := h
      _ ≤ d * (d : ℝ) ^ Nat.clog 2 d * (d * house (algebraMap (𝓞 F) F a)) /
            (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := by gcongr
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2))) *
            house (algebraMap (𝓞 F) F a) := by field_simp
      _ ≤ expLog F * house (algebraMap (𝓞 F) F a) := by gcongr; exact hS
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 改写后证明gramSchmidt为零。 -/
private lemma gramSchmidtEqZero {d : ℕ} (b : Fin d → E) (i : Fin d) {z : E}
    (hz : z ∈ span ℝ (b '' Set.Iio i)) : ⟪gramSchmidt ℝ b i, z⟫_ℝ = 0 := by
  rw [← span_gramSchmidt_Iio] at hz
  have hle : span ℝ (gramSchmidt ℝ b '' Set.Iio i) ≤ (ℝ ∙ gramSchmidt ℝ b i)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (gramSchmidt_orthogonal ℝ b (ne_of_gt hj))
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hz)
/-- 改写后证明属于span。 -/
private lemma gramSchmidtMemSpan {d : ℕ} (b : Fin d → E) (i : Fin d) :
    b i - gramSchmidt ℝ b i ∈ span ℝ (b '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio, sub_eq_of_eq_add' (gramSchmidt_def'' ℝ b i)]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, ?_, rfl⟩)
  simpa using hj
/-- 用归纳法证明所需的x存在。 -/
private lemma spanLeUniv {d : ℕ} (b : Fin d → E) (k : ℕ) :
    ∀ y ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}), ∃ x ∈ span ℤ (b '' {j : Fin d | (j : ℕ) < k}),
      ‖y - x‖ ^ 2 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k),
        ‖gramSchmidt ℝ b j‖ ^ 2) / 4 := by
  induction k with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by simpa using hy
    exact ⟨0, zero_mem _, by simp [hy0]⟩
  | succ k ih =>
    by_cases hk : k < d
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
      have hsetAux : {j : Fin d | (j : ℕ) < k + 1} = insert i {j : Fin d | (j : ℕ) < k} := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have hIioEq_2 : {j : Fin d | (j : ℕ) < k} = Set.Iio i := by
        ext j; simp [Fin.lt_def, hi]
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin d => (j : ℕ) < k)) := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by simp [hi]
      intro y hy
      rw [hsetAux, Set.image_insert_eq, Submodule.mem_span_insert] at hy
      obtain ⟨a, w, hw, rfl⟩ := hy
      set v := gramSchmidt ℝ b i with hvAux
      set m := round a with hm
      have hbv : b i - v ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
          hIioEq_2 ▸ gramSchmidtMemSpan b i
      have hu : w + (a - m) • (b i - v) ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
        (add_mem) hw (smul_mem _ _ hbv)
      obtain ⟨x, hx, hle⟩ := ih _ hu
      refine ⟨m • b i + x, ?_, ?_⟩
      · rw [hsetAux, Set.image_insert_eq, Submodule.mem_span_insert]
        exact ⟨m, x, hx, rfl⟩
      · have hxR : x ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
          Submodule.span_le_restrictScalars ℤ ℝ _ hx
        have hYEq_2 : ⟪w + (a - m) • (b i - v) - x, (a - m) • v⟫_ℝ = 0 := by
          rw [real_inner_comm, real_inner_smul_left, hvAux,
            gramSchmidtEqZero b i (hIioEq_2 ▸ sub_mem hu hxR), mul_zero]
        have heq : a • b i + w - (m • b i + x) = (w + (a - m) • (b i - v) - x) + (a - m) • v := by
          rw [← Int.cast_smul_eq_zsmul ℝ m (b i)]
          module
        have ha : (a - m) ^ 2 ≤ 1 / 4 := by
          have h1 := abs_sub_round a
          rw [← hm] at h1
          nlinarith [abs_nonneg (a - m), sq_abs (a - m)]
        have hsq : |a - m| * ‖v‖ * (|a - m| * ‖v‖) = (a - m) ^ 2 * ‖v‖ ^ 2 := by
          rw [← sq_abs (a - m)]; ring
        rw [heq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real hYEq_2, hfin, Finset.sum_insert hnot,
          norm_smul, Real.norm_eq_abs, hsq]
        nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)]
    · have hsetAux : {j : Fin d | (j : ℕ) < k + 1} = {j : Fin d | (j : ℕ) < k} := by
        ext j; have := j.isLt; simp; omega
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) =
          Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by
        ext j; have := j.isLt; simp; omega
      rw [hsetAux, hfin]
      exact ih
end
/-- 用外延性验证该结论。 -/
theorem univFilter_37 : NormedAddCommGroupInnerProduct_17 := by
  intro E _ _ d b _ y hy
  have hS : {j : Fin d | (j : ℕ) < d} = Set.univ := by ext j; simp
  have hF : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d) = Finset.univ := by
    ext j; simp
  have h := spanLeUniv b d y (by rwa [hS, Set.image_univ])
  rwa [hS, Set.image_univ, hF] at h
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 由多项式不等式推出所需的u存在。 -/
theorem spanLeMul {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', hSubmEqLinearMap, hSubgroupBound⟩ := succNormBound E d b hb
  have hSpanEq_4 : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hSubmEqLinearMap, Submodule.span_span_of_tower]
  have hLamBd4 : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → ArithAllDegreesFormCond_5 (span ℤ (Set.range b')) y → 1 ≤
      ρ * ‖y‖ := by
    rw [hSpanEq_4, hSubmEqLinearMap]
    exact hρ
  have hgs := isLtLeDef E d b' ρ hb' hSubgroupBound hLamBd4
  obtain ⟨u, hu, hxu⟩ := univFilter_37 E d b' hb' x (by rw [hSpanEq_4]; exact hx)
  refine ⟨u, by rw [← hSubmEqLinearMap]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义mixedSpaceEuclidean。 -/
private def mixedSpaceEuclidean (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)
/-- 分情形证明normAtPlace的上界。 -/
private lemma normAtPlaceLeNorm {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖mixedSpaceEuclidean N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(mixedSpaceEuclidean N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [mixedSpaceEuclidean, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(mixedSpaceEuclidean N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖mixedSpaceEuclidean N x‖ := WithLp.norm_fst_le (x := mixedSpaceEuclidean N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(mixedSpaceEuclidean N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [mixedSpaceEuclidean, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(mixedSpaceEuclidean N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖mixedSpaceEuclidean N x‖ := WithLp.norm_snd_le (x := mixedSpaceEuclidean N x)
/-- 由symm推出基数恒等式。 -/
private lemma cardEqFinrank_12 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm
/-- 由reindex构造basisFinrank_8。 -/
private def basisFinrank_8 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (cardEqFinrank_12 I))
/-- 清分母后证明指数的上界。 -/
private lemma expLeDiscr {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-logRootDiscriminant F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-logRootDiscriminant F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, logRootDiscriminant]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP
/-- 清分母后证明所需的u存在。 -/
private theorem normAtPlaceLeMul (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ}
    (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ finrankExp F * N w := by
  set d := finrank ℚ F
  set l := logRootDiscriminant F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ euclideanMixedSpace F N (basisFinrank_8 I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have hsdCore : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    linearIndependentGt F N (fun w ↦ (hN w).ne') _ (basisFinrank_8 I).linearIndependent
  have hspanA : span ℤ (Set.range b) =
      (span ℤ (Set.range (basisFinrank_8 I))).map (euclideanMixedSpace F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : euclideanMixedSpace F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hspanA]
    refine mem_map_of_mem ?_
    rw [basisFinrank_8, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (span ℤ (Set.range b)) y → 1 ≤
      ρ * ‖y‖ := by
    intro y _ hy0 distAux_13
    have hDistEq_11 : ArithAllDegreesFormCond_5 (span ℤ (euclideanMixedSpace F N '' (I : Set F))) y :=
      fun z hz ↦ distAux_13 z (span_le.mpr hsub hz)
    have key := finrankLeNorm F I (Units.ne_zero I) N hN y hy0 hDistEq_11
    have hexpAux := expLeDiscr (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left hexpAux hsdCore.le
  have hx : mixedSpaceEuclidean N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, hvAux, hxv⟩ := spanLeMul _ hli ρ hρ _ hx
  rw [hspanA] at hvAux
  obtain ⟨z, hz, rfl⟩ := hvAux
  rw [basisFinrank_8, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have hMixedEmbeddingEqBy : ‖mixedSpaceEuclidean N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ finrankExp F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [finrankExp]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖mixedSpaceEuclidean N (x - mixedEmbedding F z)‖ :=
        normAtPlaceLeNorm hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left hMixedEmbeddingEqBy hw.le
    _ ≤ finrankExp F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le
/-- 由hI推出该结论。 -/
theorem hnormUnits : NumberFieldFractionalIdealCond_2 := by
  intro F _ _ I N hI hN hnorm x
  exact normAtPlaceLeMul (Units.mk0 I hI) hN hnorm x
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding
/-- 由finrankExp推出维数为正。 -/
private lemma valuePos_38 (F : Type) [Field F] [NumberField F] : 0 < finrankExp F := by
  unfold finrankExp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity
/-- 由线性关系推出该结论。 -/
theorem hnormValuePos : NumberFieldFractionalIdealCond := by
  intro F _ _ I N hI hN hnorm
  set μ := finrankExp F
  have hμ : 0 < μ := valuePos_38 F
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w :=
    normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := aevalAux_80 w
  constructor <;> linarith
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 改写后证明该结论。 -/
theorem huFractionalIdeal : NumberFieldInfinitePlaceCond := by
  intro F _ _ a u hu
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F,
      w (u : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hvAux, aevalAux_80⟩ := hnormUnits F I (fun w => w (u : F)) hI0 hN hnorm
      (mixedEmbedding F (a : F))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hvAux
  refine ⟨c, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  simpa [Algebra.smul_def] using h
end Arithmetic.AllDegreesForm
end

/- P.M34102 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm.IntStep
variable {K : Type} [Field K] {M : FMS.{0} K} {z : M.F} {r r' : ℕ}
end BinFm.IntStep
namespace AGG.SmSmH2
variable {A : AGG} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}
/-- 由lam2推出A.SmSmH2。 -/
theorem lam2 (h : A.SmSmH2 lam c y) (le : c ≤ c') : A.SmSmH2 lam c' y :=
  fun J => ⟨(h J).1, (h J).2.lam2 (Nat.mul_le_mul_right _ le)⟩
/-- 由hy推出A.SmSmH2。 -/
theorem box (hy : A.SmSmH2 lam c y) (hz : A.SmSmH2 lam c' z) : A.SmSmH2 lam (c + c') fun J => (APF.RMA.box (y J) (z J)) :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.castBox (hz J).2⟩
/-- 由hy推出A.SmSmH2。 -/
theorem valStrictBd (hy : A.SmSmH2 lam c y) (g : ℕ → renamingGroup MAI) : A.SmSmH2 lam c fun J => A.toGsGeo.actFil (g J) (y J) :=
  fun J => ⟨(hy J).1.valStrictBd _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (SMS.Hom.appEqTop _), (congrArg _ (hy J).2.2.2).trans (SMS.Hom.appEqBot _)⟩
/-- 改写后证明A.SmSmH2。 -/
theorem const (A : AGG) (lam : ℕ → ℕ) : A.SmSmH2 lam 1 fun J => L2F.const (lam J) := fun J => by
  refine ⟨by simpa only [L2F.natAbsEqConst] using IsFinGenerated.aevalIff.natAbsA (lam J), .lowLeRfl (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [L2F.constEqBot, this]
  · exact fun a ha => L2F.constEqTop2 (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => L2F.constEqBot3 (by simpa using ha)
/-- 改写后证明lam。 -/
theorem exComputableCase (h : A.SmSmH2 lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).LowS c := by
  refine ((h J).2.exComputableCase.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end AGG.SmSmH2
/-- 改写后证明step恒等式。 -/
theorem L2F.stepEq_33 {L : Type*} [CRL L] {n : ℕ} (hn : n ≠ 0) (y : L2F L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [L2F.stepBd (by simpa using hn)]
  simp
end APF
end
end

/- P.M11882 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.TransIsLtOne
open RMA
section Lattice
variable {L : Type*} [CRL L]
/-- 分情形证明x.truncate的上界。 -/
private theorem natAbsBound_10 (x : L2F L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.truncate a ≤ (x.truncate b).shift δ := fun c => by
  rw [L2F.natAbsEqStep, L2F.stepE, L2F.stepE]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le
/-- 化简后证明距离的上界。 -/
theorem distLeSub (hm : totalRank L = 1) (x : L2F L) (a b : ℝ≥0) : dist (x.truncate a) (x.truncate b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using L2F.distLeMul4 (abs_nonneg _) (natAbsBound_10 x h₁ h₂) (natAbsBound_10 x h₂ h₁)
/-- 由L2F.antiA.mono推出L2F为零。 -/
theorem existsFilter_2 (a : ℝ≥0) : (0 : L2F L).truncate a = 0 := (L2F.antiA.mono a.coe_nonneg).lamE2
/-- 改写后证明距离恒等式。 -/
theorem dist7 (hm : totalRank L = 1) (x : L2F L) : dist x x.negShift = |x.mom1| := by
  rw [dist_comm, L2F.negShift, L2F.dist14 hm, abs_neg]
/-- 改写后证明x.mom1的上界。 -/
theorem subZeroLattice (hm : totalRank L = 1) {x : L2F L} {r : ℝ} (h : x.LowS r) (hr : 0 ≤ r) :
    |x.mom1| ≤ r := by
  have := L2F.subLeDist2 hm x 0
  rw [L2F.valEqZero6, sub_zero] at this
  exact this.trans (h.filterLeB hr hm.le)
end Lattice
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ : ℕ}
/-- 化简后证明BinFm.IntStep。 -/
theorem lowCeilLe (h : BinFm.IntStep y ρ) (n : ℕ) : BinFm.IntStep (y.truncate n) n := by
  refine .lowLeRfl (fun a => ?_) (L2F.lowEqLeft y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [L2F.stepE, NNReal.coe_natCast, low, high, ← h.1 a]
/-- 由L2F.LowS.lamE2推出y.truncate恒等式。 -/
theorem lamE2 (h : BinFm.IntStep y ρ) : y.truncate ρ = y := L2F.LowS.lamE2 h.exComputableCase
end OneMod
section Ultralimits
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F}
/-- 由线性关系推出所需的y'存在。 -/
theorem distBd29 {ρ : ℕ} (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y ρ) (a : ℝ≥0) : ∃ y', A.IsFinGenerated y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.truncate a).negShift ≤ 2 ∧ BinFm.IntStep y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := matE7 A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.truncate n).mom1
  have mean : |m| ≤ n := subZeroLattice hm (L2F.lowEqLeft y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlLeDist n).natAbsA _, ?_, ?_,
    ((lowCeilLe hy n).natAbsA _).lam2 ?_⟩
  · rw [natAbs5]
    exact d.negLeNegMonoLe xEqZero n
  · have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift ≤ 1 := by
      have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).negShift.shift (⌈-m⌉ + m) := by
        rw [L2F.negShift, L2F.natAbsE]; congr 1; ring
      rw [e, L2F.dist14 hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.truncate n).negShift (y.truncate a).negShift ≤ 1 := by
      refine (L2F.distBd2 hm _ _).trans ((distLeSub hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift (y.truncate a).negShift]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega
end Ultralimits
end APF.Ultralimits.TransIsLtOne
end
end

/- P.M02258 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 由多项式不等式推出d.SuppMonomialH。 -/
theorem atTopAux_7 : ∀ᶠ C in atTop, d.SuppMonomialH C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, gam, hC₂⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, hValuePos_31, sections2⟩ := d.oneLeLog4
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith
end ArakDeg
end APF
end
end

/- P.M74204 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace OfLeInf
open monEnd
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
/-- 改写后证明SmCol。 -/
theorem finToFinite {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : SmCol (L2F.ofLatEl x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp)
  dg a := by
    rw [L2F.stepEqBot2]
    split_ifs <;> simp [sMonEqZero2, bot7, hx]
/-- 改写后证明TotalTop恒等式。 -/
theorem simpleEq {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : TotalTop N z (L2F.ofLatEl x) = sMonReal N z x := by
  rw [(finToFinite hx).ioiDeg5, L2F.stepIocEq (sMonEqZero3 N z)]
end OfLeInf
end BinFm
end APF
end
end

/- P.M95702 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
variable {N z} {h h' : monEnd Λ M}
/-- 由simpleEq推出属于monEnd2.intSubr。 -/
theorem DegMat.submonoidEndLeMatrix_3 (H : DegMat N z h) {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) :
    ∑ v ∈ N, monEnd2.intSubr v (z v) x - x.rHEqSupp.toReal ≤ cPair (L2F.ofLatEl x) h :=
  (OfLeInf.simpleEq N z hx).ge.trans (H.le _ (OfLeInf.finToFinite hx).transNeReal)
end monEnd
end BinFm
end APF
end
end

/- P.M32707 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K : Type} [Field K] {M : FMS.{0} K}
variable {g : Matrix (Fin 2) (Fin 2) K}
section Cells
variable {c c' : TSmul M} {m : ℤ} (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m))
include hz hz'
end Cells
/-- 改写后证明sub12恒等式。 -/
theorem submonoidEndAevalIffEq (hg : g.det ≠ 0) (𝔟 : SatF M) {c : TSmul M} (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := by
  have hp : oneMat g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine FMS.aEqB4 ?_ (by rw [swapEq hg, 𝔟.tendstoUniqueEq hp])
  let c₀ : TSmul M := ⟨c.z, c.z', 0, c.topA, hz ▸ IntStep.aevalIff⟩
  rw [← hzEq2 hg 𝔟 (c := c) (c' := c₀) rfl rfl, add133, ← 𝔟.coordE hg]
  refine iSup_le fun j => inf_le_left.trans (uLeV fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := stepIffAdd.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [bot6 c₀.int (by simp), subIff11, sub_eq_zero] at h
  exact arActIff3.2 ⟨x, hx, (arAct23 (0 : Fin 1) x).trans h.symm⟩
section FromBlocksDetCond
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT
end FromBlocksDetCond
end BinFm.IntSub
end APF
end
end

/- P.M90576 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SatF
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatF M) (c : TSmul M)
include hg
/-- 由hg推出sub12恒等式。 -/
theorem submonoidEndAevalIffEq (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := IntSub.submonoidEndAevalIffEq hg 𝔟 hz
end SatF
end BinFm
end APF
end
end

/- P.M68084 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
section monotoneAux_97
variable [DecidableEq K] (γ : GL (Fin 2) K)
end monotoneAux_97
namespace OneGen
variable {j : ℕ} {s : OnePoint K} {c c' : TSmul M} {F F' : monEnd2 Λ M →o M.Sub Unit} (hF : OneGen j s c F)
include hF
/-- 改写后证明x.1恒等式。 -/
theorem aevalIff (hz : c.z = 0) (x : monEnd2 Λ M) : F x = x.1 s := by
  refine xBdEq j F.mono (monEnd2.ev s).mono hF.val (monEnd2.evalEqEval2 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, sub82, 𝔟.submonoidEndAevalIffEq (matNeZero3 _) _ (by rw [smul3, hz, RMA.valEqZero10])]
  change _ = 𝔟.fiber (homCoords (Λ.down (j + i) s))
  rcases oneNegEqZeroEq (Λ.down (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.matMatIdEq _ (neg_ne_zero.2 one_ne_zero)]
end OneGen
end BinFm.OneHz
end APF
end
end

/- P.M18613 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
/-- 由oneEndEq推出OneHz.OneGen。 -/
private theorem sMonEnd14 (j : ℕ) (s : OnePoint K) (c : TSmul M) : OneHz.OneGen j s c (sMonEndSub (Λ := Λ) j s c) :=
  ⟨oneEndEq j s c, genEqSmul j s c⟩
end monEnd2
namespace monEnd
variable (ξ η : monEnd Λ M) (j : ℕ) (s : OnePoint K) (c : TSmul M)
/-- 逐点验证ξ.sub12恒等式。 -/
theorem submonoidEndAevalIffEq (hz : c.z = 0) : ξ.sub12 j s c = ξ.rHBd s := L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c).aevalIff hz _)
end monEnd
end BinFm
end APF
end
end

/- P.M25014 -/
/- 研究高度估计所需的辅助条件。 -/
section
open scoped NNReal BigOperators OnePoint
noncomputable section
namespace APF.ResGeo
namespace CoeffEval
open RMA BinFm Classical
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K}
/-- 由OnePoint构造onePt2。 -/
abbrev onePt2 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}
section monotoneAux_97
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 改写后证明radius恒等式。 -/
theorem imageEqMemImageEq (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    radius (frobLim p N w s) = radius (frobLim p N z s) := by
  rw [← imE p N z s γ, sqEqNonnegEq p N w s (γ • s), hN]
  refine congrArg radius (rangeOnePtEq p N _ _ _ fun v hvAux => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ hvAux)
  rw [inv_smul_smul, h u hu]
variable {z w : OnePoint K → M.F}
/-- 化简后证明radius恒等式。 -/
theorem onePointEq_21 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    radius (frobLim p (onePt2 K) w s) = radius (frobLim p (onePt2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageEqMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
/-- 改写后证明radius恒等式。 -/
theorem onePointEq_23 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    radius (frobLim p (onePt2 K) w s) = radius (frobLim p (onePt2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageEqMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end monotoneAux_97
section Two
variable [Algebra (ZMod 2) K]
omit [Infinite K] in
/-- 由定义得ptEmb恒等式。 -/
theorem zModEqOnePoint_3 : ptEmb 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    ptEmb 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ ptEmb (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩
omit [Infinite K] in
/-- 用外延性验证onePt7恒等式。 -/
theorem onePointEq_35 : onePt7 2 K = onePt2 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [onePt7, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint_3.1, zModEqOnePoint_3.2.1, zModEqOnePoint_3.2.2]
variable [CharP K 2] [PerfectRing K 2]
/-- 改写后证明frobLim恒等式。 -/
theorem onePointEq_40 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt6 2 y) s = frobLim 2 (onePt2 K) w s := by
  rw [onePointEq_35]
  refine rangeOnePtEq 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨zModEqOnePoint_3 (K := K).1 ▸ leftInvInj y _, zModEqOnePoint_3 (K := K).2.1 ▸ leftInvInj y _, leftInvInj y ∞⟩
/-- 改写后证明frobLim恒等式。 -/
theorem onePointElimEq (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt12 0 z j) s = (APF.RMA.box (z j 0) (z j 1)) := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [onePt12, onePointEq_40 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    offRangeEq 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), injInjEq 2 _ s ne]
  simp
/-- 改写后证明和式的上界。 -/
theorem zModBound_19 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = frobLim 2 (onePt2 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, radius ((APF.RMA.box (z j 0) (z j 1))) ^ 2 + ∑ a, ∑ b, radius (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, radius (z j a) ^ 2 ≤
      radius (T ((APF.RMA.box (z (0 : ZMod 2) 0) (z (0 : ZMod 2) 1))) ((APF.RMA.box (z (1 : ZMod 2) 0) (z (1 : ZMod 2) 1))) ((APF.RMA.box (z ∞ 0) (z ∞ 1)))) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      frobLim 2 (onePt7 2 K) (onePt6 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, onePointEq_40 h₀ h₁ h]
  let c : TSmul M := ⟨0, 0, 0, boxEqTop 0, IntStep.aevalIff⟩
  have count := finsuppEqAdd (p := 2) 0 c z ∞
  simp only [c, RMA.valEqZero10, boxEqTop, valEqZero8, monEnd.submonoidEndAevalIffEq _ _ _ c rfl, smId2, smId7 2 _ _ ∞, onePointElimEq,
    onePt13, three] at count
  simpa using count
end Two
end CoeffEval
end APF.ResGeo
end
end

/- P.M49599 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
section onePoint_38
open APF.ResGeo RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
/-- 由线性关系推出幂的上界。 -/
theorem powLeMat8 (hM : M.mass = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsuAux : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → OneFil M) : RMA.radius (frobLim p {s, t, u} z s) ^ 2 ≤
      RMA.cPair (z s) (frobLim p {s, t, u} z s) + RMA.cPair ((APF.RMA.box (z t) (z u))) (frobLim p {s, t, u} z s) := by
  have hh := sm52 p {s, t, u} z
  have e := hh.eq
  unfold BinFm.monEnd.TotalTop at e
  rw [Finset.sum_insert (by simp [hst, hsuAux]), Finset.sum_pair htu] at e
  have h₁ := BinFm.monEnd.matBd3 (sm34 p {s, t, u} z) s (z s)
  have h₂ := addLeMat p htu (z t) (z u) hh.fin
  have h₃ := BinFm.monEnd.matBd5 (sm34 p {s, t, u} z) (BinFm.monEnd.coeffEqSupp _ ((APF.RMA.box (z t) (z u)))) s
  rw [BinFm.monEnd.zId3, smId2] at h₃
  rw [smId2] at h₁
  have comm : RMA.cPair (frobLim p {s, t, u} z s) ((APF.RMA.box (z t) (z u))) = RMA.cPair ((APF.RMA.box (z t) (z u))) (frobLim p {s, t, u} z s) := by
    unfold RMA.cPair; rw [dist_comm]; ring
  rw [← smId7]
  linarith
open Classical in
/-- 按条件分段定义triA。 -/
noncomputable def triA (x y z : OneFil M) : OneFil M :=
  frobLim p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty
/-- 化简后证明RMA.radius恒等式。 -/
theorem triEq_12 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p y x z) :=
  CoeffEval.onePointEq_21 (by simp) (by simp) (by simp) _
/-- 化简后证明RMA.radius恒等式。 -/
theorem triEq_11 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p x z y) :=
  CoeffEval.onePointEq_23 (by simp) (by simp) (by simp) _
end onePoint_38
open APF.ResGeo RMA in
/-- 由线性关系推出幂的上界。 -/
theorem triBound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FMS.{0} K} (hM : M.mass = 1)
    (z : Fin 4 → Fin 4 → OneFil M) (hz : ∀ i j, z i j = z j i) :
    RMA.radius (triA 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + RMA.radius (triA 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      RMA.radius (triA 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + RMA.radius (triA 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (RMA.radius ((APF.RMA.box (z 0 1) (z 2 3))) ^ 2 + RMA.radius ((APF.RMA.box (z 0 2) (z 1 3))) ^ 2 + RMA.radius ((APF.RMA.box (z 0 3) (z 1 2))) ^ 2) -
      2 * (RMA.radius (z 0 1) ^ 2 + RMA.radius (z 0 2) ^ 2 + RMA.radius (z 0 3) ^ 2 + RMA.radius (z 1 2) ^ 2 +
        RMA.radius (z 1 3) ^ 2 + RMA.radius (z 2 3) ^ 2) ≤
    RMA.radius (triA 2 ((APF.RMA.box (z 0 1) (z 2 3))) ((APF.RMA.box (z 0 2) (z 1 3))) ((APF.RMA.box (z 0 3) (z 1 2)))) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → OneFil M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := CoeffEval.zModBound_19 (triA 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [CoeffEval.sumEqOnePt, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, triEq_11 2 (z 0 1) (z 1 2), triEq_11 2 (z 0 2),
    triEq_12 2 (z 0 2) (z 2 3), triEq_12 2 (z 0 3), triEq_11 2 (z 1 3), triEq_12 2 (z 1 3)]
  linarith
end APF.Ultralimits
end

/- P.M84951 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace APF.Ultralimits.GaussianRealMgf
/-- 由线性关系推出幂的上界。 -/
private theorem powLeExp_8 (z : ℝ) : z ^ 4 ≤ 3 / 2 * (Real.exp (2 * z) + Real.exp (-2 * z)) := by
  have rootIff := Real.pow_div_factorial_le_exp (2 * |z|) (by positivity) 4
  have even : (2 * |z|) ^ 4 = 16 * z ^ 4 := by rw [mul_pow, Even.pow_abs (by norm_num)]; norm_num
  have side : Real.exp (2 * |z|) ≤ Real.exp (2 * z) + Real.exp (-2 * z) := by
    rcases abs_cases z with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-2 * z)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (2 * z)]
  rw [even] at rootIff
  norm_num [Nat.factorial] at rootIff
  linarith
/-- 化简后证明Integrable。 -/
private theorem integrableGtGaussianReal_3 : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  simpa [Even.pow_abs (show Even 4 by norm_num)] using this
/-- 由多项式不等式推出积分的上界。 -/
private theorem gaussianRealBound_3 : ∫ z, z ^ 4 ∂gaussianReal 0 1 ≤ 64 := by
  have int := fun t : ℝ => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have mgf : ∀ t : ℝ, ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := fun t => by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  refine (integral_mono integrableGtGaussianReal_3 (((int 2).add (int (-2))).const_mul (3 / 2)) powLeExp_8).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (int 2) (int (-2)), mgf, mgf]
  have two : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
/-- 清分母后证明幂的上界。 -/
private theorem maxLePow_4 {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) : max (|a| - ρ) 0 ^ 2 ≤ a ^ 4 / (16 * ρ ^ 2) := by
  have lin : max (|a| - ρ) 0 ≤ a ^ 2 / (4 * ρ) := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs a]
    nlinarith [sq_nonneg (|a| - 2 * ρ)]
  refine (pow_le_pow_left₀ (le_max_right _ _) lin 2).trans_eq ?_
  field_simp
  norm_num
/-- 整理多项式得距离的上界。 -/
theorem distBound_41 {L : Type*} [CRL L] {x : L2F L} {σ : ℝ} (law : x.rankMes = (gaussianReal 0 1).map fun z => σ * z)
    {ρ : ℝ≥0} (hρ : 0 < ρ) : dist x (x.truncate ρ) ≤ 2 * σ ^ 2 / ρ := by
  have pos : (0 : ℝ) < ρ := hρ
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [L2F.distEqMax, law, integral_map (by fun_prop) (by fun_prop)]
  calc ∫ z, max (|σ * z| - ρ) 0 ^ 2 ∂gaussianReal 0 1
      ≤ ∫ z, σ ^ 4 / (16 * ρ ^ 2) * z ^ 4 ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrableGtGaussianReal_3.const_mul _)
          (.of_forall fun z => (maxLePow_4 pos _).trans_eq (by ring))
    _ ≤ σ ^ 4 / (16 * ρ ^ 2) * 64 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left gaussianRealBound_3 (by positivity)
    _ = (2 * σ ^ 2 / ρ) ^ 2 := by ring
end APF.Ultralimits.GaussianRealMgf
end
end

/- P.M62159 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
namespace Sc
/-- 取t为Real.log s.J。 -/
def t (s : Sc) : ℝ := Real.log s.J
/-- 取srMem为(Real.log s.J)⁻¹ ^ 2。 -/
def srMem (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
/-- 对数尺度的负幂，用来比较高度误差。 -/
def inverseLogPower (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
/-- 要求幂的上界。 -/
def IntLog (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
end Sc
/-- 用下确界定义subIff2。 -/
def subIff2 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IntLog C}
/-- 由定义得s.IntLog。 -/
theorem Sc.IntLog.mono {C C' : ℕ} {s : Sc} (h : s.IntLog C) (hC : C' ≤ C) : s.IntLog C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
/-- 化简后证明in的等价刻画。 -/
theorem iffIffSr {p : Sc → Prop} : (∀ᶠ s in subIff2, p s) ↔ ∃ C, ∀ s : Sc, s.IntLog C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.IntLog C} := fun _ _ hC _ hs => Sc.IntLog.mono hs hC
  simpa [subIff2] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
/-- 由iffIffSr.2推出s.IntLog。 -/
theorem subIff_20 (C : ℕ) : ∀ᶠ s : Sc in subIff2, s.IntLog C := iffIffSr.2 ⟨C, fun _ h => h⟩
/-- 由subIff_20推出s.t的上界。 -/
theorem evalEqDep (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.t :=
  (subIff_20 ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
/-- 借助单调性证明幂的上界。 -/
theorem evalE9 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c, evalEqDep 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
/-- 化简后证明s.lam的上界。 -/
theorem cLeLam (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0
/-- 借助单调性证明幂的上界。 -/
theorem lamBd (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c, cLeLam 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
/-- 化简后证明s.J的上界。 -/
theorem cBd (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0
/-- 沿滤子验证s.t的上界。 -/
theorem lamBd2 : ∀ᶠ s : Sc in subIff2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2, subIff_20 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
/-- 借助单调性证明幂的上界。 -/
private theorem powBd160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
/-- 沿滤子验证幂的上界。 -/
theorem powBdA19 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ b * s.inverseLogPower (a + b + 1) ≤ s.inverseLogPower a := by
  filter_upwards [evalEqDep c, evalEqDep 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 沿滤子验证幂的上界。 -/
theorem lamBd4 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ b * s.tiA (a + b + 1) ≤ s.tiA a := by
  filter_upwards [cLeLam c, cLeLam 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 沿滤子验证乘积的上界。 -/
theorem mulBd7 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.tiA 1 ≤ s.inverseLogPower a := by
  filter_upwards [evalE9 c a, evalEqDep 1, cLeLam 1] with s hc ht hl
  have addBoundCls : 0 < s.t ^ a := by positivity
  rw [Sc.tiA, Sc.inverseLogPower, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
/-- 沿滤子验证乘积至少为一。 -/
theorem oneLeLam_2 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.inverseLogPower a * s.lam := by
  filter_upwards [evalE9 1 a, evalEqDep 1] with s hc ht
  rw [Sc.inverseLogPower, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
/-- 沿滤子验证s.tiA等条件同时成立。 -/
theorem antitoneBd : ∀ᶠ s : Sc in subIff2, (∀ a, 0 < s.inverseLogPower a) ∧ Antitone s.inverseLogPower ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1, cLeLam 1] with s ht hl
  refine ⟨fun a => by unfold Sc.inverseLogPower; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
/-- 由线性关系推出乘积的上界。 -/
theorem mulLePow2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 20 * s.t ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [cBd 2, cBd (2 ^ (n + 3)), evalEqDep 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hJA : 0 < s.J := by linarith
  have hJEqVolume : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlowAux : s.J ^ N ≤ s.algMap n C₀ := Nat.le_ceil _
  have hupAux : (s.algMap n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.algMap n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlowAux⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) hlowAux
  · calc s.logSubIff n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hupAux
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
/-- 由线性关系推出所需的b₀存在。 -/
theorem existsAtTopLog {p : Sc → Prop} (h : ∀ᶠ s in subIff2, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := iffIffSr.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have finsuppSingle_53 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J hJA h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans hJA
  filter_upwards [finsuppSingle_53, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J hJA hMulEqMulLeMulOfNonnegRight h2 l hl hl'
  have hpowA : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨hMulEqMulLeMulOfNonnegRight, hpowA, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' C
    _ ≤ J := by rwa [← pow_mul]
namespace EvalGtNcard
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : sm12 C₀ J → Prop}
end EvalGtNcard
/-- 由线性关系推出幂的上界。 -/
theorem powBd30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 9 ≤ instProperSpaceMat C₀ s.J := by
  filter_upwards [cBd (361 ^ 2)] with s hJA
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJA
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : UFRep.iocFilter m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hTendstoEqBy : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (UFRep.powLeFilter hJA hTendstoEqBy).trans (by exact_mod_cast Finset.card_le_card hsub)
/-- 沿滤子验证instProperSpaceMat为正。 -/
theorem valPos13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs
end APF.ResGeo
end
end

/- P.M27720 -/
/- 比较不同素数处的剩余几何及点的约化。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {ι : Type} [Fintype ι]
/-- 取mulExpect为√(𝔼 i, f i ^ 2)。 -/
def mulExpect (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)
/-- 由sqrt_nonneg推出mulExpect非负。 -/
theorem valueNonneg_81 (f : ι → ℝ) : 0 ≤ mulExpect f := Real.sqrt_nonneg _
/-- 由Real.sq_sqrt推出幂恒等式。 -/
theorem powEq_94 (f : ι → ℝ) : mulExpect f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)
/-- 由2推出mulExpect的上界。 -/
theorem aBound_2 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : mulExpect f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩
/-- 由sqrt_le_sqrt推出mulExpect的上界。 -/
theorem sqrtLeSqrtExpectLeExpectLe {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : mulExpect f ≤ mulExpect g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)
/-- 改写后证明mulExpect恒等式。 -/
theorem cEq_9 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : mulExpect (fun _ : ι => c) = c := by
  rw [mulExpect, Fintype.expect_const, Real.sqrt_sq hc]
/-- 改写后证明乘积恒等式。 -/
theorem mulEq_335 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : mulExpect (fun i => c * f i) = c * mulExpect f := by
  simp only [mulExpect, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
/-- 由线性关系推出和式的上界。 -/
theorem addBound_235 (f g : ι → ℝ) : mulExpect (fun i => f i + g i) ≤ mulExpect f + mulExpect g := by
  refine aBound_2 (add_nonneg (valueNonneg_81 f) (valueNonneg_81 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ mulExpect f * mulExpect g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (valueNonneg_81 f) (valueNonneg_81 g))).2
    rw [mul_pow, powEq_94, powEq_94]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, powEq_94]
  linarith
/-- 借助单调性证明mulExpect的上界。 -/
theorem addBound_106 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : mulExpect f ≤ mulExpect g + (c + mulExpect e) :=
  calc mulExpect f ≤ mulExpect fun i => g i + (c + e i) := sqrtLeSqrtExpectLeExpectLe h₀ h
    _ ≤ mulExpect g + mulExpect fun i => c + e i := addBound_235 _ _
    _ ≤ mulExpect g + (mulExpect (fun _ : ι => c) + mulExpect e) := by gcongr; exact addBound_235 _ _
    _ = mulExpect g + (c + mulExpect e) := by rw [cEq_9 hc]
end APF.ResGeo.InjNat
end
end

/- P.M87397 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 化简后证明v.b为零。 -/
theorem boundedDegreeMvPoly_7 (n : v.T.toLatSys.X) : v.b 0 n = 0 := by
  simpa using v.natAbsEqMul 0 0 0 n
/-- 由线性关系推出差的上界。 -/
theorem subLeDist_20 (y y' z z' : L2F 𝔏) :
    v.b y (v.isUnitIffEval z) - v.b y' (v.isUnitIffEval z') ≤ dist y y' * radius z + radius y' * dist z z' := by
  have intE : ∀ w, v.intE (v.isUnitIffEval w) = 0 := fun w => (v.intgIdL w w).2.1
  have h₁ := (v.intgIdL y y').2.2.2.2 (v.isUnitIffEval z) L2Pt.o (intE z) v.intEqZero
  have h₂ := (v.intgIdL y' 0).2.2.2.2 (v.isUnitIffEval z) (v.isUnitIffEval z') (intE z) (intE z')
  rw [v.valEqZero16, v.valEqZero16, v.dist5] at h₁
  rw [v.boundedDegreeMvPoly_7, v.boundedDegreeMvPoly_7] at h₂
  have e₁ : dist y.negShift y'.negShift * radius z.negShift ≤ dist y y' * radius z :=
    mul_le_mul (L2F.distBd2 v.totalRank_eq_one y y') (L2F.rBd2 v.totalRank_eq_one z) (valNN _) dist_nonneg
  have e₂ : dist y'.negShift (0 : L2F 𝔏).negShift * dist (v.isUnitIffEval z) (v.isUnitIffEval z') ≤ radius y' * dist z z' :=
    mul_le_mul (L2F.distBd2 v.totalRank_eq_one y' 0) (v.distBd26 z z') dist_nonneg (valNN _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end GeoPlace
namespace AGG
variable {A : AGG}
/-- 改写后证明A.logInt为零。 -/
theorem valueEqZero_725 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logInt ℓ u y z = 0 := by
  rw [logInt, h, Nat.cast_zero, ((A.pl ℓ).intgIdL z z).2.2.2.1, GeoPlace.valEqZero16, mul_zero]
/-- 改写后证明HasSum。 -/
theorem hasSumGtMvPoly (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.logInt ℓ u y z) (A.mvP4 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.logInt ℓ 0 y z = 0 := fun ℓ => valueEqZero_725 (padicValInt.zero) y z
    simpa only [mvP4, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [mvPEqSum2 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    valueEqZero_725 (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z
/-- 整理多项式得差的上界。 -/
theorem mvPolyLeLog_2 (u : ℤ) (y y' z z' : A.M.F) :
    A.mvP4 u y z - A.mvP4 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * radius z + radius y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((hasSumGtMvPoly u y z).sub (hasSumGtMvPoly u y' z'))
    ((hasInt u).mul_right _)
  have h := (A.pl ℓ).subLeDist_20 y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [val3, RMA.distE, NNReal.coe_natCast] at h
  rw [logInt, logInt, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
/-- 化简后证明A.mvP4为零。 -/
theorem mvPolyEqZero_22 (u : ℤ) (z : A.M.F) : A.mvP4 u 0 z = 0 := by
  simp only [mvP4, logInt, GeoPlace.boundedDegreeMvPoly_7, mul_zero, finsum_zero]
/-- 由线性关系推出A.mvP4的上界。 -/
theorem mvPolyLeLog_4 (u : ℤ) (y z : A.M.F) : |A.mvP4 u y z| ≤ Real.log |(u : ℝ)| * (radius y * radius z) := by
  have h₁ := mvPolyLeLog_2 u y 0 z z
  have h₂ := mvPolyLeLog_2 u 0 y z z
  rw [mvPolyEqZero_22, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [radius]; linarith, by rw [radius]; linarith⟩
/-- 由线性关系推出幂的上界。 -/
theorem mvPolyLog_2 {v' u : ℤ} (hvAux : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.mvP4 (v' * u ^ r) y z - A.mvP4 u y w| ≤
      Real.log |(v' : ℝ)| * (radius y * radius z) + Real.log |(u : ℝ)| * (radius y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.logInt ℓ (v' * u ^ r) y z - A.logInt ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (radius y * radius z) +
        Real.log ℓ * padicValInt ℓ u * (radius y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul hvAux (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [logInt, logInt, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have opTgt : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * radius z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [RMA.distE, ← mul_smul, dist_smul_smul_eq_abs_sub, dist_comm _ w, radius]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).subLeDist_20 y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).subLeDist_20 y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left opTgt (valNN y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (hasSumGtMvPoly (v' * u ^ r) y z).sub (hasSumGtMvPoly u y w)
  have bound := ((hasInt v').mul_right (radius y * radius z)).add
    ((hasInt u).mul_right (radius y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end AGG
end APF
end
end

/- P.M10585 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {k : ℕ}
/-- 汇集exIsFac、range等数据。 -/
structure RangeHeightNormTrivData (d : ArakDeg A) (E : AGG.SuppDeg A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  exIsFac : ∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, RMA.radius (E.z v).negShift = n₀
variable {E : AGG.SuppDeg A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}
namespace RangeHeightNormTrivData
/-- 化简后证明E.u恒等式。 -/
theorem range8 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [AGG.SuppDeg.u, h.exIsFac]
/-- 改写后证明E.saMvP。 -/
theorem outsidePartL (h : RangeHeightNormTrivData d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.saMvP (atTopElim p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.degNeEval v (atTopElim p) = p.1 + (v : ℕ) * p.2 := by simp [BinFm.Data.degNeEval, E.cast, h.exIsFac, matZ, atTopElim]
  rw [this]
  positivity
/-- 改写后证明和式的上界。 -/
theorem logLeFinrank_4 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (isRelBind : IsCoprime p.1 p.2) : ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      A.mvP4 p.1 (E.rHBd (atTopElim p)) (E.z 0) +
        k * (ht p * n₀ * RMA.radius (E.rHBd (atTopElim p)).negShift + log7 C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range isRelBind (h.outsidePartL h₁ h₂) (by simp [AGG.CharZeroInj.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.range8 0]
  simpa [mul_add] using tail
/-- 化简后证明和式恒等式。 -/
theorem trivEqAdd (h : RangeHeightNormTrivData d E ρ D₀ n₀) : ∑ v, d.suppLog (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.trivE, h.height]
end RangeHeightNormTrivData
/-- 化简后证明ht恒等式。 -/
theorem logEq_129 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
/-- 化简后证明ht恒等式。 -/
theorem logEq_135 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]
/-- 由hu'推出对数为零。 -/
theorem maxEqZero_2 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))
/-- 由线性关系推出对数的上界。 -/
theorem RangeHeightNormTrivData.fin (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * RMA.radius (E.rHBd (atTopElim (u, 1))).negShift ^ 2 - k * (Real.log u * n₀ * RMA.radius (E.rHBd (atTopElim (u, 1))).negShift) +
      d.D (E.rHBd (atTopElim (u, 1))) - (k + 1) * D₀ - (k + 1) * log7 C (k + 1) ρ E.H ≤
    A.mvP4 u (E.rHBd (atTopElim (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.outsidePartL h₁ one_pos)
    (by simp [AGG.CharZeroInj.triv])).1
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have hMaxEq_3 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [logEq_129 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.range8]; simp)
  rw [hMaxEq_3, h.trivEqAdd, d.trivE] at main
  rw [logEq_129 (by omega)] at main expIdentityMemSubalgebra
  linarith
/-- 用外延性验证对数的上界。 -/
theorem RangeHeightNormTrivData.degLeN (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * RMA.radius (E.rHBd (atTopElim (1, u))).negShift ^ 2 - k * (Real.log u * n₀ * RMA.radius (E.rHBd (atTopElim (1, u))).negShift) +
      d.D (E.rHBd (atTopElim (1, u))) - (k + 1) * D₀ - (k + 1) * log7 C (k + 1) ρ E.H ≤
    d.logBd16 (E.rHBd (atTopElim (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.outsidePartL one_pos h₂)
    (by simp [AGG.CharZeroInj.triv])).2.2 0 (by rw [h.exIsFac, Matrix.one_fin_two]; simp) (by simp; omega)
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.mvP4 1 (E.rHBd (atTopElim (1, u))) (E.z 0) = 0 := by
    simpa using AGG.mvPLog one_ne_zero (E.rHBd (atTopElim (1, u))) (E.z 0)
  have hMaxEq_3 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hvAux => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hvAux).2 (Fin.ext e)
        omega
      rw [logEq_135 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.range8]; nlinarith)
  rw [hMaxEq_3, h.trivEqAdd, d.trivE] at main
  rw [logEq_135 (by omega)] at main expIdentityMemSubalgebra
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main expIdentityMemSubalgebra
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
end
end

/- P.M19792 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
noncomputable section
namespace APF.PPM.WCP.ArFm
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {d n : ℕ}
variable {K : Type} [Field K]
/-- 用反证法证明所需的B存在。 -/
theorem normLePow (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WVD.constantCoeffEqZero_3 (n * d) M
  refine ⟨D, fun p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsCore : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := hD (WVD.dep37 (p := p) (n := d) (k := K)) (rename polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective polyMvP3 injInr3 (by simpa using h))) (renameMemSupp Q) (renameA hQ)
    (Nat.succ_pos _) hNsCore
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hAdjoinMembership hAevalEqAlgebraMap_4
  refine hH ?_
  rw [gEqZero3 hAdjoinMembership hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [rename4]
    exact rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
end APF.PPM.WCP.ArFm
end
end

/- P.M03798 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
section taylorAux_2
variable {R : Type} [CommRing R] {r : ℕ}
/-- 逐点定义idealMvPoly_27。 -/
private def idealMvPoly_27 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}, add_mem' := by
      intro a b ha hb μ hμ
      simp [ha μ hμ, hb μ hμ]
    zero_mem' := by
      intro μ _
      simp
    smul_mem' := by
      classical
      intro c η hη μ hμ
      rw [smul_eq_mul, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := congrArg Finsupp.degree hp
      rw [map_add] at h
      have h2 : p.2.degree < m := by omega
      simp [hη _ h2] }
/-- 由定义得属于idealMvPoly_27。 -/
private theorem coeffEqZero_12 {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ idealMvPoly_27 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl
/-- 由2推出属于idealMvPoly_27。 -/
private theorem absurdNotLtZeroMem (η : MvPolynomial (Fin r) R) : η ∈ idealMvPoly_27 R r 0 :=
  coeffEqZero_12.2 fun _ h => absurd h (Nat.not_lt_zero _)
/-- 由hη推出idealMvPoly_27的上界。 -/
private theorem ltOfLtOfLeLe {a b : ℕ} (h : a ≤ b) : idealMvPoly_27 R r b ≤ idealMvPoly_27 R r a :=
  fun _ hη => coeffEqZero_12.2 fun μ hμ => coeffEqZero_12.1 hη μ (lt_of_lt_of_le hμ h)
/-- 由整数约束推出属于idealMvPoly_27。 -/
private theorem mulMemAdd_7 {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealMvPoly_27 R r a) (hy : y ∈ idealMvPoly_27 R r b) : x * y ∈ idealMvPoly_27 R r (a + b) := by
  classical
  refine coeffEqZero_12.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [coeffEqZero_12.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [coeffEqZero_12.1 hy _ h2]
/-- 由整数约束推出属于idealMvPoly_27。 -/
private theorem mvPolyMembership_24 (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ idealMvPoly_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp
/-- 改写后证明属于idealMvPoly_27。 -/
private theorem monomialMemDegree (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ idealMvPoly_27 R r ν.degree := by
  classical
  refine coeffEqZero_12.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl
/-- 由整数约束推出属于idealMvPoly_27。 -/
private theorem subMembership_21 {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ idealMvPoly_27 R r 1 := by
  refine coeffEqZero_12.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]
/-- 化简后证明DegreeCoeffCond的等价刻画。 -/
private theorem subIff_26 {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    DegreeCoeffCond m η η' ↔ η - η' ∈ idealMvPoly_27 R r m := by
  simp only [DegreeCoeffCond, coeffEqZero_12, coeff_sub, sub_eq_zero]
/-- 用归纳法证明属于idealMvPoly_27。 -/
private theorem depMembership_11 {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ idealMvPoly_27 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ idealMvPoly_27 R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ idealMvPoly_27 R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ idealMvPoly_27 R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨absurdNotLtZeroMem _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have hk1Aux := hx k (Finset.mem_insert_self k S)
    have hk2Aux := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨mulMemAdd_7 hk1Aux h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := mulMemAdd_7 hk2Aux h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ idealMvPoly_27 R r (a k) := by
        have h4 := Ideal.sub_mem _ hk1Aux (ltOfLtOfLeLe (Nat.le_succ _) hk2Aux)
        simpa using h4
      have h5 := mulMemAdd_7 hyk h2
      rwa [← add_assoc] at h5
/-- 化简后证明属于idealMvPoly_27。 -/
private theorem powMemDep_3 {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealMvPoly_27 R r a) (hxy : x - y ∈ idealMvPoly_27 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ idealMvPoly_27 R r (n * a) ∧ x ^ n - y ^ n ∈ idealMvPoly_27 R r (n * a + 1) := by
  have h := depMembership_11 (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h
end taylorAux_2
section Taylor
variable {F : Type} [Field F] {r : ℕ}
/-- 由map_add推出和式恒等式。 -/
private theorem addEq_76 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q
/-- 由map_mul推出乘积恒等式。 -/
private theorem mulEq_143 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P * Q) = mvPolyAux_25 s P * mvPolyAux_25 s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q
/-- 由map_pow推出幂恒等式。 -/
private theorem powEq_151 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    mvPolyAux_25 s (P ^ n) = mvPolyAux_25 s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n
/-- 由map_prod推出乘积恒等式。 -/
private theorem prodEq_11 {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (∏ k ∈ S, P k) = ∏ k ∈ S, mvPolyAux_25 s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S
/-- 由map_zero推出mvPolyAux_25为零。 -/
private theorem valueEqZero_409 (s : Fin r → 𝓞 F) : mvPolyAux_25 s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqAeval_4 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P
/-- 化简后证明所需的P存在。 -/
private theorem totalDegreeEqAeval_3 (s : Fin r → 𝓞 F) (hs : Function.Surjective (valueAux s)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a := by
  obtain ⟨c, rfl⟩ := hs a
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [valueAux, phaseAux]
/-- 要求所需的P存在。 -/
private def MvPolyCond_31 (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - mvPolyAux_25 s P ∈ idealMvPoly_27 (𝓞 F) r m
/-- 由rwa推出MvPolyCond_31。 -/
private theorem subZero (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ idealMvPoly_27 (𝓞 F) r m) : MvPolyCond_31 s m η :=
  ⟨0, by rwa [valueEqZero_409, sub_zero]⟩
/-- 整理多项式得MvPolyCond_31。 -/
private theorem MvPolyCond_31.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolyCond_31 s m η) (h' : MvPolyCond_31 s m η') : MvPolyCond_31 s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [addEq_76, show η + η' - (mvPolyAux_25 s P + mvPolyAux_25 s P') =
    (η - mvPolyAux_25 s P) + (η' - mvPolyAux_25 s P') by ring]
  exact Ideal.add_mem _ hP hP'
/-- 由sum_induction推出MvPolyCond_31。 -/
private theorem sumMembership_32 {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, MvPolyCond_31 s m (η k)) :
    MvPolyCond_31 s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (MvPolyCond_31 s m) (fun _ _ => MvPolyCond_31.add)
    (subZero s (Submodule.zero_mem _)) h
/-- 改写后证明MvPolyCond_31。 -/
private theorem MvPolyCond_31.mulEq_143 {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : MvPolyCond_31 s m η) (Q : MvPolynomial (Fin r) ℤ) : MvPolyCond_31 s m (mvPolyAux_25 s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [Arithmetic.AllDegreesForm.mulEq_143, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP
/-- 整理多项式得MvPolyCond_31。 -/
private theorem degreeMonomial {s : Fin r → 𝓞 F} (hs : Function.Surjective (valueAux s))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    MvPolyCond_31 s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨Pa, hPa⟩ := totalDegreeEqAeval_3 s hs a
  have hDerivativeEq_3 : ∀ i, d * X i ∈ idealMvPoly_27 (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (mvPolyMembership_24 i)
  have hpowA : ∀ i, (d * X i) ^ μ i ∈ idealMvPoly_27 (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - mvPolyAux_25 s (Q i) ^ μ i ∈ idealMvPoly_27 (𝓞 F) r (μ i + 1) := fun i => by
    simpa using powMemDep_3 (hDerivativeEq_3 i) (hQ i) (μ i)
  have hprodA := depMembership_11 μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => mvPolyAux_25 s (Q i) ^ μ i) (fun i _ => (hpowA i).1) (fun i _ => (hpowA i).2)
  rw [← Finsupp.degree_apply] at hprodA
  have arithSubmMatrix_87 : C a - mvPolyAux_25 s Pa ∈ idealMvPoly_27 (𝓞 F) r 1 := by
    have h := subMembership_21 (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := subMembership_21 (R := 𝓞 F) (η := mvPolyAux_25 s Pa)
      ((coeffEqAeval_4 s Pa).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨Pa * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, Arithmetic.AllDegreesForm.mulEq_143, prodEq_11]
  simp only [powEq_151]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      mvPolyAux_25 s Pa * ∏ i ∈ μ.support, mvPolyAux_25 s (Q i) ^ μ i =
      (C a - mvPolyAux_25 s Pa) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        mvPolyAux_25 s Pa * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, mvPolyAux_25 s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hprodA.2)
  have h := mulMemAdd_7 arithSubmMatrix_87 hprodA.1
  rwa [add_comm 1] at h
/-- 由整数约束推出MvPolyCond_31。 -/
private theorem asSumMulSum {s : Fin r → 𝓞 F} (hs : Function.Surjective (valueAux s))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ idealMvPoly_27 (𝓞 F) r j) :
    MvPolyCond_31 s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine sumMembership_32 _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [coeffEqZero_12.1 hη ν h, monomial_zero, mul_zero]
    exact subZero s (Submodule.zero_mem _)
  · subst h
    exact degreeMonomial hs hQ ν _
  · exact subZero s (Ideal.mul_mem_left _ _
      (ltOfLtOfLeLe (by omega) (monomialMemDegree ν _)))
/-- 用归纳法证明MvPolyCond_31。 -/
private theorem subZeroSucc {s : Fin r → 𝓞 F} (hs : Function.Surjective (valueAux s))
    {mvPolyAux_1033 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, mvPolyAux_25 s mvPolyAux_1033 * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : MvPolyCond_31 s k (mvPolyAux_25 s mvPolyAux_1033 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact subZero s (absurdNotLtZeroMem _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := asSumMulSum hs hQ k hP
    refine ⟨mvPolyAux_1033 ^ (2 * k + 1) * P + mvPolyAux_1033 ^ (k + 1) * Q', ?_⟩
    rw [addEq_76, Arithmetic.AllDegreesForm.mulEq_143, Arithmetic.AllDegreesForm.mulEq_143, powEq_151,
      powEq_151]
    rw [show mvPolyAux_25 s mvPolyAux_1033 ^ ((k + 1) ^ 2) * η -
        (mvPolyAux_25 s mvPolyAux_1033 ^ (2 * k + 1) * mvPolyAux_25 s P + mvPolyAux_25 s mvPolyAux_1033 ^ (k + 1) * mvPolyAux_25 s Q') =
        mvPolyAux_25 s mvPolyAux_1033 ^ (k + 1) * (mvPolyAux_25 s mvPolyAux_1033 ^ k * (mvPolyAux_25 s mvPolyAux_1033 ^ (k ^ 2) * η -
          mvPolyAux_25 s P) - mvPolyAux_25 s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'
/-- 由整数约束推出幂的上界。 -/
private theorem powLeK {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega
end Taylor
/-- 分情形证明该结论。 -/
theorem eqZeroOrPosAbsurd : NumberFieldSurjectiveCond := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨mvPolyAux_1033, hNatDegreeEq_4⟩ := totalDegreeEqAeval_3 s hs δ
  set d := mvPolyAux_25 s mvPolyAux_1033 with hd
  have hε : C δ - d ∈ idealMvPoly_27 (𝓞 F) r 1 := by
    have h := subMembership_21 (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := subMembership_21 (R := 𝓞 F) (η := d) ((coeffEqAeval_4 s mvPolyAux_1033).trans hNatDegreeEq_4)
    simpa using Ideal.sub_mem _ h h'
  have cardAux_132 : ∀ i, d * X i - mvPolyAux_25 s (Q i) ∈ idealMvPoly_27 (𝓞 F) r 2 := fun i => by
    have h1 := mulMemAdd_7 hε (mvPolyMembership_24 (R := 𝓞 F) i)
    have h2 := (subIff_26 (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - mvPolyAux_25 s (Q i) =
      -((C δ - d) * X i) - (mvPolyAux_25 s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have hmainA : MvPolyCond_31 s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine sumMembership_32 _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases injRingHom : m ≤ m ^ 3 - k
    · refine subZero s ?_
      have h := (powMemDep_3 (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (ltOfLtOfLeLe injRingHom h)
    · have hk2Aux : m ^ 2 ≤ k := powLeK hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (subZeroSucc hs cardAux_132 m ((C δ - d) ^ (m ^ 3 - k) * c * η)).mulEq_143
        (mvPolyAux_1033 ^ (k - m ^ 2))
      rw [powEq_151, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel hk2Aux, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := hmainA
  exact ⟨P, (subIff_26 (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩
end Arithmetic.AllDegreesForm
end
end
