import Conjectures.Goldbach.AlreadFieldsDiscriminant.CAT0Ultralimits
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbcConstants

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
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

/- P.M42151 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 由多项式不等式推出维数的上界。 -/
theorem finrankLeLog_2 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ 2 * (1 + Real.log |(discr F : ℝ)|) := by
  set d := finrank ℚ F
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hLogNonneg : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have hM : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d ≤ |(discr F : ℝ)| := by
      have h := abs_discr_ge hd
      rwa [Int.cast_abs] at h
    have hpos : 0 < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d := by positivity
    have hl := Real.log_le_log hpos hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    have h1 : -1 ≤ Real.log (4 / 9 : ℝ) := by
      have e1 : Real.log (4 / 9 : ℝ) = 2 * Real.log (2 / 3) := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.log_pow]
        norm_num
      have e2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
        rw [← Real.log_inv]
        norm_num
      have h32 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have h2 : 1 / 2 ≤ Real.log (3 * Real.pi / 4) := by
      have hx : 0 < 4 / (3 * Real.pi) := by positivity
      have hle := Real.log_le_sub_one_of_pos hx
      have e : Real.log (4 / (3 * Real.pi)) = -Real.log (3 * Real.pi / 4) := by
        rw [← Real.log_inv, inv_div]
      have finsuppSingle_53 : 4 / (3 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hmul : (d : ℝ) * (1 / 2) ≤ d * Real.log (3 * Real.pi / 4) :=
      mul_le_mul_of_nonneg_left h2 hd0Aux
    linarith
  · have h : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial IsDedekindDomain
/-- 由div_nonneg推出logarithmicRadical非负。 -/
theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x := by
  unfold AbcStatement.logarithmicRadical
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)
/-- 清分母后证明赋值恒等式。 -/
private lemma valuationEqIntValuation {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) :
    v.valuation F ((a : F) / b) = v.intValuation a / v.intValuation b ∧
      v.valuation F ((a : F) / b - 1) = v.intValuation (a - b) / v.intValuation b := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  have hsub : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    field_simp
  rw [hsub, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, and_self]
/-- 由simp_rw推出HeightOneSpectrum。 -/
private lemma heightOneSpectrumStrictBound_3 {F : Type} [Field F] [NumberField F] (r : 𝓞 F)
    (hr : r ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.intValuation r < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
/-- 用反证法证明乘积的上界。 -/
theorem mulLeAbcStatement {F : Type} [Field F] [NumberField F] (a b : 𝓞 F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) :
    truncatedRadical 3 (X 0 * X 1 * (X 0 - X 1)) a b ≤ AbcStatement.logarithmicRadical ((a : F) / b) := by
  unfold truncatedRadical AbcStatement.logarithmicRadical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) =
      a * b * (a - b) := by simp
  simp only [heval]
  have hr : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have indepAux_39 : {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3} ⊆
      {v | v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := valuationEqIntValuation v a b hb
    have hbv : v.intValuation b ≠ 0 := v.intValuation_ne_zero b hb
    rw [e1, div_eq_one_iff_eq hbv] at h1
    rw [e2, div_eq_one_iff_eq hbv] at h2
    rw [map_mul, map_mul, h1, h2, max_self, pow_three, mul_assoc] at hvAux
    exact lt_irrefl _ hvAux
  have hRS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} ⊆
      {v | v.intValuation (a * b * (a - b)) < 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra h
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem] at h
    have h3 : a - b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    obtain ⟨e1, e2⟩ := valuationEqIntValuation v a b hb
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
    rw [e1, e2, h1, h2, h3, div_one] at hvAux
    simp at hvAux
  have hS := heightOneSpectrumStrictBound_3 (a * b * (a - b)) hr
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3},
      Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1},
      Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (indepAux_39.trans hRS)),
    finsum_mem_eq_finite_toFinset_sum _ (hS.subset hRS)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using indepAux_39)
    fun _ _ _ => Real.log_natCast_nonneg _
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open MvPolynomial
/-- 改写后证明Irreducible。 -/
private theorem irreducibleMvPoly (K : Type) [Field K] :
    Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have hNeA : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
    simp [coeff_X, hNeA]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have h := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at h
  · exact isUnit_of_dvd_one (hc ▸ hx _)
/-- 由hq推出该结论。 -/
private theorem qDivisibility_2 {K : Type} [Field K] {p q : MvPolynomial (Fin 2) K}
    (f : Fin 2 → K) (hp : eval f p = 0) (hq : eval f q ≠ 0) : ¬ p ∣ q := fun h =>
  hq (zero_dvd_iff.mp (hp ▸ map_dvd (eval f) h))
/-- 化简后证明Squarefree。 -/
theorem squarefreeMvPoly_2 (K : Type) [Field K] :
    Squarefree (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) K) := by
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h01Aux : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![0, 1] (by simp) (by simp))
  have h0d : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![0, 1] (by simp) (by simp))
  have lamAux_83 : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h1.isRelPrime_iff_not_dvd.mpr (qDivisibility_2 ![1, 0] (by simp) (by simp))
  exact squarefree_mul_iff.mpr ⟨h0d.mul_left lamAux_83,
    squarefree_mul_iff.mpr ⟨h01Aux, h0.squarefree, h1.squarefree⟩,
    (irreducibleMvPoly K).squarefree⟩
end Arithmetic.AllDegreesForm
end

/- P.M71062 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF
namespace CAT0
variable {ι G : Type*} [Group G] {X : ι → Type*} [∀ a, MetricSpace (X a)] [∀ a, CAT0 (X a)]
  [∀ a, MulAction G (X a)] [∀ a, IsIsometricSMul G (X a)]
/-- 逐点验证所需的p存在。 -/
theorem distLeR_6 [Fintype ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a) {K : ∀ a, Set (X a)} (hK : ∀ a, ClNonemp (K a))
    (x : ∀ a, X a) (hx : ∀ (g : G) a, g • x a ∈ K a) {r : ℝ}
    (hr : ∀ g : G, ∑ a, w a * dist (g • x a) (x a) ^ 2 ≤ r) :
    ∃ p : ∀ a, X a, (∀ a, p a ∈ K a) ∧ (∀ (g : G) a, g • p a = p a) ∧ ∑ a, w a * dist (p a) (x a) ^ 2 ≤ r := by
  let Y : ι → Type _ := fun a => metricSpaceDist ⟨√(w a), Real.sqrt_pos.2 (hw a)⟩ (X a)
  let c : PiLp 2 Y → ∀ a, X a := fun p a => p.ofLp a
  have distEqSm : ∀ p q : PiLp 2 Y, dist p q ^ 2 = ∑ a, w a * dist (c p a) (c q a) ^ 2 := fun p q => by
    have e : ∑ a, w a * dist (c p a) (c q a) ^ 2 = ∑ a, dist (p.ofLp a) (q.ofLp a) ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun a _ => by
        change _ = (√(w a) * dist (c p a) (c q a)) ^ (2 : ℝ)
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw a).le]
    rw [e, PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  let : MulAction G (PiLp 2 Y) :=
    { smul := fun g p => WithLp.toLp 2 fun a => (g • c p a : X a)
      one_smul := fun p => congrArg (WithLp.toLp 2) (funext fun a => one_smul G (c p a))
      mul_smul := fun g h p => congrArg (WithLp.toLp 2) (funext fun a => mul_smul g h (c p a)) }
  have smul_apply : ∀ (g : G) (p : PiLp 2 Y) a, c (g • p) a = g • c p a := fun _ _ _ => rfl
  have : IsIsometricSMul G (PiLp 2 Y) := ⟨fun g => Isometry.of_dist_eq fun p q => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqSm, distEqSm]
    simp only [smul_apply, dist_smul]⟩
  have cont : ∀ a, Continuous fun p => c p a := fun a => by
    refine (LipschitzWith.of_dist_le_mul (K := (√(w a)).toNNReal⁻¹) fun p q => ?_).continuous
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _), le_inv_mul_iff₀ (Real.sqrt_pos.2 (hw a))]
    exact PiLp.dist_apply_le p q a
  have conv : ClNonemp {p : PiLp 2 Y | ∀ a, c p a ∈ K a} := by
    refine ⟨?_, fun p hp q hq t ht a => ?_, WithLp.toLp 2 fun a => (hK a).ne.some, fun a => (hK a).ne.some_mem⟩
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => (hK a).closed.preimage (cont a)
    · have e : c (geodesicPt p q t) a = geodesicPt (c p a) (c q a) t :=
        (ofLpEq p q ht a).trans (pEqDist (X := X a) _ _ _ ht)
      exact e ▸ (hK a).convex _ (hp a) _ (hq a) t ht
  have tendstoGtAtTop : 0 ≤ r := le_trans (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _)) (hr 1)
  obtain ⟨p, hp, fix, opTgt⟩ := distLeR2 (G := G) conv (WithLp.toLp 2 x) √r hx fun g =>
    Real.le_sqrt_of_sq_le ((distEqSm _ _).trans_le (hr g))
  exact ⟨c p, hp, fun g a => congrArg (fun q => c q a) (fix g),
    (distEqSm p (WithLp.toLp 2 x)).symm.trans_le ((Real.le_sqrt dist_nonneg tendstoGtAtTop).1 opTgt)⟩
/-- 由线性关系推出所需的p存在。 -/
theorem distBound_87 (s : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ s, 0 < w a) {K : ∀ a, Set (X a)}
    (hK : ∀ a, ClNonemp (K a)) (o : ∀ a, X a) (ho : ∀ (g : G) a, g • o a = o a) (x : ∀ a, X a)
    (hx : ∀ (g : G) a, g • x a ∈ K a) :
    ∃ (p : ∀ a, X a) (g₀ : G), (∀ a, p a ∈ K a) ∧ (∀ g : G, ∀ a ∈ s, g • p a = p a) ∧
      ∑ a ∈ s, w a * dist (p a) (x a) ^ 2 ≤ 2 * ∑ a ∈ s, w a * dist (g₀ • x a) (x a) ^ 2 := by
  classical
  let f : G → ℝ := fun g => ∑ a ∈ s, w a * dist (g • x a) (x a) ^ 2
  have bdd : BddAbove (Set.range f) := by
    refine ⟨∑ a ∈ s, w a * (2 * dist (x a) (o a)) ^ 2, Set.forall_mem_range.2 fun g => ?_⟩
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha).le
    have h := dist_triangle_right (g • x a) (x a) (o a)
    rw [← ho g a, dist_smul, ho g a, ← two_mul] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have opTgt : ∃ g₀, ∀ g, f g ≤ 2 * f g₀ := by
    have one : f 1 = 0 := by simp [f]
    rcases (one.ge.trans (le_ciSup bdd 1)).eq_or_lt with h | h
    · exact ⟨1, fun g => by rw [one, mul_zero, h]; exact le_ciSup bdd g⟩
    · obtain ⟨g₀, h₀⟩ := exists_lt_of_lt_ciSup (half_lt_self h)
      exact ⟨g₀, fun g => by linarith [le_ciSup bdd g]⟩
  obtain ⟨g₀, h₀⟩ := opTgt
  obtain ⟨p, mem, fix, le⟩ := distLeR_6 (G := G) (X := fun a : s => X a) (w := fun a => w a)
    (fun a => hw a a.2) (fun a => hK a) (fun a => x a) (fun g a => hx g a) (r := 2 * f g₀)
    fun g => (Finset.sum_coe_sort s fun a => w a * dist (g • x a) (x a) ^ 2).trans_le (h₀ g)
  refine ⟨fun a => if h : a ∈ s then p ⟨a, h⟩ else x a, g₀, fun a => ?_, fun g a ha => ?_, le_trans ?_ le⟩
  · dsimp only
    split_ifs with h
    exacts [mem ⟨a, h⟩, by simpa using hx 1 a]
  · simpa only [dite_eq_left ha] using fix g ⟨a, ha⟩
  · rw [← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun a _ => by simp only [dite_eq_left a.2]).le
end CAT0
end APF
end
end

/- P.M92255 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明所需的e存在。 -/
theorem existsBasis_2 {M E : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M)
    (hvAux : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (hspanA : Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hspanA, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hvAux)
  have hU : ArithAllDegreesFormCond_18 (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := sumEq_54 ψ hψ v b' hb hspanA 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]
end Arithmetic.AllDegreesForm
end
end

/- P.M46991 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
namespace Arithmetic.AllDegreesForm.BddDegA
open NumberField Module AbcStatement
/-- 将误差写成二层幂塔乘以对数根判别式及次数对数幂之和。 -/
def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))
end Arithmetic.AllDegreesForm.BddDegA
end

/- P.M43372 -/
/- 以绝对对数高度和对数根基表述数域不等式。 -/
section
namespace Arithmetic.AllDegreesForm.BddDegA
open NumberField Module AbcStatement
/-- 改用三层幂塔作统一系数，保留判别式与次数两项。 -/
def CoarseInequality : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ tower 2 (2 ^ 11 * (t + 2)))
end Arithmetic.AllDegreesForm.BddDegA
end
