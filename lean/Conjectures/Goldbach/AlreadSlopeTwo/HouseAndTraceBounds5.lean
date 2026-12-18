import Conjectures.Goldbach.AlreadSlopeTwo.UnipotentAverages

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

/-! 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 -/

section -- P.M00667
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors ComplexConjugate
section Dual
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
/-- 用localizationLocalization定义 basisFinrank_6。 -/ private def basisFinrank_6 : Basis (Fin (finrank ℚ F)) ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω
/-- 用代数迹定义 basisFinrank。 -/ private def basisFinrank : Basis (Fin (finrank ℚ F)) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (basisFinrank_6 ω)
/-- 证明 basisFinrank_6 ω j = ((ω j : 𝓞 F) : F)。 -/ private theorem basisFinrankEq (j : Fin (finrank ℚ F)) : basisFinrank_6 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j
/-- 改写后证明代数迹的等式。 -/ private theorem traceEq_29 (k j : Fin (finrank ℚ F)) :
    Algebra.trace ℚ F (basisFinrank ω k * basisFinrank_6 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _
/-- 求出 Algebra.trace ℚ F (basisFinrank ω k * z) 的等价表达式。 -/ private theorem traceEqBasisFinrank (k : Fin (finrank ℚ F)) (z : F) :
    Algebra.trace ℚ F (basisFinrank ω k * z) = (basisFinrank_6 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (basisFinrank ω k) = (basisFinrank_6 ω).coord k := by
    refine (basisFinrank_6 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, traceEq_29, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'
/-- 改写后证明左端表达式等于 (ω.repr a k : ℚ)。 -/ private theorem traceEqRepr_2 (k : Fin (finrank ℚ F)) (a : 𝓞 F) :
    Algebra.trace ℚ F (basisFinrank ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [traceEqBasisFinrank]
  simp [basisFinrank_6]
/-- 改写后证明代数迹的等式。 -/ private theorem yEqTrace (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * basisFinrank_6 ω j) • basisFinrank ω j := by
  conv_lhs => rw [← (basisFinrank ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
/-- 改写后证明和式的等式。 -/ private theorem basisFinrankEqOne : ∑ j, ((ω j : 𝓞 F) : F) * basisFinrank ω j = 1 := by
  classical
  rw [(basisFinrank ω).ext_elem_iff]
  intro i
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum, Algebra.trace_eq_matrix_trace (basisFinrank_6 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← traceEqBasisFinrank]
  simp only [basisFinrankEq, basisFinrank]
  congr 1
  ring
/-- 求出 (x : F) * basisFinrank ω k 的等价表达式。 -/ private theorem basisFinrankEqRepr (x : 𝓞 F) (k : Fin (finrank ℚ F)) :
    (x : F) * basisFinrank ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j := by
  conv_lhs => rw [yEqTrace ω ((x : F) * basisFinrank ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * basisFinrank ω k * basisFinrank_6 ω j) = (ω.repr (x * ω j) k : ℚ) := by
    rw [← traceEqRepr_2, basisFinrankEq]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]
/-- 改写后证明basisFinrank的归属条件。 -/ private theorem basisFinrankMemFractionalIdeal (k : Fin (finrank ℚ F)) :
    basisFinrank ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := traceEqRepr_2 ω k a
  simpa using h.symm
/-- 选取 z 使 (z : F) = (δ : F) * basisFinrank ω k。 -/ private theorem basisFinrankEq_2 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F))
    (k : Fin (finrank ℚ F)) : ∃ z : 𝓞 F, (z : F) = (δ : F) * basisFinrank ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈ ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (basisFinrankMemFractionalIdeal ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2
end Dual
section House
variable {F : Type} [Field F] [NumberField F]
/-- 求出 ((Algebra.trace ℚ F x : ℚ) : ℝ) 的等价表达式。 -/ private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x)
      fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 改写后证明 house y ≤ B。 -/ private theorem houseLeB (y : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w y ≤ B) : house y ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 分情况证明 house y ≤ 2 * S。 -/ private theorem houseLeMul_2 (y : F) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ a : 𝓞 F, |((Algebra.trace ℚ F (y * a) : ℚ) : ℝ)| ≤ S * house (a : F)) : house y ≤ 2 * S := by
  classical
  obtain ⟨w₀, -, hw₀⟩ :=
    Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w y) Finset.univ_nonempty
  set g := w₀ y with hg
  have hg0 : 0 ≤ g := apply_nonneg _ _
  have hy : house y ≤ g := houseLeB y g hg0 fun w => hw₀ w (Finset.mem_univ _)
  rcases hg0.eq_or_lt with hDivNeZeroDistinct | hGPos
  · linarith
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hd1Aux : 1 ≤ d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  set μ := finrankExp F with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, finrankExp]; positivity
  set R : ℝ := 3 * d * μ with hR
  set e : ℂ := w₀.embedding y with he
  have hNeA : ‖e‖ = g := InfinitePlace.norm_embedding_eq w₀ y
  set t : InfinitePlace F → ℂ := fun w => if w = w₀ then ((R / g : ℝ) : ℂ) * conj e else 0
    with ht
  have htle : ∀ w, ‖t w‖ ≤ R := by
    intro w
    simp only [ht]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Complex.norm_conj, hNeA, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hGPos.ne']
    · rw [norm_zero]; positivity
  set x : mixedSpace F := (fun w => (t w.1).re, fun w => t w.1) with hx
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) x
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have valuationAlgebraMap_5 : ∀ w : InfinitePlace F, ‖w.embedding (a : F) - t w‖ ≤ μ := by
    intro w
    have hc := aevalAux_80 w
    rw [mul_one] at hc
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw] at hc
      have hr : ∀ z : F, w.embedding z = ((InfinitePlace.embedding_of_isReal hw z : ℝ) : ℂ) := fun z => (InfinitePlace.embedding_of_isReal_apply hw z).symm
      have htwAux : t w = (((t w).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [ht, Complex.ofReal_im]
          split_ifs with h0
          · subst h0
            rw [he, hr y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp
      conv_lhs => rw [hr (a : F), htwAux]
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isReal] using hc
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw'] at hc
      rw [norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isComplex] using hc
  have ha : house ((a : 𝓞 F) : F) ≤ R + μ := by
    refine houseLeB _ _ (by positivity) fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a : F)‖ = ‖t w + (w.embedding (a : F) - t w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖t w‖ + ‖w.embedding (a : F) - t w‖ := norm_add_le _ _
      _ ≤ R + μ := add_le_add (htle w) (valuationAlgebraMap_5 w)
  have pair27 : ∀ w, (w.embedding y * t w).re = if w = w₀ then R * g else 0 := by
    intro w
    simp only [ht]
    split_ifs with h0
    · rw [h0, ← he, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, hNeA, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hGPos.ne']
    · simp
  have hlowAux : ∀ w : InfinitePlace F, (w.embedding y * t w).re - g * μ ≤ (w.embedding (y * a)).re := by
    intro w
    have h1 : w.embedding (y * a) = w.embedding y * t w + w.embedding y * (w.embedding (a : F) - t w) := by
      rw [map_mul]; ring
    have h2 : ‖w.embedding y * (w.embedding (a : F) - t w)‖ ≤ g * μ := by
      rw [norm_mul, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul (hw₀ w (Finset.mem_univ _)) (valuationAlgebraMap_5 w) (norm_nonneg _) hg0
    have h3 := Complex.abs_re_le_norm (w.embedding y * (w.embedding (a : F) - t w))
    rw [h1, Complex.add_re]
    linarith [neg_abs_le (w.embedding y * (w.embedding (a : F) - t w)).re]
  have htrAux : R * g - d * (g * μ) ≤ ((Algebra.trace ℚ F (y * a) : ℚ) : ℝ) := by
    rw [traceEqInfinitePlace]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((w.embedding y * t w).re - g * μ) = (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, pair27, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, hd, ← InfinitePlace.sum_mult_eq]
      push_cast
      ring
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have hRLeG : 0 ≤ R * g := by positivity
    calc R * g - d * (g * μ) ≤ (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by nlinarith
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hlowAux w) (by positivity)
  have hupAux := (le_abs_self _).trans (h a)
  have hS' : S * house ((a : 𝓞 F) : F) ≤ S * (R + μ) := mul_le_mul_of_nonneg_left ha hS
  have key : 2 * d * μ * g ≤ 2 * d * μ * (2 * S) := by
    rw [hR] at htrAux hS'
    have h1 : S * μ * 1 ≤ S * μ * d := mul_le_mul_of_nonneg_left hd1Aux (mul_nonneg hS hμ0.le)
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith
end House
/-- 改写后证明条件 NumFieldBasisCond_4。 -/ theorem basisFinrankTraceEq : NumFieldBasisCond_4 := by
  intro F _ _ ω hω
  refine ⟨fun k => basisFinrank ω k, fun j k => ?_, basisFinrankEqOne ω, basisFinrankEqRepr ω, fun k => ?_, fun δ hδ k => basisFinrankEq_2 ω δ hδ k⟩
  · rw [← basisFinrankEq]
    exact traceEq_29 ω k j
  · refine houseLeMul_2 _ _ (Real.exp_pos _).le fun a => ?_
    rw [traceEqRepr_2]
    have h := hω.hReprLeExpLog a k
    push_cast
    exact h
end Arithmetic.AllDegreesForm
end
end

section -- P.M99763
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 用归纳法证明基数的归属条件。 -/ private theorem sumMemCard_4 (hA : MvPolyExpCond_3) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, DegreeOfCoeffCond ℓ k (f j) B) : DegreeOfCoeffCond ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, (add_comm) ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
/-- 逐步推得维数的比较关系。 -/ private theorem finrankLeExp_5 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : IsPresentation s ℓ Λ) (hr : 0 < r) : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ expLog F ≤ Real.exp Λ ∧
      expLog F * Real.exp (logRootDiscr F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧ Real.exp r ≤ Real.exp Λ := by
  obtain ⟨hValueNonneg_25, hMulBound_27, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have hELeL : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hL
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have torsionPoints_2 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have hd2Impl : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd1Aux
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) := by positivity
  have hmainA : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) * Real.exp (logRootDiscr F) * expLog F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logAux_4, Real.exp_add, finrankExp, Real.exp_log hc, Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) := one_le_mul_of_one_le_of_one_le hd2Impl hELeL
  have hBallMembership : 1 ≤ Real.exp (logRootDiscr F) * expLog F := one_le_mul_of_one_le_of_one_le hELeL hS
  have hSLImpl : expLog F * Real.exp (logRootDiscr F) ≤ Real.exp Λ := by
    calc expLog F * Real.exp (logRootDiscr F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) * Real.exp r) * (expLog F * Real.exp (logRootDiscr F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA
  refine ⟨?_, ?_, hSLImpl, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (logRootDiscr F) * (Real.exp (logRootDiscr F) * expLog F)) * Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (logRootDiscr F) * (Real.exp (logRootDiscr F) * expLog F) := one_le_mul_of_one_le_of_one_le hELeL hBallMembership
          nlinarith
      _ = _ := by ring
      _ ≤ _ := hmainA
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) * (Real.exp (logRootDiscr F) * expLog F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA
/-- 利用外延性证明条件 ArithAllDegreesFormCond_62。 -/ theorem hdiffPos : ArithAllDegreesFormCond_62 := by
  intro hT hJA hA hN hV F _ _ r s ℓ Λ δ hP hδ hPowEqLeSelfPow_2 i
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  obtain ⟨ω', -, hsum, hmul, hHdiff_2, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨hPowEq_128, hESImpl, hSLImpl, hPosAux, hMulEqJ⟩ := finrankLeExp_5 hP i.pos
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ, DegreeOfCoeffCond ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.normLeHeight).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω mvPowerSeriesPderiv hKAux_4 using fun j => lift (ω j)
  choose laurentSeries hLz laurentSeriesLift using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) = ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [hKAux_4]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (laurentSeries k) = ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (laurentSeries j) := by
    intro k
    simp only [laurentSeriesLift]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (laurentSeries j) = δ := by
    simp only [hKAux_4, laurentSeriesLift]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, hJA F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω laurentSeries δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have hPowEq_16 : 8 ≤ E := by nlinarith
  have hE1 : 1 ≤ E := by linarith
  have hSubmodEq_3 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have hE2Aux : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have naturalAux_42 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hMulEqJ k
  have hstepA : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' → DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have hLogHeightEqBy_3 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.normLeHeight j).trans hSLImpl
  have houseAux_9 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) := mul_le_mul hPowEqLeSelfPow_2 (by linarith [hHdiff_2 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.normLeHeight i).trans hPosAux) (hLogHeightEqBy_3 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ expLog F * house (((s i * ω j : 𝓞 F)) : F) := hω.hReprLeExpLog _ k
      _ ≤ E * (E * E) := mul_le_mul hESImpl hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have hPowEqMono_13 : ∀ j, DegreeOfCoeffCond ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Aux]
      have := mul_le_mul hPowEq_128 (hLogHeightEqBy_3 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := hstepA 2 2 (by linarith)
      linarith) (mvPowerSeriesPderiv j)
  have frameAux_5 : ∀ j, DegreeOfCoeffCond ℓ 1 (laurentSeries j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Aux]
      have := mul_le_mul hPowEq_128 (houseAux_9 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := hstepA 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE1 (by norm_num)
      linarith) (hLz j)
  have hX : DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E := mono 1 1 _ _ _ le_rfl hPosAux ((hA r 1 1 ℓ 0 0).2.1 i)
  have hPowEq_308 : ∀ j, DegreeOfCoeffCond ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalAux_42 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.normLeHeight).2.1 _ _ hX (hPowEqMono_13 j))
  have hRangeEq_11 : ∀ j, DegreeOfCoeffCond ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hstepA _ 6 hSubmodEq_3) (sumMemCard_4 hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (hPowEqMono_13 k)))
  have hκ : ∀ j, DegreeOfCoeffCond ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (hRangeEq_11 j)
    have haddAux := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (hPowEq_308 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at haddAux
    refine mono 2 2 _ _ _ le_rfl ?_ haddAux
    have : 2 * E ^ 7 ≤ E ^ 8 := hstepA 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ hE1 (by norm_num)
    norm_num
    linarith
  have lAlgebraMap : ∀ j, DegreeOfCoeffCond ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * laurentSeries j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalAux_42 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.normLeHeight).2.1 _ _ (hκ j) (frameAux_5 j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (sumMemCard_4 hA Finset.univ _ fun j _ => lAlgebraMap j)
  rw [Finset.card_univ, Fintype.card_fin, show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (hstepA _ 14 hSubmodEq_3).trans (pow_le_pow_right₀ hE1 (by norm_num))
end Arithmetic.AllDegreesForm
end

section -- P.M70203
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F] in
/-- 求出 valueAux s (a - b) 的等价表达式。 -/ private lemma aevalEq_88 {r : ℕ} (s : Fin r → 𝓞 F) (a b : Finset (Fin r) → ℤ) :
    valueAux s (a - b) = valueAux s a - valueAux s b := by
  simp only [valueAux, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
/-- 化简后得到 phaseAux s ∅ J = ∏ i ∈ J, s i。 -/ private lemma phaseEqProd {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]
/-- 用线性估计证明 (2 : ℝ) ^ n ≤ Real.exp n。 -/ private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 根据条件分段定义 polynomialMvPoly_43。 -/ private def polynomialMvPoly_43 {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (c : Finset (Fin r) → ℤ) :
    Finset (Fin r') → ℤ := fun L => ∑ J, ∑ K ∈ J.powerset, if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0
omit [NumberField F] in
/-- 求出 valueAux s' (polynomialMvPoly_43 e v c) 的等价表达式。 -/ private lemma valueEq_22 {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (hs : ∀ i, s' (e i) = s i + v i) (c : Finset (Fin r) → ℤ) : valueAux s' (polynomialMvPoly_43 e v c) = valueAux s c := by
  have key : ∀ J : Finset (Fin r), ∏ i ∈ J, s i = ∑ K ∈ J.powerset, (∏ i ∈ K, s' (e i)) * ∏ i ∈ J \ K, ((-v i : ℤ) : 𝓞 F) := by
    intro J
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs]
    push_cast
    ring
  simp only [valueAux, phaseEqProd, polynomialMvPoly_43, key, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [apply_ite (Int.cast : ℤ → 𝓞 F), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.prod_map]
  push_cast
  ring
/-- 给出 |(polynomialMvPoly_43 e v c L : ℝ)| 的上界。 -/ private lemma expAbsNonneg {r r' : ℕ} (e : Fin r ↪ Fin r') (v : Fin r → ℤ)
    (c : Finset (Fin r) → ℤ) (ℓ M : ℝ) (hℓ : 0 ≤ ℓ) (hvAux : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ)
    (hc : ∀ J, |(c J : ℝ)| ≤ M) (L : Finset (Fin r')) :
    |(polynomialMvPoly_43 e v c L : ℝ)| ≤ 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc ∅)
  have htermA : ∀ J K, |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤ M * Real.exp (ℓ * r) := by
    intro J K
    split_ifs
    · push_cast
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul (hc J) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hM
      calc ∏ i ∈ J \ K, |-(v i : ℝ)| ≤ ∏ _i ∈ J \ K, Real.exp ℓ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_neg]; exact hvAux i
        _ = Real.exp ℓ ^ (J \ K).card := Finset.prod_const _
        _ ≤ Real.exp ℓ ^ r := by
            refine pow_le_pow_right₀ (Real.one_le_exp hℓ) ?_
            simpa using Finset.card_le_univ (J \ K)
        _ = Real.exp (ℓ * r) := by rw [← Real.exp_nat_mul, mul_comm]
    · simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hM (Real.exp_pos _).le
  have hinner : ∀ J : Finset (Fin r), ∑ K ∈ J.powerset,
      |((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| ≤
      2 ^ r * (M * Real.exp (ℓ * r)) := by
    intro J
    refine (Finset.sum_le_card_nsmul _ _ _ fun K _ => htermA J K).trans ?_
    rw [Finset.card_powerset, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (Real.exp_pos _).le)
    exact pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
  unfold polynomialMvPoly_43
  push_cast
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ J, |∑ K ∈ J.powerset, ((if K.map e = L then c J * ∏ i ∈ J \ K, (-v i) else 0 : ℤ) : ℝ)| := by
        push_cast
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Finset (Fin r), 2 ^ r * (M * Real.exp (ℓ * r)) := Finset.sum_le_sum fun J _ => (Finset.abs_sum_le_sum_abs _ _).trans (hinner J)
    _ = 2 ^ r * (2 ^ r * (M * Real.exp (ℓ * r))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
/-- 选取 c 使 valueAux s' c = x。 -/ private lemma valEqExp {r r' : ℕ} (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F) (e : Fin r ↪ Fin r')
    (v : Fin r → ℤ) (Λ ℓ : ℝ) (hEval6 : NumFieldLiftValueHouseData s Λ) (hs : ∀ i, s' (e i) = s i + v i)
    (hℓ : 1 ≤ ℓ) (hΛ : ℓ * r' ≤ Λ) (hvAux : ∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) (x : 𝓞 F) :
    ∃ c, valueAux s' c = x ∧ ∀ J, |(c J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := by
  obtain ⟨c, hcx, hc⟩ := hEval6.lift x
  refine ⟨polynomialMvPoly_43 e v c, by rw [valueEq_22 s s' e v hs, hcx], fun L => ?_⟩
  have hrrAux : (r : ℝ) ≤ r' := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hMulBound_27 : ℓ * r ≤ ℓ * r' := mul_le_mul_of_nonneg_left hrrAux (by linarith)
  have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
  refine (expAbsNonneg e v c ℓ _ (by linarith) hvAux hc L).trans ?_
  have h2 := powLeExp_4 r
  have hE : Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) ≤ Real.exp (4 * Λ) := by
    simp only [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ r * (2 ^ r * (Real.exp Λ * (1 + house (x : F)) * Real.exp (ℓ * r)))
      = 2 ^ r * (2 ^ r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by ring
    _ ≤ Real.exp r * (Real.exp r * (Real.exp Λ * Real.exp (ℓ * r))) * (1 + house (x : F)) := by
        gcongr
    _ ≤ Real.exp (4 * Λ) * (1 + house (x : F)) := mul_le_mul_of_nonneg_right hE hx
/-- 逐步推得条件 NumFieldExpCond_4。 -/ theorem hsHr : NumFieldExpCond_4 := by
  intro F _ _ r r' s s' e v Λ ℓ hEval6 hs hℓ hΛ hvAux hs'
  have hr' : (r' : ℝ) ≤ ℓ * r' := le_mul_of_one_le_left (Nat.cast_nonneg _) hℓ
  have hValueNonneg_23 : 0 ≤ Λ := by linarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have hlift := valEqExp s s' e v Λ ℓ hEval6 hs hℓ hΛ hvAux
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hcx, hc⟩ := hlift x
    refine ⟨c, hcx, fun J => (hc J).trans ?_⟩
    have hx : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hx
  · set n : Finset (Fin r') → ℤ := fun J => round (x J)
    have weierstrassCurve_31 : ∀ J, |x J - n J| ≤ 1 / 2 := fun J => abs_sub_round (x J)
    have hy : house ((valueAux s' n : 𝓞 F) : F) ≤ Real.exp (2 * Λ) := by
      rw [house, canonicalEmbedding.norm_le_iff]
      intro φ
      have hvalAux : φ ((valueAux s' n : 𝓞 F) : F) = ∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F) := by
        have h0 := hx φ
        simp only [phaseEqProd] at h0
        simp only [valueAux, phaseEqProd, map_sum, map_mul, map_intCast, map_prod, RingOfIntegers.coe_eq_algebraMap] at *
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero]
      rw [hvalAux]
      calc ‖∑ J, (((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖
          ≤ ∑ J : Finset (Fin r'), ‖(((n J : ℝ) - x J : ℝ) : ℂ) * ∏ i ∈ J, φ (s' i : F)‖ := norm_sum_le _ _
        _ ≤ ∑ _J : Finset (Fin r'), Real.exp (ℓ * r') := by
            refine Finset.sum_le_sum fun J _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            have h1 : |(n J : ℝ) - x J| ≤ 1 := by
              rw [abs_sub_comm]; linarith [weierstrassCurve_31 J]
            have h2 : ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ Real.exp (ℓ * r') := by
              calc ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ ∏ _i ∈ J, Real.exp ℓ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      fun i _ => (norm_embedding_le_house _ φ).trans (hs' i)
                _ = Real.exp ℓ ^ J.card := Finset.prod_const _
                _ ≤ Real.exp ℓ ^ r' := by
                    refine pow_le_pow_right₀ (Real.one_le_exp (by linarith)) ?_
                    simpa using Finset.card_le_univ J
                _ = Real.exp (ℓ * r') := by rw [← Real.exp_nat_mul, mul_comm]
            calc |(n J : ℝ) - x J| * ∏ i ∈ J, ‖φ (s' i : F)‖ ≤ 1 * Real.exp (ℓ * r') := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
              _ = Real.exp (ℓ * r') := one_mul _
        _ = 2 ^ r' * Real.exp (ℓ * r') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ Real.exp r' * Real.exp (ℓ * r') := mul_le_mul_of_nonneg_right (powLeExp_4 r') (Real.exp_pos _).le
        _ ≤ Real.exp (2 * Λ) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨c', hHcHlift, hc'⟩ := hlift (valueAux s' n)
    refine ⟨n - c', by rw [aevalEq_88, hHcHlift, sub_self], fun J => ?_⟩
    have hb := hc' J
    have hh : 1 + house ((valueAux s' n : 𝓞 F) : F) ≤ 1 + Real.exp (2 * Λ) := by linarith
    have h4 : Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) ≤ 2 * Real.exp (6 * Λ) := by
      rw [mul_add, mul_one, ← Real.exp_add, show 4 * Λ + 2 * Λ = 6 * Λ by ring]
      have : Real.exp (4 * Λ) ≤ Real.exp (6 * Λ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h6Aux : 1 ≤ Real.exp (6 * Λ) := Real.one_le_exp (by linarith)
    have h10Aux : 3 * Real.exp (6 * Λ) ≤ Real.exp (10 * Λ + 5) := by
      have : Real.exp (10 * Λ + 5) = Real.exp (6 * Λ) * Real.exp (4 * Λ + 5) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le |>.trans_eq' (mul_comm _ _)
      linarith [Real.add_one_le_exp (4 * Λ + 5)]
    have hmul : |(c' J : ℝ)| ≤ Real.exp (4 * Λ) * (1 + Real.exp (2 * Λ)) := hb.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    calc |x J - ((n - c') J : ℤ)| = |(x J - n J) + c' J| := by
          congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
      _ ≤ |x J - n J| + |(c' J : ℝ)| := abs_add_le _ _
      _ ≤ Real.exp (10 * Λ + 5) := by linarith [weierstrassCurve_31 J]
end Arithmetic.AllDegreesForm
end
end

section -- P.M84342
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 用反证法证明 R, (∀ i, f i ∈ I) 等条件。 -/ private theorem idealNotMem {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (hNeA : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) : ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have hspanA : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have indicatorAux_20 : t ∉ I := fun h ↦ ht (hIM h)
  have hMulEq_30 : π ∉ I := by
    intro h
    refine hNeA (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left indicatorAux_20
  have hGLeM : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (hGLeM i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := hspanA π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have hMulEqSum : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, hMulEqSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have hSumEq_7 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right hMulEq_30
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! hallAux
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (hallAux i)
    exact ht (by simpa using M.add_mem (hIM hSumEq_7) hs)
  have hgjAux : g j ∉ I := by
    intro hgIImpl
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ hgIImpl) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact hMulEq_30 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with hJA
  have hSubEq_4 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [hJA, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have ht2Aux : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := hspanA P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i), ∑ i, a i * c i * t, ?_, ?_⟩
    · have hidAux : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [hidAux]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (hSubEq_4 i)))
      exact (hI.mem_or_mem this).resolve_right hgjAux
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have hSubmodEq_24 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, hHsplit_3⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv ht2Aux
    have hrepr : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * hHsplit_3 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [hrepr]
    exact add_mem (Submodule.smul_mem_smul (hGLeM j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', hByEq_33, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N hSubmodEq_24 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' hByEq_33
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0
/-- 选取 π 使 a * x = c * π。 -/ private theorem mulEq_796 {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) : ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, hAsIdealNotMem⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply hAsIdealNotMem
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm
/-- 求出 valueAux s c 的等价表达式。 -/ private theorem valueEqAeval_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) : valueAux s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [valueAux, phaseAux, map_sum, map_prod]
/-- 逐步推得条件 ArithAllDegreesFormCond_22。 -/ theorem hsurjMvPoly : ArithAllDegreesFormCond_22 := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with hDerivativeEq_4
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (valueEqAeval_2 s c).symm.trans hc⟩
  have hrel : evalEqZero_4 s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have hIsMaxEqIdeal : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at hIsMaxEqIdeal
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 hIsMaxEqIdeal)
  have hNeA : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have hkerAux : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, hMBd⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq hMBd
  obtain ⟨π, hπ, a, ha, hloc⟩ := mulEq_796 hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine idealNotMem hM hle hNeA g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M10523
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module InfinitePlace
/-- 根据条件分段定义 embeddingAux_4。 -/ private def embeddingAux_4 {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : ℝ := if (j : ℕ) = 0 then (w.embedding x).re else (w.embedding x).im
/-- 求出 embeddingAux_4 w j (x - y) 的等价表达式。 -/ private lemma embeddingEq_4 {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x y : F) : embeddingAux_4 w j (x - y) = embeddingAux_4 w j x - embeddingAux_4 w j y := by
  unfold embeddingAux_4
  split_ifs <;> simp [map_sub]
/-- 分情况证明 |embeddingAux_4 w j x| ≤ w x。 -/ private lemma embeddingBound {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : |embeddingAux_4 w j x| ≤ w x := by
  rw [← norm_embedding_eq]
  unfold embeddingAux_4
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _
/-- 分情况证明 w x < 2 * r。 -/ private lemma mulStrictBound_8 {F : Type} [Field F]
    (w : InfinitePlace F) (x : F) (r : ℝ) (hr : 0 < r) (h : ∀ j, |embeddingAux_4 w j x| < r) : w x < 2 * r := by
  have hreImpl : |(w.embedding x).re| < r := by
    simpa [embeddingAux_4] using h ⟨0, mult_pos⟩
  have himAux : |(w.embedding x).im| < r := by
    by_cases hw : w.IsReal
    · rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, abs_zero]
      exact hr
    · have h1 : 1 < w.mult := by simp [mult, hw]
      simpa [embeddingAux_4] using h ⟨1, h1⟩
  rw [← norm_embedding_eq]
  linarith [Complex.norm_le_abs_re_add_abs_im (w.embedding x)]
/-- 给出 (Ideal.absNorm I : ℝ) 的上界。 -/ private lemma fractionalIdealLeInfinitePlace {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    {x : 𝓞 F} (hx : x ∈ I) (h0 : x ≠ 0) : (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hx
  have hNeA : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact h0
  have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hNeA) (Ideal.absNorm_dvd_absNorm_of_le hle)
  rw [Ideal.absNorm_span_singleton] at hle'
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
  calc (Ideal.absNorm I : ℝ) ≤ ((Algebra.norm ℤ x).natAbs : ℝ) := by exact_mod_cast hle'
    _ = _ := by rw [Nat.cast_natAbs]; push_cast; rfl
/-- 用线性估计证明 |a - b| < 1。 -/ private lemma subLtOne_3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith
/-- 用反证法证明条件 NumFieldIdealCond_7。 -/ theorem infinitePlaceMult_9 : NumFieldIdealCond_7 := by
  intro F _ _ I ρ hI hρ
  classical
  set S := {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} with hS
  set P := ∏ w, ρ w ^ w.mult with hPdef
  set N : ℝ := (Ideal.absNorm I : ℝ) with hXEq_2
  have hd : 0 < finrank ℚ F := finrank_pos
  -- 按条件 h0 是否成立分支。
  by_cases h0 : ∃ w, ρ w = 0
  · obtain ⟨finsuppStrictBd, hw0⟩ := h0
    have hsub : S ⊆ {0} := by
      intro s hs
      have h1 := hs.2 finsuppStrictBd
      rw [hw0] at h1
      by_contra hNeA
      have hne' : (s : F) ≠ 0 := by exact_mod_cast hNeA
      exact absurd (pos_iff.2 hne') (not_lt.2 h1)
    have h1 : S.ncard ≤ 1 := (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (Set.ncard_singleton 0).le
    calc (S.ncard : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := by
        have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ => pow_nonneg (hρ w) _
        exact one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg hP0 (Nat.cast_nonneg _)) _)))
  push Not at h0
  have hDominantModulusEqLtOfLeOfNe : ∀ w, 0 < ρ w := fun w => lt_of_le_of_ne (hρ w) (h0 w).symm
  have hP : 0 < P := Finset.prod_pos fun w _ => pow_pos (hDominantModulusEqLtOfLeOfNe w) _
  have hN : 0 < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
  set μ := (N / P) ^ ((finrank ℚ F : ℝ)⁻¹) with fractionalIdeal_5
  have hμ : 0 < μ := Real.rpow_pos_of_pos (div_pos hN hP) _
  have hFinrankEqRpowInvNatCastPow : μ ^ finrank ℚ F = N / P := Real.rpow_inv_natCast_pow (div_pos hN hP).le hd.ne'
  set t := μ / 2 with htdef
  have ht : 0 < t := by positivity
  set K := ⌊2 / t⌋₊ with hLog4
  let idx : 𝓞 F → (w : InfinitePlace F) → Fin w.mult → Fin (K + 1) := fun s w j =>
    ⟨min ⌊(embeddingAux_4 w j (s : F) + ρ w) / (t * ρ w)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hnn : ∀ s ∈ S, ∀ w j, 0 ≤ (embeddingAux_4 w j (s : F) + ρ w) / (t * ρ w) := by
    intro s hs w j
    have h1 := (embeddingBound w j (s : F)).trans (hs.2 w)
    have h2 := neg_abs_le (embeddingAux_4 w j (s : F))
    have := mul_pos ht (hDominantModulusEqLtOfLeOfNe w)
    apply div_nonneg _ this.le
    linarith
  have hidx : ∀ s ∈ S, ∀ w j, ⌊(embeddingAux_4 w j (s : F) + ρ w) / (t * ρ w)⌋₊ ≤ K := by
    intro s hs w j
    apply Nat.floor_le_floor
    have h1 := (le_abs_self _).trans ((embeddingBound w j (s : F)).trans (hs.2 w))
    have h2 := hDominantModulusEqLtOfLeOfNe w
    rw [div_le_div_iff₀ (mul_pos ht h2) ht]
    nlinarith
  have hinj : Set.InjOn idx S := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hNeA
    have hx : s₁ - s₂ ≠ 0 := sub_ne_zero.2 hNeA
    have hmem : s₁ - s₂ ∈ I := I.sub_mem hs₁.1 hs₂.1
    have aevalAux_80 : ∀ w, w ((s₁ - s₂ : 𝓞 F) : F) < μ * ρ w := by
      intro w
      have hr : 0 < t * ρ w := mul_pos ht (hDominantModulusEqLtOfLeOfNe w)
      have := mulStrictBound_8 w ((s₁ - s₂ : 𝓞 F) : F) (t * ρ w) hr (fun j => by
        have hj := congrArg Fin.val (congrFun (congrFun heq w) j)
        simp only [idx, min_eq_left (hidx s₁ hs₁ w j), min_eq_left (hidx s₂ hs₂ w j)] at hj
        have h1 := subLtOne_3 (hnn s₁ hs₁ w j) (hnn s₂ hs₂ w j) hj
        rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hr, div_lt_one hr] at h1
        push_cast
        rwa [embeddingEq_4])
      have h2 : 2 * (t * ρ w) = μ * ρ w := by rw [htdef]; ring
      linarith
    have hlt : ∏ w : InfinitePlace F, w ((s₁ - s₂ : 𝓞 F) : F) ^ w.mult < ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult := Finset.prod_lt_prod_of_nonempty₀
        (fun w _ => pow_pos (pos_iff.2 (by exact_mod_cast hx)) _)
        (fun w _ => pow_lt_pow_left₀ (aevalAux_80 w) (apply_nonneg _ _) mult_ne_zero)
        Finset.univ_nonempty
    have hInfinitePlaceEq_9 : ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult = N := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hFinrankEqRpowInvNatCastPow, ← hPdef]
      field_simp
    linarith [fractionalIdealLeInfinitePlace hmem hx]
  have hcard : S.ncard ≤ (K + 1) ^ finrank ℚ F := by
    calc S.ncard ≤ (Set.univ : Set ((w : InfinitePlace F) → Fin w.mult → Fin (K + 1))).ncard :=
          Set.ncard_le_ncard_of_injOn idx (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
      _ = (K + 1) ^ finrank ℚ F := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hK : (K : ℝ) ≤ 4 * (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) := by
    have h1 : (K : ℝ) ≤ 2 / t := Nat.floor_le (by positivity)
    have h2 : (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) = μ⁻¹ := by
      rw [← inv_div, Real.inv_rpow (div_pos hN hP).le]
    rw [h2]
    calc (K : ℝ) ≤ 2 / t := h1
      _ = 4 * μ⁻¹ := by rw [htdef]; field_simp; ring
  calc (S.ncard : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ finrank ℚ F := by exact_mod_cast hcard
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
/-- 由 infinitePlaceMult_9 推出 NumFieldIdealCond_7。 -/ theorem arithmeticAllDegreesForm_20 : NumFieldIdealCond_7 := infinitePlaceMult_9
end Arithmetic.AllDegreesForm
end
end

section -- P.M21249
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
section PairComm
variable (F : Type) [Field F] [NumberField F]
/-- 改写后证明 (1 : ℝ) ≤ |(discr F : ℝ)|。 -/ private lemma discrBound : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 证明 logRootDiscr F 非负。 -/ private lemma rootDiscrNonnegForTrace : 0 ≤ logRootDiscr F :=
  div_nonneg (Real.log_nonneg (discrBound F)) (Nat.cast_nonneg _)
/-- 求出 Real.exp (logAux_4 F) 的等价表达式。 -/ private lemma expEqFinrank :
    Real.exp (logAux_4 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscr F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold logAux_4 finrankExp
  rw [Real.exp_add, Real.exp_log (by positivity), show 2 * logRootDiscr F = logRootDiscr F + logRootDiscr F by ring, Real.exp_add]
  ring
/-- 用反证法证明 1 ≤ logAux_4 F。 -/ private lemma oneBound_57 : 1 ≤ logAux_4 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * logRootDiscr F) := Real.one_le_exp (by linarith [rootDiscrNonnegForTrace F])
  have h6Aux : (6 : ℝ) ≤ Real.exp (logAux_4 F) := by
    rw [expEqFinrank]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]
/-- 借助整数运算证明 2 ≤ indicator2 F。 -/ private lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega
/-- 化简后得到 house ((0 : 𝓞 F) : F) = 0。 -/ private lemma houseEqZero_2 : house ((0 : 𝓞 F) : F) = 0 := by
  simp [house]
end PairComm
section Bounds
/-- 给出 30 * (m + 1) ^ 3 * (r + g) 的上界。 -/ private lemma powBoundAux_1633 {m n r g : ℕ} (hm : m + 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    30 * (m + 1) ^ 3 * (r + g) ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (m + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have hpos : 1 ≤ 100 * n * g := by nlinarith
  calc 30 * (m + 1) ^ 3 * (r + g) ≤ 30 * n ^ 3 * (10 * g) := by gcongr; omega
    _ = 300 * (n ^ 3 * g) := by ring
    _ ≤ 1000000 * (n ^ 3 * g ^ 3) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h5)
    _ = (100 * n * g) ^ 3 := by ring
    _ ≤ (100 * n * g) ^ (n + 3) := Nat.pow_le_pow_right hpos (by omega)
/-- 以 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X 为上界。 -/ private lemma powBoundAux_1848 {m n : ℕ} {g X : ℝ} (hm : m + 1 ≤ n) (hX : 0 ≤ X) :
    200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * g ^ 2 * X) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 3).trans
      (pow_le_pow_right₀ hn' (by norm_num))
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hY
  have h3 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith
/-- 给出 ℓ * (r * (4 * n)) 的上界。 -/ private lemma mulLePow_144 {ℓ r : ℝ} {n : ℕ} {g X : ℝ} (hn : 1 ≤ n) (hX : 0 ≤ X)
    (h : ℓ * r ≤ 2 * 10 ^ 6 * g ^ 2 * X) : ℓ * (r * (4 * n)) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hY : 0 ≤ g ^ 2 * X := by positivity
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * n)
  have h3 := mul_le_mul_of_nonneg_right h1 hY
  have h4 : 0 ≤ (n : ℝ) ^ 6 * (g ^ 2 * X) := by positivity
  nlinarith
end Bounds
section Lifts
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得 DegreeOfCoeffCond ℓ k' P B'。 -/ private lemma arithmeticAllDegreesForm_43 {r k k' : ℕ} {ℓ B B' : ℝ} {P : MvPolynomial (Fin r) ℤ} (hk : k ≤ k')
    (hB : B ≤ B') (h : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k' P B' := ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩
/-- 分情况证明 DegreeHouseCond ℓ m η (house (x : F))。 -/ private lemma houseAux_6 {r m : ℕ} (ℓ : ℝ) (x : 𝓞 F) {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : DegreeCoeffCond m η (MvPolynomial.C x)) : DegreeHouseCond ℓ m η (house (x : F)) := by
  intro μ hμ
  rw [h μ hμ, MvPolynomial.coeff_C]
  split_ifs with h0
  · subst h0
    simp
  · rw [houseEqZero_2, zero_mul]
    exact house_nonneg _
/-- 逐步推得多元多项式的等式。 -/ private lemma surjectiveGtMvPoly (hN : NumFieldHouseCond) {r : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ}
    (hP : IsPresentation s ℓ Λ) : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => MvPolynomial.aeval s P) := by
  intro x
  obtain ⟨c, hc, -⟩ := hP.matrixCard.lift x
  obtain ⟨P, -, hPc⟩ := (hN F r 0 0 0 s ℓ (∑ J, |(c J : ℝ)| * Real.exp (ℓ * J.card)) 0
    hP.normLeHeight).2.2 c fun J =>
      Finset.single_le_sum (f := fun J => |(c J : ℝ)| * Real.exp (ℓ * J.card))
        (fun J _ => by positivity) (Finset.mem_univ J)
  exact ⟨P, hPc.trans hc⟩
end Lifts
/-- 逐步推得条件 ArithAllDegreesFormCond_20。 -/ theorem unfoldOneBound : ArithAllDegreesFormCond_20 := by
  unfold ArithAllDegreesFormCond_20 NumFieldIndicatorEq
  intro hSpaceHchart_2 valuationCond_92 argumentAux_31 hComputable_3 F _ _ n K hn
  have h0 : house (((0 : 𝓞 F) : 𝓞 F) : F) ≤ Real.exp (3 * logAux_4 F) := by
    rw [houseEqZero_2]
    exact (Real.exp_pos _).le
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, -, -, hoff, hP⟩ := hSpaceHchart_2 F K 0 h0
  have hg := indicatorEqBound F
  have hX : 0 ≤ logAux_4 F + Real.log ((K : ℝ) + 1) := by
    have := oneBound_57 F
    have : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
    linarith
  have hsurj := surjectiveGtMvPoly valuationCond_92 hP
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.normLeHeight _, ?_, fun j u hu => hoff _ u hu, fun m hm => Classical.choice ?_⟩⟩
  · calc r * (4 * n) ≤ 9 * indicator2 F * (4 * n) := Nat.mul_le_mul_right _ hr
      _ ≤ 40 * n * indicator2 F := by nlinarith
  · refine ⟨hP.size.1, ?_⟩
    unfold indicatorEqLog
    push_cast
    exact mulLePow_144 hn hX hP.size.2.1
  · have hm' : m + 1 ≤ n := hm
    refine hComputable_3 F r (m + 1) (4 * n) s ℓ _ _ (Nat.succ_pos m) (by omega) fun x hx => ?_
    obtain ⟨P, hPx⟩ := hx r s hsurj
    have hJA : DegreeCoeffCond (m + 1) (mvPolyAux_25 s P) (MvPolynomial.C x) := hPx
    obtain ⟨P', hFoldrCoeffEq, hValEqBy_10⟩ :=
      argumentAux_31 F r (m + 1) s ℓ _ (house (x : F)) hP (house_nonneg _) P (houseAux_6 ℓ x hJA)
    refine ⟨P', fun μ hμ => (hFoldrCoeffEq μ hμ).trans (hJA μ hμ), arithmeticAllDegreesForm_43 (by omega) ?_ hValEqBy_10⟩
    have hT : 30 * ((m + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) + indicator2 F) ≤ indicatorEq_3 F n := by
      unfold indicatorEq_3
      exact_mod_cast powBoundAux_1633 hm' hr hg
    have hH : 200 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * 10 ^ 6 * (indicator2 F : ℝ) ^ 2 * (logAux_4 F + Real.log ((K : ℝ) + 1))) ≤ indicatorEqLog F n K := by
      unfold indicatorEqLog
      exact powBoundAux_1848 hm' hX
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (house_nonneg _))
      (Real.exp_le_exp.mpr hH)
end Arithmetic.AllDegreesForm
end
end

section -- P.M06861
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 给出 |((Algebra.trace ℚ F β : ℚ) : ℝ)| 的上界。 -/ private lemma traceFinrank (β : F) :
    |((Algebra.trace ℚ F β : ℚ) : ℝ)| ≤ finrank ℚ F * house β := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := β)
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ β‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ β‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house β := Finset.sum_le_sum fun σ _ ↦ norm_embedding_le_house β σ.toRingHom
    _ = finrank ℚ F * house β := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
/-- 改写后证明代数迹的等式。 -/ private lemma xEqTrace {ι : Type} [Fintype ι] [DecidableEq ι] (b b' : ι → F)
    (hcard : Fintype.card ι = finrank ℚ F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (x : F) : x = ∑ i, (Algebra.trace ℚ F (b' i * x) : F) * b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun y ↦ Algebra.trace ℚ F (b' i * y)) hg
    simp only [Finset.mul_sum, map_sum, mul_zero, map_zero, mul_smul_comm, map_smul, hSpanGtWithLp,
      smul_eq_mul, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos)
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = b i := fun i ↦ by
    simp [B]
  have hcoord : ∀ k, Algebra.trace ℚ F (b' k * x) = B.repr x k := by
    intro k
    conv_lhs => rw [← B.sum_repr x]
    simp only [hB, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, hSpanGtWithLp, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord, hB, Rat.smul_def]
omit [NumberField F] in
/-- 求出 phaseAux (fun i ↦ φ (s i : F)) ∅ J 的等价表达式。 -/ private lemma emptyEq {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    phaseAux (fun i ↦ φ (s i : F)) ∅ J = φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [phaseAux, map_prod]
/-- 求出 φ ((valueAux s c : 𝓞 F) : F) 的等价表达式。 -/ private lemma valueEqEval_2 {r : ℕ} (φ : F →+* ℂ) (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    φ ((valueAux s c : 𝓞 F) : F) = ∑ J, (c J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
  simp [valueAux, map_sum, map_mul, map_intCast]
/-- 利用单调性证明条件 NumFieldValueCond。 -/ theorem hbFrame : NumFieldValueCond := by
  intro F _ _ r s ℓ Λ hP x
  obtain ⟨c, G, hG, ⟨hb, b', hSpanGtWithLp, hb'⟩, hw⟩ := hP.frame
  obtain ⟨hℓ, hMulBound_27, -⟩ := hP.size
  let q : Fin (finrank ℚ F) → ℚ := fun i ↦ Algebra.trace ℚ F (b' i * (x : F))
  let X : Finset (Fin r) → ℝ := fun J ↦ ∑ i, (q i : ℝ) * (c i J : ℝ)
  have hx : (x : F) = ∑ i, (q i : F) * ((valueAux s (c i) : 𝓞 F) : F) := xEqTrace (fun i ↦ ((valueAux s (c i) : 𝓞 F) : F)) b' (Fintype.card_fin _) hSpanGtWithLp x
  obtain ⟨c0, hc0, -⟩ := hP.matrixCard.lift x
  have hrel : ∀ φ : F →+* ℂ, ∑ J, (((X J - c0 J : ℝ)) : ℂ) * phaseAux (fun i ↦ φ (s i : F)) ∅ J
      = 0 := by
    intro φ
    have h0 : φ (x : F) = ∑ J, (c0 J : ℂ) * φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
      rw [← hc0, valueEqEval_2]
    have h1 : φ (x : F) = ∑ J, (∑ i, (q i : ℂ) * (c i J : ℂ)) * φ ((phaseAux s ∅ J : 𝓞 F) : F) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_mul, map_ratCast, valueEqEval_2, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [emptyEq, X, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_ratCast, Complex.ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
    rw [← h0, ← h1, sub_self]
  obtain ⟨c1, hc1, valuationAlgebraMap_5⟩ := hP.matrixCard.opTgt (fun J ↦ X J - c0 J) hrel
  refine ⟨c0 + c1, ?_, ?_⟩
  · have : valueAux s (c0 + c1) = valueAux s c0 + valueAux s c1 := by
      simp only [valueAux, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [this, hc0, hc1, add_zero]
  have hq : ∀ i, |(q i : ℝ)| * (2 * G) ≤ 8 * finrank ℚ F * house (x : F) := by
    intro i
    have h1 : |(q i : ℝ)| ≤ finrank ℚ F * (house (b' i) * house (x : F)) := (traceFinrank _).trans
        (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hxh := house_nonneg (x : F)
    calc |(q i : ℝ)| * (2 * G) ≤ (finrank ℚ F * (house (b' i) * house (x : F))) * (2 * G) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * finrank ℚ F * house (x : F) * (house (b' i) * G) := by ring
      _ ≤ 2 * finrank ℚ F * house (x : F) * 4 := mul_le_mul_of_nonneg_left (hb' i) (by positivity)
      _ = 8 * finrank ℚ F * house (x : F) := by ring
  have hX : ∀ J : Finset (Fin r),
      |X J| * Real.exp (ℓ * J.card) ≤ 8 * finrank ℚ F ^ 2 * house (x : F) := by
    intro J
    have he := (Real.exp_pos (ℓ * J.card)).le
    calc |X J| * Real.exp (ℓ * J.card)
        ≤ (∑ i, |(q i : ℝ)| * |(c i J : ℝ)|) * Real.exp (ℓ * J.card) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ = ∑ i, |(q i : ℝ)| * (|(c i J : ℝ)| * Real.exp (ℓ * J.card)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, |(q i : ℝ)| * (2 * G) := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i J) (abs_nonneg _)
      _ ≤ ∑ _i : Fin (finrank ℚ F), 8 * finrank ℚ F * house (x : F) := Finset.sum_le_sum fun i _ ↦ hq i
      _ = 8 * finrank ℚ F ^ 2 * house (x : F) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  intro J
  have hJA : (J.card : ℝ) ≤ r := by
    exact_mod_cast (Finset.card_le_univ J).trans (Fintype.card_fin r).le
  have hexpAux : Real.exp Λ * Real.exp (ℓ * J.card) ≤ Real.exp (2 * Λ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hJA hℓ])
  have hdiff : |(((c0 + c1) J : ℤ) : ℝ) - X J| ≤ Real.exp Λ := by
    have := valuationAlgebraMap_5 J
    rw [← abs_neg]
    convert this using 2
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have he := (Real.exp_pos (ℓ * J.card)).le
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |(((c0 + c1) J : ℤ) : ℝ)| * Real.exp (ℓ * J.card)
      ≤ (|X J| + Real.exp Λ) * Real.exp (ℓ * J.card) := by
        gcongr
        calc |(((c0 + c1) J : ℤ) : ℝ)| = |X J + ((((c0 + c1) J : ℤ) : ℝ) - X J)| := by ring_nf
          _ ≤ |X J| + |(((c0 + c1) J : ℤ) : ℝ) - X J| := abs_add_le _ _
          _ ≤ |X J| + Real.exp Λ := by gcongr
    _ = |X J| * Real.exp (ℓ * J.card) + Real.exp Λ * Real.exp (ℓ * J.card) := by ring
    _ ≤ 8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ) := add_le_add (hX J) hexpAux
end Arithmetic.AllDegreesForm
end
end

section -- P.M34405
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped NNReal ENNReal
variable {F : Type} [Field F] [NumberField F]
/-- 证明 finrankExp F 为正。 -/ private lemma valuePos_124 : 0 < finrankExp F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp
  exact mul_pos (mul_pos two_pos (pow_pos hd 2)) (Real.exp_pos _)
/-- 改写后证明 house x ≤ R。 -/ private lemma houseLeR_2 {x : F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w x ≤ R) : house x ≤ R := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hR).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)
/-- 逐步推得 {x : 𝓞 F | house (x : F) ≤ R}.Finite。 -/ private lemma houseBound_30 (R : ℝ) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  refine ((Embeddings.finite_of_norm_le F ℂ R).preimage
    (RingOfIntegers.coe_injective.injOn)).subset fun x hx => ?_
  exact ⟨RingOfIntegers.isIntegral_coe x, fun φ => (norm_embedding_le_house _ φ).trans hx⟩
omit [NumberField F] in
/-- 给出 normAtPlace w y 的上界。 -/ private lemma normAtPlaceBound_2 (w : InfinitePlace F) (x y : mixedSpace F) :
    normAtPlace w y ≤ normAtPlace w x + normAtPlace w (x - y) := by
  rcases isReal_or_isComplex w with hw | hw
  · simp only [normAtPlace_apply_of_isReal hw, Prod.fst_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.1 ⟨w, hw⟩) (x.1 ⟨w, hw⟩ - y.1 ⟨w, hw⟩)
  · simp only [normAtPlace_apply_of_isComplex hw, Prod.snd_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.2 ⟨w, hw⟩) (x.2 ⟨w, hw⟩ - y.2 ⟨w, hw⟩)
omit [NumberField F] in
/-- 改写后证明 normAtPlace w x < ρ。 -/ private lemma normAtPlaceStrictBound {ρ : ℝ≥0} {x : mixedSpace F}
    (hx : x ∈ convexBodyLT F fun _ => ρ) (w : InfinitePlace F) : normAtPlace w x < ρ := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    simpa using Set.mem_univ_pi.1 hx.1 ⟨w, hw⟩
  · rw [normAtPlace_apply_of_isComplex hw]
    simpa using Set.mem_univ_pi.1 hx.2 ⟨w, hw⟩
omit [NumberField F] in
/-- 改写后证明 x ∈ convexBodyLT F fun _ => ρ。 -/ private lemma convexBodyLTGt {ρ : ℝ≥0} {x : mixedSpace F}
    (h : ∀ w : InfinitePlace F, normAtPlace w x < ρ) : x ∈ convexBodyLT F fun _ => ρ := by
  refine ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.2]
    exact h w.1
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.2]
    exact h w.1
open scoped Classical in
/-- 求出 volume (convexBodyLT F fun _ => ρ) 的等价表达式。 -/ private lemma volumeEqConvexBodyLTFactor_2 (ρ : ℝ≥0) :
    volume (convexBodyLT F fun _ => ρ) = convexBodyLTFactor F * (ρ : ℝ≥0∞) ^ finrank ℚ F := by
  rw [convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow]
/-- 给出 (R - finrankExp F) ^ finrank ℚ F 的上界。 -/ private lemma finrankLeHouse {R : ℝ} (hR : 2 * finrankExp F ≤ R) :
    (R - finrankExp F) ^ finrank ℚ F ≤ ({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℝ) * (2 * finrankExp F) ^ finrank ℚ F := by
  classical
  have hμ : 0 < finrankExp F := valuePos_124
  have hfin := houseBound_30 (F := F) R
  set T := hfin.toFinset
  set a : ℝ≥0 := ⟨R - finrankExp F, by linarith⟩
  set b : ℝ≥0 := ⟨2 * finrankExp F, by linarith⟩
  have hcover : (convexBodyLT F fun _ => a) ⊆ ⋃ u ∈ T, (· + -mixedEmbedding F (u : F)) ⁻¹' convexBodyLT F fun _ => b := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
      (by simp) x
    obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
    simp only [mul_one] at hxu
    refine Set.mem_biUnion (x := v) ?_ ?_
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change house (v : F) ≤ R
      refine houseLeR_2 (by linarith) fun w => ?_
      have h1 := normAtPlaceBound_2 w x (mixedEmbedding F (algebraMap (𝓞 F) F v))
      have h2 : normAtPlace w x < R - finrankExp F := normAtPlaceStrictBound hx w
      rw [normAtPlace_apply] at h1
      have h3 := hxu w
      rw [RingOfIntegers.coe_eq_algebraMap]
      linarith
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine convexBodyLTGt fun w => ?_
      change normAtPlace w _ < 2 * finrankExp F
      rw [← RingOfIntegers.coe_eq_algebraMap] at hxu
      linarith [hxu w]
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_biUnion_finset_le T _)
  simp only [measure_preimage_add_right, volumeEqConvexBodyLTFactor_2, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [mul_left_comm] at hvol
  have hnn : convexBodyLTFactor F * a ^ finrank ℚ F ≤ convexBodyLTFactor F * ((T.card : ℝ≥0) * b ^ finrank ℚ F) := by
    exact_mod_cast hvol
  have hc0 : 0 < convexBodyLTFactor F := pos_iff_ne_zero.2 (convexBodyLTFactor_ne_zero (K := F))
  have hle' := le_of_mul_le_mul_left hnn hc0
  have ha : (a : ℝ) = R - finrankExp F := rfl
  have hb : (b : ℝ) = 2 * finrankExp F := rfl
  rw [Set.ncard_eq_toFinset_card _ hfin, ← ha, ← hb]
  exact_mod_cast hle'
/-- 分情况证明条件 NumFieldFinrankExpCond。 -/ theorem valuePosKey : NumFieldFinrankExpCond := by
  intro F _ _ R hR
  have hμ : 0 < finrankExp F := valuePos_124
  by_cases h2 : 2 * finrankExp F ≤ R
  · have key := finrankLeHouse h2
    calc (R / (4 * finrankExp F)) ^ finrank ℚ F
        ≤ ((R - finrankExp F) / (2 * finrankExp F)) ^ finrank ℚ F := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (R - finrankExp F) ^ finrank ℚ F / (2 * finrankExp F) ^ finrank ℚ F := div_pow _ _ _
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          exact key
  · have h0 : (0 : 𝓞 F) ∈ {x : 𝓞 F | house (x : F) ≤ R} := by
      simpa [house] using hR
    have hn : 0 < {x : 𝓞 F | house (x : F) ≤ R}.ncard := Set.ncard_pos (houseBound_30 R) |>.2 ⟨0, h0⟩
    calc (R / (4 * finrankExp F)) ^ finrank ℚ F ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ _ := by exact_mod_cast hn
/-- 由 valuePosKey 推出 NumFieldFinrankExpCond。 -/ theorem arithmeticAllDegreesForm_25 : NumFieldFinrankExpCond := valuePosKey
end Arithmetic.AllDegreesForm
end
end

section -- P.M00156
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 化简后得到 house (-x) = house x。 -/ private theorem houseEq_3 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]
/-- 改写后证明 house (x - z) ≤ house x + house z。 -/ private theorem houseBound_4 (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← houseEq_3 z]
  exact house_add_le x (-z)
/-- 化简后得到 TraceHouseCond (id : 𝓞 F → 𝓞 F) (0 : F)。 -/ private theorem arithmeticAllDegreesFormMap : TraceHouseCond (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩
/-- 改写后证明 TraceHouseCond (id : 𝓞 F → 𝓞 F) (x + z)。 -/ private theorem addMulMapAddMap {x z : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
/-- 改写后证明 TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - z)。 -/ private theorem subMulMapSubMap {x z : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 改写后证明关于积的断言。 -/ private theorem arithmeticAllDegreesFormMap_2 {x : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    TraceHouseCond (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring
/-- 用积定义 idealAux_31。 -/ private def idealAux_31 (y : F) : Ideal (𝓞 F) :=
  { carrier := {t | TraceHouseCond (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  , add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      push_cast
      rw [add_mul]
      exact addMulMapAddMap ha hb
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      push_cast
      rw [zero_mul]
      exact arithmeticAllDegreesFormMap
    smul_mem' := by
      intro c t ht
      simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
      push_cast
      rw [mul_assoc]
      exact arithmeticAllDegreesFormMap_2 ht c }
/-- 用反证法证明条件 ArithAllDegreesFormCond_75。 -/ theorem houseAux : ArithAllDegreesFormCond_75 := by
  intro hlowAux F _ _ g R ε hR hε hValueNonneg_84
  -- 按条件 hex 是否成立分支。
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ specCommRingCat_9, TraceHouseCond (id : 𝓞 F → 𝓞 F) specCommRingCat_9 ∧ house ((s₀ : F) * g - specCommRingCat_9) ≤ ε
  · obtain ⟨s₀, hs₀, hHouse_17, specCommRingCat_9, hValueNonneg_4, hHouse_26⟩ := hex
    have hHouse_5 : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨specCommRingCat_9 / s₀, idealAux_31 (specCommRingCat_9 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ idealAux_31 (specCommRingCat_9 / (s₀ : F)) := by
        change TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (specCommRingCat_9 / s₀))
        rwa [mul_div_cancel₀ _ hHouse_5]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s hSMemR ⟨η, hη, hAddLeOne⟩
      have hkeyAux : (s : F) * specCommRingCat_9 = (s₀ : F) * η := by
        by_contra hNeA
        have hd : TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * specCommRingCat_9 - (s₀ : F) * η) :=
          subMulMapSubMap (arithmeticAllDegreesFormMap_2 hValueNonneg_4 s) (arithmeticAllDegreesFormMap_2 hη s₀)
        have hrw : (s : F) * specCommRingCat_9 - (s₀ : F) * η = (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - specCommRingCat_9) := by ring
        have finsuppSingle_53 : house ((s : F) * specCommRingCat_9 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) + house ((s : F) * ((s₀ : F) * g - specCommRingCat_9)) := houseBound_4 _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) + house (s : F) * house ((s₀ : F) * g - specCommRingCat_9) :=
                (add_le_add) (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε := (add_le_add) (mul_le_mul hHouse_17 hAddLeOne (house_nonneg _) hR)
                  (mul_le_mul hSMemR hHouse_26 (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have hbig := hlowAux F _ hd (sub_ne_zero.mpr hNeA)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (specCommRingCat_9 / s₀) = η := by
        rw [mul_div_assoc', hkeyAux, mul_div_cancel_left₀ _ hHouse_5]
      refine ⟨?_, ?_⟩
      · change TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * (specCommRingCat_9 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact hAddLeOne
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact arithmeticAllDegreesFormMap
    · rintro s hSMemR ⟨η, hη, hAddLeOne⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, hSMemR, η, hη, hAddLeOne⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]
end Arithmetic.AllDegreesForm
end
end

section -- P.M16530
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得 {s : 𝓞 F | house (s : F) ≤ B}.Finite。 -/ private theorem houseBound_26 (B : ℝ) : {s : 𝓞 F | house (s : F) ≤ B}.Finite := by
  refine ((NumberField.Embeddings.finite_of_norm_le F ℂ B).preimage
    (fun _ _ _ _ h => RingOfIntegers.coe_injective h)).subset fun s hs => ?_
  exact ⟨s.isIntegral_coe, fun φ => (norm_embedding_le_house _ φ).trans hs⟩
/-- 逐步推得 house (x - y) ≤ house x + house y。 -/ private theorem numberFieldBound (x y : F) : house (x - y) ≤ house x + house y := by
  rw [sub_eq_add_neg]
  refine (house_add_le _ _).trans (le_of_eq ?_)
  simp only [house, map_neg, norm_neg]
/-- 改写后证明 TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y)。 -/ private theorem subMulMapTraceHouse {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 分情况证明条件 NumFieldHouseCond_4。 -/ theorem houseKey : NumFieldHouseCond_4 := by
  intro F _ _ ι b T g R ε hT
  classical
  set L := {s : 𝓞 F | house (s : F) ≤ R ∧ HouseFinrankCond b ((s : F) * g) ε} with hL
  set M := {s : 𝓞 F | house (s : F) ≤ 2 * R ∧ ∃ η, TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε} with hM
  have key : ∀ s : 𝓞 F, ∃ p : F × F, s ∈ L → TraceHouseCond b p.1 ∧ house ((s : F) * g - p.1) ≤ ε ∧ p.2 ∈ T ∧ TraceHouseCond (id : 𝓞 F → 𝓞 F) (p.1 - p.2) := by
    intro s
    by_cases hs : s ∈ L
    · obtain ⟨l, hl, hle⟩ := hs.2
      obtain ⟨t, ht, hlt⟩ := hT l hl
      exact ⟨(l, t), fun _ => ⟨hl, hle, ht, hlt⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hs⟩
  choose P hP using key
  let rep : F → 𝓞 F := fun t => Classical.epsilon fun s => s ∈ L ∧ (P s).2 = t
  have hrep : ∀ s ∈ L, rep (P s).2 ∈ L ∧ (P (rep (P s).2)).2 = (P s).2 := fun s hs =>
    Classical.epsilon_spec (p := fun s' => s' ∈ L ∧ (P s').2 = (P s).2) ⟨s, hs, rfl⟩
  have hmaps : ∀ s ∈ L, ((P s).2, s - rep (P s).2) ∈ (T : Set F) ×ˢ M := by
    intro s hs
    obtain ⟨h0, h0t⟩ := hrep s hs
    obtain ⟨hl, hle, ht, hlt⟩ := hP s hs
    obtain ⟨hAlgNeZero, hle0, ht0Aux, hlt0⟩ := hP _ h0
    refine ⟨ht, ?_, (P s).1 - (P (rep (P s).2)).1, ?_, ?_⟩
    · have h1 := hs.1
      have h2 := h0.1
      push_cast
      exact (numberFieldBound _ _).trans (by linarith)
    · convert subMulMapTraceHouse hlt hlt0 using 1
      rw [h0t]
      ring
    · have e : ((s - rep (P s).2 : 𝓞 F) : F) * g - ((P s).1 - (P (rep (P s).2)).1) = ((s : F) * g - (P s).1) - ((rep (P s).2 : F) * g - (P (rep (P s).2)).1) := by
        push_cast
        ring
      rw [e]
      exact (numberFieldBound _ _).trans (by linarith)
  have hinj : Set.InjOn (fun s => ((P s).2, s - rep (P s).2)) L := by
    intro s _ s' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact sub_left_injective h2
  have hfin : ((T : Set F) ×ˢ M).Finite := T.finite_toSet.prod ((houseBound_26 (2 * R)).subset fun s hs => hs.1)
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin
  rw [Set.ncard_prod, Set.ncard_coe_finset] at hle
  exact_mod_cast hle
end Arithmetic.AllDegreesForm
end
end

section -- P.M18878
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
section Linear
variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]
/-- 求出 (f * g).coeff (Finsupp.single j 1) 的等价表达式。 -/ private theorem coeffEq_187 (f g : MvPolynomial σ R) (j : σ) :
    (f * g).coeff (Finsupp.single j 1) = f.coeff 0 * g.coeff (Finsupp.single j 1) + f.coeff (Finsupp.single j 1) * g.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp
/-- 选取 j 使 μ = Finsupp.single j 1。 -/ private theorem tEqFinsupp {μ : σ →₀ ℕ} (h : μ.degree = 1) :
    ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · subst h0
    simp at h
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  have e : μ = Finsupp.single j 1 + (μ - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h2 : (μ - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [e, h2, add_zero]
end Linear
section Gradient
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 化简后得到 (mvPolyAux_25 s P).coeff 0 = aeval s P。 -/ private theorem coeffEqAeval_4 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_25 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s := MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P
/-- 给出 evalLeUniv 的逐点定义。 -/ private def evalLeUniv (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F :=
  fun j => (mvPolyAux_25 s P).coeff (Finsupp.single j 1)
/-- 逐点验证 evalLeUniv s 0 = 0。 -/ private theorem valueEqZero_373 (s : Fin r → 𝓞 F) : evalLeUniv s 0 = 0 := by
  funext j
  simp [evalLeUniv, mvPolyAux_25]
/-- 求出 evalLeUniv s (P + Q) 的等价表达式。 -/ private theorem addEq_285 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P + Q) = evalLeUniv s P + evalLeUniv s Q := by
  funext j
  simp [evalLeUniv, mvPolyAux_25]
/-- 求出 evalLeUniv s (P - Q) 的等价表达式。 -/ private theorem subEq_100 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P - Q) = evalLeUniv s P - evalLeUniv s Q := by
  funext j
  simp [evalLeUniv, mvPolyAux_25]
/-- 求出 evalLeUniv s (P * Q) 的等价表达式。 -/ private theorem mulEqAeval_5 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    evalLeUniv s (P * Q) = aeval s P • evalLeUniv s Q + aeval s Q • evalLeUniv s P := by
  funext j
  have hP := coeffEqAeval_4 s P
  have hQ := coeffEqAeval_4 s Q
  simp only [mvPolyAux_25] at hP hQ
  simp only [evalLeUniv, mvPolyAux_25, map_mul, coeffEq_187, hP, hQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
/-- 逐点验证 evalLeUniv s (X i) = Pi.single i 1。 -/ private theorem singleEq_67 (s : Fin r → 𝓞 F) (i : Fin r) : evalLeUniv s (X i) = Pi.single i 1 := by
  funext j
  simp [evalLeUniv, mvPolyAux_25, coeff_X', coeff_C, Pi.single_apply, Finsupp.single_left_inj, eq_comm]
/-- 用子模定义 submodAux_587。 -/ private def submodAux_587 (s : Fin r → 𝓞 F) : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) (evalLeUniv s '' (evalEqZero_4 s : Set (MvPolynomial (Fin r) ℤ)))
/-- 改写后证明左端表达式等于 Submodule.Quotient.mk (evalLeUniv s Q)。 -/
private theorem submodEq_222 (s : Fin r → 𝓞 F) {P Q : MvPolynomial (Fin r) ℤ} (h : aeval s P = aeval s Q) :
    (Submodule.Quotient.mk (evalLeUniv s P) : (Fin r → 𝓞 F) ⧸ submodAux_587 s) = Submodule.Quotient.mk (evalLeUniv s Q) := by
  rw [Submodule.Quotient.eq, ← subEq_100]
  refine Submodule.subset_span ⟨P - Q, ?_, rfl⟩
  change P - Q ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp [h]
/-- 给出 derivationSubmod_5 的逐点定义。 -/ private def derivationSubmod_5 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) : Derivation ℤ (𝓞 F) ((Fin r → 𝓞 F) ⧸ submodAux_587 s) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => Submodule.Quotient.mk (evalLeUniv s (Function.surjInv hs a))
      map_zero' := by
        rw [submodEq_222 s ((Function.surjInv_eq hs 0).trans (map_zero (aeval s)).symm), valueEqZero_373]
        rfl
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← addEq_285]
        refine submodEq_222 s ?_
        rw [map_add]
        exact (Function.surjInv_eq hs _).trans
          (congrArg₂ (· + ·) (Function.surjInv_eq hs a) (Function.surjInv_eq hs b)).symm })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      have ha : aeval s (Function.surjInv hs a) = a := Function.surjInv_eq hs a
      have hb : aeval s (Function.surjInv hs b) = b := Function.surjInv_eq hs b
      rw [submodEq_222 s (Q := Function.surjInv hs a * Function.surjInv hs b)
        (by rw [map_mul, ha, hb]; exact Function.surjInv_eq hs _), mulEqAeval_5, ha, hb]
/-- 求出 derivationSubmod_5 s hs (s i) 的等价表达式。 -/ private theorem derivationSubmodEqSubmod (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (i : Fin r) :
    derivationSubmod_5 s hs (s i) = Submodule.Quotient.mk (Pi.single i 1) := by
  rw [← singleEq_67]
  exact submodEq_222 s ((Function.surjInv_eq hs (s i)).trans (aeval_X s i).symm)
/-- 选取 P 使 evalLeUniv s P = v。 -/ private theorem vEq_82 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) {v : Fin r → 𝓞 F}
    (hvAux : v ∈ submodAux_587 s) : ∃ P ∈ evalEqZero_4 s, evalLeUniv s P = v := by
  induction hvAux using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, valueEqZero_373 s⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, Ideal.add_mem _ hP hQ, addEq_285 s P Q⟩
  | smul c x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ'⟩ := hs c
    have hQ : aeval s Q = c := hQ'
    refine ⟨Q * P, Ideal.mul_mem_left _ _ hP, ?_⟩
    have hP0 : aeval s P = 0 := RingHom.mem_ker.1 hP
    rw [mulEqAeval_5, hQ, hP0, zero_smul, add_zero]
/-- 借助整数运算证明关于多元多项式的断言。 -/ private theorem mvPolyMvPoly_5 (s : Fin r → 𝓞 F) {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s)
    (δ : 𝓞 F) (i : Fin r) (h : evalLeUniv s P = δ • Pi.single i 1) : DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
  intro μ hμ
  rcases Nat.lt_or_ge μ.degree 1 with h0 | h1
  · obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
    rw [coeffEqAeval_4, RingHom.mem_ker.1 hP]
    simp
  · obtain ⟨j, rfl⟩ := tEqFinsupp (show μ.degree = 1 by omega)
    have hj := congrFun h j
    simp only [evalLeUniv, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, coeff_C_mul, coeff_X']
    simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]
end Gradient
/-- 改写后证明条件 ArithAllDegreesFormCond_83。 -/ theorem mvPolyMvPoly_3 : ArithAllDegreesFormCond_83 := by
  intro hK hJA F _ _ m δ x hδ r s hs
  have mat954 : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
    intro i
    have hkill : Submodule.Quotient.mk (δ • Pi.single i 1) = (0 : (Fin r → 𝓞 F) ⧸ submodAux_587 s) := by
      rw [Submodule.Quotient.mk_smul, ← derivationSubmodEqSubmod s hs i,
        ← Derivation.liftKaehlerDifferential_comp_D, ← LinearMap.map_smul, hK F δ (s i) hδ, map_zero]
    obtain ⟨P, hP, hg⟩ := vEq_82 s hs ((Submodule.Quotient.mk_eq_zero _).1 hkill)
    exact ⟨P, mvPolyMvPoly_5 s hP δ i hg⟩
  obtain ⟨P, hP⟩ := hJA F r m s δ hs mat954 (C x)
  refine ⟨P, fun μ hμ => ?_⟩
  have h := hP μ hμ
  rw [← map_mul] at h
  exact h
end Arithmetic.AllDegreesForm
end
end

section -- P.M98331
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain
namespace NumFieldHeightOneSpectrum_11
/-- 借助整数运算证明子模的归属条件。 -/ theorem kaehlerDifferentialMemSubmod_5 {R : Type} [CommRing R] (I : Ideal R) :
    ∀ (e : ℕ) (z : R), z ∈ I ^ e → KaehlerDifferential.D ℤ R z ∈ (I ^ (e - 1)) • (⊤ : Submodule R (Ω[R⁄ℤ]))
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | e + 2, z, hz => by
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (by omega) ha) trivial
      · have h := kaehlerDifferentialMemSubmod_5 I (e + 1) a ha
        rw [show e + 2 - 1 = e + 1 by omega, pow_succ, mul_comm, ← smul_eq_mul, Submodule.smul_assoc]
        exact Submodule.smul_mem_smul hb h
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
/-- 用归纳法证明 δ • ω = 0。 -/ theorem valueEqZero_1338 (hK : NumFieldDifferentIdealCond_3) {F : Type} [Field F] [NumberField F] {δ : 𝓞 F}
    (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (ω : Ω[𝓞 F⁄ℤ]) : δ • ω = 0 := by
  have hω : ω ∈ Submodule.span (𝓞 F) (Set.range (KaehlerDifferential.D ℤ (𝓞 F))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩; exact hK F δ x hδ
  · simp
  · intro a b _ _ ha hb; rw [smul_add, ha, hb, add_zero]
  · intro a b _ hb; rw [smul_comm, hb, smul_zero]
end NumFieldHeightOneSpectrum_11
/-- 用反证法证明条件 ArithAllDegreesFormCond_79。 -/ theorem kaehlerDifferentialIdeal : ArithAllDegreesFormCond_79 := by
  intro hK F _ _ x hx
  set ω := KaehlerDifferential.D ℤ (𝓞 F) x
  let A : Ideal (𝓞 F) := (Submodule.span (𝓞 F) {ω}).annihilator
  have hA : ∀ a, a ∈ A ↔ a • ω = 0 := fun a => Submodule.mem_annihilator_span_singleton ω a
  have hD : differentIdeal ℤ (𝓞 F) ≤ A := fun δ hδ => (hA δ).2 (NumFieldHeightOneSpectrum_11.valueEqZero_1338 hK hδ ω)
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  have hAtop : A ≠ ⊤ := by
    intro h
    apply hNeA
    simpa using (hA 1).1 (h ▸ Submodule.mem_top)
  obtain ⟨M, hM, phiAux_4⟩ := Ideal.exists_le_maximal A hAtop
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hRatFuncEq_2 : differentIdeal ℤ (𝓞 F) ≠ 0 := hD0
  have hM0Aux : M ≠ ⊥ := fun h => hD0 (le_bot_iff.1 (h ▸ hD.trans phiAux_4))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, hM0Aux⟩
  have hv0Aux : v.asIdeal ≠ 0 := by simpa using v.ne_bot
  have hL0Aux : idealAux_15 F ≠ 0 := mul_ne_zero hRatFuncEq_2 fun h => hD0 (by rw [eq_bot_iff, ← Submodule.zero_eq_bot, ← h]; exact Ideal.le_radical)
  obtain ⟨e, c, hc, hLc⟩ := WfDvdMonoid.max_power_factor hL0Aux v.irreducible
  have he1 : v.asIdeal ^ e ∣ idealAux_15 F := ⟨c, hLc⟩
  have he2Impl : ¬ v.asIdeal ^ (e + 1) ∣ idealAux_15 F := by
    rintro ⟨d, hd⟩
    apply hc
    rw [hLc, pow_succ, mul_assoc] at hd
    exact ⟨d, mul_left_cancel₀ (pow_ne_zero _ hv0Aux) hd⟩
  obtain ⟨y, N, hN, -, hxy⟩ := hx v e he1 he2Impl
  have hω : ω ∈ (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])) := by
    have h1 := NumFieldHeightOneSpectrum_11.kaehlerDifferentialMemSubmod_5 v.asIdeal e _ hxy
    have h2 : KaehlerDifferential.D ℤ (𝓞 F) (y ^ N) ∈ (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])) := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (𝓞 F), smul_smul]
      exact Submodule.smul_mem_smul ((v.asIdeal ^ (e - 1)).mul_mem_right _ hN) trivial
    have h3 : ω = KaehlerDifferential.D ℤ (𝓞 F) (x - y ^ N) + KaehlerDifferential.D ℤ (𝓞 F) (y ^ N) := by
      rw [← map_add, sub_add_cancel]
    rw [h3]
    exact Submodule.add_mem _ h1 h2
  have hDv : ¬ v.asIdeal ^ (e - 1 + 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro h
    rcases Nat.eq_zero_or_pos e with rfl | he
    · apply he2Impl
      unfold idealAux_15
      exact h.trans (dvd_mul_right _ _)
    · rw [Nat.sub_add_cancel he] at h
      apply he2Impl
      have hle : differentIdeal ℤ (𝓞 F) ≤ v.asIdeal := (Ideal.dvd_iff_le.1 h).trans (Ideal.pow_le_self he.ne')
      have hradAux : (differentIdeal ℤ (𝓞 F)).radical ≤ v.asIdeal := v.isPrime.radical_le_iff.2 hle
      unfold idealAux_15
      rw [pow_succ]
      exact mul_dvd_mul h (Ideal.dvd_iff_le.2 hradAux)
  obtain ⟨a, J, hJA, comap11⟩ := WfDvdMonoid.max_power_factor hRatFuncEq_2 v.irreducible
  have ha : a ≤ e - 1 := by
    by_contra h
    apply hDv
    rw [comap11]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨t, htJ, htv⟩ : ∃ t ∈ J, t ∉ v.asIdeal := by
    by_contra h
    push_neg at h
    exact hJA (Ideal.dvd_iff_le.2 fun t ht => h t ht)
  have hkill : ∀ m ∈ (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])), t • m = 0 := by
    intro m hm
    refine Submodule.smul_induction_on (p := fun m => t • m = 0) hm ?_ ?_
    · intro r hr n _
      rw [smul_smul]
      apply NumFieldHeightOneSpectrum_11.valueEqZero_1338 hK
      rw [comap11, mul_comm t r]
      exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right ha hr) htJ
    · intro m₁ m₂ h1 h2
      rw [smul_add, h1, h2, add_zero]
  exact htv (phiAux_4 ((hA t).2 (hkill ω hω)))
end Arithmetic.AllDegreesForm
end
end

section -- P.M03622
namespace Arithmetic.AllDegreesForm
open Matrix Submodule
open scoped InnerProductSpace
/-- 求出 ⟪y, WithLp.toLp 2 g⟫_ℝ 的等价表达式。 -/ private lemma withLpEqSum {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]
/-- 利用外延性证明像集的归属条件。 -/ private lemma withLpMemSpan {N n : ℕ} (b : Fin n → Fin N → ℤ) (k : Fin N → ℤ)
    (hk : k ∈ span ℤ (Set.range b)) : WithLp.toLp 2 (fun j => (k j : ℝ)) ∈ span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hk
  have h : WithLp.toLp 2 (fun j => (((∑ i, c i • b i) j : ℤ) : ℝ)) = ∑ i, c i • WithLp.toLp 2 (fun j => (b i j : ℝ)) := by
    ext j
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _
/-- 逐步推得 y = 0。 -/ private lemma yEqZero_15 (hD : MatrixMulVecCond_2) (hR : MatrixCond_28)
    {d N n : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) (b : Fin n → Fin N → ℤ)
    (hbMAux : ∀ i, M.mulVec (b i) = 0)
    (hKMemSpan : ∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ span ℤ (Set.range b))
    (finiteIndexAux_16 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → x ∈ span ℝ (Set.range fun i j => (b i j : ℝ)))
    (ε : ℝ)
    (H : ∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0)
    (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ span ℝ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))))
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ)))) y)
    (finsuppSingle_53 : ‖y‖ < ε) : y = 0 := by
  have hint : ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m := by
    intro k hk
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (withLpMemSpan b k (hKMemSpan k hk))
    exact ⟨m, by rw [← hm, withLpEqSum]⟩
  obtain ⟨ξ, hξ⟩ := hD d N M (fun j => y j) hint
  have hb : ∀ i, ∑ j, ((ξ j : ℝ) - y j) * (b i j : ℝ) = 0 := by
    intro i
    have h := hξ (b i) (hbMAux i)
    simp only [sub_mul, Finset.sum_sub_distrib, h]
    push_cast
    ring
  have hYEq_2 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, ((ξ j : ℝ) - y j) * x j = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (finiteIndexAux_16 x hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (t i * ·) (hb i)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c, hc⟩ := hR d N M _ hYEq_2
  have hValueNeZero_17 := H ξ c fun j => by
    rw [← hc j, sub_sub_cancel]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j)).trans finsuppSingle_53.le
  have hyb : ∀ i, ⟪y, WithLp.toLp 2 (fun j => (b i j : ℝ))⟫_ℝ = 0 := by
    intro i
    rw [withLpEqSum, hξ (b i) (hbMAux i)]
    have h := hValueNeZero_17 (b i) (hbMAux i)
    simp only [dotProduct] at h
    exact_mod_cast h
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have hyyAux : ⟪y, y⟫_ℝ = 0 := by
    nth_rewrite 2 [← hs]
    simp [inner_sum, inner_smul_right, hyb]
  exact inner_self_eq_zero.1 hyyAux
/-- 用反证法证明条件 MatrixCondCond_10。 -/ theorem euclideanSpaceWithLp : MatrixCondCond_10 := by
  intro hB hD hR d N M ε hε H x hx
  obtain ⟨n, b, hli, hbMAux, hKMemSpan, finiteIndexAux_16⟩ := hB d N M
  set cardFactorial_2 : Fin n → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))
    with hEMembership
  have hLinearIndependentEq_7 : LinearIndependent ℝ cardFactorial_2 := hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have hρ : ∀ y ∈ span ℝ (Set.range cardFactorial_2), y ≠ 0 → ArithAllDegreesFormCond_5 (span ℤ (Set.range cardFactorial_2)) y → 1 ≤ (1 / ε) * ‖y‖ := by
    intro y hy hy0 hSpanGtWithLp
    rw [one_div, inv_mul_eq_div, one_le_div hε]
    by_contra hlt
    exact hy0 (yEqZero_15 hD hR M b hbMAux hKMemSpan finiteIndexAux_16 ε H y hy hSpanGtWithLp (not_le.1 hlt))
  have hmem : WithLp.toLp 2 x ∈ span ℝ (Set.range cardFactorial_2) := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℝ).1 (finiteIndexAux_16 x hx)
    refine (mem_span_range_iff_exists_fun ℝ).2 ⟨t, ?_⟩
    rw [← ht]
    ext j
    simp [hEMembership, Finset.sum_apply]
  obtain ⟨u, hu, hxu⟩ := spanLeMul cardFactorial_2 hLinearIndependentEq_7 (1 / ε) hρ _ hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu
  have hnN : n ≤ N := by simpa using hLinearIndependentEq_7.fintype_card_le_finrank
  refine ⟨∑ i, c i • b i, ?_, fun j => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, hbMAux i, smul_zero]
  · have hj : x j - (((∑ i, c i • b i) j : ℤ) : ℝ) = (WithLp.toLp 2 x - u) j := by
      rw [← hc]
      simp [hEMembership, Finset.sum_apply]
    have hsq : √(n : ℝ) ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.pow_le_pow_left hnN 2 |>.trans' (Nat.le_self_pow two_ne_zero n)
    have hWithLp : (n : ℝ) ≤ N := by exact_mod_cast hnN
    rw [hj]
    calc |(WithLp.toLp 2 x - u) j| = ‖(WithLp.toLp 2 x - u) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp 2 x - u‖ := PiLp.norm_apply_le _ j
      _ ≤ n * √n * (1 / ε) / 2 := hxu
      _ ≤ N * N * (1 / ε) / 2 := by gcongr
      _ ≤ (N : ℝ) ^ 2 / ε := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / ε := by positivity
        rw [show (N : ℝ) * N * (1 / ε) / 2 = (N : ℝ) ^ 2 / ε / 2 by ring]
        linarith
end Arithmetic.AllDegreesForm
end

section -- P.M49929
namespace Arithmetic.AllDegreesForm
open Matrix
/-- 分情况证明条件 MatrixMulVecCond_2。 -/ theorem singleHk : MatrixMulVecCond_2 := by
  classical
  intro d N M y hy
  obtain ⟨r, w, ρ, -, hasCompactSupportAux_7, hSumEq_91, -⟩ := sumEq_89 M
  let e : Fin N → Fin N → ℤ := fun j => ρ (Pi.single j 1)
  have hint : ∀ j, ∃ m : ℤ, ∑ i, y i * (e j i : ℝ) = m := fun j => hy _ (hasCompactSupportAux_7 _)
  choose m hm using hint
  refine ⟨m, fun k hk => ?_⟩
  have hk' : k = ∑ j, k j • e j := by
    have h : ρ k = ∑ j, k j • e j := by
      conv_lhs => rw [← Finset.univ_sum_single k]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Pi.single j (k j) = k j • (Pi.single j 1 : Fin N → ℤ) by
        ext i; by_cases h : i = j <;> simp [h], map_zsmul]
    exact (hSumEq_91 k hk).symm.trans h
  have hki : ∀ i, (k i : ℝ) = ∑ j, (k j : ℝ) * (e j i : ℝ) := by
    intro i
    have h := congrFun hk' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact_mod_cast h
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ i, y i * (k i : ℝ) = ∑ i, y i * ∑ j, (k j : ℝ) * (e j i : ℝ) := Finset.sum_congr rfl fun i _ => by rw [← hki i]
    _ = ∑ j, (k j : ℝ) * ∑ i, y i * (e j i : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, ((m j * k j : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hm j]
        push_cast
        ring
end Arithmetic.AllDegreesForm
end
