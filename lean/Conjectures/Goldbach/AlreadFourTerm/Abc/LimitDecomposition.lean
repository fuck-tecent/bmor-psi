import Conjectures.Goldbach.AlreadFourTerm.Abc.ArithmeticConstants
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M17388 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
lemma normLeHouse_7 {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ φ
lemma houseLeX {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this
lemma houseBound_2 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact normLeHouse_7 _ x
lemma mixedEmbeddingLeNNReal (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _
lemma intermediateFieldEqHouse (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have integerAux_17 : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) :=
    lt_of_le_of_lt (mixedEmbeddingLeNNReal F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := houseLeX (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [integerAux_17] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)
lemma genEq_12 {F : Type} [Field F] [NumberField F] (θ : F) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    ∃ pb : PowerBasis ℚ F, pb.gen = θ := by
  refine ⟨(IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) θ)).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv), ?_⟩
  simp
lemma discrEq_2 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (hint : IsIntegral ℤ pb.gen) :
    ∃ n : ℤ, (n : ℚ) = Algebra.discr ℚ pb.basis := by
  have : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ (fun i => by rw [PowerBasis.coe_basis]; exact hint.pow _)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨n, by simpa using hn⟩
lemma dimBound_5 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) (n : ℤ)
    (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (H : ℝ) (hH : 1 ≤ H) (hh : house pb.gen ≤ H) :
    |(n : ℝ)| ≤ (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  rw [← hn] at h
  rw [map_intCast] at h
  have hn' : ‖(n : ℂ)‖ = |(n : ℝ)| := by simp
  have hb : ∀ i j : Fin pb.dim, ‖(e j) pb.gen - (e i) pb.gen‖ ≤ 2 * H := by
    intro i j
    have h1 : ‖(e j) pb.gen‖ ≤ H := (normLeHouse_7 (e j).toRingHom pb.gen).trans hh
    have h2 : ‖(e i) pb.gen‖ ≤ H := (normLeHouse_7 (e i).toRingHom pb.gen).trans hh
    calc _ ≤ ‖(e j) pb.gen‖ + ‖(e i) pb.gen‖ := norm_sub_le _ _
      _ ≤ 2 * H := by linarith
  have hC : (1 : ℝ) ≤ (2 * H) ^ 2 := one_le_pow₀ (by linarith)
  have key : ∀ (s : Finset (Fin pb.dim)) (f : Fin pb.dim → ℝ) (C : ℝ), (∀ j ∈ s, 0 ≤ f j) →
      (∀ j ∈ s, f j ≤ C) → ∏ j ∈ s, f j ≤ C ^ s.card := by
    intro s f C h0 h1
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ h0 h1
  rw [← hn', h, norm_prod]
  calc _ ≤ (((2 * H) ^ 2) ^ pb.dim) ^ (Finset.univ : Finset (Fin pb.dim)).card := by
        refine key _ _ _ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod]
        refine (key _ _ ((2 * H) ^ 2) (fun _ _ => norm_nonneg _) fun j _ => ?_).trans ?_
        · rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb i j) 2
        · exact pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans (by simp))
    _ = (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
        rw [Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
lemma houseBound_19 {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι) (f : ι → F) :
    house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
lemma houseLeMax {F : Type} [Field F] [NumberField F] (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  calc house ((m : F) * y ^ k) ≤ house (m : F) * house (y ^ k) := house_mul_le _ _
    _ ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
        rw [house_intCast, Int.cast_abs]
        exact mul_le_mul_of_nonneg_left ((house_pow y k).le.trans
          (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)) (abs_nonneg _)
lemma idealLeMax {F : Type} [Field F] [NumberField F] (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ c : ℤ) : ℚ)) = Algebra.norm ℚ (c : F) := by
    exact Algebra.coe_norm_int c
  have h2 := InfinitePlace.prod_eq_abs_norm (c : F)
  have h3 : |((Algebra.norm ℤ c : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (c : F) ^ w.mult := by
    rw [h2, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (by positivity) ((houseBound_2 w _).trans (le_max_right _ _)) _
lemma mulEqHouse {F : Type} [Field F] [NumberField F] (θ : 𝓞 F) (pb : PowerBasis ℚ F)
    (hpb : pb.gen = θ) (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ)
    (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hIsIntegralEqPoly_2 : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (R := ℤ) (B := pb) (hpb ▸ hIsIntegralEqPoly_2)
    x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hmem
  have hmonAux : (minpoly ℤ (θ : F)).Monic := minpoly.monic hIsIntegralEqPoly_2
  set q := Polynomial.modByMonic p (minpoly ℤ (θ : F)) with hq
  have hq1Aux : Polynomial.aeval (θ : F) q = Polynomial.aeval (θ : F) p :=
    Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _)
  have hdegAux : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p hmonAux (minpoly.ne_one ℤ _)).trans_le ?_
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hIsIntegralEqPoly_2
    have h2 : (minpoly ℚ (θ : F)).natDegree = (minpoly ℤ (θ : F)).natDegree := by
      rw [h1, hmonAux.natDegree_map]
    rw [← h2]
    exact minpoly.natDegree_le _
  have hq2Aux : ((Polynomial.aeval θ q : 𝓞 F) : F) = (((n : 𝓞 F) * x : 𝓞 F) : F) := by
    have h4 : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    rw [h4, hq1Aux, hp, Algebra.smul_def, ← hn, map_intCast]
    push_cast
    rfl
  have hq3 : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    exact RingOfIntegers.ext hq2Aux
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq3, Polynomial.aeval_eq_sum_range' hdegAux, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    have hdivAux : q.coeff i % ν + ν * (q.coeff i / ν) = q.coeff i := by
      linarith [Int.mul_ediv_add_emod (q.coeff i) ν]
    conv_lhs => rw [← hdivAux]
    push_cast
    ring
  · have hs : (((∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i : 𝓞 F)) : F) =
        ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : F) * (θ : F) ^ i := by
      push_cast
      rfl
    rw [hs]
    refine (houseBound_19 _ _).trans ?_
    have hCoeffEqZero : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F := by
          refine Finset.sum_le_sum fun i hi => (houseLeMax _ _ _).trans ?_
          have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
          have h1 : q.coeff i % ν < ν := Int.emod_lt_of_pos _ hν
          have h5 : |((q.coeff i % ν : ℤ) : ℝ)| ≤ ν := by
            rw [abs_of_nonneg (by exact_mod_cast h0)]
            exact_mod_cast h1.le
          exact mul_le_mul h5 (pow_le_pow_right₀ hCoeffEqZero (Finset.mem_range.1 hi).le)
            (pow_nonneg (zero_le_one.trans hCoeffEqZero) _) (by exact_mod_cast hν.le)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem norm2 : NumFieldLogCond_8 := by
  intro F _ _ a c hc
  obtain ⟨θ, hθ, logHeightAux_14⟩ := intermediateFieldEqHouse F
  obtain ⟨pb, hpb⟩ := genEq_12 (θ : F) hθ
  obtain ⟨n, hn⟩ := discrEq_2 pb (hpb ▸ θ.isIntegral_coe)
  have hdim : pb.dim = finrank ℚ F := pb.finrank.symm
  obtain ⟨MvPolyIsHomogCond, hMaxHouse⟩ : ∃ H : ℝ, H = max 1 (house (θ : F)) := ⟨_, rfl⟩
  have hLeMaxLeftEq_32 : (1 : ℝ) ≤ MvPolyIsHomogCond := hMaxHouse ▸ le_max_left _ _
  have hnle := dimBound_5 pb n hn MvPolyIsHomogCond hLeMaxLeftEq_32 (hpb ▸ hMaxHouse ▸ le_max_right _ _)
  rw [hdim] at hnle
  have hn0Aux : n ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [← hn, h0, Int.cast_zero]
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h
    apply hc
    have : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at this
    exact this
  have inlInr : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have real32 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hc
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, hMulMemAdjoin, hs⟩ := mulEqHouse θ pb hpb n hn s₀ (Ideal.absNorm (Ideal.span {c}) : ℤ)
    (by exact_mod_cast Nat.pos_of_ne_zero real32)
  rw [← hMaxHouse] at hs
  push_cast at hMulMemAdjoin hs
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs h
  have hLogEqLogNonneg_3 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  have hL : logDiscr F = 1 + Real.log |(discr F : ℝ)| := rfl
  have hL1Aux : 1 ≤ logDiscr F := by rw [hL]; linarith
  have hsq1 : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD1
  have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h2Aux_3 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ (by norm_num)
  have hFinrankEqBy_28 : MvPolyIsHomogCond ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [hMaxHouse, pow_add]
    apply max_le
    · nlinarith
    · nlinarith
  have hLog3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogEqBy_318 : Real.log MvPolyIsHomogCond ≤ (finrank ℚ F + 3) * logDiscr F := by
    have e1 : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
        ((finrank ℚ F : ℝ) + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
      push_cast
      ring
    have e2 := Real.log_le_log (by linarith) hFinrankEqBy_28
    rw [e1] at e2
    have e3A := mul_le_mul_of_nonneg_left hLog3 (by positivity : (0 : ℝ) ≤ (finrank ℚ F : ℝ) + 2)
    have e4 := mul_nonneg hd0Aux hLogEqLogNonneg_3
    rw [hL]
    nlinarith
  have heB : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold arithmeticAbelianHeights_7
    push_cast
    ring
  refine ⟨s, (n : 𝓞 F) * t₀ + g * w * a, n * (Ideal.absNorm (Ideal.span {a, c}) : ℤ), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero hn0Aux (by exact_mod_cast inlInr)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * hMulMemAdjoin + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn0Aux)
    have hNpos : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero inlInr
    push_cast
    rw [abs_mul, Real.log_mul hnpos.ne' (by positivity), Nat.abs_cast, heB]
    have hLogLeAdd_2 : Real.log |(n : ℝ)| ≤
        (2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ))) * (Real.log 2 + Real.log MvPolyIsHomogCond) := by
      have := Real.log_le_log hnpos hnle
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at this
      push_cast at this
      exact this
    have hA : (0 : ℝ) ≤ 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) := by positivity
    have f1 := mul_le_mul_of_nonneg_left (add_le_add hLog3 hLogEqBy_318) hA
    have f2 := mul_le_mul_of_nonneg_left hL1Aux hA
    have aevalEqEvalEval : 2 * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ)) * ((finrank ℚ F : ℝ) + 4) ≤
        100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hd0Aux hd0Aux) hd0Aux, mul_nonneg hd0Aux hd0Aux]
    have f3A := mul_le_mul_of_nonneg_right aevalEqEvalEval (by linarith : (0 : ℝ) ≤ logDiscr F)
    nlinarith
  · have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have onePoint_30 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2   real32
    have hFinrankEqOneLePow_2 : 1 ≤ MvPolyIsHomogCond ^ finrank ℚ F := one_le_pow₀ hLeMaxLeftEq_32
    have hX1 : 1 ≤ (finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * MvPolyIsHomogCond ^ finrank ℚ F) := by
      have := one_le_mul_of_one_le_of_one_le    onePoint_30 hFinrankEqOneLePow_2
      exact one_le_mul_of_one_le_of_one_le hd1Aux this
    have hMulEqCastLe := idealLeMax                     c
    have hLogBound_73 : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤
        finrank ℚ F * Real.log (max 1 (house    (c : F))) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by linarith) hMulEqCastLe
    have hLogEqBy := Real.log_le_sub_one_of_pos  (by linarith : (0 : ℝ) < finrank ℚ F)
    have g1 := mul_le_mul_of_nonneg_left hLogEqBy_318 hd0Aux
    have g2 := mul_le_mul_of_nonneg_left hL1Aux hd0Aux
    have aevalEqEvalEval : (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) + 4) ≤ 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hd0Aux hd0Aux) hd0Aux, mul_nonneg hd0Aux hd0Aux]
    have contMap := mul_le_mul_of_nonneg_right aevalEqEvalEval (by linarith : (0 : ℝ) ≤ logDiscr F)
    unfold varLocalHeight
    rw [heB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((finrank ℚ F : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * MvPolyIsHomogCond ^ finrank ℚ F)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log (finrank ℚ F : ℝ) + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) +
            finrank ℚ F * Real.log MvPolyIsHomogCond := by
          rw [Real.log_mul (by positivity) (by  positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_pow]
          ring
      _ ≤ _ := by nlinarith
end Arithmetic.F
end
end
/- P.M14514 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module IsDedekindDomain Height
variable {F : Type} [Field F] [NumberField F]
theorem oneLtVal_2 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)
theorem injectiveFinitePlace :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) := by
  intro a b h
  have := congrArg FinitePlace.maximalIdeal h
  rwa [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at this
theorem heightOneSpectrumDistinct_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v hvAux
  simp only [Set.mem_ofPred_eq] at hvAux
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne hvAux with h | h
  · exact Or.inr (oneLtVal_2 hx h)
  · exact Or.inl h
theorem idealLeFinitePlace {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (hvAux : v.valuation F x < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v x⁻¹ := by
  have hNeA : v.valuation F x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx)
  have hgt : 1 < v.valuation F x⁻¹ := oneLtVal_2 hx hvAux
  have hu : 1 < WithZero.unzero hNeA := by
    rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
    simpa using hgt
  have hn : (1 : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero hNeA) := by
    have := Multiplicative.toAdd_lt.mpr hu
    simp only [toAdd_one] at this
    omega
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hNeA]
  push_cast
  rw [WithZero.toAdd_unzero_eq_log hNeA] at hn
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN hn
theorem heightOneSpectrumLeLogHeight_2 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ logHeight₁ y := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
    (heightOneSpectrumDistinct_3 hy).subset (fun v hvAux => ne_of_lt hvAux)
  have hz0Aux : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hf1 : ∀ w : FinitePlace F, 1 ≤ max (w y⁻¹) 1 := fun w => le_max_right _ _
  have hfin : (Function.mulSupport fun w : FinitePlace F => max (w y⁻¹) 1).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hz0Aux).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    simp [h]
  have hinj : Set.InjOn (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F)
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1} := injectiveFinitePlace.injOn
  have hprodA : (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) =
      ∏ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, max (w y⁻¹) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inr hw
  calc ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        finsum_mem_eq_finite_toFinset_sum _ hS
    _ ≤ ∑ v ∈ hS.toFinset, Real.log (max (FinitePlace.mk v y⁻¹) 1) := by
        apply Finset.sum_le_sum
        intro v hvAux
        have hvSImpl : v.valuation F y < 1 := hS.mem_toFinset.mp hvAux
        have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact Real.log_le_log hN ((idealLeFinitePlace hy v hvSImpl).trans (le_max_left _ _))
    _ = ∑ w ∈ hS.toFinset.image FinitePlace.mk, Real.log (max (w y⁻¹) 1) := by
        rw [Finset.sum_image]
        intro a ha b hb h
        exact hinj (hS.mem_toFinset.mp ha) (hS.mem_toFinset.mp hb) h
    _ ≤ ∑ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, Real.log (max (w y⁻¹) 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun w _ _ => Real.log_nonneg (hf1 w))
    _ = Real.log (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) := by
        rw [hprodA, Real.log_prod]
        intro w _
        exact (lt_of_lt_of_le zero_lt_one (hf1 w)).ne'
    _ ≤ logHeight₁ y := by
        rw [← logHeight₁_inv y]
        show _ ≤ Real.log (mulHeight₁ y⁻¹)
        rw [NumberField.mulHeight₁_eq]
        have hA : 1 ≤ ∏ v : InfinitePlace F, max (v y⁻¹) 1 ^ v.mult :=
          Finset.prod_induction _ (fun a => 1 ≤ a) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl (fun v _ => one_le_pow₀ (le_max_right _ _))
        have hB : 0 < ∏ᶠ w : FinitePlace F, max (w y⁻¹) 1 := by
          rw [hprodA]
          exact Finset.prod_pos (fun w _ => lt_of_lt_of_le zero_lt_one (hf1 w))
        exact Real.log_le_log hB (le_mul_of_one_le_left hB.le hA)
theorem valuationLtOne_193 {X : F} (hAddNeZero_5 : 1 + X ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F (windowTent X) ≠ 1 ∨ v.valuation F (windowTent X - 1) ≠ 1) :
    (v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1) ∨ v.valuation F (2 * (1 + X)) < 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨hX, hX1⟩, hZModEqLinearCombination⟩ := hc
  have hEquivEqBy : v.valuation F 2 ≤ 1 := by
    have := (v.valuation F).map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have hValEq_57 : v.valuation F (1 + X) ≤ 1 := by
    have := (v.valuation F).map_add 1 X
    rwa [map_one, hX, max_self] at this
  rw [map_mul] at hZModEqLinearCombination
  have h2 : v.valuation F 2 = 1 := le_antisymm hEquivEqBy (hZModEqLinearCombination.trans (mul_le_of_le_one_right' hValEq_57))
  have hAddNeZero_4 : v.valuation F (1 + X) = 1 := by
    refine le_antisymm hValEq_57 ?_
    rw [h2, one_mul] at hZModEqLinearCombination
    exact hZModEqLinearCombination
  have e1 : windowTent X = 2 * 2 * X / (1 + X) ^ 2 := by unfold windowTent; norm_num
  have e2 : windowTent X - 1 = -((X - 1) ^ 2) / (1 + X) ^ 2 := by unfold windowTent; field_simp; ring
  rcases h with h | h
  · apply h
    rw [e1, map_div₀, map_mul, map_mul, map_pow, h2, hX, hAddNeZero_4]
    simp
  · apply h
    rw [e2, map_div₀, Valuation.map_neg, map_pow, map_pow, hX1, hAddNeZero_4]
    simp
theorem finrankCastPos_7 : NumFieldAbcStatementCond_3 := by
  intro F _ _ X hClBallMem hX1 hXDistinct_2
  classical
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hAddNeZero_4 : 1 + X ≠ 0 := fun h => hXDistinct_2 (by linear_combination h)
  have hSubNeSubNeZero_6 : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hu0 : (2 : F) * (1 + X) ≠ 0 := mul_ne_zero two_ne_zero hAddNeZero_4
  have hfX : {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1}.Finite :=
    ((heightOneSpectrumDistinct_3 hClBallMem).union (heightOneSpectrumDistinct_3 hSubNeSubNeZero_6)).subset
      (fun v hvAux => hvAux)
  have hAlgEqEval2 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1}.Finite :=
    (heightOneSpectrumDistinct_3 hu0).subset (fun v hvAux => ne_of_lt hvAux)
  have hsub : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (windowTent X) ≠ 1 ∨ v.valuation F (windowTent X - 1) ≠ 1} ⊆
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1} ∪
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1} :=
    fun v hvAux => valuationLtOne_193 hAddNeZero_4 v hvAux
  have hUnionEq_2 := (hfX.union hAlgEqEval2).subset hsub
  have hT := heightOneSpectrumLeLogHeight_2 hu0
  have domDeg : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hh1Impl : logHeight₁ (1 + X) ≤ finrank ℚ F * Real.log 2 + logHeight₁ X := by
    have := logHeight₁_add_le (1 : F) X
    rw [logHeight₁_one, domDeg] at this
    linarith
  have hh2Impl : logHeight₁ (2 : F) ≤ finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, domDeg] at this
    rw [e]
    linarith
  have hAevalNeRightNeZeroOfMul_2 := logHeight₁_mul_le (2 : F) (1 + X)
  have diffExp : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hdl : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F := mul_le_of_le_one_right hd.le diffExp.le
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have key : ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (windowTent X) ≠ 1 ∨ v.valuation F (windowTent X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) +
      ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hUnionEq_2, finsum_mem_eq_finite_toFinset_sum _ hfX,
      finsum_mem_eq_finite_toFinset_sum _ hAlgEqEval2]
    have hu := Finset.sum_union_inter (s₁ := hfX.toFinset) (s₂ := hAlgEqEval2.toFinset)
      (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal : ℝ))
    have h0 : 0 ≤ ∑ v ∈ hfX.toFinset ∩ hAlgEqEval2.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.sum_nonneg (fun v _ => hg v)
    have hle : ∑ v ∈ hUnionEq_2.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ hfX.toFinset ∪ hAlgEqEval2.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hg v)
      intro v hvAux
      rw [Set.Finite.mem_toFinset] at hvAux
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hsub hvAux
    linarith
  unfold AbcStatement.logarithmicRadical AbcStatement.ht
  change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (windowTent X) ≠ 1 ∨ v.valuation F (windowTent X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F + logHeight₁ X / finrank ℚ F + 2
  rw [← add_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith
end Arithmetic.F
end
end
/- P.M22165 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module IsDedekindDomain Arithmetic.modularCard
namespace DvdOfMemNormalizedFactorsCoprimeOfTheory
variable {F : Type} [Field F] [NumberField F]
def wt (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
theorem valNonneg26 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ wt v := Real.log_natCast_nonneg _
def notInPr (x : F) (v : HeightOneSpectrum (𝓞 F)) : Prop := v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1
theorem valLeMul2 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) ≤ 1 := v.valuation_le_one a
theorem comapIffVal_14 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) < 1 ↔ a ∈ v.asIdeal :=
  v.valuation_lt_one_iff_mem a
theorem evalEqC (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) = 1 ↔ a ∉ v.asIdeal := by
  rw [← comapIffVal_14, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (valLeMul2 v a) h⟩
theorem vMemT_2 {y : 𝓞 F} (hy : y ≠ 0) : ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v hvAux =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 hvAux)⟩
open Classical in
theorem finrankEqNotInPrime (x : F) {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, notInPr x v → v ∈ T) :
    finrank ℚ F * AbcStatement.logarithmicRadical x = ∑ v ∈ T, if notInPr x v then wt v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have e : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) = if notInPr x v then wt v else 0 := fun v =>
    finsum_eq_if (p := notInPr x v) (x := wt v)
  rw [AbcStatement.logarithmicRadical, mul_div_cancel₀ _ hd, finsum_congr e]
  refine finsum_eq_sum_of_support_subset _ fun v hvAux => h v ?_
  by_contra hb
  exact hvAux (if_neg hb)
open Classical in
theorem sumLeLog_24 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then wt v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 := fun hJA => mt Ideal.absNorm_eq_zero_iff.1 hJA
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v hvAux => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 hvAux).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, wt v = Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v hvAux => (h3 v hvAux).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)
open Classical in
theorem idealLeAsIdeal_4 {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    uniqueFactorMonoidAux (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then wt v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), wt v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal), Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, uniqueFactorMonoidAux]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩
theorem valuationIff_82 (v : HeightOneSpectrum (𝓞 F)) {a c : 𝓞 F} (hc : c ≠ 0) :
    (v.valuation F ((a : F) / c) = 1 ↔ v.valuation F (a : F) = v.valuation F (c : F)) ∧
    (v.valuation F ((a : F) / c - 1) = 1 ↔ v.valuation F ((c - a : 𝓞 F) : F) = v.valuation F (c : F)) := by
  have hc' : (c : F) ≠ 0 := by exact_mod_cast hc
  have h0 : v.valuation F (c : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hc'
  have e : (a : F) / c - 1 = -(((c - a : 𝓞 F) : F) / c) := by
    push_cast
    field_simp
    ring
  rw [e, Valuation.map_neg, map_div₀, map_div₀, div_eq_one_iff_eq h0, div_eq_one_iff_eq h0]
  exact ⟨Iff.rfl, Iff.rfl⟩
theorem mulMemAsIdeal_3 {a c : 𝓞 F} (hc : c ≠ 0) {v : HeightOneSpectrum (𝓞 F)} (h : notInPr ((a : F) / c) v) :
    a * (c - a) * c ∈ v.asIdeal := by
  by_contra hn
  have h1 := (evalEqC v a).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := (evalEqC v (c - a)).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := (evalEqC v c).2 fun h => hn (v.asIdeal.mul_mem_left _ h)
  rcases h with h | h
  · exact h ((valuationIff_82 v hc).1.2 (h1.trans h3.symm))
  · exact h ((valuationIff_82 v hc).2.2 (h2.trans h3.symm))
end DvdOfMemNormalizedFactorsCoprimeOfTheory
open DvdOfMemNormalizedFactorsCoprimeOfTheory
theorem mulNeZeroIdeal : CastRingHomSeparableCond_2 := by
  classical
  intro F _ _ a c ha hc hb
  obtain ⟨T, hT⟩ := vMemT_2 (mul_ne_zero (mul_ne_zero ha hb) hc)
  have hJA : (Ideal.span {a, c} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hc (Ideal.span_eq_bot.1 h c (by simp))
  have h1 := idealLeAsIdeal_4 (y := a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := idealLeAsIdeal_4 (y := c - a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := idealLeAsIdeal_4 (y := c) fun v h => hT v (v.asIdeal.mul_mem_left _ h)
  have h4 := sumLeLog_24 hJA T (P := fun v => Ideal.span {a, c} ≤ v.asIdeal) fun _ h => h
  rw [finrankEqNotInPrime _ fun v h => hT v (mulMemAsIdeal_3 hc h)]
  refine (add_le_add (add_le_add h1 h2) h3).trans
    (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := valNonneg26 v
  by_cases hj : Ideal.span {a, c} ≤ v.asIdeal
  · rw [if_pos hj]
    split_ifs <;> linarith
  have hac : a ∈ v.asIdeal → c ∈ v.asIdeal → False := fun x y => hj (Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    exacts [x, y]))
  rw [if_neg hj]
  by_cases pa : a ∈ v.asIdeal
  · have pc : c ∉ v.asIdeal := hac pa
    have pb : c - a ∉ v.asIdeal := fun h => pc (by simpa using v.asIdeal.add_mem h pa)
    have suppLeLog : notInPr ((a : F) / c) v := .inl fun h =>
      (evalEqC v a).1 (((valuationIff_82 v hc).1.1 h).trans ((evalEqC v c).2 pc)) pa
    rw [if_pos pa, if_neg pb, if_neg pc, if_pos suppLeLog]
    linarith
  by_cases pc : c ∈ v.asIdeal
  · have pb : c - a ∉ v.asIdeal := fun h => pa (by simpa using v.asIdeal.sub_mem pc h)
    have suppLeLog : notInPr ((a : F) / c) v := .inl fun h =>
      (evalEqC v c).1 (((valuationIff_82 v hc).1.1 h).symm.trans ((evalEqC v a).2 pa)) pc
    rw [if_neg pa, if_neg pb, if_pos pc, if_pos suppLeLog]
    linarith
  by_cases pb : c - a ∈ v.asIdeal
  · have suppLeLog : notInPr ((a : F) / c) v := .inr fun h =>
      (evalEqC v (c - a)).1 (((valuationIff_82 v hc).2.1 h).trans ((evalEqC v c).2 pc)) pb
    rw [if_neg pa, if_pos pb, if_neg pc, if_pos suppLeLog]
    linarith
  · rw [if_neg pa, if_neg pb, if_neg pc]
    split_ifs <;> linarith
end Arithmetic.F
end
end
/- P.M75144 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
section
variable {F : Type} [Field F] [NumberField F]
lemma logDiscrNonneg_6 : 0 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
lemma sBound_11 (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : varLocalHeight x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1
lemma logNonneg_94 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this
end
theorem unfoldFinrank : ArithCondCond_43 := by
  unfold ArithCondCond_43 NumFieldInfinitePlaceCond_25
  intro matrixCond_93 hIsFractionRingEqHB placeCarrier_2 F _ _ X B hB hX
  have hDPos : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hFderivDistinct : (finrank ℚ F : ℝ) ≠ 0 := hDPos.ne'
  obtain ⟨a', c', hIsFractionRingDivSurjective, hdivAux⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hIsFractionRingDivSurjective
  have blowupAux : (a' : F) / (c' : F) = X := hdivAux
  have hAbsNorm : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hOneStrictBound_4 : (a' : F) = X * c' := by rw [← blowupAux]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hJA⟩ := (Ideal.dvd_iff_le).2 hle
  have hIdealDistinct_8 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJne : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hJA; exact hIdealDistinct_8 hJA
  have hDne : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hJA; exact hIdealDistinct_8 hJA
  have hMulEq_95 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hJA]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ hAbsNorm
    rw [hz', hOneStrictBound_4]; ring
  have hIdealEqPosOfNeZero_4 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hIdealEqBy_12 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hDne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hL0Aux : 0 ≤ L := hL ▸ logNonneg_94 J hJne
  have hExpEqIdeal : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log hIdealEqPosOfNeZero_4]
  have hnorm : logNorm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hJA, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold logNorm
    rw [← hL, ← Real.log_mul hIdealEqBy_12.ne' hIdealEqPosOfNeZero_4.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hF1Aux := hIsFractionRingEqHB F a' c' hc0
  rw [blowupAux, hS, hnorm] at hF1Aux
  have hRkE : (finrank ℚ F : ℝ) * AbcStatement.ht X = L + S := by linarith
  have hDifferentiableOnStrictBound : L / (finrank ℚ F : ℝ) ≤ AbcStatement.ht X := by
    rw [div_le_iff₀ hDPos, mul_comm]; linarith
  have hELeL : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, hcJ, hExpFinrank, algebraMapAux_149⟩ := matrixCond_93 F J hJne (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hELeL, hExpEqIdeal])
  obtain ⟨a, ha⟩ := hMulEq_95 c hcJ
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hExpFinrank
  have hscAux : 0 ≤ logDiscr F + L / (finrank ℚ F : ℝ) := by
    have := logDiscrNonneg_6 (F := F); have := div_nonneg hL0Aux hDPos.le; linarith
  have hCoeffEqHBound : varLocalHeight c ≤ logDiscr F + L / (finrank ℚ F : ℝ) := by
    refine sBound_11 c _ hscAux fun w => ?_
    rw [Real.exp_add]; exact algebraMapAux_149 w
  have hLogEqBy_76 : varLocalHeight a ≤ B + (logDiscr F + L / (finrank ℚ F : ℝ)) := by
    refine sBound_11 a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (algebraMapAux_149 w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have hMap_2 := hIsFractionRingEqHB F a c hExpFinrank
  rw [hac, hS] at hMap_2
  have hLogNonnegEq_3 := logNonneg_94 (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact hExpFinrank (h c (by simp)))
  have hneg : varLocalHeight (-a) = varLocalHeight a := (placeCarrier_2 F a a).2.2.1
  have hsub : varLocalHeight (c + -a) ≤ max (varLocalHeight c) (varLocalHeight (-a)) + 1 := (placeCarrier_2 F c (-a)).2.1
  have hNBound_5 : logNorm c ≤ (finrank ℚ F : ℝ) * varLocalHeight c := ((placeCarrier_2 F c c).2.2.2.2.2.1 hExpFinrank).2
  have hMulLeMulOfNonnegLeftEq_66 := mul_le_mul_of_nonneg_left hCoeffEqHBound hDPos.le
  rw [mul_add, hELeL] at hMulLeMulOfNonnegLeftEq_66
  refine ⟨a, c, hExpFinrank, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (varLocalHeight c) (varLocalHeight a) ≤ AbcStatement.ht X + logDiscr F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
end Arithmetic.F
end
end
/- P.M06503 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AbsCast
open APF APF.ResGeo
class srA where
  m : ℕ
  al : ℕ
  be : ℕ
  hAddLeAl : m + 4 ≤ al
  hBeBound : 530 ≤ be
def srA.T [K : srA] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def srA.SrLam [K : srA] (s : Sc) : Prop := srA.T ≤ s.t ∧ s.t ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J
def subIff2 [srA] : Filter Sc := 𝓟 {s | srA.SrLam s}
class Bd [K : srA] (x : ℝ) : Prop where
  le : x ≤ K.m
variable [K : srA]
theorem iffIffSr {p : Sc → Prop} : (∀ᶠ s in subIff2, p s) ↔ ∀ s : Sc, srA.SrLam s → p s := eventually_principal
theorem addBd30 : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem xLeSr3 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ srA.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ addBd30 (by norm_num)) (by norm_num))
theorem xLeSr {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ srA.T := xLeSr3 (by linarith [addBd30 (K := K)])
theorem mvP3 {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.hAddLeAl K.hBeBound
section Sites
variable (x : ℝ) [hx : Bd x]
theorem xLeSr2 : x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
theorem mulLeSr2 : 2 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
theorem mulLeSubring_5 : 4 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
theorem mulLeSr : 8 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
theorem addLeSr5 : 6 + 6 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
theorem addLeSubring_9 : 3 * x + 1 ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
theorem addLeSr6 : 2 * x + 2 ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : Bd (n : ℝ)]
theorem addLeSr : (n : ℝ) + 1 ≤ srA.T := xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
theorem addLeSubring_10 : 1600 * ((n : ℝ) + 1) ≤ srA.T := xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
theorem powLeSubring : (928 * √(n : ℝ)) ^ 2 ≤ srA.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
theorem addLeSubring_12 : 2 * √((n : ℝ) + 1) ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
theorem mulLeSubring_6 : 768 * √(n : ℝ) ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
theorem mulLeSubring_4 (x : ℝ) [hx : Bd x] : 4 * n * x ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold srA.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : Bd (C₀ : ℝ)]
theorem mulLeSr3 {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ srA.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ srA.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem addLeSubring_8 {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ srA.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact mulLeSr3 n C₀ (by linarith) (by positivity) (by linarith)
theorem addLeSubring_11 {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ srA.T := by
  refine le_trans ?_ (addLeSubring_8 n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem addLeSr2 : (n : ℝ) * (C₀ + 1) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem addLeSr7 : ((n : ℝ) + 4) * C₀ + 21 ≤ srA.T :=
  (one_mul _).symm.trans_le (mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem addLeSr4 : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem addLeSr3 : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat
theorem srA.SrLam.powLeLam {s : Sc} (h : srA.SrLam s) {a : ℕ} (ha : a ≤ K.al) : s.t ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((xLeSr (by norm_num)).trans h.1) ha).trans h.2.1
theorem srA.SrLam.lamBd13 {s : Sc} (h : srA.SrLam s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.powLeLam (Nat.zero_le _)) ha).trans h.2.2
theorem subIffSr : ∀ᶠ s : Sc in subIff2, srA.SrLam s := iffIffSr.2 fun _ h => h
theorem evalEqDep (c : ℝ) (hc : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c ≤ s.t := subIffSr.mono fun _ h => hc.trans h.1
theorem evalE9 (c : ℝ) (a : ℕ) (hT : c ≤ srA.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c hT, evalEqDep 0 (Arithmetic.AbsCast.xLeSr (by norm_num)), subIffSr] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.powLeLam ha
theorem cLeLam (c : ℝ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0 hT (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
theorem lamBd (c : ℝ) (a : ℕ) (hT : c ≤ srA.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c hT, cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num)), subIffSr] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.lamBd13 ha
theorem cBd (c : ℝ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0 hT (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
theorem lamBd2 : ∀ᶠ s : Sc in subIff2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), subIffSr] with s h2 h
  exact ⟨h2, by simpa using h.powLeLam (a := 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), by simpa using h.lamBd13 (a := 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))⟩
theorem powBd322 (n : ℕ) [hn : Bd (n : ℝ)] : ∀ᶠ s : Sc in subIff2, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [lamBd2, subIffSr] with s ⟨h2, _, hJA⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.powLeLam (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))).trans hJA)
omit K in
private theorem powBd160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem powBdA19 (c : ℝ) (b a : ℕ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c * s.t ^ b * s.erA (a + b + 1) ≤ s.erA a := by
  filter_upwards [evalEqDep c hT, evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
theorem lamBd4 (c : ℝ) (b a : ℕ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ b * s.tiA (a + b + 1) ≤ s.tiA a := by
  filter_upwards [cLeLam c hT, cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
theorem mulBd7 (c : ℝ) (a : ℕ) (hT : c ≤ srA.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff2, c * s.tiA 1 ≤ s.erA a := by
  filter_upwards [evalE9 c a hT ha, evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc ht hl
  have addBoundCls : 0 < s.t ^ a := by positivity
  rw [Sc.tiA, Sc.erA, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
theorem oneLeLam_2 (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.erA a * s.lam := by
  filter_upwards [evalE9 1 a (Arithmetic.AbsCast.xLeSr (by norm_num)) ha, evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc ht
  rw [Sc.erA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem antitoneBd : ∀ᶠ s : Sc in subIff2, (∀ a, 0 < s.erA a) ∧ Antitone s.erA ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold Sc.erA; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem mulLePow2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [Bd (n : ℝ)] : ∀ᶠ s : Sc in subIff2, 20 * s.t ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), powBd322 n, evalEqDep 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h2 hn ht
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
theorem powBd30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 9 ≤ instProperSpaceMat C₀ s.J := by
  filter_upwards [cBd (361 ^ 2) (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA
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
theorem valPos13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs
end Arithmetic.AbsCast
end
end
/- P.M00955 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
section Exact
variable {L : Type*} [CRL L]
private theorem iffTopLeIffAnti {z : L2F L} {R : ℝ} : StepH z R ↔ z.LowS R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem maxLePow5 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem powLeExp6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem Arithmetic.AbsCast.distBd23 (c : ℕ)
    (hAddLeAr : 4 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * radius x ≤ a → dist x (x.truncate a) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.lamBd 1 (4 * c) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd] with s ⟨ht, hl, hJA⟩ hJcAux ⟨_, _, tiA, _⟩ L _ x a hx ha hσ
  clear hAddLeAr
  have hAlgNeZero : 0 < s.lam := by linarith
  have hJ0Aux : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := iffEqZeroDist.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (valNN x))
    have range : StepH x (0 : ℝ≥0) := zero ▸ ⟨L2F.constEqTop2 (by simp), fun _ => L2F.constEqBot3⟩
    rw [range.lamE2, dist_self]
    exact (tiA c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiA c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact powLeExp6 ht pos (valNN x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJ0Aux]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcAux
    _ = s.tiA c ^ 2 := by rw [Sc.tiA, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : GsGeo K}
end Model
end
end
end
/- P.M97765 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ}
private theorem Arithmetic.AbsCast.addPos2 (k : ℝ) (c : ℕ)
    (hT : k ≤ Arithmetic.AbsCast.srA.T) :
    ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 0 < s.tiA (c + 1) ∧ k * s.tiA (c + 1) ≤ s.tiA c ∧ s.tiA c ≤ 1 := by
  filter_upwards [Arithmetic.AbsCast.lamBd4 k 0 c hT,
    Arithmetic.AbsCast.antitoneBd] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.tiA] using anti (Nat.zero_le c)⟩
private theorem Arithmetic.AbsCast.primesGtLam {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (hAddLeAr : b + 2 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => s.lam ^ b * f p.1 ≤ s.tiA c ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.powBd30 h₀,
    Arithmetic.AbsCast.lamBd 1 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (b + 2 * c) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s instProperSpaceMat hc hb hJA hl f h0 sum
  clear hAddLeAr
  rw [one_mul] at hc hb
  have hJ0Aux : 0 < s.J := by linarith
  have tiA : s.tiA c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (EvalGtNcard.ofFinSm f h0 (inv_pos.2 hJ0Aux) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.tiA c * s.J⁻¹ * ResGeo.instProperSpaceMat C₀ s.J := by rw [tiA]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.tiA c ^ 2 := by rw [tiA]; field
variable (hA : NumMap d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem Arithmetic.AbsCast.powLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ x : PathP MAI, x.FSF → radius (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.distBd23 (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 2 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalEqDep 121 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalE9 (2 * C) 1 (Arithmetic.AbsCast.mulLeSr2 C) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear hAddLeAr
  have hn : radius (A.F x) ≤ s.t := (pow_le_pow_iff_left₀ (valNN _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have signE : 10 * √s.t * radius (A.F x) ≤ a := by
    have root : 11 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √s.t * √s.t = s.t := Real.mul_self_sqrt (by linarith)
    calc 10 * √s.t * radius (A.F x) ≤ 10 * √s.t * s.t := by gcongr
      _ ≤ (s.t - 1) * s.t := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (lawReal hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) signE
  obtain ⟨fin, height⟩ := hA.filterLoc x _ 0 δ₀ a hx
  have opTgt : dist (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ≤ s.tiA c := by
    have evalBd := (L2F.lipschitzGtLam a).dist_le_mul (A.F x) ((A.F x).discretize _ 0 δ₀)
    have round := L2F.distLeMul (θ := 0) δ₀ (A.F x)
    rw [subEqOne A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at evalBd
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ((A.F x).truncate a)]
  obtain ⟨negShift, mean⟩ := distBd2 (subEqOne A) (((A.F x).discretize _ 0 δ₀).truncate a) (A.toGsGeo.normE hx).1
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin (stepH2 a _)).mono (by linarith) (height.trans ?_), negShift.trans opTgt⟩
  have := mul_le_mul_of_nonneg_left (show radius (A.F x) + s.tiA (c + 1) ≤ 2 * s.t by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem Arithmetic.AbsCast.isRatBd2 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {Γ : Type} (Z : MSS → Γ), Loc Z → H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (entF A.toGsGeo Z) ≤ s.tiA c) :=
  ⟨1, rfl, (Arithmetic.AbsCast.powLeIsRat hA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))).mono fun _ h _ _ hZImpl hH => h _ (setoidKer hZImpl) ((radiusentropy hZImpl).trans_le hH)⟩
theorem Arithmetic.AbsCast.subIffLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ I : Finset MAI, H (smSz I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (negFil A.toGsGeo I) ≤ s.tiA c) :=
  ⟨1, rfl, (Arithmetic.AbsCast.powLeIsRat hA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))).mono fun _ h I hH => h _ (smH I) ((powEqSz I).2.trans_le hH)⟩
include h₀
private theorem Arithmetic.AbsCast.distBd84 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.tiA (c + 1) ∧ dist z' z ≤ 2 * s.tiA (c + 1) ∧ A.IsFinGenerated ((APF.RMA.box (y') (z'))) ∧
      StepH ((APF.RMA.box (y') (z'))) (R + R' + 4 * s.tiA (c + 1)) ∧ d.D ((APF.RMA.box (y') (z'))) ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      EvalGtNcard (s.tiA (c + 1)) fun p : sm12 C₀ s.J =>
        dist (A.reduceFil p.1 ((APF.RMA.box (y') (z')))) ((APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z'))) ≤ s.tiA (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFil p.1 y') (A.reduceFil p.1 z') + s.tiA (c + 1) := by
  filter_upwards [Arithmetic.AbsCast.primesGtLam h₀ (c + 1) (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 2 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 16 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam (8 * C) (Arithmetic.AbsCast.mulLeSr C),
    Arithmetic.AbsCast.lamBd 1 (3 * c + 2) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 3 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s algMapGt ⟨δ₀, δ₁, δ₂⟩ hl hC hLamEqDivEqMulInv hJA y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeAr
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    distBd31 (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have powLeAdd : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.tiA (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.tiA, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact hJA.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (algMapGt f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.tiA (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFil p.1 y') (y := A.reduceFil p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem Arithmetic.AbsCast.isRatBd (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w ((APF.RMA.box (y) (z))) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) ((APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z))) ≤ s.tiA c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.distBd84 hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 9 c (Arithmetic.AbsCast.xLeSr (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeAr
  obtain ⟨y', z', ny, nz, fin, range, height, algMapGt⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have opTgt := distBd y' z' y z
  obtain ⟨negShift, mean⟩ := distBd2 (subEqOne A) ((APF.RMA.box (y') (z'))) (x := (APF.RMA.box (y) (z)))
    (by rw [L2F.addE, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin range).mono (by linarith) height, by linarith,
    algMapGt.mono (by linarith) fun p hp => ?_⟩
  have shift := distBd3 p.1 ((APF.RMA.box (y') (z'))).negShift ((APF.RMA.box (y') (z')))
  rw [L2F.negShift, L2F.dist14 (subEqOne A), abs_neg, ← L2F.negShift] at shift
  linarith [hp.1, distBd3 p.1 y' y, distBd3 p.1 z' z,
    distBd (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z),
    dist_triangle4 (A.reduceFil p.1 ((APF.RMA.box (y') (z'))).negShift) (A.reduceFil p.1 ((APF.RMA.box (y') (z')))) ((APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z')))
      ((APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z)))]
private theorem Arithmetic.AbsCast.bLeIsRat4 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 6 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (ResGeo.succBoxMem u N) ≤ N * s.tiA (2 * c + 1) ∧
      EvalGtNcard (N * s.tiA (2 * c + 1)) fun p : sm12 C₀ s.J =>
        dist (A.reduceFil p.1 w) (ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) ≤ N * s.tiA (2 * c + 1)) := by
  obtain ⟨C', hAr2, box⟩ := Arithmetic.AbsCast.isRatBd hA h₀ (2 * c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    Arithmetic.AbsCast.cLeLam 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 3 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 C' (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s box hl hc hC hJA u N R B hu hN hR hB
  clear hAddLeAr hAr2
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.aevalIff hA, by simp [ResGeo.succBoxMem], .filterH (by simp) fun p => ?_⟩
    simpa [ResGeo.succBoxMem] using iffEqZeroDist.1 ((resE2 (A := A) p.1 0).2.trans valEqZero8)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, opTgt, algMapGt⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', matrixEqQ, valuationIff_2, hValIffBox⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [ResGeo.succBoxMem, Nat.cast_succ]
    refine ⟨w', matrixEqQ.mono (by linarith) (by linarith), ?_, (algMapGt.depGt hValIffBox).mono (by linarith) fun p hp => ?_⟩
    · have := distBd w (u N) (ResGeo.succBoxMem u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' ((APF.RMA.box (w) (u N))) ((APF.RMA.box (ResGeo.succBoxMem u N) (u N)))]
    · have := distBd (A.reduceFil p.1 w) (A.reduceFil p.1 (u N)) (ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFil p.1 w') ((APF.RMA.box (A.reduceFil p.1 w) (A.reduceFil p.1 (u N))))
        ((APF.RMA.box (ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N))))]
theorem Arithmetic.AbsCast.bLeIsRat3 (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 6 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (spanList u N) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (spanList (fun i => A.reduceFil p.1 (u i)) N) ≤ s.tiA c) := by
  obtain ⟨C', hAr2, sumsA⟩ := Arithmetic.AbsCast.bLeIsRat4 hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [sumsA,
    Arithmetic.AbsCast.lamBd4 1 c c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd] with s sumsA small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear hAddLeAr hAr2
  obtain ⟨w, rat, opTgt, algMapGt⟩ := sumsA u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.tiA (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.tiA c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (RMA.distE _ _ _).trans_le (mean _ opTgt), algMapGt.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [AGG.resE]
    exact (RMA.distE _ _ _).trans_le (mean _ hp)
theorem Arithmetic.AbsCast.bLeDist (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist y z ≤ dist (A.reduceFil p.1 y) (A.reduceFil p.1 z) + s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.distBd84 hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.addPos2 9 c (Arithmetic.AbsCast.xLeSr (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear hAddLeAr
  obtain ⟨y', z', ny, nz, -, -, -, algMapGt⟩ := pair y z R R B B hy hz hR hR hB hB
  refine algMapGt.mono (by linarith) fun p hp => ?_
  linarith [hp.2, distBd3 p.1 y' y, distBd3 p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z)]
set_option maxHeartbeats 1200000 in
theorem Arithmetic.AbsCast.sumLeD (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 2 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k), (E.sumR : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.sumR) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ E' : BinFm.Data (A.res p.1).M k, E.ResH p.1 E' →
      ∀ x : ℤ × ℤ, E'.saMvP (x.1, x.2) →
      dist (A.reduceFil p.1 (E.rHBd (atTopElim x))) (E'.rHBd (x.1, x.2)) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.primesGtLam h₀ (c + 1) c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 4 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd C (3 * c) (Arithmetic.AbsCast.xLeSr2 C) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s algMapGt hl hc hC hJA ⟨_, _, pos, _⟩ k E hR diffExp hD
  clear hAddLeAr
  obtain ⟨evalA2, hEvalSum, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have powLeAdd : C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ s.J ^ 4 :=
    calc C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ C * E.sumR ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ hJA four_ne_zero)
  refine (algMapGt evalA2 hEvalSum fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.sumR * (∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))
        ≤ 2 * E.sumR * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.sumR * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ hJA (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hEvalSum _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end
end
end
/- P.M99520 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.Lift
variable [Arithmetic.AbsCast.srA]
open RMA
section Data
variable {K : Type} [Field K] {M : FMS.{0} K}
variable {hc : Function.Injective fun i => ((toNNRealSubm i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, BinFm.IntStep (z v) ρ}
end Data
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinFm.IntStep (z v) ρ) (fin : ∀ v, A.IsFinGenerated (z v))
end Exact
theorem Arithmetic.AbsCast.smBd4 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [Arithmetic.AbsCast.cBd 7 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem Arithmetic.AbsCast.exArSubIff (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 8 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 6 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.sumLeD hA h₀ (c + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.smBd4 h₀,
    Arithmetic.AbsCast.cLeLam 18 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam (6 + 6 * C) (Arithmetic.AbsCast.addLeSr5 C),
    Arithmetic.AbsCast.cBd 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s fib idealLeOne hl hContAt hJA ⟨_, _, _, anti⟩ y R D hy hR hD
  clear hAddLeAr
  have midFrame : 0 ≤ R := (valNN _).trans ((hy 0).range.filterLeB A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hAddEqBy_14 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one midFrame]
  choose z fin cellA ht opTgt mean using fun v => (hy v).inlBd hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, BinFm.IntStep (z v) ρ := fun v => suppMonomialIff.1 (cellA v)
  obtain ⟨range, hRangeInt, hRangeInt_2⟩ := stepEqFin int fin
  have sumR := finEqMul int fin
  have hLamEqBy_6 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumEqBy : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hEMem3 := finLeSum2 hA int fin (one_le_pow₀ (by linarith)) hLamEqBy_6
  set E := injGtMat z ρ int fin
  have spanUniv_33 : |(E.rHBd (atTopElim (6, 1))).mom1| ≤ 6 := by
    rw [hRangeInt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.isMaxIffAlgMap hA (AGG.imSubset E.toData fin (atTopElim (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hEMem3.trans (add_le_add hSumEqBy ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans (hRangeInt_2.trans ?_)
    have : ∀ v, radius (z v) ≤ radius (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, opTgt v, show radius (z v) = dist (z v) 0 from rfl,
        show radius (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sumNeZero : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.sumR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [sumR, show E.H = 3 from rfl]
      push_cast at hLamEqBy_6 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumEqBy.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJA 3])
    refine (fib E (by rw [sumR]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hSdiffSubset, e⟩ := finE p.1 (idealLeOne p) int fin
    have h₁ : dist (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1))).negShift) (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1)))) ≤ 6 :=
      (distBd3 _ _ _).trans ((dist7 (L := A.M.Sub Unit) A.mass _).trans_le spanUniv_33)
    have h₂ := (hp E' red (6, 1) hSdiffSubset).trans (anti (Nat.zero_le _))
    have h₃ := distBd19 p.1 (injGtCl (idealLeOne p)) (fun v => A.reduceFil p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFil p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFil p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFil p.1 (y v)) _).trans (by linarith [distBd3 p.1 (z v) (y v), opTgt v])
    rw [e, Sc.tiA, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end
end
end
/- P.M23917 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.AbsCast.srA]
open RMA
theorem Arithmetic.AbsCast.lamBound_16 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, winMass s.srMem ≤ 1 / 100 ∧ (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 10 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht hl
  have h₀ : 0 ≤ s.srMem := sq_nonneg _
  have h₁ : s.srMem ≤ 1 / 100 :=
    calc s.srMem ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(expBd2 h₀ (by linarith)).trans h₁, ?_⟩
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  nlinarith
theorem Arithmetic.AbsCast.subIffAlgClosure {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J,
    UnivFilterH (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.boxSubmodZMod C₀)) s.J⁻¹ := by
  filter_upwards [Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.boxSubmodZMod C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) + (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast univLeAdd_3 _ _ _ c) card
theorem Arithmetic.AbsCast.logBound_57 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k' ≤ k,
    100 * Real.log (s.logLeRk2 n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.evalEqDep (100 * (k * ((n + 4) * C₀ + 21) + 2)) (Arithmetic.AbsCast.addLeSubring_11 n C₀ hm),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 hJA k' hk
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have oneLeLog_6 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.logLeRk2 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * s.t :=
    calc Real.log (s.logLeRk2 n C₀ k') ≤ Real.log (3 * (s.algMap n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.logLeRk2]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.logSubIff n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.logSubIff]
      _ ≤ 2 * s.t + k * (((n + 4) * C₀ + 21) * s.t) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * s.t := by linarith
    _ ≤ s.t * s.t := by gcongr
    _ ≤ s.t ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem Arithmetic.AbsCast.logBound_50 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [Arithmetic.AbsCast.evalE9 (n * (C₀ + 1)) 1 (Arithmetic.AbsCast.addLeSr2 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s hl ⟨ht, _, hJA⟩ p
  have hEqAux_41 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * s.t) := by gcongr
    _ ≤ s.J := by linarith
theorem Arithmetic.AbsCast.addLePow_8 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k,
    ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ⟨_, _, hb⟩ hJA k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJA
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.boxSubmodZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have facBd : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.algMap n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.logLeRk2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.algMap n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.algMap n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem Arithmetic.AbsCast.powLeMul_2 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, (s.polyMvP 16 : ℝ) = s.tiA 16 ∧ s.tiA 16 * s.lam ^ 4 ≤ 1 ∧ s.tiA 16 ≤ 1 ∧ s.tiA 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.tiA 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.tiA 16 ≤ 1 / 2 := by
  filter_upwards [Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 80 60 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd4 324 4 11 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd4 2 0 16 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hl hJA h₁ h₂
  have pos : 0 < s.lam := by linarith
  have hLtOfLtOfLeEq_17 : 0 < s.J := lt_of_lt_of_le (by positivity) hJA
  have hUnfoldEq_5 : ∀ c, 0 < s.tiA c := fun c => by unfold Sc.tiA; positivity
  have ti₁ : ∀ c, s.tiA c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.tiA 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (hUnfoldEq_5 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.tiA, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (hUnfoldEq_5 16).le]
theorem Arithmetic.AbsCast.lamBound_23 (a : ℕ)
    (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.erA a * s.lam := by
  filter_upwards [Arithmetic.AbsCast.evalE9 (43 ^ 2) (2 * (a + 1)) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s h ⟨ht, hl, _⟩
  clear hAddLeArith_2
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.erA, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end
end
end
/- P.M85803 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.Lift
variable [Arithmetic.AbsCast.srA]
open RMA
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense]
end Shadow
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
theorem Arithmetic.AbsCast.exSubIffIsRat (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 6 * c + 27 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset MAI) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (smSz I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      radius w ≤ ∑ v, radius (y v) + 2 * s.lam * √(H (smSz I)) + 8 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) ((APF.RMA.box (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6) (θ • negFil (A.res p.1) I))) ≤ ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, hAr2, powEqDet⟩ := Arithmetic.AbsCast.exArSubIff hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, neg⟩ := Arithmetic.AbsCast.subIffLeIsRat hA (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₃, hArMvP, box⟩ := Arithmetic.AbsCast.isRatBd hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [powEqDet,
    neg,
    box,
    Arithmetic.AbsCast.cLeLam 18 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 2 m (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd4 2 1 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd4 2 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd] with s powEqDet neg box hl tendstoGtCoeff hm hJA hMulLeNonnegRight4 hMulLeNonnegRight3 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear hAddLeAr hAr2 hArBd hArMvP
  have h1 : 1 ≤ s.lam := by linarith
  have scale : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : ∀ a, s.tiA a ≤ 1 := fun a => by simpa [Sc.tiA] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have ideal4 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hJA hJA (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRat_2, hRat⟩ := powEqDet y R D hy (hR.trans (scale (by omega))) hD
  obtain ⟨n₀, hNeg, distLeMul2⟩ := neg I hI
  have hIsRatEqBy : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (hNeg.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have hDistEqBy_7 : dist (θ • n₀) (θ • negFil A.toGsGeo I) ≤ 1 := by
    rw [RMA.distE]
    rw [pow_one] at hMulLeNonnegRight4
    exact le_trans (by gcongr) (hMulLeNonnegRight4.trans (hOneBd28 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨scale (by omega), scale (by omega), by positivity⟩
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := box h (θ • n₀) _ _ _ _ rat hIsRatEqBy
    (by linarith [step c, scale (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, scale (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, sm67.mono (by linarith) (by linarith [step m]), ?_, (hRat.depGt hBoxRat).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have negOneSmulValuationEq : radius (negFil A.toGsGeo I) = √(H (smSz I)) := by
      rw [← (powEqSz (W := A.toGsGeo) I).2, Real.sqrt_sq (valNN _)]
    have hMulLeNonnegLeft8 : radius (θ • negFil A.toGsGeo I) ≤ 2 * s.lam * √(H (smSz I)) := by
      rw [val3, negOneSmulValuationEq]
      gcongr
    have := distBd h (θ • n₀) 0 0
    rw [boxEqTop] at this
    unfold radius at hRat_2 hMulLeNonnegLeft8 ⊢
    linarith [dist_triangle w ((APF.RMA.box (h) (θ • n₀))) 0, dist_triangle (θ • n₀) (θ • negFil A.toGsGeo I) 0, hOneBd28 (c + 3)]
  · rw [pow_zero, mul_one] at hMulLeNonnegRight3
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (distBd3 p.1 _ _).trans hDistEqBy_7
    rw [AGG.resE p.1 θ (negFil _ I), res14] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((distBd _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hOneBd28 (c + 3)]
end
end
end
/- P.M57905 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.Lift
variable [Arithmetic.AbsCast.srA]
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X] [MulAction MixRen X] [IsIsometricSMul MixRen X]
  [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
private theorem powBd183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hAlgNeZero : 0 < l := by linarith
  have inlInr : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem Arithmetic.AbsCast.bLeIsRat2 (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * c + 19 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (S : Subgroup MixRen) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projA S v) ≤ 2 * s.tiA c ∧
      EvalGtNcard (2 * s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (projA S (A.reduceFil p.1 v)) ≤ 2 * s.tiA c) := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.AbsCast.bLeIsRat3 hA h₀ (5 * c + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic.AbsCast.cLeLam 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hvAux hR hB
  clear hAddLeAr hAr2
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0Aux : radius v ≤ R := (hvAux.range.filterLeB A.mass).1
  have small := powBd183 hl ((valNN v).trans hv0Aux) hR low
  have hOneBd28 : s.tiA c ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le c)
  have hAddEqAnti : s.tiA (5 * c + 2) ≤ s.tiA c := anti (by omega)
  obtain ⟨θ, hθ, hPMem2⟩ := EvalGtNcard.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (spanList (lift7 θ v) N) (projA S v) ^ 2)
    (fun θ p => dist (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (distLePow S hv0Aux hN) (pos c)
    (EvalGtNcard.filterH le_rfl fun p => distLePow S ((resE2 p.1 v).2.trans_le hv0Aux) hN)
  have rat : ∀ i < N, IsRat d (lift7 θ v i) R B := fun i hi => by
    rw [lift7, dite_eq_left hi]
    exact hvAux.g hA _
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanRat.depGt hPMem2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (spanList (lift7 θ v) N) (projA S v) ≤ s.tiA c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hOneBd28).trans small))
    linarith [dist_triangle w (spanList (lift7 θ v) N) (projA S v)]
  · simp only [unfoldExactsEq] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFil p.1 w) (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v))]
end
end
end
/- P.M92700 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K}
private theorem Arithmetic.AbsCast.lamBound_30 (c : ℕ)
    (hAddLeAr : 14 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiA (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiA (c + 1) ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.cLeLam 20 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 64 (14 * c + 6) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hl hJ₁ hJA
  clear hAddLeAr
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.tiA, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.tiA (c + 1) ^ 2 := by rw [Sc.tiA, inv_pow]; field_simp; ring
theorem Arithmetic.AbsCast.split (c : ℕ)
    (hAddLeAr : 14 * c + 7 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MSS → Γ) (Z : MSS → Δ) (x ptSm z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolyAux_1018 ξ : L2F L.S),
    UnivFilterH ν s.J⁻¹ → s.tiA c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → LocU E → Indep E Z →
    (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ s.tiA (c + 1)) → IsPolar x₀ → StabFix E x₀ →
    (∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) →
    StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalEq_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018 → StepH mvPolyAux_1018 R → L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ → StepH ξ (2 * R) →
    dist (L.evalEq_14 c₀ ξ) ((APF.RMA.box (x₀) (L.evalEq_14 c₀ mvPolyAux_1018))) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [Arithmetic.AbsCast.lamBound_30 c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s ⟨hl, hJA, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x ptSm z x₀ c₀ χ mvPolyAux_1018 ξ
    hν hValuePos_4 hR _ hE hi hx n₀ f₀ hz hχ fin stepSub_4 opTgt distLeMul2 h₀ r₀ h r
  clear hAddLeAr
  have pos : 0 < s.lam := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := le_trans (by unfold Sc.tiA; positivity) hValuePos_4
  have hLamEqBy_3 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hValuePos_4 (by positivity))
    rw [Sc.tiA, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.tiA (c + 1) ≤ 1 / 20 := by
    rw [Sc.tiA, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact InjNat.distLeAdd_8 hν (by positivity) (one_le_pow₀ (by linarith)) hLamEqBy_3 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin stepSub_4
    opTgt distLeMul2 h₀ r₀ (submodMatrix_47 L hLeTransEq_21 (fun i => (hz i).1) h₀) h r
end
end
end
/- P.M85897 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.AbsCast.srA]
open RMA
section
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} {ι Δ : Type} [Fintype ι]
end
theorem Arithmetic.AbsCast.lamPos_2 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 0 < s.tiA 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiA 16 := by
  filter_upwards [Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 4 21 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hl hJA
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiA; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiA 16 := by rw [Sc.tiA, inv_pow]; field_simp; ring
theorem Arithmetic.AbsCast.arithmeticSubIff_11 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MSS → Δ)
    (z : ι → W.M.F) (mvPolyAux_1018 : L2F L.S), UnivFilterH ν s.J⁻¹ → (∀ i, StabFix Z (z i) ∧ StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCond ν (s.tiA 16) z mvPolyAux_1018 → StepH mvPolyAux_1018 (s.lam ^ 5) →
    LowAct L ν (s.tiA 16) (s.lam ^ 5) (s.tiA 17) (20 * √(m + 1)) Z z (L.evalEq_14 0 mvPolyAux_1018) := by
  filter_upwards [Arithmetic.AbsCast.split 16 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamPos_2,
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolyAux_1018 hν hz h₀ r₀
    Γ _ E x ptSm x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg opTgt distLeMul2 hg
  have hm : 0 ≤ m := (valNN _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, StepH ((APF.RMA.box (ptSm i) (z i))) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exMatIsUnit hν hValuePos_4 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x ptSm z x₀ 0 χ mvPolyAux_1018 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg opTgt distLeMul2 h₀ r₀ h r
  have close' : dist (L.evalEq_14 0 ξ) ((APF.RMA.box (x₀) (L.evalEq_14 0 mvPolyAux_1018))) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := distBound_69 L hValuePos_4.le g h h hg ⟨_, _, hν, hValuePos_4, by positivity, hπ, range⟩ 0
  linarith [distBound_51 g ((APF.RMA.box (x₀) (L.evalEq_14 0 mvPolyAux_1018))) (L.evalEq_14 0 ξ), dist_comm (L.evalEq_14 0 ξ) ((APF.RMA.box (x₀) (L.evalEq_14 0 mvPolyAux_1018)))]
end
end
end
/- P.M05318 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
theorem Arithmetic.AbsCast.arSubIff2 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, AMAlg s.srMem s.lam := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subA (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem Arithmetic.AbsCast.arithmeticSubIff_5 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, s.t⁻¹ / 2 ≤ √(winMass s.srMem) ∧ √(winMass s.srMem) ≤ s.t⁻¹ := by
  filter_upwards [Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.srMem = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBd2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
theorem Arithmetic.AbsCast.lamNonneg : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 0 ≤ (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ∧
    (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ≤ s.lam := by
  filter_upwards [Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.srMem s.lam := by linarith [h.mulBd2]
  have h₄ : 0 ≤ winMass s.srMem := by linarith [h.hLe_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.expBd2, h.small]
    _ = s.lam := by ring
section ValMvPH
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstsAux W n lam η)
end ValMvPH
end
end
end
/- P.M04384 -/
section
open Filter
open scoped NNReal
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MatIsSymmCases
variable [Arithmetic.AbsCast.srA]
theorem Arithmetic.AbsCast.mulLeLam_4 {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ r : ℕ, (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.boxSubmodZMod C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.boxSubmodZMod C₀ + 1 ∧
      ∀ p : sm12 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.boxSubmodZMod C₀ + 1 := by
  filter_upwards [Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 80 60 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 16 52 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 8 20 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 8 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 (3 * C₀ + 1) 1 (Arithmetic.AbsCast.addLeSubring_9 (C₀ : ℝ)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hl h₁ h₂ h₃ hJA diffExp r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [lamEq_5 pos.le, mul_assoc, lamEq_8 pos 0 16, Sc.tiA, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.boxSubmodZMod C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.boxSubmodZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.boxSubmodZMod C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.boxSubmodZMod C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    simpa [Sc.t] using diffExp
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.boxSubmodZMod C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.boxSubmodZMod C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact hJA.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.boxSubmodZMod C₀ + 1 := low
    exact_mod_cast this
end
end
end
/- P.M50137 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
theorem Arithmetic.AbsCast.logBd40 (hA : NumMap d C) (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.rHBd (atTopElim (Q, 1))).negShift * (∑ v, radius (E.z v).negShift - radius (E.rHBd (atTopElim (Q, 1))).negShift)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.cLeLam (8 * C) (Arithmetic.AbsCast.mulLeSr C),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (logBd79 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ log7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold log7
    positivity
  calc (k + 1) * log7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact logLePow8 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include h₀
theorem Arithmetic.AbsCast.logLeSubm2 (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [Arithmetic.AbsCast.powBd30 h₀,
    Arithmetic.AbsCast.cBd (2 * C₁ + 2) (Arithmetic.AbsCast.addLeSr6 C₁),
    Arithmetic.AbsCast.lamBd 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s hn hC h2 ⟨ht, htlAux, hLamEqDivEqMulInv⟩ k Q hQ hk diffExp
  have hl : 0 < s.lam := by linarith
  have hJA : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, EvalGtNcard (s.tiA 2) fun p : sm12 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine EvalGtNcard.coeffBd (by omega) ?_
    have hvAux : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamEqDivEqMulInv)
    have hv0Aux : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.tiA 2 * s.J ^ 9 := by
      rw [Sc.tiA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJA (by norm_num)
    have h₃ : 0 ≤ s.tiA 2 := by unfold Sc.tiA; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.tiA 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (EvalGtNcard.mulGt4 one).mono ?_ fun _ h => h
  calc k * s.tiA 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.tiA; gcongr
    _ = s.tiA 1 := by unfold Sc.tiA; field_simp
include hA
theorem Arithmetic.AbsCast.supportMonomLeLam
    [Arithmetic.AbsCast.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.IsFinGenerated z ∧ BinFm.IntStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mom1| ≤ 2 ∧ d.D z ≤ lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ a b, dist (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • ((APF.RMA.box (a) (b)))) ≤
        lo s.srMem s.lam * (dist (A.reduceFil p.1 y₁) a + dist (A.reduceFil p.1 y₂) b) + 3) := by
  obtain ⟨C', hAr2, prodMulDistribHprod⟩ := Arithmetic.AbsCast.isRatBd hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [prodMulDistribHprod,
    Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.evalE9 8 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s prodMulDistribHprod hw h8Aux ⟨ht, htlAux, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hPowBd73 hPowBd75
  clear hAr2
  rw [pow_one] at prodMulDistribHprod h8Aux
  have hlo : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have e : (toNNRealSubm2 s.srMem s.lam : ℝ) = lo s.srMem s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hPowBd73 hPowBd75
  obtain ⟨z, fin, cellA, hD, opTgt, mean⟩ := (hw₀.smul hA (toNNRealSubm2 s.srMem s.lam)).inlBd hA one_pos
    (Nat.le_ceil (toNNRealSubm2 s.srMem s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, suppMonomialIff.1 cellA, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.srMem s.lam * s.tiA 1 ≤ 1 := by
      rw [Sc.tiA, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (distBd3 p.1 _ _).trans opTgt
    rw [AGG.resE] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (distBd _ _ a b))
    have h₅ := dist_triangle (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • A.reduceFil p.1 w) (toNNRealSubm2 s.srMem s.lam • ((APF.RMA.box (a) (b))))
    rw [RMA.distE, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
set_option maxHeartbeats 1200000 in
theorem Arithmetic.AbsCast.sumLeDist (C₁ : ℝ)
    [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    EvalGtNcard (2 * s.tiA 1) fun p => ∀ x, dist (A.reduceFil p.1 ((dExtIff z R hf hz).rHBd (atTopElim (Q, 1))))
      ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) x Q)) ≤ ∑ v, dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (x v)) + 1 := by
  filter_upwards [Arithmetic.AbsCast.sumLeD hA h₀ 5 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.logLeSubm2 h₀ C₁,
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.lamBd2]
    with s hSLeUniv hdvd ⟨_, _, _, anti⟩ ⟨ht, htlAux, hLamEqDivEqMulInv⟩ 𝒮 k z R Q hf hz hQ hk hR diffExp hD
  have hl : 2 ≤ s.lam := ht.trans htlAux
  have sumR : ((dExtIff z R hf hz).sumR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (dExtIff z R hf hz).sumR = k * R := by simp [BinFm.Data.sumR, dExtIff, dAux]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := hSLeUniv (dExtIff z R hf hz) (sumR.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk diffExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    let D := dAux (M := (A.res p.1).M) (injGtOnePt _ p.1 hkp) (fun v => A.reduceFil p.1 (z v)) R
      fun v => AGG.suppRes _ (hz v)
    have off : D.saMvP ((Q : ℤ), (1 : ℤ)) := dAux3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := distBd21 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.tiA 5 ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((dExtIff z R hf hz).H : ℝ) * (dExtIff z R hf hz).sumR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end
end
end
/- P.M75260 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg
structure LogScale (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  logBd7 : Real.log J ≤ t
  hJBound : 20 ≤ J
  hBBd2 : 20 ≤ b
  hPowBd14 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  hPowLeJ_4 : t ^ C ≤ J
  hPowLeJ_3 : t ^ (10 * (b + 30)) ≤ J
structure PairUpper {A : AGG} (d : ArakDeg A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.NumMap c₀
  containsSpecialLinearLog : LogScale n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  log11 : PrimesResErr d b C J (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) ζ
  comapSm3 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    PPM.SideWindows.PrNeZeroSide (srMem J) (cardLI (1 / 2) (srMem J) (Real.log J ^ b)) (lePrimes b J) (ζ' P) (ζ P)
namespace PairUpper
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
def t (W : PairUpper d n) : ℝ := Real.log W.J
def Λ (W : PairUpper d n) : Finset ℝ := cardLI (1 / 2) (srMem W.J) (Real.log W.J ^ W.b)
end PairUpper
def pSL : ℝ := 10 ^ 30
def facBd {A : AGG} (d : ArakDeg A) (n : ℕ) : Filter (PairUpper d n) := Filter.principal {W | pSL ≤ W.t}
class Bd (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w
end Arithmetic.E
end
end
