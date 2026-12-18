import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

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

/- P.M74104 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open MeasureTheory
open scoped Pointwise
namespace Arithmetic.AllDegreesForm
section vAddInvariantMeasure
variable {E : Type*} [NormedAddCommGroup E] {L L' : Submodule ℤ E}
/-- 由AddSubgroup.comap构造addSubgroupAux_45。 -/
private abbrev addSubgroupAux_45 (L L' : Submodule ℤ E) : AddSubgroup L :=
  AddSubgroup.comap L.subtype.toAddMonoidHom L'.toAddSubgroup
/-- 逐点定义addSubgroupOfAux。 -/
private noncomputable def addSubgroupOfAux (h : L' ≤ L) : (L ⧸ addSubgroupAux_45 L L') × L' ≃ L :=
  Equiv.ofBijective (fun p => p.1.out + ⟨p.2, h p.2.2⟩) (by
    constructor
    · rintro ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ heq
      have hq : q₁ = q₂ := by
        have key : ∀ (q : L ⧸ addSubgroupAux_45 L L') (m : L'),
            (QuotientAddGroup.mk (q.out + ⟨m, h m.2⟩) : L ⧸ addSubgroupAux_45 L L') = q := by
          intro q m
          rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq]
          simp
        rw [← key q₁ m₁, ← key q₂ m₂]
        exact congrArg _ heq
      subst hq
      have := add_left_cancel heq
      have hm : (m₁ : E) = m₂ := congrArg (fun x : L => (x : E)) this
      exact Prod.ext rfl (Subtype.ext hm)
    · intro l
      refine ⟨(QuotientAddGroup.mk l, ⟨((-(QuotientAddGroup.mk l : L ⧸ addSubgroupAux_45 L L').out + l : L) :
          E), ?_⟩), ?_⟩
      · have := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq'
            (QuotientAddGroup.mk l : L ⧸ addSubgroupAux_45 L L'))
        simpa using this
      · apply Subtype.ext
        simp)
/-- 由定义得addSubgroupOfAux恒等式。 -/
private theorem outEq_2 (h : L' ≤ L) (p : (L ⧸ addSubgroupAux_45 L L') × L') :
    ((addSubgroupOfAux h p : L) : E) = ((p.1.out : L) : E) + p.2 := rfl
/-- 逐点验证和式恒等式。 -/
private theorem interEqAddSubgroup [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] (h : L' ≤ L) {F G : Set E}
        (hF : IsAddFundamentalDomain L F μ)
    (hG : IsAddFundamentalDomain L' G μ) {A : Set E} (hA : ∀ l : L, l +ᵥ A = A) :
    μ (A ∩ G) = ∑' _q : L ⧸ addSubgroupAux_45 L L', μ (A ∩ F) := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  have : VAddInvariantMeasure L' E μ := (inferInstance : VAddInvariantMeasure L'.toAddSubgroup E μ)
  rw [hF.measure_eq_tsum]
  have h1 : ∀ l : L, (l +ᵥ (A ∩ G)) ∩ F = (A ∩ F) ∩ (l +ᵥ G) := by
    intro l
    rw [Set.vadd_set_inter, hA l]
    ext x; simp only [Set.mem_inter_iff]; tauto
  simp_rw [h1]
  rw [← (addSubgroupOfAux h).tsum_eq, tsum_prod']
  congr 1
  funext q
  rw [(hG.vadd_of_comm ((q.out : L) : E)).measure_eq_tsum' (A ∩ F)]
  congr 1
  funext m
  congr 2
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, vadd_eq_add, outEq_2]
  rw [show -(((q.out : L) : E) + m) + x = -((q.out : L) : E) + (-(m : E) + x) by abel]
end vAddInvariantMeasure
/-- 用外延性验证乘积的上界。 -/
theorem addLeMul_11 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {L L' : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L']
        [IsZLattice ℝ L']
    (h : L' ≤ L) {F G : Set E} (hF : IsAddFundamentalDomain L F μ)
    (hG : IsAddFundamentalDomain L' G μ)
    (T : Set E) :
    μ ({y | ∃ l ∈ L, y + l ∈ T} ∩ G) * μ F ≤ μ T * μ G := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  set P : Set E := {y | ∃ l ∈ L, y + l ∈ T} with hPdef
  have hP : ∀ l : L, l +ᵥ P = P := by
    intro l
    ext y
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, hPdef, Set.mem_ofPred_eq, Submodule.vadd_def,
        vadd_eq_add]
    constructor
    · rintro ⟨m, hm, hMulLeT⟩
      exact ⟨-(l : E) + m, L.add_mem (L.neg_mem l.2) hm, by convert hMulLeT using 1; abel⟩
    · rintro ⟨m, hm, hMulLeT⟩
      exact ⟨(l : E) + m, L.add_mem l.2 hm, by convert hMulLeT using 1; abel⟩
  have hU : ∀ l : L, l +ᵥ (Set.univ : Set E) = Set.univ := fun l => Set.vadd_set_univ
  have overAux_24 : μ (P ∩ F) ≤ μ T := by
    rw [hF.measure_eq_tsum T]
    calc μ (P ∩ F) ≤ μ (⋃ l : L, (l +ᵥ T) ∩ F) := by
          apply measure_mono
          rintro y ⟨⟨m, hm, hMulLeT⟩, nonnegativeGt⟩
          refine Set.mem_iUnion.mpr ⟨-⟨m, hm⟩, ?_, nonnegativeGt⟩
          rw [Set.mem_vadd_set_iff_neg_vadd_mem]
          simpa [Submodule.vadd_def, add_comm] using hMulLeT
      _ ≤ ∑' l : L, μ ((l +ᵥ T) ∩ F) := measure_iUnion_le _
  calc μ (P ∩ G) * μ F = ∑' _q : L ⧸ addSubgroupAux_45 L L', μ (P ∩ F) * μ F := by
        rw [interEqAddSubgroup h hF hG hP, ENNReal.tsum_mul_right]
    _ ≤ ∑' _q : L ⧸ addSubgroupAux_45 L L', μ T * μ F := by gcongr
    _ = μ T * μ G := by
        rw [← Set.univ_inter G, interEqAddSubgroup h hF hG hU, ENNReal.tsum_mul_left]
        simp
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 用外延性验证LinearMap.det恒等式。 -/
private theorem linearMapEqNorm (c : ℂ) :
    LinearMap.det (LinearMap.mulRight ℝ c) = ‖c‖ ^ 2 := by
  have h : LinearMap.mulRight ℝ c = Algebra.lmul ℝ ℂ c := by
    ext x
    simp [mul_comm]
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
/-- 用外延性验证LinearMap.mulRight恒等式。 -/
private theorem linearMapEq_25 {F : Type*} [Field F] (y : mixedSpace F) :
    LinearMap.mulRight ℝ y =
      LinearMap.prodMap
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.1 w)).comp (LinearMap.proj w))
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.2 w)).comp (LinearMap.proj w)) :=
  LinearMap.ext fun _ => rfl
/-- 改写后证明LinearMap.det恒等式。 -/
private theorem linearMapDet {F : Type*} [Field F] [NumberField F] (y : mixedSpace F) :
    |LinearMap.det (LinearMap.mulRight ℝ y)| = mixedEmbedding.norm y := by
  rw [linearMapEq_25, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi,
    mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  simp only [LinearMap.det_mulRight, linearMapEqNorm, abs_mul, Finset.abs_prod, abs_pow,
    abs_norm, mult_isReal, mult_isComplex, pow_one]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isComplex w.2]
/-- 改写后证明乘积恒等式。 -/
theorem volumeEq_3 {F : Type*} [Field F] [NumberField F] {y : mixedSpace F}
    (hy : mixedEmbedding.norm y ≠ 0) (s : Set (mixedSpace F)) :
    volume ((· * y) ⁻¹' s) * ENNReal.ofReal (mixedEmbedding.norm y) = volume s := by
  have hdetAux : LinearMap.det (LinearMap.mulRight ℝ y) ≠ 0 := by
    rw [← abs_ne_zero, linearMapDet]
    exact hy
  have hpos : 0 < mixedEmbedding.norm y := lt_of_le_of_ne (mixedEmbedding.norm_nonneg y) hy.symm
  have h := MeasureTheory.Measure.addHaar_preimage_linearMap volume hdetAux s
  rw [abs_inv, linearMapDet] at h
  change volume ((LinearMap.mulRight ℝ y) ⁻¹' s) * _ = _
  rw [h, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hy,
    ENNReal.ofReal_one, one_mul]
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 清分母后证明绝对范数的上界。 -/
theorem volumeBound_4 {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {a : F} (haI : a ∈ I) (ha : a ≠ 0)
    {s : Set (mixedSpace F)} :
    volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩ fundamentalDomain
        (latticeBasis F)) *
      ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) ≤ volume s := by
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ a⁻¹ * I with hJdef
  have hJA : J ≠ 0 := mul_ne_zero (by simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha) hI
  set U : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 J hJA with hUdef
  set L := mixedEmbedding.idealLattice F U
  set L' : Submodule ℤ (mixedSpace F) := Submodule.span ℤ (Set.range (latticeBasis F))
  set T : Set (mixedSpace F) := (· * mixedEmbedding F a) ⁻¹' s with hTdef
  have hlength : L' ≤ L := by
    intro x hx
    rw [mem_span_latticeBasis] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [mem_idealLattice]
    refine ⟨(r : F), ?_, rfl⟩
    have hra : (r : F) * a ∈ I := by
      have := Submodule.smul_mem (I : Submodule (𝓞 F) F) r haI
      rwa [Algebra.smul_def] at this
    have := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hra
    rwa [show a⁻¹ * ((r : F) * a) = r by field_simp] at this
  have hsub : {x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ⊆
      {y | ∃ l ∈ L, y + l ∈ T} := by
    rintro x ⟨b, hb, hbs⟩
    refine ⟨mixedEmbedding F (a⁻¹ * b), ?_, ?_⟩
    · rw [mem_idealLattice]
      exact ⟨a⁻¹ * b, FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hb, rfl⟩
    · simp only [hTdef, Set.mem_preimage, add_mul, ← map_mul]
      rwa [show a⁻¹ * b * a = b by field_simp, add_comm]
  have hG := ZSpan.isAddFundamentalDomain (latticeBasis F) volume
  have finiteDimensionalAux_43 := fundamentalDomain_idealLattice F U
  have key := addLeMul_11 volume hlength finiteDimensionalAux_43 hG T
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis] at key
  have hvol := volumeEq_3 (y := mixedEmbedding F a) (by simpa using ha) s
  have hJn : (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * mixedEmbedding.norm
      (mixedEmbedding F a) =
      (FractionalIdeal.absNorm I : ℚ) := by
    rw [norm_eq_norm, hUdef, Units.val_mk0, hJdef, map_mul, FractionalIdeal.absNorm_span_singleton]
    have h1 : |Algebra.norm ℚ a⁻¹| * |Algebra.norm ℚ a| = 1 := by
      rw [← abs_mul, ← map_mul, inv_mul_cancel₀ ha, map_one, abs_one]
    have h1Core : |(Algebra.norm ℚ a⁻¹ : ℝ)| * |(Algebra.norm ℚ a : ℝ)| = 1 := by exact_mod_cast h1
    push_cast
    linear_combination ((FractionalIdeal.absNorm I : ℚ) : ℝ) * h1Core
  have hg0 : volume (fundamentalDomain (latticeBasis F)) ≠ 0 := by
    rw [volume_fundamentalDomain_latticeBasis]; simp [discr_ne_zero]
  have hgt : volume (fundamentalDomain (latticeBasis F)) ≠ ⊤ := by
    rw [volume_fundamentalDomain_latticeBasis]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.coe_ne_top
  have hnn : 0 ≤ (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) :=
    Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
  set g := volume (fundamentalDomain (latticeBasis F))
  suffices H : volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩
      fundamentalDomain (latticeBasis F)) * ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * g ≤
          volume s * g by
    calc _ = _ * g * g⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
      _ ≤ volume s * g * g⁻¹ := by gcongr
      _ = volume s := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
  calc _ = volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩
          fundamentalDomain (latticeBasis F)) *
          (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) *
          ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        rw [← hJn, ENNReal.ofReal_mul hnn]; ring
    _ ≤ volume ({y | ∃ l ∈ L, y + l ∈ T} ∩ fundamentalDomain (latticeBasis F)) *
          (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) *
          ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ ≤ volume T * g * ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ = volume s * g := by
        rw [← hvol]; ring
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
open Filter Topology Pointwise
/-- 改写后证明convexBodyLT恒等式。 -/
theorem convexBodyLTEqMetric {F : Type*} [Field F] [NumberField F] {r : ℝ≥0} (hr : 0 < r) :
    convexBodyLT F (fun _ => r) = Metric.ball 0 (r : ℝ) := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same, ball_pi _ (by exact_mod_cast hr),
    ball_pi _ (by exact_mod_cast hr)]
  rfl
/-- 清分母后证明所需的R₀存在。 -/
theorem infinitePlaceGe {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) : ∃ R₀ : ℝ, ∀ R ≥ R₀,
    {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.Finite ∧
    ({a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.ncard : ℝ≥0∞) *
      (ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * volume
          (fundamentalDomain (latticeBasis F))) ≤
      2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
  set J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 I hI
  set b := fractionalIdealLatticeBasis F J
  set D := fundamentalDomain b
  have hvol : volume D = ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) *
      volume (fundamentalDomain (latticeBasis F)) := by
    have := volume_fundamentalDomain_fractionalIdealLatticeBasis F J
    simp only [J, Units.val_mk0] at this
    exact this
  obtain ⟨c, hc0, hComputableGt⟩ := (fundamentalDomain_isBounded b).subset_ball_lt 0 0
  have hlim : Tendsto (fun R : ℝ => (1 + c / R) ^ finrank ℚ F) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add this).pow (finrank ℚ F)
  have htRank : ∀ᶠ R in atTop, (1 + c / R) ^ finrank ℚ F ≤ 2 ∧ 1 ≤ R :=
    (hlim.eventually (ge_mem_nhds one_lt_two)).and (eventually_ge_atTop 1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp htRank
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨h2, hR1⟩ := hR₀ R hR
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  set S := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}
  have hmem : ∀ a ∈ S, mixedEmbedding F a ∈
      Metric.ball 0 R ∩ (Submodule.span ℤ (Set.range b) : Set (mixedSpace F)) := by
    rintro a ⟨haI, haw⟩
    refine ⟨?_, ?_⟩
    · have := (convexBodyLT_mem F (fun _ => R.toNNReal)).mpr
        (by simpa [Real.coe_toNNReal _ hIdealEqPosOfNeZero.le] using haw)
      rwa [convexBodyLTEqMetric (by simpa using hIdealEqPosOfNeZero), Real.coe_toNNReal _ hIdealEqPosOfNeZero.le] at this
    · exact (mem_span_fractionalIdealLatticeBasis F J).mpr ⟨a, by simpa [J] using haI, rfl⟩
  have hMetricBall_2 : (Metric.ball (0 : mixedSpace F) R ∩
      (Submodule.span ℤ (Set.range b) : Set (mixedSpace F))).Finite :=
    setFinite_inter b Metric.isBounded_ball
  have hS : S.Finite := (hMetricBall_2.preimage (mixedEmbedding_injective F).injOn).subset hmem
  refine ⟨hS, ?_⟩
  set P := hS.toFinset.image (mixedEmbedding F)
  have hcard : (S.ncard : ℝ≥0∞) = P.card := by
    rw [Finset.card_image_of_injective _ (mixedEmbedding_injective F),
      Set.ncard_eq_toFinset_card _ hS]
  have hP : ∀ p ∈ P, p ∈ Metric.ball (0 : mixedSpace F) R ∧
      p ∈ Submodule.span ℤ (Set.range b) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hmem a (hS.mem_toFinset.mp ha)
  have hdisj : (P : Set (mixedSpace F)).PairwiseDisjoint (fun p => p +ᵥ D) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    apply hpq
    have hfx : fract b (p + x) = x := by
      rw [fract_zSpan_add b x (hP p hp).2, (fract_eq_self (b := b)).mpr hx]
    have hfy : fract b (q + y) = y := by
      rw [fract_zSpan_add b y (hP q hq).2, (fract_eq_self (b := b)).mpr hy]
    simp only [vadd_eq_add] at hxy
    have hxy' : x = y := by rw [← hfx, ← hfy, hxy]
    subst hxy'
    exact (add_right_cancel hxy).symm
  have hsub : (⋃ p ∈ P, p +ᵥ D) ⊆ Metric.ball (0 : mixedSpace F) (R + c) := by
    simp only [Set.iUnion_subset_iff]
    rintro p hp _ ⟨x, hx, rfl⟩
    have h1 := (hP p hp).1
    have h3 := hComputableGt hx
    rw [Metric.mem_ball, dist_zero_right] at h1 h3 ⊢
    simp only [vadd_eq_add]
    exact (norm_add_le p x).trans_lt (add_lt_add h1 h3)
  have hD : MeasurableSet D := fundamentalDomain_measurableSet b
  have hsum : volume (⋃ p ∈ P, p +ᵥ D) = P.card * volume D := by
    rw [measure_biUnion_finset hdisj (fun p _ => hD.const_vadd p)]
    simp [measure_vadd]
  have houseCoeff : 0 < R + c := by linarith
  have hball : volume (Metric.ball (0 : mixedSpace F) (R + c)) =
      convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := by
    rw [← Real.coe_toNNReal _ houseCoeff.le, ← convexBodyLTEqMetric (by simpa using houseCoeff),
      convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal]
  have hRealEqTrue : (R + c) ^ finrank ℚ F ≤ 2 * R ^ finrank ℚ F := by
    have : R + c = R * (1 + c / R) := by field_simp
    rw [this, mul_pow, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [← hvol, hcard, ← hsum]
  calc volume (⋃ p ∈ P, p +ᵥ D) ≤ volume (Metric.ball (0 : mixedSpace F) (R + c)) :=
        measure_mono hsub
    _ = convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := hball
    _ ≤ 2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
      rw [← ENNReal.ofReal_pow houseCoeff.le, ← ENNReal.ofReal_pow hIdealEqPosOfNeZero.le, mul_comm (2 : ℝ≥0∞),
        mul_assoc]
      gcongr
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hRealEqTrue
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 由多项式不等式推出幂的上界。 -/
theorem convexBodyLTFactorLtFinrank (F : Type*) [Field F] [NumberField F] :
    4 * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ nrComplexPlaces F < 36 ^ finrank ℚ F := by
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← card_add_two_mul_card_eq_rank] at hd ⊢
  set r₁ := nrRealPlaces F
  set r₂ := nrComplexPlaces F
  have hr : 1 ≤ r₁ + r₂ := by omega
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h1 : (4 : ℝ) * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ r₂ ≤ 4 * (4 ^ r₁ * 40 ^ r₂) := by
    have : (convexBodyLTFactor F : ℝ) = 2 ^ r₁ * Real.pi ^ r₂ := by
      simp [convexBodyLTFactor, r₁, r₂]
    rw [this, mul_pow, ← pow_mul, ← pow_mul, mul_comm r₁ 2, mul_comm r₂ 2, pow_mul, pow_mul,
        mul_assoc,
      mul_assoc]
    gcongr
    · norm_num
    · rw [← mul_pow]
      gcongr
      nlinarith
  have h2 : (9 : ℝ) ≤ 9 ^ r₁ * 32 ^ r₂ := by
    calc (9 : ℝ) ≤ 9 ^ (r₁ + r₂) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hr
      _ = 9 ^ r₁ * 9 ^ r₂ := pow_add _ _ _
      _ ≤ 9 ^ r₁ * 32 ^ r₂ := by gcongr; norm_num
  have h3 : (36 : ℝ) ^ (r₁ + 2 * r₂) ≥ (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
    rw [pow_add, pow_mul]
    calc (36 : ℝ) ^ r₁ * (36 ^ 2) ^ r₂ ≥ 36 ^ r₁ * 1280 ^ r₂ := by gcongr; norm_num
      _ = (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
        rw [show (36 : ℝ) = 4 * 9 by norm_num, show (1280 : ℝ) = 40 * 32 by norm_num, mul_pow,
                                                                              mul_pow]; ring
  have h4 : (0 : ℝ) < 4 ^ r₁ * 40 ^ r₂ := by positivity
  nlinarith
end Arithmetic.AllDegreesForm
end
end

/- P.M56225 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
variable {F : Type*} [Field F] [NumberField F]
/-- 用幂运算定义mixedSpaceAux。 -/
def mixedSpaceAux (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F <
      √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}
/-- 改写后证明属于Metric.ball。 -/
private theorem metricIffInfinitePlace {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp
/-- 改写后证明volume恒等式。 -/
private theorem volumeEqConvexBodyLTFactor {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) =
      convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convexBodyLTEqMetric (by simpa using hr),
    convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]
set_option maxHeartbeats 1200000 in
/-- 以混合嵌入的球体积估计格点邻域，选取一致有效的小半径。 -/
theorem volumeBound_3 {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 * volume (mixedSpaceAux I ε ∩ fundamentalDomain (latticeBasis F)) <
        volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with denAux_14
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 :=
        fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with derivAux_4
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with faAux_2
  have hρ : 0 < ρ := by positivity
  have hasCompactSupportAux_7 : (6 * ρ) ^ d = K := by
    rw [faAux_2, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := infinitePlaceGe hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε hMulLeOfLeOneLeftEq => ?_⟩
  set R : ℝ := ρ / ε with maxAux_118
  have hIdealEqPosOfNeZero : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp hMulLeOfLeOneLeftEq
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, hcountA⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with toFinsetAux_2
  have hInvAntiEq_2 : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with maxAux_117
  set hAddEq_13 := fundamentalDomain (latticeBasis F) with fundamentalDomainLatticeBasis
  set T := hfin.toFinset.erase 0 with hSubmatrixSucc
  have hsub : mixedSpaceAux I ε ∩ hAddEq_13 ⊆
      ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13) := by
    rintro x ⟨⟨a, haI, ha0, b, hbICore, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧
        normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← derivAux_4, ← hasCompactSupportAux_7] at h
      have h6Aux := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩,
      ⟨b, hbICore, ?_⟩, hxF⟩
    · rw [maxAux_118, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [metricIffInfinitePlace]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (mixedSpaceAux I ε ∩ hAddEq_13) with hMulEqUnits
  have hstepA : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13)) *
            ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13) *
            ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, haAAux⟩ := Finset.mem_erase.mp ha
          exact volumeBound_4 hI (hfin.mem_toFinset.mp haAAux).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with submAux_696
  have hmainA : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddEq_13) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddEq_13)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume hAddEq_13) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume hAddEq_13)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [maxAux_117, volumeEqConvexBodyLTFactor hInvAntiEq_2]
  have hVolumeFundamentalDomainLattice := volume_fundamentalDomain_latticeBasis F
  have hVolumeNeFiniteness : volume hAddEq_13 ≠ ⊤ := by rw [fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]; finiteness
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top hVolumeNeFiniteness (measure_mono Set.inter_subset_right)
  set volumeToReal_4 := (volume hAddEq_13).toReal with volumeToReal_5
  have hDetEq : volumeToReal_4 = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [volumeToReal_5, fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  have hMulPosEq_8 : 0 < volumeToReal_4 := by rw [hDetEq]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have hNrComplexPlacesEqDiscr : volumeToReal_4 ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [hDetEq, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have hRealEqTrue := ENNReal.toReal_mono (by finiteness) hmainA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal hInvAntiEq_2.le, ENNReal.toReal_ofReal hIdealEqPosOfNeZero.le, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hRealEqTrue
  rw [← volumeToReal_5] at hRealEqTrue
  set matrixAux_60 := m.toReal with matrixToReal
  have hMultiplicityEqBy : 0 ≤ matrixAux_60 := ENNReal.toReal_nonneg
  have hNNRealEq_7 : ε * ρ * R = ρ ^ 2 := by rw [maxAux_118]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := hasCompactSupportAux_7
    rw [derivAux_4, mul_pow] at this
    have pointsAux_13 : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pointsAux_13, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, hNNRealEq_7, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at hRealEqTrue
  have hnum := convexBodyLTFactorLtFinrank F
  rw [← submAux_696, ← hSubEqD] at hnum
  have hkeyAux : matrixAux_60 * volumeToReal_4 * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have hPowEq_346 : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hRealEqTrue hPowEq_346.le]
  have hCoeffEqLeOfMulLeMulRight : matrixAux_60 * volumeToReal_4 * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| :=
    le_of_mul_le_mul_right hkeyAux (by positivity)
  have hfinalCore : 2 * matrixAux_60 < volumeToReal_4 := by
    have hPowEq_346 : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * matrixAux_60 * volumeToReal_4 * 36 ^ d < volumeToReal_4 * volumeToReal_4 * 36 ^ d := by
      rw [← hNrComplexPlacesEqDiscr] at hCoeffEqLeOfMulLeMulRight
      have hV2 : 0 < volumeToReal_4 ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * matrixAux_60) * (volumeToReal_4 * 36 ^ d) < volumeToReal_4 * (volumeToReal_4 * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have hMulLtN : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) hmtop
  rw [← ENNReal.toReal_lt_toReal hMulLtN hVolumeNeFiniteness, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact hfinalCore
end Arithmetic.AllDegreesForm
end
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 借助单调性证明所需的w存在。 -/
theorem fractionalIdealLeFinrank {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (hb0Aux : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
        w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact hb0Aux ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb0Aux
  set J := I⁻¹ * S with hJA
  have hIJ : I * J = S := by rw [hJA, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have hAddEqCastNonneg : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀,
      FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hAddEqCastNonneg (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, hvAux⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact hvAux w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
end Arithmetic.AllDegreesForm
end
end

/- Q.M32042 -/
/- 按照坐标权重给维特向量加上滤过。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
/-- 取wittVector_8为if v.1 = i then p ^ v.2 else 0。 -/
def wittVector_8 (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i then p ^ v.2 else 0
/-- 按条件分段定义wyA。 -/
def wyA (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
/-- 取finsuppStrictBd为if v = (i, 0) then 1 else 0。 -/
def finsuppStrictBd {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v = (i, 0) then 1 else 0
/-- 取wittVector_10为(v.2 + 1) * p ^ v.2。 -/
def wittVector_10 (p : ℕ) {n : ℕ} (v : V n) : ℕ := (v.2 + 1) * p ^ v.2
/-- 按条件分段定义wittVector_18。 -/
def wittVector_18 (p : ℕ) {n : ℕ} (v : V n) : ℕ := if v.2 = 0 then 1 else v.2 * p ^ v.2
section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}
/-- 按条件分段定义chartA。 -/
def chartA {S : Type*} [CommRing S] (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * wittVec7 p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else wittVec7 p fun j => y (i, j))
/-- 汇集ne、supp等数据。 -/
structure elim2 {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (V n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : V n | v.2 ≤ m}
  deg : PolyH (dep15 p) (n * μ₂) P
  up : ∀ b i, PolyH (wittVector_8 p i) μ₂ (ev k (arActA (B' b) (aevalId p k)) P)
  lo : ∀ b e i0 i, SuppFinsupp (finsuppStrictBd i) μ₁
    (ev k (arActA (B' b) (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P)
  pole : ∀ b e i0, PolyH (wyA p i0) (μ₂ + 2 * T * ∑ i, e i)
    (ev k (arActA (B' b) (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P)
end Witt
section Abstract
variable {σ α k : Type*} [CommRing k]
end Abstract
section Count
/-- 取ProjH为Fin n × Fin (m + 1) → ℕ。 -/
abbrev ProjH (n m : ℕ) := Fin n × Fin (m + 1) → ℕ
/-- 取wt为∑ v, a v * w (v.1, v.2.val)。 -/
def ProjH.wt {n m : ℕ} (w : V n → ℕ) (a : ProjH n m) : ℕ := ∑ v, a v * w (v.1, v.2.val)
open Classical in
/-- 按条件分段定义eNNRealLeMetric。 -/
def eNNRealLeMetric {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) (A : ProjH n m → Prop) : ℝ≥0∞ :=
  ∑' a : ProjH n m, if A a then x ^ a.wt w else 0
end Count
end WVD
end
end

/- Q.M18194 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {σ R : Type*} [CommRing R] {w : σ → ℕ}
namespace WtEqZero
end WtEqZero
open WtEqZero
namespace WtEqZero
end WtEqZero
/-- 改写后证明属于mvP14。 -/
theorem mvPolyIffPolyCond {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvP14 R fun v => (w v : ℤ)).F N ↔ PolyH w N P := by
  rw [mvPIffSupp]
  refine forall₂_congr fun a _ => ?_
  rw [finsupp2, Nat.cast_le]
/-- 改写后证明属于mvP14。 -/
theorem mvPolyIff_3 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvP14 R fun v => -(w v : ℤ)).F (-s) ↔ SuppFinsupp w s P := by
  rw [mvPIffSupp]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]
namespace WtEqZero
end WtEqZero
end WVD
end
end

/- Q.M97701 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']
/-- 分情形证明WittVector.map恒等式。 -/
theorem chartEq (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (chartA p e i0 y i) = chartA p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [chartA, h, wittVec36]
/-- 用外延性验证ev恒等式。 -/
theorem evalId5L {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v hvAux _
    simpa [ev] using wittIffCoeff.1 (h v.1) v.2 (hP hvAux)
end WVD
end
end

/- Q.M54411 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MulSubgroups S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}
namespace ToSum
end ToSum
/-- 由线性关系推出AnalyticAtH。 -/
theorem Coeff3.toI (hm : Monotone Φ.F) (ha : Coeff3 Φ γ m a) : AnalyticAtH Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)
end WVD
end
end

/- Q.M28486 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]
namespace XMemSupportedMemSupported
/-- 逐点定义mvPolyAux_653。 -/
def mvPolyAux_653 (k : Type*) [Field k] (n m : ℕ) : MulSubgroups (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb
/-- 由定义得属于mvPolyAux_653。 -/
theorem mvPolyIffSupported {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (mvPolyAux_653 k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl
/-- 验证Monotone。 -/
theorem monotoneMvPoly_6 (m : ℕ) : Monotone (mvPolyAux_653 k n m).F := fun _ _ _ => le_rfl
/-- 由supported推出属于mvPolyAux_653。 -/
theorem algebraMapMemMvPoly_2 (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (mvPolyAux_653 k n m).F 0 :=
  (supported k _).algebraMap_mem c
/-- 由2推出属于mvPolyAux_653。 -/
theorem mvPolyMembership_41 {m : ℕ} {v : V n} (hvAux : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (mvPolyAux_653 k n m).F x :=
  mvPolyIffSupported.2 (X_mem_supported.2 hvAux)
/-- 分情形证明AnalyticAtH。 -/
theorem mvPolyGt_19 (m : ℕ) (i : Fin n) :
    AnalyticAtH (mvPolyAux_653 k n m) 0 m (wittVec7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_true]
    exact (mvPolyAux_653 k n m).one |> fun h1 => by simpa using h1
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_false]
    exact mvPolyMembership_41 hj _
/-- 化简后证明AnalyticAtH。 -/
theorem mvPolyChart_3 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    AnalyticAtH (mvPolyAux_653 k n m) 0 m (chartA p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : AnalyticAtH (mvPolyAux_653 k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    AnalyticAtH.lamVec (mvPolyMembership_41 (Nat.zero_le m) 0)
  have h2 := AnalyticAtH.pow (mvPolyGt_19 (p := p) (k := k) m i0) (e i)
  have h3 : AnalyticAtH (mvPolyAux_653 k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtH.ackMem
    · exact mvPolyGt_19 m i
  have := AnalyticAtH.mul (AnalyticAtH.mul h1 h2) h3
  simpa [chartA] using this
end XMemSupportedMemSupported
open XMemSupportedMemSupported in
/-- 化简后证明属于supported。 -/
theorem arithActionMemSupported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (arActA B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, AnalyticAtH (mvPolyAux_653 k n m) 0 m (z i) := fun i j hj => mvPolyIffSupported.2 (hz i j hj)
  have hact := fun i => AnalyticAtH.arActA (algebraMapMemMvPoly_2 m) B hz' i
  have : ev k (arActA B z) P ∈ (mvPolyAux_653 k n m).F 0 := by
    refine MulSubgroups.mvPLeSupp (mvPolyAux_653 k n m) (monotoneMvPoly_6 m) (algebraMapMemMvPoly_2 m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v hvAux
      have hv2Core : v.2 ≤ m := (mem_supported.1 hP) hvAux
      exact mvPolyIffSupported.2 (mvPolyIffSupported.1 (hact v.1 v.2 hv2Core))
    · intro a _; simp [Finsupp.weight_apply]
  exact mvPolyIffSupported.1 this
/-- 化简后证明属于supported。 -/
theorem aevalEqMemSupported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (aevalId p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk]
  exact X_mem_supported.2 hj
open XMemSupportedMemSupported in
/-- 由hj推出属于supported。 -/
theorem mvPolyMemSupported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (chartA p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  mvPolyIffSupported.1 (mvPolyChart_3 m e i0 i j hj)
namespace XMemSupportedMemSupported
variable {s : ℕ}
/-- 整理多项式得属于Φ.F。 -/
theorem arithActionMembership_14 (Φ : MulSubgroups (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, Coeff3 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : PolyH (wittVector_10 p) s P) :
    ev k (arActA B z) P ∈ Φ.F s := by
  refine MulSubgroups.mvPLeSupp Φ hm hk (fun v => (wittVector_10 p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := Coeff3.arActA hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [wittVector_10]; push_cast; ring
  · intro a ha
    rw [finsupp2 (w := wittVector_10 p)]
    exact_mod_cast hP a ha
/-- 改写后证明属于mvP14。 -/
theorem algebraMapMemMvPoly (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvP14 k u).F 0 := by
  rw [algebraMap_eq]; exact mvPMem u c
/-- 分情形证明Coeff3。 -/
theorem mvPolyGtWittVector_4 (m : ℕ) (i : Fin n) :
    Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 0 m
      (wittVec7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVec7, WittVector.coeff_mk, ite_true]
    simpa using (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)).one
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_false]
    convert mvPMem2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, j) using 2
    simp [wittVector_18, h]
/-- 化简后证明Coeff3。 -/
theorem mvPolyChart_4 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (chartA p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := monotoneMvP (R := k) fun v : V n => (wittVector_18 p v : ℤ)
  have h1 : Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtH.toR hm (AnalyticAtH.lamVec ?_)
    convert mvPMem2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, 0) using 2
    simp [wittVector_18]
  have h2 := Coeff3.pow hm (mvPolyGtWittVector_4 (p := p) (k := k) m i0) (e i)
  have h3 : Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtH.toR hm AnalyticAtH.ackMem
    · exact mvPolyGtWittVector_4 m i
  have := Coeff3.mul hm (Coeff3.mul hm h1 h2) h3
  simpa [chartA] using this
/-- 分情形证明AnalyticAtH。 -/
theorem mvPolyGtWittVector (m : ℕ) (i i1A : Fin n) :
    AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) 0 m
      (wittVec7 p fun j => (X (i1A, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVec7, WittVector.coeff_mk, ite_true]
    simpa using (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)).one
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_false]
    convert mvPMem2 (R := k) (fun v : V n => -(finsuppStrictBd i v : ℤ)) (i1A, j) using 2
    simp [finsuppStrictBd, h]
/-- 分情形证明AnalyticAtH。 -/
theorem mvPolyChart_2 (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) (if i' = i then -1 else 0) m
      (chartA p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtH.lamVec ?_
    convert mvPMem2 (R := k) (fun v : V n => -(finsuppStrictBd i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [finsuppStrictBd, h]
  have h2 := AnalyticAtH.pow (mvPolyGtWittVector (p := p) (k := k) m i i0) (e i')
  have h3 : AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i', j)) := by
    split_ifs
    · exact AnalyticAtH.ackMem
    · exact mvPolyGtWittVector m i i'
  have := AnalyticAtH.mul (AnalyticAtH.mul h1 h2) h3
  simpa [chartA] using this
end XMemSupportedMemSupported
open XMemSupportedMemSupported in
/-- 整理多项式得PolyH。 -/
theorem polynomialCondArith_3 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : PolyH (wittVector_10 p) s P) : PolyH (wittVector_10 p) s (ev k (arActA B (aevalId p k)) P) := by
  have hz : ∀ i m, Coeff3 (mvP14 k fun v : V n => (wittVector_10 p v : ℤ)) 1 m (aevalId p k i) := by
    intro i m j _
    simp only [aevalId, WittVector.coeff_mk]
    convert mvPMem2 (R := k) (fun v : V n => (wittVector_10 p v : ℤ)) (i, j) using 2
    simp only [wittVector_10]; push_cast; ring
  exact mvPolyIffPolyCond.1 (arithActionMembership_14 _ (monotoneMvP _) (algebraMapMemMvPoly _) B _ hz hP)
open XMemSupportedMemSupported in
/-- 由1推出PolyH。 -/
theorem polynomialCondArith_4 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : PolyH (wittVector_10 p) s P) :
    PolyH (wittVector_18 p) s (ev k (arActA B (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  mvPolyIffPolyCond.1 (arithActionMembership_14 _ (monotoneMvP _) (algebraMapMemMvPoly _) B _
    (fun i m => mvPolyChart_4 m e i0 i) hP)
open XMemSupportedMemSupported in
/-- 分情形证明SuppFinsupp。 -/
theorem arithActionChart (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : SuppFinsupp (wittVector_8 p i) μ (ev k (arActA B (aevalId p k)) P)) :
    SuppFinsupp (finsuppStrictBd i) μ (ev k (arActA B (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := chartA p e i0 (X : V n → MvPolynomial (V n) k) with ratFunc_83
  have heq : ev k (arActA B z) P = ev k z (ev k (arActA B (aevalId p k)) P) := by
    rw [sfE]; simp only [wittEqAct, wittEqEval2]
  rw [heq]
  refine mvPolyIff_3.1 ?_
  refine MulSubgroups.mvPLeSupp _ (monotoneMvP _) (algebraMapMemMvPoly _) (fun v => -(wittVector_8 p i v : ℤ)) _ (-μ) _ ?_
    (mvPIffSupp.1 (mvPolyIff_3.2 hP))
  intro v _
  have := mvPolyChart_2 (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [wittVector_8, h]
end WVD
end
end

/- Q.M15210 -/
/- 按照坐标权重给维特向量加上滤过。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MatZeroLocus
/-- 用归纳法证明乘积恒等式。 -/
theorem prodEq_69 (n : ℕ) (r : Fin n → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℕ)).tsum_eq, tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => r j.succ), ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]
/-- 化简后证明属于Finset.range。 -/
theorem rangeBound_23 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α : ℕ) :
    ∑ i ∈ Finset.range α, t ^ i ≤ α := by
  have : ∀ i ∈ Finset.range α, t ^ i ≤ 1 := fun i _ => pow_le_one₀ h0 h1
  have h := Finset.sum_le_card_nsmul _ _ _ this
  simpa [nsmul_eq_mul] using h
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_581 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α β : ℕ) :
    (β : ℝ) * t ^ β * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have ha := rangeBound_23 t h0 h1 α
  have hb := powLeRange3 t h0 h1 β
  have h2 : 0 ≤ 1 - t := by linarith
  have h3 : 0 ≤ (β : ℝ) * t ^ β := by positivity
  have h4 : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg h3 h2),
    mul_le_mul_of_nonneg_left hb (mul_nonneg h4 h2)]
/-- 改写后证明幂恒等式。 -/
theorem powEqReal {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) : x ^ k = ENNReal.ofReal (x.toReal ^ k) := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxt]
end MatZeroLocus
open MatZeroLocus
/-- 逐点验证乘积恒等式。 -/
theorem prodEq_9 {ι : Type*} [Fintype ι] (r : ι → ℝ≥0∞) :
    ∑' a : ι → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  classical
  set e := Fintype.equivFin ι
  have h := prodEq_69 (Fintype.card ι) (fun j => r (e.symm j))
  rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).symm.tsum_eq]
  have h2 : ∏ v, (1 - r v)⁻¹ = ∏ j, (1 - r (e.symm j))⁻¹ :=
    Fintype.prod_equiv e _ _ (fun v => by simp)
  rw [h2, ← h]
  congr 1; funext c
  exact Fintype.prod_equiv e _ _ (fun v => by simp [Equiv.arrowCongr])
/-- 逐点验证eNNRealLeMetric恒等式。 -/
theorem prodEqIfTrue {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) :
    eNNRealLeMetric (m := m) x w (fun _ => True) = ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ := by
  rw [← prodEq_9]
  simp only [eNNRealLeMetric, ite_true, ProjH.wt]
  congr 1; funext a
  rw [← Finset.prod_pow_eq_pow_sum]
  congr 1; funext v
  rw [← pow_mul, mul_comm]
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_117 {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (β : ℝ≥0∞) * x ^ β * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have ht0Aux : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have ht1Aux := toRealLtOne hx
  rw [powEqReal2 hx hβ, powEqReal2 hx hα, powEqReal hx, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (α : ℕ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := by have := pow_lt_one₀ ht0Aux ht1Aux hβ.ne'; linarith
  have ha : 0 < 1 - x.toReal ^ α := by have := pow_lt_one₀ ht0Aux ht1Aux hα.ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact powBoundAux_581 _ ht0Aux ht1Aux.le α β
/-- 用归纳法证明乘积的上界。 -/
theorem addGeMul {n m p T l : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x ^ T = 2⁻¹)
    (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (i : Fin n) :
    ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) ≤
      2 * 2 ^ l * eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) := by
  classical
  have hT0Aux : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    have h1 := one_le_pow₀ (n := T) h
    rw [hx] at h1
    exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)))
  have step1A : eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) ≤
      2 ^ l * eNNRealLeMetric (m := m) x (fun v => wittVector_10 p v + wittVector_8 p i v) (fun _ => True) := by
    simp only [eNNRealLeMetric, ite_true]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    split_ifs with h
    · have hwt : a.wt (fun v => wittVector_10 p v + wittVector_8 p i v) = a.wt (wittVector_10 p) + a.wt (wittVector_8 p i) := by
        simp only [ProjH.wt, mul_add, Finset.sum_add_distrib]
      have honeA : (1 : ℝ≥0∞) ≤ x ^ a.wt (wittVector_8 p i) * 2 ^ l := by
        calc (1 : ℝ≥0∞) = x ^ (l * T) * 2 ^ l := by
              rw [mul_comm l T, pow_mul, hx, ← ENNReal.inv_pow,
                ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
                  (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
          _ ≤ x ^ a.wt (wittVector_8 p i) * 2 ^ l :=
              mul_le_mul_left (pow_le_pow_of_le_one zero_le hx1.le h.le) _
      calc x ^ a.wt (wittVector_10 p) = x ^ a.wt (wittVector_10 p) * 1 := (mul_one _).symm
        _ ≤ x ^ a.wt (wittVector_10 p) * (x ^ a.wt (wittVector_8 p i) * 2 ^ l) := by gcongr
        _ = 2 ^ l * x ^ a.wt (fun v => wittVector_10 p v + wittVector_8 p i v) := by rw [hwt, pow_add]; ring
    · exact zero_le
  have hf : ∀ v : Fin n × Fin (m + 1),
      ((if v.1 = i then v.2.val + 2 else 1 : ℕ) : ℝ≥0∞) *
        x ^ (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) *
        (1 - x ^ (wittVector_10 p (v.1, v.2.val) + wittVector_8 p i (v.1, v.2.val)))⁻¹ ≤
      ((if v.1 = i then v.2.val + 1 else 1 : ℕ) : ℝ≥0∞) * (1 - x ^ wittVector_10 p (v.1, v.2.val))⁻¹ := by
    rintro ⟨i', j⟩
    by_cases hi : i' = i
    · subst hi
      simp only [wittVector_10, wittVector_8, ↓reduceIte]
      have hpj : 0 < p ^ (j : ℕ) := pow_pos hp _
      have hg := powBoundAux_117 hx1 (α := (j + 1) * p ^ (j : ℕ)) (β := (j + 2) * p ^ (j : ℕ))
        (by positivity) (by positivity)
      have heq : (j.val + 1) * p ^ j.val + p ^ j.val = (j.val + 2) * p ^ j.val := by ring
      rw [heq]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptAux : (p : ℝ≥0∞) ^ (j : ℕ) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · simp [hi, wittVector_8]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Nat.cast_prod] at hprodA
  have hC : ∀ c : ℕ, ∏ v : Fin n × Fin (m + 1), (if v.1 = i then v.2.val + c else 1) =
      ∏ k ∈ Finset.range (m + 1), (k + c) := by
    intro c
    rw [Fintype.prod_prod_type]
    have : ∀ i' : Fin n, ∏ j : Fin (m + 1), (if i' = i then j.val + c else 1) =
        if i' = i then ∏ j : Fin (m + 1), (j.val + c) else 1 := by
      intro i'; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun i' _ => this i'), Finset.prod_ite_eq' Finset.univ i]
    simp [Fin.prod_univ_eq_prod_range (fun k => k + c)]
  have hRangeEqFactorial : ∀ N : ℕ, ∏ k ∈ Finset.range N, (k + 2) = (N + 1).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (N + 1)]; ring
  have hfac2 : ∏ k ∈ Finset.range (m + 1), (k + 2) = (m + 2).factorial := hRangeEqFactorial (m + 1)
  rw [hC 2, hC 1, hfac2, Finset.prod_range_add_one_eq_factorial] at hprodA
  have hE : ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) ≤ T := by
    rw [Fintype.sum_prod_type]
    have : ∀ i' : Fin n, ∑ j : Fin (m + 1), (if i' = i then (j.val + 2) * p ^ j.val else 0) =
        if i' = i then ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val else 0 := by
      intro i'; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun i' _ => this i'), Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ite_true]
    calc ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val ≤ ∑ _j : Fin (m + 1), (m + 2) * p ^ m :=
          Finset.sum_le_sum fun j _ => by
            have := j.isLt
            exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))
      _ = (m + 1) * (m + 2) * p ^ m := by simp [Finset.sum_const]; ring
      _ ≤ T := hT
  have hxE : 2⁻¹ ≤ x ^ ∑ v : Fin n × Fin (m + 1),
      (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) :=
    hx ▸ pow_le_pow_of_le_one zero_le hx1.le hE
  have hfac : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  have hF0 : ((m + 1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hFtCore : ((m + 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set InrGtCond := ∏ v : Fin n × Fin (m + 1), (1 - x ^ (wittVector_10 p (v.1, v.2.val) + wittVector_8 p i (v.1, v.2.val)))⁻¹
  set PB := ∏ v : Fin n × Fin (m + 1), (1 - x ^ wittVector_10 p (v.1, v.2.val))⁻¹
  set oneLtTop := x ^ ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0)
  have h3 : oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) ≤ PB := by
    rw [← ENNReal.mul_le_mul_iff_right hF0 hFtCore]
    calc ((m + 1).factorial : ℝ≥0∞) * (oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond)) =
        (((m + 2).factorial : ℕ) : ℝ≥0∞) * oneLtTop * InrGtCond := by rw [hfac]; push_cast; ring
      _ ≤ _ := hprodA
  have key : ((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond ≤ 2 * PB := by
    calc ((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond = 2 * (2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * PB := by
          gcongr
          calc 2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) ≤ oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) := by gcongr
            _ ≤ PB := h3
  calc ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) * (2 ^ l * eNNRealLeMetric (m := m) x (fun v => wittVector_10 p v + wittVector_8 p i v)
          (fun _ => True)) := by gcongr
    _ = 2 ^ l * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) := by rw [prodEqIfTrue]; ring
    _ ≤ 2 ^ l * (2 * PB) := by gcongr
    _ = 2 * 2 ^ l * eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) := by rw [prodEqIfTrue]; ring
end WVD
end
end

/- Q.M56457 -/
/- 按照坐标权重给维特向量加上滤过。 -/
section
noncomputable section
namespace WVD
open MvPolynomial Finset
open scoped Polynomial ENNReal
namespace ProdUnivEqProdRangeAddOneNeZero
/-- 用归纳法证明乘积的上界。 -/
theorem rangeBound_24 (m : ℕ) :
    (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ (fun j => 2 * j + 1), mul_pow, mul_pow]
    have key : 4 * (m + 1) * (2 * (m + 1) + 2) ^ 2 ≤ 4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2 := by
      ring_nf; nlinarith
    calc (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 * (2 * (m + 1) + 2) ^ 2
        ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 * (2 * (m + 1) + 2) ^ 2 :=
          Nat.mul_le_mul_right _ ih
      _ = (4 * (m + 1) * (2 * (m + 1) + 2) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by ring
      _ ≤ (4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 :=
          Nat.mul_le_mul_right _ key
      _ = _ := by ring
/-- 借助单调性证明属于range。 -/
theorem rangeBound_55 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range (m + 1), (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1) := by
  rw [← Nat.pow_le_pow_iff_left two_ne_zero]
  calc _ ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := rangeBound_24 m
    _ ≤ 4 * 4 ^ h * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm h 2, pow_mul]; norm_num
/-- 由整数约束推出属于range。 -/
theorem rangeBound_43 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range m, (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range m, (2 * j + 1) := by
  rcases m with _ | m
  · have := Nat.one_le_two_pow (n := h); simp; omega
  · exact rangeBound_55 (by omega)
/-- 用归纳法证明属于range。 -/
theorem shiftEqAlgebraMap_2 (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 4) = (m + 1) * ∏ j ∈ range m, (2 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, prod_range_succ, ih]; ring
/-- 借助单调性证明属于F'。 -/
theorem prodBound_12 {ι : Type*} (s : Finset ι) (A B : ι → ℕ) (c : ℕ) (hB : ∀ j ∈ s, 0 < B j)
    (F F' : ι → ℝ≥0∞) (h : ∀ j ∈ s, (B j : ℝ≥0∞) * F' j ≤ A j * F j)
    (hc : ∏ j ∈ s, A j ≤ c * ∏ j ∈ s, B j) : ∏ j ∈ s, F' j ≤ c * ∏ j ∈ s, F j := by
  have h1 : (∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F' j ≤ (∏ j ∈ s, (B j : ℝ≥0∞)) * (c * ∏ j ∈ s, F j) := by
    rw [← prod_mul_distrib]
    calc _ ≤ ∏ j ∈ s, ((A j : ℝ≥0∞) * F j) := prod_le_prod h
      _ = (∏ j ∈ s, (A j : ℝ≥0∞)) * ∏ j ∈ s, F j := prod_mul_distrib
      _ ≤ (c * ∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F j := by
          gcongr; exact_mod_cast hc
      _ = _ := by ring
  have hNeA : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro j hj; exact_mod_cast (hB j hj).ne'
  have hnt : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ ⊤ := ENNReal.prod_ne_top (fun j _ => ENNReal.natCast_ne_top _)
  exact (ENNReal.mul_le_mul_iff_right hNeA hnt).1 h1
/-- 用反证法证明小于一。 -/
theorem zLtOne {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) : z < 1 := by
  by_contra hc; push Not at hc
  have : 1 ≤ z ^ (2 * T) := one_le_pow₀ hc
  rw [hz] at this
  exact absurd this (by norm_num)
/-- 改写后证明幂的上界。 -/
theorem mat3 {x : ℝ≥0∞} (hx : x < 1) {c d e : ℕ} (he : 0 < e) (hc : 0 < c) (hcd : c ≤ d) :
    (c : ℝ≥0∞) * (1 - x ^ (c * e))⁻¹ ≤ d * (1 - x ^ (d * e))⁻¹ := by
  have := powBd158 hx (α := d * e) (β := c * e) (Nat.mul_pos hc he) (Nat.mul_le_mul_right _ hcd)
  push_cast at this
  have hNeA : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.ne'
  rw [mul_comm (c : ℝ≥0∞) e, mul_comm (d : ℝ≥0∞) e, mul_assoc, mul_assoc] at this
  exact (ENNReal.mul_le_mul_iff_right hNeA (ENNReal.natCast_ne_top _)).1 this
/-- 化简后证明和式恒等式。 -/
theorem depAux_22 {n m : ℕ} (w : V n → ℕ) (a b : ProjH n m) : ProjH.wt w (a + b) = ProjH.wt w a + ProjH.wt w b := by
  unfold ProjH.wt; simp [add_mul, sum_add_distrib]
/-- 分情形证明幂的上界。 -/
theorem powLeProd_3 {n m : ℕ} {x c : ℝ≥0∞} (hx : x ≤ 1) (w D : V n → ℕ) (K : ℕ) (A : ProjH n m → Prop)
    (hD : ∀ v, D v ≤ 2 * w v) (hA : ∀ a, A a → K ≤ a.wt D) (hc : c * x ^ K ≤ 1) :
    c * eNNRealLeMetric (x ^ 2) w A ≤
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
  rw [← prodEqIfTrue x (fun v => 2 * w v - D v)]
  unfold eNNRealLeMetric
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  have hsum : a.wt (fun v => 2 * w v - D v) + a.wt D = 2 * a.wt w := by
    unfold ProjH.wt; rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_add, Nat.sub_add_cancel (hD _)]; ring
  by_cases h1 : A a
  · rw [if_pos h1, if_pos trivial]
    calc c * (x ^ 2) ^ a.wt w = x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ a.wt D) := by
          rw [← pow_mul, ← hsum, pow_add]; ring
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ K) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hx (hA a h1)))
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * 1 := mul_le_mul' le_rfl hc
      _ = _ := mul_one _
  · rw [if_neg h1]; simp
/-- 整理多项式得幂为一。 -/
theorem powEqOne_26 {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) (u : ℕ) :
    (2 : ℝ≥0∞) ^ u * z ^ (2 * u * T) = 1 := by
  rw [show 2 * u * T = 2 * T * u by ring, pow_mul, hz, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
/-- 改写后证明幂恒等式。 -/
theorem powMul {n m : ℕ} (z : ℝ≥0∞) (w : V n → ℕ) :
    eNNRealLeMetric (n := n) (m := m) (z ^ 2) w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - z ^ (2 * w (v.1, v.2.val)))⁻¹ := by
  rw [prodEqIfTrue]; simp only [← pow_mul]
end ProdUnivEqProdRangeAddOneNeZero
open ProdUnivEqProdRangeAddOneNeZero in
/-- 分情形证明幂的上界。 -/
theorem mat88 {n m p T u h : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i : Fin n) :
    2 ^ u * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => 2 * u * T < a.wt (wittVector_8 p i)) ≤
      2 * 2 ^ h * eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) := by
  have hz1Aux := zLtOne hz
  have hD : ∀ v : V n, wittVector_8 p i v ≤ 2 * wittVector_10 p v := by
    intro v; unfold wittVector_8 wittVector_10; split_ifs
    · have : p ^ v.2 ≤ (v.2 + 1) * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
  refine (powLeProd_3 hz1Aux.le (wittVector_10 p) (wittVector_8 p i) (2 * u * T) _ hD (fun a ha => ha.le)
    (powEqOne_26 hz u).le).trans ?_
  rw [powMul]
  have key := prodBound_12 (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if v.1 = i then 2 * v.2.val + 2 else 1) (fun v => if v.1 = i then 2 * v.2.val + 1 else 1)
    (2 * 2 ^ h) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val) - wittVector_8 p i (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key; exact key
  · intro v _
    by_cases hvAux : v.1 = i
    · simp only [hvAux, ite_true, wittVector_8, wittVector_10]
      have e1 : 2 * ((v.2.val + 1) * p ^ v.2.val) - p ^ v.2.val = (2 * v.2.val + 1) * p ^ v.2.val := by
        apply Nat.sub_eq_of_eq_add; ring
      have e2 : 2 * ((v.2.val + 1) * p ^ v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by ring
      rw [e1, e2]
      have := mat3 hz1Aux (c := 2 * v.2.val + 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
        (pow_pos hp _) (by omega) (by omega)
      push_cast at this ⊢; exact this
    · simp [hvAux, wittVector_8]
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    rw [Fin.prod_univ_eq_prod_range (fun j => 2 * j + 2), Fin.prod_univ_eq_prod_range (fun j => 2 * j + 1)]
    exact rangeBound_55 hh
open ProdUnivEqProdRangeAddOneNeZero in
/-- 用反证法证明幂的上界。 -/
theorem wittVector_35 {n m p T u h l : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i0 : Fin n) :
    2 ^ u * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyA p i0)) ≤
      2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) := by
  have hz1Aux := zLtOne hz
  set s : ProjH n m := fun v => if (v.2 : ℕ) = 0 then l * T else 0 with hs
  have hws : ProjH.wt (wittVector_18 p) s = n * (l * T) := by
    unfold ProjH.wt; rw [Fintype.sum_prod_type]; simp [hs, Fin.sum_univ_succ, wittVector_18]
  have hwy : ProjH.wt (wyA p i0) s = 0 := by
    unfold ProjH.wt; refine Finset.sum_eq_zero fun v _ => ?_
    simp only [hs, wyA]; split_ifs <;> simp_all
  have hreCore : 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyA p i0)) ≤
      eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p) (fun a => 2 * u * T < a.wt (wyA p i0)) := by
    unfold eNNRealLeMetric
    rw [← ENNReal.tsum_mul_left, ← (add_left_injective s).tsum_eq]
    · refine tsum_le_tsum fun b => ?_
      by_cases hb : (∀ i, l * T ≤ (b + s) (i, 0)) ∧ 2 * u * T < (b + s).wt (wyA p i0)
      · rw [if_pos hb]
        rw [depAux_22, hwy, add_zero] at hb
        rw [if_pos hb.2, depAux_22, hws, pow_add]
        have e : (z ^ 2) ^ (n * (l * T)) = z ^ (2 * (l * n) * T) := by
          rw [← pow_mul]; congr 1; ring
        rw [e, mul_left_comm, powEqOne_26 hz, mul_one]
      · rw [if_neg hb]; simp
    · intro a ha
      have hP : (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyA p i0) := by
        by_contra hc; exact ha (by simp only; rw [if_neg hc, mul_zero])
      refine ⟨a - s, ?_⟩
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, hs]
      split_ifs with hvAux
      · have : v = (v.1, 0) := Prod.ext rfl (Fin.ext hvAux)
        have h2 := hP.1 v.1
        rw [← this] at h2
        omega
      · simp
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hreCore).trans ?_
  have hD : ∀ v : V n, wyA p i0 v ≤ 2 * wittVector_18 p v := by
    intro v; unfold wyA wittVector_18; split_ifs with h1 h2
    · exact absurd h2 h1.2
    · have : p ^ v.2 ≤ v.2 * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine (powLeProd_3 hz1Aux.le (wittVector_18 p) (wyA p i0) (2 * u * T) _ hD (fun a ha => ha.le)
    (powEqOne_26 hz u).le).trans ?_
  rw [powMul]
  have hc : ∏ v : Fin n × Fin (m + 1), (if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2) ≤
      2 * 2 ^ h * (m + 1) ^ n * ∏ v : Fin n × Fin (m + 1),
        (if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    have towerA : ∀ i : Fin n, ∏ j : Fin (m + 1), (if (j : ℕ) = 0 then 1 else 2 * (j : ℕ) + 2) ≤
        ((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ)) := by
      intro i
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ite_true, one_mul, Fin.val_succ, Nat.add_one_ne_zero, ite_false]
      have hA : ∏ k : Fin m, (2 * ((k : ℕ) + 1) + 2) = ∏ k ∈ range m, (2 * k + 4) := by
        rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
      rw [hA, shiftEqAlgebraMap_2]
      split_ifs with hi
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1) - 1) = ∏ k ∈ range m, (2 * k + 1) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by omega
        rw [hB]
        calc (m + 1) * ∏ k ∈ range m, (2 * k + 2) ≤ (m + 1) * (2 * 2 ^ h * ∏ k ∈ range m, (2 * k + 1)) :=
              Nat.mul_le_mul_left _ (rangeBound_43 hh)
          _ = _ := by ring
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1)) = ∏ k ∈ range m, (2 * k + 2) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
        rw [hB, mul_one]
    calc _ ≤ ∏ i : Fin n, (((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ))) :=
          prod_le_prod fun i _ => towerA i
      _ = _ := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
            prod_ite_eq' univ i0]
          simp only [mem_univ, ite_true]; ring
  have key := prodBound_12 (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2)
    (fun v => if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ))
    (2 * 2 ^ h * (m + 1) ^ n) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val)))⁻¹) ?_ hc
  · push_cast at key ⊢; exact key
  · intro v _
    have hw2Core : 2 * wittVector_10 p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by unfold wittVector_10; ring
    by_cases hj : (v.2 : ℕ) = 0
    · have hw1 : 2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val) = 2 := by
        unfold wittVector_18 wyA; rw [if_pos hj, if_neg (fun h => h.2 hj)]
      rw [if_pos hj, if_pos hj, hw1, hw2Core, hj]; simp
    · rw [if_neg hj, if_neg hj, hw2Core]
      have hq : 0 < p ^ v.2.val := pow_pos hp _
      by_cases hvAux : v.1 = i0
      · have hw1 : 2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val) =
            (2 * v.2.val - 1) * p ^ v.2.val := by
          unfold wittVector_18 wyA; rw [if_neg hj, if_pos ⟨hvAux, hj⟩, Nat.sub_mul, one_mul, mul_assoc]
        rw [if_pos hvAux, hw1]
        have := mat3 hz1Aux (c := 2 * v.2.val - 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this
      · have hw1 : 2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val) =
            (2 * v.2.val) * p ^ v.2.val := by
          unfold wittVector_18 wyA; rw [if_neg hj, if_neg (fun h => hvAux h.1), Nat.sub_zero]; ring
        rw [if_neg hvAux, hw1]
        have := mat3 hz1Aux (c := 2 * v.2.val) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this
end WVD
end
end

/- Q.M57844 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace CountCore
/-- 分情形证明eNNRealLeMetric的上界。 -/
lemma sumLeSumOfSubsetOfNonnegLogNonnegLe {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : ProjH n m → Prop}
    (h : ∀ a, A a → B a) : eNNRealLeMetric x w A ≤ eNNRealLeMetric x w B := by
  classical
  unfold eNNRealLeMetric
  refine tsum_le_tsum fun a => ?_
  by_cases ha : A a
  · simp [ha, h a ha]
  · simp [ha]
/-- 由pow_ne_zero推出大小关系。 -/
lemma equivEqZero {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h
/-- 由整数约束推出eNNRealLeMetric不等。 -/
lemma valueNeZero_59 {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) ≠ 0 ∧
    eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) ≠ ⊤ := by
  rw [prodEqIfTrue]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : wittVector_10 p (v.1, v.2.val) ≠ 0 := by
    simp only [wittVector_10]; exact mul_ne_zero (by omega) (pow_ne_zero _ hp.ne')
  exact (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx hw)).ne'
/-- 改写后证明和式恒等式。 -/
lemma sumEqPow_3 (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have := prodEq_9 (ι := Fin n) (fun _ => (2⁻¹ : ℝ≥0∞))
  rw [this]
  simp [ENNReal.one_sub_inv_two]
end CountCore
open WVD.CountCore in
/-- 用反证法证明所需的c存在。 -/
theorem countA (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ p : ℕ, 0 < p → ∀ T : ℕ,
    (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
      (q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => (l + c) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) x (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))
      < eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 8 * q * n ≤ 2 ^ b :=
    ⟨8 * q * n, (Nat.lt_two_pow_self).le⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' :=
    ⟨_, (Nat.lt_two_pow_self).le⟩
  refine ⟨b + 1 + 2 * c', fun l => ?_⟩
  obtain ⟨h, h1, h2⟩ : ∃ h : ℕ, l + b ≤ 2 * h ∧ 2 * h ≤ l + b + 1 :=
    ⟨(l + b + 1) / 2, by omega, by omega⟩
  refine ⟨4 ^ h - 1, fun p hp T hT => ?_⟩
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Core : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtCore⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Core]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Core, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Core : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtCore (by norm_num)
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)
end WVD
end
end

/- Q.M85062 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace EmbDomainInjectiveTsumSum
/-- 逐点定义maxE。 -/
def maxE (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩
/-- 由Finsupp.embDomain构造supId。 -/
def supId {n m : ℕ} (a : ProjH n m) : V n →₀ ℕ :=
  Finsupp.embDomain (maxE n m) (Finsupp.equivFunOnFinite.symm a)
variable {n m : ℕ}
/-- 由injective推出Function.Injective。 -/
theorem injSup : Function.Injective (supId (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)
/-- 化简后证明supId恒等式。 -/
theorem supEqMap (a : ProjH n m) (v : Fin n × Fin (m + 1)) : supId a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (maxE n m) _ v).trans (by simp)
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_24 (w : V n → ℕ) (a : ProjH n m) : Finsupp.weight w (supId a) = a.wt w := by
  rw [Finsupp.weight_apply, supId, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [ProjH.wt, smul_eq_mul]
  rfl
/-- 用反证法证明所需的a存在。 -/
theorem strictEqVal {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : ProjH n m, supId a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact supEqMap (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [supId, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, hvAux⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hvAux
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2
/-- 改写后证明所需的a存在。 -/
theorem supEqEqD {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : ProjH n m, supId a = d :=
  strictEqVal fun v hvAux => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hvAux⟩))
/-- 用外延性验证a.wt恒等式。 -/
theorem sumEqSingleInjEqEq (a : ProjH n m) (i : Fin n) : a.wt (finsuppStrictBd i) = a (i, 0) := by
  rw [ProjH.wt, Fintype.sum_eq_single (i, 0)]
  · simp [finsuppStrictBd]
  · intro v hvAux
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply hvAux; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [finsuppStrictBd, this]
/-- 改写后证明a.wt恒等式。 -/
theorem depEqSum (p : ℕ) (a : ProjH n m) : a.wt (dep15 p) = ∑ i, a.wt (wittVector_8 p i) := by
  simp only [ProjH.wt, dep15, wittVector_8]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
/-- 改写后证明PolyH。 -/
theorem monomialAux_2 {k : Type*} [CommRing k] (w : V n → ℕ) (a : ProjH n m) :
    PolyH w (a.wt w) (monomial (supId a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), finsuppEq_24]
section Poly
variable {k : Type*} [CommRing k]
/-- 以求和定义该量。 -/
def starRingEndEqPadicAlgCl (u : ProjH n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (supId a) (u a)
/-- 改写后证明系数恒等式。 -/
theorem minpolyEqAeval_2 (u : ProjH n m →₀ k) (a : ProjH n m) : AddMonoidAlgebra.coeff (starRingEndEqPadicAlgCl u) (supId a) = u a := by
  classical
  rw [starRingEndEqPadicAlgCl, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (injSup h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]
/-- 改写后证明两项非零。 -/
theorem valueNeZero_61 {u : ProjH n m →₀ k} (hu : u ≠ 0) : starRingEndEqPadicAlgCl u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← minpolyEqAeval_2 u a, h]
  simp
/-- 改写后证明属于supported。 -/
theorem supportedMembership_4 (u : ProjH n m →₀ k) : starRingEndEqPadicAlgCl u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hvAux
  obtain ⟨d, hd, hvAux⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hvAux)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), supId, Finsupp.support_embDomain,
    Finset.mem_map] at hvAux
  obtain ⟨w, _, rfl⟩ := hvAux
  exact Nat.le_of_lt_succ w.2.2
/-- 改写后证明系数恒等式。 -/
theorem addMonoidAlgebraEqSum (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : ProjH n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (starRingEndEqPadicAlgCl u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (supId a) 1)) d := by
  rw [starRingEndEqPadicAlgCl, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (supId a) (u a) = u a • monomial (supId a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]
end Poly
section IsCMCond_2
variable (p n m l c T : ℕ)
/-- 由比值定义isCMCond。 -/
abbrev isCMCond := Σ i : Fin n, {a : ProjH n m // a.wt (wittVector_8 p i) < l * T}
/-- 由比值定义isCMCondIsCMCond。 -/
abbrev isCMCondIsCMCond := Σ i : Fin n, {a : ProjH n m // (l + c) * T < a.wt (wittVector_8 p i)}
/-- 以求和定义isCMCondIsCMCond_2。 -/
abbrev isCMCondIsCMCond_2 := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : ProjH n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)}
/-- 由isCMCond构造IsCMCond_2。 -/
abbrev IsCMCond_2 := isCMCond p n m l T ⊕ isCMCondIsCMCond p n m l c T ⊕ isCMCondIsCMCond_2 p n m l c T
/-- 定义subMemL的取值规则。 -/
def subMemL : IsCMCond_2 p n m l c T → ℕ
  | .inl x => x.2.1.wt (wittVector_10 p)
  | .inr (.inl x) => x.2.1.wt (wittVector_10 p)
  | .inr (.inr x) => x.2.2.1.wt (wittVector_18 p)
/-- 定义algebraMapLeMul的取值规则。 -/
def algebraMapLeMul [Fact p.Prime] {k : Type*} [CommRing k] (BbA : Matrix (Fin n) (Fin n) (WittVector p k)) :
    IsCMCond_2 p n m l c T → ProjH n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (arActA BbA (aevalId p k)) (monomial (supId a') 1)) (supId x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (arActA BbA (aevalId p k)) (monomial (supId a') 1)) (supId x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (arActA BbA (chartA p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (supId a') 1)) (supId x.2.2.1)
/-- 改写后证明和式恒等式。 -/
theorem sumEq_233 (x : ℝ≥0∞) (w : V n → ℕ) (P : ProjH n m → Prop) :
    ∑' a : {a : ProjH n m // P a}, x ^ a.1.wt w = eNNRealLeMetric x w P := by
  rw [eNNRealLeMetric]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)
/-- 改写后证明和式恒等式。 -/
theorem isCMCondEqSum (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × IsCMCond_2 p n m l c T, x ^ subMemL p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => (l + c) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) x (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) := by
  rw [tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sumEq_233 n m x (wittVector_10 p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sumEq_233 n m x (wittVector_10 p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => sumEq_233 n m x (wittVector_18 p) _
end IsCMCond_2
section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]
/-- 由cc推出subMemL的上界。 -/
theorem subMembershipBound_2 (BbA : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : IsCMCond_2 p n m l c T)
    (a' : ProjH n m) (h : algebraMapLeMul p n m l c T BbA cc a' ≠ 0) : subMemL p n m l c T cc ≤ a'.wt (wittVector_10 p) := by
  rcases cc with x | x | x
  · have := polynomialCondArith_3 BbA (monomialAux_2 (k := k) (wittVector_10 p) a') _ (mem_support_iff.2 h)
    rwa [finsuppEq_24] at this
  · have := polynomialCondArith_3 BbA (monomialAux_2 (k := k) (wittVector_10 p) a') _ (mem_support_iff.2 h)
    rwa [finsuppEq_24] at this
  · have := polynomialCondArith_4 BbA x.1 x.2.1 (monomialAux_2 (k := k) (wittVector_10 p) a') _ (mem_support_iff.2 h)
    rwa [finsuppEq_24] at this
variable {BbA : Matrix (Fin n) (Fin n) (WittVector p k)} {u : ProjH n m →₀ k}
/-- 用反证法证明PolyH。 -/
theorem polynomialCondArith (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbA cc a) = 0) (i : Fin n) :
    PolyH (wittVector_8 p i) ((l + c) * T) (ev k (arActA BbA (aevalId p k)) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (arithActionMemSupported (aevalEqMemSupported m) BbA (supportedMembership_4 u)) hd
  rw [finsuppEq_24]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [addMonoidAlgebraEqSum]
  exact hu (.inr (.inl ⟨i, a, h⟩))
/-- 用反证法证明SuppFinsupp。 -/
theorem insertGtMul (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbA cc a) = 0) (i : Fin n) :
    SuppFinsupp (wittVector_8 p i) (l * T) (ev k (arActA BbA (aevalId p k)) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (arithActionMemSupported (aevalEqMemSupported m) BbA (supportedMembership_4 u)) hd
  rw [finsuppEq_24]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [addMonoidAlgebraEqSum]
  exact hu (.inl ⟨i, a, h⟩)
/-- 用反证法证明PolyH。 -/
theorem polynomialCondArith_2 (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbA cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    PolyH (wyA p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (arActA BbA (chartA p e i0 (X : V n → MvPolynomial (V n) k))) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    supEqEqD (arithActionMemSupported (mvPolyMemSupported m e i0) BbA (supportedMembership_4 u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := arithActionChart BbA e i0 i (insertGtMul hu i) _ hd
    rwa [finsuppEq_24, sumEqSingleInjEqEq] at this
  rw [finsuppEq_24]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [addMonoidAlgebraEqSum]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))
end Main
end EmbDomainInjectiveTsumSum
open EmbDomainInjectiveTsumSum in
/-- 逐步推得所需的c存在。 -/
theorem existsPrimeCharP (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, elim2 B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := countA n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp
end WVD
end
end

/- Q.M38002 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MulDvdMulIffRightIrreducibleXSubC
/-- 改写后证明求值恒等式。 -/
theorem evalEq_204 {σ k : Type*} [Field k] (u : σ → ℕ) (τ : k[X]) (G : MvPolynomial σ k[X])
    (L : k[X] →ₗ[k] k) (ξ : σ → k) :
    L (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) =
      eval ξ (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) := by
  rw [eval_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval_monomial]
  have h1 : (∏ v ∈ I.support, (τ ^ u v * Polynomial.C (ξ v)) ^ I v) =
      Polynomial.C (I.prod fun v e => ξ v ^ e) * τ ^ Finsupp.weight u I := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.prod, map_prod, Polynomial.C_pow,
      ← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    rw [mul_comm]
    congr 2
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [h1, ← mul_assoc, mul_comm (G.coeff I), mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, mul_comm]
/-- 组合各分量定义addSubgroupRatFunc。 -/
def addSubgroupRatFunc {k : Type*} [Field k] (a : k) (x : ℤ) : AddSubgroup (RatFunc k) := {
  carrier := {c | ∃ f g : k[X], g.eval a ≠ 0 ∧
    c * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ x *
      algebraMap k[X] (RatFunc k) g = algebraMap k[X] (RatFunc k) f}
  zero_mem' := ⟨0, 1, by simp, by simp⟩, add_mem' := by
    rintro c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * g' + f' * g, g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    simp only [map_add, map_mul]
    linear_combination (algebraMap k[X] (RatFunc k) g') * h1 + (algebraMap k[X] (RatFunc k) g) * h2
  neg_mem' := by
    rintro c ⟨f, g, hg, h⟩
    refine ⟨-f, g, hg, ?_⟩
    simp only [map_neg]
    linear_combination -h }
/-- 由map_ne_zero_iff推出差非零。 -/
theorem algebraMapNeZero_7 {k : Type*} [Field k] (a : k) :
    algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (Polynomial.X_sub_C_ne_zero a)
/-- 组合各分量定义ratFunc_61。 -/
def ratFunc_61 {k : Type*} [Field k] (a : k) : MulSubgroups (RatFunc k) where
  F := addSubgroupRatFunc a
  one := ⟨1, 1, by simp, by simp⟩
  mul := by
    rintro x y c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * f', g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [zpow_add₀ (algebraMapNeZero_7 a)]
    simp only [map_mul]
    linear_combination (d * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ y *
      algebraMap k[X] (RatFunc k) g') * h1 + algebraMap k[X] (RatFunc k) f * h2
end MulDvdMulIffRightIrreducibleXSubC
/-- 要求Φ.F不等。 -/
def MulSubgroups.U {K : Type*} [Field K] (Φ : MulSubgroups K) (c : K) : Prop := c ≠ 0 ∧ c ∈ Φ.F 0 ∧ c⁻¹ ∈ Φ.F 0
/-- 汇集mono、ne等数据。 -/
structure Loc {K : Type*} [Field K] (Φ : MulSubgroups K) (τ : K) : Prop where
  mono : Monotone Φ.F
  ne : τ ≠ 0
  mem : τ ∈ Φ.F (-1)
  inv : τ⁻¹ ∈ Φ.F 1
  loc : ∀ c d, Φ.U c → d ∈ Φ.F (-1) → Φ.U (c + d)
/-- 清分母后证明所需的Φ存在。 -/
theorem algebraMapMemPoly {k : Type*} [Field k] (a : k) : ∃ Φ : MulSubgroups (RatFunc k),
    Loc Φ (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a)) ∧
    (∀ f : k[X], algebraMap k[X] (RatFunc k) f ∈ Φ.F 0) ∧
    (∀ f : k[X], f.eval a ≠ 0 → Φ.U (algebraMap k[X] (RatFunc k) f)) ∧
    ∀ (f : k[X]) (M : ℕ), algebraMap k[X] (RatFunc k) f ∈ Φ.F (-(M : ℤ)) →
      (Polynomial.X - Polynomial.C a) ^ M ∣ f := by
  classical
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := RatFunc.algebraMap_injective k
  have hτ : (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) ≠ 0 := MulDvdMulIffRightIrreducibleXSubC.algebraMapNeZero_7 a
  refine ⟨MulDvdMulIffRightIrreducibleXSubC.ratFunc_61 a, ⟨?_, hτ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy c hc
    obtain ⟨f, g, hg, h⟩ := hc
    obtain ⟨m, rfl⟩ := Int.le.dest hxy
    refine ⟨f * (Polynomial.X - Polynomial.C a) ^ m, g, hg, ?_⟩
    rw [zpow_add₀ hτ, zpow_natCast, map_mul, map_pow]
    linear_combination ((algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a)) ^ m * h
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_neg_one, mul_inv_cancel₀ hτ]; simp
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_one, inv_mul_cancel₀ hτ]; simp
  · rintro c d ⟨hc0, ⟨f, g, hg, h1⟩, ⟨f', g', hg', h2⟩⟩ ⟨f'', g'', hAlgebraicIndependentEqBy, h3⟩
    simp only [zpow_zero, mul_one] at h1 h2
    rw [zpow_neg_one] at h3
    have hff : f * f' = g * g' := by
      apply hinj
      rw [map_mul, map_mul, ← h1, ← h2]
      field_simp
    have hfaCore : f.eval a ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval a) hff
      rw [Polynomial.eval_mul, Polynomial.eval_mul, h0, zero_mul] at this
      exact mul_ne_zero hg hg' this.symm
    set N := f * g'' + (Polynomial.X - Polynomial.C a) * f'' * g with hN
    have hNa : N.eval a ≠ 0 := by
      simp only [hN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      exact mul_ne_zero hfaCore hAlgebraicIndependentEqBy
    have hsum : (c + d) * (algebraMap k[X] (RatFunc k)) (g * g'') = (algebraMap k[X] (RatFunc k)) N := by
      have h3Aux : d * (algebraMap k[X] (RatFunc k)) g'' = (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) * (algebraMap k[X] (RatFunc k)) f'' := by
        rw [← h3]; field_simp
      simp only [hN, map_add, map_mul]
      linear_combination ((algebraMap k[X] (RatFunc k)) g'') * h1 + ((algebraMap k[X] (RatFunc k)) g) * h3Aux
    have hg0 : (algebraMap k[X] (RatFunc k)) (g * g'') ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => by
        have := congrArg (Polynomial.eval a) h0
        rw [Polynomial.eval_mul, Polynomial.eval_zero] at this
        exact mul_ne_zero hg hAlgebraicIndependentEqBy this)
    have inlInr : (algebraMap k[X] (RatFunc k)) N ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hNa (by rw [h0, Polynomial.eval_zero]))
    have hcd : c + d ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsum; exact inlInr hsum.symm
    refine ⟨hcd, ⟨N, g * g'', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hAlgebraicIndependentEqBy, ?_⟩,
      ⟨g * g'', N, hNa, ?_⟩⟩
    · rw [zpow_zero, mul_one, hsum]
    · rw [zpow_zero, mul_one, ← hsum]; field_simp
  · intro f; exact ⟨f, 1, by simp, by simp⟩
  · intro f hf
    have rEqZero : (algebraMap k[X] (RatFunc k)) f ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hf (by rw [h0, Polynomial.eval_zero]))
    exact ⟨rEqZero, ⟨f, 1, by simp, by simp⟩,
      ⟨1, f, hf, by rw [zpow_zero, mul_one, inv_mul_cancel₀ rEqZero, map_one]⟩⟩
  · rintro f M ⟨f1, g1, hg1, h⟩
    have hfg : f * g1 = (Polynomial.X - Polynomial.C a) ^ M * f1 := by
      apply hinj
      rw [map_mul, map_mul, map_pow, ← h, zpow_neg, zpow_natCast]
      field_simp
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a) g1 :=
      (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.2
        (fun hd => hg1 (Polynomial.dvd_iff_isRoot.1 hd))
    exact (hcop.pow_left).dvd_of_dvd_mul_right ⟨f1, hfg⟩
/-- 逐点验证Finsupp.weight。 -/
theorem finsuppDvdCoeff {σ k : Type*} [Field k] [Infinite k] (u : σ → ℕ) {τ : k[X]} (hτ : τ ≠ 0)
    (G : MvPolynomial σ k[X]) (M : ℕ)
    (h : ∀ ξ : σ → k, τ ^ M ∣ eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) (I : σ →₀ ℕ) :
    τ ^ (M - Finsupp.weight u I) ∣ G.coeff I := by
  classical
  set J : Ideal k[X] := Ideal.span {τ ^ M}
  have key : τ ^ M ∣ G.coeff I * τ ^ Finsupp.weight u I := by
    have hmem : G.coeff I * τ ^ Finsupp.weight u I ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := (Module.forall_dual_apply_eq_zero_iff k
        (Ideal.Quotient.mkₐ k J (G.coeff I * τ ^ Finsupp.weight u I))).1
      apply this
      intro φ
      set L : k[X] →ₗ[k] k := φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap
      have hP : (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) = 0 := by
        apply MvPolynomial.funext
        intro ξ
        rw [← MulDvdMulIffRightIrreducibleXSubC.evalEq_204, map_zero]
        have hz : Ideal.Quotient.mkₐ k J (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton.2 (h ξ)
        simp only [L, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hz,
          map_zero]
      have hc := coeff35 I hP
      simp only [coeff_sum, hahnEqPS] at hc
      rw [Finset.sum_eq_single I (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun hI => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 hI, zero_mul,
          map_zero]), coeff_monomial, if_pos rfl] at hc
      simpa [L] using hc
    exact Ideal.mem_span_singleton.1 hmem
  rcases le_total M (Finsupp.weight u I) with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd _
  · have : τ ^ M = τ ^ (M - Finsupp.weight u I) * τ ^ Finsupp.weight u I := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this] at key
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ hτ)).1 key
end WVD
end
end

/- Q.M43683 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : MulSubgroups K} {τ : K}
namespace ToIZero
omit [Fact p.Prime] in
/-- 用外延性验证系数恒等式。 -/
theorem wittVectorEqA_2 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    wittVec7 p (fun j => a.coeff j) = a := by
  ext j
  simp only [wittVec7, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl
end ToIZero
open ToIZero in
/-- 分情形证明所需的y存在。 -/
theorem wittVectorEq_27 (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtH Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtH Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtH Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (wyA p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (chartA p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have httAux : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have hZu : Z = t τ * u := by rw [hu, ← mul_assoc, httAux, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, hZ0,
      inv_mul_cancel₀ hΦ.ne]
  have hIntegerEq_2 : AnalyticAtH Φ 1 m u := by
    have := (AnalyticAtH.lamVec (p := p) (m := m) hΦ.inv).mul hZImpl
    simpa using this
  have hSpecEqFromSpec : Coeff3 Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (hIntegerEq_2 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have hpmAux : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have coefficientNormAux : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, wittEqOne hu0, one_pow]
  have hPowEqBy_776 : ∀ r : ℕ, AnalyticAtH Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (Coeff3.pow hm hSpecEqFromSpec ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have hMinimalPeriod_4 : ∀ i, AnalyticAtH Φ (-1) m (ζ i) := by
    intro i
    have h := ((AnalyticAtH.pow (AnalyticAtH.lamVec (p := p) (m := m) hΦ.inv) (e i)).mul (hPowEqBy_776 (e i))).mul (hη i)
    refine AnalyticAtH.mono hm h ?_
    have := hE i
    push_cast
    omega
  have hDotProductCommEq : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, httAux, one_pow, one_mul, map_mul, coefficientNormAux, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have hMonoEq_67 : ∀ i, AnalyticAtH Φ 0 m (S' i) := fun i => (hS i).add ((hMinimalPeriod_4 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have hLocEqU : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using hMinimalPeriod_4 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with hvAux
  have hv0Aux : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [hvAux, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (hLocEqU i).1
  have hSupportEqBy_2 : ∀ i, AnalyticAtH Φ 0 m (v i) := by
    intro i
    simpa using (AnalyticAtH.lamVec (p := p) (m := m) (hLocEqU i).2.2).mul (hMonoEq_67 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with hlam
  have hmainA : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (hLocEqU i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [hlam, t]; rw [map_mul, map_pow]
      rw [this]; simp only [hvAux, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, hDotProductCommEq, hZu, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with heAux
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have coeff52 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [heAux, ← pow_succ', Nat.sub_add_cancel coeff52]
    exact this
  set ρ := v i0 ^ e' with hρ
  have kAux : ρ.coeff 0 = 1 := by rw [hρ, coeff24, hv0Aux, one_pow]
  set u' := u * ρ with hu'
  have hCoeffEqHu : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, kAux, one_mul]
  have hByEq_523 : AnalyticAtH Φ 1 m u' := by
    simpa using hIntegerEq_2.mul (AnalyticAtH.pow (hSupportEqBy_2 i0) e' : AnalyticAtH Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have hNeZeroDistinct_2 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, hv0Aux, coeff24, kAux, one_pow, one_mul]
  have hByEq_673 : ∀ i, AnalyticAtH Φ 0 m (v' i) := by
    intro i
    simpa using (hSupportEqBy_2 i).mul (AnalyticAtH.pow (AnalyticAtH.pow (hSupportEqBy_2 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, hlam]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (hLocEqU i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, wyA]
    by_cases hi : i = i0
    · subst hi
      simp only [ite_true, true_and, if_pos hj0]
      simpa using hByEq_523 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using hByEq_673 i j hjm
  · intro i
    have honeA : wittVec7 p (fun j => y (i0, j)) = u' := by
      rw [← wittVectorEqA_2 u' hCoeffEqHu]; ext j
      rcases j with _ | j
      · simp [wittVec7, WittVector.coeff_mk]
      · simp [wittVec7, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [hmainA i]
    simp only [chartA, honeA, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        wittVec9 (hv0Aux i) (e' * e i), mul_comm e' (e i), hee, ← wittVec9 (hv0Aux i), pow_one]
      simp only [T, t, mul_assoc]
    · have hone' : wittVec7 p (fun j => y (i, j)) = v' i := by
        rw [← wittVectorEqA_2 (v' i) (hNeZeroDistinct_2 i)]; ext j
        rcases j with _ | j
        · simp [wittVec7, WittVector.coeff_mk]
        · simp [wittVec7, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, hone', hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, wittEqOne kAux, one_pow, mul_one]
end WVD
end
end

/- Q.M63779 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MemSupportedPole
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}
/-- 以求和定义torZMod。 -/
def torZMod (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (wyA p i0 v : ℤ) - ∑ i, (e i : ℤ) * (finsuppStrictBd i v : ℤ)
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppEq_78 (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (torZMod p e i0) a =
      (Finsupp.weight (wyA p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBd i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, torZMod, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring
/-- 化简后证明torZMod恒等式。 -/
theorem torZModEq_2 (e : Fin n → ℕ) (i0 i : Fin n) : torZMod p e i0 (i, 0) = -(e i : ℤ) := by
  simp [torZMod, wyA, finsuppStrictBd]
/-- 改写后证明torZMod恒等式。 -/
theorem torZModEq (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hvAux : v.2 ≠ 0) :
    torZMod p e i0 v = (wyA p i0 v : ℤ) := by
  have : ∀ i : Fin n, finsuppStrictBd i v = 0 := fun i => by
    simp only [finsuppStrictBd]; rw [if_neg]; rintro rfl; exact hvAux rfl
  simp [torZMod, this]
/-- 逐点验证属于Φ.F。 -/
theorem centerInv {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : MulSubgroups K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : elim2 B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtH Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtH Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtH Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (arActA (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hyjCore, htrAux⟩ := wittVectorEq_27 hΦ he hE hZImpl hZ0 hS hS0 hη
  rw [evalId5L hP.supp (z' := arActA (B' b) (chartA p e i0 y))
    (fun i => wittVecE7 (B' b) (z := fun i => Z ^ e i * S i + η i) htrAux i)]
  set Q := ev k (arActA (B' b) (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P with hQEqAdd
  have h1 : ev k (arActA (B' b) (chartA p e i0 y)) P = aeval y Q := by
    rw [hQEqAdd, sfE]
    congr 2
    funext i
    rw [wittEqAct]
    congr 2
    funext i'
    rw [chartEq]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    arithActionMemSupported (fun i => mvPolyMemSupported m e i0 i) (B' b) hP.supp
  refine MulSubgroups.mvPLeSupp Φ hΦ.mono hk (torZMod p e i0) y _ Q ?_ ?_
  · intro v hvAux
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) hvAux
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [torZModEq_2]; exact hy0 i
    · rw [torZModEq e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact hyjCore i j hj hvm
  · intro a ha
    rw [finsuppEq_78]
    have valuationWithZero_4 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (finsuppStrictBd i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have hSc5 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBd i) a : ℤ) := by
      exact_mod_cast hlo
    have hFinsuppEqBy_2 : (Finsupp.weight (wyA p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast valuationWithZero_4
    rw [Nat.cast_sub hM]
    linarith
end MemSupportedPole
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}
end WVD
end
end

/- Q.M77866 -/
/- 在维特坐标中构造辅助多项式，控制加权阶。 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
/-- 用归纳法证明所需的D存在。 -/
theorem constantCoeffEqZero_3 (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSm2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolyH w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolyH w D H ∧
        ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using PolyH.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polyH12, hQl, hQ⟩ := evalEqZero13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastAux_6, commuteAux_56, hs'', latticeCondM, castAux_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polyH12 hs' hM'
    obtain ⟨H', hHAux, hMulVecMulVecEq, hHHHs⟩ := hD hT R N' s' hR lastAux_6 commuteAux_56 hs'' latticeCondM
    refine ⟨H * H', mul_ne_zero hH hHAux, hAevalEqAlgebraMap_4.mul hMulVecMulVecEq, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (castAux_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]
end WVD
end
end
