import Conjectures.Tfc.Tf079Part02.Representation

noncomputable section

open MeasureTheory Filter Topology Set Metric
open TfcTf000 Spectral079.Chart

namespace Tf079Part02

section Coercivity

variable {a : Parameters}

theorem l2_riesz_bound (ha : a.IsAdmissible) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ f : E,
      (∫ y, (V a f y) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
        K1 ^ 2 * ∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 := by
  let μ := Spectral079.coreMeasure a.N 1
  have hfin : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Spectral079.coreMeasure, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := 1))⟩
  obtain ⟨K, -, -, hK⟩ := Spectral079.actual_riesz ha.1 ha.alpha_pos ha.alpha_lt_N 1
  refine ⟨‖K‖ + 1, by positivity, fun f => ?_⟩
  have hm : MemLp (fun y => f (coord y)) 2 μ :=
    MemLp.of_bound (f.continuous.comp coord_cont).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun y => f.norm_coe_le_norm (coord y))
  have hrad : hm.toLp (fun y => f (coord y)) ∈ Spectral079.radial μ := by
    refine ⟨fun t => f ⟨min |t| 1, le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩, ?_⟩
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [hy]
    congr 1
    apply Subtype.ext
    change min ‖y‖ 1 = min |‖y‖| 1
    simp only [abs_norm]
  let v : Spectral079.radial μ := ⟨hm.toLp (fun y => f (coord y)), hrad⟩
  have hL : (∫ y, (V a f y) ^ 2 ∂μ) = ‖(K v).val‖ ^ 2 := by
    rw [Spectral079.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hK v] with y hy
    rw [hy]
    unfold V
    congr 1
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with t ht
    change rieszKernel a.N a.alpha (y - t) * f (coord t) =
      rieszKernel a.N a.alpha (y - t) * (hm.toLp (fun y => f (coord y))) t
    rw [ht]
  have hR : ‖v.val‖ ^ 2 = ∫ y, (f (coord y)) ^ 2 ∂μ := by
    rw [Spectral079.norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [hy]
  have hnorm : ‖(K v).val‖ ≤ (‖K‖ + 1) * ‖v.val‖ := by
    change ‖K v‖ ≤ (‖K‖ + 1) * ‖v‖
    exact (K.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [hL, ← hR]
  have h1 : ‖(K v).val‖ ^ 2 ≤ ((‖K‖ + 1) * ‖v.val‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  simpa only [mul_pow] using h1

theorem l2_coercive_of_core (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z₀ : Z} (hcore : Core a (wave a.N z₀) (Real.exp z₀.1)) :
    let R₀ := Real.exp z₀.1
    let Λ₀ := R₀ ^ a.alpha * sb a / bval a
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ f : E,
      (∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
        C₀ * ∫ y, ((sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (coord y))) * f (coord y) -
          Λ₀ * Top f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 := by
  intro R₀ Λ₀
  have hR₀ : 0 < R₀ := Real.exp_pos _
  have hsb := sb_pos ha hp
  have hb := bval_pos ha hp
  obtain ⟨H, hH, L, hL, -, -⟩ := hcore
  let μR := Spectral079.coreMeasure a.N R₀
  have hfin : IsFiniteMeasure μR := ⟨by
    simpa only [μR, Spectral079.coreMeasure, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := R₀))⟩
  let M := ‖L.symm.toContinuousLinearMap‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨M ^ 2 * (bval a / sb a) ^ 2, by positivity, fun f => ?_⟩
  let fn : Profile a.N := fun x => f (index R₀ x)
  have fm : MemLp fn 2 μR :=
    MemLp.of_bound (f.continuous.comp (index_cont R₀)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x => f.norm_coe_le_norm (index R₀ x))
  have fr : fm.toLp fn ∈ H := by
    rw [hH]
    refine ⟨fun t => f (index R₀ (t • e)), ?_⟩
    filter_upwards [fm.coeFn_toLp] with x hx
    rw [hx]
    dsimp only [fn]
    apply congrArg f
    apply Subtype.ext
    change min ‖R₀⁻¹ • x‖ 1 = min ‖R₀⁻¹ • (‖x‖ • e)‖ 1
    rw [norm_smul, norm_smul, norm_smul, he, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  let v : H := ⟨fm.toLp fn, fr⟩
  have hnorm_v : ‖v‖ ≤ M * ‖L v‖ := by
    have h1 : ‖v‖ = ‖L.symm.toContinuousLinearMap (L v)‖ := by
      change ‖v‖ = ‖L.symm (L v)‖
      rw [L.symm_apply_apply]
    rw [h1]
    exact (L.symm.toContinuousLinearMap.le_opNorm (L v)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hsq : ‖v.val‖ ^ 2 ≤ M ^ 2 * ‖(L v).val‖ ^ 2 := by
    change ‖v‖ ^ 2 ≤ M ^ 2 * ‖L v‖ ^ 2
    have h1 : ‖v‖ ^ 2 ≤ (M * ‖L v‖) ^ 2 := by
      nlinarith [norm_nonneg v, norm_nonneg (L v)]
    simpa only [mul_pow] using h1
  have hv_int : ‖v.val‖ ^ 2 = R₀ ^ (a.N : ℝ) * ∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 := by
    rw [Spectral079.norm_sq_integral]
    have hc : (∫ x, (v.val x) ^ 2 ∂μR) = ∫ x, (f (coord (R₀⁻¹ • x))) ^ 2 ∂μR := by
      apply integral_congr_ae
      filter_upwards [fm.coeFn_toLp] with x hx
      rw [hx]
      rfl
    rw [hc]
    exact set_scale hR₀ (fun y => (f (coord y)) ^ 2)
  have hLv_ae : ∀ᵐ x ∂μR, (L v).val x =
      (bval a / sb a) * ((sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (index R₀ x))) *
        f (index R₀ x) - Λ₀ * Top f (index R₀ x)) := by
    filter_upwards [hL v, fm.coeFn_toLp, ae_restrict_mem measurableSet_ball] with x hx hfx hxb
    have hI : (∫ y, rieszKernel a.N a.alpha (x - y) * v.val y ∂μR) =
        ∫ y, rieszKernel a.N a.alpha (x - y) * f (index R₀ y) ∂μR := by
      apply integral_congr_ae
      filter_upwards [fm.coeFn_toLp] with y hy
      rw [hy]
    rw [hx, hfx, hI, conv_eval ha he hTop hR₀ f hxb]
    dsimp only [Spectral079.coeff, fn]
    rw [wave_in z₀ hxb, exp_rpow]
    have hsb0 : sb a ≠ 0 := hsb.ne'
    have hb0 : bval a ≠ 0 := hb.ne'
    dsimp only [Λ₀, ellfun]
    field_simp
    ring
  have hLv_int : ‖(L v).val‖ ^ 2 =
      (bval a / sb a) ^ 2 * R₀ ^ (a.N : ℝ) *
        ∫ y, ((sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (coord y))) * f (coord y) -
          Λ₀ * Top f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 := by
    rw [Spectral079.norm_sq_integral]
    have hc : (∫ x, ((L v).val x) ^ 2 ∂μR) =
        ∫ x, ((bval a / sb a) ^ 2 *
          ((sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (coord (R₀⁻¹ • x)))) *
            f (coord (R₀⁻¹ • x)) - Λ₀ * Top f (coord (R₀⁻¹ • x))) ^ 2) ∂μR := by
      apply integral_congr_ae
      filter_upwards [hLv_ae] with x hx
      rw [hx, mul_pow]
      rfl
    rw [hc, integral_const_mul,
      set_scale hR₀ (fun y => ((sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (coord y))) *
        f (coord y) - Λ₀ * Top f (coord y)) ^ 2)]
    ring
  rw [hv_int, hLv_int] at hsq
  have hRN : 0 < R₀ ^ (a.N : ℝ) := Real.rpow_pos_of_pos hR₀ _
  have hsq' : R₀ ^ (a.N : ℝ) * ∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 ≤
      R₀ ^ (a.N : ℝ) * (M ^ 2 * (bval a / sb a) ^ 2 *
        ∫ y, ((sb a / bval a) * ellfun a (Real.exp (a.p * z₀.2 (coord y))) * f (coord y) -
          Λ₀ * Top f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) := by
    linarith
  exact le_of_mul_le_mul_left hsq' hRN

theorem l2_coercive_nearby (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z₀ : Z} (hcore : Core a (wave a.N z₀) (Real.exp z₀.1)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ z : Z, dist z z₀ < δ →
        let R := Real.exp z.1
        let Λ := R ^ a.alpha * sb a / bval a
        ∀ f : E,
          (∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
            C * ∫ y, ((sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord y))) * f (coord y) -
              Λ * Top f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1 := by
  obtain ⟨C₀, hC₀, hcoer⟩ := l2_coercive_of_core ha hp he hTop hcore
  obtain ⟨K1, hK1, hriesz⟩ := l2_riesz_bound ha
  let μ := Spectral079.coreMeasure a.N 1
  have hfin : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Spectral079.coreMeasure, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := 1))⟩
  let Λfn : ℝ → ℝ := fun t => (Real.exp t) ^ a.alpha * sb a / bval a
  have hΛcont : ContinuousAt Λfn z₀.1 := by
    unfold Λfn
    exact (((Real.continuous_exp.continuousAt.rpow_const (Or.inl (Real.exp_pos _).ne')).mul
      continuousAt_const).div_const _)
  let Dfn : E → E := fun w =>
    ⟨fun r => (sb a / bval a) * ellfun a (Real.exp (a.p * w r)), by
      have hexp : Continuous (fun r : Segment => Real.exp (a.p * w r)) :=
        Real.continuous_exp.comp (continuous_const.mul w.continuous)
      have hpos : ∀ r : Segment, Real.exp (a.p * w r) ≠ 0 := fun _ => (Real.exp_pos _).ne'
      have hell : Continuous (fun r : Segment => ellfun a (Real.exp (a.p * w r))) :=
        (continuous_const.mul (hexp.rpow_const fun r => Or.inl (hpos r))).add
          (continuous_const.mul (hexp.rpow_const fun r => Or.inl (hpos r)))
      exact continuous_const.mul hell⟩
  have hDcont : ContinuousAt Dfn z₀.2 := by
    let φ : ℝ → ℝ := fun s => (sb a / bval a) * ellfun a (Real.exp (a.p * s))
    have hφ : Continuous φ := by
      have hexp : Continuous (fun s : ℝ => Real.exp (a.p * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hpos : ∀ s : ℝ, Real.exp (a.p * s) ≠ 0 := fun _ => (Real.exp_pos _).ne'
      have hell : Continuous (fun s : ℝ => ellfun a (Real.exp (a.p * s))) :=
        (continuous_const.mul (hexp.rpow_const fun s => Or.inl (hpos s))).add
          (continuous_const.mul (hexp.rpow_const fun s => Or.inl (hpos s)))
      exact continuous_const.mul hell
    exact (ContinuousMap.continuous_postcomp ⟨φ, hφ⟩).continuousAt
  let ε : ℝ := Real.sqrt (1 / (16 * C₀ * (1 + K1 ^ 2)))
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ₁, hδ₁, hΛclose⟩ := Metric.continuousAt_iff.mp hΛcont ε hε
  obtain ⟨δ₂, hδ₂, hDclose⟩ := Metric.continuousAt_iff.mp hDcont ε hε
  refine ⟨min δ₁ δ₂, 4 * C₀, lt_min hδ₁ hδ₂, by positivity, fun z hz => ?_⟩
  intro R Λ f
  rw [Prod.dist_eq] at hz
  have hdz1 : dist z.1 z₀.1 < δ₁ := (le_max_left _ _).trans_lt (hz.trans_le (min_le_left _ _))
  have hdz2 : dist z.2 z₀.2 < δ₂ := (le_max_right _ _).trans_lt (hz.trans_le (min_le_right _ _))
  have hΛe : |Λ - Λfn z₀.1| < ε := by
    simpa only [Real.dist_eq] using hΛclose hdz1
  have hDe : ∀ r : Segment, |Dfn z.2 r - Dfn z₀.2 r| ≤ ε := fun r => by
    have h1 : ‖(Dfn z.2 - Dfn z₀.2) r‖ ≤ ‖Dfn z.2 - Dfn z₀.2‖ :=
      (Dfn z.2 - Dfn z₀.2).norm_coe_le_norm r
    rw [← dist_eq_norm] at h1
    exact (Real.norm_eq_abs _ ▸ h1).trans (hDclose hdz2).le
  have hbase := hcoer f
  have hpoint : ∀ y : Space a.N,
      (Dfn z₀.2 (coord y) * f (coord y) - Λfn z₀.1 * Top f (coord y)) ^ 2 ≤
        2 * (Dfn z.2 (coord y) * f (coord y) - Λ * Top f (coord y)) ^ 2 +
        4 * ε ^ 2 * (f (coord y)) ^ 2 + 4 * ε ^ 2 * (Top f (coord y)) ^ 2 := by
    intro y
    have hD1 : (Dfn z₀.2 (coord y) - Dfn z.2 (coord y)) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact sq_le_sq' (by linarith [abs_nonneg (Dfn z.2 (coord y) - Dfn z₀.2 (coord y)), hDe (coord y)])
        (hDe (coord y))
    have hL1 : (Λ - Λfn z₀.1) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (Λ - Λfn z₀.1), hΛe.le]) hΛe.le
    set a0 := Dfn z.2 (coord y) * f (coord y) - Λ * Top f (coord y)
    set b0 := (Dfn z₀.2 (coord y) - Dfn z.2 (coord y)) * f (coord y)
    set c0 := (Λ - Λfn z₀.1) * Top f (coord y)
    have hsplit : Dfn z₀.2 (coord y) * f (coord y) - Λfn z₀.1 * Top f (coord y) = a0 + (b0 + c0) := by
      dsimp only [a0, b0, c0]; ring
    rw [hsplit]
    have hb2 : b0 ^ 2 ≤ ε ^ 2 * (f (coord y)) ^ 2 := by
      dsimp only [b0]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hD1 (sq_nonneg _)
    have hc2 : c0 ^ 2 ≤ ε ^ 2 * (Top f (coord y)) ^ 2 := by
      dsimp only [c0]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hL1 (sq_nonneg _)
    nlinarith [sq_nonneg (a0 - (b0 + c0)), sq_nonneg (b0 - c0)]
  have hint_c (g : E) : Integrable (fun y => (g (coord y)) ^ 2) μ := by
    exact (integrable_const (‖g‖ ^ 2)).mono'
      (((g.continuous.comp coord_cont).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := g.norm_coe_le_norm (coord y)
        rw [Real.norm_eq_abs] at h
        nlinarith [sq_abs (g (coord y)), abs_nonneg (g (coord y)), norm_nonneg g])
  let g0 : E := Dfn z₀.2 * f - Λfn z₀.1 • Top f
  let g1 : E := Dfn z.2 * f - Λ • Top f
  have hmono : (∫ y, (g0 (coord y)) ^ 2 ∂μ) ≤
      2 * (∫ y, (g1 (coord y)) ^ 2 ∂μ) +
      4 * ε ^ 2 * (∫ y, (f (coord y)) ^ 2 ∂μ) +
      4 * ε ^ 2 * (∫ y, (Top f (coord y)) ^ 2 ∂μ) := by
    have hhi1 : Integrable (fun y => 2 * (g1 (coord y)) ^ 2) μ := (hint_c g1).const_mul 2
    have hhi2 : Integrable (fun y => 4 * ε ^ 2 * (f (coord y)) ^ 2) μ := (hint_c f).const_mul (4 * ε ^ 2)
    have hhi3 : Integrable (fun y => 4 * ε ^ 2 * (Top f (coord y)) ^ 2) μ :=
      (hint_c (Top f)).const_mul (4 * ε ^ 2)
    have hle := integral_mono (hint_c g0) ((hhi1.add hhi2).add hhi3) hpoint
    have hadd1 := integral_add (hhi1.add hhi2) hhi3
    have hadd2 := integral_add hhi1 hhi2
    simp only [Pi.add_apply] at hle hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul] at hle
    exact hle
  have hTop_eq : (∫ y, (Top f (coord y)) ^ 2 ∂μ) = ∫ y, (V a f y) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    congr 1
    rw [hTop f (coord y)]
    apply V_round ha f
    rw [ray_norm he]
    exact min_eq_left (mem_ball_zero_iff.mp hy).le
  have hTop_bd : (∫ y, (Top f (coord y)) ^ 2 ∂μ) ≤ K1 ^ 2 * ∫ y, (f (coord y)) ^ 2 ∂μ := by
    rw [hTop_eq]
    exact hriesz f
  have hεsq : 4 * C₀ * ε ^ 2 * (1 + K1 ^ 2) ≤ 1 / 2 := by
    have h1 : ε ^ 2 = 1 / (16 * C₀ * (1 + K1 ^ 2)) := Real.sq_sqrt (by positivity)
    rw [h1]
    have hden : 0 < 16 * C₀ * (1 + K1 ^ 2) := by positivity
    field_simp
    linarith
  have hI : 0 ≤ ∫ y, (f (coord y)) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h3 : 4 * ε ^ 2 * (∫ y, (Top f (coord y)) ^ 2 ∂μ) ≤
      4 * ε ^ 2 * (K1 ^ 2 * ∫ y, (f (coord y)) ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_left hTop_bd (by positivity)
  have hchain : (∫ y, (f (coord y)) ^ 2 ∂μ) ≤
      2 * C₀ * (∫ y, (g1 (coord y)) ^ 2 ∂μ) +
      4 * C₀ * ε ^ 2 * (1 + K1 ^ 2) * (∫ y, (f (coord y)) ^ 2 ∂μ) := by
    have h1 : (∫ y, (f (coord y)) ^ 2 ∂μ) ≤ C₀ * (∫ y, (g0 (coord y)) ^ 2 ∂μ) := hbase
    have h2 : C₀ * (∫ y, (g0 (coord y)) ^ 2 ∂μ) ≤
        C₀ * (2 * (∫ y, (g1 (coord y)) ^ 2 ∂μ) +
          4 * ε ^ 2 * (∫ y, (f (coord y)) ^ 2 ∂μ) +
          4 * ε ^ 2 * (K1 ^ 2 * ∫ y, (f (coord y)) ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    linarith
  have hhalf : 4 * C₀ * ε ^ 2 * (1 + K1 ^ 2) * (∫ y, (f (coord y)) ^ 2 ∂μ) ≤
      (1 / 2) * (∫ y, (f (coord y)) ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_right hεsq hI
  have hfinal : (∫ y, (f (coord y)) ^ 2 ∂μ) ≤ 4 * C₀ * ∫ y, (g1 (coord y)) ^ 2 ∂μ := by
    linarith
  exact hfinal

end Coercivity

section AnnulusBounds

variable {a : Parameters}

theorem exists_riesz_exp (ha : a.IsAdmissible) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧ ((a.N : ℝ) - a.alpha) * t < (a.N : ℝ) := by
  have hN : 0 < (a.N : ℝ) := ha.N_pos_real
  have hα : 0 < a.alpha := ha.alpha_pos
  have hNα : 0 < (a.N : ℝ) - a.alpha := sub_pos.mpr ha.alpha_lt_N
  have hgt : 1 < (a.N : ℝ) / ((a.N : ℝ) - a.alpha) := (one_lt_div hNα).mpr (by linarith)
  have hm : 1 < min 2 ((a.N : ℝ) / ((a.N : ℝ) - a.alpha)) := lt_min one_lt_two hgt
  refine ⟨(1 + min 2 ((a.N : ℝ) / ((a.N : ℝ) - a.alpha))) / 2, ?_, ?_, ?_⟩
  · linarith
  · have hle : min 2 ((a.N : ℝ) / ((a.N : ℝ) - a.alpha)) ≤ 2 := min_le_left _ _
    linarith
  · have hle : min 2 ((a.N : ℝ) / ((a.N : ℝ) - a.alpha)) ≤ (a.N : ℝ) / ((a.N : ℝ) - a.alpha) :=
      min_le_right _ _
    have hlt : (1 + min 2 ((a.N : ℝ) / ((a.N : ℝ) - a.alpha))) / 2 <
        (a.N : ℝ) / ((a.N : ℝ) - a.alpha) := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt hNα
    rwa [mul_div_cancel₀ _ hNα.ne'] at hmul

theorem riesz_rpow_integrableOn_ball (ha : a.IsAdmissible) {t : ℝ}
    (_ht0 : 0 < t) (ht : ((a.N : ℝ) - a.alpha) * t < (a.N : ℝ)) (R : ℝ) :
    IntegrableOn (fun u => (rieszKernel a.N a.alpha u) ^ t) (ball (0 : Space a.N) R) volume := by
  have hm : Measurable (rieszKernel a.N a.alpha) := rieszKernel_measurable _ _
  have hn : ∀ x, 0 ≤ rieszKernel a.N a.alpha x := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hdim : 1 ≤ Module.finrank ℝ (Space a.N) := by
    simpa [Space] using ha.1
  have hs : ((a.N : ℝ) - a.alpha) * t < (Module.finrank ℝ (Space a.N) : ℝ) := by
    simpa [Space] using ht
  apply integrableOn_ball_of_norm_le_rpow hdim hs (C := (rieszConstant a.N a.alpha) ^ t)
    ?_ ((hm.pow measurable_const).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hn x) _)]
  have hkx : rieszKernel a.N a.alpha x = ‖rieszKernel a.N a.alpha x‖ :=
    (Real.norm_of_nonneg (hn x)).symm
  rw [hkx, norm_rieszKernel_rpow ha.alpha_pos ha.alpha_lt_N,
    show (a.alpha - (a.N : ℝ)) * t = -(((a.N : ℝ) - a.alpha) * t) by ring]

theorem riesz_rpow_shift_le (ha : a.IsAdmissible) {t : ℝ} (ht0 : 0 < t)
    (ht : ((a.N : ℝ) - a.alpha) * t < (a.N : ℝ)) {S : Set (Space a.N)} (hS : S ⊆ ball 0 2)
    {x : Space a.N} (hx : x ∈ ball 0 2) :
    IntegrableOn (fun w => (rieszKernel a.N a.alpha (x - w)) ^ t) S volume ∧
    (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume) ≤
      ∫ u in ball (0 : Space a.N) 4, (rieszKernel a.N a.alpha u) ^ t ∂volume := by
  have hi4 := riesz_rpow_integrableOn_ball ha ht0 ht 4
  have hn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  let e : Space a.N → Space a.N := fun w => x - w
  have hsub : S ⊆ e ⁻¹' ball 0 4 := fun w hw => by
    rw [mem_preimage, mem_ball_zero_iff]
    have hx' : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
    have hw' : ‖w‖ < 2 := mem_ball_zero_iff.mp (hS hw)
    exact (norm_sub_le x w).trans_lt (by linarith)
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' ball 0 4)) (volume.restrict (ball 0 4)) :=
    (Measure.measurePreserving_sub_left volume x).restrict_preimage measurableSet_ball
  have hie : IntegrableOn (fun w => (rieszKernel a.N a.alpha (x - w)) ^ t) (e ⁻¹' ball 0 4) volume :=
    hmp.integrable_comp_of_integrable hi4
  refine ⟨hie.mono_set hsub, ?_⟩
  have h1 : (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume) ≤
      ∫ w in e ⁻¹' ball 0 4, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume :=
    setIntegral_mono_set hie (Eventually.of_forall fun w => Real.rpow_nonneg (hn _) _)
      (Eventually.of_forall hsub)
  have h2 : (∫ w in e ⁻¹' ball 0 4, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume) =
      ∫ u in ball (0 : Space a.N) 4, (rieszKernel a.N a.alpha u) ^ t ∂volume := by
    have he_meas : MeasurableSet (e ⁻¹' ball 0 4) :=
      measurableSet_ball.preimage (measurable_const.sub measurable_id)
    rw [← integral_indicator he_meas, ← integral_indicator measurableSet_ball]
    have hcomp : (fun w => (e ⁻¹' ball 0 4).indicator (fun w => (rieszKernel a.N a.alpha (x - w)) ^ t) w) =
        fun w => (ball (0 : Space a.N) 4).indicator (fun u => (rieszKernel a.N a.alpha u) ^ t) (x - w) := by
      funext w
      by_cases hw : x - w ∈ ball (0 : Space a.N) 4
      · have hw' : w ∈ e ⁻¹' ball (0 : Space a.N) 4 := hw
        rw [indicator_of_mem hw', indicator_of_mem hw]
      · have hw' : w ∉ e ⁻¹' ball (0 : Space a.N) 4 := hw
        rw [indicator_of_notMem hw', indicator_of_notMem hw]
    rw [hcomp]
    exact integral_sub_left_eq_self _ volume x
  exact h1.trans_eq h2

theorem annulus_riesz_linf (ha : a.IsAdmissible) {t : ℝ} (ht1 : 1 < t)
    (ht : ((a.N : ℝ) - a.alpha) * t < (a.N : ℝ)) {S : Set (Space a.N)}
    (_hSm : MeasurableSet S) (hS : S ⊆ ball 0 2) {x : Space a.N} (hx : x ∈ ball 0 2) :
    let Ct := ∫ u in ball (0 : Space a.N) 4, (rieszKernel a.N a.alpha u) ^ t ∂volume
    (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ≤
      Ct ^ (1 / t) * (volume.real S) ^ (1 - 1 / t) := by
  intro Ct
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hconj : t.HolderConjugate (t / (t - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨ht1, ?_⟩
    have htm1 : t - 1 ≠ 0 := (sub_pos.mpr ht1).ne'
    field_simp
    ring
  have hsh := riesz_rpow_shift_le ha ht0 ht hS hx
  have hn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hfinS : volume S < ⊤ := (measure_mono hS).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hmf : MemLp (fun w => rieszKernel a.N a.alpha (x - w)) (ENNReal.ofReal t) (volume.restrict S) := by
    have hmeas : AEStronglyMeasurable (fun w => rieszKernel a.N a.alpha (x - w)) (volume.restrict S) :=
      ((rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal ht0.le]
    exact hsh.1.congr (Eventually.of_forall fun w => by dsimp only; rw [Real.norm_of_nonneg (hn _)])
  have hmg : MemLp (fun _ : Space a.N => (1 : ℝ)) (ENNReal.ofReal (t / (t - 1))) (volume.restrict S) :=
    memLp_const 1
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun w => hn (x - w)) (Eventually.of_forall fun _ => zero_le_one) hmf hmg
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, Measure.restrict_apply_univ,
    measureReal_def] at hhold
  have hexp : 1 / (t / (t - 1)) = 1 - 1 / t := by
    have htm1 : t - 1 ≠ 0 := (sub_pos.mpr ht1).ne'
    field_simp
  rw [hexp] at hhold
  refine hhold.trans ?_
  have hnonneg : 0 ≤ ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume :=
    integral_nonneg fun w => Real.rpow_nonneg (hn _) _
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hnonneg hsh.2 (by positivity))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)

theorem annulus_riesz_l2 (ha : a.IsAdmissible) {t : ℝ} (ht1 : 1 < t) (ht2 : t < 2)
    (ht : ((a.N : ℝ) - a.alpha) * t < (a.N : ℝ)) {S : Set (Space a.N)}
    (hSm : MeasurableSet S) (hS : S ⊆ ball 0 2) :
    let Ct := ∫ u in ball (0 : Space a.N) 4, (rieszKernel a.N a.alpha u) ^ t ∂volume
    (∫ x in ball (0 : Space a.N) 1,
      (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 ∂volume) ≤
      Ct ^ (2 / t) * (volume.real S) ^ (3 - 2 / t) := by
  intro Ct
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have h2t : 0 < 2 - t := sub_pos.mpr ht2
  have hn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hCt0 : 0 ≤ Ct := integral_nonneg fun u => Real.rpow_nonneg (hn u) _
  have hfinS : volume S < ⊤ := (measure_mono hS).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : Space a.N) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hpt : ∀ x ∈ ball (0 : Space a.N) 1,
      (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 ≤
        (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume) *
          (Ct ^ ((2 - t) / t) * (volume.real S) ^ ((2 * t - 2) / t)) := by
    intro x hx1
    have hx2 : x ∈ ball (0 : Space a.N) 2 := ball_subset_ball (by norm_num) hx1
    have hsh := riesz_rpow_shift_le ha ht0 ht hS hx2
    have hmeasK : Measurable (fun w : Space a.N => rieszKernel a.N a.alpha (x - w)) :=
      (rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)
    -- Step 1: Holder on K^{2 - t} * 1 with p1 = t / (2 - t), q1 = t / (2t - 2)
    have hp1q1 : (t / (2 - t)).HolderConjugate (t / (2 * t - 2)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div h2t).mpr (by linarith), ?_⟩
      have h2tm : 2 * t - 2 ≠ 0 := by linarith
      field_simp
      ring
    have hm1 : MemLp (fun w => (rieszKernel a.N a.alpha (x - w)) ^ (2 - t))
        (ENNReal.ofReal (t / (2 - t))) (volume.restrict S) := by
      have hmeas1 : AEStronglyMeasurable (fun w => (rieszKernel a.N a.alpha (x - w)) ^ (2 - t))
          (volume.restrict S) := (hmeasK.pow measurable_const).aestronglyMeasurable
      refine (integrable_norm_rpow_iff hmeas1
        (ENNReal.ofReal_pos.mpr (div_pos ht0 h2t)).ne' ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal (div_pos ht0 h2t).le]
      exact hsh.1.congr (Eventually.of_forall fun w => by
        dsimp only
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _),
          ← Real.rpow_mul (hn _), mul_div_cancel₀ _ h2t.ne'])
    have h2t_int : IntegrableOn (fun w => (rieszKernel a.N a.alpha (x - w)) ^ (2 - t)) S volume :=
      hm1.integrable (by rw [ENNReal.one_le_ofReal]; exact (one_lt_div h2t).mpr (by linarith) |>.le)
    have hhold1 := integral_mul_le_Lp_mul_Lq_of_nonneg hp1q1
      (Eventually.of_forall fun w => Real.rpow_nonneg (hn _) _)
      (Eventually.of_forall fun _ => zero_le_one) hm1 (memLp_const 1)
    simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, Measure.restrict_apply_univ,
      measureReal_def] at hhold1
    have hhold1' : (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ (2 - t) ∂volume) ≤
        Ct ^ ((2 - t) / t) * (volume.real S) ^ ((2 * t - 2) / t) := by
      have he1 : (∫ w in S, ((rieszKernel a.N a.alpha (x - w)) ^ (2 - t)) ^ (t / (2 - t)) ∂volume) =
          ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        rw [← Real.rpow_mul (hn _), mul_div_cancel₀ _ h2t.ne']
      rw [he1, one_div_div, one_div_div] at hhold1
      exact hhold1.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (integral_nonneg fun w => Real.rpow_nonneg (hn _) _) hsh.2 (by positivity))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    -- Step 2: Cauchy-Schwarz K = K^{t/2} * K^{(2-t)/2}
    have hcs_conj : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
    have hmf2 : MemLp (fun w => (rieszKernel a.N a.alpha (x - w)) ^ (t / 2))
        (ENNReal.ofReal 2) (volume.restrict S) := by
      have hmeas2 : AEStronglyMeasurable (fun w => (rieszKernel a.N a.alpha (x - w)) ^ (t / 2))
          (volume.restrict S) := (hmeasK.pow measurable_const).aestronglyMeasurable
      refine (integrable_norm_rpow_iff hmeas2 (by norm_num) ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal (by norm_num)]
      exact hsh.1.congr (Eventually.of_forall fun w => by
        dsimp only
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _), ← Real.rpow_mul (hn _),
          div_mul_cancel₀ _ two_ne_zero])
    have hmg2 : MemLp (fun w => (rieszKernel a.N a.alpha (x - w)) ^ ((2 - t) / 2))
        (ENNReal.ofReal 2) (volume.restrict S) := by
      have hmeas3 : AEStronglyMeasurable (fun w => (rieszKernel a.N a.alpha (x - w)) ^ ((2 - t) / 2))
          (volume.restrict S) := (hmeasK.pow measurable_const).aestronglyMeasurable
      refine (integrable_norm_rpow_iff hmeas3 (by norm_num) ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal (by norm_num)]
      exact h2t_int.congr (Eventually.of_forall fun w => by
        dsimp only
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _), ← Real.rpow_mul (hn _),
          div_mul_cancel₀ _ two_ne_zero])
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hcs_conj
      (Eventually.of_forall fun w => Real.rpow_nonneg (hn _) _)
      (Eventually.of_forall fun w => Real.rpow_nonneg (hn _) _) hmf2 hmg2
    have hprod : (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ (t / 2) *
        (rieszKernel a.N a.alpha (x - w)) ^ ((2 - t) / 2) ∂volume) =
        ∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← Real.rpow_add_of_nonneg (hn _) (by positivity) (by positivity),
        show t / 2 + (2 - t) / 2 = 1 by ring, Real.rpow_one]
    have hsq1 : (∫ w in S, ((rieszKernel a.N a.alpha (x - w)) ^ (t / 2)) ^ (2 : ℝ) ∂volume) =
        ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← Real.rpow_mul (hn _), div_mul_cancel₀ _ two_ne_zero]
    have hsq2 : (∫ w in S, ((rieszKernel a.N a.alpha (x - w)) ^ ((2 - t) / 2)) ^ (2 : ℝ) ∂volume) =
        ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ (2 - t) ∂volume := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← Real.rpow_mul (hn _), div_mul_cancel₀ _ two_ne_zero]
    rw [hprod, hsq1, hsq2] at hcs
    have hI0 : 0 ≤ ∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume :=
      integral_nonneg fun w => hn _
    have hA0 : 0 ≤ ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume :=
      integral_nonneg fun w => Real.rpow_nonneg (hn _) _
    have hB0 : 0 ≤ ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ (2 - t) ∂volume :=
      integral_nonneg fun w => Real.rpow_nonneg (hn _) _
    have hcs_sq : (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 ≤
        (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume) *
        (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ (2 - t) ∂volume) := by
      have h1 : (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 ≤
          ((∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume) ^ (1 / (2 : ℝ)) *
            (∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ (2 - t) ∂volume) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hI0 hcs 2
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul hA0, ← Real.rpow_mul hB0] at h1
      norm_num at h1
      exact h1
    exact hcs_sq.trans (mul_le_mul_of_nonneg_left hhold1' hA0)
  -- Step 3: Product integrability and Fubini on ball 0 1 × S
  let μ1 := volume.restrict (ball (0 : Space a.N) 1)
  let μS := volume.restrict S
  have hprod_int : Integrable (fun z : Space a.N × Space a.N =>
      (rieszKernel a.N a.alpha (z.1 - z.2)) ^ t) (μ1.prod μS) := by
    have hmeasP : AEStronglyMeasurable (fun z : Space a.N × Space a.N =>
        (rieszKernel a.N a.alpha (z.1 - z.2)) ^ t) (μ1.prod μS) :=
      (((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).pow
        measurable_const).aestronglyMeasurable
    rw [integrable_prod_iff hmeasP]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact (riesz_rpow_shift_le ha ht0 ht hS (ball_subset_ball (by norm_num) hx)).1
    · refine (integrable_const Ct).mono'
        (hmeasP.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
      have heq : (∫ w, ‖(rieszKernel a.N a.alpha (x - w)) ^ t‖ ∂μS) =
          ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume := by
        apply integral_congr_ae
        filter_upwards with w
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _)]
      rw [heq]
      exact (riesz_rpow_shift_le ha ht0 ht hS (ball_subset_ball (by norm_num) hx)).2
  have hfub : (∫ x in ball (0 : Space a.N) 1, ∫ w in S, (rieszKernel a.N a.alpha (x - w)) ^ t ∂volume) ≤
      volume.real S * Ct := by
    change (∫ x, ∫ w, (rieszKernel a.N a.alpha (x - w)) ^ t ∂μS ∂μ1) ≤ _
    rw [integral_integral_swap hprod_int]
    have hdom : ∀ᵐ w ∂μS, (∫ x, (rieszKernel a.N a.alpha (x - w)) ^ t ∂μ1) ≤ Ct := by
      filter_upwards [ae_restrict_mem hSm] with w hw
      have hsym : (∫ x, (rieszKernel a.N a.alpha (x - w)) ^ t ∂μ1) =
          ∫ x in ball (0 : Space a.N) 1, (rieszKernel a.N a.alpha (w - x)) ^ t ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        have hkn : rieszKernel a.N a.alpha (x - w) = rieszKernel a.N a.alpha (w - x) := by
          rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
          dsimp
          rw [norm_sub_rev]
        rw [hkn]
      rw [hsym]
      exact (riesz_rpow_shift_le ha ht0 ht (ball_subset_ball (by norm_num)) (hS hw)).2
    have h1 := integral_mono_ae hprod_int.integral_prod_right (integrable_const Ct) hdom
    simpa only [integral_const, smul_eq_mul, μS, Measure.restrict_apply_univ, measureReal_def] using h1
  -- Step 4: Integrate hpt over ball 0 1
  have hmeas_lhs : AEStronglyMeasurable
      (fun x => (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2) μ1 := by
    have hmK : AEStronglyMeasurable (fun z : Space a.N × Space a.N =>
        rieszKernel a.N a.alpha (z.1 - z.2)) (μ1.prod μS) :=
      ((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    exact (hmK.integral_prod_right').pow 2
  have h_int_lhs : Integrable
      (fun x => (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2) μ1 := by
    refine (hprod_int.integral_prod_left.mul_const
      (Ct ^ ((2 - t) / t) * (volume.real S) ^ ((2 * t - 2) / t))).mono' hmeas_lhs ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x hx
  have hmain := integral_mono_ae h_int_lhs
    (hprod_int.integral_prod_left.mul_const (Ct ^ ((2 - t) / t) * (volume.real S) ^ ((2 * t - 2) / t)))
    ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hpt))
  rw [integral_mul_const] at hmain
  have hbound : (∫ x in ball (0 : Space a.N) 1,
      (∫ w in S, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 ∂volume) ≤
      (volume.real S * Ct) * (Ct ^ ((2 - t) / t) * (volume.real S) ^ ((2 * t - 2) / t)) :=
    hmain.trans (mul_le_mul_of_nonneg_right hfub (by positivity))
  refine hbound.trans_eq ?_
  have hvS0 : 0 ≤ volume.real S := ENNReal.toReal_nonneg
  calc (volume.real S * Ct) * (Ct ^ ((2 - t) / t) * (volume.real S) ^ ((2 * t - 2) / t))
      = (Ct * Ct ^ ((2 - t) / t)) * (volume.real S * (volume.real S) ^ ((2 * t - 2) / t)) := by ring
    _ = Ct ^ (2 / t) * (volume.real S) ^ (3 - 2 / t) := by
        have hCeq : Ct * Ct ^ ((2 - t) / t) = Ct ^ (2 / t) := by
          conv_lhs => lhs; rw [← Real.rpow_one Ct]
          rw [← Real.rpow_add_of_nonneg hCt0 zero_le_one (by positivity)]
          congr 1; field_simp; ring
        have hVeq : volume.real S * (volume.real S) ^ ((2 * t - 2) / t) =
            (volume.real S) ^ (3 - 2 / t) := by
          conv_lhs => lhs; rw [← Real.rpow_one (volume.real S)]
          rw [← Real.rpow_add_of_nonneg hvS0 zero_le_one (div_nonneg (by linarith) ht0.le)]
          congr 1; field_simp; ring
        rw [hCeq, hVeq]

theorem annulus_volume_real (hN : 1 ≤ a.N) {r : ℝ} (hr : 1 ≤ r) :
    volume.real (ball (0 : Space a.N) r \ ball (0 : Space a.N) 1) =
      (r ^ a.N - 1) * volume.real (ball (0 : Space a.N) 1) := by
  have hsub : ball (0 : Space a.N) 1 ⊆ ball (0 : Space a.N) r := ball_subset_ball hr
  have hfin : volume (ball (0 : Space a.N) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [measureReal_def, measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne]
  have hdim : Module.finrank ℝ (Space a.N) = a.N := by simp [Space]
  have : Nontrivial (Space a.N) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  rw [Measure.addHaar_ball volume (0 : Space a.N) hr0, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr0 _), ← measureReal_def]
  ring

end AnnulusBounds

end Tf079Part02
