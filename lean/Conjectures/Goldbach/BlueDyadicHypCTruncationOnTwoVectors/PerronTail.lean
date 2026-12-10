import Conjectures.Goldbach.BlueDyadicHypCTruncationOnTwoVectors.PerronBase

open ConditionalGoldbach GoldbachSpectral435 MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace BPC

set_option maxHeartbeats 1000000 in
theorem window_bound : ∃ Cw : ℝ, 0 < Cw ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 20 → ∀ t₀ : ℝ,
    ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 ≤
      Cw * logB N t₀ ^ 2 / δ := by
  have hl : 0 < Real.log (12 / 11 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * Real.pi / Real.log (12 / 11) ^ 2 + 2 * (130200 / (15 / 8)) ^ 2, by positivity, ?_⟩
  intro N _ hN4 grh χ hχ δ hδ hδ20 t₀
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  let c : ℂ := ⟨2, t₀⟩
  let f : ℂ → ℂ := χ.LFunction
  set B : ℝ := 100 * (N : ℝ) * (5 + |t₀|) ^ 2 with hBdef
  have hB2 : 2 ≤ B := by
    have h1 : (25 : ℝ) ≤ (5 + |t₀|) ^ 2 := by nlinarith [abs_nonneg t₀]
    nlinarith
  have hfan : AnalyticOnNhd ℂ f (Metric.closedBall c (15 / 8)) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hfc : (1 / 4 : ℝ) ≤ ‖f c‖ := Goldbach.one_fourth_le_norm_LFunction_anchor χ t₀
  have hf0 : f c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfc
    norm_num at hfc
  have hcn : ‖c‖ ≤ 2 + |t₀| := by
    have := Complex.norm_le_abs_re_add_abs_im c
    simpa [c] using this
  have hfB : ∀ w ∈ Metric.closedBall c (24 / 25 * (15 / 8)), ‖f w‖ ≤ B * ‖f c‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre : (1 / 8 : ℝ) ≤ w.re := by
      have h1 : |(w - c).re| ≤ ‖w - c‖ := Complex.abs_re_le_norm _
      have h2 : (w - c).re = w.re - 2 := by simp [c]
      rw [h2] at h1
      have := (abs_le.mp h1).1
      linarith
    have hb := GoldbachGrhGrowth.norm_regularizedLFunction_le χ hre
    rw [ite_eq_right hχ] at hb
    have hwn : ‖w‖ ≤ 4 + |t₀| := by
      have := norm_add_le (w - c) c
      rw [sub_add_cancel] at this
      linarith
    have h3 : (1 + ‖w‖) ^ 2 ≤ (5 + |t₀|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : (0 : ℝ) ≤ 25 * N := by positivity
    calc ‖f w‖ ≤ 25 * (N : ℝ) * (1 + ‖w‖) ^ 2 := hb
      _ ≤ 25 * (N : ℝ) * (5 + |t₀|) ^ 2 := mul_le_mul_of_nonneg_left h3 h4
      _ = B * (1 / 4) := by rw [hBdef]; ring
      _ ≤ B * ‖f c‖ := mul_le_mul_of_nonneg_left hfc (by linarith)
  obtain ⟨Z, hZ, hcount, hpf⟩ := GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk
    (by norm_num : (0 : ℝ) < 15 / 8) hfan hf0 hB2 hfB
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  set M : ℝ := Real.log B / Real.log (12 / 11) with hMdef
  set D : ℝ := 130200 / (15 / 8) * Real.log B with hDdef
  have hM0 : 0 ≤ M := by positivity
  have hZre : ∀ ρ ∈ Z, ρ.re ≤ 1 / 2 := by
    intro ρ hρ
    have h1 : ρ ∈ {ρ ∈ Metric.closedBall c (22 / 25 * (15 / 8)) | f ρ = 0} := by
      rw [← hZ]
      exact hρ
    by_contra hc
    exact LFunction_ne_zero_of_GRH grh χ hχ (not_le.mp hc) h1.2
  have hord : ∀ ρ ∈ Z, (0 : ℝ) ≤ (analyticOrderNatAt f ρ : ℝ) := fun ρ _ => Nat.cast_nonneg _
  have hpt : ∀ t ∈ Icc (t₀ - 2 / 5) (t₀ + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 ≤
      2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
        2 * D ^ 2 := by
    intro t ht
    set s : ℂ := 1 / 2 + line δ t with hsdef
    have hsre : s.re = 1 / 2 + δ := by
      rw [hsdef, Complex.add_re, line_re]
      norm_num
    have hsim : s.im = t := by
      rw [hsdef, Complex.add_im, line_im]
      norm_num
    have hmem : s ∈ Metric.closedBall c (83 / 100 * (15 / 8)) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hsre, hsim]
      have h1 : |t - t₀| ≤ 2 / 5 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : (t - t₀) ^ 2 ≤ (2 / 5) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      simp only [c]
      nlinarith
    have hfs : f s ≠ 0 := LFunction_ne_zero_of_GRH grh χ hχ (by rw [hsre]; linarith)
    have h1 := hpf s hmem hfs
    have hld : logDerivative χ (line δ t) = logDeriv f s := rfl
    have hterm : ∀ ρ ∈ Z, ‖(analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
        (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) := by
      intro ρ hρ
      have hpos : 0 < δ ^ 2 + (t - ρ.im) ^ 2 := by positivity
      have h2 : Real.sqrt (δ ^ 2 + (t - ρ.im) ^ 2) ≤ ‖s - ρ‖ := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨norm_nonneg _, ?_⟩
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hsre, hsim]
        have h3 := hZre ρ hρ
        nlinarith
      have h4 : 0 < Real.sqrt (δ ^ 2 + (t - ρ.im) ^ 2) := Real.sqrt_pos.mpr hpos
      rw [norm_div, Complex.norm_natCast, Real.sqrt_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact inv_anti₀ h4 h2
    have h5 : ‖logDeriv f s‖ ≤
        (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)) + D := by
      have h6 := norm_sub_norm_le (logDeriv f s) (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ))
      have h7 := (norm_sum_le Z (fun ρ => (analyticOrderNatAt f ρ : ℂ) / (s - ρ))).trans
        (Finset.sum_le_sum hterm)
      linarith
    have h8 := ws_cs Z (fun ρ => (analyticOrderNatAt f ρ : ℝ))
      (fun ρ => Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)) hord
    have h9 : ∀ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) ^ 2 =
        (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹ := by
      intro ρ _
      rw [Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl h9] at h8
    set S1 := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)
    set S2 := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹
    have hS2 : 0 ≤ S2 := Finset.sum_nonneg (fun ρ hρ => mul_nonneg (hord ρ hρ) (by positivity))
    have hS1 : 0 ≤ S1 := Finset.sum_nonneg (fun ρ hρ => mul_nonneg (hord ρ hρ) (Real.sqrt_nonneg _))
    have h10 : S1 ^ 2 ≤ M * S2 := h8.trans (mul_le_mul_of_nonneg_right hcount hS2)
    rw [hld]
    have h11 : ‖logDeriv f s‖ ^ 2 ≤ (S1 + D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (S1 - D)]
  have hi1 : ∀ ρ ∈ Z, IntegrableOn (fun t : ℝ =>
      (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)
      (Icc (t₀ - 2 / 5) (t₀ + 2 / 5)) :=
    fun ρ _ => ((cauchy_integrable hδ ρ.im).const_mul _).integrableOn
  have hi2 : IntegrableOn (fun t : ℝ =>
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)
      (Icc (t₀ - 2 / 5) (t₀ + 2 / 5)) := integrable_finsetSum Z hi1
  have hint : IntegrableOn (fun t : ℝ =>
      2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) + 2 * D ^ 2)
      (Icc (t₀ - 2 / 5) (t₀ + 2 / 5)) :=
    (hi2.const_mul _).add (integrableOn_const (by simp))
  have hstep1 : ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 ≤
      ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
        (2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
          2 * D ^ 2) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => sq_nonneg _)
    · exact hint
    · exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpt)
  have hstep2 : ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
      (2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
        2 * D ^ 2) ≤ 2 * M * (M * (Real.pi / δ)) + 2 * D ^ 2 := by
    rw [integral_add (hi2.const_mul _) (integrableOn_const (by simp)), integral_const_mul,
      integral_finsetSum Z hi1]
    have hvol : (∫ _t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5), (2 * D ^ 2 : ℝ)) ≤ 2 * D ^ 2 := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have h0 : 0 ≤ 2 * D ^ 2 := by positivity
      simp only [smul_eq_mul]
      nlinarith
    have hsum : ∑ ρ ∈ Z, ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
        (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤ M * (Real.pi / δ) := by
      have hle : ∀ ρ ∈ Z, ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
          (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤
          (analyticOrderNatAt f ρ : ℝ) * (Real.pi / δ) := by
        intro ρ hρ
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (hord ρ hρ)
        rw [← cauchy_integral hδ ρ.im]
        exact setIntegral_le_integral (cauchy_integrable hδ ρ.im)
          (Filter.Eventually.of_forall (fun t => by positivity))
      refine (Finset.sum_le_sum hle).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    have h2M : 0 ≤ 2 * M := by positivity
    linarith [mul_le_mul_of_nonneg_left hsum h2M]
  refine (hstep1.trans hstep2).trans ?_
  have hlb : logB N t₀ = Real.log B := rfl
  rw [hlb, hMdef, hDdef]
  have hd1 : 1 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hLB2 : 0 ≤ Real.log B ^ 2 := sq_nonneg _
  have e1 : 2 * (Real.log B / Real.log (12 / 11)) *
      (Real.log B / Real.log (12 / 11) * (Real.pi / δ)) =
      2 * Real.pi / Real.log (12 / 11) ^ 2 * Real.log B ^ 2 * (1 / δ) := by
    field_simp
  have e2 : 2 * (130200 / (15 / 8) * Real.log B) ^ 2 ≤
      2 * (130200 / (15 / 8)) ^ 2 * Real.log B ^ 2 * (1 / δ) := by
    have h0 : 0 ≤ 2 * (130200 / (15 / 8) : ℝ) ^ 2 * Real.log B ^ 2 := by positivity
    calc 2 * (130200 / (15 / 8) * Real.log B) ^ 2
        = 2 * (130200 / (15 / 8) : ℝ) ^ 2 * Real.log B ^ 2 * 1 := by ring
      _ ≤ 2 * (130200 / (15 / 8) : ℝ) ^ 2 * Real.log B ^ 2 * (1 / δ) :=
        mul_le_mul_of_nonneg_left hd1 h0
  rw [e1]
  have e3 : (2 * Real.pi / Real.log (12 / 11) ^ 2 + 2 * (130200 / (15 / 8)) ^ 2) *
      Real.log B ^ 2 / δ = 2 * Real.pi / Real.log (12 / 11) ^ 2 * Real.log B ^ 2 * (1 / δ) +
      2 * (130200 / (15 / 8)) ^ 2 * Real.log B ^ 2 * (1 / δ) := by ring
  rw [e3]
  linarith

theorem log_ge_one {N : ℕ} (hN4 : 4 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  linarith [Real.exp_one_lt_three]

theorem logB_sq_le (N : ℕ) (hN4 : 4 ≤ N) (t : ℝ) :
    logB N t ^ 2 ≤ 16129 * Real.log N ^ 2 * (1 + |t|) ^ (1 / 4 : ℝ) := by
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hL := log_ge_one hN4
  have habs := abs_nonneg t
  have hpos : 0 < 1 + |t| := by positivity
  have h1 : logB N t = Real.log 100 + Real.log N + 2 * Real.log (5 + |t|) := by
    unfold logB
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have h100 : Real.log 100 ≤ 100 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    linarith
  have h5 : Real.log (5 + |t|) ≤ 5 + Real.log (1 + |t|) := by
    have h6 : Real.log (5 + |t|) ≤ Real.log (5 * (1 + |t|)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hpos.ne'] at h6
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have h7 : Real.log (1 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 8 : ℝ) := by
    have := Real.log_le_rpow_div hpos.le (by norm_num : (0 : ℝ) < 1 / 8)
    calc Real.log (1 + |t|) ≤ (1 + |t|) ^ (1 / 8 : ℝ) / (1 / 8) := this
      _ = 8 * (1 + |t|) ^ (1 / 8 : ℝ) := by ring
  have h8 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h9 : 0 ≤ logB N t := by
    unfold logB
    apply Real.log_nonneg
    have : (25 : ℝ) ≤ (5 + |t|) ^ 2 := by nlinarith
    nlinarith
  have h10 : logB N t ≤ 127 * Real.log N * (1 + |t|) ^ (1 / 8 : ℝ) := by
    rw [h1]
    have h11 : Real.log 100 + Real.log N + 2 * Real.log (5 + |t|) ≤
        111 * Real.log N + 16 * (1 + |t|) ^ (1 / 8 : ℝ) := by nlinarith
    have h12 : 0 ≤ Real.log (N : ℝ) * ((1 + |t|) ^ (1 / 8 : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h13 : 0 ≤ (Real.log (N : ℝ) - 1) * (1 + |t|) ^ (1 / 8 : ℝ) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h14 : ((1 + |t|) ^ (1 / 8 : ℝ)) ^ 2 = (1 + |t|) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  calc logB N t ^ 2 ≤ (127 * Real.log N * (1 + |t|) ^ (1 / 8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h9 h10 2
    _ = 16129 * Real.log N ^ 2 * (1 + |t|) ^ (1 / 4 : ℝ) := by
        rw [mul_pow, mul_pow, h14]
        norm_num

theorem line_ms : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 20 →
    ∫ t : ℝ, ‖logDerivative χ (line δ t) / (1 + line δ t)‖ ^ 2 ≤ C * Real.log N ^ 2 / δ := by
  obtain ⟨Cw, hCw, hwin⟩ := window_bound
  refine ⟨5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) + 1, by
    have := Jdecay_nonneg
    positivity, ?_⟩
  intro N _ hN4 grh χ hχ δ hδ hδ20
  have hJ := Jdecay_nonneg
  have hL := log_ge_one hN4
  let W : ℝ → ℝ := fun t => ‖logDerivative χ (line δ t) / (1 + line δ t)‖ ^ 2
  have hlc := logDeriv_line_cont N grh χ hχ hδ
  have hne : ∀ t : ℝ, (1 : ℂ) + line δ t ≠ 0 := fun t =>
    one_add_ne_zero (by rw [line_re]; exact hδ.le)
  have hWc : Continuous W := by
    apply Continuous.pow
    apply Continuous.norm
    apply hlc.div
    · unfold line
      fun_prop
    · exact hne
  obtain ⟨Bq, _, hBq⟩ := logDeriv_quarter N hN4 grh (a := δ) (b := δ) hδ le_rfl
  have hWb := quarter_bound hδ (logDerivative χ) Bq (hBq χ hχ) δ ⟨le_rfl, le_rfl⟩
  have hWint : Integrable W := by
    refine Integrable.mono' (hardy_decay_integrable.const_mul (4 * Bq ^ 2))
      hWc.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hWb t
  let k : ℝ → ℝ := Set.indicator (Icc (-(2 / 5 : ℝ)) (2 / 5)) (fun _ => (1 : ℝ))
  have hk : Integrable k :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hkint : ∫ x : ℝ, k x = 4 / 5 := by
    simp only [k]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hconv := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) (ν := volume) hWint hk
  rw [hkint] at hconv
  have hcx : ∀ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x =
      ∫ t in Icc (x - 2 / 5) (x + 2 / 5), W t := by
    intro x
    rw [MeasureTheory.convolution_def, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [ContinuousLinearMap.mul_apply', k, Set.indicator]
    by_cases ht : t ∈ Icc (x - 2 / 5) (x + 2 / 5)
    · have h2 : x - t ∈ Icc (-(2 / 5 : ℝ)) (2 / 5) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [if_pos ht, if_pos h2, mul_one]
    · have h2 : x - t ∉ Icc (-(2 / 5 : ℝ)) (2 / 5) := by
        intro h3
        exact ht ⟨by linarith [h3.2], by linarith [h3.1]⟩
      rw [if_neg ht, if_neg h2, mul_zero]
  have hG : ∀ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x ≤
      (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
    intro x
    rw [hcx x]
    have hx : 0 < 1 + |x| := by positivity
    have hpt : ∀ t ∈ Icc (x - 2 / 5) (x + 2 / 5),
        W t ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ * ‖logDerivative χ (line δ t)‖ ^ 2 := by
      intro t ht
      have h1 := one_add_line_norm_lower hδ.le t
      have h2 : |x| - 2 / 5 ≤ |t| := by
        have h3 : |x| ≤ |t| + |x - t| := by
          have := abs_add_le t (x - t)
          rwa [add_sub_cancel] at this
        have h4 : |x - t| ≤ 2 / 5 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      have h5 : 3 / 10 * (1 + |x|) ≤ ‖1 + line δ t‖ := by linarith [abs_nonneg x]
      have h6 : 0 < ‖1 + line δ t‖ := lt_of_lt_of_le (by positivity) h5
      have h7 : (3 / 10 * (1 + |x|)) ^ 2 ≤ ‖1 + line δ t‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h5 2
      simp only [W]
      rw [norm_div, div_pow, div_le_iff₀ (by positivity)]
      have h8 : 0 ≤ ‖logDerivative χ (line δ t)‖ ^ 2 := sq_nonneg _
      have h9 : (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * (3 / 10 * (1 + |x|)) ^ 2 = 1 := by
        field_simp
        ring
      calc ‖logDerivative χ (line δ t)‖ ^ 2
          = (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * (3 / 10 * (1 + |x|)) ^ 2 *
              ‖logDerivative χ (line δ t)‖ ^ 2 := by rw [h9, one_mul]
        _ ≤ (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * ‖1 + line δ t‖ ^ 2 *
              ‖logDerivative χ (line δ t)‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ h8
            apply mul_le_mul_of_nonneg_left h7
            positivity
        _ = _ := by ring
    have hci : IntegrableOn (fun t : ℝ => (100 / 9) * ((1 + |x|) ^ 2)⁻¹ *
        ‖logDerivative χ (line δ t)‖ ^ 2) (Icc (x - 2 / 5) (x + 2 / 5)) :=
      (Continuous.mul continuous_const (hlc.norm.pow 2)).integrableOn_Icc
    have h1 := setIntegral_mono_on hWint.integrableOn hci measurableSet_Icc hpt
    rw [integral_const_mul] at h1
    have h2 := hwin N hN4 grh χ hχ δ hδ hδ20 x
    have h3 := logB_sq_le N hN4 x
    have h4 : 0 ≤ (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ := by positivity
    have h5 : ((1 + |x|) ^ 2)⁻¹ * (1 + |x|) ^ (1 / 4 : ℝ) ≤ (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 + |x|) 2, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x])
      norm_num
    calc ∫ t in Icc (x - 2 / 5) (x + 2 / 5), W t
        ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ *
            ∫ t in Icc (x - 2 / 5) (x + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 := h1
      _ ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ * (Cw * logB N x ^ 2 / δ) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ *
            (Cw * (16129 * Real.log N ^ 2 * (1 + |x|) ^ (1 / 4 : ℝ)) / δ) := by
          apply mul_le_mul_of_nonneg_left _ h4
          apply div_le_div_of_nonneg_right _ hδ.le
          exact mul_le_mul_of_nonneg_left h3 hCw.le
      _ = (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) *
            (((1 + |x|) ^ 2)⁻¹ * (1 + |x|) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left h5
          positivity
  have hmono : ∫ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x ≤
      (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * Jdecay := by
    rw [Jdecay, ← integral_const_mul]
    apply integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall (fun x => ?_)
      rw [hcx x]
      exact setIntegral_nonneg measurableSet_Icc (fun t _ => sq_nonneg _)
    · exact hardy_decay_integrable.const_mul _
    · exact Filter.Eventually.of_forall hG
  rw [hconv, ContinuousLinearMap.mul_apply'] at hmono
  have hW0 : 0 ≤ ∫ t : ℝ, W t := integral_nonneg (fun t => sq_nonneg _)
  have hfin : ∫ t : ℝ, W t ≤ 5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) * (Real.log N ^ 2 / δ) := by
    have e : (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * Jdecay =
        (100 / 9 * Cw * 16129 * Jdecay) * (Real.log N ^ 2 / δ) := by ring
    rw [e] at hmono
    linarith
  have hpos : 0 ≤ Real.log (N : ℝ) ^ 2 / δ := by positivity
  calc ∫ t : ℝ, W t ≤ 5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) * (Real.log N ^ 2 / δ) := hfin
    _ ≤ (5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) + 1) * (Real.log N ^ 2 / δ) := by nlinarith
    _ = _ := by ring

/-! ### The same function in two Hardy spaces -/

theorem hardyWeight_le {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₂) (hb : b₂ ≤ b₁) (τ : ℝ) :
    hardyWeight a₂ b₂ τ ≤ 2 * hardyWeight a₁ b₁ τ := by
  unfold hardyWeight
  have p1 := Real.exp_pos (2 * a₁ * τ)
  have p2 := Real.exp_pos (2 * b₁ * τ)
  rcases le_total 0 τ with h | h
  · have h1 : Real.exp (2 * a₂ * τ) ≤ Real.exp (2 * b₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (2 * b₂ * τ) ≤ Real.exp (2 * b₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · have h1 : Real.exp (2 * a₂ * τ) ≤ Real.exp (2 * a₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (2 * b₂ * τ) ≤ Real.exp (2 * a₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith

theorem hardyMeasure_le {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₂) (hb : b₂ ≤ b₁) :
    hardyMeasure a₂ b₂ ≤ (2 : ENNReal) • hardyMeasure a₁ b₁ := by
  unfold hardyMeasure
  rw [← withDensity_smul' _ _ (by norm_num)]
  apply withDensity_mono
  refine Filter.Eventually.of_forall (fun τ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (hardyWeight_le ha hab hb τ)

theorem hardyMeasure_ac (a b : ℝ) : hardyMeasure a b ≪ (volume : Measure ℝ) :=
  withDensity_absolutelyContinuous _ _

theorem fl_of_ae {a b : ℝ} (φ : HardySpace a b) (g : ℝ → ℂ) (h : (φ : ℝ → ℂ) =ᵐ[volume] g)
    (s : ℂ) : fourierLaplace φ s =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, g τ * Complex.exp (s * τ) := by
  unfold fourierLaplace
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with τ hτ
  rw [hτ]

theorem cross_space {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ < b₂) (hb : b₂ ≤ b₁)
    (ψ : HardySpace a₁ b₁) (g : ℝ → ℂ) (hg : MemLp g 2 (hardyMeasure a₂ b₂))
    (h : ∀ s ∈ strip a₂ b₂, fourierLaplace ψ s =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, g τ * Complex.exp (s * τ)) :
    (ψ : ℝ → ℂ) =ᵐ[volume] g := by
  have hm : MemLp (ψ : ℝ → ℂ) 2 (hardyMeasure a₂ b₂) :=
    (Lp.memLp ψ).of_measure_le_smul (by norm_num) (hardyMeasure_le ha hab.le hb)
  have h1 := (volume_absolutelyContinuous_hardyMeasure a₂ b₂).ae_eq hm.coeFn_toLp
  have h2 := (volume_absolutelyContinuous_hardyMeasure a₂ b₂).ae_eq hg.coeFn_toLp
  have heq : hm.toLp (ψ : ℝ → ℂ) = hg.toLp g := by
    apply fourierLaplace_injective_strip hab
    intro s hs
    rw [fl_of_ae _ _ h1 s, fl_of_ae _ _ h2 s]
    exact h s hs
  have h3 : (hm.toLp (ψ : ℝ → ℂ) : ℝ → ℂ) =ᵐ[volume] (hg.toLp g : ℝ → ℂ) := by rw [heq]
  exact h1.symm.trans (h3.trans h2)

/-! ### Step functions -/

def stepF (c : ℕ → ℂ) (τ : ℝ) : ℂ :=
  (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊, c n

theorem stepF_measurable (c : ℕ → ℂ) : Measurable (stepF c) := by
  unfold stepF
  apply Measurable.mul
  · exact Complex.measurable_ofReal.comp Real.measurable_exp
  · exact (measurable_from_nat (f := fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, c n)).comp
      (Nat.measurable_floor.comp (Real.measurable_exp.comp measurable_neg))

theorem mem_step {τ : ℝ} {n : ℕ} :
    n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ ↔ 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (-τ) := by
  rw [Finset.mem_Icc, Nat.le_floor_iff (Real.exp_pos _).le]

theorem stepF_zero_of_pos (c : ℕ → ℂ) {τ : ℝ} (hτ : 0 < τ) : stepF c τ = 0 := by
  have h : ⌊Real.exp (-τ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    calc Real.exp (-τ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  unfold stepF
  rw [h]
  simp

def stepTerm (c : ℕ → ℂ) (s : ℂ) (n : ℕ) (τ : ℝ) : ℂ := by
  classical
  exact if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (-τ) then c n * Complex.exp ((1 + s) * τ) else 0

theorem stepF_tsum (c : ℕ → ℂ) (s : ℂ) (τ : ℝ) :
    stepF c τ * Complex.exp (s * τ) = ∑' n : ℕ, stepTerm c s n τ := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp (-τ)⌋₊) (fun n hn => by
    unfold stepTerm
    rw [if_neg (fun h => hn (mem_step.mpr h))])]
  unfold stepF
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  unfold stepTerm
  rw [if_pos (mem_step.mp hn), add_mul, one_mul, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem stepTerm_eq (c : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    stepTerm c s n = Set.indicator (Iic (-Real.log n))
      (fun τ : ℝ => c n * Complex.exp ((1 + s) * τ)) := by
  funext τ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiff : (n : ℝ) ≤ Real.exp (-τ) ↔ τ ∈ Iic (-Real.log n) := by
    rw [Set.mem_Iic, ← Real.log_le_iff_le_exp hnR]
    constructor <;> intro h <;> linarith
  unfold stepTerm
  by_cases h : (n : ℝ) ≤ Real.exp (-τ)
  · rw [if_pos ⟨hn, h⟩, Set.indicator_of_mem (hiff.mp h)]
  · rw [if_neg (fun h2 => h h2.2), Set.indicator_of_notMem (fun h2 => h (hiff.mpr h2))]

theorem stepTerm_zero (c : ℕ → ℂ) (s : ℂ) : stepTerm c s 0 = fun _ => 0 := by
  funext τ
  unfold stepTerm
  simp

theorem stepTerm_integrable (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    Integrable (stepTerm c s n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, stepTerm_zero]
    exact integrable_zero _ _ _
  · rw [stepTerm_eq c s h]
    apply IntegrableOn.integrable_indicator _ measurableSet_Iic
    exact (integrableOn_exp_mul_complex_Iic (a := 1 + s)
      (by simp only [Complex.add_re, Complex.one_re]; linarith) _).const_mul (c n)

theorem stepTerm_integral (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ τ : ℝ, stepTerm c s n τ = c n * ((n : ℂ) ^ (-(1 + s)) / (1 + s)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stepTerm_eq c s hn, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_exp_mul_complex_Iic (by simp only [Complex.add_re, Complex.one_re]; linarith)]
  congr 2
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast n, ← Complex.ofReal_log hnR.le]
  congr 1
  push_cast
  ring

theorem stepTerm_norm_integral (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ τ : ℝ, ‖stepTerm c s n τ‖ = ‖c n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (fun τ : ℝ => ‖stepTerm c s n τ‖) = Set.indicator (Iic (-Real.log n))
      (fun τ : ℝ => ‖c n‖ * Real.exp ((1 + s.re) * τ)) := by
    funext τ
    rw [stepTerm_eq c s hn, norm_indicator_eq_indicator_norm]
    congr 1
    funext x
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  rw [h1, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_exp_mul_Iic (by linarith)]
  congr 2
  rw [Real.rpow_def_of_pos hnR]
  congr 1
  ring

theorem stepF_transform (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re)
    (hsum : Summable (fun n : ℕ => ‖c n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re)))) :
    ∫ τ : ℝ, stepF c τ * Complex.exp (s * τ) =
      ∑' n : ℕ, (if 1 ≤ n then c n * ((n : ℂ) ^ (-(1 + s)) / (1 + s)) else 0) := by
  simp_rw [stepF_tsum c s]
  have hpos : (0 : ℝ) < 1 + s.re := by linarith
  have hsn : Summable (fun n : ℕ => ∫ τ : ℝ, ‖stepTerm c s n τ‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun τ => norm_nonneg _))
      (fun n => ?_) hsum
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, stepTerm_zero]
      simp only [norm_zero, integral_zero]
      positivity
    · rw [stepTerm_norm_integral c s hs h]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (stepTerm_integrable c s hs) hsn]
  apply tsum_congr
  intro n
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, stepTerm_integral c s hs hn]
  · have h0 : n = 0 := by omega
    rw [if_neg hn, h0, stepTerm_zero]
    simp

theorem stepF_memLp (c : ℕ → ℂ) (C p a b : ℝ) (hpa : p < a) (hab : a ≤ b)
    (hbound : ∀ τ : ℝ, τ ≤ 0 → ‖stepF c τ‖ ≤ C * Real.exp (-p * τ)) :
    MemLp (stepF c) 2 (hardyMeasure a b) := by
  have hm := (stepF_measurable c).aestronglyMeasurable (μ := hardyMeasure a b)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  change Integrable (fun τ => ‖stepF c τ‖ ^ 2)
    (volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))
  rw [integrable_withDensity_iff (hardyWeight_continuous a b).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hardyWeight_pos a b _).le]
  have hdom : Integrable (Set.indicator (Iic (0 : ℝ)) (fun τ : ℝ =>
      C ^ 2 * (Real.exp ((2 * a - 2 * p) * τ) + Real.exp ((2 * b - 2 * p) * τ)))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Iic
    exact ((integrableOn_exp_mul_Iic (by linarith) 0).add
      (integrableOn_exp_mul_Iic (by linarith) 0)).const_mul _
  have hmeas : Measurable (fun τ : ℝ => ‖stepF c τ‖ ^ 2 * hardyWeight a b τ) :=
    ((stepF_measurable c).norm.pow_const 2).mul (hardyWeight_continuous a b).measurable
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun τ => ?_))
  have hw := hardyWeight_pos a b τ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hτ : τ ≤ 0
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hτ)]
    have h1 := hbound τ hτ
    have h2 : ‖stepF c τ‖ ^ 2 ≤ C ^ 2 * Real.exp (-2 * p * τ) := by
      calc ‖stepF c τ‖ ^ 2 ≤ (C * Real.exp (-p * τ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * Real.exp (-2 * p * τ) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            push_cast
            ring_nf
    unfold hardyWeight
    calc ‖stepF c τ‖ ^ 2 * (Real.exp (2 * a * τ) + Real.exp (2 * b * τ))
        ≤ C ^ 2 * Real.exp (-2 * p * τ) * (Real.exp (2 * a * τ) + Real.exp (2 * b * τ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C ^ 2 * (Real.exp ((2 * a - 2 * p) * τ) + Real.exp ((2 * b - 2 * p) * τ)) := by
          rw [mul_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
          ring_nf
  · rw [Set.indicator_of_notMem (fun h => hτ (Set.mem_Iic.mp h)),
      stepF_zero_of_pos c (not_le.mp hτ)]
    simp

/-! ### Explicit form of the two Hardy vectors -/

def cpsi (N : ℕ) [NeZero N] (χ : Character N) (n : ℕ) : ℂ :=
  -((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n) *
    (n : ℂ) ^ (1 / 2 : ℂ)

def ctap (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (n : ℕ) : ℂ :=
  cpsi N χ n * (↑(taper (XX N m) n) : ℂ)

def ce (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (n : ℕ) : ℂ :=
  cpsi N χ n - ctap N m χ n

theorem cpsi_zero (N : ℕ) [NeZero N] (χ : Character N) : cpsi N χ 0 = 0 := by
  unfold cpsi
  simp

theorem cpsi_norm_le (N : ℕ) [NeZero N] (χ : Character N) (n : ℕ) :
    ‖cpsi N χ n‖ ≤ Real.sqrt (2 * Real.pi) * (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, cpsi_zero]
    simp
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h
    unfold cpsi
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos h]
    have h1 : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h3 : (n : ℝ) ^ ((1 / 2 : ℂ).re) ≤ n := by
      have h4 : ((1 / 2 : ℂ).re) = 1 / 2 := by norm_num
      rw [h4]
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
        _ = n := Real.rpow_one _
    have h5 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h6 : 0 ≤ (n : ℝ) ^ ((1 / 2 : ℂ).re) := by positivity
    have h7 : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
    calc Real.sqrt (2 * Real.pi) * (ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod N)‖) *
          (n : ℝ) ^ ((1 / 2 : ℂ).re)
        ≤ Real.sqrt (2 * Real.pi) * ((n : ℝ) * 1) * n := by
          apply mul_le_mul _ h3 h6 (by positivity)
          apply mul_le_mul_of_nonneg_left _ h7
          exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      _ = Real.sqrt (2 * Real.pi) * (n : ℝ) ^ 2 := by ring

theorem stepF_cpsi_bound (N : ℕ) [NeZero N] (χ : Character N) (τ : ℝ) (_hτ : τ ≤ 0) :
    ‖stepF (cpsi N χ) τ‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-2 * τ) := by
  set x := Real.exp (-τ) with hx
  have hxpos : 0 < x := Real.exp_pos _
  have hsum : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cpsi N χ n‖ ≤
      ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.sqrt (2 * Real.pi) * x ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
    have h1 := (mem_step.mp hn).2
    have h2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 2
    exact (cpsi_norm_le N χ n).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hfl : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.add_sub_cancel]
    exact Nat.floor_le hxpos.le
  unfold stepF
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h3 : Real.exp τ * x = 1 := by
    rw [hx, ← Real.exp_add]
    simp
  have h4 : Real.exp (-2 * τ) = x ^ 2 := by
    rw [hx, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h5 : 0 ≤ Real.sqrt (2 * Real.pi) * x ^ 2 := by positivity
  calc Real.exp τ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cpsi N χ n‖
      ≤ Real.exp τ * (((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) * (Real.sqrt (2 * Real.pi) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ ≤ Real.exp τ * (x * (Real.sqrt (2 * Real.pi) * x ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hfl h5
    _ = (Real.exp τ * x) * (Real.sqrt (2 * Real.pi) * x ^ 2) := by ring
    _ = Real.sqrt (2 * Real.pi) * Real.exp (-2 * τ) := by rw [h3, h4, one_mul]

theorem sqrt2pi_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
  have h := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
  exact_mod_cast h

theorem cpsi_term (N : ℕ) [NeZero N] (χ : Character N) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (cpsi N χ n * ((n : ℂ) ^ (-(1 + s)) / (1 + s))) =
      -((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n / (n : ℂ) ^ (1 / 2 + s)) / (1 + s) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (n : ℂ) ^ (1 / 2 : ℂ) * (n : ℂ) ^ (-(1 + s)) = ((n : ℂ) ^ (1 / 2 + s))⁻¹ := by
    rw [← Complex.cpow_add _ _ hn0, ← Complex.cpow_neg]
    congr 1
    ring
  have h2 := sqrt2pi_ne
  unfold cpsi
  calc (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (-((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n) * (n : ℂ) ^ (1 / 2 : ℂ) *
        ((n : ℂ) ^ (-(1 + s)) / (1 + s)))
      = -(((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
        ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n) *
        ((n : ℂ) ^ (1 / 2 : ℂ) * (n : ℂ) ^ (-(1 + s))) / (1 + s) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ h2, h1]
      ring

theorem psi_transform (N : ℕ) [NeZero N] (χ : Character N) (s : ℂ) (hs : 3 < s.re) :
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, stepF (cpsi N χ) τ * Complex.exp (s * τ) =
      logDerivative χ s / (1 + s) := by
  have hpos : (0 : ℝ) < 1 + s.re := by linarith
  have hsum : Summable (fun n : ℕ => ‖cpsi N χ n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re))) := by
    have h2 : Summable (fun n : ℕ => Real.sqrt (2 * Real.pi) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, cpsi_zero]
      simp
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h
      have h3 := cpsi_norm_le N χ n
      have h4 : (n : ℝ) ^ (-(1 + s.re)) ≤ (n : ℝ) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      have h5 : (n : ℝ) ^ (-(4 : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [Real.rpow_neg (by linarith), one_div]
        norm_cast
      have h6 : (n : ℝ) ^ (-(1 + s.re)) / (1 + s.re) ≤ 1 / (n : ℝ) ^ 4 := by
        rw [← h5]
        calc (n : ℝ) ^ (-(1 + s.re)) / (1 + s.re) ≤ (n : ℝ) ^ (-(1 + s.re)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ = (n : ℝ) ^ (-(1 + s.re)) := div_one _
          _ ≤ _ := h4
      have h7 : 0 ≤ (n : ℝ) ^ (-(1 + s.re)) / (1 + s.re) := by positivity
      calc ‖cpsi N χ n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re))
          ≤ Real.sqrt (2 * Real.pi) * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 4) :=
            mul_le_mul h3 h6 h7 (by positivity)
        _ = Real.sqrt (2 * Real.pi) * (1 / (n : ℝ) ^ 2) := by
            field_simp
  rw [stepF_transform (cpsi N χ) s (by linarith) hsum, ← tsum_mul_left,
    logDerivative_eq_neg_tsum χ (by linarith : 1 / 2 < s.re), neg_div, ← tsum_div_const,
    ← tsum_neg]
  apply tsum_congr
  intro n
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, cpsi_term N χ s hn, neg_div]
  · have h0 : n = 0 := by omega
    rw [if_neg hn, h0]
    simp [mangoldt]

theorem ctap_zero_of (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    {n : ℕ} (hn : n ∉ Finset.Icc 1 ⌊XX N m⌋₊) : ctap N m χ n = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with h | h
  · have h0 : n = 0 := by omega
    unfold ctap
    rw [h0, cpsi_zero, zero_mul]
  · have hgt : XX N m < (n : ℝ) := Nat.lt_of_floor_lt (not_le.mp h)
    unfold ctap
    rw [taper_of_gt (XX_gt_one hN hm) hgt]
    simp

theorem tap_fun (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N) (s : ℂ) :
    (fun τ : ℝ => stepF (ctap N m χ) τ * Complex.exp (s * τ)) =
      fun τ : ℝ => ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, stepTerm (ctap N m χ) s n τ := by
  funext τ
  rw [stepF_tsum]
  apply tsum_eq_sum
  intro n hn
  unfold stepTerm
  rw [ctap_zero_of N m hN hm χ hn]
  simp

theorem tap_transform (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    (s : ℂ) (hs : -1 < s.re) :
    Integrable (fun τ : ℝ => stepF (ctap N m χ) τ * Complex.exp (s * τ)) ∧
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, stepF (ctap N m χ) τ * Complex.exp (s * τ) =
      -(gramColumn N m χ s / (1 + s)) := by
  have hint : ∀ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, Integrable (stepTerm (ctap N m χ) s n) :=
    fun n _ => stepTerm_integrable _ s hs n
  constructor
  · rw [tap_fun N m hN hm χ s]
    exact integrable_finsetSum _ hint
  · rw [tap_fun N m hN hm χ s, integral_finsetSum _ hint, Finset.mul_sum]
    unfold gramColumn
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h1 := cpsi_term N χ s hn1
    rw [stepTerm_integral _ s hs hn1]
    unfold ctap
    calc (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (cpsi N χ n * (↑(taper (XX N m) n) : ℂ) *
          ((n : ℂ) ^ (-(1 + s)) / (1 + s)))
        = (↑(taper (XX N m) n) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            (cpsi N χ n * ((n : ℂ) ^ (-(1 + s)) / (1 + s)))) := by ring
      _ = _ := by
        rw [h1, Complex.cpow_neg]
        ring

theorem tap_memLp (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) : MemLp (stepF (ctap N m χ)) 2 (hardyMeasure a b) := by
  have hsm : Summable (fun n : ℕ => ‖ctap N m χ n‖) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊XX N m⌋₊)
      (fun n hn => by rw [ctap_zero_of N m hN hm χ hn, norm_zero])
  apply stepF_memLp (ctap N m χ) (∑' n : ℕ, ‖ctap N m χ n‖) (-1) a b ha hab
  intro τ _
  unfold stepF
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊, ctap N m χ n‖ ≤ ∑' n : ℕ, ‖ctap N m χ n‖ :=
    (norm_sum_le _ _).trans (hsm.sum_le_tsum _ (fun n _ => norm_nonneg _))
  have h2 : Real.exp (-(-1) * τ) = Real.exp τ := by
    congr 1
    ring
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem stepF_sub (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (τ : ℝ) :
    stepF (ce N m χ) τ = stepF (cpsi N χ) τ - stepF (ctap N m χ) τ := by
  unfold stepF ce
  rw [Finset.sum_sub_distrib, mul_sub]

theorem ident (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (hm : 1 ≤ m) (χ : Character N) (hχ : χ ≠ 1) (e : HardySpace (alpha N) beta)
    (he : ∀ s ∈ strip (alpha N) beta,
      fourierLaplace e s = (logDerivative χ s + gramColumn N m χ s) / (1 + s)) :
    (‖e‖ ^ 2 = ∫ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight (alpha N) beta τ) ∧
    Integrable (fun τ : ℝ => ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ) ∧
    (∫ τ : ℝ, ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ) =
      (∫ t : ℝ, ‖logDerivative χ (line (alpha N / m) t) / (1 + line (alpha N / m) t)‖ ^ 2) +
        ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2 := by
  have hN4 := (large_parameters big).1
  have hN2 : 2 ≤ N := by omega
  have ha0 := large_alpha_pos big
  have ha := (large_parameters big).2.2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha'0 : 0 < alpha N / m := by positivity
  have ha'le : alpha N / m ≤ alpha N := div_le_self ha0.le hmR
  have hb4 : beta ≤ 4 := by
    unfold beta
    norm_num
  have hb1 : beta ≤ 1 := by
    unfold beta
    norm_num
  have ha'4 : alpha N / m < 4 := by
    have : alpha N < 4 := lt_of_lt_of_le ha hb4
    linarith
  obtain ⟨Bq, _, hBq⟩ := logDeriv_quarter N hN4 grh (a := alpha N / m) (b := 4) ha'0 ha'4.le
  have hspec := colvec_spec ha'0 ha'4 (logDerivative χ) (logDeriv_diffOn N grh χ hχ) Bq
    (hBq χ hχ)
  set ψ := colvec (alpha N / m) 4 (logDerivative χ) with hψdef
  have hC1 : (ψ : ℝ → ℂ) =ᵐ[volume] stepF (cpsi N χ) := by
    apply cross_space (a₂ := 3) (b₂ := 4) (by linarith [ha, hb1, ha'le]) (by norm_num) le_rfl ψ
    · exact stepF_memLp (cpsi N χ) (Real.sqrt (2 * Real.pi)) 2 3 4 (by norm_num) (by norm_num)
        (fun τ hτ => by
          have := stepF_cpsi_bound N χ τ hτ
          simpa using this)
    · intro s hs
      rw [psi_transform N χ s hs.1]
      exact hspec.1 s ⟨by linarith [hs.1, ha, hb1, ha'le], hs.2⟩
  have hψint := hardySpace_integrable_weighted_sq ψ
  have hcongr : (fun τ : ℝ => ‖ψ τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ) =ᵐ[volume]
      fun τ : ℝ => ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ := by
    filter_upwards [hC1] with τ hτ
    rw [hτ]
  refine ⟨?_, hψint.congr hcongr, ?_⟩
  · have hmemψ : MemLp (stepF (cpsi N χ)) 2 (hardyMeasure (alpha N) beta) := by
      have h1 : MemLp (ψ : ℝ → ℂ) 2 (hardyMeasure (alpha N) beta) :=
        (Lp.memLp ψ).of_measure_le_smul (by norm_num) (hardyMeasure_le ha'le ha.le hb4)
      exact h1.ae_eq ((hardyMeasure_ac (alpha N) beta).ae_eq hC1)
    have hmem : MemLp (stepF (ce N m χ)) 2 (hardyMeasure (alpha N) beta) := by
      have h2 := hmemψ.sub (tap_memLp N m hN2 hm χ (a := alpha N) (b := beta) (by linarith) ha.le)
      refine h2.ae_eq (Filter.Eventually.of_forall (fun τ => ?_))
      simp only [Pi.sub_apply]
      rw [stepF_sub]
    have hC2 : (e : ℝ → ℂ) =ᵐ[volume] stepF (ce N m χ) := by
      apply cross_space le_rfl ha le_rfl e _ hmem
      intro s hs
      have hs' : s ∈ strip (alpha N / m) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hi1 : Integrable (fun τ : ℝ => stepF (cpsi N χ) τ * Complex.exp (s * τ)) := by
        refine (fourierLaplace_integrable ψ hs').congr ?_
        filter_upwards [hC1] with τ hτ
        rw [hτ]
      obtain ⟨hi2, ht2⟩ := tap_transform N m hN2 hm χ s (by linarith [hs.1])
      have hfl : fourierLaplace ψ s = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          ∫ τ : ℝ, stepF (cpsi N χ) τ * Complex.exp (s * τ) := fl_of_ae ψ _ hC1 s
      have hsplit : (fun τ : ℝ => stepF (ce N m χ) τ * Complex.exp (s * τ)) =
          fun τ : ℝ => stepF (cpsi N χ) τ * Complex.exp (s * τ) -
            stepF (ctap N m χ) τ * Complex.exp (s * τ) := by
        funext τ
        rw [stepF_sub, sub_mul]
      rw [he s hs, hsplit, integral_sub hi1 hi2, mul_sub, ← hfl, hspec.1 s hs', ht2]
      ring
    rw [hardySpace_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hC2] with τ hτ
    rw [hτ]
  · rw [← integral_congr_ae hcongr, ← hardySpace_norm_sq_integral, hspec.2]

/-! ### The taper as an average of sharp cutoffs -/

theorem vol_low {LX t : ℝ} (hL : 0 < LX) (ht : t < -(2 * LX)) :
    ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi t).indicator (fun _ => (1 : ℝ)) θ = LX := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi t = Icc (-(2 * LX)) (-LX) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.1]⟩
  rw [h, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]
  ring

theorem vol_mid {LX t : ℝ} (ht1 : -(2 * LX) ≤ t) (ht2 : t ≤ -LX) :
    ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi t).indicator (fun _ => (1 : ℝ)) θ = -LX - t := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi t = Ioc t (-LX) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
  rw [h, setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul, mul_one]

theorem vol_high {LX t : ℝ} (ht : -LX ≤ t) :
    ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi t).indicator (fun _ => (1 : ℝ)) θ = 0 := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi t = ∅ := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1.2, h.2]
  rw [h]
  simp

def lam (LX τ : ℝ) : ℝ :=
  (1 / LX) * ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi τ).indicator (fun _ => (1 : ℝ)) θ

theorem lam_zero {LX τ : ℝ} (hτ : -LX ≤ τ) : lam LX τ = 0 := by
  unfold lam
  rw [vol_high hτ, mul_zero]

theorem lam_bounds {LX τ : ℝ} (hL : 0 < LX) (hτ : τ ≤ -LX) :
    0 ≤ lam LX τ ∧ lam LX τ ≤ (-LX - τ) / LX := by
  unfold lam
  rcases lt_or_ge τ (-(2 * LX)) with h | h
  · rw [vol_low hL h]
    constructor
    · positivity
    · rw [le_div_iff₀ hL]
      have : 1 / LX * LX = 1 := by field_simp
      nlinarith
  · rw [vol_mid h hτ]
    constructor
    · have : 0 ≤ -LX - τ := by linarith
      positivity
    · exact le_of_eq (by ring)

theorem XX_log {N m : ℕ} (hN : 2 ≤ N) :
    Real.log (Real.sqrt (XX N m)) = m * Real.log N ∧ Real.log (XX N m) = 2 * (m * Real.log N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  constructor
  · rw [XX_sqrt, Real.log_pow]
  · unfold XX
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring

theorem taper_lam {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    1 - taper (XX N m) n = lam (m * Real.log N) (-Real.log n) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < (m : ℝ) * Real.log N := by positivity
  obtain ⟨hs, hx⟩ := XX_log (N := N) (m := m) hN
  have hX1 := XX_gt_one hN hm
  have hXpos : 0 < XX N m := by linarith
  have hsqpos : 0 < Real.sqrt (XX N m) := Real.sqrt_pos.mpr hXpos
  by_cases h1 : (n : ℝ) ≤ Real.sqrt (XX N m)
  · rw [taper_of_le h1, sub_self]
    have h2 : Real.log n ≤ m * Real.log N := by
      rw [← hs]
      exact Real.log_le_log hnR h1
    rw [lam_zero (by linarith)]
  · by_cases h2 : (n : ℝ) ≤ XX N m
    · have h3 : m * Real.log N < Real.log n := by
        rw [← hs]
        exact Real.log_lt_log hsqpos (not_le.mp h1)
      have h4 : Real.log n ≤ 2 * (m * Real.log N) := by
        rw [← hx]
        exact Real.log_le_log hnR h2
      have ht : taper (XX N m) n = Real.log (XX N m / n) / Real.log (Real.sqrt (XX N m)) := by
        unfold taper
        rw [if_neg h1, if_pos h2]
      rw [ht, Real.log_div hXpos.ne' hnR.ne', hs, hx]
      unfold lam
      rw [vol_mid (by linarith) (by linarith)]
      field_simp
      ring
    · have h3 : 2 * (m * Real.log N) < Real.log n := by
        rw [← hx]
        exact Real.log_lt_log hXpos (not_le.mp h2)
      rw [taper_of_gt hX1 (not_le.mp h2), sub_zero]
      unfold lam
      rw [vol_low hL (by linarith)]
      field_simp

/-! ### Decomposition of the tapered step function -/

def T2 (c : ℕ → ℂ) (LX τ : ℝ) : ℂ :=
  ((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
    (Ioi τ).indicator (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF c θ) θ

theorem T2_zero (c : ℕ → ℂ) {LX τ : ℝ} (hτ : -LX ≤ τ) : T2 c LX τ = 0 := by
  unfold T2
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi τ = ∅ := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1.2, h.2]
  rw [h]
  simp

theorem psum_cut (c : ℕ → ℂ) (τ θ : ℝ) :
    (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
        c n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) =
      (Ioi τ).indicator (fun θ : ℝ => stepF c τ - (Real.exp (τ - θ) : ℂ) * stepF c θ) θ := by
  classical
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      c n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) =
        c n - (if n ∈ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ then c n else 0) := by
    intro n hn
    have hn1 := (mem_step.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hiff : n ∈ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ ↔ ¬ (θ ∈ Ioi (-Real.log n)) := by
      rw [mem_step, Set.mem_Ioi, not_lt, ← Real.log_le_iff_le_exp hnR]
      constructor
      · intro h
        linarith [h.2]
      · intro h
        exact ⟨hn1, by linarith⟩
    by_cases hθ : θ ∈ Ioi (-Real.log n)
    · rw [Set.indicator_of_mem hθ, if_neg (fun h => (hiff.mp h) hθ)]
      simp
    · rw [Set.indicator_of_notMem hθ, if_pos (hiff.mpr hθ)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem]
  by_cases hτθ : θ ∈ Ioi τ
  · rw [Set.indicator_of_mem hτθ]
    have hsub : Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ ∩ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ =
        Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ := by
      apply Finset.inter_eq_right.mpr
      intro n hn
      rw [mem_step] at hn ⊢
      refine ⟨hn.1, hn.2.trans (Real.exp_le_exp.mpr ?_)⟩
      have := Set.mem_Ioi.mp hτθ
      linarith
    rw [hsub]
    unfold stepF
    have he : (Real.exp τ : ℂ) = (Real.exp (τ - θ) : ℂ) * (Real.exp θ : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [mul_sub]
    congr 1
    rw [he]
    ring
  · rw [Set.indicator_of_notMem hτθ]
    have hsub : Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ ∩ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ =
        Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ := by
      apply Finset.inter_eq_left.mpr
      intro n hn
      rw [mem_step] at hn ⊢
      refine ⟨hn.1, hn.2.trans (Real.exp_le_exp.mpr ?_)⟩
      have := not_lt.mp (fun h => hτθ (Set.mem_Ioi.mpr h))
      linarith
    rw [hsub, sub_self, mul_zero]

theorem bdd_intC {f : ℝ → ℂ} (hf : Measurable f) {a b M : ℝ}
    (hM : ∀ θ ∈ Icc a b, ‖f θ‖ ≤ M) : IntegrableOn f (Icc a b) :=
  Integrable.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

theorem bdd_intR {f : ℝ → ℝ} (hf : Measurable f) {a b M : ℝ}
    (hM : ∀ θ ∈ Icc a b, ‖f θ‖ ≤ M) : IntegrableOn f (Icc a b) :=
  Integrable.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

theorem cs_const {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc a b))
    (hv2 : IntegrableOn (fun θ => v θ ^ 2) (Icc a b)) :
    (∫ θ in Icc a b, v θ) ^ 2 ≤ (b - a) * ∫ θ in Icc a b, v θ ^ 2 := by
  have h : ∀ x : ℝ, 0 ≤ (b - a) * (x * x) + (-2 * ∫ θ in Icc a b, v θ) * x +
      ∫ θ in Icc a b, v θ ^ 2 := by
    intro x
    have h1 : 0 ≤ ∫ θ in Icc a b, (v θ - x) ^ 2 := integral_nonneg (fun θ => sq_nonneg _)
    have h2 : (fun θ => (v θ - x) ^ 2) = fun θ => v θ ^ 2 - (2 * x) * v θ + x ^ 2 := by
      funext θ
      ring
    have hi2 : IntegrableOn (fun θ => (2 * x) * v θ) (Icc a b) := hv.const_mul _
    have hi1 : IntegrableOn (fun θ => v θ ^ 2 - (2 * x) * v θ) (Icc a b) := hv2.sub hi2
    have hi3 : IntegrableOn (fun _ : ℝ => x ^ 2) (Icc a b) := integrableOn_const (by simp)
    rw [h2, integral_add hi1 hi3, integral_sub hv2 hi2, integral_const_mul, setIntegral_const,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
    simp only [smul_eq_mul] at h1
    nlinarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

theorem stepF_S_bound (N : ℕ) [NeZero N] (χ : Character N) {LX : ℝ} (hL : 0 < LX) :
    ∀ θ ∈ Icc (-(2 * LX)) (-LX),
      ‖stepF (cpsi N χ) θ‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (4 * LX) := by
  intro θ hθ
  refine (stepF_cpsi_bound N χ θ (by linarith [hθ.2])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.exp_le_exp.mpr (by linarith [hθ.1])

theorem T2_integrand_int (N : ℕ) [NeZero N] (χ : Character N) {LX : ℝ} (hL : 0 < LX) (τ : ℝ) :
    IntegrableOn (fun θ : ℝ => (Ioi τ).indicator
      (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF (cpsi N χ) θ) θ) (Icc (-(2 * LX)) (-LX)) := by
  have hmeas : Measurable (fun θ : ℝ => (Ioi τ).indicator
      (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF (cpsi N χ) θ) θ) := by
    apply Measurable.indicator _ measurableSet_Ioi
    apply Measurable.mul _ (stepF_measurable _)
    exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.sub measurable_id))
  apply bdd_intC hmeas (M := Real.sqrt (2 * Real.pi) * Real.exp (4 * LX))
  intro θ hθ
  by_cases h : θ ∈ Ioi τ
  · rw [Set.indicator_of_mem h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (τ - θ) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp h])
    have h2 := stepF_S_bound N χ hL θ hθ
    calc Real.exp (τ - θ) * ‖stepF (cpsi N χ) θ‖ ≤ 1 * ‖stepF (cpsi N χ) θ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  · rw [Set.indicator_of_notMem h, norm_zero]
    positivity

theorem decomp (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N) (τ : ℝ) :
    stepF (ce N m χ) τ = ((lam (m * Real.log N) τ : ℝ) : ℂ) * stepF (cpsi N χ) τ -
      T2 (cpsi N χ) (m * Real.log N) τ := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set LX : ℝ := m * Real.log N with hLX
  have hL : 0 < LX := by positivity
  have hindint : ∀ t : ℝ, IntegrableOn (fun θ : ℝ =>
      (((Ioi t).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) (Icc (-(2 * LX)) (-LX)) := by
    intro t
    have h1 : IntegrableOn (fun θ : ℝ => (Ioi t).indicator (fun _ => (1 : ℝ)) θ)
        (Icc (-(2 * LX)) (-LX)) :=
      (integrableOn_const (by simp)).indicator measurableSet_Ioi
    exact h1.ofReal
  have hA : stepF (ce N m χ) τ = (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      cpsi N χ n * (((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) := by
    unfold stepF
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 := (mem_step.mp hn).1
    have h1 := taper_lam (N := N) (m := m) hN hm hn1
    rw [integral_complex_ofReal, ← Complex.ofReal_mul]
    have h2 : (1 / LX) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ = 1 - taper (XX N m) n := by
      rw [h1]
      rfl
    rw [h2]
    unfold ce ctap
    push_cast
    ring
  have hB : (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      cpsi N χ n * (((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) =
      ((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
          cpsi N χ n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_finsetSum _ (fun n _ => (hindint _).const_mul _)]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hC : (fun θ : ℝ => (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      cpsi N χ n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) =
      fun θ : ℝ => stepF (cpsi N χ) τ * (((Ioi τ).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) -
        (Ioi τ).indicator (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF (cpsi N χ) θ) θ := by
    funext θ
    rw [psum_cut]
    by_cases h : θ ∈ Ioi τ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  rw [hA, hB, hC, integral_sub ((hindint τ).const_mul _) (T2_integrand_int N χ hL τ),
    integral_const_mul, integral_complex_ofReal]
  unfold lam T2
  push_cast
  ring

theorem T2_bound (N : ℕ) [NeZero N] (χ : Character N) (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (a' : ℝ) (ha' : a' * (m * Real.log N) = 1) (Ipsi : ℝ)
    (hI : ∫ θ in Icc (-(2 * (m * Real.log N))) (-(m * Real.log N)),
      (‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)) ^ 2 ≤ Ipsi) (τ : ℝ) :
    ‖T2 (cpsi N χ) (m * Real.log N) τ‖ ^ 2 ≤ Real.exp 4 / (m * Real.log N) * Ipsi := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set LX : ℝ := m * Real.log N with hLX
  have hL : 0 < LX := by positivity
  have ha'pos : 0 < a' := by
    by_contra hc
    have : a' * LX ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hL.le
    linarith
  let v : ℝ → ℝ := fun θ => ‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)
  have hvmeas : Measurable v :=
    (stepF_measurable _).norm.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hvb : ∀ θ ∈ Icc (-(2 * LX)) (-LX), ‖v θ‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (4 * LX) := by
    intro θ hθ
    have h1 := stepF_S_bound N χ hL θ hθ
    have h2 : Real.exp (a' * θ) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have : θ ≤ 0 := by linarith [hθ.2]
      exact mul_nonpos_of_nonneg_of_nonpos ha'pos.le this
    simp only [v]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ) ≤ ‖stepF (cpsi N χ) θ‖ * 1 :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h1
  have hvint : IntegrableOn v (Icc (-(2 * LX)) (-LX)) := bdd_intR hvmeas hvb
  have hv2int : IntegrableOn (fun θ => v θ ^ 2) (Icc (-(2 * LX)) (-LX)) := by
    apply bdd_intR (hvmeas.pow_const 2) (M := (Real.sqrt (2 * Real.pi) * Real.exp (4 * LX)) ^ 2)
    intro θ hθ
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvb θ hθ) 2
  have hcs := cs_const (by linarith : -(2 * LX) ≤ -LX) v hvint hv2int
  have hstep : ‖T2 (cpsi N χ) LX τ‖ ≤
      (1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ) := by
    unfold T2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun θ => norm_nonneg _)
    · exact hvint.const_mul _
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (fun θ hθ => ?_))
      have h3 : 1 ≤ Real.exp 2 * Real.exp (a' * θ) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have : a' * θ ≥ a' * (-(2 * LX)) := mul_le_mul_of_nonneg_left hθ.1 ha'pos.le
        nlinarith
      beta_reduce
      by_cases h : θ ∈ Ioi τ
      · rw [Set.indicator_of_mem h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (τ - θ) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp h])
        simp only [v]
        have hn := norm_nonneg (stepF (cpsi N χ) θ)
        calc Real.exp (τ - θ) * ‖stepF (cpsi N χ) θ‖ ≤ 1 * ‖stepF (cpsi N χ) θ‖ :=
              mul_le_mul_of_nonneg_right h1 hn
          _ ≤ (Real.exp 2 * Real.exp (a' * θ)) * ‖stepF (cpsi N χ) θ‖ :=
              mul_le_mul_of_nonneg_right h3 hn
          _ = _ := by ring
      · rw [Set.indicator_of_notMem h, norm_zero]
        simp only [v]
        positivity
  have hint0 : 0 ≤ ∫ θ in Icc (-(2 * LX)) (-LX), v θ :=
    integral_nonneg (fun θ => by simp only [v]; positivity)
  have hsq : ‖T2 (cpsi N χ) LX τ‖ ^ 2 ≤
      ((1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have he4 : Real.exp 2 ^ 2 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlen : -LX - -(2 * LX) = LX := by ring
  rw [hlen] at hcs
  have hfin : ((1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ)) ^ 2 ≤
      Real.exp 4 / LX * Ipsi := by
    have e1 : ((1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ)) ^ 2 =
        Real.exp 4 / LX ^ 2 * (∫ θ in Icc (-(2 * LX)) (-LX), v θ) ^ 2 := by
      rw [mul_pow, mul_pow, he4]
      field_simp
    rw [e1]
    have e2 : Real.exp 4 / LX * Ipsi = Real.exp 4 / LX ^ 2 * (LX * Ipsi) := by
      field_simp
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hcs.trans (mul_le_mul_of_nonneg_left hI hL.le)
  exact hsq.trans hfin

/-! ### Weighted estimates and the interface lemma -/

theorem weight_ineq {a a' LX τ : ℝ} {m : ℕ} (hm : 2 ≤ m) (hL : 0 < LX) (haL : a * LX = m)
    (ha'L : a' * LX = 1) (hτ : τ < -LX) :
    lam LX τ ^ 2 * Real.exp (2 * a * τ) ≤
      Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2 * Real.exp (2 * a' * τ) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  obtain ⟨hl0, hl1⟩ := lam_bounds hL hτ.le
  have hεL : (a - a') * LX = m - 1 := by
    rw [sub_mul, haL, ha'L]
  have hε : 0 < a - a' := by
    by_contra hc
    have : (a - a') * LX ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hL.le
    linarith
  set y : ℝ := (a - a') * (-LX - τ) with hy
  have hy0 : 0 ≤ y := mul_nonneg hε.le (by linarith)
  have huL : (-LX - τ) / LX = y / ((m : ℝ) - 1) := by
    rw [hy, ← hεL]
    field_simp
  have hlam2 : lam LX τ ^ 2 ≤ (y / ((m : ℝ) - 1)) ^ 2 := by
    rw [← huL]
    exact pow_le_pow_left₀ hl0 hl1 2
  have hexp : Real.exp (2 * a * τ) =
      Real.exp (2 * a' * τ) * Real.exp (-2 * ((m : ℝ) - 1)) * Real.exp (-2 * y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hy]
    linear_combination (-2 : ℝ) * hεL
  have hy1 : y * Real.exp (1 - y) ≤ 1 := by
    have h1 := Real.add_one_le_exp (y - 1)
    have h2 : Real.exp (y - 1) * Real.exp (1 - y) = 1 := by
      rw [← Real.exp_add]
      simp
    have h3 : 0 ≤ Real.exp (1 - y) := (Real.exp_pos _).le
    nlinarith
  have hy2 : y ^ 2 * Real.exp (-2 * y) ≤ Real.exp (-2) := by
    have h1 : (y * Real.exp (1 - y)) ^ 2 ≤ 1 :=
      pow_le_one₀ (mul_nonneg hy0 (Real.exp_pos _).le) hy1
    have h2 : (y * Real.exp (1 - y)) ^ 2 = y ^ 2 * Real.exp (-2 * y) * Real.exp 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [h2] at h1
    have h3 : Real.exp (-2) * Real.exp 2 = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 := Real.exp_pos 2
    nlinarith
  have hE1 := Real.exp_pos (2 * a' * τ)
  have hE2 := Real.exp_pos (-2 * ((m : ℝ) - 1))
  have hE3 := Real.exp_pos (-2 * y)
  have hmm : Real.exp (-2) * Real.exp (-2 * ((m : ℝ) - 1)) = Real.exp (-2 * (m : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc lam LX τ ^ 2 * Real.exp (2 * a * τ)
      ≤ (y / ((m : ℝ) - 1)) ^ 2 * Real.exp (2 * a * τ) :=
        mul_le_mul_of_nonneg_right hlam2 (Real.exp_pos _).le
    _ = (y ^ 2 * Real.exp (-2 * y)) *
          (Real.exp (-2 * ((m : ℝ) - 1)) * Real.exp (2 * a' * τ) / ((m : ℝ) - 1) ^ 2) := by
        rw [hexp, div_pow]
        field_simp
    _ ≤ Real.exp (-2) *
          (Real.exp (-2 * ((m : ℝ) - 1)) * Real.exp (2 * a' * τ) / ((m : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hy2 (by positivity)
    _ = Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2 * Real.exp (2 * a' * τ) := by
        rw [← hmm]
        ring

theorem main_est (N : ℕ) [NeZero N] (χ : Character N) (m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m)
    (a a' b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (haL : a * (m * Real.log N) = m) (ha'L : a' * (m * Real.log N) = 1)
    (hint : Integrable (fun τ : ℝ => ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ)) :
    ∫ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤
      Real.exp (-2 * (m : ℝ)) * (∫ τ : ℝ, ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) *
        (4 / ((m : ℝ) - 1) ^ 2 + 2 * Real.exp 4 / m) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  set LX : ℝ := m * Real.log N with hLX
  have hL : 0 < LX := by positivity
  set Ipsi : ℝ := ∫ τ : ℝ, ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ with hIdef
  have hI0 : 0 ≤ Ipsi := integral_nonneg (fun τ => mul_nonneg (sq_nonneg _)
    (hardyWeight_pos a' 4 τ).le)
  have hwlow : ∀ τ : ℝ, Real.exp (2 * a' * τ) ≤ hardyWeight a' 4 τ := by
    intro τ
    unfold hardyWeight
    linarith [Real.exp_pos (2 * 4 * τ)]
  have hIset : ∫ θ in Icc (-(2 * LX)) (-LX), (‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)) ^ 2 ≤
      Ipsi := by
    have h1 : ∫ θ in Icc (-(2 * LX)) (-LX), (‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)) ^ 2 ≤
        ∫ θ in Icc (-(2 * LX)) (-LX), ‖stepF (cpsi N χ) θ‖ ^ 2 * hardyWeight a' 4 θ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun θ => sq_nonneg _)
      · exact hint.integrableOn
      · refine Filter.Eventually.of_forall (fun θ => ?_)
        have h2 : Real.exp (a' * θ) ^ 2 = Real.exp (2 * a' * θ) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        beta_reduce
        rw [mul_pow, h2]
        exact mul_le_mul_of_nonneg_left (hwlow θ) (sq_nonneg _)
    exact h1.trans (setIntegral_le_integral hint (Filter.Eventually.of_forall
      (fun θ => mul_nonneg (sq_nonneg _) (hardyWeight_pos a' 4 θ).le)))
  have hT2 := T2_bound N χ m hN (by omega) a' ha'L Ipsi hIset
  set κ : ℝ := Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set T : ℝ := Real.exp 4 / LX * Ipsi with hTdef
  have hT0 : 0 ≤ T := by positivity
  let Maj : ℝ → ℝ := fun τ => 4 * κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) +
    (4 * T) * (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ
  have hexpint : Integrable ((Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ))) :=
    (integrableOn_exp_mul_Iic (by positivity) _).integrable_indicator measurableSet_Iic
  have hMajInt : Integrable Maj := (hint.const_mul _).add (hexpint.const_mul _)
  have hpt : ∀ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤ Maj τ := by
    intro τ
    have hF0 : 0 ≤ ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ :=
      mul_nonneg (sq_nonneg _) (hardyWeight_pos a' 4 τ).le
    have hind0 : 0 ≤ (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) τ
    have hdec := decomp N m hN (by omega) χ τ
    by_cases hτ : τ < -LX
    · have hτ0 : τ < 0 := by linarith
      obtain ⟨hl0, _⟩ := lam_bounds hL hτ.le
      have hw : hardyWeight a b τ ≤ 2 * Real.exp (2 * a * τ) := by
        unfold hardyWeight
        have : Real.exp (2 * b * τ) ≤ Real.exp (2 * a * τ) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have hn : ‖stepF (ce N m χ) τ‖ ≤ lam LX τ * ‖stepF (cpsi N χ) τ‖ + ‖T2 (cpsi N χ) LX τ‖ := by
        rw [hdec]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      have hsq : ‖stepF (ce N m χ) τ‖ ^ 2 ≤
          2 * (lam LX τ ^ 2 * ‖stepF (cpsi N χ) τ‖ ^ 2) + 2 * ‖T2 (cpsi N χ) LX τ‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg (lam LX τ * ‖stepF (cpsi N χ) τ‖ - ‖T2 (cpsi N χ) LX τ‖)]
      have hwi := weight_ineq (a := a) (a' := a') hm hL haL ha'L hτ
      have hindv : (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ =
          Real.exp (2 * a * τ) := Set.indicator_of_mem (Set.mem_Iic.mpr hτ.le) _
      have hE := Real.exp_pos (2 * a * τ)
      have hFn : 0 ≤ ‖stepF (cpsi N χ) τ‖ ^ 2 := sq_nonneg _
      have h2 := hT2 τ
      simp only [Maj]
      rw [hindv]
      have hA : ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤
          (2 * (lam LX τ ^ 2 * ‖stepF (cpsi N χ) τ‖ ^ 2) + 2 * ‖T2 (cpsi N χ) LX τ‖ ^ 2) *
            (2 * Real.exp (2 * a * τ)) :=
        mul_le_mul hsq hw (hardyWeight_pos a b τ).le (by positivity)
      have hB : lam LX τ ^ 2 * Real.exp (2 * a * τ) * ‖stepF (cpsi N χ) τ‖ ^ 2 ≤
          κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) := by
        calc lam LX τ ^ 2 * Real.exp (2 * a * τ) * ‖stepF (cpsi N χ) τ‖ ^ 2
            ≤ κ * Real.exp (2 * a' * τ) * ‖stepF (cpsi N χ) τ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hwi hFn
          _ = κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * Real.exp (2 * a' * τ)) := by ring
          _ ≤ κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwlow τ) hFn) hκ0
      have hC : ‖T2 (cpsi N χ) LX τ‖ ^ 2 * Real.exp (2 * a * τ) ≤ T * Real.exp (2 * a * τ) :=
        mul_le_mul_of_nonneg_right h2 hE.le
      nlinarith
    · have hτ' : -LX ≤ τ := not_lt.mp hτ
      have hz : stepF (ce N m χ) τ = 0 := by
        rw [hdec, lam_zero hτ', T2_zero _ hτ']
        simp
      rw [hz]
      simp only [Maj, norm_zero]
      have : 0 ≤ 4 * κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) +
          4 * T * (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ := by positivity
      simpa using this
  have hmono : ∫ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤ ∫ τ : ℝ, Maj τ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun τ =>
      mul_nonneg (sq_nonneg _) (hardyWeight_pos a b τ).le)) hMajInt
      (Filter.Eventually.of_forall hpt)
  have hMajEq : ∫ τ : ℝ, Maj τ = 4 * κ * Ipsi +
      (4 * T) * (Real.exp ((2 * a) * (-LX)) / (2 * a)) := by
    simp only [Maj]
    rw [integral_add (hint.const_mul _) (hexpint.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator measurableSet_Iic,
      integral_exp_mul_Iic (by positivity)]
  rw [hMajEq] at hmono
  refine hmono.trans (le_of_eq ?_)
  have he : Real.exp ((2 * a) * (-LX)) = Real.exp (-2 * (m : ℝ)) := by
    congr 1
    linear_combination (-2 : ℝ) * haL
  have hmne : (m : ℝ) ≠ 0 := by linarith
  have hLXa : LX * a = m := by linarith
  rw [he, hκ, hTdef]
  have hane : a ≠ 0 := ha.ne'
  have hLne : LX ≠ 0 := hL.ne'
  have hm1ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have key : Real.exp 4 / LX * Ipsi * (Real.exp (-2 * (m : ℝ)) / (2 * a)) =
      Real.exp (-2 * (m : ℝ)) * Ipsi * (Real.exp 4 / (2 * m)) := by
    rw [← hLXa]
    field_simp
  calc 4 * (Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2) * Ipsi +
        4 * (Real.exp 4 / LX * Ipsi) * (Real.exp (-2 * (m : ℝ)) / (2 * a))
      = 4 * (Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2) * Ipsi +
        4 * (Real.exp 4 / LX * Ipsi * (Real.exp (-2 * (m : ℝ)) / (2 * a))) := by ring
    _ = _ := by
        rw [key]
        field_simp
        ring

theorem far_line : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (χ : Character N),
    ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2 ≤ C := by
  have hs2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  set Z : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  refine ⟨4 * Z ^ 2 * Jdecay, by
    have := Jdecay_nonneg
    positivity, ?_⟩
  intro N _ χ
  have hbound : ∀ s : ℂ, s.re ∈ Icc (4 : ℝ) 4 →
      ‖logDerivative χ s‖ ≤ Z * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    intro s hs
    have hre : s.re = 4 := le_antisymm hs.2 hs.1
    have hs' : 1 / 2 < s.re := by rw [hre]; norm_num
    have h1 : ‖logDerivative χ s‖ ≤ Z := by
      rw [logDerivative_eq_neg_tsum χ hs', norm_neg]
      refine (norm_tsum_le_tsum_norm (summable_logDerivative_terms χ hs').norm).trans ?_
      refine (summable_logDerivative_terms χ hs').norm.tsum_le_tsum (fun n => ?_) hs2
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h]
        simp [mangoldt]
      · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos h]
        have hexp : (1 / 2 + s).re = 9 / 2 := by
          rw [Complex.add_re, hre]
          norm_num
        rw [hexp]
        have h2 : mangoldt n ≤ (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
        have h3 : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have h4 : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (9 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
        have h5 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast]
          norm_num
        rw [h5] at h4
        have h6 : 0 < (n : ℝ) ^ (9 / 2 : ℝ) := by positivity
        rw [div_le_div_iff₀ h6 (by positivity)]
        have h7 : mangoldt n * ‖χ (n : ZMod N)‖ ≤ (n : ℝ) :=
          (mul_le_mul h2 h3 (norm_nonneg _) (by linarith)).trans (by linarith)
        calc mangoldt n * ‖χ (n : ZMod N)‖ * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h7 (by positivity)
          _ = (n : ℝ) ^ 3 := by ring
          _ ≤ (n : ℝ) ^ (9 / 2 : ℝ) := h4
          _ = 1 * (n : ℝ) ^ (9 / 2 : ℝ) := (one_mul _).symm
    have h8 : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
    nlinarith
  have hq := quarter_bound (a := 4) (b := 4) (by norm_num) (logDerivative χ) Z hbound 4
    ⟨le_rfl, le_rfl⟩
  rw [Jdecay, ← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => sq_nonneg _))
    (hardy_decay_integrable.const_mul _) (Filter.Eventually.of_forall hq)

theorem interface : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) →
    GRH N → ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m : ℝ) → ∀ χ ∈ oddCharacters N,
    ∀ e : HardySpace (alpha N) beta,
      (∀ s ∈ strip (alpha N) beta,
        fourierLaplace e s = (logDerivative χ s + gramColumn N m χ s) / (1 + s)) →
      ‖e‖ ^ 2 ≤ C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3 := by
  obtain ⟨C1, hC1, hline⟩ := line_ms
  obtain ⟨C2, hC2, hfar⟩ := far_line
  have he4 := Real.exp_pos 4
  refine ⟨(C1 + C2 + 1) * (8 + 2 * Real.exp 4), by positivity, ?_⟩
  intro N _ _even big grh m hm h18 χ hχodd e he
  have hχ : χ ≠ 1 := odd_character_ne_one χ (Finset.mem_filter.mp hχodd).2
  have hN4 := (large_parameters big).1
  have hlog10 : 10 < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos _) big
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hmR2 : (2 : ℝ) ≤ m := by
    have h1 : 1 ≤ Real.log (Real.log N) := by
      rw [Real.le_log_iff_exp_le hLpos]
      linarith [Real.exp_one_lt_three]
    linarith
  have hm2 : 2 ≤ m := by exact_mod_cast hmR2
  have hmpos : (0 : ℝ) < m := by linarith
  have ha : alpha N = 1 / Real.log (N : ℝ) := rfl
  obtain ⟨hnorm, hint, hIeq⟩ := ident N big grh m hm χ hχ e he
  have haL : alpha N * (m * Real.log N) = m := by
    rw [ha]
    field_simp
  have ha'L : alpha N / m * (m * Real.log N) = 1 := by
    rw [ha]
    field_simp
  have hmain := main_est N χ m (by omega) hm2 (alpha N) (alpha N / m) beta (large_alpha_pos big)
    (large_parameters big).2.2.le haL ha'L hint
  rw [← hnorm, hIeq] at hmain
  have hδpos : 0 < alpha N / m := div_pos (large_alpha_pos big) hmpos
  have hδ : alpha N / m ≤ 1 / 20 := by
    rw [ha, div_div, one_div, one_div]
    apply inv_anti₀ (by norm_num)
    nlinarith
  have h1 := hline N hN4 grh χ hχ (alpha N / m) hδpos hδ
  have h2 := hfar N χ
  have h1' : C1 * Real.log N ^ 2 / (alpha N / m) = C1 * (m * Real.log N ^ 3) := by
    rw [ha]
    field_simp
  rw [h1'] at h1
  set L := Real.log (N : ℝ) with hLdef
  set A : ℝ := 4 / ((m : ℝ) - 1) ^ 2 + 2 * Real.exp 4 / m with hA
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hA0 : 0 ≤ A := by positivity
  have hmA : (m : ℝ) * A ≤ 8 + 2 * Real.exp 4 := by
    have h3 : (m : ℝ) * (4 / ((m : ℝ) - 1) ^ 2) ≤ 8 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : (m : ℝ) * (2 * Real.exp 4 / m) = 2 * Real.exp 4 := by
      field_simp
    rw [hA, mul_add, h4]
    linarith
  have hmL : (1 : ℝ) ≤ m * L ^ 3 := by
    have : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hI : (∫ t : ℝ, ‖logDerivative χ (line (alpha N / m) t) / (1 + line (alpha N / m) t)‖ ^ 2) +
      ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2 ≤ (C1 + C2) * (m * L ^ 3) := by
    nlinarith
  have hexp0 := Real.exp_pos (-2 * (m : ℝ))
  have hL3 : 0 ≤ L ^ 3 := by positivity
  calc ‖e‖ ^ 2 ≤ Real.exp (-2 * (m : ℝ)) *
        ((∫ t : ℝ, ‖logDerivative χ (line (alpha N / m) t) / (1 + line (alpha N / m) t)‖ ^ 2) +
          ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2) * A := hmain
    _ ≤ Real.exp (-2 * (m : ℝ)) * ((C1 + C2) * (m * L ^ 3)) * A := by
        apply mul_le_mul_of_nonneg_right _ hA0
        exact mul_le_mul_of_nonneg_left hI hexp0.le
    _ = Real.exp (-2 * (m : ℝ)) * (C1 + C2) * L ^ 3 * (m * A) := by ring
    _ ≤ Real.exp (-2 * (m : ℝ)) * (C1 + C2) * L ^ 3 * (8 + 2 * Real.exp 4) :=
        mul_le_mul_of_nonneg_left hmA (by positivity)
    _ ≤ (C1 + C2 + 1) * (8 + 2 * Real.exp 4) * Real.exp (-2 * (m : ℝ)) * L ^ 3 := by
        have h5 : 0 ≤ Real.exp (-2 * (m : ℝ)) * L ^ 3 * (8 + 2 * Real.exp 4) := by positivity
        nlinarith

/-! ### Assembly -/

theorem diff_bound (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ)) (grh : GRH N)
    (m : ℕ) (hm : 1 ≤ m) (ha : alpha N < beta) (f : ℝ → ℝ) (sf : FiniteModelWeight f)
    (E Q : ℝ) (hE0 : 0 ≤ E) (hQ : 0 < Q)
    (hE : ∀ χ ∈ oddCharacters N, ‖avec N χ + bvec N m χ‖ ≤ E)
    (hS : ∑ χ ∈ oddCharacters N,
      (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2 ≤ Q ^ 2) :
    ‖(residualOperator ha N - Aop N m ha) (tvec N f sf)‖ ≤ E * Q := by
  have hN4 := (large_parameters big).1
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have hc : (0 : ℝ) ≤ 2 / (N.totient : ℝ) := by positivity
  have hop : residualOperator ha N - Aop N m ha = Dp N m - Dd N m := by
    unfold Aop
    abel
  rw [hop, sub_apply, Dd_tvec N big m hm f sf, sub_zero, Dp_tvec N big grh m hm f sf, norm_neg]
  have hpt : ∀ χ ∈ oddCharacters N,
      ‖((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
        (avec N χ + bvec N m χ)‖ ≤
      (E / (2 * Q)) * ((2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2) +
        (E * Q / 2) * (2 / (N.totient : ℝ)) := by
    intro χ hχ
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, norm_star]
    set x := ‖characterSample χ N (companion f)‖
    have hx : 0 ≤ x := norm_nonneg _
    have h1 := hE χ hχ
    have h2 : 0 ≤ (E / (2 * Q)) * (x - Q) ^ 2 := by positivity
    have key : (E / (2 * Q)) * (x - Q) ^ 2 = (E / (2 * Q)) * x ^ 2 + E * Q / 2 - x * E := by
      field_simp
      ring
    have h3 : x * E ≤ (E / (2 * Q)) * x ^ 2 + E * Q / 2 := by linarith
    calc 2 / (N.totient : ℝ) * x * ‖avec N χ + bvec N m χ‖
        ≤ 2 / (N.totient : ℝ) * x * E := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 / (N.totient : ℝ) * (x * E) := by ring
      _ ≤ 2 / (N.totient : ℝ) * ((E / (2 * Q)) * x ^ 2 + E * Q / 2) :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = _ := by ring
  calc ‖∑ χ ∈ oddCharacters N,
        ((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
          (avec N χ + bvec N m χ)‖
      ≤ ∑ χ ∈ oddCharacters N,
          ‖((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
            (avec N χ + bvec N m χ)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ oddCharacters N,
          ((E / (2 * Q)) * ((2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2) +
            (E * Q / 2) * (2 / (N.totient : ℝ))) := Finset.sum_le_sum hpt
    _ = (E / (2 * Q)) * (∑ χ ∈ oddCharacters N,
          (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2) +
          (E * Q / 2) * ∑ _χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (E / (2 * Q)) * Q ^ 2 + (E * Q / 2) * 1 := by
        rw [odd_count N even hN4]
        have h4 : 0 ≤ E / (2 * Q) := by positivity
        linarith [mul_le_mul_of_nonneg_left hS h4]
    _ = E * Q := by
        field_simp
        ring

theorem exp_bound {L : ℝ} (hL : 0 < L) {m : ℕ} (h18 : 18 * Real.log L ≤ (m : ℝ)) :
    Real.exp (-2 * (m : ℝ)) * L ^ 36 ≤ 1 := by
  have h1 : L ^ 36 = Real.exp (((36 : ℕ) : ℝ) * Real.log L) := by
    rw [Real.exp_nat_mul, Real.exp_log hL]
  rw [h1, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  push_cast
  linarith

theorem weight_sup {f : ℝ → ℝ} (sf : FiniteModelWeight f) : ∃ B : ℝ, 0 < B ∧ ∀ u, |f u| ≤ B := by
  obtain ⟨B, hB⟩ := sf.norm_bounded
  refine ⟨|B| + 1, by positivity, fun u => ?_⟩
  have h := hB u
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  linarith [le_abs_self B]

theorem weight_bound (C : ℝ) (hC : 0 < C)
    (hI : ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) →
      GRH N → ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m : ℝ) → ∀ χ ∈ oddCharacters N,
      ∀ e : HardySpace (alpha N) beta,
        (∀ s ∈ strip (alpha N) beta,
          fourierLaplace e s = (logDerivative χ s + gramColumn N m χ s) / (1 + s)) →
        ‖e‖ ^ 2 ≤ C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3)
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8))
    (hsym : ∀ u, f (1 - u) = f u) (B : ℝ) (hB0 : 0 < B) (hB : ∀ u, |f u| ≤ B)
    (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (hm : 1 ≤ m) (h18 : 18 * Real.log (Real.log N) ≤ (m : ℝ)) (ha : alpha N < beta) :
    ‖(residualOperator ha N - Aop N m ha) (tvec N f sf)‖ ≤
      Real.sqrt (C * (B ^ 2 * (Real.log 4 + 4))) / Real.log N ^ 16 := by
  have hL : 0 < Real.log (N : ℝ) := (large_parameters big).2.1
  have hc4 : 0 < Real.log 4 + 4 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  have hQ : 0 < Real.sqrt (B ^ 2 * (Real.log 4 + 4) * Real.log N) :=
    Real.sqrt_pos.mpr (by positivity)
  have hE : ∀ χ ∈ oddCharacters N, ‖avec N χ + bvec N m χ‖ ≤
      Real.sqrt (C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3) := by
    intro χ hχ
    have hχ1 := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
    have h1 := hI N even big grh m hm h18 χ hχ (avec N χ + bvec N m χ) (by
      intro s hs
      rw [fourierLaplace_add _ _ hs, avec_spec N big grh χ hχ1 s hs,
        bvec_spec N big m χ s hs, add_div])
    have h2 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (norm_nonneg _)] at h2
  have hS : ∑ χ ∈ oddCharacters N,
      (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2 ≤
      Real.sqrt (B ^ 2 * (Real.log 4 + 4) * Real.log N) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact sample_bound N even big f sf hs hsym B hB
  have h := diff_bound N even big grh m hm ha f sf _ _ (Real.sqrt_nonneg _) hQ hE hS
  refine h.trans ?_
  have hexp := exp_bound hL h18
  have h16 : Real.log (N : ℝ) ^ 16 = Real.sqrt (Real.log (N : ℝ) ^ 32) := by
    rw [show Real.log (N : ℝ) ^ 32 = (Real.log (N : ℝ) ^ 16) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [← Real.sqrt_mul (by positivity), le_div_iff₀ (by positivity), h16,
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hre : C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3 *
      (B ^ 2 * (Real.log 4 + 4) * Real.log N) * Real.log N ^ 32 =
      C * (B ^ 2 * (Real.log 4 + 4)) * (Real.exp (-2 * (m : ℝ)) * Real.log N ^ 36) := by ring
  rw [hre]
  exact mul_le_of_le_one_right (by positivity) hexp

theorem core : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) → GRH N →
    ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m : ℝ) →
    ∃ A : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta,
      (∀ s z : ℂ, s ∈ strip (alpha N) beta → z ∈ strip (alpha N) beta →
        fourierLaplace (A (evaluationVector z)) s = cutKernel N m s z) ∧ IsSelfAdjoint A ∧
      ∀ T : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta,
        (∀ s z : ℂ, s ∈ strip (alpha N) beta → z ∈ strip (alpha N) beta →
          ∃ k : HardySpace (alpha N) beta, (∀ v, fourierLaplace v z = inner ℂ k v) ∧
            fourierLaplace (T k) s = fullKernel N s z) → IsSelfAdjoint T →
        ∀ v₀ v₁ : HardySpace (alpha N) beta, rieszP N f0 v₀ → rieszP N f1 v₁ →
          ‖(T - A) v₀‖ + ‖(T - A) v₁‖ ≤ K / Real.log N ^ 16 := by
  obtain ⟨C, hC, hI⟩ := interface
  obtain ⟨B0, hB0p, hB0⟩ := weight_sup w0
  obtain ⟨B1, hB1p, hB1⟩ := weight_sup w1
  have hc4 : 0 < Real.log 4 + 4 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  have hK0 : 0 < Real.sqrt (C * (B0 ^ 2 * (Real.log 4 + 4))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hK1 : 0 < Real.sqrt (C * (B1 ^ 2 * (Real.log 4 + 4))) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨Real.sqrt (C * (B0 ^ 2 * (Real.log 4 + 4))) +
    Real.sqrt (C * (B1 ^ 2 * (Real.log 4 + 4))), by linarith, ?_⟩
  intro N inst even big grh m hm h18
  have ha := (large_parameters big).2.2
  refine ⟨Aop N m ha, fun s z hs hz => Aop_realizes N even big grh m hm ha s z hs hz,
    Aop_sa N even big grh m ha, ?_⟩
  intro T hT hTsa v₀ v₁ h0 h1
  rw [T_unique N even big grh ha T hT hTsa, riesz_tvec N big f0 w0 v₀ h0,
    riesz_tvec N big f1 w1 v₁ h1]
  have e0 := weight_bound C hC hI f0 w0 (fun _ h => f0_supp h) f0_symm B0 hB0p hB0 N even big
    grh m hm h18 ha
  have e1 := weight_bound C hC hI f1 w1 (fun _ h => f1_supp h) f1_symm B1 hB1p hB1 N even big
    grh m hm h18 ha
  rw [add_div]
  exact add_le_add e0 e1

end BPC

end

theorem Conjectures.Goldbach.BlueSpectralCShortPerronCutoff : (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let X : ℕ → ℕ → ℝ := fun N m => ((N : ℝ)^m)^2
    let taper : ℝ → ℕ → ℝ := fun X n =>
      if (n : ℝ) ≤ Real.sqrt X then 1
      else if (n : ℝ) ≤ X then Real.log (X / n) / Real.log (Real.sqrt X)
      else 0
    let gramColumn : (N : ℕ) → [NeZero N] → ℕ → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ m χ s =>
        ∑ n ∈ Finset.Icc 1 ⌊X N m⌋₊,
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ)*χ n*(n : ℂ)^(-(1/2+s))*
            (↑(taper (X N m) n) : ℂ)
    let cutoffKernel : (N : ℕ) → [NeZero N] → ℕ → ℂ → ℂ → ℂ := fun N _ m s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          gramColumn N m χ s * star (gramColumn N m χ z)
      let diag := ∑ n ∈ Finset.Icc 1 ⌊X N m⌋₊,
        (↑(taper (X N m) n) : ℂ)^2 * diagonal N w n
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - diag - M) / ((1 + s) * (1 + star z))
    let cutoffRealizes : (N : ℕ) → [NeZero N] → ℕ → (H N →L[ℂ] H N) → Prop :=
      fun N _ m T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Multipliable (euler N (s + star z)) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = cutoffKernel N m s z
    let y : ℝ → ℝ := fun u => 8 * (u - 1 / 2)
    let b : ℝ → ℝ := fun u => if |y u| < 1 then Real.exp (-1 / (1 - y u ^ 2)) else 0
    let bMass : ℝ := ∫ u : ℝ, b u ^ 2
    let mean : ℝ := (∫ u : ℝ, y u ^ 2 * b u ^ 2) / bMass
    let g : ℝ → ℝ := fun u => (y u ^ 2 - mean) * b u
    let gMass : ℝ := ∫ u : ℝ, g u ^ 2
    let f0 : ℝ → ℝ := fun u => b u / Real.sqrt bMass
    let f1 : ℝ → ℝ := fun u => g u / Real.sqrt gMass
    let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
    let U : ℝ := Real.exp 2 / (2 * Real.pi) *
      ((∫ u in Set.Ioi (0 : ℝ), D f0 u ^ 2) + ∫ u in Set.Ioi (0 : ℝ), D f1 u ^ 2)
    let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
      Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
        (fun τ : ℝ =>
          let u := Real.exp (-τ) / N
          (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))
    Multipliable twin ∧ 0 < bMass ∧ 0 < gMass ∧ 0 < U ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N], Even N →
        Real.exp 10 < (N:ℝ) → localGRH N →
        ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m:ℝ) →
          ∃ A : H N →L[ℂ] H N, cutoffRealizes N m A ∧ IsSelfAdjoint A ∧
            ∀ T : H N →L[ℂ] H N, realizes N T → IsSelfAdjoint T →
              ∀ v₀ v₁ : H N, riesz N f0 v₀ → riesz N f1 v₁ →
                ‖(T-A) v₀‖ + ‖(T-A) v₁‖ ≤ K/(Real.log N)^16) := by
  classical
  obtain ⟨K, hK, hcore⟩ := BPC.core
  refine ⟨GoldbachSpectral.twin_convergence.1, BPC.bMass_pos, BPC.gMass_pos, BPC.Uc_pos, K, hK, ?_⟩
  intro N inst even big grh m hm1 hm18
  obtain ⟨A, hA, hAsa, hrest⟩ := hcore N even big grh m hm1 hm18
  refine ⟨A, ?_, hAsa, ?_⟩
  · intro s z hs hz
    change s ∈ strip (alpha N) beta at hs
    change z ∈ strip (alpha N) beta at hz
    have hw : 0 < (s + star z).re := by
      have h1 := hs.1
      have h2 := hz.1
      have hzRe : (star z).re = z.re := rfl
      rw [Complex.add_re, hzRe]
      linarith [large_alpha_pos big]
    have hsubset : ({s + star z} : Set ℂ) ⊆ {w : ℂ | 0 < w.re} :=
      Set.singleton_subset_iff.mpr hw
    have heuler := (densityEulerProduct_hasProdUniformlyOn N {s + star z}
      isCompact_singleton hsubset).hasProd (Set.mem_singleton _)
    refine ⟨?_, ?_, evaluationVector z, evaluationVector_spec hz, hA s z hs hz⟩
    · convert heuler.multipliable using 1
      funext p
      by_cases hp : p.Prime ∧ 2 < p ∧ ¬ p ∣ N
      · simp only [densityEulerTerm, ite_eq_left hp]
      · simp only [densityEulerTerm, ite_eq_right hp, add_zero]
    · intro v
      exact ⟨fourierLaplace_integrable v hs, fourierLaplace_integrable v hz⟩
  · intro T hT hTsa v₀ v₁ h0 h1
    exact hrest T (fun s z hs hz => (hT s z hs hz).2.2.2.2) hTsa v₀ v₁ h0 h1
