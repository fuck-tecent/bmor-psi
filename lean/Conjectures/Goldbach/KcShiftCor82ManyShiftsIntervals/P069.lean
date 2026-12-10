import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P052

/- Original component Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesPerron.
Source SHA256 bf2cbaac100f20167199a0ae57f80bdae676f025f21ecfeb4dec1a1634b1015b; Git blob 45f623e2970aeed249572bc6438729c18e3ef318.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001
-- Ported from AnalyticNumberTheory.DirichletSeries.Perron in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section
open Complex Filter MeasureTheory Topology
namespace AnalyticNumberTheory.DirichletSeries

private theorem cpow_div_cpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (x : ℂ) ^ s / (y : ℂ) ^ s = ((x / y : ℝ) : ℂ) ^ s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxy0 : ((x / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hx hy).ne'
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero hy0,
    Complex.cpow_def_of_ne_zero hxy0, ← Complex.exp_sub, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, ← Complex.ofReal_log (div_pos hx hy).le,
    Real.log_div hx.ne' hy.ne']
  congr 1
  push_cast
  ring

private theorem continuous_ofReal_cpow_add_mul_I {y : ℝ} (hy : 0 < y) (x0 : ℝ) :
    Continuous fun t : ℝ ↦ (y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hfun : (fun t : ℝ ↦ (y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦ Complex.exp (Complex.log (y : ℂ) * ((x0 : ℂ) + (t : ℂ) * I)) := by
    funext t
    exact Complex.cpow_def_of_ne_zero hy0 _
  rw [hfun]
  exact Complex.continuous_exp.comp
    (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))

end AnalyticNumberTheory.DirichletSeries
end

section
open Complex Filter MeasureTheory Topology
namespace AnalyticNumberTheory.DirichletSeries

noncomputable def dirichletContourIntegral (a : ℕ → ℂ) (x c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-T)..T, LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)

theorem dirichletContourIntegral_eq_div_two_pi_mul_I (a : ℕ → ℂ) (x c T : ℝ) :
    (1 / (2 * Real.pi * I)) *
        (I * ∫ t in (-T)..T,
          LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            ((c : ℂ) + (t : ℂ) * I)) =
      dirichletContourIntegral a x c T := by
  rw [dirichletContourIntegral]
  field_simp [Complex.I_ne_zero]

private theorem norm_LSeries_term_le_of_re_le_re {a : ℕ → ℂ} {s₁ s₂ : ℂ}
    (h : s₁.re ≤ s₂.re) (n : ℕ) : ‖LSeries.term a s₂ n‖ ≤ ‖LSeries.term a s₁ n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hpow : (n : ℝ) ^ s₁.re ≤ (n : ℝ) ^ s₂.re :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hn) h
    have hpos : 0 < (n : ℝ) ^ s₁.re :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hpow

private theorem continuous_LSeries_vertical {a : ℕ → ℂ} {c : ℝ}
    (ha : LSeriesSummable a (c : ℂ)) :
    Continuous fun t : ℝ ↦ LSeries a ((c : ℂ) + (t : ℂ) * I) := by
  have hu : UniformCauchySeqOn (fun N z ↦ ∑ n ∈ Finset.range N, LSeries.term a z n)
      atTop {z : ℂ | c ≤ z.re} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hcauchy : CauchySeq (fun N ↦ ∑ n ∈ Finset.range N, ‖LSeries.term a (c : ℂ) n‖) :=
      ha.norm.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp hcauchy) ε hε
    refine ⟨N₀, fun m hm n hn z hz ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_comm, dist_eq_norm]
    have hsplit :
        (∑ k ∈ Finset.range n, LSeries.term a z k) - (∑ k ∈ Finset.range m, LSeries.term a z k) =
          ∑ k ∈ Finset.Ico m n, LSeries.term a z k :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    have hsplit_norm :
        (∑ k ∈ Finset.range n, ‖LSeries.term a (c : ℂ) k‖) -
            (∑ k ∈ Finset.range m, ‖LSeries.term a (c : ℂ) k‖) =
          ∑ k ∈ Finset.Ico m n, ‖LSeries.term a (c : ℂ) k‖ :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    rw [hsplit]
    have hsum_le :
        ‖∑ k ∈ Finset.Ico m n, LSeries.term a z k‖ ≤
          ∑ k ∈ Finset.Ico m n, ‖LSeries.term a (c : ℂ) k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_LSeries_term_le_of_re_le_re (by simpa using hz) k)
    have hlt := hN₀ n hn m hm
    rw [Real.dist_eq, hsplit_norm, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hlt
    exact hsum_le.trans_lt hlt
  have htu : TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range N, LSeries.term a z n)
      (LSeries a) atTop {z : ℂ | c ≤ z.re} := by
    refine hu.tendstoUniformlyOn_of_tendsto fun z hz ↦ ?_
    have hz_sum : LSeriesSummable a z := ha.of_re_le_re (by simpa using hz)
    exact hz_sum.hasSum.tendsto_sum_nat
  have htu_t : TendstoUniformlyOn
      (fun N (t : ℝ) ↦ ∑ n ∈ Finset.range N, LSeries.term a ((c : ℂ) + (t : ℂ) * I) n)
      (fun t : ℝ ↦ LSeries a ((c : ℂ) + (t : ℂ) * I)) atTop Set.univ := by
    refine (htu.comp (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I)).mono fun t _ ↦ ?_
    simp
  have hcont_on : ContinuousOn (fun t : ℝ ↦ LSeries a ((c : ℂ) + (t : ℂ) * I)) Set.univ := by
    refine htu_t.continuousOn (Eventually.of_forall fun N ↦ ?_).frequently
    have hcont_term : ∀ n : ℕ, Continuous fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [LSeries.term_zero]
        exact continuous_const
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hfun : (fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) =
            fun t : ℝ ↦ a n * Complex.exp (-Complex.log (n : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
          funext t
          rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
            Complex.cpow_def_of_ne_zero hn0]
          ring_nf
        rw [hfun]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
    refine Continuous.continuousOn ?_
    induction N with
    | zero => simpa using continuous_const
    | succ N ih =>
      have hfun : (fun t : ℝ ↦ ∑ n ∈ Finset.range (N + 1),
            LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) =
          fun t : ℝ ↦ (∑ n ∈ Finset.range N, LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) +
            LSeries.term a ((c : ℂ) + (t : ℂ) * I) N := by
        funext t
        exact Finset.sum_range_succ _ N
      rw [hfun]
      exact ih.add (hcont_term N)
  exact continuousOn_univ.mp hcont_on

theorem dirichletContourIntegral_eq_tsum {a : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 ≤ T) (ha : LSeriesSummable a (c : ℂ)) :
    dirichletContourIntegral a x c T =
      ∑' n : ℕ, (if n = 0 then 0 else a n * perronKernel (x / n) c T) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-T) T)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term a ((c : ℂ) + (t : ℂ) * I) n * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)
  have hF_cont (n : ℕ) : Continuous (F n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term_zero]
      exact continuous_const
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hterm_cont : Continuous fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n := by
        have hfun : (fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) =
            fun t : ℝ ↦ a n * Complex.exp (-Complex.log (n : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
          funext t
          rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
            Complex.cpow_def_of_ne_zero hn0]
          ring_nf
        rw [hfun]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
      exact (hterm_cont.mul (continuous_ofReal_cpow_add_mul_I hx c)).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h ↦ by
          have hre := congr_arg Complex.re h
          simp at hre
          linarith
  have hF_int (n : ℕ) : Integrable (F n) μ :=
    ((hF_cont n).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_norm_le (n : ℕ) (t : ℝ) :
      ‖F n t‖ ≤ (x ^ c / c) * ‖LSeries.term a (c : ℂ) n‖ := by
    dsimp [F]
    have hre_cpow : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre_cpow]
    have hre : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
      simpa [abs_of_pos hc] using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
    have hterm_le : ‖LSeries.term a ((c : ℂ) + (t : ℂ) * I) n‖ ≤ ‖LSeries.term a (c : ℂ) n‖ :=
      norm_LSeries_term_le_of_re_le_re (by simp) n
    calc
      ‖LSeries.term a ((c : ℂ) + (t : ℂ) * I) n‖ * x ^ c / ‖(c : ℂ) + (t : ℂ) * I‖
          ≤ ‖LSeries.term a (c : ℂ) n‖ * x ^ c / c :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hterm_le (Real.rpow_nonneg hx.le c))
          hc hre
      _ = (x ^ c / c) * ‖LSeries.term a (c : ℂ) n‖ := by ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ ∂μ := by
    have hmaj : Summable fun n : ℕ ↦ ((2 * T) * (x ^ c / c)) * ‖LSeries.term a (c : ℂ) n‖ :=
      ha.norm.mul_left _
    refine hmaj.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hconst : (∫ _ : ℝ, (x ^ c / c) * ‖LSeries.term a (c : ℂ) n‖ ∂μ) =
        ((2 * T) * (x ^ c / c)) * ‖LSeries.term a (c : ℂ) n‖ := by
      dsimp [μ]
      rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    have hIntConst : Integrable (fun _ : ℝ ↦ (x ^ c / c) * ‖LSeries.term a (c : ℂ) n‖) μ :=
      (continuous_const.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact integral_mono (hF_int n).norm hIntConst (hF_norm_le n)
  have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have htsum_pt (t : ℝ) :
      (∑' n : ℕ, F n t) = LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
        ((c : ℂ) + (t : ℂ) * I) := by
    have ht_sum : LSeriesSummable a ((c : ℂ) + (t : ℂ) * I) :=
      ha.of_re_le_re (by simp)
    exact ((ht_sum.hasSum.mul_right _).div_const _).tsum_eq
  rw [dirichletContourIntegral, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hLHS :
      (∫ t : ℝ, LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
          ((c : ℂ) + (t : ℂ) * I) ∂μ) =
        ∑' n : ℕ, ∫ t : ℝ, F n t ∂μ := by
    rw [integral_congr_ae (ae_of_all _ fun t ↦ (htsum_pt t).symm), hfub]
  rw [hLHS, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F, LSeries.term_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcongr :
        (∫ t : ℝ, F n t ∂μ) =
          a n * ∫ t in (-T)..T, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            ((c : ℂ) + (t : ℂ) * I) := by
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp [F]
      rw [LSeries.term_of_ne_zero hn, div_mul_eq_mul_div, div_div, mul_comm ((n : ℂ) ^ _),
        ← div_div, mul_div_assoc', ← cpow_div_cpow_of_pos hx hn_pos, Complex.ofReal_natCast]
      ring
    rw [hcongr, ite_eq_right hn, perronKernel]
    ring

private theorem one_sub_inv_le_log_of_pos {t : ℝ} (ht : 0 < t) : 1 - t⁻¹ ≤ Real.log t := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  linarith

private theorem abs_log_div_ge_of_band {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x) :
    |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hratio : 1 < y / x := (one_lt_div hx).mpr hxy
    have h1 := one_sub_inv_le_log_of_pos (zero_lt_one.trans hratio)
    rw [inv_div] at h1
    have hlog_neg : Real.log (x / y) < 0 := Real.log_neg (div_pos hx hy) ((div_lt_one hy).mpr hxy)
    rw [abs_of_neg hlog_neg, ← Real.log_inv, inv_div]
    rw [abs_of_neg (sub_neg.mpr hxy), neg_sub]
    calc
      (y - x) / (2 * x) ≤ (y - x) / y := by
        refine div_le_div_of_nonneg_left (sub_nonneg.mpr hxy.le) hy hhi
      _ = 1 - x / y := by field_simp [hy.ne']
      _ ≤ Real.log (y / x) := h1
  · simp
  · have hratio : 1 < x / y := (one_lt_div hy).mpr hyx
    have h1 := one_sub_inv_le_log_of_pos (zero_lt_one.trans hratio)
    rw [inv_div] at h1
    rw [abs_of_pos (Real.log_pos hratio), abs_of_pos (sub_pos.mpr hyx)]
    calc
      (x - y) / (2 * x) ≤ (x - y) / x := by
        refine div_le_div_of_nonneg_left (sub_nonneg.mpr hyx.le) hx (by linarith)
      _ = 1 - y / x := by field_simp [hx.ne']
      _ ≤ Real.log (x / y) := h1

private theorem abs_log_div_ge_log_two_of_not_band {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hnot : y < x / 2 ∨ 2 * x < y) : Real.log 2 ≤ |Real.log (x / y)| := by
  rcases hnot with hlo | hhi
  · have hgt : 2 < x / y := by
      rw [lt_div_iff₀ hy]
      linarith
    rw [abs_of_pos (Real.log_pos (by linarith : 1 < x / y))]
    exact Real.log_le_log (by norm_num) hgt.le
  · have hgt : 2 < y / x := by
      rw [lt_div_iff₀ hx]
      linarith
    have hneg : Real.log (x / y) < 0 := Real.log_neg (div_pos hx hy) ((div_lt_one hy).mpr (by linarith))
    rw [abs_of_neg hneg, ← Real.log_inv, inv_div]
    exact Real.log_le_log (by norm_num) hgt.le

private theorem finset_sum_Icc_eq_tsum_ite {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : ℕ → E) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, g n = ∑' n : ℕ, (if n ∈ Finset.Icc 1 M then g n else 0) := by
  symm
  rw [tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := Finset.Icc 1 M)
    (f := fun n : ℕ ↦ if n ∈ Finset.Icc 1 M then g n else 0) fun n hn ↦ ite_eq_right hn]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]

private theorem summable_ite_mem_Icc {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : ℕ → E) (M : ℕ) :
    Summable fun n : ℕ ↦ if n ∈ Finset.Icc 1 M then g n else 0 := by
  refine summable_of_hasFiniteSupport ?_
  exact (Finset.finite_toSet (Finset.Icc 1 M)).subset fun n hn ↦ by
    simp only [Function.mem_support, ne_eq] at hn
    by_contra hmem
    exact hn (ite_eq_right hmem)

theorem perron_truncated_sum_with_half {a : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) (ha : LSeriesSummable a (c : ℂ)) :
    let offBand := (x ^ c / (Real.pi * T * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖
    let nearBand := ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
      if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
        ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
      else 0
    let hitTerm := ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
      if (n : ℝ) = x then ‖a n‖ * (c / (Real.pi * T)) else 0
    ‖dirichletContourIntegral a x c T -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if (n : ℝ) = x then (1 / 2 : ℂ) * a n else a n)‖ ≤
      offBand + nearBand + hitTerm := by
  intro offBand nearBand hitTerm
  let g : ℕ → ℂ := fun n ↦
    (if n = 0 then 0 else a n * perronKernel (x / n) c T) -
      (if n ∈ Finset.Icc 1 ⌊x⌋₊ then (if (n : ℝ) = x then (1 / 2 : ℂ) * a n else a n) else 0)
  let bOff : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else if (n : ℝ) < x / 2 ∨ 2 * x < n then
      (x ^ c / (Real.pi * T * Real.log 2)) * ‖LSeries.term a (c : ℂ) n‖ else 0
  let bNear : ℕ → ℝ := fun n ↦
    if n ∈ Finset.Icc 1 ⌊2 * x⌋₊ then
      (if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
        ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
      else 0)
    else 0
  let bHit : ℕ → ℝ := fun n ↦
    if n ∈ Finset.Icc 1 ⌊2 * x⌋₊ then
      (if (n : ℝ) = x then ‖a n‖ * (c / (Real.pi * T)) else 0)
    else 0
  have hbOff_sum : Summable bOff := by
    have hmaj : Summable fun n : ℕ ↦
        (x ^ c / (Real.pi * T * Real.log 2)) * ‖LSeries.term a (c : ℂ) n‖ :=
      ha.norm.mul_left _
    refine hmaj.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · dsimp [bOff]
      split_ifs <;> positivity
    · dsimp [bOff]
      split_ifs with h0 hband
      · positivity
      · exact le_rfl
      · positivity
  have hbNear_sum : Summable bNear := summable_ite_mem_Icc _ ⌊2 * x⌋₊
  have hbHit_sum : Summable bHit := summable_ite_mem_Icc _ ⌊2 * x⌋₊
  have hg_bound (n : ℕ) : ‖g n‖ ≤ bOff n + bNear n + bHit n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [g, bOff, bNear, bHit]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hyn_pos : 0 < x / n := div_pos hx hn_pos
    have hgn_eq : ‖g n‖ ≤
        (if (n : ℝ) = x then ‖a n‖ * (c / (Real.pi * T))
         else ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))) := by
      rcases lt_trichotomy (n : ℝ) x with hnx | hnx | hxn
      · have hmem : n ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero hn0, (Nat.le_floor_iff hx.le).mpr hnx.le⟩
        have hy1 : 1 < x / n := (one_lt_div hn_pos).mpr hnx
        have hne : (n : ℝ) ≠ x := hnx.ne
        simp only [g, hn0, ↓reduceIte, hmem, hne]
        rw [show a n * perronKernel (x / n) c T - a n = a n * (perronKernel (x / n) c T - 1) by ring,
          norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_perronKernel_gt_one_sub_one_le hy1 hc hT).trans_eq
          (by rw [abs_of_pos (Real.log_pos hy1)])) (norm_nonneg _)
      · have hmem : n ∈ Finset.Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero hn0, (Nat.le_floor_iff hx.le).mpr hnx.le⟩
        have hy1 : x / n = 1 := by rw [hnx, div_self hx.ne']
        simp only [g, hn0, ↓reduceIte, hmem, hnx]
        rw [div_self hx.ne', show a n * perronKernel 1 c T - (1 / 2 : ℂ) * a n =
          a n * (perronKernel 1 c T - 1 / 2) by ring, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_perronKernel_one_sub_half_le hc hT) (norm_nonneg _)
      · have hnmem : n ∉ Finset.Icc 1 ⌊x⌋₊ := by
          simp only [Finset.mem_Icc, not_and]
          intro _
          exact not_le_of_gt ((Nat.floor_lt hx.le).mpr hxn)
        have hne : (n : ℝ) ≠ x := hxn.ne'
        have hy1 : x / n < 1 := (div_lt_one hn_pos).mpr hxn
        simp only [g, hn0, ↓reduceIte, hnmem, sub_zero, hne]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_perronKernel_lt_one_le hyn_pos hy1 hc hT)
          (norm_nonneg _)
    by_cases heq : (n : ℝ) = x
    · have hmem2 : n ∈ Finset.Icc 1 ⌊2 * x⌋₊ := Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hn0, (Nat.le_floor_iff (by positivity)).mpr (by linarith)⟩
      have hbHit_val : bHit n = ‖a n‖ * (c / (Real.pi * T)) := by
        dsimp [bHit]
        rw [ite_eq_left hmem2, ite_eq_left heq]
      have hb1 : 0 ≤ bOff n := by dsimp [bOff]; split_ifs <;> positivity
      have hb2 : 0 ≤ bNear n := by dsimp [bNear]; split_ifs <;> positivity
      simp only [heq, ↓reduceIte] at hgn_eq
      linarith
    · by_cases hband : (n : ℝ) < x / 2 ∨ 2 * x < n
      · have hlog_ge : Real.log 2 ≤ |Real.log (x / n)| :=
          abs_log_div_ge_log_two_of_not_band hx hn_pos hband
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hterm_n :
            ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) ≤
              (x ^ c / (Real.pi * T * Real.log 2)) * ‖LSeries.term a (c : ℂ) n‖ := by
          rw [LSeries.term_of_ne_zero hn0, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
          simp only [Complex.ofReal_re]
          rw [Real.div_rpow hx.le hn_pos.le]
          calc
            ‖a n‖ * ((x ^ c / (n : ℝ) ^ c) / (Real.pi * T * |Real.log (x / n)|))
                ≤ ‖a n‖ * ((x ^ c / (n : ℝ) ^ c) / (Real.pi * T * Real.log 2)) := by
              gcongr
            _ = (x ^ c / (Real.pi * T * Real.log 2)) * (‖a n‖ / (n : ℝ) ^ c) := by ring
        have hbOff_val : bOff n =
            (x ^ c / (Real.pi * T * Real.log 2)) * ‖LSeries.term a (c : ℂ) n‖ := by
          simp [bOff, hn0, hband]
        have hb2 : 0 ≤ bNear n := by dsimp [bNear]; split_ifs <;> positivity
        have hb3 : 0 ≤ bHit n := by simp [bHit, heq]
        simp only [heq, ↓reduceIte] at hgn_eq
        linarith
      · have hle_2x : (n : ℝ) ≤ 2 * x := not_lt.mp fun h ↦ hband (Or.inr h)
        have hge_x2 : x / 2 ≤ n := not_lt.mp fun h ↦ hband (Or.inl h)
        have hmem2 : n ∈ Finset.Icc 1 ⌊2 * x⌋₊ := Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero hn0, (Nat.le_floor_iff (by positivity)).mpr hle_2x⟩
        have hbNear_val : bNear n =
            ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) := by
          dsimp [bNear]
          rw [ite_eq_left hmem2, ite_eq_left ⟨hge_x2, heq⟩]
        have hb1 : 0 ≤ bOff n := by dsimp [bOff]; split_ifs <;> positivity
        have hb3 : 0 ≤ bHit n := by simp [bHit, heq]
        simp only [heq, ↓reduceIte] at hgn_eq
        linarith
  have hg_sum : Summable g :=
    (((hbOff_sum.add hbNear_sum).add hbHit_sum).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hg_bound).of_norm
  have hdiff_tsum :
      dirichletContourIntegral a x c T -
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if (n : ℝ) = x then (1 / 2 : ℂ) * a n else a n) =
        ∑' n : ℕ, g n := by
    have h2 : Summable fun n : ℕ ↦
        if n ∈ Finset.Icc 1 ⌊x⌋₊ then (if (n : ℝ) = x then (1 / 2 : ℂ) * a n else a n) else 0 :=
      summable_ite_mem_Icc _ ⌊x⌋₊
    have h1 : Summable fun n : ℕ ↦ if n = 0 then 0 else a n * perronKernel (x / n) c T :=
      (hg_sum.add h2).congr fun n ↦ by dsimp [g]; ring
    rw [dirichletContourIntegral_eq_tsum hx hc hT.le ha,
      finset_sum_Icc_eq_tsum_ite (fun n ↦ if (n : ℝ) = x then (1 / 2 : ℂ) * a n else a n) ⌊x⌋₊,
      ← h1.tsum_sub h2]
  have hnorm_le : ‖∑' n : ℕ, g n‖ ≤ ∑' n : ℕ, (bOff n + bNear n + bHit n) :=
    (norm_tsum_le_tsum_norm hg_sum.norm).trans
      (hg_sum.norm.tsum_le_tsum hg_bound ((hbOff_sum.add hbNear_sum).add hbHit_sum))
  have hbOff_le : ∑' n : ℕ, bOff n ≤ offBand := by
    have hmaj : Summable fun n : ℕ ↦
        (x ^ c / (Real.pi * T * Real.log 2)) * ‖LSeries.term a (c : ℂ) n‖ :=
      ha.norm.mul_left _
    calc
      ∑' n : ℕ, bOff n ≤ ∑' n : ℕ,
          (x ^ c / (Real.pi * T * Real.log 2)) * ‖LSeries.term a (c : ℂ) n‖ := by
        refine hbOff_sum.tsum_le_tsum (fun n ↦ ?_) hmaj
        dsimp [bOff]
        split_ifs
        · positivity
        · exact le_rfl
        · positivity
      _ = offBand := tsum_mul_left
  have hbNear_eq : ∑' n : ℕ, bNear n = nearBand := by
    rw [← finset_sum_Icc_eq_tsum_ite _ ⌊2 * x⌋₊]
  have hbHit_eq : ∑' n : ℕ, bHit n = hitTerm := by
    rw [← finset_sum_Icc_eq_tsum_ite _ ⌊2 * x⌋₊]
  rw [hdiff_tsum]
  calc
    ‖∑' n : ℕ, g n‖ ≤ ∑' n : ℕ, (bOff n + bNear n + bHit n) := hnorm_le
    _ = ∑' n : ℕ, bOff n + ∑' n : ℕ, bNear n + ∑' n : ℕ, bHit n := by
      rw [(hbOff_sum.add hbNear_sum).tsum_add hbHit_sum, hbOff_sum.tsum_add hbNear_sum]
    _ ≤ offBand + nearBand + hitTerm := by
      rw [hbNear_eq, hbHit_eq]
      gcongr

theorem perron_truncated_nonintegral {a : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) (hx_nonint : ∀ n : ℕ, (n : ℝ) ≠ x)
    (ha : LSeriesSummable a (c : ℂ)) :
    ‖dirichletContourIntegral a x c T - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
      (x ^ c / (Real.pi * T * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ +
        ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if x / 2 ≤ n then ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) else 0 := by
  have h := perron_truncated_sum_with_half hx hc hT ha
  dsimp only at h
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if (n : ℝ) = x then (1 / 2 : ℂ) * a n else a n)) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n :=
    Finset.sum_congr rfl fun n _ ↦ ite_eq_right (hx_nonint n)
  have hnear_eq :
      (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
            ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
          else 0) =
        ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if x / 2 ≤ n then ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) else 0 :=
    Finset.sum_congr rfl fun n _ ↦ by simp [hx_nonint n]
  have hhit_eq :
      (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if (n : ℝ) = x then ‖a n‖ * (c / (Real.pi * T)) else 0) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ ite_eq_right (hx_nonint n)
  rwa [hsum_eq, hnear_eq, hhit_eq, add_zero] at h

theorem perron_truncated_explicit {a : ℕ → ℂ} {x c T : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) (ha : LSeriesSummable a (c : ℂ)) :
    ‖dirichletContourIntegral a x c T - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
      (x ^ c / (Real.pi * T * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ +
        (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
            ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|))
          else 0) +
        (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if (n : ℝ) = x then ‖a n‖ * (1 / 2 + c / (Real.pi * T)) else 0) := by
  have hhalf := perron_truncated_sum_with_half hx hc hT ha
  dsimp only at hhalf
  let S_main := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n
  let S_half := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if (n : ℝ) = x then (1 / 2 : ℂ) * a n else a n)
  have hS_diff : ‖S_half - S_main‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, if (n : ℝ) = x then ‖a n‖ * (1 / 2 : ℝ) else 0 := by
    have heq : S_half - S_main =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if (n : ℝ) = x then -(1 / 2 : ℂ) * a n else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> ring
    rw [heq]
    have hnorm :
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if (n : ℝ) = x then -(1 / 2 : ℂ) * a n else 0)‖ ≤
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if (n : ℝ) = x then ‖a n‖ * (1 / 2 : ℝ) else 0 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      split_ifs
      · rw [norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_comm]
      · simp
    refine hnorm.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦ by
      split_ifs <;> positivity)
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (by linarith))⟩
  have hnear_le :
      (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
            ‖a n‖ * ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
          else 0) ≤
        ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if x / 2 ≤ n ∧ (n : ℝ) ≠ x then
            ‖a n‖ * (2 ^ c * (2 * x) / (Real.pi * T * |x - n|))
          else 0 := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    split_ifs with hcond
    · have hn_mem := Finset.mem_Icc.mp hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_mem.1
      have hle_2x : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by positivity)).mp hn_mem.2
      have hlog := abs_log_div_ge_of_band hx hn_pos hcond.1 hle_2x
      have hpow : (x / n) ^ c ≤ 2 ^ c := by
        refine Real.rpow_le_rpow (by positivity) ?_ hc.le
        rw [div_le_iff₀ hn_pos]
        linarith [hcond.1]
      have h1 : (x / n) ^ c / (Real.pi * T * |Real.log (x / n)|) ≤
          2 ^ c / (Real.pi * T * (|x - n| / (2 * x))) := by
        refine div_le_div₀ (by positivity) hpow
          (mul_pos (mul_pos Real.pi_pos hT) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hcond.2.symm))
            (by positivity))) (by gcongr)
      have h2 : 2 ^ c / (Real.pi * T * (|x - n| / (2 * x))) =
          2 ^ c * (2 * x) / (Real.pi * T * |x - n|) := by
        have hxn : |x - n| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hcond.2.symm)
        field_simp [Real.pi_ne_zero, hT.ne', hx.ne', hxn]
      exact mul_le_mul_of_nonneg_left (h1.trans_eq h2) (norm_nonneg _)
    · exact le_rfl
  have hhit_eq :
      (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if (n : ℝ) = x then ‖a n‖ * (c / (Real.pi * T)) else 0) +
        (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, if (n : ℝ) = x then ‖a n‖ * (1 / 2 : ℝ) else 0) =
      ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        if (n : ℝ) = x then ‖a n‖ * (1 / 2 + c / (Real.pi * T)) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  calc
    ‖dirichletContourIntegral a x c T - S_main‖
        = ‖(dirichletContourIntegral a x c T - S_half) + (S_half - S_main)‖ := by ring_nf
    _ ≤ ‖dirichletContourIntegral a x c T - S_half‖ + ‖S_half - S_main‖ := norm_add_le _ _
    _ ≤ _ := by linarith [hhalf, hS_diff, hnear_le, hhit_eq]

theorem perron_truncated_half_integer {a : ℕ → ℂ} {N : ℕ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 < T) (ha : LSeriesSummable a (c : ℂ)) :
    let x : ℝ := N + 1 / 2
    ‖dirichletContourIntegral a x c T - ∑ n ∈ Finset.Icc 1 N, a n‖ ≤
      (x ^ c / (Real.pi * T * Real.log 2)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ +
        (2 ^ c * (4 * x) / (Real.pi * T)) * ∑ n ∈ Finset.Icc 1 (2 * N + 1), ‖a n‖ := by
  intro x
  have hx_pos : 0 < x := by positivity
  have hx_nonint : ∀ n : ℕ, (n : ℝ) ≠ x := by
    intro n h
    dsimp [x] at h
    rcases le_or_gt n N with hn | hn
    · have : (n : ℝ) ≤ N := by exact_mod_cast hn
      linarith
    · have : (N + 1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have hfloor : ⌊x⌋₊ = N := by
    rw [Nat.floor_eq_iff hx_pos.le]
    dsimp [x]
    constructor <;> linarith
  have hfloor2 : ⌊2 * x⌋₊ = 2 * N + 1 := by
    have h2x : 2 * x = ((2 * N + 1 : ℕ) : ℝ) := by
      dsimp [x]
      push_cast
      ring
    rw [h2x, Nat.floor_natCast]
  have hex := perron_truncated_explicit hx_pos hc hT ha
  have hhit0 :
      (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          if (n : ℝ) = x then ‖a n‖ * (1 / 2 + c / (Real.pi * T)) else 0) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ ite_eq_right (hx_nonint n)
  rw [hfloor2] at hhit0
  rw [hfloor, hfloor2, hhit0, add_zero] at hex
  refine hex.trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs with hcond
  · have hdist : (1 / 2 : ℝ) ≤ |x - n| := by
      dsimp [x]
      rcases le_or_gt n N with hn | hn
      · have : (n : ℝ) ≤ N := by exact_mod_cast hn
        rw [abs_of_pos (by linarith)]
        linarith
      · have : (N + 1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [abs_of_neg (by linarith)]
        linarith
    have h1 : 2 ^ c * (2 * x) / (Real.pi * T * |x - n|) ≤
        2 ^ c * (2 * x) / (Real.pi * T * (1 / 2)) := by
      gcongr
    have h2 : 2 ^ c * (2 * x) / (Real.pi * T * (1 / 2)) = 2 ^ c * (4 * x) / (Real.pi * T) := by
      field_simp [Real.pi_ne_zero, hT.ne']
      ring
    rw [mul_comm (‖a n‖)]
    exact mul_le_mul_of_nonneg_right (h1.trans_eq h2) (norm_nonneg _)
  · positivity

def rieszDenom (k : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range (k + 1), (s + j)

noncomputable def rieszKernel (k : ℕ) (y c : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom k ((c : ℂ) + (t : ℂ) * I)

theorem rieszDenom_succ_left (k : ℕ) (s : ℂ) :
    rieszDenom k (s + 1) = ∏ j ∈ Finset.Ico 1 (k + 2), (s + j) := by
  unfold rieszDenom
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ico]
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    push_cast
    ring

theorem rieszDenom_partial_fraction (k : ℕ) (s : ℂ)
    (hs : ∀ j : ℕ, j ≤ k + 1 → s + j ≠ 0) :
    (1 / rieszDenom (k + 1) s) =
      (1 / ((k + 1 : ℕ) : ℂ)) * (1 / rieszDenom k s - 1 / rieszDenom k (s + 1)) := by
  have h1 : rieszDenom (k + 1) s = rieszDenom k s * (s + ((k + 1 : ℕ) : ℂ)) := by
    simp [rieszDenom, Finset.prod_range_succ]
  have h2 : rieszDenom (k + 1) s = s * rieszDenom k (s + 1) := by
    rw [rieszDenom_succ_left, rieszDenom]
    have hsplit : Finset.range (k + 2) = insert 0 (Finset.Ico 1 (k + 2)) := by
      ext j; simp; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    simp
  have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hd_k : rieszDenom k s ≠ 0 := by
    rw [rieszDenom, Finset.prod_ne_zero_iff]
    intro j hj
    exact hs j (by simp only [Finset.mem_range] at hj; omega)
  have hd_k1 : rieszDenom k (s + 1) ≠ 0 := by
    rw [rieszDenom_succ_left, Finset.prod_ne_zero_iff]
    intro j hj
    exact hs j (by simp only [Finset.mem_Ico] at hj; omega)
  have hd_full : rieszDenom (k + 1) s ≠ 0 := by
    rw [h1]
    exact mul_ne_zero hd_k (hs (k + 1) le_rfl)
  rw [div_sub_div _ _ hd_k hd_k1, one_mul, mul_one]
  have hnum : (rieszDenom k (s + 1) - rieszDenom k s) * rieszDenom (k + 1) s =
      ((k + 1 : ℕ) : ℂ) * (rieszDenom k s * rieszDenom k (s + 1)) := by
    have hsub : (s + ((k + 1 : ℕ) : ℂ)) - s = ((k + 1 : ℕ) : ℂ) := by ring
    calc
      (rieszDenom k (s + 1) - rieszDenom k s) * rieszDenom (k + 1) s
          = rieszDenom k (s + 1) * rieszDenom (k + 1) s -
              rieszDenom k s * rieszDenom (k + 1) s := sub_mul _ _ _
      _ = rieszDenom k (s + 1) * (rieszDenom k s * (s + ((k + 1 : ℕ) : ℂ))) -
            rieszDenom k s * (s * rieszDenom k (s + 1)) := by
          nth_rw 1 [h1]
          nth_rw 1 [h2]
      _ = ((s + ((k + 1 : ℕ) : ℂ)) - s) * (rieszDenom k s * rieszDenom k (s + 1)) := by ring
      _ = ((k + 1 : ℕ) : ℂ) * (rieszDenom k s * rieszDenom k (s + 1)) := by rw [hsub]
  rw [div_eq_mul_inv (a := 1), one_mul, div_eq_mul_inv (a := 1), one_mul]
  field_simp [hk_ne, hd_k, hd_k1, hd_full]
  linear_combination -hnum

private theorem continuous_rieszDenom (k : ℕ) (c : ℝ) :
    Continuous fun t : ℝ ↦ rieszDenom k ((c : ℂ) + (t : ℂ) * I) := by
  induction k with
  | zero =>
    have hfun : (fun t : ℝ ↦ rieszDenom 0 ((c : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I := by
      funext t
      simp [rieszDenom]
    rw [hfun]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  | succ k ih =>
    have hfun : (fun t : ℝ ↦ rieszDenom (k + 1) ((c : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ rieszDenom k ((c : ℂ) + (t : ℂ) * I) *
          (((c : ℂ) + (t : ℂ) * I) + ((k + 1 : ℕ) : ℂ)) := by
      funext t
      simp [rieszDenom, Finset.prod_range_succ]
    rw [hfun]
    exact ih.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add
      continuous_const)

private theorem prod_norm_ge_one (z : ℂ) (S : Finset ℕ) (hS : ∀ j ∈ S, (1 : ℝ) ≤ ‖z + j‖) :
    1 ≤ ∏ j ∈ S, ‖z + j‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hS a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))

theorem norm_rieszDenom_ge {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖rieszDenom k ((c : ℂ) + (t : ℂ) * I)‖ := by
  let s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hnorm_j01 : c ^ 2 + t ^ 2 ≤ ‖s + (0 : ℕ)‖ * ‖s + (1 : ℕ)‖ := by
    have hsq : c ^ 2 + t ^ 2 = ‖s‖ * ‖s‖ := by
      rw [← sq, Complex.sq_norm, Complex.normSq_apply]
      simp [s]
      ring
    have hs1 : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
        Complex.add_im, Complex.mul_im, Complex.one_im]
      nlinarith
    calc
      c ^ 2 + t ^ 2 = ‖s‖ * ‖s‖ := hsq
      _ ≤ ‖s‖ * ‖s + 1‖ := by gcongr
      _ = ‖s + (0 : ℕ)‖ * ‖s + (1 : ℕ)‖ := by simp
  have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Ico 2 (k + 1))) := by
    ext j; simp; omega
  have h0_nmem : 0 ∉ insert 1 (Finset.Ico 2 (k + 1)) := by simp
  have h1_nmem : 1 ∉ Finset.Ico 2 (k + 1) := by simp
  rw [rieszDenom, norm_prod, hsplit, Finset.prod_insert h0_nmem, Finset.prod_insert h1_nmem,
    ← mul_assoc]
  have htail_ge_one : 1 ≤ ∏ j ∈ Finset.Ico 2 (k + 1), ‖s + j‖ := by
    refine prod_norm_ge_one s (Finset.Ico 2 (k + 1)) fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj
    have hre : c + j ≤ ‖s + j‖ := by
      simpa [s, abs_of_pos (by positivity : 0 < c + j)] using Complex.abs_re_le_norm (s + j)
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj.1
    linarith
  calc
    c ^ 2 + t ^ 2 ≤ ‖s + (0 : ℕ)‖ * ‖s + (1 : ℕ)‖ := hnorm_j01
    _ = (‖s + (0 : ℕ)‖ * ‖s + (1 : ℕ)‖) * 1 := (mul_one _).symm
    _ ≤ (‖s + (0 : ℕ)‖ * ‖s + (1 : ℕ)‖) * ∏ j ∈ Finset.Ico 2 (k + 1), ‖s + j‖ :=
      mul_le_mul_of_nonneg_left htail_ge_one (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem integrable_inv_sq_add {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹ := by
  have hint : Integrable fun t : ℝ ↦ c ^ (-2 : ℝ) * (1 + (c⁻¹ * t) ^ 2)⁻¹ :=
    (integrable_inv_one_add_mul_sq (inv_ne_zero hc.ne')).const_mul _
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  rw [Real.rpow_neg hc.le, Real.rpow_two]
  field_simp [hc.ne']

theorem integrable_cpow_div_rieszDenom {k : ℕ} (hk : 1 ≤ k) {y c : ℝ}
    (hy : 0 < y) (hc : 0 < c) :
    Integrable fun t : ℝ ↦
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom k ((c : ℂ) + (t : ℂ) * I) := by
  have hdenom_ne : ∀ t : ℝ, rieszDenom k ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 ↦ by
    have hge := norm_rieszDenom_ge hk hc t
    rw [h0, norm_zero] at hge
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    linarith
  have hcont : Continuous fun t : ℝ ↦
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom k ((c : ℂ) + (t : ℂ) * I) :=
    (continuous_ofReal_cpow_add_mul_I hy c).div (continuous_rieszDenom k c) hdenom_ne
  refine ((integrable_inv_sq_add hc).const_mul (y ^ c)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hre]
  have hge := norm_rieszDenom_ge hk hc t
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  calc
    y ^ c / ‖rieszDenom k ((c : ℂ) + (t : ℂ) * I)‖ ≤ y ^ c / (c ^ 2 + t ^ 2) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) hpos hge
    _ = y ^ c * (c ^ 2 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

private theorem rieszKernel_one {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    rieszKernel 1 y c = if 1 ≤ y then ((1 - y⁻¹ : ℝ) : ℂ) else 0 := by
  let g : ℝ → ℂ := fun t ↦
    (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom 1 ((c : ℂ) + (t : ℂ) * I)
  have hg_int : Integrable g volume := integrable_cpow_div_rieszDenom le_rfl hy hc
  have hlim_int :
      Tendsto (fun T : ℝ ↦ (1 / (2 * Real.pi : ℂ)) * ∫ t in (-T)..T, g t)
        atTop (𝓝 (rieszKernel 1 y c)) := by
    have ht := intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
    simpa [rieszKernel] using ht.const_mul (1 / (2 * Real.pi : ℂ))
  have hg_eq (t : ℝ) :
      g t = (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) -
        ((y⁻¹ : ℝ) : ℂ) * ((y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) /
          (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    let s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs : ∀ j : ℕ, j ≤ 1 → s + j ≠ 0 := fun j _ h ↦ by
      have hre := congr_arg Complex.re h
      simp [s] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hpf := rieszDenom_partial_fraction 0 s hs
    have hd0 : rieszDenom 0 s = s := by simp [rieszDenom]
    have hd0' : rieszDenom 0 (s + 1) = s + 1 := by simp [rieszDenom]
    rw [hd0, hd0'] at hpf
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hpow : (y : ℂ) ^ (s + 1) = (y : ℂ) ^ s * (y : ℂ) := by
      rw [Complex.cpow_add _ _ hyc, Complex.cpow_one]
    have hs1 : (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) = s + 1 := by
      simp only [s]
      push_cast
      ring
    change (y : ℂ) ^ s / rieszDenom (0 + 1) s =
      (y : ℂ) ^ s / s - ((y⁻¹ : ℝ) : ℂ) * ((y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) /
        (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I))
    rw [div_eq_mul_inv (a := (y : ℂ) ^ s), ← one_div, hpf, hs1, hpow]
    push_cast
    field_simp [hyc, hs 0 (by omega), hs 1 (by omega)]
  have hperron_split (T : ℝ) :
      (1 / (2 * Real.pi : ℂ)) * ∫ t in (-T)..T, g t =
        perronKernel y c T - ((y⁻¹ : ℝ) : ℂ) * perronKernel y (c + 1) T := by
    have hc1 : Continuous fun t : ℝ ↦
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) :=
      (continuous_ofReal_cpow_add_mul_I hy c).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h ↦ by
          have hre := congr_arg Complex.re h; simp at hre; linarith
    have hc2 : Continuous fun t : ℝ ↦
        ((y⁻¹ : ℝ) : ℂ) * ((y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) /
          (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I)) :=
      continuous_const.mul ((continuous_ofReal_cpow_add_mul_I hy (c + 1)).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h ↦ by
          have hre := congr_arg Complex.re h; simp at hre; linarith)
    have hint_eq :
        (∫ t in (-T)..T, g t) =
          (∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) -
            ((y⁻¹ : ℝ) : ℂ) * ∫ t in (-T)..T,
              (y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) / (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) := by
      have hcongr :
          (∫ t in (-T)..T, g t) =
            ∫ t in (-T)..T,
              ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) -
                ((y⁻¹ : ℝ) : ℂ) * ((y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) /
                  (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I))) :=
        intervalIntegral.integral_congr fun t _ ↦ hg_eq t
      rw [hcongr, intervalIntegral.integral_sub (hc1.intervalIntegrable (-T) T)
        (hc2.intervalIntegrable (-T) T), intervalIntegral.integral_const_mul]
    rw [hint_eq, perronKernel, perronKernel]
    ring
  have hlim_perron :
      Tendsto (fun T : ℝ ↦ perronKernel y c T - ((y⁻¹ : ℝ) : ℂ) * perronKernel y (c + 1) T)
        atTop (𝓝 ((perronLimit y : ℂ) - ((y⁻¹ : ℝ) : ℂ) * (perronLimit y : ℂ))) :=
    (tendsto_perronKernel hy hc).sub ((tendsto_perronKernel hy (by linarith)).const_mul _)
  have heq_lim :
      rieszKernel 1 y c = (perronLimit y : ℂ) - ((y⁻¹ : ℝ) : ℂ) * (perronLimit y : ℂ) :=
    tendsto_nhds_unique hlim_int (hlim_perron.congr fun T ↦ (hperron_split T).symm)
  rw [heq_lim]
  rcases lt_trichotomy y 1 with hlt | rfl | hgt
  · simp [perronLimit, not_lt_of_gt hlt, hlt.ne, not_le_of_gt hlt]
  · simp [perronLimit]
  · simp [perronLimit, hgt, hgt.le]

theorem rieszKernel_eq {k : ℕ} (hk : 1 ≤ k) {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    rieszKernel k y c =
      if 1 ≤ y then (((1 - y⁻¹) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  induction k, hk using Nat.le_induction generalizing c with
  | base =>
    simpa [Nat.factorial_one] using rieszKernel_one hy hc
  | succ k hk ih =>
    have hc1 : 0 < c + 1 := by linarith
    have hint1 := integrable_cpow_div_rieszDenom hk hy hc
    have hint2 := integrable_cpow_div_rieszDenom hk hy hc1
    have hsplit : ∀ t : ℝ,
        (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom (k + 1) ((c : ℂ) + (t : ℂ) * I) =
          (1 / ((k + 1 : ℕ) : ℂ)) *
            ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom k ((c : ℂ) + (t : ℂ) * I) -
              ((y⁻¹ : ℝ) : ℂ) * ((y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) /
                rieszDenom k (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I))) := by
      intro t
      let s : ℂ := (c : ℂ) + (t : ℂ) * I
      have hs : ∀ j : ℕ, j ≤ k + 1 → s + j ≠ 0 := fun j _ h ↦ by
        have hre := congr_arg Complex.re h
        simp [s] at hre
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hpf := rieszDenom_partial_fraction k s hs
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have hpow : (y : ℂ) ^ (s + 1) = (y : ℂ) ^ s * (y : ℂ) := by
        rw [Complex.cpow_add _ _ hyc, Complex.cpow_one]
      have hs1 : (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) = s + 1 := by
        simp only [s]; push_cast; ring
      change (y : ℂ) ^ s / rieszDenom (k + 1) s =
        (1 / ((k + 1 : ℕ) : ℂ)) *
          ((y : ℂ) ^ s / rieszDenom k s -
            ((y⁻¹ : ℝ) : ℂ) * ((y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) /
              rieszDenom k (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I)))
      rw [hs1, hpow, div_eq_mul_inv (a := (y : ℂ) ^ s), ← one_div, hpf]
      push_cast
      have hy_cancel : ((y : ℂ)⁻¹) * ((y : ℂ) ^ s * (y : ℂ)) = (y : ℂ) ^ s := by
        rw [mul_left_comm, inv_mul_cancel₀ hyc, mul_one]
      rw [mul_div_assoc' ((y : ℂ)⁻¹), hy_cancel]
      ring
    have hrec : rieszKernel (k + 1) y c =
        (1 / ((k + 1 : ℕ) : ℂ)) * (rieszKernel k y c - ((y⁻¹ : ℝ) : ℂ) * rieszKernel k y (c + 1)) := by
      rw [rieszKernel]
      have hcongr :
          (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom (k + 1) ((c : ℂ) + (t : ℂ) * I)) =
            (1 / ((k + 1 : ℕ) : ℂ)) *
              ((∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom k ((c : ℂ) + (t : ℂ) * I)) -
                ((y⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
                  (y : ℂ) ^ (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I) /
                    rieszDenom k (((c + 1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
        rw [integral_congr_ae (ae_of_all _ hsplit), integral_const_mul,
          integral_sub hint1 (hint2.const_mul _), integral_const_mul]
      rw [hcongr, rieszKernel, rieszKernel]
      ring
    rw [hrec, ih hc, ih hc1]
    split_ifs with hy1
    · rw [Nat.factorial_succ]
      push_cast
      have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1_ne, hk_fac]
      ring
    · simp

theorem integrable_LSeries_riesz {a : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k) {x c : ℝ}
    (hx : 0 < x) (hc : 0 < c) (ha : LSeriesSummable a (c : ℂ)) :
    Integrable fun t : ℝ ↦
      LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) /
        rieszDenom k ((c : ℂ) + (t : ℂ) * I) := by
  let M : ℝ := ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖
  have hcont_L := continuous_LSeries_vertical ha
  have hdenom_ne : ∀ t : ℝ, rieszDenom k ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 ↦ by
    have hge := norm_rieszDenom_ge hk hc t
    rw [h0, norm_zero] at hge
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    linarith
  have hpow_cont : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) := by
    have hfun : (fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k)) =
        fun t : ℝ ↦ (x : ℂ) ^ (k : ℂ) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
      funext t
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
      congr 1
      ring
    rw [hfun]
    exact continuous_const.mul (continuous_ofReal_cpow_add_mul_I hx c)
  have hcont : Continuous fun t : ℝ ↦
      LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) /
        rieszDenom k ((c : ℂ) + (t : ℂ) * I) :=
    (hcont_L.mul hpow_cont).div (continuous_rieszDenom k c) hdenom_ne
  refine ((integrable_inv_sq_add hc).const_mul (M * x ^ (c + k))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  have hL_le : ‖LSeries a ((c : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    have ht_sum : LSeriesSummable a ((c : ℂ) + (t : ℂ) * I) := ha.of_re_le_re (by simp)
    calc
      ‖LSeries a ((c : ℂ) + (t : ℂ) * I)‖
          ≤ ∑' n : ℕ, ‖LSeries.term a ((c : ℂ) + (t : ℂ) * I) n‖ :=
        norm_tsum_le_tsum_norm ht_sum.norm
      _ ≤ M := ht_sum.norm.tsum_le_tsum (fun n ↦ norm_LSeries_term_le_of_re_le_re (by simp) n)
          ha.norm
  have hpow_norm : ‖(x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k)‖ = x ^ (c + k) := by
    have hre : ((c : ℂ) + (t : ℂ) * I + (k : ℂ)).re = c + k := by simp
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  have hge := norm_rieszDenom_ge hk hc t
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  rw [norm_div, norm_mul, hpow_norm]
  calc
    ‖LSeries a ((c : ℂ) + (t : ℂ) * I)‖ * x ^ (c + k) / ‖rieszDenom k ((c : ℂ) + (t : ℂ) * I)‖
        ≤ M * x ^ (c + k) / (c ^ 2 + t ^ 2) := by
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hL_le
        (Real.rpow_nonneg hx.le _)) hpos hge
    _ = M * x ^ (c + k) * (c ^ 2 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

theorem riesz_perron_formula {a : ℕ → ℂ} {k : ℕ} (hk : 1 ≤ k) {x c : ℝ}
    (hx : 0 < x) (hc : 0 < c) (ha : LSeriesSummable a (c : ℂ)) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) /
          rieszDenom k ((c : ℂ) + (t : ℂ) * I) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (((x - n : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term a ((c : ℂ) + (t : ℂ) * I) n * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) /
      rieszDenom k ((c : ℂ) + (t : ℂ) * I)
  have hdenom_ne : ∀ t : ℝ, rieszDenom k ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h0 ↦ by
    have hge := norm_rieszDenom_ge hk hc t
    rw [h0, norm_zero] at hge
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    linarith
  have hpow_cont : Continuous fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) := by
    have hfun : (fun t : ℝ ↦ (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k)) =
        fun t : ℝ ↦ (x : ℂ) ^ (k : ℂ) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
      funext t
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
      congr 1
      ring
    rw [hfun]
    exact continuous_const.mul (continuous_ofReal_cpow_add_mul_I hx c)
  have hF_cont (n : ℕ) : Continuous (F n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term_zero]
      exact continuous_const
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hterm_cont : Continuous fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n := by
        have hfun : (fun t : ℝ ↦ LSeries.term a ((c : ℂ) + (t : ℂ) * I) n) =
            fun t : ℝ ↦ a n * Complex.exp (-Complex.log (n : ℂ) * ((c : ℂ) + (t : ℂ) * I)) := by
          funext t
          rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
            Complex.cpow_def_of_ne_zero hn0]
          ring_nf
        rw [hfun]
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
      exact (hterm_cont.mul hpow_cont).div (continuous_rieszDenom k c) hdenom_ne
  have hF_norm_le (n : ℕ) (t : ℝ) :
      ‖F n t‖ ≤ ‖LSeries.term a (c : ℂ) n‖ * x ^ (c + k) * (c ^ 2 + t ^ 2)⁻¹ := by
    dsimp [F]
    rw [norm_div, norm_mul]
    have hpow_norm : ‖(x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k)‖ = x ^ (c + k) := by
      have hre : ((c : ℂ) + (t : ℂ) * I + (k : ℂ)).re = c + k := by simp
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
    have hterm_le : ‖LSeries.term a ((c : ℂ) + (t : ℂ) * I) n‖ ≤ ‖LSeries.term a (c : ℂ) n‖ :=
      norm_LSeries_term_le_of_re_le_re (by simp) n
    have hge := norm_rieszDenom_ge hk hc t
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    rw [hpow_norm]
    calc
      ‖LSeries.term a ((c : ℂ) + (t : ℂ) * I) n‖ * x ^ (c + k) / ‖rieszDenom k ((c : ℂ) + (t : ℂ) * I)‖
          ≤ ‖LSeries.term a (c : ℂ) n‖ * x ^ (c + k) / (c ^ 2 + t ^ 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hterm_le (Real.rpow_nonneg hx.le _)) hpos hge
      _ = ‖LSeries.term a (c : ℂ) n‖ * x ^ (c + k) * (c ^ 2 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hF_int (n : ℕ) : Integrable (F n) volume :=
    ((integrable_inv_sq_add hc).const_mul (‖LSeries.term a (c : ℂ) n‖ * x ^ (c + k))).mono'
      (hF_cont n).aestronglyMeasurable (ae_of_all _ fun t ↦ by
        simpa [mul_assoc] using hF_norm_le n t)
  have hF_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    let I0 : ℝ := ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹
    have hmaj : Summable fun n : ℕ ↦ (x ^ (c + k) * I0) * ‖LSeries.term a (c : ℂ) n‖ :=
      ha.norm.mul_left _
    refine hmaj.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hconst : (∫ t : ℝ, ‖LSeries.term a (c : ℂ) n‖ * x ^ (c + k) * (c ^ 2 + t ^ 2)⁻¹) =
        (x ^ (c + k) * I0) * ‖LSeries.term a (c : ℂ) n‖ := by
      rw [integral_const_mul]
      dsimp [I0]
      ring
    rw [← hconst]
    exact integral_mono (hF_int n).norm ((integrable_inv_sq_add hc).const_mul _) (hF_norm_le n)
  have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have htsum_pt (t : ℝ) :
      (∑' n : ℕ, F n t) =
        LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) /
          rieszDenom k ((c : ℂ) + (t : ℂ) * I) := by
    have ht_sum : LSeriesSummable a ((c : ℂ) + (t : ℂ) * I) := ha.of_re_le_re (by simp)
    exact ((ht_sum.hasSum.mul_right _).div_const _).tsum_eq
  have hLHS :
      (1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ, LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) /
            rieszDenom k ((c : ℂ) + (t : ℂ) * I) =
        ∑' n : ℕ, (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F n t := by
    have heq_int :
        (∫ t : ℝ, LSeries a ((c : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) /
            rieszDenom k ((c : ℂ) + (t : ℂ) * I)) =
          ∑' n : ℕ, ∫ t : ℝ, F n t := by
      rw [integral_congr_ae (ae_of_all _ fun t ↦ (htsum_pt t).symm), hfub]
    rw [heq_int, tsum_mul_left]
  rw [hLHS, finset_sum_Icc_eq_tsum_ite]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [F, LSeries.term_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hcongr :
        (∫ t : ℝ, F n t) =
          (a n * (x : ℂ) ^ (k : ℂ)) * ∫ t : ℝ,
            ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / rieszDenom k ((c : ℂ) + (t : ℂ) * I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp [F]
      rw [LSeries.term_of_ne_zero hn0]
      have hpow_x : (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + k) =
          (x : ℂ) ^ (k : ℂ) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
        congr 1
        ring
      rw [hpow_x]
      have hdiv := cpow_div_cpow_of_pos hx hn_pos ((c : ℂ) + (t : ℂ) * I)
      rw [Complex.ofReal_natCast] at hdiv
      calc
        a n / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
              ((x : ℂ) ^ (k : ℂ) * (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) /
            rieszDenom k ((c : ℂ) + (t : ℂ) * I)
            = (a n * (x : ℂ) ^ (k : ℂ)) *
                (((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) /
                  rieszDenom k ((c : ℂ) + (t : ℂ) * I)) := by ring
        _ = (a n * (x : ℂ) ^ (k : ℂ)) *
              (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
                rieszDenom k ((c : ℂ) + (t : ℂ) * I)) := by rw [hdiv]
    rw [hcongr, show (1 / (2 * Real.pi : ℂ)) * ((a n * (x : ℂ) ^ (k : ℂ)) *
        ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
          rieszDenom k ((c : ℂ) + (t : ℂ) * I)) =
        (a n * (x : ℂ) ^ (k : ℂ)) * rieszKernel k (x / n) c by rw [rieszKernel]; ring]
    rw [rieszKernel_eq hk (div_pos hx hn_pos) hc]
    have hmem_iff : n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ x / n := by
      rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff hx.le]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨Nat.pos_of_ne_zero hn0, h⟩
    by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
    · have hy1 : 1 ≤ x / n := hmem_iff.mp hmem
      simp only [hmem, ↓reduceIte, hy1]
      have hx_pow : (x : ℂ) ^ (k : ℂ) = (((x ^ k : ℝ) : ℂ)) := by
        rw [Complex.cpow_natCast, Complex.ofReal_pow]
      rw [hx_pow, mul_assoc]
      congr 1
      have heq_r : x ^ k * ((1 - (x / n)⁻¹) ^ k / (k.factorial : ℝ)) =
          (x - n) ^ k / (k.factorial : ℝ) := by
        rw [inv_div, mul_div_assoc', ← mul_pow, mul_sub, mul_one,
          mul_div_cancel₀ _ hx.ne']
      rw [← Complex.ofReal_mul, heq_r]
    · have hnot1 : ¬(1 ≤ x / n) := fun h ↦ hmem (hmem_iff.mpr h)
      simp only [hmem, ↓reduceIte, hnot1, mul_zero]

end AnalyticNumberTheory.DirichletSeries


end

end SourcePart001

