import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.PntQualitative

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ZetaPolePlusLogBound

open Complex Topology Filter Set

theorem zeta_pole_bound_small_height :
    ∃ Z : ℝ, 0 < Z ∧ ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 → |u| ≤ 3 →
      ‖riemannZeta (1 + x + I * u)‖ ≤ Z / |u| := by
  have hnear : ∀ᶠ s : ℂ in 𝓝[≠] 1, ‖(s - 1) * riemannZeta s‖ < 2 := by
    have hball : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (1 : ℂ) :=
      Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [riemannZeta_residue_one.eventually hball] with s hs
    rw [dist_eq_norm] at hs
    calc
      ‖(s - 1) * riemannZeta s‖
          ≤ ‖(s - 1) * riemannZeta s - 1‖ + ‖(1 : ℂ)‖ := by
              simpa using norm_add_le ((s - 1) * riemannZeta s - 1) 1
      _ < 2 := by simp only [norm_one]; linarith
  have hnear' : ∀ᶠ s : ℂ in 𝓝 1,
      s ≠ 1 → ‖(s - 1) * riemannZeta s‖ < 2 :=
    (eventually_nhdsWithin_iff).1 hnear
  rcases (eventually_nhds_iff.1 hnear') with ⟨U, hUsub, hUopen, h1U⟩
  rcases Metric.isOpen_iff.mp hUopen 1 h1U with ⟨ε, hεpos, hεU⟩
  let R : Set ℂ := {s | s.re ∈ Icc 1 2 ∧ s.im ∈ Icc (-3) 3}
  have hRcompact : IsCompact R := by
    change IsCompact (Complex.reProdIm (Icc (1 : ℝ) 2) (Icc (-3 : ℝ) 3))
    exact isCompact_Icc.reProdIm isCompact_Icc
  let K : Set ℂ := R ∩ {s | ε ≤ dist s 1}
  have hKclosed : IsClosed K := by
    exact hRcompact.isClosed.inter <|
      isClosed_Ici.preimage (by fun_prop : Continuous fun s : ℂ => dist s 1)
  have hKcompact : IsCompact K := by
    apply hRcompact.of_isClosed_subset hKclosed
    intro s hs
    exact hs.1
  have hKne : ∀ s ∈ K, s ≠ 1 := by
    intro s hs hseq
    have hbad : ε ≤ 0 := by simpa [hseq] using hs.2
    linarith
  have hcont : ContinuousOn riemannZeta K := by
    intro s hs
    exact (differentiableAt_riemannZeta (hKne s hs)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hKcompact hcont
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨max 2 (3 * C'), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x u hx hx1 hu hule
  have huabspos : 0 < |u| := abs_pos.mpr hu
  let s : ℂ := 1 + x + I * u
  have hsne : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [s] at this
    exact hu this
  have hsR : s ∈ R := by
    simp only [R, mem_ofPred_eq, mem_Icc]
    constructor
    · constructor
      · simp [s, hx.le]
      · simp [s]
        linarith
    · simpa [s, abs_le] using hule
  by_cases hsball : dist s 1 < ε
  · have hprod : ‖(s - 1) * riemannZeta s‖ < 2 :=
      hUsub s (hεU hsball) hsne
    have hu_le : |u| ≤ ‖s - 1‖ := by
      have him : (s - 1).im = u := by simp [s]
      rw [← him]
      exact abs_im_le_norm (s - 1)
    apply (le_div_iff₀ huabspos).2
    calc
      ‖riemannZeta s‖ * |u| = |u| * ‖riemannZeta s‖ := mul_comm _ _
      _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ :=
        mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
      _ = ‖(s - 1) * riemannZeta s‖ := (norm_mul _ _).symm
      _ ≤ 2 := hprod.le
      _ ≤ max 2 (3 * C') := le_max_left _ _
  · have hsK : s ∈ K := ⟨hsR, le_of_not_gt hsball⟩
    have hzC : ‖riemannZeta s‖ ≤ C' :=
      (hC s hsK).trans (le_max_left _ _)
    apply hzC.trans
    apply (le_div_iff₀ huabspos).2
    calc
      C' * |u| ≤ C' * 3 := mul_le_mul_of_nonneg_left hule hC'pos.le
      _ = 3 * C' := mul_comm _ _
      _ ≤ max 2 (3 * C') := le_max_right _ _

theorem zeta_pole_plus_log_bound :
    ∃ Z : ℝ, 0 < Z ∧ ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|) := by
  obtain ⟨z, hz, hsmall⟩ := zeta_pole_bound_small_height
  obtain ⟨A, hA, C, hC, hlarge⟩ := ZetaUpperBnd
  let Z : ℝ := max z C
  have hZpos : 0 < Z := hz.trans_le (le_max_left _ _)
  refine ⟨Z, hZpos, ?_⟩
  intro x u hx hx1 hu
  have huabspos : 0 < |u| := abs_pos.mpr hu
  have hlognonneg : 0 ≤ Real.log (|u| + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg u])
  by_cases hsmallHeight : |u| ≤ 3
  · calc
      ‖riemannZeta (1 + x + I * u)‖ ≤ z / |u| :=
        hsmall x u hx hx1 hu hsmallHeight
      _ ≤ Z / |u| := div_le_div_of_nonneg_right (le_max_left _ _) huabspos.le
      _ ≤ Z * (1 + Real.log (|u| + 2) + 1 / |u|) := by
        rw [div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_left (by linarith) hZpos.le
  · have hu3 : 3 < |u| := lt_of_not_ge hsmallHeight
    have hlogpos : 0 < Real.log |u| := Real.log_pos (by linarith)
    have hlower : 1 - A / Real.log |u| ≤ 1 + x := by
      have : 0 < A / Real.log |u| := div_pos hA.1 hlogpos
      linarith
    have hupper : 1 + x ≤ 2 := by linarith
    have hb := hlarge (1 + x) u hu3 ⟨hlower, hupper⟩
    have hb' : ‖riemannZeta (1 + x + I * u)‖ ≤ C * Real.log |u| := by
      simpa [ofReal_add, mul_comm, add_comm] using hb
    have hlogmono : Real.log |u| ≤ Real.log (|u| + 2) := by
      have hle : |u| ≤ |u| + 2 := by linarith
      exact Real.log_le_log huabspos hle
    calc
      ‖riemannZeta (1 + x + I * u)‖ ≤ C * Real.log |u| := hb'
      _ ≤ Z * Real.log |u| :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hlogpos.le
      _ ≤ Z * Real.log (|u| + 2) :=
        mul_le_mul_of_nonneg_left hlogmono hZpos.le
      _ ≤ Z * (1 + Real.log (|u| + 2) + 1 / |u|) := by
        apply mul_le_mul_of_nonneg_left _ hZpos.le
        have hinv : 0 < 1 / |u| := one_div_pos.mpr huabspos
        linarith

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.TruncatedPerronKernel

noncomputable section

open MeasureTheory

open scoped Interval

namespace AnalyticNumberTheory.LargeSieve

def truncatedPerronIntegrand (x t : ℝ) : ℝ :=
  if t = 0 then x else Real.sin (t * x) / t

theorem truncatedPerronIntegrand_eq_mul_sinc (x t : ℝ) :
    truncatedPerronIntegrand x t = x * Real.sinc (t * x) := by
  by_cases ht : t = 0
  · simp [truncatedPerronIntegrand, ht]
  by_cases hx : x = 0
  · simp [truncatedPerronIntegrand, ht, hx]
  · rw [truncatedPerronIntegrand, ite_eq_right ht, Real.sinc_of_ne_zero (mul_ne_zero ht hx)]
    field_simp

@[simp]
theorem truncatedPerronIntegrand_zero_left (t : ℝ) :
    truncatedPerronIntegrand 0 t = 0 := by
  rw [truncatedPerronIntegrand_eq_mul_sinc]
  simp

@[simp]
theorem truncatedPerronIntegrand_neg_left (x t : ℝ) :
    truncatedPerronIntegrand (-x) t = -truncatedPerronIntegrand x t := by
  simp only [truncatedPerronIntegrand_eq_mul_sinc]
  rw [mul_neg, Real.sinc_neg]
  ring

theorem continuous_truncatedPerronIntegrand_right (x : ℝ) :
    Continuous (truncatedPerronIntegrand x) := by
  change Continuous (fun t ↦ truncatedPerronIntegrand x t)
  simp_rw [truncatedPerronIntegrand_eq_mul_sinc]
  fun_prop

theorem abs_truncatedPerronIntegrand_le (x t : ℝ) :
    |truncatedPerronIntegrand x t| ≤ |x| := by
  rw [truncatedPerronIntegrand_eq_mul_sinc, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one (t * x)) (abs_nonneg x)

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DampedPerronMajorantIntegral

open Real Set MeasureTheory intervalIntegral

namespace AnalyticNumberTheory.LargeSieve

noncomputable def dampedPerronMajorantIntegrand (ε L t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-ε * t) * min 1 (L * t) / t

lemma dampedPerronMajorantIntegrand_measurable (ε L : ℝ) : Measurable (dampedPerronMajorantIntegrand ε L) := by
  unfold dampedPerronMajorantIntegrand
  apply Measurable.ite (by simpa only [Set.ofPred_eq_eq_singleton] using measurableSet_singleton (0 : ℝ))
  · fun_prop
  · fun_prop

lemma dampedPerronMajorantIntegrand_nonneg {ε L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) :
    0 ≤ dampedPerronMajorantIntegrand ε L t := by
  by_cases h0 : t = 0
  · simp [dampedPerronMajorantIntegrand, h0]
  · rw [dampedPerronMajorantIntegrand, ite_eq_right h0]
    positivity

lemma dampedPerronMajorantIntegrand_le_head {ε L t : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (ht : t ∈ Ioc (0 : ℝ) 1) : dampedPerronMajorantIntegrand ε L t ≤ L := by
  rw [dampedPerronMajorantIntegrand, ite_eq_right ht.1.ne']
  have he : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1.le])
  have hm0 : 0 ≤ min 1 (L * t) := le_min zero_le_one (mul_nonneg hL ht.1.le)
  have hm : min 1 (L * t) ≤ L * t := min_le_right _ _
  rw [div_le_iff₀ ht.1]
  nlinarith [Real.exp_pos (-ε * t)]

lemma dampedPerronMajorantIntegrand_le_inv {ε L t : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (ht : 1 ≤ t) : dampedPerronMajorantIntegrand ε L t ≤ t⁻¹ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [dampedPerronMajorantIntegrand, ite_eq_right ht0.ne']
  have he : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hm0 : 0 ≤ min 1 (L * t) := le_min zero_le_one (mul_nonneg hL ht0.le)
  have hm : min 1 (L * t) ≤ 1 := min_le_left _ _
  rw [div_eq_mul_inv]
  have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hp : Real.exp (-ε * t) * min 1 (L * t) ≤ 1 := by
    nlinarith [Real.exp_pos (-ε * t)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hi

lemma dampedPerronMajorantIntegrand_le_tail {ε L t : ℝ} (hε : 0 < ε) (_hL : 0 ≤ L)
    (ht : ε⁻¹ ≤ t) : dampedPerronMajorantIntegrand ε L t ≤ ε * Real.exp (-ε * t) := by
  have ht0 : 0 < t := (inv_pos.mpr hε).trans_le ht
  have hi : t⁻¹ ≤ ε := by
    rw [inv_le_comm₀ ht0 hε]
    simpa [one_div] using ht
  calc
    dampedPerronMajorantIntegrand ε L t ≤ t⁻¹ * Real.exp (-ε * t) := by
      rw [dampedPerronMajorantIntegrand, ite_eq_right ht0.ne', div_eq_mul_inv]
      have hm : min 1 (L * t) ≤ 1 := min_le_left _ _
      have he0 : 0 ≤ Real.exp (-ε * t) := (Real.exp_pos _).le
      have hi0 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
      nlinarith [mul_le_mul_of_nonneg_left hm he0]
    _ ≤ ε * Real.exp (-ε * t) := by
      gcongr

lemma dampedPerronMajorant_integrableOn_head {ε L : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    IntegrableOn (dampedPerronMajorantIntegrand ε L) (Ioc (0 : ℝ) 1) := by
  apply (integrableOn_const (μ := volume) (C := L)
    ((measure_Ioc_lt_top (μ := volume) : volume (Ioc (0 : ℝ) 1) < ⊤).ne)).mono'
  · exact (dampedPerronMajorantIntegrand_measurable ε L).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (dampedPerronMajorantIntegrand_nonneg hL ht.1.le)]
    exact dampedPerronMajorantIntegrand_le_head hL hε ht

lemma dampedPerronMajorant_integrableOn_tail {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    IntegrableOn (dampedPerronMajorantIntegrand ε L) (Ioi (1 : ℝ)) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 1).mono'
  · exact (dampedPerronMajorantIntegrand_measurable ε L).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (dampedPerronMajorantIntegrand_nonneg hL (zero_lt_one.trans ht).le)]
    rw [dampedPerronMajorantIntegrand, ite_eq_right (zero_lt_one.trans ht).ne', div_eq_mul_inv]
    have hm : min 1 (L * t) ≤ 1 := min_le_left _ _
    have hi : t⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans ht)).mpr ht.le
    have he0 : 0 ≤ Real.exp (-ε * t) := (Real.exp_pos _).le
    have hm0 : 0 ≤ min 1 (L * t) :=
      le_min zero_le_one (mul_nonneg hL (zero_lt_one.trans ht).le)
    nlinarith [mul_le_mul_of_nonneg_left hm he0,
      mul_le_mul_of_nonneg_left hi (mul_nonneg he0 hm0)]

theorem dampedPerronMajorant_integrableOn_Ioi {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    IntegrableOn (dampedPerronMajorantIntegrand ε L) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (dampedPerronMajorant_integrableOn_head hL hε.le).union (dampedPerronMajorant_integrableOn_tail hε hL)

theorem dampedPerronMajorant_integral_head_le {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    (∫ t in Ioc (0 : ℝ) 1, dampedPerronMajorantIntegrand ε L t) ≤ L := by
  calc
    (∫ t in Ioc (0 : ℝ) 1, dampedPerronMajorantIntegrand ε L t) ≤ ∫ _t in Ioc (0 : ℝ) 1, L := by
      apply MeasureTheory.integral_mono_ae
      · exact dampedPerronMajorant_integrableOn_head hL hε.le
      · exact integrableOn_const (μ := volume)
          ((measure_Ioc_lt_top (μ := volume) : volume (Ioc (0 : ℝ) 1) < ⊤).ne)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact dampedPerronMajorantIntegrand_le_head hL hε.le ht
    _ = L := by norm_num

theorem dampedPerronMajorant_integral_middle_le {ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) :
    (∫ t in Ioc (1 : ℝ) ε⁻¹, dampedPerronMajorantIntegrand ε L t) ≤ Real.log (ε⁻¹) := by
  have hb : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  calc
    (∫ t in Ioc (1 : ℝ) ε⁻¹, dampedPerronMajorantIntegrand ε L t) ≤ ∫ t in Ioc (1 : ℝ) ε⁻¹, t⁻¹ := by
      apply MeasureTheory.integral_mono_ae
      · exact (dampedPerronMajorant_integrableOn_Ioi hε hL).mono (fun t ht => zero_lt_one.trans ht.1) le_rfl
      · exact ((continuousOn_inv₀.mono (by
          intro t ht
          simp only [mem_compl_iff, mem_singleton_iff]
          linarith [ht.1])).integrableOn_Icc (μ := volume)).mono Ioc_subset_Icc_self le_rfl
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact dampedPerronMajorantIntegrand_le_inv hε.le hL ht.1.le
    _ = Real.log (ε⁻¹) := by
      rw [← intervalIntegral.integral_of_le hb, integral_inv_of_pos zero_lt_one (inv_pos.mpr hε)]
      simp

theorem dampedPerronMajorant_integral_tail_le_one {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    (∫ t in Ioi ε⁻¹, dampedPerronMajorantIntegrand ε L t) ≤ 1 := by
  calc
    (∫ t in Ioi ε⁻¹, dampedPerronMajorantIntegrand ε L t) ≤
        ∫ t in Ioi ε⁻¹, ε * Real.exp (-ε * t) := by
      apply MeasureTheory.integral_mono_ae
      · exact (dampedPerronMajorant_integrableOn_Ioi hε hL).mono (Ioi_subset_Ioi (inv_pos.mpr hε).le) le_rfl
      · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) ε⁻¹).const_mul ε
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact dampedPerronMajorantIntegrand_le_tail hε hL ht.le
    _ = Real.exp (-1) := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hε)]
      rw [show -ε * ε⁻¹ = -1 by field_simp]
      field_simp
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

theorem dampedPerronMajorant_integral_Ioi_le {ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) :
    (∫ t in Ioi (0 : ℝ), dampedPerronMajorantIntegrand ε L t) ≤ L + Real.log (1 / ε) + 1 := by
  have hb : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hi := dampedPerronMajorant_integrableOn_Ioi hε hL
  have hi₁ := hi.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
  have hi₂ := hi.mono_set (Ioi_subset_Ioi (inv_pos.mpr hε).le)

  have hsplit :
      (∫ t in Ioi (0 : ℝ), dampedPerronMajorantIntegrand ε L t) =
        (∫ t in Ioc (0 : ℝ) 1, dampedPerronMajorantIntegrand ε L t) +
          (∫ t in Ioc (1 : ℝ) ε⁻¹, dampedPerronMajorantIntegrand ε L t) +
            (∫ t in Ioi ε⁻¹, dampedPerronMajorantIntegrand ε L t) := by
    rw [← integral_interval_add_Ioi hi hi₁, ← integral_interval_add_Ioi hi₁ hi₂,
      integral_of_le zero_le_one, integral_of_le hb, add_assoc]
  rw [hsplit, one_div]
  exact add_le_add (add_le_add (dampedPerronMajorant_integral_head_le hε hL)
    (dampedPerronMajorant_integral_middle_le hε hε1 hL))
    (dampedPerronMajorant_integral_tail_le_one hε hL)

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLPrimitiveRootNumberNorm

open Complex Finset ZMod

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

private lemma wu13_primitive_gaussSum_mul_inv_eq_card
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar = χ (-1) * N := by
  have hDFT := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) 1
  rw [ZMod.dft_apply] at hDFT
  simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum] at hDFT
  have hsum :
      (∑ j : ZMod N, stdAddChar (-j) * (χ⁻¹ (-j) * gaussSum χ stdAddChar)) =
        gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar := by
    calc
      _ = ∑ j : ZMod N, χ⁻¹ j * stdAddChar j * gaussSum χ stdAddChar := by
        refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun j ↦ ?_
        simp only [Equiv.neg_apply]
        ring
      _ = (∑ j : ZMod N, χ⁻¹ j * stdAddChar j) * gaussSum χ stdAddChar := by
        rw [Finset.sum_mul]
      _ = gaussSum χ⁻¹ stdAddChar * gaussSum χ stdAddChar := rfl
      _ = _ := mul_comm _ _
  have hDFT' :
      (∑ j : ZMod N, stdAddChar (-j) * (χ⁻¹ (-j) * gaussSum χ stdAddChar)) =
        (N : ℂ) * χ (-1) := by
    simpa [smul_eq_mul] using hDFT
  rw [hsum] at hDFT'
  simpa [mul_comm] using hDFT'

private lemma wu13_primitive_norm_gaussSum_sq
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ ^ 2 = N := by
  let g := gaussSum χ stdAddChar
  have hstar : star g = χ (-1) * gaussSum χ⁻¹ stdAddChar := by
    rw [show star g = gaussSum χ⁻¹ stdAddChar⁻¹ by
      exact star_gaussSum_eq χ stdAddChar]
    rw [AddChar.inv_mulShift]
    simpa using
      (gaussSum_mulShift_eq χ⁻¹ stdAddChar (-1 : (ZMod N)ˣ))
  have hprod := wu13_primitive_gaussSum_mul_inv_eq_card hχ
  have hnormSq : Complex.normSq g = N := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    change star g * g = (N : ℂ)
    rw [hstar]
    calc
      χ (-1) * gaussSum χ⁻¹ stdAddChar * g =
          χ (-1) * (g * gaussSum χ⁻¹ stdAddChar) := by ring
      _ = χ (-1) * (χ (-1) * N) := by rw [hprod]
      _ = (χ (-1) * χ (-1)) * N := by ring
      _ = N := by rw [← map_mul]; norm_num
  rw [Complex.sq_norm, hnormSq]

theorem IsPrimitive.norm_rootNumber {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖χ.rootNumber‖ = 1 := by
  rcases eq_or_ne N 1 with rfl | _hN
  · rw [rootNumber_modOne, norm_one]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hgauss_sq : ‖gaussSum χ stdAddChar‖ ^ 2 = (N : ℝ) :=
    wu13_primitive_norm_gaussSum_sq hχ
  have hgauss : ‖gaussSum χ stdAddChar‖ = Real.sqrt N := by
    nlinarith [Real.sq_sqrt (le_of_lt hNpos), norm_nonneg (gaussSum χ stdAddChar),
      Real.sqrt_nonneg (N : ℝ)]
  have hcpow : (N : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt N : ℂ) := by
    calc
      (N : ℂ) ^ (1 / 2 : ℂ) = (N : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by norm_num
      _ = (((N : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
        (Complex.ofReal_cpow (le_of_lt hNpos) (1 / 2 : ℝ)).symm
      _ = (Real.sqrt N : ℂ) := by rw [Real.sqrt_eq_rpow]
  rw [rootNumber, norm_div, norm_div, norm_pow, Complex.norm_I, one_pow, hcpow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hgauss]
  field_simp [Real.sqrt_ne_zero'.mpr hNpos]

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4TwoCharacterConvolution

open Complex Finset

open ArithmeticFunction hiding log

open scoped BigOperators ComplexOrder

namespace DirichletCharacter

variable {q : ℕ}

noncomputable def twoCharacterConvolution
    (χ ψ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  χ.zetaMul * toArithmeticFunction (ψ ·) * toArithmeticFunction ((χ * ψ) ·)

theorem isMultiplicative_twoCharacterConvolution
    (χ ψ : DirichletCharacter ℂ q) :
    (twoCharacterConvolution χ ψ).IsMultiplicative :=
  (χ.isMultiplicative_zetaMul.mul (isMultiplicative_toArithmeticFunction ψ)).mul
    (isMultiplicative_toArithmeticFunction (χ * ψ))

theorem twoCharacterConvolution_one (χ ψ : DirichletCharacter ℂ q) :
    twoCharacterConvolution χ ψ 1 = 1 :=
  (isMultiplicative_twoCharacterConvolution χ ψ).map_one

theorem twoCharacterConvolution_comm (χ ψ : DirichletCharacter ℂ q) :
    twoCharacterConvolution χ ψ = twoCharacterConvolution ψ χ := by
  unfold twoCharacterConvolution zetaMul
  rw [mul_comm ψ χ]
  ac_rfl

theorem character_mul_product_apply
    (χ ψ : DirichletCharacter ℂ q) (n : ℕ) :
    (toArithmeticFunction (ψ ·) * toArithmeticFunction ((χ * ψ) ·)) n =
      ψ n * χ.zetaMul n := by
  rw [zetaMul, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hxprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
  obtain ⟨hx1, hx2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  simp only [toArithmeticFunction, coe_mk, hx1, hx2, ↓reduceIte,
    natCoe_apply, zeta_apply_ne hx1, Nat.cast_one, one_mul, MulChar.mul_apply]
  rw [← hxprod, Nat.cast_mul, map_mul]
  ring

private lemma wu8_twist_zetaMul_prime_pow_nonneg
    {χ ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    {p : ℕ} (hψp : 0 ≤ ψ p) (k : ℕ) :
    0 ≤ ψ (p ^ k : ℕ) * χ.zetaMul (p ^ k) := by
  rw [Nat.cast_pow, map_pow]
  exact mul_nonneg (pow_nonneg hψp _) (zetaMul_nonneg hχ _)

private lemma wu8_twist_zetaMul_prime_pow_nonneg_of_neg_one
    {χ ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hχp : χ p = -1) (hψp : ψ p = -1)
    (k : ℕ) :
    0 ≤ ψ (p ^ k : ℕ) * χ.zetaMul (p ^ k) := by
  rw [Nat.cast_pow, map_pow, hψp]
  by_cases hk : ∃ r : ℕ, k = r + r
  · rw [Even.neg_one_pow hk, one_mul]
    exact zetaMul_nonneg hχ _
  · have hk' := (Nat.not_even_iff_odd.mp hk).add_odd odd_one
    have hz : χ.zetaMul (p ^ k) = 0 := by
      calc
        _ = ∑ i ∈ (p ^ k).divisors, toArithmeticFunction (χ ·) i :=
          ArithmeticFunction.coe_zeta_mul_apply (f := toArithmeticFunction (χ ·)) (x := p ^ k)
        _ = 0 := by
          simp only [toArithmeticFunction, coe_mk,
        Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq,
        false_and, ↓reduceIte, Nat.cast_pow, map_pow, hχp, neg_one_geom_sum,
        ite_eq_left hk']
    rw [hz, mul_zero]

private lemma wu8_twoCharacterConvolution_prime_pow_nonneg_of_twist
    {χ ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime)
    (htwist : ∀ k, 0 ≤ ψ (p ^ k : ℕ) * χ.zetaMul (p ^ k)) (k : ℕ) :
    0 ≤ twoCharacterConvolution χ ψ (p ^ k) := by
  rw [twoCharacterConvolution, mul_assoc, ArithmeticFunction.mul_apply]
  apply Finset.sum_nonneg
  intro x hx
  rw [character_mul_product_apply]
  apply mul_nonneg (zetaMul_nonneg hχ _)
  have hxdvd : x.2 ∣ p ^ k :=
    Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hxdvd
  rw [hj]
  exact htwist j

theorem twoCharacterConvolution_prime_pow_nonneg
    {χ ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ twoCharacterConvolution χ ψ (p ^ k) := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with hχp | hχp | hχp
  · rw [twoCharacterConvolution_comm]
    exact wu8_twoCharacterConvolution_prime_pow_nonneg_of_twist hψ hp
      (wu8_twist_zetaMul_prime_pow_nonneg hψ (by simp [hχp])) k
  · rw [twoCharacterConvolution_comm]
    exact wu8_twoCharacterConvolution_prime_pow_nonneg_of_twist hψ hp
      (wu8_twist_zetaMul_prime_pow_nonneg hψ (by simp [hχp])) k
  · apply wu8_twoCharacterConvolution_prime_pow_nonneg_of_twist hχ hp
    intro j
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ p with hψp | hψp | hψp
    · exact wu8_twist_zetaMul_prime_pow_nonneg hχ (by simp [hψp]) j
    · exact wu8_twist_zetaMul_prime_pow_nonneg hχ (by simp [hψp]) j
    · exact wu8_twist_zetaMul_prime_pow_nonneg_of_neg_one hχ hp hχp hψp j

theorem twoCharacterConvolution_nonneg
    {χ ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    (n : ℕ) :
    0 ≤ twoCharacterConvolution χ ψ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [ArithmeticFunction.map_zero, le_refl]
  · simpa only [(isMultiplicative_twoCharacterConvolution χ ψ).multiplicative_factorization
        _ hn] using!
      Finset.prod_nonneg fun p hp =>
        twoCharacterConvolution_prime_pow_nonneg hχ hψ
          (Nat.prime_of_mem_primeFactors hp) _

theorem twoCharacterConvolution_re_nonneg
    {χ ψ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    (n : ℕ) :
    0 ≤ (twoCharacterConvolution χ ψ n).re := by
  have h := twoCharacterConvolution_nonneg hχ hψ n
  rw [RCLike.le_iff_re_im] at h
  exact h.1

lemma characterArithmeticFunction_LSeriesSummable
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (toArithmeticFunction (χ ·)) s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
  intro n hn
  simpa only [toArithmeticFunction, coe_mk, hn, ↓reduceIte] using norm_le_one χ n

theorem LSeriesSummable_twoCharacterConvolution
    (χ ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twoCharacterConvolution χ ψ) s :=
  ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hs)
      (characterArithmeticFunction_LSeriesSummable ψ hs))
    (characterArithmeticFunction_LSeriesSummable (χ * ψ) hs)

private lemma wu8_characterArithmeticFunction_LSeries
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    LSeries (toArithmeticFunction (χ ·)) s = LSeries (fun n : ℕ => χ n) s :=
  LSeries_congr (fun hn => (χ.apply_eq_toArithmeticFunction_apply hn).symm) s

theorem LSeries_twoCharacterConvolution
    (χ ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twoCharacterConvolution χ ψ) s =
      riemannZeta s * LSeries (fun n : ℕ => χ n) s *
        LSeries (fun n : ℕ => ψ n) s * LSeries (fun n : ℕ => (χ * ψ) n) s := by
  have hχ := characterArithmeticFunction_LSeriesSummable χ hs
  have hψ := characterArithmeticFunction_LSeriesSummable ψ hs
  have hχψ := characterArithmeticFunction_LSeriesSummable (χ * ψ) hs
  have hζχ := χ.LSeriesSummable_zetaMul hs
  have hζ : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s :=
    LSeriesSummable_zeta_iff.mpr hs
  have hζvalue : LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s =
      riemannZeta s := LSeries_zeta_eq_riemannZeta hs
  have hζχvalue : LSeries χ.zetaMul s =
      riemannZeta s * LSeries (fun n : ℕ => χ n) s :=
    (ArithmeticFunction.LSeries_mul' hζ hχ).trans
      (congrArg₂ (· * ·) hζvalue (wu8_characterArithmeticFunction_LSeries χ s))
  have hpair : LSeries (χ.zetaMul * toArithmeticFunction (ψ ·) : ArithmeticFunction ℂ) s =
      riemannZeta s * LSeries (fun n : ℕ => χ n) s *
        LSeries (fun n : ℕ => ψ n) s :=
    (ArithmeticFunction.LSeries_mul' hζχ hψ).trans
      (congrArg₂ (· * ·) hζχvalue (wu8_characterArithmeticFunction_LSeries ψ s))
  exact (ArithmeticFunction.LSeries_mul'
    (ArithmeticFunction.LSeriesSummable_mul hζχ hψ) hχψ).trans
      (congrArg₂ (· * ·) hpair (wu8_characterArithmeticFunction_LSeries (χ * ψ) s))

theorem LSeries_twoCharacterConvolution_eq_LFunction_product
    [NeZero q] (χ ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twoCharacterConvolution χ ψ) s =
      riemannZeta s * χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s := by
  rw [LSeries_twoCharacterConvolution χ ψ hs, χ.LFunction_eq_LSeries hs,
    ψ.LFunction_eq_LSeries hs, (χ * ψ).LFunction_eq_LSeries hs]

end DirichletCharacter

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FiniteWeights

namespace Wu2008DoubleSieve

open Finset

def orderedTriples (s : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (s ×ˢ (s ×ˢ s)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

def firstTwoTriples (s : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedTriples s).filter
    (fun t => ∀ q ∈ s, q < t.2.1 → q = t.1)

theorem mem_firstTwoTriples {s : Finset ℕ} {a b c : ℕ} :
    (a, b, c) ∈ firstTwoTriples s ↔
      a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a < b ∧ b < c ∧
        ∀ q ∈ s, q < b → q = a := by
  simp only [firstTwoTriples, orderedTriples, mem_filter, mem_product]
  tauto

theorem card_le_two_add_firstTwoTriples (s : Finset ℕ) :
    s.card ≤ 2 + (firstTwoTriples s).card := by
  classical
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    have ha : a ∈ s := s.min'_mem hs
    have ha_le : ∀ q ∈ s, a ≤ q := fun q hq => s.min'_le q hq
    by_cases ht : (s.erase a).Nonempty
    · let b := (s.erase a).min' ht
      have hb : b ∈ s.erase a := (s.erase a).min'_mem ht
      have hb_le : ∀ q ∈ s.erase a, b ≤ q :=
        fun q hq => (s.erase a).min'_le q hq
      have hab : a < b := lt_of_le_of_ne (ha_le b (mem_erase.mp hb).2)
        (Ne.symm (mem_erase.mp hb).1)
      have hcard :
          ((s.erase a).erase b).card ≤ (firstTwoTriples s).card := by
        apply Finset.card_le_card_of_injOn (fun c => (a, b, c))
        · intro c hc
          have hc' := mem_erase.mp hc
          refine mem_firstTwoTriples.mpr
            ⟨ha, (mem_erase.mp hb).2, (mem_erase.mp hc'.2).2, hab, ?_, ?_⟩
          · exact lt_of_le_of_ne (hb_le c hc'.2) (Ne.symm hc'.1)
          · intro q hq hqb
            by_contra hqa
            exact (not_lt_of_ge (hb_le q (mem_erase.mpr ⟨hqa, hq⟩))) hqb
        · intro c _ d _ h
          exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
      have hca := Finset.card_erase_add_one ha
      have hcb := Finset.card_erase_add_one hb
      omega
    · have he : s.erase a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have hca := Finset.card_erase_add_one ha
      rw [he, card_empty] at hca
      omega
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

theorem three_prime_weight (s : Finset ℕ) :
    (if s = ∅ then (2 : ℤ) else 0) ≤
      2 - (s.card : ℤ) + ((firstTwoTriples s).card : ℤ) := by
  classical
  by_cases hs : s = ∅
  · simp [hs, firstTwoTriples, orderedTriples]
  · have h := card_le_two_add_firstTwoTriples s
    have h' : (s.card : ℤ) ≤ 2 + ((firstTwoTriples s).card : ℤ) := by
      exact_mod_cast h
    simp only [ite_eq_right hs]
    omega

def divisorsIn (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter (fun q => q ∣ n)

def siftedIndices {ι : Type*} (A : Finset ι) (v : ι → ℕ) (P : Finset ℕ) :
    Finset ι :=
  A.filter (fun i => divisorsIn P (v i) = ∅)

def tripleSurvives (P : Finset ℕ) (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ∣ n ∧ t.2.1 ∣ n ∧ t.2.2 ∣ n ∧
    ∀ q ∈ P, q < t.2.1 → q ≠ t.1 → ¬q ∣ n

instance (P : Finset ℕ) (n : ℕ) (t : ℕ × ℕ × ℕ) :
    Decidable (tripleSurvives P n t) := by
  unfold tripleSurvives
  infer_instance

theorem firstTwoTriples_divisorsIn (P : Finset ℕ) (n : ℕ) :
    firstTwoTriples (divisorsIn P n) =
      (orderedTriples P).filter (tripleSurvives P n) := by
  ext ⟨a, b, c⟩
  simp only [mem_firstTwoTriples, divisorsIn, mem_filter,
    orderedTriples, mem_product, tripleSurvives]
  constructor
  · rintro ⟨⟨ha, han⟩, ⟨hb, hbn⟩, ⟨hc, hcn⟩, hab, hbc, hmin⟩
    refine ⟨⟨⟨ha, hb, hc⟩, hab, hbc⟩, han, hbn, hcn, ?_⟩
    intro q hq hqb hqa hqn
    exact hqa (hmin q ⟨hq, hqn⟩ hqb)
  · rintro ⟨⟨⟨ha, hb, hc⟩, hab, hbc⟩, han, hbn, hcn, hmin⟩
    refine ⟨⟨ha, han⟩, ⟨hb, hbn⟩, ⟨hc, hcn⟩, hab, hbc, ?_⟩
    intro q hq hqb
    by_contra hqa
    exact hmin q hq.1 hqb hqa hq.2

def singleMass {ι : Type*} (A : Finset ι) (v : ι → ℕ) (P : Finset ℕ) : ℤ :=
  ∑ q ∈ P, ((A.filter (fun i => q ∣ v i)).card : ℤ)

def tripleMass {ι : Type*} (A : Finset ι) (v : ι → ℕ) (P : Finset ℕ) : ℤ :=
  ∑ t ∈ orderedTriples P, ((A.filter (fun i => tripleSurvives P (v i) t)).card : ℤ)

theorem singleMass_eq_sum {ι : Type*} (A : Finset ι) (v : ι → ℕ)
    (P : Finset ℕ) :
    singleMass A v P = ∑ i ∈ A, ((divisorsIn P (v i)).card : ℤ) := by
  simp only [singleMass, divisorsIn, ← Finset.sum_boole]
  exact Finset.sum_comm

theorem tripleMass_eq_sum {ι : Type*} (A : Finset ι) (v : ι → ℕ)
    (P : Finset ℕ) :
    tripleMass A v P = ∑ i ∈ A, ((firstTwoTriples (divisorsIn P (v i))).card : ℤ) := by
  simp only [tripleMass, firstTwoTriples_divisorsIn, ← Finset.sum_boole]
  exact Finset.sum_comm

theorem finite_three_prime_upper_weight {ι : Type*} (A : Finset ι) (v : ι → ℕ)
    (P : Finset ℕ) :
    2 * ((siftedIndices A v P).card : ℤ) ≤
      2 * (A.card : ℤ) - singleMass A v P + tripleMass A v P := by
  classical
  have h := Finset.sum_le_sum (fun i (_ : i ∈ A) =>
    three_prime_weight (divisorsIn P (v i)))
  have hleft :
      (∑ i ∈ A, if divisorsIn P (v i) = ∅ then (2 : ℤ) else 0) =
        2 * ((siftedIndices A v P).card : ℤ) := by
    simp only [siftedIndices, ← Finset.sum_boole, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num
  rw [hleft, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← singleMass_eq_sum, ← tripleMass_eq_sum] at h
  simpa [mul_comm] using h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GoldbachWeights

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def Sifted (M n : ℕ) (z : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → q.Coprime M → (q : ℝ) < z → ¬q ∣ n

noncomputable def primeWindow (M : ℕ) (z w : ℝ) : Finset ℕ :=
  (range ⌈w⌉₊).filter (fun q => q.Prime ∧ q.Coprime M ∧ z ≤ (q : ℝ))

theorem mem_primeWindow {M q : ℕ} {z w : ℝ} :
    q ∈ primeWindow M z w ↔
      q.Prime ∧ q.Coprime M ∧ z ≤ (q : ℝ) ∧ (q : ℝ) < w := by
  simp only [primeWindow, mem_filter, mem_range, Nat.lt_ceil]
  tauto

theorem sifted_split {M n : ℕ} {z w : ℝ} (hzw : z ≤ w) :
    Sifted M n w ↔
      Sifted M n z ∧ divisorsIn (primeWindow M z w) n = ∅ := by
  constructor
  · intro h
    refine ⟨fun q hq hqM hqz => h q hq hqM (hqz.trans_le hzw), ?_⟩
    ext q
    simp only [divisorsIn, mem_filter, notMem_empty, iff_false]
    rintro ⟨hq, hqn⟩
    rcases mem_primeWindow.mp hq with ⟨hp, hM, _, hw⟩
    exact h q hp hM hw hqn
  · rintro ⟨hz, he⟩ q hq hqM hqw hqn
    by_cases hqz : (q : ℝ) < z
    · exact hz q hq hqM hqz hqn
    · have hmem : q ∈ divisorsIn (primeWindow M z w) n :=
        mem_filter.mpr ⟨mem_primeWindow.mpr ⟨hq, hqM, le_of_not_gt hqz, hqw⟩, hqn⟩
      rw [he] at hmem
      exact notMem_empty q hmem

noncomputable def sieveCarrier (N d M : ℕ) (z : ℝ) : Finset ℕ :=
  (range (N + 1)).filter (fun p =>
    p.Prime ∧ d ∣ N - p ∧ Sifted M ((N - p) / d) z)

noncomputable def sieveCount (N d M : ℕ) (z : ℝ) : ℤ :=
  (sieveCarrier N d M z).card

theorem siftedIndices_sieveCarrier (N d M : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    siftedIndices (sieveCarrier N d M z) (fun p => (N - p) / d)
      (primeWindow M z w) = sieveCarrier N d M w := by
  ext p
  simp only [siftedIndices, sieveCarrier, mem_filter, sifted_split hzw]
  tauto

theorem dvd_quotient_iff {q d n : ℕ} (hd : d ∣ n) (hqd : q.Coprime d) :
    q ∣ n / d ↔ q ∣ n := by
  calc
    q ∣ n / d ↔ q ∣ d * (n / d) := hqd.dvd_mul_left.symm
    _ ↔ q ∣ n := by rw [Nat.mul_div_cancel' hd]

theorem sifted_quotient_iff {M n d : ℕ} {z : ℝ} (hd : d ∣ n)
    (hcop : ∀ q : ℕ, q.Prime → q.Coprime M → (q : ℝ) < z → q.Coprime d) :
    Sifted M (n / d) z ↔ Sifted M n z := by
  constructor <;> intro h q hq hqM hqz
  · exact fun hqn => h q hq hqM hqz ((dvd_quotient_iff hd (hcop q hq hqM hqz)).mpr hqn)
  · exact fun hqn => h q hq hqM hqz ((dvd_quotient_iff hd (hcop q hq hqM hqz)).mp hqn)

theorem singleCarrier_eq (N d M : ℕ) {q : ℕ} {z : ℝ}
    (hq : q.Prime) (hzq : z ≤ (q : ℝ)) :
    (sieveCarrier N d M z).filter (fun p => q ∣ (N - p) / d) =
      sieveCarrier N (d * q) M z := by
  have hcop : ∀ r : ℕ, r.Prime → r.Coprime M → (r : ℝ) < z → r.Coprime q := by
    intro r hr _ hrz
    apply (Nat.coprime_primes hr hq).mpr
    intro he
    subst r
    exact (not_lt_of_ge hzq) hrz
  ext p
  simp only [sieveCarrier, mem_filter]
  constructor
  · rintro ⟨⟨hp, hprime, hd, hs⟩, hqd⟩
    refine ⟨hp, hprime, (Nat.dvd_div_iff_mul_dvd hd).mp hqd, ?_⟩
    rw [← Nat.div_div_eq_div_mul]
    exact (sifted_quotient_iff hqd hcop).mpr hs
  · rintro ⟨hp, hprime, hdq, hs⟩
    have hd : d ∣ N - p := dvd_trans (dvd_mul_right d q) hdq
    have hqd := (Nat.dvd_div_iff_mul_dvd hd).mpr hdq
    refine ⟨⟨hp, hprime, hd, ?_⟩, hqd⟩
    rw [← Nat.div_div_eq_div_mul] at hs
    exact (sifted_quotient_iff hqd hcop).mp hs

theorem singleMass_sieveCarrier (N d M : ℕ) (z w : ℝ) :
    singleMass (sieveCarrier N d M z) (fun p => (N - p) / d) (primeWindow M z w) =
      ∑ q ∈ primeWindow M z w, sieveCount N (d * q) M z := by
  unfold singleMass sieveCount
  apply sum_congr rfl
  intro q hq
  rcases mem_primeWindow.mp hq with ⟨hqprime, _, hzq, _⟩
  rw [singleCarrier_eq N d M hqprime hzq]

theorem triple_dvd_iff {a b c n : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a < b) (hbc : b < c) :
    a * b * c ∣ n ↔ a ∣ n ∧ b ∣ n ∧ c ∣ n := by
  have habcop := (Nat.coprime_primes ha hb).mpr (ne_of_lt hab)
  have haccop := (Nat.coprime_primes ha hc).mpr (ne_of_lt (hab.trans hbc))
  have hbccop := (Nat.coprime_primes hb hc).mpr (ne_of_lt hbc)
  have habccop : (a * b).Coprime c :=
    Nat.coprime_mul_iff_left.mpr ⟨haccop, hbccop⟩
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right a b) c) h,
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left b a) c) h,
      dvd_trans (dvd_mul_left c (a * b)) h⟩
  · rintro ⟨han, hbn, hcn⟩
    exact habccop.mul_dvd_of_dvd_of_dvd
      (habcop.mul_dvd_of_dvd_of_dvd han hbn) hcn

theorem sifted_remove_first_iff {M n a b : ℕ} {z w : ℝ}
    (ha : a.Prime) (hza : z ≤ (a : ℝ)) (hab : a < b) (hbw : (b : ℝ) < w) :
    Sifted (M * a) n (b : ℝ) ↔
      Sifted M n z ∧
        ∀ q ∈ primeWindow M z w, q < b → q ≠ a → ¬q ∣ n := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  constructor
  · intro h
    constructor
    · intro q hq hqM hqz
      have hqa : q ≠ a := by
        intro he
        subst q
        exact (not_lt_of_ge hza) hqz
      exact h q hq (Nat.coprime_mul_iff_right.mpr
        ⟨hqM, (Nat.coprime_primes hq ha).mpr hqa⟩)
        (hqz.trans (hza.trans_lt hab'))
    · intro q hq hqb hqa
      rcases mem_primeWindow.mp hq with ⟨hp, hM, _, _⟩
      exact h q hp (Nat.coprime_mul_iff_right.mpr
        ⟨hM, (Nat.coprime_primes hp ha).mpr hqa⟩) (by exact_mod_cast hqb)
  · rintro ⟨hz, hm⟩ q hq hqMa hqb
    rcases Nat.coprime_mul_iff_right.mp hqMa with ⟨hqM, hqa⟩
    by_cases hqz : (q : ℝ) < z
    · exact hz q hq hqM hqz
    · exact hm q (mem_primeWindow.mpr
        ⟨hq, hqM, le_of_not_gt hqz, hqb.trans hbw⟩)
        (by exact_mod_cast hqb) ((Nat.coprime_primes hq ha).mp hqa)

theorem sifted_triple_quotient_iff {M n a b c : ℕ}
    (hb : b.Prime) (hc : c.Prime) (hbc : b < c)
    (hd : a * b * c ∣ n) :
    Sifted (M * a) (n / (a * b * c)) (b : ℝ) ↔
      Sifted (M * a) n (b : ℝ) := by
  apply sifted_quotient_iff hd
  intro q hq hqMa hqb
  have hqb' : q < b := by exact_mod_cast hqb
  have hqa := (Nat.coprime_mul_iff_right.mp hqMa).2
  have hqbcop := (Nat.coprime_primes hq hb).mpr (ne_of_lt hqb')
  have hqccop := (Nat.coprime_primes hq hc).mpr (ne_of_lt (hqb'.trans hbc))
  exact Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨hqa, hqbcop⟩, hqccop⟩

theorem tripleCarrier_eq (N d M : ℕ) {z w : ℝ} {a b c : ℕ}
    (ht : (a, b, c) ∈ orderedTriples (primeWindow M z w)) :
    (sieveCarrier N d M z).filter
        (fun p => tripleSurvives (primeWindow M z w) ((N - p) / d) (a, b, c)) =
      sieveCarrier N (d * (a * b * c)) (M * a) (b : ℝ) := by
  rcases mem_filter.mp ht with ⟨ht, hab, hbc⟩
  rcases mem_product.mp ht with ⟨ha, hbc'⟩
  rcases mem_product.mp hbc' with ⟨hb, hc⟩
  rcases mem_primeWindow.mp ha with ⟨ha, _, hza, _⟩
  rcases mem_primeWindow.mp hb with ⟨hb, _, _, hbw⟩
  rcases mem_primeWindow.mp hc with ⟨hc, _, _, _⟩
  ext p
  simp only [sieveCarrier, mem_filter]
  constructor
  · rintro ⟨⟨hp, hprime, hd, hz⟩, han, hbn, hcn, hm⟩
    have hprod := (triple_dvd_iff ha hb hc hab hbc).mpr ⟨han, hbn, hcn⟩
    refine ⟨hp, hprime, (Nat.dvd_div_iff_mul_dvd hd).mp hprod, ?_⟩
    rw [← Nat.div_div_eq_div_mul]
    apply (sifted_triple_quotient_iff hb hc hbc hprod).mpr
    exact (sifted_remove_first_iff ha hza hab hbw).mpr ⟨hz, hm⟩
  · rintro ⟨hp, hprime, hdprod, hs⟩
    have hd : d ∣ N - p := dvd_trans (dvd_mul_right d (a * b * c)) hdprod
    have hprod := (Nat.dvd_div_iff_mul_dvd hd).mpr hdprod
    rcases (triple_dvd_iff ha hb hc hab hbc).mp hprod with ⟨han, hbn, hcn⟩
    rw [← Nat.div_div_eq_div_mul] at hs
    have hs' := (sifted_triple_quotient_iff hb hc hbc hprod).mp hs
    rcases (sifted_remove_first_iff ha hza hab hbw).mp hs' with ⟨hz, hm⟩
    exact ⟨⟨hp, hprime, hd, hz⟩, han, hbn, hcn, hm⟩

theorem tripleMass_sieveCarrier (N d M : ℕ) (z w : ℝ) :
    tripleMass (sieveCarrier N d M z) (fun p => (N - p) / d) (primeWindow M z w) =
      ∑ t ∈ orderedTriples (primeWindow M z w),
        sieveCount N (d * (t.1 * t.2.1 * t.2.2)) (M * t.1) (t.2.1 : ℝ) := by
  unfold tripleMass sieveCount
  apply sum_congr rfl
  rintro ⟨a, b, c⟩ ht
  rw [tripleCarrier_eq N d M ht]

theorem goldbach_three_prime_upper_weight (N d M : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    2 * sieveCount N d M w ≤
      2 * sieveCount N d M z -
        (∑ q ∈ primeWindow M z w, sieveCount N (d * q) M z) +
        ∑ t ∈ orderedTriples (primeWindow M z w),
          sieveCount N (d * (t.1 * t.2.1 * t.2.2)) (M * t.1) (t.2.1 : ℝ) := by
  have h := finite_three_prime_upper_weight (sieveCarrier N d M z)
    (fun p => (N - p) / d) (primeWindow M z w)
  rw [siftedIndices_sieveCarrier N d M hzw, singleMass_sieveCarrier,
    tripleMass_sieveCarrier] at h
  exact h

theorem primeWindow_mul_of_prime_above (N : ℕ) {d : ℕ} {z w : ℝ}
    (hd : d.Prime) (hwd : w ≤ (d : ℝ)) :
    primeWindow (d * N) z w = primeWindow N z w := by
  ext q
  simp only [mem_primeWindow, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨hq, ⟨_, hqN⟩, hzq, hqw⟩
    exact ⟨hq, hqN, hzq, hqw⟩
  · rintro ⟨hq, hqN, hzq, hqw⟩
    have hqd : q ≠ d := by
      intro he
      subst q
      exact (not_lt_of_ge hwd) hqw
    exact ⟨hq, ⟨(Nat.coprime_primes hq hd).mpr hqd, hqN⟩, hzq, hqw⟩

def SiftedLE (M n : ℕ) (z : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → q.Coprime M → (q : ℝ) ≤ z → ¬q ∣ n

noncomputable def sieveCarrierLE (N d M : ℕ) (z : ℝ) : Finset ℕ :=
  (range (N + 1)).filter (fun p =>
    p.Prime ∧ d ∣ N - p ∧ SiftedLE M ((N - p) / d) z)

theorem siftedLE_iff_strict_and_endpoint (M n : ℕ) (z : ℝ) :
    SiftedLE M n z ↔ Sifted M n z ∧
      ∀ q : ℕ, q.Prime → q.Coprime M → (q : ℝ) = z → ¬q ∣ n := by
  constructor
  · intro h
    exact ⟨fun q hq hqM hqz => h q hq hqM hqz.le,
      fun q hq hqM hqz => h q hq hqM hqz.le⟩
  · rintro ⟨hs, he⟩ q hq hqM hqz
    rcases lt_or_eq_of_le hqz with hlt | heq
    · exact hs q hq hqM hlt
    · exact he q hq hqM heq

theorem sieveCount_prime_endpoint (N d M : ℕ) {q : ℕ}
    (hq : q.Prime) (hqM : q.Coprime M) :
    sieveCount N d M (q : ℝ) =
      ((sieveCarrierLE N d M (q : ℝ)).card : ℤ) +
        sieveCount N (d * q) M (q : ℝ) := by
  have hle :
      sieveCarrierLE N d M (q : ℝ) =
        (sieveCarrier N d M (q : ℝ)).filter (fun p => ¬q ∣ (N - p) / d) := by
    ext p
    simp only [sieveCarrierLE, sieveCarrier, mem_filter]
    constructor
    · rintro ⟨hp, hprime, hd, hs⟩
      refine ⟨⟨hp, hprime, hd,
        (siftedLE_iff_strict_and_endpoint M ((N - p) / d) (q : ℝ)).mp hs |>.1⟩, ?_⟩
      exact hs q hq hqM le_rfl
    · rintro ⟨⟨hp, hprime, hd, hs⟩, hqn⟩
      refine ⟨hp, hprime, hd,
        (siftedLE_iff_strict_and_endpoint M ((N - p) / d) (q : ℝ)).mpr ⟨hs, ?_⟩⟩
      intro r _ _ hrq
      have he : r = q := by exact_mod_cast hrq
      simpa only [he] using hqn
  have hcard := Finset.card_filter_add_card_filter_not
    (s := sieveCarrier N d M (q : ℝ)) (fun p => q ∣ (N - p) / d)
  rw [singleCarrier_eq N d M hq le_rfl, ← hle] at hcard
  unfold sieveCount
  exact_mod_cast hcard.symm.trans (Nat.add_comm _ _)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SquareExceptions

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def largePrimeSquareExceptions (N : ℕ) (z : ℝ) : Finset ℕ :=
  (Ioc 0 N).filter (fun n => ∃ q : ℕ, q.Prime ∧ z ≤ (q : ℝ) ∧ q ^ 2 ∣ n)

theorem mem_largePrimeSquareExceptions {N n : ℕ} {z : ℝ} :
    n ∈ largePrimeSquareExceptions N z ↔
      0 < n ∧ n ≤ N ∧ ∃ q : ℕ, q.Prime ∧ z ≤ (q : ℝ) ∧ q ^ 2 ∣ n := by
  simp only [largePrimeSquareExceptions, mem_filter, mem_Ioc, and_assoc]

theorem reciprocal_square_le_difference {x : ℝ} (hx : 1 < x) :
    1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  calc
    1 / x ^ 2 ≤ 1 / (x * (x - 1)) :=
      one_div_le_one_div_of_le (mul_pos hx0 hx1) (by nlinarith)
    _ = 1 / (x - 1) - 1 / x := by
      field_simp
      ring

theorem sum_reciprocal_square_Icc_le (m N : ℕ) (hm : 2 ≤ m) :
    ∑ q ∈ Icc m N, (1 / (q : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  by_cases hmN : m ≤ N
  · have ht := sum_Icc_sub hmN (fun q : ℕ => -(1 / ((q : ℝ) - 1)))
    have htel :
        ∑ q ∈ Icc m N, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
          1 / ((m : ℝ) - 1) - 1 / (N : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        neg_sub_neg] using ht
    calc
      ∑ q ∈ Icc m N, (1 / (q : ℝ) ^ 2) ≤
          ∑ q ∈ Icc m N, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
        apply sum_le_sum
        intro q hq
        apply reciprocal_square_le_difference
        exact hm'.trans_le (by exact_mod_cast (mem_Icc.mp hq).1)
      _ = 1 / ((m : ℝ) - 1) - 1 / (N : ℝ) := htel
      _ ≤ 1 / ((m : ℝ) - 1) := sub_le_self _ (by positivity)
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    positivity

theorem largePrimeSquareExceptions_card_le_sum (N : ℕ) (z : ℝ) :
    (largePrimeSquareExceptions N z).card ≤
      ∑ q ∈ Icc ⌈z⌉₊ N, N / q ^ 2 := by
  have hs : largePrimeSquareExceptions N z ⊆
      (Icc ⌈z⌉₊ N).biUnion (fun q => (Ioc 0 N).filter (fun n => q ^ 2 ∣ n)) := by
    intro n hn
    obtain ⟨hn0, hnN, q, _, hzq, hqn⟩ := mem_largePrimeSquareExceptions.mp hn
    have hqd : q ∣ n := dvd_trans (by simpa only [pow_two] using dvd_mul_right q q) hqn
    have hqN := (Nat.le_of_dvd hn0 hqd).trans hnN
    exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨Nat.ceil_le.mpr hzq, hqN⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, hnN⟩, hqn⟩⟩
  calc
    (largePrimeSquareExceptions N z).card ≤
        ((Icc ⌈z⌉₊ N).biUnion
          (fun q => (Ioc 0 N).filter (fun n => q ^ 2 ∣ n))).card := card_le_card hs
    _ ≤ ∑ q ∈ Icc ⌈z⌉₊ N, ((Ioc 0 N).filter (fun n => q ^ 2 ∣ n)).card :=
      card_biUnion_le
    _ = ∑ q ∈ Icc ⌈z⌉₊ N, N / q ^ 2 := by
      simp only [Nat.Ioc_filter_dvd_card_eq_div]

theorem largePrimeSquareExceptions_card_le_ceiling (N : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    ((largePrimeSquareExceptions N z).card : ℝ) ≤
      (N : ℝ) / ((⌈z⌉₊ : ℝ) - 1) := by
  have hm : 2 ≤ ⌈z⌉₊ := by
    exact_mod_cast hz.trans (Nat.le_ceil z)
  calc
    ((largePrimeSquareExceptions N z).card : ℝ) ≤
        ∑ q ∈ Icc ⌈z⌉₊ N, ((N / q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast largePrimeSquareExceptions_card_le_sum N z
    _ ≤ ∑ q ∈ Icc ⌈z⌉₊ N, (N : ℝ) / (q : ℝ) ^ 2 := by
      apply sum_le_sum
      intro q _
      exact_mod_cast (Nat.cast_div_le (m := N) (n := q ^ 2) (α := ℝ))
    _ = (N : ℝ) * ∑ q ∈ Icc ⌈z⌉₊ N, (1 / (q : ℝ) ^ 2) := by
      rw [mul_sum]
      simp only [mul_one_div]
    _ ≤ (N : ℝ) * (1 / ((⌈z⌉₊ : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_square_Icc_le ⌈z⌉₊ N hm) (by positivity)
    _ = (N : ℝ) / ((⌈z⌉₊ : ℝ) - 1) := by ring

theorem largePrimeSquareExceptions_card_le (N : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    ((largePrimeSquareExceptions N z).card : ℝ) ≤ 2 * (N : ℝ) / z := by
  have hz0 : 0 < z := by linarith
  have hm : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
  have hm0 : 0 < (⌈z⌉₊ : ℝ) - 1 := by linarith
  calc
    ((largePrimeSquareExceptions N z).card : ℝ) ≤
        (N : ℝ) / ((⌈z⌉₊ : ℝ) - 1) := largePrimeSquareExceptions_card_le_ceiling N hz
    _ ≤ 2 * (N : ℝ) / z := by
      apply (div_le_div_iff₀ hm0 hz0).mpr
      nlinarith [show (0 : ℝ) ≤ N by positivity]

theorem largePrimeSquareExceptions_card_le_rpow {N : ℕ} {κ : ℝ}
    (hN : 0 < N) (hz : 2 ≤ (N : ℝ) ^ κ) :
    ((largePrimeSquareExceptions N ((N : ℝ) ^ κ)).card : ℝ) ≤
      2 * (N : ℝ) ^ (1 - κ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simpa only [Real.rpow_sub hN', Real.rpow_one, mul_div_assoc] using
    largePrimeSquareExceptions_card_le N hz

theorem exists_large_prime_square_of_sifted_not_squarefree {M n : ℕ} {z : ℝ}
    (hcop : n.Coprime M) (hs : Sifted M n z) (hns : ¬Squarefree n) :
    ∃ q : ℕ, q.Prime ∧ z ≤ (q : ℝ) ∧ q ^ 2 ∣ n := by
  obtain ⟨q, hq, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q * q ∣ n := by
    simpa only [Nat.squarefree_iff_prime_squarefree, not_forall,
      not_not, exists_prop] using hns
  have hqd : q ∣ n := dvd_trans (dvd_mul_right q q) hqn
  have hqM : q.Coprime M := hcop.of_dvd_left hqd
  refine ⟨q, hq, ?_, by simpa only [pow_two] using hqn⟩
  exact le_of_not_gt (fun hlt => hs q hq hqM hlt hqd)

noncomputable def squarefulSiftedGoldbach (N : ℕ) (z : ℝ) : Finset ℕ :=
  (sieveCarrier N 1 N z).filter
    (fun p => 0 < N - p ∧ (N - p).Coprime N ∧ ¬Squarefree (N - p))

theorem mem_squarefulSiftedGoldbach {N p : ℕ} {z : ℝ} :
    p ∈ squarefulSiftedGoldbach N z ↔
      p ≤ N ∧ p.Prime ∧ Sifted N (N - p) z ∧
        0 < N - p ∧ (N - p).Coprime N ∧ ¬Squarefree (N - p) := by
  simp only [squarefulSiftedGoldbach, sieveCarrier, mem_filter, mem_range,
    Nat.lt_succ_iff, one_dvd, Nat.div_one, true_and, and_assoc]

theorem squarefulSiftedGoldbach_card_le_largePrimeSquareExceptions (N : ℕ) (z : ℝ) :
    (squarefulSiftedGoldbach N z).card ≤ (largePrimeSquareExceptions N z).card := by
  apply card_le_card_of_injOn (fun p => N - p)
  · intro p hp
    obtain ⟨_, _, hs, hpos, hcop, hns⟩ := mem_squarefulSiftedGoldbach.mp hp
    exact mem_largePrimeSquareExceptions.mpr ⟨hpos, Nat.sub_le N p,
      exists_large_prime_square_of_sifted_not_squarefree hcop hs hns⟩
  · intro p hp q hq he
    change N - p = N - q at he
    have hpN := (mem_squarefulSiftedGoldbach.mp hp).1
    have hqN := (mem_squarefulSiftedGoldbach.mp hq).1
    omega

theorem squarefulSiftedGoldbach_card_le (N : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    ((squarefulSiftedGoldbach N z).card : ℝ) ≤ 2 * (N : ℝ) / z := by
  calc
    ((squarefulSiftedGoldbach N z).card : ℝ) ≤
        ((largePrimeSquareExceptions N z).card : ℝ) := by
      exact_mod_cast squarefulSiftedGoldbach_card_le_largePrimeSquareExceptions N z
    _ ≤ 2 * (N : ℝ) / z := largePrimeSquareExceptions_card_le N hz

theorem squarefulSiftedGoldbach_weight_sum_le (N : ℕ) {z : ℝ} (hz : 2 ≤ z)
    (w : ℕ → ℝ) (hw : ∀ p ∈ squarefulSiftedGoldbach N z, w p ≤ 2) :
    ∑ p ∈ squarefulSiftedGoldbach N z, w p ≤ 4 * (N : ℝ) / z := by
  calc
    ∑ p ∈ squarefulSiftedGoldbach N z, w p ≤
        ∑ _p ∈ squarefulSiftedGoldbach N z, (2 : ℝ) := sum_le_sum hw
    _ = 2 * ((squarefulSiftedGoldbach N z).card : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * (2 * (N : ℝ) / z) :=
      mul_le_mul_of_nonneg_left (squarefulSiftedGoldbach_card_le N hz) (by norm_num)
    _ = 4 * (N : ℝ) / z := by ring

theorem sifted_goldbach_sum_le_squarefree_sum_add (N : ℕ) {z : ℝ} (hz : 2 ≤ z)
    (w : ℕ → ℝ) (hw : ∀ p ∈ squarefulSiftedGoldbach N z, w p ≤ 2) :
    (∑ p ∈ (sieveCarrier N 1 N z).filter
        (fun p => 0 < N - p ∧ (N - p).Coprime N), w p) ≤
      (∑ p ∈ (sieveCarrier N 1 N z).filter
        (fun p => 0 < N - p ∧ (N - p).Coprime N ∧ Squarefree (N - p)), w p) +
        4 * (N : ℝ) / z := by
  have he := sum_filter_add_sum_filter_not
    ((sieveCarrier N 1 N z).filter (fun p => 0 < N - p ∧ (N - p).Coprime N))
    (fun p => Squarefree (N - p)) w
  simp only [filter_filter, and_assoc] at he
  have hb := squarefulSiftedGoldbach_weight_sum_le N hz w hw
  change (∑ p ∈ (sieveCarrier N 1 N z).filter
    (fun p => 0 < N - p ∧ (N - p).Coprime N ∧ ¬Squarefree (N - p)), w p) ≤ _ at hb
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Buchstab

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def FirstDivisor (P : Finset ℕ) (n q : ℕ) : Prop :=
  q ∣ n ∧ ∀ r ∈ P, r < q → ¬r ∣ n

theorem sum_firstDivisor (P : Finset ℕ) (n : ℕ) :
    (∑ q ∈ P, if FirstDivisor P n q then (1 : ℤ) else 0) =
      if divisorsIn P n = ∅ then 0 else 1 := by
  by_cases he : divisorsIn P n = ∅
  · rw [ite_eq_left he]
    apply sum_eq_zero
    intro q hq
    apply ite_eq_right
    intro hfirst
    have hmem : q ∈ divisorsIn P n := mem_filter.mpr ⟨hq, hfirst.1⟩
    rw [he] at hmem
    exact notMem_empty q hmem
  · rw [ite_eq_right he]
    have hn : (divisorsIn P n).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    let a := (divisorsIn P n).min' hn
    have ha : a ∈ divisorsIn P n := (divisorsIn P n).min'_mem hn
    have hle : ∀ q ∈ divisorsIn P n, a ≤ q :=
      fun q hq => (divisorsIn P n).min'_le q hq
    have hfirst : FirstDivisor P n a := by
      refine ⟨(mem_filter.mp ha).2, ?_⟩
      intro r hr hra hrn
      exact (not_lt_of_ge (hle r (mem_filter.mpr ⟨hr, hrn⟩))) hra
    rw [Finset.sum_eq_single a]
    · exact ite_eq_left hfirst
    · intro q hq hqa
      apply ite_eq_right
      intro hqfirst
      have haq : a < q :=
        lt_of_le_of_ne (hle q (mem_filter.mpr ⟨hq, hqfirst.1⟩)) (Ne.symm hqa)
      exact hqfirst.2 a (mem_filter.mp ha).1 haq hfirst.1
    · intro haP
      exact (haP (mem_filter.mp ha).1).elim

noncomputable def firstMass {ι : Type*} (A : Finset ι) (v : ι → ℕ)
    (P : Finset ℕ) : ℤ :=
  ∑ q ∈ P, ((A.filter (fun i => FirstDivisor P (v i) q)).card : ℤ)

theorem firstMass_eq_sum {ι : Type*} (A : Finset ι) (v : ι → ℕ)
    (P : Finset ℕ) :
    firstMass A v P =
      ∑ i ∈ A, if divisorsIn P (v i) = ∅ then (0 : ℤ) else 1 := by
  unfold firstMass
  simp only [← Finset.sum_boole]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun i _ => sum_firstDivisor P (v i))

theorem finite_buchstab {ι : Type*} (A : Finset ι) (v : ι → ℕ) (P : Finset ℕ) :
    ((siftedIndices A v P).card : ℤ) = (A.card : ℤ) - firstMass A v P := by
  have hsum :
      (∑ i ∈ A, ((if divisorsIn P (v i) = ∅ then (1 : ℤ) else 0) +
        (if divisorsIn P (v i) = ∅ then (0 : ℤ) else 1))) = (A.card : ℤ) := by
    calc
      _ = ∑ _i ∈ A, (1 : ℤ) := by
        apply sum_congr rfl
        intro i _
        split_ifs <;> norm_num
      _ = _ := by simp
  rw [sum_add_distrib, Finset.sum_boole, ← firstMass_eq_sum] at hsum
  change ((siftedIndices A v P).card : ℤ) + firstMass A v P = (A.card : ℤ) at hsum
  omega

theorem firstCarrier_eq (N d M : ℕ) {z w : ℝ} {q : ℕ}
    (hq : q ∈ primeWindow M z w) :
    (sieveCarrier N d M z).filter
        (fun p => FirstDivisor (primeWindow M z w) ((N - p) / d) q) =
      sieveCarrier N (d * q) M (q : ℝ) := by
  rcases mem_primeWindow.mp hq with ⟨hqprime, _, hzq, hqw⟩
  rw [← singleCarrier_eq N d M hqprime (le_refl (q : ℝ))]
  ext p
  simp only [sieveCarrier, mem_filter]
  constructor
  · rintro ⟨⟨hp, hprime, hd, hs⟩, hfirst⟩
    refine ⟨⟨hp, hprime, hd, ?_⟩, hfirst.1⟩
    intro r hr hrM hrq
    by_cases hrz : (r : ℝ) < z
    · exact hs r hr hrM hrz
    · exact hfirst.2 r (mem_primeWindow.mpr
        ⟨hr, hrM, le_of_not_gt hrz, hrq.trans hqw⟩) (by exact_mod_cast hrq)
  · rintro ⟨⟨hp, hprime, hd, hs⟩, hqn⟩
    refine ⟨⟨hp, hprime, hd, fun r hr hrM hrz =>
      hs r hr hrM (hrz.trans_le hzq)⟩, hqn, ?_⟩
    intro r hr hrq
    rcases mem_primeWindow.mp hr with ⟨hrprime, hrM, _, _⟩
    exact hs r hrprime hrM (by exact_mod_cast hrq)

theorem goldbach_buchstab (N d M : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    sieveCount N d M w = sieveCount N d M z -
      ∑ q ∈ primeWindow M z w, sieveCount N (d * q) M (q : ℝ) := by
  have h := finite_buchstab (sieveCarrier N d M z)
    (fun p => (N - p) / d) (primeWindow M z w)
  rw [siftedIndices_sieveCarrier N d M hzw] at h
  have hm : firstMass (sieveCarrier N d M z) (fun p => (N - p) / d)
      (primeWindow M z w) =
        ∑ q ∈ primeWindow M z w, sieveCount N (d * q) M (q : ℝ) := by
    unfold firstMass sieveCount
    apply sum_congr rfl
    intro q hq
    rw [firstCarrier_eq N d M hq]
  rw [hm] at h
  exact h

theorem goldbach_buchstab_twofold (N d M : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    sieveCount N d M w =
      sieveCount N d M z -
        (∑ c ∈ primeWindow M z w, sieveCount N (d * c) M z) +
        ∑ c ∈ primeWindow M z w, ∑ b ∈ primeWindow M z (c : ℝ),
          sieveCount N (d * c * b) M (b : ℝ) := by
  rw [goldbach_buchstab N d M hzw]
  have hinner :
      (∑ c ∈ primeWindow M z w, sieveCount N (d * c) M (c : ℝ)) =
        ∑ c ∈ primeWindow M z w,
          (sieveCount N (d * c) M z -
            ∑ b ∈ primeWindow M z (c : ℝ), sieveCount N (d * c * b) M (b : ℝ)) := by
    apply sum_congr rfl
    intro c hc
    exact goldbach_buchstab N (d * c) M (mem_primeWindow.mp hc).2.2.1
  rw [hinner, sum_sub_distrib]
  ring

theorem goldbach_buchstab_threefold (N d M : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    sieveCount N d M w =
      sieveCount N d M z -
        (∑ c ∈ primeWindow M z w, sieveCount N (d * c) M z) +
        (∑ c ∈ primeWindow M z w, ∑ b ∈ primeWindow M z (c : ℝ),
          sieveCount N (d * c * b) M z) -
        ∑ c ∈ primeWindow M z w, ∑ b ∈ primeWindow M z (c : ℝ),
          ∑ a ∈ primeWindow M z (b : ℝ),
            sieveCount N (d * c * b * a) M (a : ℝ) := by
  rw [goldbach_buchstab N d M hzw]
  have hexpand : ∀ c ∈ primeWindow M z w,
      sieveCount N (d * c) M (c : ℝ) =
        sieveCount N (d * c) M z -
          (∑ b ∈ primeWindow M z (c : ℝ), sieveCount N (d * c * b) M z) +
          ∑ b ∈ primeWindow M z (c : ℝ), ∑ a ∈ primeWindow M z (b : ℝ),
            sieveCount N (d * c * b * a) M (a : ℝ) := by
    intro c hc
    exact goldbach_buchstab_twofold N (d * c) M (mem_primeWindow.mp hc).2.2.1
  simp_rw [sum_congr rfl hexpand, sum_add_distrib, sum_sub_distrib]
  ring

theorem goldbach_buchstab_large_prime_sum (N d M : ℕ) {z w u : ℝ} (hzw : z ≤ w) :
    (∑ c ∈ primeWindow M w u, sieveCount N (d * c) M w) =
      (∑ c ∈ primeWindow M w u, sieveCount N (d * c) M z) -
        (∑ c ∈ primeWindow M w u, ∑ b ∈ primeWindow M z w,
          sieveCount N (d * c * b) M z) +
        ∑ c ∈ primeWindow M w u, ∑ b ∈ primeWindow M z w,
          ∑ a ∈ primeWindow M z (b : ℝ),
            sieveCount N (d * c * b * a) M (a : ℝ) := by
  have hexpand := sum_congr rfl (fun c (_ : c ∈ primeWindow M w u) =>
    goldbach_buchstab_twofold N (d * c) M hzw)
  simpa only [sum_add_distrib, sum_sub_distrib] using hexpand

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions

noncomputable section

open Set Filter MeasureTheory

open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A

def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)

theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]

theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))

theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]

theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih

def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u

theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm

theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl

theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le

def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)

theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]

def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u

theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp

theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]

theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)

theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]

theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith

theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv

theorem hasDerivAt_mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * delayFunction A b x)
      (delayFunction A (!b) (u - 1)) u := by
  apply (hasDerivAt_delayWeight A b hu).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact mul_delayFunction A b (by linarith)

theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))

theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))

def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false

def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true

theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu

theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu

theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false

theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true

theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu

theorem jr1965f_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u, jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu

theorem hasDerivAt_mul_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965F x) (jr1965f (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant false hu

theorem hasDerivAt_mul_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965f x) (jr1965F (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant true hu

theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu

theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le

theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  nlinarith

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayMonotonicity

noncomputable section

open Set Filter MeasureTheory

open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def delayDifference (A : ℝ) (u : ℝ) : ℝ :=
  delayWeight A false u - delayWeight A true u

theorem continuous_delayDifference (A : ℝ) : Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)

theorem delayDifference_initial (A : ℝ) {u : ℝ} (hu : u ≤ 2) :
    delayDifference A u = A := by
  simp [delayDifference, delayWeight_initial A _ hu, delayInitial]

theorem hasDerivAt_delayDifference (A : ℝ) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u := by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false, Bool.not_true, delayFunction, delayDifference]
  ring

theorem delayDifference_renewal (A : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u, delayDifference A t := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, delayDifference A t
  let R : ℝ → ℝ := fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc := continuous_delayDifference A
  have hP : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR : Continuous R := ((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x : ℝ) (hx : x ∈ interior (Icc 2 u)) : HasDerivAt R 0 x := by
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_delayDifference A hx.1
    have hp := (hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq := ((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti : AntitoneOn R (Icc 2 u) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono : MonotoneOn R (Icc 2 u) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq : R u = R 2 := le_antisymm
    (hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
    (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
  have hi : P 2 = A := by
    change (∫ t in (1 : ℝ)..2, delayDifference A t) = A
    calc
      _ = ∫ _t in (1 : ℝ)..2, A := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A := by norm_num
  have hbase : R 2 = 0 := by
    dsimp [R]
    rw [delayDifference_initial A le_rfl, hi]
    norm_num [P]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R, P] at heq
  linarith

private theorem wu221_exists_first_zero_on {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : H b ≤ 0) :
    ∃ c ∈ Ioc a b, H c = 0 ∧ ∀ x ∈ Ico a c, 0 < H x := by
  have hex : ∃ x ∈ Icc a b, H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
  let S := Icc a b ∩ H ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne : S.Nonempty := by
    rcases hex with ⟨x, hx, hz⟩
    exact ⟨x, hx, hz⟩
  obtain ⟨c, hcS, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz : H c = 0 := hcS.2
  have hac : a < c := lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c, ⟨hac, hcS.1.2⟩, hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos : H x ≤ 0 := le_of_not_gt hpos
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos, ha.le⟩
  have hcy : c ≤ y := hmin ⟨⟨hy.1, hy.2.trans (hx.2.le.trans hcS.1.2)⟩, hyz⟩
  linarith [hy.2, hx.2]

theorem delayDifference_pos {A : ℝ} (hA : 0 < A) (u : ℝ) :
    0 < delayDifference A u := by
  by_cases hu : u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu' : 2 ≤ u := (lt_of_not_ge hu).le
  obtain ⟨c, hc, hzero, hbefore⟩ := wu221_exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t : ℝ) (ht : t < c) : 0 < delayDifference A t := by
    by_cases ht2 : t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le, ht⟩
  have hint : 0 < ∫ t in (c - 1)..c, delayDifference A t := by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1, ⟨le_rfl, by linarith⟩, hposbefore _ (by linarith)⟩
  have hrenew := delayDifference_renewal A hc.1.le
  rw [hzero, mul_zero] at hrenew
  linarith

theorem delayFunction_lower_lt_upper {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    delayFunction A true u < delayFunction A false u := by
  have h := delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)

theorem jr1965f_lt_jr1965F {u : ℝ} (hu : 0 < u) : jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu

theorem hasDerivAt_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u := by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp

theorem hasDerivAt_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu

theorem hasDerivAt_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu

private theorem wu221_hasDerivAt_jr1965F_initial {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u := by
  have hd := (hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd' : HasDerivAt (fun x : ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u := hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le

private theorem wu221_jr1965F_antitoneOn_before {c : ℝ}
    (hbefore : ∀ x ∈ Ico 3 c, jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c) := by
  have hd (x : ℝ) (hx : x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0 := by
    rw [interior_Ioc] at hx
    by_cases hx2 : x ≤ 2
    · have h := wu221_hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2' : 2 < x := lt_of_not_ge hx2
      have h := hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3 : x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le, hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)

private theorem wu221_jr1965f_monotoneOn_of_upper_antitone {c : ℝ}
    (hF : AntitoneOn jr1965F (Ioc 0 c)) : MonotoneOn jr1965f (Icc 2 c) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun _ hx => lt_of_lt_of_le (show (0 : ℝ) < 2 from zero_lt_two) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hx.1], hx.2.le⟩ (by linarith))

theorem jr1965f_sub_one_lt_jr1965F {u : ℝ} (hu : 2 ≤ u) :
    jr1965f (u - 1) < jr1965F u := by
  by_cases hu3 : u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H : ℝ → ℝ := fun x => jr1965F x - jr1965f (x - 1)
  have hcont : ContinuousOn H (Icc 3 u) := by
    have hF : ContinuousOn jr1965F (Icc 3 u) :=
      continuousOn_jr1965F.mono fun _ hx =>
        lt_of_lt_of_le (show (0 : ℝ) < 3 by norm_num) hx.1
    apply hF.sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3 : 0 < H 3 := by
    dsimp [H]
    rw [jr1965f_initial (by norm_num), sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH : H u ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c, hc, hzero, hbefore⟩ :=
    wu221_exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF := wu221_jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf := wu221_jr1965f_monotoneOn_of_upper_antitone hF
  have hf' : jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1], by linarith⟩
      ⟨by linarith [hc.1], le_rfl⟩ (by linarith)
  have hgap := jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith

theorem antitoneOn_jr1965F : AntitoneOn jr1965F (Ioi 0) := by
  intro x hx y hy hxy
  exact wu221_jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy

theorem monotoneOn_jr1965f : MonotoneOn jr1965f (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact wu221_jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le, hxy⟩ ⟨by linarith, le_rfl⟩ hxy

theorem jr1965F_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u ≤ jr1965DelayConstant := by
  have h := antitoneOn_jr1965F (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one hu) hu
  simpa [jr1965F_initial (by norm_num : (1 : ℝ) ≤ 2), jr1965DelayConstant] using h

theorem jr1965f_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965DelayConstant :=
  (jr1965f_lt_jr1965F (lt_of_lt_of_le zero_lt_one hu)).le.trans
    (jr1965F_le_delayConstant hu)

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayDecay

noncomputable section

open Set Filter MeasureTheory

open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem antitone_delayDifference {A : ℝ} (hA : 0 < A) :
    Antitone (delayDifference A) := by
  have hanti : AntitoneOn (delayDifference A) (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (continuous_delayDifference A).continuousOn
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      exact (hasDerivAt_delayDifference A hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      rw [(hasDerivAt_delayDifference A hu).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (delayDifference_pos hA _).le) (by linarith)
  intro u v huv
  by_cases hu : 2 ≤ u
  · exact hanti hu (hu.trans huv) huv
  · by_cases hv : v ≤ 2
    · rw [delayDifference_initial A hv, delayDifference_initial A (lt_of_not_ge hu).le]
    · have h := hanti (show (2 : ℝ) ∈ Ici 2 by norm_num)
        (show v ∈ Ici 2 from (lt_of_not_ge hv).le) (lt_of_not_ge hv).le
      rw [delayDifference_initial A (lt_of_not_ge hu).le]
      simpa only [delayDifference_initial A le_rfl] using h

theorem mul_delayDifference_le_previous {A u : ℝ} (hA : 0 < A) (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u ≤ delayDifference A (u - 1) := by
  rw [delayDifference_renewal A hu]
  calc
    _ ≤ ∫ _t in (u - 1)..u, delayDifference A (u - 1) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuous_delayDifference A).intervalIntegrable _ _)
        (intervalIntegrable_const)
      intro t ht
      exact antitone_delayDifference hA ht.1
    _ = delayDifference A (u - 1) := by simp

theorem antitoneOn_exp_mul_delayDifference {A : ℝ} (hA : 0 < A) :
    AntitoneOn (fun u => Real.exp u * delayDifference A u) (Ici 2) := by
  have hd (u : ℝ) (hu : 2 < u) :
      HasDerivAt (fun u => Real.exp u * delayDifference A u)
        (Real.exp u * delayDifference A u +
          Real.exp u * (-delayDifference A (u - 1) / (u - 1))) u :=
    (Real.hasDerivAt_exp u).mul (hasDerivAt_delayDifference A hu)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (Real.continuous_exp.mul (continuous_delayDifference A)).continuousOn
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    change deriv (fun u => Real.exp u * delayDifference A u) u ≤ 0
    rw [(hd u hu).deriv]
    have h : delayDifference A u ≤ delayDifference A (u - 1) / (u - 1) :=
      (le_div_iff₀ (show 0 < u - 1 by linarith)).2
      (by simpa [mul_comm] using mul_delayDifference_le_previous hA hu.le)
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    rw [neg_div]
    nlinarith

theorem delayDifference_le_exp {A u : ℝ} (hA : 0 < A) :
    delayDifference A u ≤ A * Real.exp 2 * Real.exp (-u) := by
  by_cases hu2 : 2 ≤ u
  · have h := antitoneOn_exp_mul_delayDifference hA
      (show (2 : ℝ) ∈ Ici 2 by norm_num) hu2 hu2
    dsimp only at h
    rw [delayDifference_initial A le_rfl] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
    have heq : Real.exp u * delayDifference A u * Real.exp (-u) =
        delayDifference A u := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    rw [heq] at h'
    simpa only [mul_comm (Real.exp 2) A] using h'
  · rw [delayDifference_initial A (lt_of_not_ge hu2).le, mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hA.le
      (Real.one_le_exp_iff.mpr (by linarith))

theorem jr1965F_sub_jr1965f_le_exp {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u - jr1965f u ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  have hA : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  have hgap : jr1965F u - jr1965f u = delayDifference jr1965DelayConstant u / u := by
    simp [jr1965F, jr1965f, delayFunction, delayDifference, sub_div]
  rw [hgap]
  exact (div_le_self (delayDifference_pos hA u).le hu).trans
    (delayDifference_le_exp hA)

def jr1965CommonLimit : ℝ := sSup (jr1965f '' Ici 1)

private theorem wu222_bddAbove_jr1965f_image : BddAbove (jr1965f '' Ici 1) :=
  ⟨jr1965DelayConstant, by
    rintro _ ⟨u, hu, rfl⟩
    exact jr1965f_le_delayConstant hu⟩

theorem jr1965f_le_commonLimit {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965CommonLimit :=
  le_csSup wu222_bddAbove_jr1965f_image ⟨u, hu, rfl⟩

theorem commonLimit_le_jr1965F {u : ℝ} (hu : 1 ≤ u) :
    jr1965CommonLimit ≤ jr1965F u := by
  unfold jr1965CommonLimit
  apply csSup_le (s := jr1965f '' Ici 1) ⟨jr1965f 1, 1, by norm_num, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  change 1 ≤ t at ht
  rcases le_total t u with h | h
  · exact (monotoneOn_jr1965f (by change 0 < t; linarith)
      (by change 0 < u; linarith) h).trans
      (jr1965f_lt_jr1965F (by linarith)).le
  · exact (jr1965f_lt_jr1965F (by linarith : 0 < t)).le.trans
      (antitoneOn_jr1965F (by change 0 < u; linarith)
        (by change 0 < t; linarith) h)

theorem abs_jr1965F_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (commonLimit_le_jr1965F hu))]
  exact (sub_le_sub_left (jr1965f_le_commonLimit hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)

theorem abs_jr1965f_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (jr1965f_le_commonLimit hu)), neg_sub]
  exact (sub_le_sub_right (commonLimit_le_jr1965F hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)

theorem tendsto_jr1965F_commonLimit :
    Tendsto jr1965F atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965F_sub_commonLimit_le_exp hu

theorem tendsto_jr1965f_commonLimit :
    Tendsto jr1965f atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965f_sub_commonLimit_le_exp hu

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabPNT

open Filter Set Asymptotics

open scoped Topology

namespace LiLiuPrereqBuchstab

noncomputable def primePi (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊

noncomputable def primeRelativeError (t : ℝ) : ℝ :=
  |primePi t / (t / Real.log t) - 1|

theorem primePi_asymptotic :
    primePi ~[atTop] (fun t => t / Real.log t) := pi_alt'

theorem tendsto_primeRelativeError :
    Tendsto primeRelativeError atTop (𝓝 0) := by
  have hn : ∀ᶠ t : ℝ in atTop, t / Real.log t ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (div_pos (by linarith) (Real.log_pos ht)).ne'
  have h := (isEquivalent_iff_tendsto_one hn).mp primePi_asymptotic
  change Tendsto (fun t => |primePi t / (t / Real.log t) - 1|) atTop (𝓝 0)
  simpa only [Pi.div_apply, sub_self, abs_zero] using
    (h.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs

private theorem wu568_exists_primeError_start :
    ∃ Y : ℝ, 3 ≤ Y ∧ Real.exp 1 ≤ Y ∧
      ∀ t ≥ Y, primeRelativeError t ≤ 1 := by
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (tendsto_primeRelativeError.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max 3 (max (Real.exp 1) Y), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro t ht
  exact (hY t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))).le

noncomputable def primeErrorStart : ℝ := Classical.choose wu568_exists_primeError_start

theorem primeErrorStart_spec :
    3 ≤ primeErrorStart ∧ Real.exp 1 ≤ primeErrorStart ∧
      ∀ t ≥ primeErrorStart, primeRelativeError t ≤ 1 :=
  Classical.choose_spec wu568_exists_primeError_start

noncomputable def primeErrorEnvelope (y : ℝ) : ℝ :=
  sSup (primeRelativeError '' Ici (max primeErrorStart y))

private theorem wu568_primeError_tail_nonempty (y : ℝ) :
    (primeRelativeError '' Ici (max primeErrorStart y)).Nonempty :=
  ⟨_, ⟨max primeErrorStart y, mem_Ici.mpr le_rfl, rfl⟩⟩

private theorem wu568_primeError_tail_bddAbove (y : ℝ) :
    BddAbove (primeRelativeError '' Ici (max primeErrorStart y)) := by
  refine ⟨1, ?_⟩
  rintro r ⟨t, ht, rfl⟩
  exact primeErrorStart_spec.2.2 t ((le_max_left _ _).trans ht)

theorem primeRelativeError_le_envelope {y t : ℝ}
    (ht : max primeErrorStart y ≤ t) :
    primeRelativeError t ≤ primeErrorEnvelope y :=
  le_csSup (wu568_primeError_tail_bddAbove y) ⟨t, ht, rfl⟩

theorem primeErrorEnvelope_nonneg (y : ℝ) : 0 ≤ primeErrorEnvelope y :=
  (abs_nonneg _).trans (primeRelativeError_le_envelope (y := y) le_rfl)

theorem primeErrorEnvelope_le_one (y : ℝ) : primeErrorEnvelope y ≤ 1 := by
  apply csSup_le (wu568_primeError_tail_nonempty y)
  rintro r ⟨t, ht, rfl⟩
  exact primeErrorStart_spec.2.2 t ((le_max_left _ _).trans ht)

theorem antitone_primeErrorEnvelope : Antitone primeErrorEnvelope := by
  intro y z hyz
  apply csSup_le (wu568_primeError_tail_nonempty z)
  rintro r ⟨t, ht, rfl⟩
  exact primeRelativeError_le_envelope ((max_le_max_left _ hyz).trans ht)

theorem tendsto_primeErrorEnvelope :
    Tendsto primeErrorEnvelope atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun y => ha.trans_le (primeErrorEnvelope_nonneg y)
  · intro b hb
    obtain ⟨Y, hY⟩ := eventually_atTop.1
      (tendsto_primeRelativeError.eventually (gt_mem_nhds (half_pos hb)))
    filter_upwards [eventually_ge_atTop Y] with y hy
    have hle : primeErrorEnvelope y ≤ b / 2 := by
      apply csSup_le (wu568_primeError_tail_nonempty y)
      rintro r ⟨t, ht, rfl⟩
      exact (hY t (hy.trans ((le_max_right _ _).trans ht))).le
    exact hle.trans_lt (half_lt_self hb)

theorem primePi_error_le {y t : ℝ}
    (hy : primeErrorStart ≤ y) (hyt : y ≤ t) :
    |primePi t - t / Real.log t| ≤ primeErrorEnvelope y * (t / Real.log t) := by
  have ht : 1 < t := lt_of_lt_of_le (by linarith [primeErrorStart_spec.1]) (hy.trans hyt)
  have hm : 0 < t / Real.log t := div_pos (by linarith) (Real.log_pos ht)
  have h := mul_le_mul_of_nonneg_right
    (primeRelativeError_le_envelope ((max_le hy le_rfl).trans hyt)) hm.le
  have he : primeRelativeError t * (t / Real.log t) =
      |primePi t - t / Real.log t| := by
    unfold primeRelativeError
    conv_lhs => rhs; rw [← abs_of_pos hm]
    rw [← abs_mul]
    congr 1
    rw [sub_mul, div_mul_cancel₀ _ hm.ne', one_mul]
  rwa [he] at h

theorem primePi_le_two_mul {t : ℝ} (ht : primeErrorStart ≤ t) :
    primePi t ≤ 2 * (t / Real.log t) := by
  have ht1 : 1 < t := by linarith [primeErrorStart_spec.1]
  have hm : 0 ≤ t / Real.log t := (div_pos (by linarith) (Real.log_pos ht1)).le
  have h := (le_abs_self (primePi t - t / Real.log t)).trans (primePi_error_le ht le_rfl)
  have hle := mul_le_mul_of_nonneg_right (primeErrorEnvelope_le_one t) hm
  linarith

theorem div_log_mono {s t : ℝ} (hs : primeErrorStart ≤ s) (hst : s ≤ t) :
    s / Real.log s ≤ t / Real.log t := by
  have hs1 : 1 < s := by linarith [primeErrorStart_spec.1]
  have ht1 : 1 < t := hs1.trans_le hst
  have h := Real.log_div_self_antitoneOn
    (primeErrorStart_spec.2.1.trans hs)
    (primeErrorStart_spec.2.1.trans (hs.trans hst)) hst
  have hlogs := Real.log_pos hs1
  have hlogt := Real.log_pos ht1
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  apply (div_le_div_iff₀ hlogs hlogt).2
  have hh := (div_le_div_iff₀ ht0 hs0).1 h
  nlinarith

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabPrimeSums

open MeasureTheory

open scoped BigOperators

namespace LiLiuPrereqBuchstab

noncomputable def primesIoc (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p => a < (p : ℝ))

noncomputable def primesIcc (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p => a ≤ (p : ℝ))

theorem mem_primesIoc {a b : ℝ} (hb : 0 ≤ b) {p : ℕ} :
    p ∈ primesIoc a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  simp only [primesIoc, Finset.mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff hb]
  tauto

theorem mem_primesIcc {a b : ℝ} (hb : 0 ≤ b) {p : ℕ} :
    p ∈ primesIcc a b ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b := by
  simp only [primesIcc, Finset.mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff hb]
  tauto

theorem primePi_eq_sum_indicator (t : ℝ) :
    primePi t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, if k.Prime then (1 : ℝ) else 0 := by
  rw [primePi, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range,
    Nat.range_succ_eq_Icc_zero]
  simp

private theorem wu569_primesIoc_eq_filter (a b : ℝ) (ha : 0 ≤ a) :
    primesIoc a b = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
  ext p
  simp only [primesIoc, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc,
    Nat.floor_lt ha]
  tauto

theorem prime_abel {a b : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hi : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ p ∈ primesIoc a b, f p =
      f b * primePi b - f a * primePi a -
        ∫ t in a..b, deriv f t * primePi t := by
  have h := sum_mul_eq_sub_sub_integral_mul
    (fun p : ℕ => if p.Prime then (1 : ℝ) else 0) ha hab hf hi
  simp only [← primePi_eq_sum_indicator, ← intervalIntegral.integral_of_le hab] at h
  rw [wu569_primesIoc_eq_filter a b ha, Finset.sum_filter]
  simpa only [mul_ite, mul_one, mul_zero] using h

theorem integrableOn_mul_primePi {a b : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ a)
    (hg : IntegrableOn g (Set.Icc a b)) :
    IntegrableOn (fun t => g t * primePi t) (Set.Icc a b) := by
  simpa only [← primePi_eq_sum_indicator] using
    integrableOn_mul_sum_Icc
      (fun p : ℕ => if p.Prime then (1 : ℝ) else 0) (m := 0) ha hg

private theorem wu569_start_pos {t : ℝ} (ht : primeErrorStart ≤ t) : 0 < t := by
  linarith [primeErrorStart_spec.1]

theorem one_le_log_of_start_le {t : ℝ} (ht : primeErrorStart ≤ t) :
    1 ≤ Real.log t :=
  (Real.le_log_iff_exp_le (wu569_start_pos ht)).2 (primeErrorStart_spec.2.1.trans ht)

private theorem wu569_log_pos_of_start_le {t : ℝ} (ht : primeErrorStart ≤ t) :
    0 < Real.log t := lt_of_lt_of_le zero_lt_one (one_le_log_of_start_le ht)

private theorem wu569_hasDerivAt_primeTailWeight {t : ℝ} (ht : primeErrorStart ≤ t) :
    HasDerivAt (fun s : ℝ => 1 / (s * Real.log s))
      (-((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) t := by
  have ht0 := (wu569_start_pos ht).ne'
  have hl0 := (wu569_log_pos_of_start_le ht).ne'
  convert! (hasDerivAt_const t (1 : ℝ)).div
    ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)) (mul_ne_zero ht0 hl0) using 1
  dsimp
  field_simp
  ring

private theorem wu569_hasDerivAt_logTailPrimitive {t : ℝ} (ht : primeErrorStart ≤ t) :
    HasDerivAt (fun s : ℝ => -4 / Real.log s)
      (4 / (t * Real.log t ^ 2)) t := by
  have ht0 := (wu569_start_pos ht).ne'
  have hl0 := (wu569_log_pos_of_start_le ht).ne'
  convert! (hasDerivAt_const t (-4 : ℝ)).div
    (Real.hasDerivAt_log ht0) hl0 using 1
  field_simp
  ring

private theorem wu569_continuousOn_primeTailKernel {a b : ℝ} (ha : primeErrorStart ≤ a) :
    ContinuousOn (fun t : ℝ => (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
      (Set.Icc a b) := by
  intro t ht
  have ht0 := (wu569_start_pos (ha.trans ht.1)).ne'
  have hl0 := (wu569_log_pos_of_start_le (ha.trans ht.1)).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := simp_all)

private theorem wu569_continuousOn_logTailKernel {a b : ℝ} (ha : primeErrorStart ≤ a) :
    ContinuousOn (fun t : ℝ => 4 / (t * Real.log t ^ 2)) (Set.Icc a b) := by
  intro t ht
  have ht0 := (wu569_start_pos (ha.trans ht.1)).ne'
  have hl0 := (wu569_log_pos_of_start_le (ha.trans ht.1)).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := simp_all)

private theorem wu569_primeTailKernel_mul_primePi_le {t : ℝ} (ht : primeErrorStart ≤ t) :
    (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) * primePi t ≤
      4 / (t * Real.log t ^ 2) := by
  have ht0 := wu569_start_pos ht
  have hl0 := wu569_log_pos_of_start_le ht
  have hl1 := one_le_log_of_start_le ht
  have hk : 0 ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) := by positivity
  have hk' : (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) ≤
      2 / (t ^ 2 * Real.log t) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have h := mul_le_mul_of_nonneg_left (show Real.log t + 1 ≤ 2 * Real.log t by linarith)
      (show 0 ≤ t ^ 2 * Real.log t by positivity)
    nlinarith
  calc
    _ ≤ (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) * (2 * (t / Real.log t)) :=
      mul_le_mul_of_nonneg_left (primePi_le_two_mul ht) hk
    _ ≤ (2 / (t ^ 2 * Real.log t)) * (2 * (t / Real.log t)) :=
      mul_le_mul_of_nonneg_right hk' (by positivity)
    _ = 4 / (t * Real.log t ^ 2) := by field_simp; ring

theorem integral_logTailKernel {a b : ℝ} (ha : primeErrorStart ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 4 / (t * Real.log t ^ 2)) =
      4 / Real.log a - 4 / Real.log b := by
  have hi : IntervalIntegrable (fun t : ℝ => 4 / (t * Real.log t ^ 2)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (wu569_continuousOn_logTailKernel ha).integrableOn_Icc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (ht : t ∈ Set.uIcc a b) =>
      wu569_hasDerivAt_logTailPrimitive (ha.trans ((Set.uIcc_of_le hab ▸ ht).1))) hi
  convert h using 1
  ring

private theorem wu569_primeTailEndpoint_le {t : ℝ} (ht : primeErrorStart ≤ t) :
    1 / (t * Real.log t) * primePi t ≤ 4 / Real.log t := by
  have ht0 := wu569_start_pos ht
  have hl0 := wu569_log_pos_of_start_le ht
  have hl1 := one_le_log_of_start_le ht
  calc
    _ ≤ 1 / (t * Real.log t) * (2 * (t / Real.log t)) :=
      mul_le_mul_of_nonneg_left (primePi_le_two_mul ht) (by positivity)
    _ = 2 / Real.log t ^ 2 := by field_simp
    _ ≤ 4 / Real.log t := by
      apply (div_le_div_iff₀ (by positivity) hl0).2
      nlinarith

theorem sum_primesIoc_inv_mul_log_le {y b : ℝ}
    (hy : primeErrorStart ≤ y) (hyb : y ≤ b) :
    ∑ p ∈ primesIoc y b, 1 / ((p : ℝ) * Real.log p) ≤ 4 / Real.log y := by
  let k : ℝ → ℝ := fun t => (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)
  have hy0 := (wu569_start_pos hy).le
  have hk : IntegrableOn k (Set.Icc y b) :=
    (wu569_continuousOn_primeTailKernel hy).integrableOn_Icc
  have hd : IntegrableOn (deriv (fun t : ℝ => 1 / (t * Real.log t))) (Set.Icc y b) := by
    refine hk.neg.congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (wu569_hasDerivAt_primeTailWeight (hy.trans ht.1)).deriv.symm
  have hab := prime_abel hy0 hyb
    (fun t ht => (wu569_hasDerivAt_primeTailWeight (hy.trans ht.1)).differentiableAt) hd
  have heq :
      (∫ t in y..b, deriv (fun s : ℝ => 1 / (s * Real.log s)) t * primePi t) =
        -(∫ t in y..b, k t * primePi t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have hdt : deriv (fun s : ℝ => 1 / (s * Real.log s)) t = -k t :=
      (wu569_hasDerivAt_primeTailWeight (hy.trans ((Set.uIcc_of_le hyb ▸ ht).1))).deriv
    change deriv (fun s : ℝ => 1 / (s * Real.log s)) t * primePi t = -(k t * primePi t)
    rw [hdt]
    exact neg_mul _ _
  have hkpi : IntervalIntegrable (fun t => k t * primePi t) volume y b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyb).2 (integrableOn_mul_primePi hy0 hk)
  have hg : IntervalIntegrable (fun t : ℝ => 4 / (t * Real.log t ^ 2)) volume y b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hyb).2
      (wu569_continuousOn_logTailKernel hy).integrableOn_Icc
  have hle := intervalIntegral.integral_mono_on hyb hkpi hg
    (fun t ht => wu569_primeTailKernel_mul_primePi_le (hy.trans ht.1))
  rw [integral_logTailKernel hy hyb] at hle
  have hb := wu569_primeTailEndpoint_le (hy.trans hyb)
  have hnonneg : 0 ≤ 1 / (y * Real.log y) * primePi y := by
    have hylog := wu569_log_pos_of_start_le hy
    unfold primePi
    positivity
  rw [heq] at hab
  linarith

theorem sum_primesIcc_eq_sum_primesIoc_add {y b : ℝ} (hb : 0 ≤ b) (f : ℝ → ℝ) :
    ∑ p ∈ primesIcc y b, f p =
      (∑ p ∈ primesIoc y b, f p) +
        if ∃ p ∈ primesIcc y b, (p : ℝ) = y then f y else 0 := by
  classical
  by_cases he : ∃ p ∈ primesIcc y b, (p : ℝ) = y
  · obtain ⟨p, hp, hpy⟩ := he
    have hs : primesIcc y b = insert p (primesIoc y b) := by
      ext q
      rw [mem_primesIcc hb, Finset.mem_insert, mem_primesIoc hb]
      constructor
      · intro hq
        by_cases hqp : q = p
        · exact Or.inl hqp
        · refine Or.inr ⟨hq.1, lt_of_le_of_ne hq.2.1 ?_, hq.2.2⟩
          intro hyq
          exact hqp (Nat.cast_injective (hyq.symm.trans hpy.symm))
      · rintro (rfl | hq)
        · exact (mem_primesIcc hb).1 hp
        · exact ⟨hq.1, hq.2.1.le, hq.2.2⟩
    have hn : p ∉ primesIoc y b := by
      intro h
      have hlt := ((mem_primesIoc hb).1 h).2.1
      simp [hpy] at hlt
    rw [ite_eq_left ⟨p, hp, hpy⟩, hs, Finset.sum_insert hn, hpy, add_comm]
  · have hs : primesIcc y b = primesIoc y b := by
      ext p
      rw [mem_primesIcc hb, mem_primesIoc hb]
      constructor
      · intro hp
        refine ⟨hp.1, lt_of_le_of_ne hp.2.1 ?_, hp.2.2⟩
        intro hyp
        exact he ⟨p, (mem_primesIcc hb).2 hp, hyp.symm⟩
      · intro hp
        exact ⟨hp.1, hp.2.1.le, hp.2.2⟩
    rw [ite_eq_right he, hs, add_zero]

theorem sum_primesIcc_inv_mul_log_le {y b : ℝ}
    (hy : primeErrorStart ≤ y) (hyb : y ≤ b) :
    ∑ p ∈ primesIcc y b, 1 / ((p : ℝ) * Real.log p) ≤ 5 / Real.log y := by
  classical
  have hy0 := wu569_start_pos hy
  have hyl := wu569_log_pos_of_start_le hy
  have hy1 : 1 ≤ y := by linarith [primeErrorStart_spec.1]
  have hc : 1 / (y * Real.log y) ≤ 1 / Real.log y := by
    apply one_div_le_one_div_of_le hyl
    nlinarith
  rw [sum_primesIcc_eq_sum_primesIoc_add (y := y) (wu569_start_pos (hy.trans hyb)).le
    (fun t : ℝ => 1 / (t * Real.log t))]
  have hsum := sum_primesIoc_inv_mul_log_le hy hyb
  have he : 5 / Real.log y = 4 / Real.log y + 1 / Real.log y := by ring
  rw [he]
  split_ifs
  · exact add_le_add hsum hc
  · exact add_le_add hsum (by positivity)

theorem sum_primesIcc_div_log_le {y b : ℝ}
    (hy : primeErrorStart ≤ y) (hb : primeErrorStart ≤ b) :
    ∑ p ∈ primesIcc y b, (p : ℝ) / Real.log p ≤ 2 * b ^ 2 / Real.log b ^ 2 := by
  have hb0 := wu569_start_pos hb
  have hbl := wu569_log_pos_of_start_le hb
  have hc : ((primesIcc y b).card : ℝ) ≤ primePi b := by
    rw [primePi, ← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset
      (fun p : ℕ => y ≤ (p : ℝ)) (Nat.primesLE ⌊b⌋₊))
  calc
    _ ≤ ∑ _p ∈ primesIcc y b, b / Real.log b := by
      apply Finset.sum_le_sum
      intro p hp
      have h := (mem_primesIcc hb0.le).1 hp
      exact div_log_mono (hy.trans h.2.1) h.2.2
    _ = ((primesIcc y b).card : ℝ) * (b / Real.log b) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ primePi b * (b / Real.log b) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (2 * (b / Real.log b)) * (b / Real.log b) :=
      mul_le_mul_of_nonneg_right (primePi_le_two_mul hb) (by positivity)
    _ = 2 * b ^ 2 / Real.log b ^ 2 := by ring

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FirstFeedbackWeightedKernel

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

noncomputable def firstFeedbackWeightedKernel (c u : ℝ) : ℝ := c / (u * (c - u))

theorem firstFeedbackWeightedKernel_integral {A B c : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hBc : B < c) :
    (∫ u in A..B, firstFeedbackWeightedKernel c u) =
      log (B * (c - A) / (A * (c - B))) := by
  have hB := hA.trans_le hAB
  have hcB : 0 < c - B := sub_pos.mpr hBc
  have hcA : 0 < c - A := by linarith
  have hi : IntervalIntegrable (fun u : ℝ => u⁻¹) volume A B := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    rw [uIcc_of_le hAB]
    intro u hu
    exact ne_of_gt (hA.trans_le hu.1)
  have hj : IntervalIntegrable (fun u : ℝ => (c - u)⁻¹) volume A B := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_const.sub continuousOn_id).inv₀
    rw [uIcc_of_le hAB]
    intro u hu
    exact ne_of_gt (sub_pos.mpr (hu.2.trans_lt hBc))
  calc
    _ = ∫ u in A..B, u⁻¹ + (c - u)⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hAB]
      intro u hu
      have hu0 := ne_of_gt (hA.trans_le hu.1)
      have hcu0 := ne_of_gt (sub_pos.mpr (hu.2.trans_lt hBc))
      dsimp [firstFeedbackWeightedKernel]
      field_simp
      ring
    _ = log (B / A) + log ((c - A) / (c - B)) := by
      rw [intervalIntegral.integral_add hi hj,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ => u⁻¹) c,
        integral_inv_of_pos hA hB, integral_inv_of_pos hcB hcA]
    _ = _ := by
      rw [← log_mul (ne_of_gt (div_pos hB hA)) (ne_of_gt (div_pos hcA hcB))]
      congr 1
      field_simp

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalEulerLogMoment

namespace Wu2008DoubleSieve.SecondFunctionalJointTail

open Set Filter MeasureTheory

open scoped Topology

theorem euler_log_moment :
    (∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t)) =
      -Real.eulerMascheroniConstant := by
  have hEq : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with s hs
    exact Complex.Gamma_eq_integral hs
  have h := (Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)).congr_of_eventuallyEq hEq
  have he := h.unique Complex.hasDerivAt_Gamma_one
  simp only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul] at he
  have ho := integral_complex_ofReal (f := fun t : ℝ => Real.log t * Real.exp (-t))
    (μ := volume.restrict (Ioi (0 : ℝ)))
  rw [ho] at he
  exact_mod_cast he

end Wu2008DoubleSieve.SecondFunctionalJointTail

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryParameters

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

def c2SExponent (ν ε : ℝ) : ℝ := max 0 ((1 - 10 * ν) / 9 - ε / 2)

def c2RExponent (ν ε : ℝ) : ℝ := (5 - 5 * ν) / 9 - ε - c2SExponent ν ε

theorem c2_exponent_bounds {ν ε : ℝ} (hε : 0 ≤ ε)
    (hεν : ε ≤ ν) (hν : ν ≤ 1 / 10) :
    0 ≤ c2RExponent ν ε ∧ 0 ≤ c2SExponent ν ε ∧
      c2RExponent ν ε + c2SExponent ν ε = (5 - 5 * ν) / 9 - ε ∧
      2 * c2RExponent ν ε + c2SExponent ν ε ≤ 1 - 3 * ε / 2 ∧
      5 * ν / 4 + 7 * c2RExponent ν ε / 4 + 2 * c2SExponent ν ε ≤
        1 - 3 * ε / 2 := by
  unfold c2RExponent c2SExponent
  by_cases hs : 0 ≤ (1 - 10 * ν) / 9 - ε / 2
  · rw [max_eq_right hs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [max_eq_left (by linarith : (1 - 10 * ν) / 9 - ε / 2 ≤ 0)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem c2SExponent_eq_zero_near_endpoint {ν ε : ℝ}
    (h : (1 - 10 * ν) / 9 ≤ ε / 2) :
    c2SExponent ν ε = 0 := by
  exact max_eq_left (sub_nonpos.mpr h)

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end
