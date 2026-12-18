import Mathlib
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter Asymptotics MeasureTheory
open scoped Topology

lemma b03cData (D : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hAE : AEStronglyMeasurable D (volume.restrict (Ioi 2)))
    (hD : ∀ x : ℝ, 2 ≤ x → |D x| ≤ C*(1+Real.log x)) :
    let f : ℝ → ℂ := (Ioi 2).indicator (fun x => (D x : ℂ))
    LocallyIntegrableOn f (Ioi 0) ∧
    (∀ r : ℝ, 0 < r → f =O[atTop] fun x => x^r) ∧
    (∀ r : ℝ, f =O[𝓝[>] 0] fun x => x^r) := by
  intro f
  have hae : AEStronglyMeasurable f volume := by
    apply (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable hAE
  have hb (x : ℝ) : ‖f x‖ ≤ C*(1+|x|) := by
    by_cases hx : 2 < x
    · rw [show f x = (D x : ℂ) from indicator_of_mem hx _, Complex.norm_real, Real.norm_eq_abs]
      have hl : Real.log x ≤ |x| := (Real.log_le_self (by linarith)).trans (by linarith [le_abs_self x])
      exact (hD x hx.le).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    · rw [show f x = 0 from indicator_of_notMem hx _]
      simp only [norm_zero]
      positivity
  have hlocal : LocallyIntegrableOn f (Ioi 0) := by
    have hc : Continuous (fun x : ℝ => C*(1+|x|)) := by fun_prop
    apply (hc.locallyIntegrable.locallyIntegrableOn (Ioi 0)).mono hae
    exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C*(1+|x|))] using hb x
  have hlog : f =O[atTop] Real.log := by
    apply isBigO_iff.mpr
    refine ⟨2*C, ?_⟩
    filter_upwards [eventually_ge_atTop (max (3 : ℝ) (Real.exp 1))] with x hx
    have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
    have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
    have hl1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (by positivity) hxe
    rw [show f x = (D x : ℂ) from indicator_of_mem (by linarith : 2 < x) _, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log x)]
    exact (hD x (by linarith)).trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hl1)])
  refine ⟨hlocal, fun r hr => hlog.trans (isLittleO_log_rpow_atTop hr).isBigO, ?_⟩
  intro r
  apply isBigO_iff.mpr
  refine ⟨0, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 2))] with x hx
  rw [show f x = 0 from indicator_of_notMem (not_lt.mpr hx.le) _, norm_zero, zero_mul]

lemma b03cCpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ)^(-s-1) = Complex.exp ((-s-1)*(Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1
  ring

lemma b03cMellinEq (D : ℝ → ℝ) (s : ℂ) :
    mellin ((Ioi 2).indicator (fun x => (D x : ℂ))) (-s) =
    ∫ x in Ioi (2 : ℝ), (D x : ℂ)*Complex.exp ((-s-1)*(Real.log x : ℂ)) := by
  have hs : Ioi (2 : ℝ) ⊆ Ioi (0 : ℝ) := by intro x hx; exact lt_trans (by norm_num : (0 : ℝ) < 2) hx
  rw [mellin]
  simp_rw [← indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [smul_eq_mul, b03cCpow x (lt_trans (by norm_num : (0 : ℝ) < 2) hx) s, mul_comm]

set_option maxHeartbeats 2000000 in
lemma b03cConverges (D : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hAE : AEStronglyMeasurable D (volume.restrict (Ioi 2)))
    (hD : ∀ x : ℝ, 2 ≤ x → |D x| ≤ C*(1+Real.log x)) (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (D x : ℂ)*Complex.exp ((-s-1)*(Real.log x : ℂ))) (Ioi 2) volume ∧
    DifferentiableAt ℂ (mellin ((Ioi 2).indicator (fun x => (D x : ℂ)))) (-s) := by
  have hd := b03cData D C hC hAE hD
  let f : ℝ → ℂ := (Ioi 2).indicator (fun x => (D x : ℂ))
  change LocallyIntegrableOn f (Ioi 0) ∧ _ at hd
  have ht : f =O[atTop] (fun x : ℝ => x^(-(-s.re/2))) := by
    simpa only [f, neg_div, neg_neg] using hd.2.1 (s.re/2) (by linarith)
  have hb : f =O[𝓝[>] 0] (fun x : ℝ => x^(-(-s.re-1))) := hd.2.2 _
  have hc : MellinConvergent f (-s) :=
    mellinConvergent_of_isBigO_rpow (a := -s.re/2) (b := -s.re-1)
      hd.1 ht (by simp only [Complex.neg_re]; linarith) hb (by simp only [Complex.neg_re]; linarith)
  have hdiff := mellin_differentiableAt_of_isBigO_rpow (a := -s.re/2) (b := -s.re-1)
    hd.1 ht (by simp only [Complex.neg_re]; linarith : (-s).re < -s.re/2) hb
    (by simp only [Complex.neg_re]; linarith : -s.re-1 < (-s).re)
  refine ⟨?_, hdiff⟩
  have hsub : Ioi (2 : ℝ) ⊆ Ioi (0 : ℝ) := by intro x hx; exact lt_trans (by norm_num : (0 : ℝ) < 2) hx
  unfold MellinConvergent f at hc
  simp_rw [← indicator_smul] at hc
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict_of_subset hsub] at hc
  change IntegrableOn (fun x : ℝ => (x : ℂ)^(-s-1) • (D x : ℂ)) (Ioi 2) volume at hc
  apply hc.congr_fun _ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [smul_eq_mul, b03cCpow x (lt_trans (by norm_num : (0 : ℝ) < 2) hx) s, mul_comm]

open MeasureTheory Set

lemma b03cEndpoint (D : ℝ → ℝ) (x M : ℝ) (hx : 2 ≤ x) (hM : 0 ≤ M)
    (hD : ∀ t ∈ Icc (2 : ℝ) x, |D t| ≤ M)
    (hi : IntervalIntegrable (fun t => D t/t) volume 2 x) :
    |D x*Real.log x - ∫ t in (2 : ℝ)..x, D t/t| ≤ 2*M*Real.log x := by
  have hxp : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 2 x :=
    intervalIntegral.intervalIntegrable_inv (fun t ht => ne_of_mem_of_not_mem ht
      (notMem_uIcc_of_lt (by norm_num : (0 : ℝ) < 2) hxp)) continuousOn_id
  have hmi : IntervalIntegrable (fun t : ℝ => M/t) volume 2 x := by
    simpa only [div_eq_mul_inv] using hinv.const_mul M
  have hb : |∫ t in (2 : ℝ)..x, D t/t| ≤ M*(Real.log x-Real.log 2) := by
    calc
      _ ≤ ∫ t in (2 : ℝ)..x, |D t/t| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun t => D t/t) (μ := volume) hx
      _ ≤ ∫ t in (2 : ℝ)..x, M/t := by
        apply intervalIntegral.integral_mono_on hx (by simpa only [Real.norm_eq_abs] using hi.norm) hmi
        intro t ht
        have htp : 0 < t := by linarith [ht.1]
        rw [abs_div, abs_of_pos htp]
        exact div_le_div_of_nonneg_right (hD t ht) htp.le
      _ = _ := by
        simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) hxp]
        change M*Real.log (x/2) = _
        rw [Real.log_div hxp.ne' (by norm_num)]
  calc
    _ ≤ |D x*Real.log x| + |∫ t in (2 : ℝ)..x, D t/t| := abs_sub _ _
    _ ≤ M*Real.log x + M*(Real.log x-Real.log 2) := by
      apply add_le_add _ hb
      rw [abs_mul, abs_of_nonneg hlog]
      exact mul_le_mul_of_nonneg_right (hD x ⟨hx, le_rfl⟩) hlog
    _ ≤ _ := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), mul_nonneg hM (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]

theorem Conjectures.TriangleLogSaving.B03c : (∀ (D : ℝ → ℝ) (C0 : ℝ),
  0 ≤ C0 →
  MeasureTheory.AEStronglyMeasurable D (MeasureTheory.volume.restrict (Set.Ioi 2)) →
  (∀ x : ℝ, 2 ≤ x → |D x| ≤ C0 * (1 + Real.log x)) →
  let G : ℂ → ℂ := fun s =>
    s * ∫ x in Set.Ioi (2 : ℝ),
      (D x : ℂ) * Complex.exp ((-s - 1) * (Real.log x : ℂ))
  (∀ s : ℂ, 0 < s.re →
    MeasureTheory.IntegrableOn
      (fun x : ℝ => (D x : ℂ) * Complex.exp ((-s - 1) * (Real.log x : ℂ)))
      (Set.Ioi 2) MeasureTheory.volume) ∧
  DifferentiableOn ℂ G {s : ℂ | 0 < s.re} ∧
  (∀ s : ℂ, 0 < s.re → Complex.exp (G s) ≠ 0) ∧
  (∀ (x M : ℝ), 2 ≤ x → 0 ≤ M →
    (∀ t ∈ Set.Icc (2 : ℝ) x, |D t| ≤ M) →
    IntervalIntegrable (fun t : ℝ => D t / t) MeasureTheory.volume 2 x →
    |D x * Real.log x - ∫ t in (2 : ℝ)..x, D t / t| ≤ 2 * M * Real.log x)) := by
  intro D C0 hC0 hAE hD G
  have hEq : G = fun s : ℂ => s * mellin ((Set.Ioi 2).indicator (fun x => (D x : ℂ))) (-s) := by
    funext s
    dsimp only [G]
    rw [b03cMellinEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (b03cConverges D C0 hC0 hAE hD s hs).1
  · rw [hEq]
    intro s hs
    have hm := (b03cConverges D C0 hC0 hAE hD s hs).2
    have hc : DifferentiableAt ℂ (fun z => mellin ((Set.Ioi 2).indicator (fun x => (D x : ℂ))) (-z)) s :=
      hm.comp s differentiableAt_id.neg
    exact (differentiableAt_id.mul hc).differentiableWithinAt
  · intro s _
    exact Complex.exp_ne_zero (G s)
  · intro x M hx hM hDx hi
    exact b03cEndpoint D x M hx hM hDx hi
