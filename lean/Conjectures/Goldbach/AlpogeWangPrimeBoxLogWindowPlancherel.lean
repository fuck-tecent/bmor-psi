import Mathlib

/-!
# Plancherel for a half-open sliding logarithmic window

Translate the indicator of the reflected interval for each atom
and convolve it with the continuous part. Repetitions are kept
in the finite sum. Endpoints are changed only after integration.

The distributional comparison uses the method of the Fourier test
function lemmas in LiLiuHypothesisSRefutation (e55f64b25, tonymtu,
following Leiming Fu and subfish-zhou) and the real Plancherel
section of R32S0LeFour/Upper06 (33f617a9a, chiyahoho, following
Elliot Glazer, Charlie Reams and contributors).
-/

open MeasureTheory FourierTransform Set
open scoped ContDiff SchwartzMap Convolution

namespace LogBoxFourier

private lemma pl_ae {f : ℝ → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (hm.toLp f) : Lp ℂ 2) := by
  have cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hi
  refine ae_eq_of_integral_contDiff_smul_eq cont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hc
  have cs : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let g : 𝓢(ℝ, ℂ) := cs.toSchwartzMap (by fun_prop)
  have flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; simp
  have test : (∫ t : ℝ, g t • 𝓕 f t) = ∫ t : ℝ, 𝓕 g t • f t := by
    have e := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) (e := 𝐞) (μ := volume) (ν := volume)
      (f := (g : ℝ → ℂ)) (g := f) Real.continuous_fourierChar
      (by fun_prop) g.integrable hi
    rw [flip] at e
    exact e.symm
  have dist := congrArg (fun D : 𝓢'(ℝ, ℂ) => D g)
    (Lp.fourier_toTemperedDistribution_eq (hm.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at dist
  simp only [Complex.real_smul]
  change (∫ x, g x • 𝓕 f x) = ∫ x, g x • (𝓕 (hm.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x
  rw [test, ← dist]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with t ht
  rw [ht]

private lemma l2_mass (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  have e := L2.inner_def (𝕜 := ℂ) u u
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at e
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  exact e.symm

private lemma pl {f : ℝ → ℂ} (hi : Integrable f) (hm : MemLp f 2) :
    Integrable (fun x => ‖𝓕 f x‖^2) ∧ (∫ x, ‖f x‖^2) = ∫ x, ‖𝓕 f x‖^2 := by
  have h := pl_ae hi hm
  have h' : MemLp (𝓕 f) 2 := (Lp.memLp _).ae_eq h.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm h'.aestronglyMeasurable).mp h', ?_⟩
  calc
    _ = ∫ x, ‖(hm.toLp f) x‖^2 :=
      integral_congr_ae (hm.coeFn_toLp.mono fun x hx => by simp only; rw [hx])
    _ = ∫ x, ‖(𝓕 (hm.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x‖^2 := by
      rw [l2_mass, l2_mass, Lp.norm_fourier_eq]
    _ = _ := integral_congr_ae (h.mono fun x hx => by simp only; rw [hx])

private noncomputable def osc (t y : ℝ) : ℂ :=
  Complex.exp (↑(-2*Real.pi*(t*y)) * Complex.I)

private noncomputable def box (b : ℝ) : ℝ → ℂ :=
  (Ico (-b) 0).indicator (fun _ => 1)

private lemma ft (f : ℝ → ℂ) (t : ℝ) :
    𝓕 f t = ∫ y, f y * osc t y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, mul_comm, osc, show -2*Real.pi*y*t = -2*Real.pi*(t*y) by ring]

private lemma unit_osc (t y : ℝ) : ‖osc t y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma osc_int {f : ℝ → ℂ} (h : Integrable f) (t : ℝ) :
    Integrable (fun x => f x * osc t x) := by
  refine h.norm.mono' (h.aestronglyMeasurable.mul
    (show Continuous (osc t) from by unfold osc; fun_prop).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, unit_osc, mul_one]

private lemma box_int (b : ℝ) : Integrable (box b) :=
  (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico

private lemma arc (x : ℝ) :
    ‖1 - Complex.exp (2 * (x : ℂ) * Complex.I)‖ = 2*|Real.sin x| := by
  have h : (1 - Complex.exp (2*(x:ℂ)*Complex.I))*Complex.I/2 =
      (Real.sin x : ℂ) * Complex.exp ((x:ℂ)*Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, div_mul_eq_mul_div,
      mul_right_comm _ Complex.I, sub_mul _ _ (Complex.exp ((x:ℂ)*Complex.I)), ← Complex.exp_add, ← Complex.exp_add,
      show -(x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 0 by ring, Complex.exp_zero,
      show (x:ℂ)*Complex.I + (x:ℂ)*Complex.I = 2*(x:ℂ)*Complex.I by ring]
  have hn := congrArg norm h
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at hn
  linarith

private lemma box_energy {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ‖𝓕 (box b) t‖^2 =
      if t = 0 then b^2 else (Real.sin (Real.pi*b*t)/(Real.pi*t))^2 := by
  let c := ↑(-2*Real.pi*t) * Complex.I
  have e : 𝓕 (box b) t = ∫ x in (-b)..0, Complex.exp (c * x) := by
    rw [ft, intervalIntegral.integral_of_le (by linarith : -b ≤ 0),
      ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ico (-b) 0
    · rw [box, indicator_of_mem hx, indicator_of_mem hx, one_mul, osc]
      congr 1
      unfold c
      push_cast
      ring
    · rw [box, indicator_of_notMem hx, zero_mul, indicator_of_notMem hx]
  rw [e]
  split_ifs with ht
  · subst t
    simp [c, intervalIntegral.integral_const, Complex.norm_real, sq_abs]
  · have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    have hd : c * ((-b:ℝ):ℂ) = 2 * ((Real.pi*b*t : ℝ):ℂ) * Complex.I := by
      unfold c
      push_cast
      ring
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      hd, norm_div, arc]
    have hn : ‖c‖ = 2 * |Real.pi*t| := by
      unfold c
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_assoc, abs_mul]
      norm_num
    rw [hn, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), div_pow, sq_abs, sq_abs, div_pow]

private lemma box_eval (b u y : ℝ) :
    box b (u-y) = if y ∈ Ioc u (u+b) then 1 else 0 := by
  have e : u-y ∈ Ico (-b) 0 ↔ y ∈ Ioc u (u+b) := by
    simp only [mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simp only [box, indicator, e]

private lemma translated (t z b : ℝ) (a : ℂ) :
    𝓕 (fun u => a * box b (u-z)) t = a * osc t z * 𝓕 (box b) t := by
  rw [ft, ft, ← integral_const_mul, ← integral_add_right_eq_self
      (fun u => a * box b (u-z) * osc t u) z]
  apply integral_congr_ae
  filter_upwards with u
  have h : osc t (u+z) = osc t u * osc t z := by
    unfold osc
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [add_sub_cancel_right, h]
  ring

private lemma square_integrable {f : ℝ → ℂ} (hf : Integrable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

end LogBoxFourier

open LogBoxFourier

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxLogWindowPlancherel : (by
  classical
  exact
    let phase := fun t : ℝ => Complex.exp (((-2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ) (ρ : ℝ → ℂ) (b : ℝ),
      0 ≤ b → MeasureTheory.Integrable ρ →
      let W := fun u : ℝ =>
        (∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => z i ∈ Set.Ioc u (u+b)), a i) -
          ∫ y in Set.Ioc u (u+b), ρ y
      let F := fun t : ℝ => (∑ i, a i*phase (t*z i)) - ∫ y : ℝ, ρ y*phase (t*y)
      let K := fun t : ℝ =>
        if t = 0 then b^2 else (Real.sin (Real.pi*b*t)/(Real.pi*t))^2
      MeasureTheory.Integrable (fun u => ‖W u‖^2) ∧
      MeasureTheory.Integrable (fun t => ‖F t‖^2*K t) ∧
      (∫ u : ℝ, ‖W u‖^2) = ∫ t : ℝ, ‖F t‖^2*K t) := by

  classical
  intro phase N z a ρ b hb hρ W F K
  let atom := fun i u => a i * box b (u-z i)
  let avg : ℝ → ℂ := ρ ⋆[ContinuousLinearMap.mul ℂ ℂ] box b
  have ha (i : Fin N) : Integrable (atom i) :=
    ((box_int b).comp_sub_right (z i)).const_mul _
  have hi : Integrable avg :=
    hρ.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (box_int b)
  have hsum : Integrable (fun u => ∑ i, atom i u) :=
    integrable_finsetSum _ (fun i _ => ha i)
  have hw : W = fun u => (∑ i, atom i u) - avg u := by
    funext u
    unfold W
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold atom
      rw [box_eval]
      split <;> simp
    · unfold avg
      rw [convolution_mul, ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with y
      rw [box_eval]
      by_cases h : y ∈ Ioc u (u+b) <;> simp [h]
  have hw₁ : Integrable W := hw.symm ▸ (show Integrable (fun u => (∑ i, atom i u) - avg u)
    from hsum.sub hi)
  have hw₂ : MemLp W 2 := by
    apply square_integrable hw₁ (C := (∑ i, ‖a i‖) + ∫ y, ‖ρ y‖)
    intro u
    unfold W
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
    · exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hρ.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _)))
  have hatom (t : ℝ) : 𝓕 (fun u => ∑ i, atom i u) t =
      (∑ i, a i * phase (t*z i)) * 𝓕 (box b) t := by
    rw [ft]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => osc_int (ha i) t)]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← ft]
    exact translated t (z i) b (a i)
  have spectral (t : ℝ) : 𝓕 W t = F t * 𝓕 (box b) t := by
    have hadd : 𝓕 W t = 𝓕 (fun u => ∑ i, atom i u) t - 𝓕 avg t := by
      rw [hw, ft, ft, ft]
      simp_rw [sub_mul]
      exact integral_sub (osc_int hsum t) (osc_int hi t)
    rw [hadd, hatom]
    unfold avg
    rw [Real.fourier_mul_convolution_eq hρ (box_int b), ft ρ, ← sub_mul]
    rfl
  have energy : (fun t => ‖F t‖^2*K t) = (fun t => ‖𝓕 W t‖^2) := by
    funext t
    rw [spectral, norm_mul, mul_pow, box_energy hb]
  rw [energy]
  exact ⟨(memLp_two_iff_integrable_sq_norm hw₁.aestronglyMeasurable).mp hw₂, pl hw₁ hw₂⟩
