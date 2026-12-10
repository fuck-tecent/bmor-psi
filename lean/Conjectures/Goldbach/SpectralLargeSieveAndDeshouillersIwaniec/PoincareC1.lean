import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ConformalGrad
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.PoincareSeries
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Unfolding
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.CosetBridge
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.TestSpace

/-!
# Poincare series are test functions (blueprint 3.13, gap_and_operator Lemma 2.4 (c, d))

* `dX_seed`, `dY_seed`: the first derivatives of the seed.
* `wgrad_seed_le`: the weighted gradient of the seed.
* `hasFDerivAt_lift_poinc`, `contDiffOn_lift_poinc`: term-by-term differentiation, C1.
* `gradPair_poinc`: the energy density of `poinc m s` against an invariant `v` is a coset sum.
* `isTest_poinc`.
* Unfolding readiness for `G = gradPair (seed m s) v`, `v` a test function:
  `summable_gradPair_seed`, `tsum_gradPair_seed_le`, `lintegral_gradPair_seed_lt_top`,
  `gradPair_seed_periodic`, `continuous_gradPair_seed`, `unfold_gradPair_seed`,
  `integral_gradPair_poinc`.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## 1. The seed on the complex plane -/

/-- The seed read on the complex plane: `(Im w)^s exp(2 pi i m w)`. -/
noncomputable def seedF (m : ℕ) (s : ℂ) (w : ℂ) : ℂ :=
  ((w.im : ℝ) : ℂ) ^ s * Complex.exp (2 * Real.pi * Complex.I * m * w)

theorem lift_seed_eq (m : ℕ) (s : ℂ) {w : ℂ} (hw : 0 < w.im) :
    lift (seed m s) w = seedF m s w := by
  show seed m s (UpperHalfPlane.ofComplex w) = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw, seed_eq]
  rfl

theorem seedF_coe (m : ℕ) (s : ℂ) (z : ℍ) : seedF m s (z : ℂ) = seed m s z := by
  rw [seed_eq]
  rfl

theorem lift_seed_eventuallyEq (m : ℕ) (s : ℂ) {w : ℂ} (hw : 0 < w.im) :
    lift (seed m s) =ᶠ[nhds w] seedF m s := by
  filter_upwards [isOpen_upper.mem_nhds hw] with x hx
  exact lift_seed_eq m s hx

theorem hasFDerivAt_seedF (m : ℕ) (s : ℂ) {w : ℂ} (hw : 0 < w.im) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (seedF m s) L w ∧ ∀ h : ℂ,
      L h = seedF m s w * (2 * Real.pi * Complex.I * m * h) +
        s / ((w.im : ℝ) : ℂ) * seedF m s w * ((h.im : ℝ) : ℂ) := by
  have hc : HasFDerivAt (fun x : ℂ => ((x.im : ℝ) : ℂ)) (Complex.ofRealCLM.comp Complex.imCLM) w :=
    (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt
  have hp := (Complex.hasStrictDerivAt_cpow_const (c := s)
    (Complex.ofReal_mem_slitPlane.2 hw)).hasDerivAt.comp_hasFDerivAt w hc
  have he := (((hasDerivAt_id' w).const_mul (2 * Real.pi * Complex.I * m : ℂ)).cexp).complexToReal_fderiv
  have hm := hp.mul he
  have hfe : seedF m s = ((fun u : ℂ => u ^ s) ∘ fun x : ℂ => ((x.im : ℝ) : ℂ)) *
      fun x => Complex.exp ((2 * Real.pi * Complex.I * m : ℂ) * x) := by
    funext x
    rfl
  rw [hfe]
  refine ⟨_, hm, fun h => ?_⟩
  have hy0 : ((w.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, Complex.ofRealCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply,
    Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  field_simp

theorem differentiableAt_lift_seed (m : ℕ) (s : ℂ) (z : ℍ) :
    DifferentiableAt ℝ (lift (seed m s)) (z : ℂ) := by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_seedF m s (coe_mem_upper z)
  exact (hL.congr_of_eventuallyEq (lift_seed_eventuallyEq m s (coe_mem_upper z))).differentiableAt

theorem fderiv_lift_seed_apply (m : ℕ) (s : ℂ) (z : ℍ) (h : ℂ) :
    fderiv ℝ (lift (seed m s)) (z : ℂ) h =
      seed m s z * (2 * Real.pi * Complex.I * m * h) +
        s / (z.im : ℂ) * seed m s z * ((h.im : ℝ) : ℂ) := by
  obtain ⟨L, hL, hLa⟩ := hasFDerivAt_seedF m s (coe_mem_upper z)
  rw [(lift_seed_eventuallyEq m s (coe_mem_upper z)).fderiv_eq, hL.fderiv, hLa, seedF_coe]
  rfl

theorem dX_seed (m : ℕ) (s : ℂ) (z : ℍ) :
    dX (seed m s) z = 2 * Real.pi * Complex.I * m * seed m s z := by
  unfold dX
  rw [fderiv_lift_seed_apply]
  simp only [Complex.one_im, Complex.ofReal_zero, mul_zero, add_zero, mul_one]
  ring

theorem dY_seed (m : ℕ) (s : ℂ) (z : ℍ) :
    dY (seed m s) z = (s / (z.im : ℂ) - 2 * Real.pi * m) * seed m s z := by
  unfold dY
  rw [fderiv_lift_seed_apply]
  simp only [Complex.I_im, Complex.ofReal_one, mul_one]
  linear_combination (2 * (Real.pi : ℂ) * m * seed m s z) * Complex.I_mul_I

theorem contDiffOn_lift_seed (m : ℕ) (s : ℂ) :
    ContDiffOn ℝ 1 (lift (seed m s)) {w : ℂ | 0 < w.im} := by
  have hc : ContDiffOn ℂ 1 (fun u : ℂ => u ^ s) Complex.slitPlane :=
    DifferentiableOn.contDiffOn (fun u hu =>
      (Complex.hasStrictDerivAt_cpow_const (c := s) hu).hasDerivAt.differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane
  have hi : ContDiff ℝ 1 (fun w : ℂ => ((w.im : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.comp Complex.imCLM).contDiff
  have hp : ContDiffOn ℝ 1 (fun w : ℂ => ((w.im : ℝ) : ℂ) ^ s) {w : ℂ | 0 < w.im} :=
    (hc.restrict_scalars ℝ).comp hi.contDiffOn (fun w hw => Complex.ofReal_mem_slitPlane.2 hw)
  have he0 : ContDiff ℂ 1 (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * m * w)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have he : ContDiff ℝ 1 (fun w : ℂ => Complex.exp (2 * Real.pi * Complex.I * m * w)) :=
    he0.restrict_scalars ℝ
  have h1 : ContDiffOn ℝ 1 (seedF m s) {w : ℂ | 0 < w.im} := hp.mul he.contDiffOn
  exact h1.congr (fun w hw => lift_seed_eq m s hw)

/-! ## 2. Weighted gradient of the seed -/

theorem norm_two_pi_I_m (m : ℕ) :
    ‖(2 * Real.pi * Complex.I * m : ℂ)‖ = 2 * Real.pi * m := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

theorem norm_seed_succ (m : ℕ) (s : ℂ) (w : ℍ) :
    ‖seed m (s + 1) w‖ = w.im * ‖seed m s w‖ := by
  rw [norm_seed, norm_seed, Complex.add_re, Complex.one_re, Real.rpow_add_one w.im_pos.ne']
  ring

theorem norm_wdX_seed (m : ℕ) (s : ℂ) (w : ℍ) :
    ‖(w.im : ℂ) * dX (seed m s) w‖ = 2 * Real.pi * m * (w.im * ‖seed m s w‖) := by
  rw [dX_seed, norm_mul, norm_mul, norm_two_pi_I_m, Complex.norm_real,
    Real.norm_of_nonneg w.im_pos.le]
  ring

theorem norm_wdY_seed_le (m : ℕ) (s : ℂ) (w : ℍ) :
    ‖(w.im : ℂ) * dY (seed m s) w‖ ≤ ‖s‖ * ‖seed m s w‖ + 2 * Real.pi * m * (w.im * ‖seed m s w‖) := by
  have hy0 : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 w.im_pos.ne'
  have e : (w.im : ℂ) * ((s / (w.im : ℂ) - 2 * Real.pi * m) * seed m s w) =
      (s - ((2 * Real.pi * m * w.im : ℝ) : ℂ)) * seed m s w := by
    push_cast
    field_simp
  have hK : 0 ≤ 2 * Real.pi * m * w.im :=
    mul_nonneg (by positivity) w.im_pos.le
  have h1 : ‖s - ((2 * Real.pi * m * w.im : ℝ) : ℂ)‖ ≤ ‖s‖ + 2 * Real.pi * m * w.im := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hK]
  rw [dY_seed, e, norm_mul]
  calc ‖s - ((2 * Real.pi * m * w.im : ℝ) : ℂ)‖ * ‖seed m s w‖
      ≤ (‖s‖ + 2 * Real.pi * m * w.im) * ‖seed m s w‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

/-- Blueprint statement (gap_and_operator Lemma 2.4 (a)). -/
theorem wgrad_seed_le (m : ℕ) (s : ℂ) (z : ℍ) :
    ‖(z.im : ℂ) * dX (seed m s) z‖ ≤ (‖s‖ + 2) * z.im ^ s.re * Real.exp (-(Real.pi * m) * z.im) ∧
    ‖(z.im : ℂ) * dY (seed m s) z‖ ≤ (‖s‖ + 2) * z.im ^ s.re * Real.exp (-(Real.pi * m) * z.im) := by
  set y := z.im with hy
  have hy0 : 0 < y := z.im_pos
  set u : ℝ := Real.pi * m * y with hu
  have hu0 : 0 ≤ u := by positivity
  set E : ℝ := Real.exp (-(Real.pi * m) * y) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEu : Real.exp u * E = 1 := by
    rw [hE, ← Real.exp_add]
    have : u + -(Real.pi * m) * y = 0 := by rw [hu]; ring
    rw [this, Real.exp_zero]
  have huE : u * E ≤ 1 := by
    have h := Real.add_one_le_exp u
    nlinarith
  have hE1 : E ≤ 1 := by
    have h := Real.add_one_le_exp u
    nlinarith
  have hE2 : Real.exp (-(2 * Real.pi * m) * y) = E * E := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  set P : ℝ := y ^ s.re with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hy0.le _
  have hseed : ‖seed m s z‖ = P * (E * E) := by
    rw [norm_seed, ← hy, hE2]
  have hPE : 0 ≤ P * E := mul_nonneg hP0 hE0.le
  have hA : 2 * Real.pi * m * (y * ‖seed m s z‖) ≤ 2 * (P * E) := by
    rw [hseed]
    have : 2 * Real.pi * m * (y * (P * (E * E))) = 2 * (u * E) * (P * E) := by rw [hu]; ring
    rw [this]
    nlinarith
  have hB : ‖s‖ * ‖seed m s z‖ ≤ ‖s‖ * (P * E) := by
    rw [hseed]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    nlinarith
  have hsn := norm_nonneg s
  have hfinal : ‖s‖ * (P * E) + 2 * (P * E) = (‖s‖ + 2) * P * E := by ring
  constructor
  · rw [norm_wdX_seed]
    nlinarith
  · have h := norm_wdY_seed_le m s z
    nlinarith

/-- The majorant `|s| |seed m s| + 2 pi m |seed m (s+1)|` of the weighted gradient. -/
noncomputable def Mj (m : ℕ) (s : ℂ) (w : ℍ) : ℝ :=
  ‖s‖ * ‖seed m s w‖ + 2 * Real.pi * m * ‖seed m (s + 1) w‖

theorem Mj_nonneg (m : ℕ) (s : ℂ) (w : ℍ) : 0 ≤ Mj m s w := by
  unfold Mj
  positivity

theorem wgrad_Mj (m : ℕ) (s : ℂ) (w : ℍ) :
    ‖(w.im : ℂ) * dX (seed m s) w‖ ≤ Mj m s w ∧ ‖(w.im : ℂ) * dY (seed m s) w‖ ≤ Mj m s w := by
  unfold Mj
  rw [norm_seed_succ]
  have h0 : 0 ≤ ‖s‖ * ‖seed m s w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨?_, norm_wdY_seed_le m s w⟩
  rw [norm_wdX_seed]
  linarith

theorem Mj_le_box (m : ℕ) (s : ℂ) (w : ℍ) :
    Mj m s w ≤ (‖s‖ + 1) * (w.im ^ s.re * (1 + 2 * Real.pi * m * w.im)) := by
  unfold Mj
  rw [norm_seed_succ]
  have hy := w.im_pos
  set P : ℝ := w.im ^ s.re
  have hP0 : 0 ≤ P := Real.rpow_nonneg hy.le _
  have hq : ‖seed m s w‖ ≤ P := by
    rw [norm_seed]
    have : Real.exp (-(2 * Real.pi * m) * w.im) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 2 * Real.pi * m * w.im := mul_nonneg (by positivity) hy.le
      linarith
    calc w.im ^ s.re * Real.exp (-(2 * Real.pi * m) * w.im) ≤ w.im ^ s.re * 1 :=
          mul_le_mul_of_nonneg_left this hP0
      _ = P := mul_one _
  set K : ℝ := 2 * Real.pi * m
  have hK : 0 ≤ K := by positivity
  set n : ℝ := ‖s‖
  have hn : 0 ≤ n := norm_nonneg _
  have h1 : n * ‖seed m s w‖ ≤ n * P := mul_le_mul_of_nonneg_left hq hn
  have hKy : 0 ≤ K * w.im := mul_nonneg hK hy.le
  have h2 : K * (w.im * ‖seed m s w‖) ≤ K * w.im * P := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hq hKy
  have h3 : 0 ≤ K * w.im * P := mul_nonneg hKy hP0
  have h4 : 0 ≤ n * (K * w.im * P) := mul_nonneg hn h3
  nlinarith

/-! ## 3. Derivative of one term -/

theorem norm_clm_le (L : ℂ →L[ℝ] ℂ) : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) (fun h => ?_)
  rw [clm_apply_eq L h]
  calc ‖(h.re : ℂ) * L 1 + (h.im : ℂ) * L Complex.I‖
      ≤ ‖(h.re : ℂ) * L 1‖ + ‖(h.im : ℂ) * L Complex.I‖ := norm_add_le _ _
    _ = |h.re| * ‖L 1‖ + |h.im| * ‖L Complex.I‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ ‖h‖ * ‖L 1‖ + ‖h‖ * ‖L Complex.I‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm h) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm h) (norm_nonneg _))
    _ = (‖L 1‖ + ‖L Complex.I‖) * ‖h‖ := by ring

theorem norm_mobD_mul (g : SL(2, ℤ)) (z : ℍ) : ‖mobD g z‖ * z.im = (g • z).im := by
  have h := im_smul_sq g z
  have hsq : (‖mobD g z‖ * z.im) ^ 2 = (g • z).im ^ 2 := by
    rw [h, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact (pow_left_inj₀ (mul_nonneg (norm_nonneg _) z.im_pos.le) (g • z).im_pos.le
    two_ne_zero).1 hsq

theorem norm_fderiv_term_le (m : ℕ) (s : ℂ) (g : SL(2, ℤ)) (z : ℍ) :
    ‖fderiv ℝ (lift (fun w => seed m s (g • w))) (z : ℂ)‖ * z.im ≤ 2 * Mj m s (g • z) := by
  have hd := differentiableAt_lift_seed m s (g • z)
  have hF := hasFDerivAt_lift_comp_smul g hd.hasFDerivAt
  rw [hF.fderiv]
  set L := fderiv ℝ (lift (seed m s)) ((g • z : ℍ) : ℂ) with hLdef
  have h1 : ‖L.comp (mobD g z • (1 : ℂ →L[ℝ] ℂ))‖ ≤ ‖L‖ * ‖mobD g z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, smul_eq_mul]
    calc ‖L (mobD g z * h)‖ ≤ ‖L‖ * ‖mobD g z * h‖ := L.le_opNorm _
      _ = ‖L‖ * ‖mobD g z‖ * ‖h‖ := by rw [norm_mul]; ring
  have h2 : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := norm_clm_le L
  have h3 := norm_mobD_mul g z
  have hgy := (g • z).im_pos
  have hX : ‖((g • z).im : ℂ) * dX (seed m s) (g • z)‖ = (g • z).im * ‖L 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgy.le]
    rfl
  have hY : ‖((g • z).im : ℂ) * dY (seed m s) (g • z)‖ = (g • z).im * ‖L Complex.I‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgy.le]
    rfl
  obtain ⟨hXb, hYb⟩ := wgrad_Mj m s (g • z)
  calc ‖L.comp (mobD g z • (1 : ℂ →L[ℝ] ℂ))‖ * z.im ≤ ‖L‖ * ‖mobD g z‖ * z.im :=
        mul_le_mul_of_nonneg_right h1 z.im_pos.le
    _ = ‖L‖ * (g • z).im := by rw [mul_assoc, h3]
    _ ≤ (‖L 1‖ + ‖L Complex.I‖) * (g • z).im := mul_le_mul_of_nonneg_right h2 hgy.le
    _ = (g • z).im * ‖L 1‖ + (g • z).im * ‖L Complex.I‖ := by ring
    _ ≤ 2 * Mj m s (g • z) := by rw [← hX, ← hY]; linarith

theorem norm_fderiv_term_le' (m : ℕ) (s : ℂ) (r : CosetIdx) (z : ℍ) :
    ‖fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) (z : ℂ)‖ ≤
      2 / z.im * Mj m s (r.out⁻¹ • z) := by
  have h := norm_fderiv_term_le m s (cosetRep r) z
  rw [cosetRep_smul] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ z.im_pos]
  exact h

theorem differentiableAt_term (m : ℕ) (s : ℂ) (r : CosetIdx) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℝ (lift (fun w => seed m s (cosetRep r • w))) w :=
  differentiableAt_lift_comp_smul (cosetRep r) (z := ⟨w, hw⟩) (differentiableAt_lift_seed m s _)

theorem contDiffOn_term (m : ℕ) (s : ℂ) (r : CosetIdx) :
    ContDiffOn ℝ 1 (lift (fun w => seed m s (cosetRep r • w))) {w : ℂ | 0 < w.im} :=
  contDiffOn_lift_comp_smul (cosetRep r) (contDiffOn_lift_seed m s)

theorem lift_poinc_eq (m : ℕ) (s : ℂ) :
    lift (poinc m s) = fun w => ∑' r : CosetIdx, lift (fun w => seed m s (cosetRep r • w)) w := by
  funext w
  show poinc m s _ = ∑' r : CosetIdx, seed m s (cosetRep r • _)
  rw [poinc_eq_tsum]
  simp only [cosetRep_smul]

theorem summable_term_at {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable (fun r : CosetIdx => lift (fun w => seed m s (cosetRep r • w)) (z : ℂ)) := by
  have e : ∀ r : CosetIdx, lift (fun w => seed m s (cosetRep r • w)) (z : ℂ) =
      seed m s (r.out⁻¹ • z) := by
    intro r
    show seed m s (cosetRep r • UpperHalfPlane.ofComplex (z : ℂ)) = _
    rw [UpperHalfPlane.ofComplex_apply, cosetRep_smul]
  simp only [e]
  exact (summable_norm_seed hm hs z).of_norm

/-! ## 4. Coset sums of the majorant -/

theorem Mj_coset {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    ∃ C : ℝ, ∀ z : ℍ, Summable (fun r : CosetIdx => Mj m s (r.out⁻¹ • z)) ∧
      ∑' r : CosetIdx, Mj m s (r.out⁻¹ • z) ≤ C := by
  obtain ⟨B, hB⟩ := poinc_bdd hm (σ₀ := s.re) (σ₁ := s.re + 1) hs
  have hs1 : 1 < (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  refine ⟨‖s‖ * B + 2 * Real.pi * m * B, fun z => ?_⟩
  have S0 := summable_norm_seed hm hs z
  have S1 := summable_norm_seed hm hs1 z
  have hsum := (S0.mul_left ‖s‖).add (S1.mul_left (2 * Real.pi * m))
  refine ⟨hsum, ?_⟩
  have b0 := (hB s le_rfl (by linarith) z).2
  have b1 := (hB (s + 1) (by rw [Complex.add_re, Complex.one_re]; linarith)
    (by rw [Complex.add_re, Complex.one_re]) z).2
  unfold Mj
  rw [(S0.mul_left ‖s‖).tsum_add (S1.mul_left (2 * Real.pi * m)), tsum_mul_left, tsum_mul_left]
  have hK : 0 ≤ 2 * Real.pi * m := by positivity
  have := mul_le_mul_of_nonneg_left b0 (norm_nonneg s)
  have := mul_le_mul_of_nonneg_left b1 hK
  linarith

theorem summable_Mj {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable (fun r : CosetIdx => Mj m s (r.out⁻¹ • z)) := by
  obtain ⟨C, hC⟩ := Mj_coset hm hs
  exact (hC z).1

theorem summable_fderiv_term {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable (fun r : CosetIdx => fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) (z : ℂ)) :=
  Summable.of_norm_bounded ((summable_Mj hm hs z).mul_left (2 / z.im))
    (fun r => norm_fderiv_term_le' m s r z)

/-! ## 5. Boxes -/

theorem box_deriv {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (z0 : ℍ) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (z0 : ℂ) ∈ U ∧ U ⊆ {w : ℂ | 0 < w.im} ∧
      ∃ u : CosetIdx → ℝ, Summable u ∧ ∀ (r : CosetIdx), ∀ w ∈ U,
        ‖fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) w‖ ≤ u r := by
  have _hm := hm
  set a : ℝ := z0.im / 2 with ha
  set A : ℝ := |z0.re| + z0.im + 1 with hA
  have hz := z0.im_pos
  have ha0 : 0 < a := by positivity
  obtain ⟨u, hu, hub⟩ := box_majorant_deriv (σ := s.re) (a := a) (A := A)
    (B := 2 * Real.pi * m) hs ha0 (by positivity)
  let U : Set ℂ := {w : ℂ | -A < w.re} ∩ {w : ℂ | w.re < A} ∩ {w : ℂ | a < w.im} ∩
    {w : ℂ | w.im < A}
  have hUo : IsOpen U :=
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUc : Convex ℝ U :=
    (((convex_halfSpace_re_gt (-A)).inter (convex_halfSpace_re_lt A)).inter
      (convex_halfSpace_im_gt a)).inter (convex_halfSpace_im_lt A)
  have hre : (z0 : ℂ).re = z0.re := rfl
  have him : (z0 : ℂ).im = z0.im := rfl
  have hmem : (z0 : ℂ) ∈ U := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show -A < (z0 : ℂ).re
      rw [hre]
      linarith [neg_abs_le z0.re]
    · show (z0 : ℂ).re < A
      rw [hre]
      linarith [le_abs_self z0.re]
    · show a < (z0 : ℂ).im
      rw [him]
      linarith
    · show (z0 : ℂ).im < A
      rw [him]
      linarith [abs_nonneg z0.re]
  have hsub : U ⊆ {w : ℂ | 0 < w.im} := fun w hw => by
    have : a < w.im := hw.1.2
    show 0 < w.im
    linarith
  refine ⟨U, hUo, hUc.isPreconnected, hmem, hsub, fun r => 2 * (‖s‖ + 1) * u r,
    hu.mul_left _, fun r w hw => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
  have h1' : -A < w.re := h1
  have h2' : w.re < A := h2
  have h3' : a < w.im := h3
  have h4' : w.im < A := h4
  have hw0 : 0 < w.im := by linarith
  let zw : ℍ := ⟨w, hw0⟩
  have hzre : zw.re = w.re := rfl
  have hzim : zw.im = w.im := rfl
  have hb := hub r zw (by rw [hzre]; exact abs_le.2 ⟨h1'.le, h2'.le⟩) (by rw [hzim]; exact h3'.le)
    (by rw [hzim]; exact h4'.le)
  have hn := norm_fderiv_term_le m s (cosetRep r) zw
  have hM := Mj_le_box m s (cosetRep r • zw)
  rw [cosetRep_smul] at hn hM
  have hy : 0 < zw.im := zw.im_pos
  set t := (r.out⁻¹ • zw).im
  have hq : t ^ s.re * (1 + 2 * Real.pi * m * t) ≤ u r * zw.im := by
    rwa [div_le_iff₀ hy] at hb
  have hn' : ‖fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) w‖ * zw.im ≤
      2 * Mj m s (r.out⁻¹ • zw) := hn
  have hs0 : 0 ≤ ‖s‖ + 1 := by positivity
  have key : ‖fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) w‖ * zw.im ≤
      (2 * (‖s‖ + 1) * u r) * zw.im := by
    calc _ ≤ 2 * Mj m s (r.out⁻¹ • zw) := hn'
      _ ≤ 2 * ((‖s‖ + 1) * (t ^ s.re * (1 + 2 * Real.pi * m * t))) := by linarith
      _ ≤ 2 * ((‖s‖ + 1) * (u r * zw.im)) := by
          have := mul_le_mul_of_nonneg_left hq hs0
          linarith
      _ = (2 * (‖s‖ + 1) * u r) * zw.im := by ring
  exact le_of_mul_le_mul_right key hy

/-! ## 6. Term-by-term differentiation and C1 -/

theorem hasFDerivAt_lift_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    HasFDerivAt (lift (poinc m s))
      (∑' r : CosetIdx, fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) (z : ℂ)) (z : ℂ) := by
  obtain ⟨U, hUo, hUc, hz0, hsub, u, hu, hb⟩ := box_deriv hm hs z
  rw [lift_poinc_eq]
  exact hasFDerivAt_tsum_of_isPreconnected hu hUo hUc
    (fun r w hw => (differentiableAt_term m s r (hsub hw)).hasFDerivAt) hb hz0
    (summable_term_at hm hs z) hz0

theorem contDiffOn_lift_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    ContDiffOn ℝ 1 (lift (poinc m s)) {w : ℂ | 0 < w.im} := by
  intro w hw
  let z : ℍ := ⟨w, hw⟩
  obtain ⟨U, hUo, hUc, hz0, hsub, u, hu, hb⟩ := box_deriv hm hs z
  apply ContDiffAt.contDiffWithinAt
  rw [contDiffAt_one_iff]
  refine ⟨fun x => ∑' r : CosetIdx, fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) x, U,
    hUo.mem_nhds hz0, ?_, fun x hx => ?_⟩
  · exact continuousOn_tsum (fun r => ((contDiffOn_term m s r).continuousOn_fderiv_of_isOpen
      isOpen_upper le_rfl).mono hsub) hu hb
  · rw [lift_poinc_eq]
    exact hasFDerivAt_tsum_of_isPreconnected hu hUo hUc
      (fun r w hw => (differentiableAt_term m s r (hsub hw)).hasFDerivAt) hb hz0
      (summable_term_at hm hs z) hx

theorem fderiv_lift_poinc_apply {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (z : ℍ) (h : ℂ) :
    fderiv ℝ (lift (poinc m s)) (z : ℂ) h =
      ∑' r : CosetIdx, fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) (z : ℂ) h := by
  rw [(hasFDerivAt_lift_poinc hm hs z).fderiv]
  exact (ContinuousLinearMap.apply ℝ ℂ h).map_tsum (summable_fderiv_term hm hs z)

/-! ## 7. The energy density as a coset sum -/

theorem gradPair_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ} (hv : IsModInv v)
    {z : ℍ} (hvd : ∀ g : SL(2, ℤ), DifferentiableAt ℝ (lift v) ((g • z : ℍ) : ℂ)) :
    gradPair (poinc m s) v z = ∑' r : CosetIdx, gradPair (seed m s) v (cosetRep r • z) := by
  have hL := summable_fderiv_term hm hs z
  have hXs : Summable (fun r : CosetIdx => dX (fun w => seed m s (cosetRep r • w)) z) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).summable hL
  have hYs : Summable (fun r : CosetIdx => dY (fun w => seed m s (cosetRep r • w)) z) :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).summable hL
  have hX : dX (poinc m s) z = ∑' r : CosetIdx, dX (fun w => seed m s (cosetRep r • w)) z :=
    fderiv_lift_poinc_apply hm hs z 1
  have hY : dY (poinc m s) z = ∑' r : CosetIdx, dY (fun w => seed m s (cosetRep r • w)) z :=
    fderiv_lift_poinc_apply hm hs z Complex.I
  have hterm : ∀ r : CosetIdx, gradPair (fun w => seed m s (cosetRep r • w)) v z =
      gradPair (seed m s) v (cosetRep r • z) := fun r =>
    gradPair_comp_smul_inv (cosetRep r) hv (differentiableAt_lift_seed m s _) (hvd _)
  rw [← tsum_congr hterm]
  unfold gradPair
  rw [hX, hY, ← tsum_mul_right, ← tsum_mul_right,
    ← (hXs.mul_right _).tsum_add (hYs.mul_right _), ← tsum_mul_left]

/-! ## 8. Poincare series are test functions -/

theorem wgrad_poinc_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    ∃ C : ℝ, ∀ (z : ℍ) (h : ℂ), ‖h‖ ≤ 1 →
      ‖(z.im : ℂ) * fderiv ℝ (lift (poinc m s)) (z : ℂ) h‖ ≤ C := by
  obtain ⟨C, hC⟩ := Mj_coset hm hs
  refine ⟨2 * C, fun z h hh => ?_⟩
  obtain ⟨hMs, hMle⟩ := hC z
  have hy := z.im_pos
  set L := fun r : CosetIdx => fderiv ℝ (lift (fun w => seed m s (cosetRep r • w))) (z : ℂ)
  have hbd : ∀ r, ‖L r h‖ ≤ 2 / z.im * Mj m s (r.out⁻¹ • z) := fun r =>
    calc ‖L r h‖ ≤ ‖L r‖ * ‖h‖ := (L r).le_opNorm h
      _ ≤ ‖L r‖ * 1 := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = ‖L r‖ := mul_one _
      _ ≤ _ := norm_fderiv_term_le' m s r z
  have hS2 := hMs.mul_left (2 / z.im)
  have hSn : Summable (fun r => ‖L r h‖) :=
    Summable.of_nonneg_of_le (fun r => norm_nonneg _) hbd hS2
  rw [fderiv_lift_poinc_apply hm hs z h, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hy.le]
  have h1 : ‖∑' r : CosetIdx, L r h‖ ≤ ∑' r : CosetIdx, ‖L r h‖ := norm_tsum_le_tsum_norm hSn
  have h2 : ∑' r : CosetIdx, ‖L r h‖ ≤ ∑' r : CosetIdx, 2 / z.im * Mj m s (r.out⁻¹ • z) :=
    hSn.tsum_le_tsum hbd hS2
  rw [tsum_mul_left] at h2
  have h3 : z.im * (2 / z.im * ∑' r : CosetIdx, Mj m s (r.out⁻¹ • z)) =
      2 * ∑' r : CosetIdx, Mj m s (r.out⁻¹ • z) := by
    field_simp
  calc z.im * ‖∑' r : CosetIdx, L r h‖ ≤ z.im * (2 / z.im * ∑' r : CosetIdx, Mj m s (r.out⁻¹ • z)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hy.le
    _ = 2 * ∑' r : CosetIdx, Mj m s (r.out⁻¹ • z) := h3
    _ ≤ 2 * C := by linarith

theorem isTest_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) : IsTest (poinc m s) where
  inv := poinc_isModInv m s
  c1 := contDiffOn_lift_poinc hm hs
  bdd := by
    obtain ⟨B, hB⟩ := poinc_bdd hm (σ₀ := s.re) (σ₁ := s.re) hs
    exact ⟨B, fun z => (hB s le_rfl le_rfl z).1⟩
  bddGrad := by
    obtain ⟨C, hC⟩ := wgrad_poinc_le hm hs
    refine ⟨C, fun z => ⟨hC z 1 (by simp), hC z Complex.I (by simp)⟩⟩

/-! ## 9. Unfolding readiness for `gradPair (seed m s) v` -/

theorem norm_gradPair_le (a b : ℍ → ℂ) (z : ℍ) :
    ‖gradPair a b z‖ ≤ ‖(z.im : ℂ) * dX a z‖ * ‖(z.im : ℂ) * dX b z‖ +
      ‖(z.im : ℂ) * dY a z‖ * ‖(z.im : ℂ) * dY b z‖ := by
  have e : gradPair a b z = ((z.im : ℂ) * dX a z) * conj ((z.im : ℂ) * dX b z) +
      ((z.im : ℂ) * dY a z) * conj ((z.im : ℂ) * dY b z) := by
    unfold gradPair
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj, le_refl]

theorem norm_gradPair_seed_le (m : ℕ) (s : ℂ) {v : ℍ → ℂ} (hv : IsTest v) :
    ∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ w : ℍ, ‖gradPair (seed m s) v w‖ ≤ 2 * Bv * Mj m s w := by
  obtain ⟨B, hB⟩ := hv.bddGrad
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB UpperHalfPlane.I).1
  refine ⟨B, hB0, fun w => ?_⟩
  obtain ⟨hX, hY⟩ := wgrad_Mj m s w
  obtain ⟨hXv, hYv⟩ := hB w
  have hM := Mj_nonneg m s w
  refine (norm_gradPair_le _ _ w).trans ?_
  have t1 := mul_le_mul hX hXv (norm_nonneg _) hM
  have t2 := mul_le_mul hY hYv (norm_nonneg _) hM
  linarith

theorem summable_gradPair_seed {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ}
    (hv : IsTest v) (z : ℍ) :
    Summable (fun r : CosetIdx => ‖gradPair (seed m s) v (cosetRep r • z)‖) := by
  obtain ⟨Bv, -, hBv⟩ := norm_gradPair_seed_le m s hv
  refine Summable.of_nonneg_of_le (fun r => norm_nonneg _) (fun r => ?_)
    ((summable_Mj hm hs z).mul_left (2 * Bv))
  rw [cosetRep_smul]
  exact hBv _

theorem tsum_gradPair_seed_le {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ}
    (hv : IsTest v) :
    ∃ C : ℝ, ∀ z : ℍ, ∑' r : CosetIdx, ‖gradPair (seed m s) v (cosetRep r • z)‖ ≤ C := by
  obtain ⟨Bv, hBv0, hBv⟩ := norm_gradPair_seed_le m s hv
  obtain ⟨C, hC⟩ := Mj_coset hm hs
  refine ⟨2 * Bv * C, fun z => ?_⟩
  obtain ⟨hMs, hMle⟩ := hC z
  calc ∑' r : CosetIdx, ‖gradPair (seed m s) v (cosetRep r • z)‖
      ≤ ∑' r : CosetIdx, 2 * Bv * Mj m s (r.out⁻¹ • z) :=
        (summable_gradPair_seed hm hs hv z).tsum_le_tsum
          (fun r => by rw [cosetRep_smul]; exact hBv _) (hMs.mul_left _)
    _ = 2 * Bv * ∑' r : CosetIdx, Mj m s (r.out⁻¹ • z) := tsum_mul_left
    _ ≤ 2 * Bv * C := mul_le_mul_of_nonneg_left hMle (by positivity)

theorem lintegral_gradPair_seed_lt_top {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ}
    (hv : IsTest v) :
    ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖gradPair (seed m s) v (r.out⁻¹ • z)‖ₑ < ⊤ := by
  obtain ⟨C, hC⟩ := tsum_gradPair_seed_le hm hs hv
  have hpt : ∀ z : ℍ, ∑' r : CosetIdx, ‖gradPair (seed m s) v (r.out⁻¹ • z)‖ₑ ≤
      ENNReal.ofReal C := by
    intro z
    have hS := summable_gradPair_seed hm hs hv z
    have hCz := hC z
    simp only [cosetRep_smul] at hS hCz
    have he : ∀ r : CosetIdx, ‖gradPair (seed m s) v (r.out⁻¹ • z)‖ₑ =
        ENNReal.ofReal ‖gradPair (seed m s) v (r.out⁻¹ • z)‖ := fun r => (ofReal_norm _).symm
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hS]
    exact ENNReal.ofReal_le_ofReal hCz
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_lt_top

theorem gradPair_seed_periodic (m : ℕ) (s : ℂ) {v : ℍ → ℂ} (hv : IsModInv v)
    (hvd : ∀ z : ℍ, DifferentiableAt ℝ (lift v) (z : ℂ)) (z : ℍ) :
    gradPair (seed m s) v ((1 : ℝ) +ᵥ z) = gradPair (seed m s) v z := by
  have h := gradPair_comp_smul_inv ModularGroup.T hv (z := z) (differentiableAt_lift_seed m s _)
    (hvd _)
  have hf : (fun w => seed m s (ModularGroup.T • w)) = seed m s := by
    funext w
    rw [UpperHalfPlane.modular_T_smul, seed_periodic]
  rw [hf, UpperHalfPlane.modular_T_smul] at h
  exact h.symm

theorem continuous_gradPair_seed (m : ℕ) (s : ℂ) {v : ℍ → ℂ}
    (hv : ContDiffOn ℝ 1 (lift v) {w : ℂ | 0 < w.im}) :
    Continuous (gradPair (seed m s) v) := by
  have hs := seed_continuous m s
  have hdv : Continuous (fun z : ℍ => dX v z) := (ts_continuous_fderiv hv).clm_apply continuous_const
  have hdvY : Continuous (fun z : ℍ => dY v z) :=
    (ts_continuous_fderiv hv).clm_apply continuous_const
  have him : Continuous (fun z : ℍ => (z.im : ℂ)) := ts_continuous_im
  have hinv : Continuous (fun z : ℍ => s / (z.im : ℂ)) := by
    have h2 : Continuous (fun z : ℍ => ((z.im : ℂ))⁻¹) :=
      him.inv₀ (fun z => Complex.ofReal_ne_zero.2 z.im_pos.ne')
    have h3 := (continuous_const : Continuous fun _ : ℍ => s).mul h2
    rw [show (fun z : ℍ => s / (z.im : ℂ)) = fun z => s * ((z.im : ℂ))⁻¹ from
      funext fun z => div_eq_mul_inv _ _]
    exact h3
  have e : gradPair (seed m s) v = fun z => (z.im : ℂ) ^ 2 *
      (2 * Real.pi * Complex.I * m * seed m s z * conj (dX v z) +
        (s / (z.im : ℂ) - 2 * Real.pi * m) * seed m s z * conj (dY v z)) := by
    funext z
    unfold gradPair
    rw [dX_seed, dY_seed]
  rw [e]
  exact (him.pow 2).mul (((continuous_const.mul hs).mul (Complex.continuous_conj.comp hdv)).add
    (((hinv.sub continuous_const).mul hs).mul (Complex.continuous_conj.comp hdvY)))

/-- Lemma 1.3 applied to `G = gradPair (seed m s) v`. -/
theorem unfold_gradPair_seed {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ}
    (hv : IsTest v) :
    MeasureTheory.IntegrableOn (gradPair (seed m s) v) unitHorocycleStrip ∧
      ∫ z in ModularGroup.fdo, ∑' r : CosetIdx, gradPair (seed m s) v (r.out⁻¹ • z) =
        ∫ z in unitHorocycleStrip, gradPair (seed m s) v z :=
  unfold_cosets (continuous_gradPair_seed m s hv.c1).stronglyMeasurable
    (gradPair_seed_periodic m s hv.inv (ts_differentiableAt_lift hv.c1))
    (lintegral_gradPair_seed_lt_top hm hs hv)

/-- The energy pairing of a Poincare series with a test function, unfolded to the strip. -/
theorem integral_gradPair_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {v : ℍ → ℂ}
    (hv : IsTest v) :
    ∫ z, gradPair (poinc m s) v z ∂μF = ∫ z in unitHorocycleStrip, gradPair (seed m s) v z := by
  rw [← (unfold_gradPair_seed hm hs hv).2]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  show gradPair (poinc m s) v z = ∑' r : CosetIdx, gradPair (seed m s) v (r.out⁻¹ • z)
  rw [gradPair_poinc hm hs hv.inv (fun g => ts_differentiableAt_lift hv.c1 _)]
  simp only [cosetRep_smul]

end DISoft.SR
