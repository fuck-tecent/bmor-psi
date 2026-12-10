import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.PerronShift

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

/-- Edge integral identity: `mellinEdge p q s = (1 / ((q - p) * s)) * ∫ u in p..q, (u : ℂ) ^ s`. -/
theorem mellinEdge_eq_integral {p q : ℝ} (hp : 0 < p) (hpq : p < q) {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    mellinEdge p q s =
      (1 / (((q - p : ℝ) : ℂ) * s)) * ∫ u : ℝ in p..q, (u : ℂ) ^ s := by
  have hderiv : ∀ u ∈ Set.uIcc p q,
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (s + 1) / (s + 1)) ((u : ℂ) ^ s) u := by
    intro u hu
    rw [Set.uIcc_of_le hpq.le] at hu
    have hupos : 0 < u := lt_of_lt_of_le hp hu.1
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (s + 1)) ((s + 1) * (u : ℂ) ^ (s + 1 - 1) * 1) (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))
    have h2 : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ (s + 1))) ((s + 1) * (u : ℂ) ^ s) u := by
      have hc := h1.comp u Complex.ofRealCLM.hasDerivAt
      simpa only [Function.comp_def, add_sub_cancel_right, Complex.ofRealCLM_apply,
        Complex.ofReal_one, mul_one] using hc
    have h3 := h2.div_const (s + 1)
    simpa [mul_div_cancel_left₀ _ hs1] using h3
  have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ s) (Set.uIcc p q) := by
    intro u hu
    rw [Set.uIcc_of_le hpq.le] at hu
    have hupos : 0 < u := lt_of_lt_of_le hp hu.1
    have hc1 : ContinuousAt (fun z : ℂ ↦ z ^ s) (u : ℂ) :=
      ((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt
    exact (hc1.comp (Complex.continuous_ofReal.continuousAt (x := u))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  unfold mellinEdge
  have hqp : ((q - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hpq).ne'
  field_simp [hqp, hs0, hs1]

/-- Normalized edge amplitude `Φ_edge(δ, p, q, t)` factoring out `p^(i*t)`. -/
def phiEdge (δ p q t : ℝ) : ℂ :=
  (1 / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))) *
    ∫ u : ℝ in p..q, ((u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ)) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))

theorem mellinEdge_eq_cpow_mul_phiEdge {δ p q : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q) (t : ℝ) :
    mellinEdge p q (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) =
      (p : ℂ) ^ ((t : ℂ) * I) * phiEdge δ p q t := by
  set s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  rw [mellinEdge_eq_integral hp hpq hs0 hs1]
  unfold phiEdge
  have hcongr : ∀ u ∈ Set.uIcc p q,
      (u : ℂ) ^ s = (p : ℂ) ^ ((t : ℂ) * I) *
        ((u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))) := by
    intro u hu
    rw [Set.uIcc_of_le hpq.le] at hu
    have hupos : 0 < u := lt_of_lt_of_le hp hu.1
    rw [show s = ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I from rfl,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hupos.ne')]
    have hmul : (p : ℂ) ^ ((t : ℂ) * I) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I)) =
        (u : ℂ) ^ ((t : ℂ) * I) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hp.le (div_pos hupos hp).le]
      congr 1
      have : p * (u / p) = u := mul_div_cancel₀ u hp.ne'
      exact_mod_cast this
    calc (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (u : ℂ) ^ ((t : ℂ) * I)
        = (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
            ((p : ℂ) ^ ((t : ℂ) * I) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))) := by rw [hmul]
      _ = (p : ℂ) ^ ((t : ℂ) * I) *
            ((u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))) := by ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  ring

theorem norm_phiEdge_le {δ p q t : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q) (ht : t ≠ 0) :
    ‖phiEdge δ p q t‖ ≤ q ^ (1 / 2 + δ) / |t| := by
  have hq : 0 < q := hp.trans hpq
  unfold phiEdge
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_pos.mpr hpq).le]
  have hden : |t| ≤ ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)
    simpa using this
  have hpt : ∀ u ∈ Set.uIoc p q,
      ‖(u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))‖ ≤
        q ^ (1 / 2 + δ) := by
    intro u hu
    rw [Set.uIoc_of_le hpq.le] at hu
    have hupos : 0 < u := lt_trans hp hu.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hupos,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos hp)]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
    exact Real.rpow_le_rpow hupos.le hu.2 (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_pos.mpr hpq).le] at hint
  have h1 : 1 / ((q - p) * ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖) ≤ 1 / ((q - p) * |t|) :=
    one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hpq) (abs_pos.mpr ht))
      (mul_le_mul_of_nonneg_left hden (sub_pos.mpr hpq).le)
  calc 1 / ((q - p) * ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖) *
        ‖∫ u : ℝ in p..q, (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))‖
      ≤ (1 / ((q - p) * |t|)) * (q ^ (1 / 2 + δ) * (q - p)) :=
        mul_le_mul h1 hint (norm_nonneg _) (by positivity)
    _ = q ^ (1 / 2 + δ) / |t| := by
        have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
        field_simp [hqp]

/-- Helper integrals `J` and `J'` for `phiEdgeDeriv`. -/
def phiEdgeJ (δ p q t : ℝ) : ℂ :=
  ∫ u : ℝ in p..q, (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))

def phiEdgeJ' (δ p q t : ℝ) : ℂ :=
  ∫ u : ℝ in p..q, (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
    (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I) * (Complex.log ((u / p : ℝ) : ℂ) * I))

/-- Explicit derivative of `phiEdge δ p q` with respect to `t`. -/
def phiEdgeDeriv (δ p q t : ℝ) : ℂ :=
  (-I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) * phiEdgeJ δ p q t +
  (1 / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))) * phiEdgeJ' δ p q t

/-- Derivative of `phiEdge δ p q` at any `t : ℝ`. -/
theorem hasDerivAt_phiEdge {δ p q : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q) (t : ℝ) :
    HasDerivAt (phiEdge δ p q) (phiEdgeDeriv δ p q t) t := by
  have hq : 0 < q := hp.trans hpq
  let A : ℝ → ℂ := fun x ↦ 1 / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I))
  let J : ℝ → ℂ := fun x ↦ ∫ u : ℝ in p..q,
    (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I))
  let J' : ℝ → ℂ := fun x ↦ ∫ u : ℝ in p..q,
    (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
      (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / p : ℝ) : ℂ) * I))
  have hA_deriv : HasDerivAt A
      (-I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) t := by
    have hden_ne : ((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hpq).ne') ?_
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hd_den : HasDerivAt (fun x : ℝ ↦ ((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I))
        (((q - p : ℝ) : ℂ) * I) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ ((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I) I t := by
        simpa using (hasDerivAt_const t (((1 / 2 + δ : ℝ) : ℂ))).fun_add
          (Complex.ofRealCLM.hasDerivAt.mul_const I)
      exact h1.const_mul _
    have hinv := hd_den.fun_inv hden_ne
    have heq : -(((q - p : ℝ) : ℂ) * I) / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^ 2 =
        -I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2) := by
      have hqp : ((q - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hpq).ne'
      field_simp [hqp]
    have hA_eq : A = fun x : ℝ ↦ (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I))⁻¹ := by
      ext x; simp [A, one_div]
    rw [hA_eq]
    exact hinv.congr_deriv heq
  have hJ_deriv : HasDerivAt J (J' t) t := by
    let F : ℝ → ℝ → ℂ := fun x u ↦
      (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I))
    let F' : ℝ → ℝ → ℂ := fun x u ↦
      (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
        (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / p : ℝ) : ℂ) * I))
    have hFc (x : ℝ) : ContinuousOn (F x) (Set.uIcc p q) := by
      intro u hu
      rw [Set.uIcc_of_le hpq.le] at hu
      have hupos : 0 < u := lt_of_lt_of_le hp hu.1
      have h1 : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 / 2 + δ : ℝ) : ℂ)) (f := fun v : ℝ ↦ (v : ℂ))
          (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt)
          (Complex.continuous_ofReal.continuousAt (x := u))
      have h2 : ContinuousAt (fun v : ℝ ↦ ((v / p : ℝ) : ℂ) ^ ((x : ℂ) * I)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((x : ℂ) * I)) (f := fun v : ℝ ↦ ((v / p : ℝ) : ℂ))
          (((hasDerivAt_id (((u / p : ℝ) : ℂ))).cpow_const (Or.inl (by simpa using div_pos hupos hp))).continuousAt)
          ((Complex.continuous_ofReal.comp (continuous_id.div_const p)).continuousAt (x := u))
      exact (h1.mul h2).continuousWithinAt
    have hF'c : ContinuousOn (F' t) (Set.uIcc p q) := by
      intro u hu
      rw [Set.uIcc_of_le hpq.le] at hu
      have hupos : 0 < u := lt_of_lt_of_le hp hu.1
      have h1 : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 / 2 + δ : ℝ) : ℂ)) (f := fun v : ℝ ↦ (v : ℂ))
          (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt)
          (Complex.continuous_ofReal.continuousAt (x := u))
      have h2 : ContinuousAt (fun v : ℝ ↦ ((v / p : ℝ) : ℂ) ^ ((t : ℂ) * I)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((t : ℂ) * I)) (f := fun v : ℝ ↦ ((v / p : ℝ) : ℂ))
          (((hasDerivAt_id (((u / p : ℝ) : ℂ))).cpow_const (Or.inl (by simpa using div_pos hupos hp))).continuousAt)
          ((Complex.continuous_ofReal.comp (continuous_id.div_const p)).continuousAt (x := u))
      have h3 : ContinuousAt (fun v : ℝ ↦ Complex.log ((v / p : ℝ) : ℂ) * I) u :=
        (ContinuousAt.comp (g := Complex.log) (f := fun v : ℝ ↦ ((v / p : ℝ) : ℂ))
          (continuousAt_id.clog (Or.inl (by simpa using div_pos hupos hp)))
          ((Complex.continuous_ofReal.comp (continuous_id.div_const p)).continuousAt (x := u))).mul
            continuousAt_const
      exact (h1.mul (h2.mul h3)).continuousWithinAt
    have hbound : ∀ u ∈ Set.uIoc p q, ∀ x ∈ Metric.ball t 1,
        ‖F' x u‖ ≤ q ^ (1 / 2 + δ) * Real.log (q / p) := by
      intro u hu x _
      rw [Set.uIoc_of_le hpq.le] at hu
      have hupos : 0 < u := lt_trans hp hu.1
      have hdiv_ge1 : 1 ≤ u / p := (one_le_div hp).mpr hu.1.le
      have hdiv_le : u / p ≤ q / p := div_le_div_of_nonneg_right hu.2 hp.le
      dsimp [F']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hupos,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos hp)]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
      rw [← Complex.ofReal_log (div_pos hupos hp).le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg hdiv_ge1)]
      exact mul_le_mul (Real.rpow_le_rpow hupos.le hu.2 (by linarith))
        (Real.log_le_log (div_pos hupos hp) hdiv_le) (Real.log_nonneg hdiv_ge1) (by positivity)
    have hdiff_pt : ∀ u ∈ Set.uIoc p q, ∀ x ∈ Metric.ball t 1, HasDerivAt (F · u) (F' x u) x := by
      intro u hu x _
      rw [Set.uIoc_of_le hpq.le] at hu
      have hupos : 0 < u := lt_trans hp hu.1
      have hne : ((u / p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hupos hp).ne'
      have hd1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * I) I x := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
      have hd2 := ((hasDerivAt_id ((x : ℂ) * I)).const_cpow (Or.inl hne)).comp x hd1
      have h3 := hd2.const_mul ((u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ))
      simpa [F, F', Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h3
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun x ↦
        ((hFc x).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
      (hFc t).intervalIntegrable
      ((hF'c.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
      (ae_of_all _ fun u hu x hx ↦ hbound u hu x hx)
      intervalIntegrable_const
      (ae_of_all _ fun u hu x hx ↦ hdiff_pt u hu x hx)).2
  exact hA_deriv.mul hJ_deriv

private theorem continuous_phiEdge_J {δ p q : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q) :
    Continuous (phiEdgeJ δ p q) := by
  have hq : 0 < q := hp.trans hpq
  have heq : phiEdgeJ δ p q =
      fun x : ℝ ↦ ∫ u : ℝ in Set.Ioc p q,
        (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I)) := by
    ext x; exact intervalIntegral.integral_of_le hpq.le
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ q ^ (1 / 2 + δ)) ?_ ?_ ?_ ?_
  · intro x
    have hc : ContinuousOn (fun u : ℝ ↦
        (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I))) (Set.Icc p q) := by
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le hp hu.1
      have h1 : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 / 2 + δ : ℝ) : ℂ)) (f := fun v : ℝ ↦ (v : ℂ))
          (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt)
          (Complex.continuous_ofReal.continuousAt (x := u))
      have h2 : ContinuousAt (fun v : ℝ ↦ ((v / p : ℝ) : ℂ) ^ ((x : ℂ) * I)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((x : ℂ) * I)) (f := fun v : ℝ ↦ ((v / p : ℝ) : ℂ))
          (((hasDerivAt_id (((u / p : ℝ) : ℂ))).cpow_const (Or.inl (by simpa using div_pos hupos hp))).continuousAt)
          ((Complex.continuous_ofReal.comp (continuous_id.div_const p)).continuousAt (x := u))
      exact (h1.mul h2).continuousWithinAt
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hupos : 0 < u := lt_trans hp hu.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hupos,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos hp)]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
    exact Real.rpow_le_rpow hupos.le hu.2 (by linarith)
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hupos : 0 < u := lt_trans hp hu.1
    exact continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hupos hp).ne')))

private theorem continuous_phiEdge_J' {δ p q : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q) :
    Continuous (phiEdgeJ' δ p q) := by
  have hq : 0 < q := hp.trans hpq
  have heq : phiEdgeJ' δ p q =
      fun x : ℝ ↦ ∫ u : ℝ in Set.Ioc p q,
        (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
          (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / p : ℝ) : ℂ) * I)) := by
    ext x; exact intervalIntegral.integral_of_le hpq.le
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ q ^ (1 / 2 + δ) * Real.log (q / p)) ?_ ?_ ?_ ?_
  · intro x
    have hc : ContinuousOn (fun u : ℝ ↦
        (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
          (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / p : ℝ) : ℂ) * I))) (Set.Icc p q) := by
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le hp hu.1
      have h1 : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 / 2 + δ : ℝ) : ℂ)) (f := fun v : ℝ ↦ (v : ℂ))
          (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt)
          (Complex.continuous_ofReal.continuousAt (x := u))
      have h2 : ContinuousAt (fun v : ℝ ↦ ((v / p : ℝ) : ℂ) ^ ((x : ℂ) * I)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((x : ℂ) * I)) (f := fun v : ℝ ↦ ((v / p : ℝ) : ℂ))
          (((hasDerivAt_id (((u / p : ℝ) : ℂ))).cpow_const (Or.inl (by simpa using div_pos hupos hp))).continuousAt)
          ((Complex.continuous_ofReal.comp (continuous_id.div_const p)).continuousAt (x := u))
      have h3 : ContinuousAt (fun v : ℝ ↦ Complex.log ((v / p : ℝ) : ℂ) * I) u :=
        (ContinuousAt.comp (g := Complex.log) (f := fun v : ℝ ↦ ((v / p : ℝ) : ℂ))
          (continuousAt_id.clog (Or.inl (by simpa using div_pos hupos hp)))
          ((Complex.continuous_ofReal.comp (continuous_id.div_const p)).continuousAt (x := u))).mul
            continuousAt_const
      exact (h1.mul (h2.mul h3)).continuousWithinAt
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hupos : 0 < u := lt_trans hp hu.1
    have hdiv_ge1 : 1 ≤ u / p := (one_le_div hp).mpr hu.1.le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hupos,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos hp)]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
    rw [← Complex.ofReal_log (div_pos hupos hp).le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hdiv_ge1)]
    exact mul_le_mul (Real.rpow_le_rpow hupos.le hu.2 (by linarith))
      (Real.log_le_log (div_pos hupos hp) (div_le_div_of_nonneg_right hu.2 hp.le))
      (Real.log_nonneg hdiv_ge1) (by positivity)
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hupos : 0 < u := lt_trans hp hu.1
    exact continuous_const.mul (((Complex.continuous_ofReal.mul continuous_const).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hupos hp).ne'))).mul continuous_const)

/-- Continuity of `phiEdgeDeriv δ p q` on `ℝ`. -/
theorem continuous_phiEdgeDeriv {δ p q : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q) :
    Continuous (phiEdgeDeriv δ p q) := by
  have hs_ne (t : ℝ) : ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs_cont : Continuous (fun t : ℝ ↦ ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hinv : Continuous (fun t : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) :=
    hs_cont.inv₀ hs_ne
  have hA1 : Continuous (fun t : ℝ ↦
      -I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) := by
    have heq1 : (fun t : ℝ ↦
          -I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) =
        fun t : ℝ ↦ (-I / ((q - p : ℝ) : ℂ)) *
          ((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) := by
      ext t; rw [sq, div_mul_eq_div_div, div_eq_mul_inv, mul_inv]
    rw [heq1]
    exact continuous_const.mul (hinv.mul hinv)
  have hA2 : Continuous (fun t : ℝ ↦
      1 / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))) := by
    have heq2 : (fun t : ℝ ↦
          1 / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))) =
        fun t : ℝ ↦ (1 / ((q - p : ℝ) : ℂ)) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := by
      ext t; rw [div_mul_eq_div_div, div_eq_mul_inv]
    rw [heq2]
    exact continuous_const.mul hinv
  have hJ := continuous_phiEdge_J hδ hp hpq
  have hJ' := continuous_phiEdge_J' hδ hp hpq
  have heq : phiEdgeDeriv δ p q = fun t : ℝ ↦
      (-I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) * phiEdgeJ δ p q t +
      (1 / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))) * phiEdgeJ' δ p q t := rfl
  rw [heq]
  exact (hA1.mul hJ).add (hA2.mul hJ')

/-- Norm bound for `phiEdgeDeriv δ p q t` when `t ≠ 0`. -/
theorem norm_phiEdgeDeriv_le {δ p q t : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q) (ht : t ≠ 0) :
    ‖phiEdgeDeriv δ p q t‖ ≤ q ^ (1 / 2 + δ) * (1 / t ^ 2 + Real.log (q / p) / |t|) := by
  have hq : 0 < q := hp.trans hpq
  let A : ℝ → ℂ := fun x ↦ 1 / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I))
  let J : ℝ → ℂ := fun x ↦ ∫ u : ℝ in p..q,
    (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I))
  let J' : ℝ → ℂ := fun x ↦ ∫ u : ℝ in p..q,
    (u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
      (((u / p : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / p : ℝ) : ℂ) * I))
  change ‖(-I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) * J t + A t * J' t‖ ≤ _
  have hden : |t| ≤ ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I); simpa using this
  have hJt : ‖J t‖ ≤ q ^ (1 / 2 + δ) * (q - p) := by
    have hpt : ∀ u ∈ Set.uIoc p q,
        ‖(u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) * (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I))‖ ≤
          q ^ (1 / 2 + δ) := by
      intro u hu
      rw [Set.uIoc_of_le hpq.le] at hu
      have hupos : 0 < u := lt_trans hp hu.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hupos,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos hp)]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
      exact Real.rpow_le_rpow hupos.le hu.2 (by linarith)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_nonneg (sub_pos.mpr hpq).le] at this
  have hJ't : ‖J' t‖ ≤ q ^ (1 / 2 + δ) * Real.log (q / p) * (q - p) := by
    have hpt : ∀ u ∈ Set.uIoc p q,
        ‖(u : ℂ) ^ ((1 / 2 + δ : ℝ) : ℂ) *
          (((u / p : ℝ) : ℂ) ^ ((t : ℂ) * I) * (Complex.log ((u / p : ℝ) : ℂ) * I))‖ ≤
          q ^ (1 / 2 + δ) * Real.log (q / p) := by
      intro u hu
      rw [Set.uIoc_of_le hpq.le] at hu
      have hupos : 0 < u := lt_trans hp hu.1
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hupos,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos hp)]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
      rw [← Complex.ofReal_log (div_pos hupos hp).le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg ((one_le_div hp).mpr hu.1.le))]
      exact mul_le_mul (Real.rpow_le_rpow hupos.le hu.2 (by linarith))
        (Real.log_le_log (div_pos hupos hp) (div_le_div_of_nonneg_right hu.2 hp.le))
        (Real.log_nonneg ((one_le_div hp).mpr hu.1.le)) (by positivity)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_nonneg (sub_pos.mpr hpq).le] at this
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hterm1 : ‖(-I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) * J t‖ ≤
      q ^ (1 / 2 + δ) / t ^ 2 := by
    rw [norm_mul, norm_div, norm_neg, Complex.norm_I, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hpq).le, norm_pow]
    have hsq : t ^ 2 ≤ ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hden 2
    have h1 : 1 / ((q - p) * ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ ^ 2) ≤ 1 / ((q - p) * t ^ 2) :=
      one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hpq) (sq_pos_of_ne_zero ht))
        (mul_le_mul_of_nonneg_left hsq (sub_pos.mpr hpq).le)
    calc (1 / ((q - p) * ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ ^ 2)) * ‖J t‖
        ≤ (1 / ((q - p) * t ^ 2)) * (q ^ (1 / 2 + δ) * (q - p)) :=
          mul_le_mul h1 hJt (norm_nonneg _) (by positivity)
      _ = q ^ (1 / 2 + δ) / t ^ 2 := by field_simp [hqp]
  have hterm2 : ‖A t * J' t‖ ≤ q ^ (1 / 2 + δ) * Real.log (q / p) / |t| := by
    dsimp [A]
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hpq).le]
    have h1 : 1 / ((q - p) * ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖) ≤ 1 / ((q - p) * |t|) :=
      one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hpq) (abs_pos.mpr ht))
        (mul_le_mul_of_nonneg_left hden (sub_pos.mpr hpq).le)
    calc (1 / ((q - p) * ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖)) * ‖J' t‖
        ≤ (1 / ((q - p) * |t|)) * (q ^ (1 / 2 + δ) * Real.log (q / p) * (q - p)) :=
          mul_le_mul h1 hJ't (norm_nonneg _) (by positivity)
      _ = q ^ (1 / 2 + δ) * Real.log (q / p) / |t| := by field_simp [hqp]
  calc ‖(-I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) * J t + A t * J' t‖
      ≤ ‖(-I / (((q - p : ℝ) : ℂ) * (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ^ 2)) * J t‖ + ‖A t * J' t‖ :=
        norm_add_le _ _
    _ ≤ q ^ (1 / 2 + δ) / t ^ 2 + q ^ (1 / 2 + δ) * Real.log (q / p) / |t| :=
        (add_le_add hterm1 hterm2)
    _ = q ^ (1 / 2 + δ) * (1 / t ^ 2 + Real.log (q / p) / |t|) := by ring

/-- Derivative bound for `phiEdge δ p q`. -/
theorem hasDerivAt_phiEdge_and_norm_le {δ p q t : ℝ} (hδ : 0 < δ) (hp : 0 < p) (hpq : p < q)
    (ht : t ≠ 0) :
    ∃ dval : ℂ, HasDerivAt (phiEdge δ p q) dval t ∧
      ‖dval‖ ≤ q ^ (1 / 2 + δ) * (1 / t ^ 2 + Real.log (q / p) / |t|) :=
  ⟨phiEdgeDeriv δ p q t, hasDerivAt_phiEdge hδ hp hpq t, norm_phiEdgeDeriv_le hδ hp hpq ht⟩

/-- Full trapezoid integral formula for `mellinTrap` when `0 < a < b ≤ c < d` and `0 < s.re`. -/
theorem mellinTrap_eq_integral {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) {s : ℂ} (hs : 0 < s.re) :
    mellinTrap a b c d s =
      ∫ u : ℝ in a..d, (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans_le hbc
  have hd : 0 < d := hc.trans hcd
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    change (0 : ℝ) < s.re at hs; simp at hre; linarith
  have hcont_pow (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (z : ℂ) :
      ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ z) (Set.uIcc p q) := by
    intro u hu
    rw [Set.uIcc_of_le hpq] at hu
    have hupos : 0 < u := lt_of_lt_of_le hp hu.1
    have hc1 : ContinuousAt (fun w : ℂ ↦ w ^ z) (u : ℂ) :=
      ((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt
    exact (hc1.comp (Complex.continuous_ofReal.continuousAt (x := u))).continuousWithinAt
  have hint_pow (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (z : ℂ) (hz1 : z + 1 ≠ 0) :
      (∫ u : ℝ in p..q, (u : ℂ) ^ z) = ((q : ℂ) ^ (z + 1) - (p : ℂ) ^ (z + 1)) / (z + 1) := by
    have hderiv : ∀ u ∈ Set.uIcc p q,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (z + 1) / (z + 1)) ((u : ℂ) ^ z) u := by
      intro u hu
      rw [Set.uIcc_of_le hpq] at hu
      have hupos : 0 < u := lt_of_lt_of_le hp hu.1
      have h1 : HasDerivAt (fun w : ℂ ↦ w ^ (z + 1)) ((z + 1) * (u : ℂ) ^ (z + 1 - 1) * 1) (u : ℂ) :=
        (hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))
      have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (z + 1)) ((z + 1) * (u : ℂ) ^ z) u := by
        simpa only [Function.comp_def, add_sub_cancel_right, Complex.ofRealCLM_apply,
          Complex.ofReal_one, mul_one] using h1.comp u Complex.ofRealCLM.hasDerivAt
      simpa [mul_div_cancel_left₀ _ hz1] using h2.div_const (z + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_pow p q hp hpq z).intervalIntegrable]
    ring
  have hcont_all : ContinuousOn (fun u : ℝ ↦ (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) (Set.uIcc a d) :=
    (Complex.continuous_ofReal.comp (trapW_continuous a b c d)).continuousOn.mul
      (hcont_pow a d ha (hab.le.trans (hbc.trans hcd.le)) (s - 1))
  have hi_ab : IntervalIntegrable (fun u : ℝ ↦ (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) volume a b :=
    (hcont_all.mono (by
      rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (hab.le.trans (hbc.trans hcd.le))]
      exact Set.Icc_subset_Icc le_rfl (hbc.trans hcd.le))).intervalIntegrable
  have hi_bc : IntervalIntegrable (fun u : ℝ ↦ (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) volume b c :=
    (hcont_all.mono (by
      rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (hab.le.trans (hbc.trans hcd.le))]
      exact Set.Icc_subset_Icc hab.le hcd.le)).intervalIntegrable
  have hi_cd : IntervalIntegrable (fun u : ℝ ↦ (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) volume c d :=
    (hcont_all.mono (by
      rw [Set.uIcc_of_le hcd.le, Set.uIcc_of_le (hab.le.trans (hbc.trans hcd.le))]
      exact Set.Icc_subset_Icc (hab.le.trans hbc) le_rfl)).intervalIntegrable
  have hi_ac : IntervalIntegrable (fun u : ℝ ↦ (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) volume a c :=
    hi_ab.trans hi_bc
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_ac hi_cd,
    ← intervalIntegral.integral_add_adjacent_intervals hi_ab hi_bc]
  have h1 : (∫ u : ℝ in a..b, (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) =
      (((b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)) / (s + 1) -
        (a : ℂ) * (((b : ℂ) ^ s - (a : ℂ) ^ s) / s)) / ((d - c : ℝ) : ℂ) := by
    have hcongr : ∀ u ∈ Set.uIcc a b,
        (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1) =
        ((d - c : ℝ) : ℂ)⁻¹ * ((u : ℂ) ^ s - (a : ℂ) * (u : ℂ) ^ (s - 1)) := by
      intro u hu
      rw [Set.uIcc_of_le hab.le] at hu
      have hupos : 0 < u := lt_of_lt_of_le ha hu.1
      rw [trapW_on_left hab hbc hcd heq hu.1 hu.2]
      push_cast
      have hpow : (u : ℂ) * (u : ℂ) ^ (s - 1) = (u : ℂ) ^ s := by
        calc (u : ℂ) * (u : ℂ) ^ (s - 1)
            = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
          _ = (u : ℂ) ^ ((1 : ℂ) + (s - 1)) := (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hupos.ne')).symm
          _ = (u : ℂ) ^ s := by ring_nf
      rw [div_eq_inv_mul]
      calc (((d : ℂ) - c)⁻¹ * ((u : ℂ) - a)) * (u : ℂ) ^ (s - 1)
          = ((d : ℂ) - c)⁻¹ * ((u : ℂ) * (u : ℂ) ^ (s - 1) - (a : ℂ) * (u : ℂ) ^ (s - 1)) := by ring
        _ = ((d : ℂ) - c)⁻¹ * ((u : ℂ) ^ s - (a : ℂ) * (u : ℂ) ^ (s - 1)) := by rw [hpow]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hcont_pow a b ha hab.le s).intervalIntegrable
        ((hcont_pow a b ha hab.le (s - 1)).intervalIntegrable.const_mul (a : ℂ)),
      intervalIntegral.integral_const_mul, hint_pow a b ha hab.le s hs1,
      hint_pow a b ha hab.le (s - 1) (by simpa [sub_add_cancel] using hs0)]
    simp only [sub_add_cancel]
    ring
  have h2 : (∫ u : ℝ in b..c, (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) =
      ((c : ℂ) ^ s - (b : ℂ) ^ s) / s := by
    have hcongr : ∀ u ∈ Set.uIcc b c,
        (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1) = (u : ℂ) ^ (s - 1) := by
      intro u hu
      rw [Set.uIcc_of_le hbc] at hu
      rw [trapW_eq_one_of_mem hab hcd hu.1 hu.2, Complex.ofReal_one, one_mul]
    rw [intervalIntegral.integral_congr hcongr,
      hint_pow b c hb hbc (s - 1) (by simpa [sub_add_cancel] using hs0)]
    simp only [sub_add_cancel]
  have h3 : (∫ u : ℝ in c..d, (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1)) =
      ((d : ℂ) * (((d : ℂ) ^ s - (c : ℂ) ^ s) / s) -
        ((d : ℂ) ^ (s + 1) - (c : ℂ) ^ (s + 1)) / (s + 1)) / ((d - c : ℝ) : ℂ) := by
    have hcongr : ∀ u ∈ Set.uIcc c d,
        (trapW a b c d u : ℂ) * (u : ℂ) ^ (s - 1) =
        ((d - c : ℝ) : ℂ)⁻¹ * ((d : ℂ) * (u : ℂ) ^ (s - 1) - (u : ℂ) ^ s) := by
      intro u hu
      rw [Set.uIcc_of_le hcd.le] at hu
      have hupos : 0 < u := lt_of_lt_of_le hc hu.1
      rw [trapW_on_right hab hbc hcd hu.1 hu.2]
      push_cast
      have hpow : (u : ℂ) * (u : ℂ) ^ (s - 1) = (u : ℂ) ^ s := by
        calc (u : ℂ) * (u : ℂ) ^ (s - 1)
            = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
          _ = (u : ℂ) ^ ((1 : ℂ) + (s - 1)) := (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hupos.ne')).symm
          _ = (u : ℂ) ^ s := by ring_nf
      rw [div_eq_inv_mul]
      calc (((d : ℂ) - c)⁻¹ * ((d : ℂ) - u)) * (u : ℂ) ^ (s - 1)
          = ((d : ℂ) - c)⁻¹ * ((d : ℂ) * (u : ℂ) ^ (s - 1) - (u : ℂ) * (u : ℂ) ^ (s - 1)) := by ring
        _ = ((d : ℂ) - c)⁻¹ * ((d : ℂ) * (u : ℂ) ^ (s - 1) - (u : ℂ) ^ s) := by rw [hpow]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((hcont_pow c d hc hcd.le (s - 1)).intervalIntegrable.const_mul (d : ℂ))
        (hcont_pow c d hc hcd.le s).intervalIntegrable,
      intervalIntegral.integral_const_mul,
      hint_pow c d hc hcd.le (s - 1) (by simpa [sub_add_cancel] using hs0),
      hint_pow c d hc hcd.le s hs1]
    simp only [sub_add_cancel]
    ring
  rw [h1, h2, h3]
  unfold mellinTrap mellinEdge
  have hΔne : ((d - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hcd).ne'
  have hba : ((b - a : ℝ) : ℂ) = ((d - c : ℝ) : ℂ) := by exact_mod_cast heq
  rw [hba]
  have hpow1 (x : ℝ) (hx : 0 < x) : (x : ℂ) ^ (s + 1) = (x : ℂ) * (x : ℂ) ^ s := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one, mul_comm]
  rw [hpow1 a ha, hpow1 b hb, hpow1 c hc, hpow1 d hd]
  have hba' : (b : ℂ) - a = (d : ℂ) - c := by exact_mod_cast heq
  push_cast at hΔne ⊢
  field_simp [hΔne, hs0, hs1]
  linear_combination -(s + 1) * (b : ℂ) ^ s * hba'

/-- Full trapezoid normalized amplitude `Φ_full(δ, a, b, c, d, t)` factoring out `a^(i*t)`. -/
def phiFull (δ a b c d t : ℝ) : ℂ :=
  ∫ u : ℝ in a..d, (trapW a b c d u : ℂ) *
    ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) * (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I))

theorem mellinTrap_eq_cpow_mul_phiFull {δ a b c d : ℝ} (hδ : 0 < δ)
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (heq : b - a = d - c) (t : ℝ) :
    mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) =
      (a : ℂ) ^ ((t : ℂ) * I) * phiFull δ a b c d t := by
  have hs : 0 < (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I).re := by simp; linarith
  rw [mellinTrap_eq_integral ha hab hbc hcd heq hs]
  unfold phiFull
  have had : a ≤ d := hab.le.trans (hbc.trans hcd.le)
  have hcongr : ∀ u ∈ Set.uIcc a d,
      (trapW a b c d u : ℂ) * (u : ℂ) ^ ((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) - 1) =
      (a : ℂ) ^ ((t : ℂ) * I) *
        ((trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) * (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I))) := by
    intro u hu
    rw [Set.uIcc_of_le had] at hu
    have hupos : 0 < u := lt_of_lt_of_le ha hu.1
    have hexp : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) - 1 = ((δ - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    rw [hexp, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hupos.ne')]
    have hmul : (a : ℂ) ^ ((t : ℂ) * I) * (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I)) =
        (u : ℂ) ^ ((t : ℂ) * I) := by
      rw [← Complex.mul_cpow_ofReal_nonneg ha.le (div_pos hupos ha).le]
      congr 1; exact_mod_cast mul_div_cancel₀ u ha.ne'
    calc (trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ) * (u : ℂ) ^ ((t : ℂ) * I))
        = (trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ) *
            ((a : ℂ) ^ ((t : ℂ) * I) * (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I)))) := by rw [hmul]
      _ = (a : ℂ) ^ ((t : ℂ) * I) *
            ((trapW a b c d u : ℂ) * (u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ) * (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I))) := by ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

theorem norm_phiFull_le {δ a b c d : ℝ} (hδ : δ ≤ 1 / 2) (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (heq : b - a = d - c) (t : ℝ) :
    ‖phiFull δ a b c d t‖ ≤ (d - a) * a ^ (δ - 1 / 2) := by
  have had : a ≤ d := hab.le.trans (hbc.trans hcd.le)
  unfold phiFull
  have hpt : ∀ u ∈ Set.uIoc a d,
      ‖(trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) * (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I))‖ ≤
        a ^ (δ - 1 / 2) := by
    intro u hu
    rw [Set.uIoc_of_le had] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (trapW_nonneg hab hbc hcd heq u),
      Complex.norm_cpow_eq_rpow_re_of_pos hupos,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos ha)]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
    calc trapW a b c d u * u ^ (δ - 1 / 2)
        ≤ 1 * a ^ (δ - 1 / 2) := mul_le_mul (trapW_le_one hab hbc hcd heq u)
          (Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)) (Real.rpow_nonneg hupos.le _) zero_le_one
      _ = a ^ (δ - 1 / 2) := one_mul _
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr had)] at this
  exact this.trans_eq (mul_comm _ _)

/-- Explicit derivative of `phiFull δ a b c d` with respect to `t`. -/
def phiFullDeriv (δ a b c d t : ℝ) : ℂ :=
  ∫ u : ℝ in a..d, (trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) *
    (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I) * (Complex.log ((u / a : ℝ) : ℂ) * I))

theorem hasDerivAt_phiFull {δ a b c d : ℝ} (hδ : δ ≤ 1 / 2) (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (heq : b - a = d - c) (t : ℝ) :
    HasDerivAt (phiFull δ a b c d) (phiFullDeriv δ a b c d t) t := by
  have had : a ≤ d := hab.le.trans (hbc.trans hcd.le)
  let F : ℝ → ℝ → ℂ := fun x u ↦
    (trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) * (((u / a : ℝ) : ℂ) ^ ((x : ℂ) * I))
  let F' : ℝ → ℝ → ℂ := fun x u ↦
    (trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) *
      (((u / a : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / a : ℝ) : ℂ) * I))
  have hFc (x : ℝ) : ContinuousOn (F x) (Set.uIcc a d) := by
    intro u hu
    rw [Set.uIcc_of_le had] at hu
    have hupos : 0 < u := lt_of_lt_of_le ha hu.1
    have h0 : ContinuousAt (fun v : ℝ ↦ (trapW a b c d v : ℂ)) u :=
      (Complex.continuous_ofReal.comp (trapW_continuous a b c d)).continuousAt
    have h1 : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) u :=
      ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((δ - 1 / 2 : ℝ) : ℂ)) (f := fun v : ℝ ↦ (v : ℂ))
        (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt)
        (Complex.continuous_ofReal.continuousAt (x := u))
    have h2 : ContinuousAt (fun v : ℝ ↦ ((v / a : ℝ) : ℂ) ^ ((x : ℂ) * I)) u :=
      ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((x : ℂ) * I)) (f := fun v : ℝ ↦ ((v / a : ℝ) : ℂ))
        (((hasDerivAt_id (((u / a : ℝ) : ℂ))).cpow_const (Or.inl (by simpa using div_pos hupos ha))).continuousAt)
        ((Complex.continuous_ofReal.comp (continuous_id.div_const a)).continuousAt (x := u))
    exact ((h0.mul h1).mul h2).continuousWithinAt
  have hF'c : ContinuousOn (F' t) (Set.uIcc a d) := by
    intro u hu
    rw [Set.uIcc_of_le had] at hu
    have hupos : 0 < u := lt_of_lt_of_le ha hu.1
    have h0 : ContinuousAt (fun v : ℝ ↦ (trapW a b c d v : ℂ)) u :=
      (Complex.continuous_ofReal.comp (trapW_continuous a b c d)).continuousAt
    have h1 : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) u :=
      ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((δ - 1 / 2 : ℝ) : ℂ)) (f := fun v : ℝ ↦ (v : ℂ))
        (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt)
        (Complex.continuous_ofReal.continuousAt (x := u))
    have h2 : ContinuousAt (fun v : ℝ ↦ ((v / a : ℝ) : ℂ) ^ ((t : ℂ) * I)) u :=
      ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((t : ℂ) * I)) (f := fun v : ℝ ↦ ((v / a : ℝ) : ℂ))
        (((hasDerivAt_id (((u / a : ℝ) : ℂ))).cpow_const (Or.inl (by simpa using div_pos hupos ha))).continuousAt)
        ((Complex.continuous_ofReal.comp (continuous_id.div_const a)).continuousAt (x := u))
    have h3 : ContinuousAt (fun v : ℝ ↦ Complex.log ((v / a : ℝ) : ℂ) * I) u :=
      (ContinuousAt.comp (g := Complex.log) (f := fun v : ℝ ↦ ((v / a : ℝ) : ℂ))
        (continuousAt_id.clog (Or.inl (by simpa using div_pos hupos ha)))
        ((Complex.continuous_ofReal.comp (continuous_id.div_const a)).continuousAt (x := u))).mul
          continuousAt_const
    exact ((h0.mul h1).mul (h2.mul h3)).continuousWithinAt
  have hbound : ∀ u ∈ Set.uIoc a d, ∀ x ∈ Metric.ball t 1,
      ‖F' x u‖ ≤ Real.log (d / a) * a ^ (δ - 1 / 2) := by
    intro u hu x _
    rw [Set.uIoc_of_le had] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hdiv_ge1 : 1 ≤ u / a := (one_le_div ha).mpr hu.1.le
    dsimp [F']
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (trapW_nonneg hab hbc hcd heq u),
      Complex.norm_cpow_eq_rpow_re_of_pos hupos,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos ha)]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
    rw [← Complex.ofReal_log (div_pos hupos ha).le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hdiv_ge1)]
    calc trapW a b c d u * u ^ (δ - 1 / 2) * Real.log (u / a)
        ≤ 1 * a ^ (δ - 1 / 2) * Real.log (d / a) :=
          mul_le_mul (mul_le_mul (trapW_le_one hab hbc hcd heq u)
            (Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)) (Real.rpow_nonneg hupos.le _) zero_le_one)
            (Real.log_le_log (div_pos hupos ha) (div_le_div_of_nonneg_right hu.2 ha.le))
            (Real.log_nonneg hdiv_ge1) (by positivity)
      _ = Real.log (d / a) * a ^ (δ - 1 / 2) := by ring
  have hdiff_pt : ∀ u ∈ Set.uIoc a d, ∀ x ∈ Metric.ball t 1, HasDerivAt (F · u) (F' x u) x := by
    intro u hu x _
    rw [Set.uIoc_of_le had] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hne : ((u / a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hupos ha).ne'
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * I) I x := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
    have hd2 := ((hasDerivAt_id ((x : ℂ) * I)).const_cpow (Or.inl hne)).comp x hd1
    have h3 := hd2.const_mul ((trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)))
    simpa [F, F', Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h3
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall fun x ↦
      ((hFc x).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
    (hFc t).intervalIntegrable
    ((hF'c.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
    (ae_of_all _ fun u hu x hx ↦ hbound u hu x hx)
    intervalIntegrable_const
    (ae_of_all _ fun u hu x hx ↦ hdiff_pt u hu x hx)).2

theorem continuous_phiFullDeriv {δ a b c d : ℝ} (hδ : δ ≤ 1 / 2) (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (heq : b - a = d - c) :
    Continuous (phiFullDeriv δ a b c d) := by
  have had : a ≤ d := hab.le.trans (hbc.trans hcd.le)
  have heq_int : phiFullDeriv δ a b c d = fun x : ℝ ↦
      ∫ u : ℝ in Set.Ioc a d, (trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) *
        (((u / a : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / a : ℝ) : ℂ) * I)) := by
    ext x; exact intervalIntegral.integral_of_le had
  rw [heq_int]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ Real.log (d / a) * a ^ (δ - 1 / 2)) ?_ ?_ ?_ ?_
  · intro x
    have hc : ContinuousOn (fun u : ℝ ↦
        (trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) *
          (((u / a : ℝ) : ℂ) ^ ((x : ℂ) * I) * (Complex.log ((u / a : ℝ) : ℂ) * I))) (Set.Icc a d) := by
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le ha hu.1
      have h0 : ContinuousAt (fun v : ℝ ↦ (trapW a b c d v : ℂ)) u :=
        (Complex.continuous_ofReal.comp (trapW_continuous a b c d)).continuousAt
      have h1 : ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((δ - 1 / 2 : ℝ) : ℂ)) (f := fun v : ℝ ↦ (v : ℂ))
          (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simpa using hupos))).continuousAt)
          (Complex.continuous_ofReal.continuousAt (x := u))
      have h2 : ContinuousAt (fun v : ℝ ↦ ((v / a : ℝ) : ℂ) ^ ((x : ℂ) * I)) u :=
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((x : ℂ) * I)) (f := fun v : ℝ ↦ ((v / a : ℝ) : ℂ))
          (((hasDerivAt_id (((u / a : ℝ) : ℂ))).cpow_const (Or.inl (by simpa using div_pos hupos ha))).continuousAt)
          ((Complex.continuous_ofReal.comp (continuous_id.div_const a)).continuousAt (x := u))
      have h3 : ContinuousAt (fun v : ℝ ↦ Complex.log ((v / a : ℝ) : ℂ) * I) u :=
        (ContinuousAt.comp (g := Complex.log) (f := fun v : ℝ ↦ ((v / a : ℝ) : ℂ))
          (continuousAt_id.clog (Or.inl (by simpa using div_pos hupos ha)))
          ((Complex.continuous_ofReal.comp (continuous_id.div_const a)).continuousAt (x := u))).mul
            continuousAt_const
      exact ((h0.mul h1).mul (h2.mul h3)).continuousWithinAt
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hdiv_ge1 : 1 ≤ u / a := (one_le_div ha).mpr hu.1.le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (trapW_nonneg hab hbc hcd heq u),
      Complex.norm_cpow_eq_rpow_re_of_pos hupos,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos ha)]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
    rw [← Complex.ofReal_log (div_pos hupos ha).le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hdiv_ge1)]
    calc trapW a b c d u * u ^ (δ - 1 / 2) * Real.log (u / a)
        ≤ 1 * a ^ (δ - 1 / 2) * Real.log (d / a) :=
          mul_le_mul (mul_le_mul (trapW_le_one hab hbc hcd heq u)
            (Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)) (Real.rpow_nonneg hupos.le _) zero_le_one)
            (Real.log_le_log (div_pos hupos ha) (div_le_div_of_nonneg_right hu.2 ha.le))
            (Real.log_nonneg hdiv_ge1) (by positivity)
      _ = Real.log (d / a) * a ^ (δ - 1 / 2) := by ring
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hupos : 0 < u := lt_trans ha hu.1
    exact continuous_const.mul (((Complex.continuous_ofReal.mul continuous_const).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hupos ha).ne'))).mul continuous_const)

theorem norm_phiFullDeriv_le {δ a b c d : ℝ} (hδ : δ ≤ 1 / 2) (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (heq : b - a = d - c) (t : ℝ) :
    ‖phiFullDeriv δ a b c d t‖ ≤ (d - a) * Real.log (d / a) * a ^ (δ - 1 / 2) := by
  have had : a ≤ d := hab.le.trans (hbc.trans hcd.le)
  unfold phiFullDeriv
  have hpt : ∀ u ∈ Set.uIoc a d,
      ‖(trapW a b c d u : ℂ) * ((u : ℂ) ^ ((δ - 1 / 2 : ℝ) : ℂ)) *
        (((u / a : ℝ) : ℂ) ^ ((t : ℂ) * I) * (Complex.log ((u / a : ℝ) : ℂ) * I))‖ ≤
        Real.log (d / a) * a ^ (δ - 1 / 2) := by
    intro u hu
    rw [Set.uIoc_of_le had] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hdiv_ge1 : 1 ≤ u / a := (one_le_div ha).mpr hu.1.le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (trapW_nonneg hab hbc hcd heq u),
      Complex.norm_cpow_eq_rpow_re_of_pos hupos,
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hupos ha)]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
    rw [← Complex.ofReal_log (div_pos hupos ha).le, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hdiv_ge1)]
    calc trapW a b c d u * u ^ (δ - 1 / 2) * Real.log (u / a)
        ≤ 1 * a ^ (δ - 1 / 2) * Real.log (d / a) :=
          mul_le_mul (mul_le_mul (trapW_le_one hab hbc hcd heq u)
            (Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)) (Real.rpow_nonneg hupos.le _) zero_le_one)
            (Real.log_le_log (div_pos hupos ha) (div_le_div_of_nonneg_right hu.2 ha.le))
            (Real.log_nonneg hdiv_ge1) (by positivity)
      _ = Real.log (d / a) * a ^ (δ - 1 / 2) := by ring
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr had)] at hni
  linarith

theorem hasDerivAt_phiFull_and_norm_le {δ a b c d : ℝ} (hδ : δ ≤ 1 / 2) (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) (heq : b - a = d - c) (t : ℝ) :
    ∃ dval : ℂ, HasDerivAt (phiFull δ a b c d) dval t ∧
      ‖dval‖ ≤ (d - a) * Real.log (d / a) * a ^ (δ - 1 / 2) :=
  ⟨phiFullDeriv δ a b c d t, hasDerivAt_phiFull hδ ha hab hbc hcd heq t,
    norm_phiFullDeriv_le hδ ha hab hbc hcd heq t⟩

/-- Single-endpoint high-frequency amplitude `e^(3/2+δ) / (Δ * s * (s + 1))` for `s = 1/2 + δ + it`. -/
def phiPoint (δ e Δ t : ℝ) : ℂ :=
  ((e ^ (3 / 2 + δ) / Δ : ℝ) : ℂ) /
    ((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))

/-- Explicit derivative of `phiPoint δ e Δ t` with respect to `t`. -/
def phiPointDeriv (δ e Δ t : ℝ) : ℂ :=
  -((e ^ (3 / 2 + δ) / Δ : ℝ) : ℂ) * ((((2 + 2 * δ : ℝ) : ℂ) + 2 * (t : ℂ) * I) * I) /
    (((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^ 2)

/-- Exact four-endpoint decomposition of `mellinTrap` on `Re(s) = 1/2 + δ`. -/
theorem mellinTrap_eq_four_points {δ a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (_heq : b - a = d - c) (t : ℝ) :
    mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) =
      (d : ℂ) ^ ((t : ℂ) * I) * phiPoint δ d (d - c) t -
      (c : ℂ) ^ ((t : ℂ) * I) * phiPoint δ c (d - c) t -
      (b : ℂ) ^ ((t : ℂ) * I) * phiPoint δ b (b - a) t +
      (a : ℂ) ^ ((t : ℂ) * I) * phiPoint δ a (b - a) t := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans_le hbc
  have hd : 0 < d := hc.trans hcd
  have hcp (e : ℝ) (he : 0 < e) :
      (e : ℂ) ^ ((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) + 1) =
        (e : ℂ) ^ ((t : ℂ) * I) * ((e ^ (3 / 2 + δ) : ℝ) : ℂ) := by
    have hexp : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) + 1 = ((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    rw [hexp, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr he.ne'),
      Complex.ofReal_cpow he.le, mul_comm]
  have hs1 : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) + 1 = ((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  unfold mellinTrap mellinEdge phiPoint
  rw [hcp d hd, hcp c hc, hcp b hb, hcp a ha, hs1]
  have hba_ne : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hab).ne'
  have hdc_ne : ((d - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hcd).ne'
  simp only [Complex.ofReal_div]
  field_simp [hba_ne, hdc_ne]
  push_cast
  ring

theorem hasDerivAt_phiPoint {δ e Δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (phiPoint δ e Δ) (phiPointDeriv δ e Δ t) t := by
  set s1 : ℝ → ℂ := fun x ↦ ((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I
  set s2 : ℝ → ℂ := fun x ↦ ((3 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I
  have hd1 : HasDerivAt s1 I t := by
    simpa [s1] using (hasDerivAt_const t (((1 / 2 + δ : ℝ) : ℂ))).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const I)
  have hd2 : HasDerivAt s2 I t := by
    simpa [s2] using (hasDerivAt_const t (((3 / 2 + δ : ℝ) : ℂ))).fun_add (Complex.ofRealCLM.hasDerivAt.mul_const I)
  have hne1 : s1 t ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s1] at this; linarith
  have hne2 : s2 t ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s2] at this; linarith
  have hden : HasDerivAt (fun x ↦ s1 x * s2 x) (I * s2 t + s1 t * I) t := hd1.mul hd2
  have hq := (hasDerivAt_const t (((e ^ (3 / 2 + δ) / Δ : ℝ) : ℂ))).div hden (mul_ne_zero hne1 hne2)
  refine hq.congr_deriv ?_
  dsimp [phiPointDeriv, s1, s2]
  have hsum : I * (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) + (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * I =
      (((2 + 2 * δ : ℝ) : ℂ) + 2 * (t : ℂ) * I) * I := by push_cast; ring
  rw [zero_mul, zero_sub, hsum]
  ring

theorem continuous_phiPointDeriv {δ e Δ : ℝ} (hδ : 0 < δ) :
    Continuous (phiPointDeriv δ e Δ) := by
  have hs1_c : Continuous (fun t : ℝ ↦ ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs2_c : Continuous (fun t : ℝ ↦ ((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hprod_c : Continuous (fun t : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
      (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := hs1_c.mul hs2_c
  have hprod_ne : ∀ t : ℝ, (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
      (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t
    refine mul_ne_zero ?_ ?_
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hinv_c : Continuous (fun t : ℝ ↦ ((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
      (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))⁻¹) := hprod_c.inv₀ hprod_ne
  have hnum_c : Continuous (fun t : ℝ ↦ -((e ^ (3 / 2 + δ) / Δ : ℝ) : ℂ) *
      ((((2 + 2 * δ : ℝ) : ℂ) + 2 * (t : ℂ) * I) * I)) :=
    continuous_const.mul ((continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).mul continuous_const)
  have heq : phiPointDeriv δ e Δ = fun t : ℝ ↦
      (-((e ^ (3 / 2 + δ) / Δ : ℝ) : ℂ) * ((((2 + 2 * δ : ℝ) : ℂ) + 2 * (t : ℂ) * I) * I)) *
      (((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))⁻¹ *
       ((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I))⁻¹) := by
    ext t; unfold phiPointDeriv; rw [sq, div_eq_mul_inv, mul_inv]
  rw [heq]
  exact hnum_c.mul (hinv_c.mul hinv_c)

theorem norm_phiPoint_le {δ e Δ t : ℝ} (he : 0 < e) (hΔ : 0 < Δ) (ht : t ≠ 0) :
    ‖phiPoint δ e Δ t‖ ≤ e ^ (3 / 2 + δ) / (Δ * t ^ 2) := by
  unfold phiPoint
  have h1 : |t| ≤ ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I); simpa using this
  have h2 : |t| ≤ ‖((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I); simpa using this
  have htpos : 0 < |t| := abs_pos.mpr ht
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (e ^ (3 / 2 + δ) / Δ) / (‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ * ‖((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖)
      ≤ (e ^ (3 / 2 + δ) / Δ) / (|t| * |t|) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul h1 h2 htpos.le (norm_nonneg _))
    _ = e ^ (3 / 2 + δ) / (Δ * t ^ 2) := by rw [← sq, sq_abs, div_div]

theorem norm_phiPointDeriv_le {δ e Δ t : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (he : 0 < e) (hΔ : 0 < Δ) (ht : 2 ≤ |t|) :
    ‖phiPointDeriv δ e Δ t‖ ≤ 4 * e ^ (3 / 2 + δ) / (Δ * |t| ^ 3) := by
  unfold phiPointDeriv
  have htpos : 0 < |t| := by linarith
  have h1 : |t| ≤ ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I); simpa using this
  have h2 : |t| ≤ ‖((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I); simpa using this
  have hnum : ‖(((2 + 2 * δ : ℝ) : ℂ) + 2 * (t : ℂ) * I) * I‖ ≤ 4 * |t| := by
    rw [norm_mul, Complex.norm_I, mul_one]
    have htr := norm_add_le (((2 + 2 * δ : ℝ) : ℂ)) (2 * (t : ℂ) * I)
    have hre : ‖((2 + 2 * δ : ℝ) : ℂ)‖ = 2 + 2 * δ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have him : ‖2 * (t : ℂ) * I‖ = 2 * |t| := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
    linarith
  have hden : |t| ^ 4 ≤ ‖((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
      (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^ 2‖ := by
    rw [norm_pow, norm_mul]
    have hmul : |t| ^ 2 ≤ ‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ * ‖((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      rw [sq]; exact mul_le_mul h1 h2 htpos.le (norm_nonneg _)
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ ≤ (‖((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖ * ‖((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
  rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (e ^ (3 / 2 + δ) / Δ) * ‖(((2 + 2 * δ : ℝ) : ℂ) + 2 * (t : ℂ) * I) * I‖ /
        ‖((((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (((3 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^ 2‖
      ≤ ((e ^ (3 / 2 + δ) / Δ) * (4 * |t|)) / |t| ^ 4 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity) hden
    _ = 4 * e ^ (3 / 2 + δ) / (Δ * |t| ^ 3) := by field_simp [hΔ.ne', htpos.ne']

/-- RH short-interval Chebyshev upper bound: `∑_{c - H ≤ k ≤ c + H} Λ(k) ≤ C * H` for `c^(3/4) ≤ H ≤ c/2`. -/
theorem vonMangoldt_short_interval_le_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃c H : ℝ⦄, 16 ≤ c → c ^ (3 / 4 : ℝ) ≤ H → H ≤ c / 2 →
      (∑ k ∈ Finset.Icc 1 ⌊c + H⌋₊,
        if c - H ≤ (k : ℝ) then (ArithmeticFunction.vonMangoldt k : ℝ) else 0) ≤ C * H := by
  obtain ⟨Cz, hCz, hbdz⟩ := norm_negLogDerivZeta_bound_of_RH hRH (σ₀ := 3 / 5) (by norm_num) (ε := 1 / 20) (by norm_num)
  obtain ⟨Ctail, hCtail, hperron⟩ := trapW_error_le_half_line hRH
    (δ := 1 / 10) (η := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨3 + (1 / Real.pi) * (200 * Cz) + 16 * Ctail, by positivity, fun c H hc16 hHlo hHhi ↦ ?_⟩
  have hcpos : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hcpos _) hHlo
  set a : ℝ := c - 3 * H / 2
  set b : ℝ := c - H
  set c' : ℝ := c + H
  set d : ℝ := c + 3 * H / 2
  have ha_ge : c / 4 ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbc : b ≤ c' := by dsimp [b, c']; linarith
  have hcd : c' < d := by dsimp [c', d]; linarith
  have heq : b - a = d - c' := by dsimp [a, b, c', d]; ring
  have hd_le : d ≤ 2 * c := by dsimp [d]; linarith
  have hdc : d - c' = H / 2 := by dsimp [c', d]; ring
  have hda : d - a = 3 * H := by dsimp [a, d]; ring
  set T : ℝ := c ^ (1 / 2 : ℝ)
  have hT_ge4 : 4 ≤ T := by
    dsimp [T]
    calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      _ ≤ c ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hc16 (by norm_num)
  set t1 : ℝ := 2 * c / H
  have ht1_ge2 : 2 ≤ t1 := by dsimp [t1]; rw [le_div_iff₀ hHpos]; linarith
  have ht1_le_T : t1 ≤ T := by
    dsimp [t1, T]
    have h1 : 2 * c / H ≤ 2 * c / c ^ (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hHlo
    have h2 : 2 * c / c ^ (3 / 4 : ℝ) = 2 * c ^ (1 / 4 : ℝ) := by
      have hc_eq : c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
      calc 2 * c / c ^ (3 / 4 : ℝ) = 2 * (c ^ (1 : ℝ) / c ^ (3 / 4 : ℝ)) := by rw [← hc_eq]; ring
        _ = 2 * c ^ (1 / 4 : ℝ) := by rw [← Real.rpow_sub hcpos]; congr 2; norm_num
    have h3 : (2 : ℝ) ≤ c ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
        _ ≤ c ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hc16 (by norm_num)
    have h4 : c ^ (1 / 4 : ℝ) * c ^ (1 / 4 : ℝ) = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hcpos]; congr 1; norm_num
    nlinarith [Real.rpow_nonneg hcpos.le (1 / 4 : ℝ)]
  -- Compare filtered sum with trapezoid sum
  have hsum_le_trap :
      (∑ k ∈ Finset.Icc 1 ⌊c + H⌋₊, if c - H ≤ (k : ℝ) then (ArithmeticFunction.vonMangoldt k : ℝ) else 0) ≤
        ∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c' d (k : ℝ) := by
    have hsub : Finset.Icc 1 ⌊c + H⌋₊ ⊆ Finset.Icc 1 ⌊d⌋₊ :=
      Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (by dsimp [d]; linarith))
    calc (∑ k ∈ Finset.Icc 1 ⌊c + H⌋₊, if c - H ≤ (k : ℝ) then (ArithmeticFunction.vonMangoldt k : ℝ) else 0)
        ≤ ∑ k ∈ Finset.Icc 1 ⌊c + H⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c' d (k : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          split_ifs with hlo
          · have hhi : (k : ℝ) ≤ c' := (Nat.le_floor_iff (by linarith)).mp hk.2
            rw [trapW_eq_one_of_mem hab hcd hlo hhi, mul_one]
          · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (trapW_nonneg hab hbc hcd heq _)
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c' d (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ ?_
          exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (trapW_nonneg hab hbc hcd heq _)
  have hp := hperron ha hab hbc hcd heq (by linarith : 2 ≤ T)
  have hmain_eq : c' - b + (d - c') = 5 * H / 2 := by dsimp [b, c', d]; ring
  have hZ_bd_all (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
      ‖negLogDerivZeta (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 2 * Cz * c ^ (1 / 40 : ℝ) := by
    have h := hbdz (σ := 3 / 5) (t := t) le_rfl (Or.inr (Or.inl (by norm_num)))
    rw [show (1 / 2 + 1 / 10 : ℝ) = 3 / 5 by norm_num]
    have h1 : |t| + 2 ≤ 2 * T := by rw [abs_of_nonneg ht0]; linarith
    have h2 : (|t| + 2) ^ (1 / 20 : ℝ) ≤ 2 * c ^ (1 / 40 : ℝ) := by
      calc (|t| + 2) ^ (1 / 20 : ℝ) ≤ (2 * T) ^ (1 / 20 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 20 : ℝ) * T ^ (1 / 20 : ℝ) := Real.mul_rpow two_pos.le (by linarith)
        _ ≤ 2 * c ^ (1 / 40 : ℝ) := by
            have h2a : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
              calc (2 : ℝ) ^ (1 / 20 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            have h2b : T ^ (1 / 20 : ℝ) = c ^ (1 / 40 : ℝ) := by
              dsimp [T]; rw [← Real.rpow_mul hcpos.le]; congr 1; norm_num
            rw [h2b]; exact mul_le_mul_of_nonneg_right h2a (by positivity)
    calc ‖negLogDerivZeta (((3 / 5 : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ Cz * (|t| + 2) ^ (1 / 20 : ℝ) := h
      _ ≤ Cz * (2 * c ^ (1 / 40 : ℝ)) := mul_le_mul_of_nonneg_left h2 hCz.le
      _ = 2 * Cz * c ^ (1 / 40 : ℝ) := by ring
  -- Split integral on [0, T] into [0, t1] and [t1, T]
  set f : ℝ → ℂ := fun t ↦
    negLogDerivZeta (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I) *
    mellinTrap a b c' d (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)
  have hf_cont : Continuous f := by
    have hZ_c : Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      apply continuous_iff_continuousAt.mpr; intro t
      have hre : 1 / 2 < ((((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)).re := by simp
      have hne1 : (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      exact ContinuousAt.comp (g := negLogDerivZeta)
        (f := fun u : ℝ ↦ (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (u : ℂ) * I))
        (differentiableAt_negLogDerivZeta hRH hre hne1).continuousAt
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt (x := t))
    have hM_c : Continuous (fun t : ℝ ↦ mellinTrap a b c' d (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      have heq_m : (fun t : ℝ ↦ mellinTrap a b c' d (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ (a : ℂ) ^ ((t : ℂ) * I) * phiFull (1 / 10) a b c' d t := by
        ext t; exact mellinTrap_eq_cpow_mul_phiFull (by norm_num) ha hab hbc hcd heq t
      rw [heq_m]
      exact ((Complex.continuous_ofReal.mul continuous_const).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiFull (by norm_num) ha hab hbc hcd heq t).continuousAt)
    exact hZ_c.mul hM_c
  have hsplit : (∫ t : ℝ in (0 : ℝ)..T, f t) = (∫ t : ℝ in (0 : ℝ)..t1, f t) + ∫ t : ℝ in t1..T, f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 t1)
      (hf_cont.intervalIntegrable t1 T)).symm
  have hpart1 : ‖∫ t : ℝ in (0 : ℝ)..t1, f t‖ ≤ 36 * Cz * H := by
    have ha_pow : a ^ ((1 / 10 : ℝ) - 1 / 2) ≤ 3 * c ^ (-(2 / 5 : ℝ)) := by
      have h1 : a ^ (-(2 / 5 : ℝ)) ≤ (c / 4) ^ (-(2 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ha_ge (by norm_num)
      have h2 : (c / 4) ^ (-(2 / 5 : ℝ)) = 4 ^ (2 / 5 : ℝ) * c ^ (-(2 / 5 : ℝ)) := by
        rw [Real.div_rpow hcpos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm]
      have h3 : (4 : ℝ) ^ (2 / 5 : ℝ) ≤ 3 := by
        have hsq : ((4 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 ≤ (3 : ℝ) ^ 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by norm_num) hsq
      rw [show (1 / 10 : ℝ) - 1 / 2 = -(2 / 5 : ℝ) by norm_num]
      exact (h2 ▸ h1).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) t1, ‖f t‖ ≤ 18 * Cz * H * c ^ (-(3 / 8 : ℝ)) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hz := hZ_bd_all t ht.1.le (ht.2.trans ht1_le_T)
      have hm : ‖mellinTrap a b c' d (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 9 * H * c ^ (-(2 / 5 : ℝ)) := by
        rw [mellinTrap_eq_cpow_mul_phiFull (by norm_num) ha hab hbc hcd heq t, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos ha]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
        calc ‖phiFull (1 / 10) a b c' d t‖ ≤ (d - a) * a ^ ((1 / 10 : ℝ) - 1 / 2) :=
              norm_phiFull_le (by norm_num) ha hab hbc hcd heq t
          _ ≤ (3 * H) * (3 * c ^ (-(2 / 5 : ℝ))) := by rw [hda]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
          _ = 9 * H * c ^ (-(2 / 5 : ℝ)) := by ring
      dsimp [f]; rw [norm_mul]
      calc ‖negLogDerivZeta (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
            ‖mellinTrap a b c' d (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ (2 * Cz * c ^ (1 / 40 : ℝ)) * (9 * H * c ^ (-(2 / 5 : ℝ))) :=
            mul_le_mul hz hm (norm_nonneg _) (by positivity)
        _ = 18 * Cz * H * (c ^ (1 / 40 : ℝ) * c ^ (-(2 / 5 : ℝ))) := by ring
        _ = 18 * Cz * H * c ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_add hcpos]; congr 2; norm_num
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos (by linarith)] at hni
    have hc58 : c ^ (5 / 8 : ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)).trans hHlo
    have hmul_c : c * c ^ (-(3 / 8 : ℝ)) = c ^ (5 / 8 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hcpos]; congr 1; norm_num
    calc ‖∫ t : ℝ in (0 : ℝ)..t1, f t‖
        ≤ 18 * Cz * H * c ^ (-(3 / 8 : ℝ)) * (2 * c / H) := hni
      _ = 36 * Cz * (c * c ^ (-(3 / 8 : ℝ))) := by field_simp [hHpos.ne']; ring
      _ = 36 * Cz * c ^ (5 / 8 : ℝ) := by rw [hmul_c]
      _ ≤ 36 * Cz * H := mul_le_mul_of_nonneg_left hc58 (by positivity)
  have hpart2 : ‖∫ t : ℝ in t1..T, f t‖ ≤ 128 * Cz * H := by
    have hd_pow : d ^ (3 / 2 + (1 / 10 : ℝ)) ≤ 4 * c ^ (8 / 5 : ℝ) := by
      have h1 : d ^ (8 / 5 : ℝ) ≤ (2 * c) ^ (8 / 5 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hd_le (by norm_num)
      have h2 : (2 * c) ^ (8 / 5 : ℝ) = 2 ^ (8 / 5 : ℝ) * c ^ (8 / 5 : ℝ) :=
        Real.mul_rpow two_pos.le hcpos.le
      have h3 : (2 : ℝ) ^ (8 / 5 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (8 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      rw [show (3 / 2 : ℝ) + 1 / 10 = 8 / 5 by norm_num]
      exact (h2 ▸ h1).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    set M2 : ℝ := 64 * Cz * c ^ (13 / 8 : ℝ) / H
    have hpt : ∀ t ∈ Set.Ioc t1 T, ‖f t‖ ≤ M2 * (t ^ 2)⁻¹ := by
      intro t ht
      have htpos : 0 < t := lt_trans (by linarith) ht.1
      have hz := hZ_bd_all t htpos.le ht.2
      have hm := norm_mellinTrap_le ha hab hbc hcd heq (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 10) htpos.ne'
      rw [show (1 / 2 + 1 / 10 : ℝ) + 1 = 3 / 2 + 1 / 10 by norm_num, hdc] at hm
      dsimp [f]; rw [norm_mul]
      calc ‖negLogDerivZeta (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)‖ *
            ‖mellinTrap a b c' d (((1 / 2 + 1 / 10 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ (2 * Cz * c ^ (1 / 40 : ℝ)) * (4 * (4 * c ^ (8 / 5 : ℝ)) / (H / 2 * t ^ 2)) :=
            mul_le_mul hz (hm.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd_pow (by norm_num)) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = 64 * Cz * (c ^ (1 / 40 : ℝ) * c ^ (8 / 5 : ℝ)) / H * (t ^ 2)⁻¹ := by
            field_simp [hHpos.ne', htpos.ne']; ring
        _ = M2 * (t ^ 2)⁻¹ := by
            dsimp [M2]; rw [← Real.rpow_add hcpos]; congr 4; norm_num
    have hdom_int : IntervalIntegrable (fun t : ℝ ↦ M2 * (t ^ 2)⁻¹) volume t1 T := by
      have hc_inv : ContinuousOn (fun t : ℝ ↦ M2 * (t ^ 2)⁻¹) (Set.uIcc t1 T) := by
        rw [Set.uIcc_of_le ht1_le_T]
        exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1, ht1_ge2] : (0 : ℝ) < t).ne')
      exact hc_inv.intervalIntegrable
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht1_le_T (ae_of_all _ hpt) hdom_int
    have heval : (∫ t : ℝ in t1..T, M2 * (t ^ 2)⁻¹) = M2 * (t1⁻¹ - T⁻¹) := by
      rw [intervalIntegral.integral_const_mul]
      have hd_inv : ∀ t ∈ Set.uIcc t1 T, HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((t ^ 2)⁻¹) t := by
        intro t ht; rw [Set.uIcc_of_le ht1_le_T] at ht
        have hne : t ≠ 0 := by linarith [ht.1, ht1_ge2]
        exact ((hasDerivAt_inv hne).neg).congr_deriv (by ring)
      have hc_inv : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc t1 T) := by
        rw [Set.uIcc_of_le ht1_le_T]
        exact (continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1, ht1_ge2] : (0 : ℝ) < t).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hc_inv.intervalIntegrable]
      ring
    have hsub_le : t1⁻¹ - T⁻¹ ≤ t1⁻¹ := by
      have hTinv : 0 ≤ T⁻¹ := by positivity
      linarith
    have hc58 : c ^ (5 / 8 : ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)).trans hHlo
    have hdiv_c : c ^ (13 / 8 : ℝ) / c = c ^ (5 / 8 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one c]
      rw [← Real.rpow_sub hcpos]; congr 1; norm_num
    calc ‖∫ t : ℝ in t1..T, f t‖
        ≤ M2 * (t1⁻¹ - T⁻¹) := heval ▸ hle
      _ ≤ M2 * t1⁻¹ := mul_le_mul_of_nonneg_left hsub_le (by dsimp [M2]; positivity)
      _ = 32 * Cz * (c ^ (13 / 8 : ℝ) / c) := by
          dsimp [M2, t1]; field_simp [hHpos.ne', hcpos.ne']; ring
      _ = 32 * Cz * c ^ (5 / 8 : ℝ) := by rw [hdiv_c]
      _ ≤ 128 * Cz * H := by nlinarith
  have htail_le : d ^ (3 / 2 + (1 / 10 : ℝ)) / ((d - c') * T ^ (1 - (1 / 20 : ℝ))) ≤ 16 * H := by
    have hd_pow : d ^ (3 / 2 + (1 / 10 : ℝ)) ≤ 4 * c ^ (8 / 5 : ℝ) := by
      have h1 : d ^ (8 / 5 : ℝ) ≤ (2 * c) ^ (8 / 5 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hd_le (by norm_num)
      have h2 : (2 * c) ^ (8 / 5 : ℝ) = 2 ^ (8 / 5 : ℝ) * c ^ (8 / 5 : ℝ) :=
        Real.mul_rpow two_pos.le hcpos.le
      have h3 : (2 : ℝ) ^ (8 / 5 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (8 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      rw [show (3 / 2 : ℝ) + 1 / 10 = 8 / 5 by norm_num]
      exact (h2 ▸ h1).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    have hT_pow : T ^ (1 - (1 / 20 : ℝ)) = c ^ (19 / 40 : ℝ) := by
      dsimp [T]; rw [← Real.rpow_mul hcpos.le]; congr 1; norm_num
    rw [hdc, hT_pow]
    calc d ^ (3 / 2 + (1 / 10 : ℝ)) / (H / 2 * c ^ (19 / 40 : ℝ))
        ≤ (4 * c ^ (8 / 5 : ℝ)) / (c ^ (3 / 4 : ℝ) / 2 * c ^ (19 / 40 : ℝ)) :=
          div_le_div₀ (by positivity) hd_pow (by positivity)
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hHlo two_pos.le) (by positivity))
      _ = 8 * (c ^ (8 / 5 : ℝ) / (c ^ (3 / 4 : ℝ) * c ^ (19 / 40 : ℝ))) := by ring
      _ = 8 * c ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_add hcpos, ← Real.rpow_sub hcpos]; congr 2; norm_num
      _ ≤ 8 * H := mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num : (3 / 8 : ℝ) ≤ 3 / 4)).trans hHlo) (by norm_num)
      _ ≤ 16 * H := by linarith
  have hint_tot : ‖∫ t : ℝ in (0 : ℝ)..T, f t‖ ≤ 200 * Cz * H := by
    rw [hsplit]
    have ht := norm_add_le (∫ t : ℝ in (0 : ℝ)..t1, f t) (∫ t : ℝ in t1..T, f t)
    have hnn : 0 ≤ Cz * H := by positivity
    linarith
  have habs := (abs_le.mp hp).2
  rw [hmain_eq] at habs
  have h1 : (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T, f t‖ ≤ (1 / Real.pi) * (200 * Cz * H) :=
    mul_le_mul_of_nonneg_left hint_tot (by positivity)
  have h2 : Ctail * (d ^ (3 / 2 + (1 / 10 : ℝ)) / ((d - c') * T ^ (1 - (1 / 20 : ℝ)))) ≤ Ctail * (16 * H) :=
    mul_le_mul_of_nonneg_left htail_le hCtail.le
  calc (∑ k ∈ Finset.Icc 1 ⌊c + H⌋₊, if c - H ≤ (k : ℝ) then (ArithmeticFunction.vonMangoldt k : ℝ) else 0)
      ≤ ∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c' d (k : ℝ) := hsum_le_trap
    _ ≤ 5 * H / 2 + (1 / Real.pi) * (200 * Cz * H) + Ctail * (16 * H) := by linarith
    _ ≤ (3 + (1 / Real.pi) * (200 * Cz) + 16 * Ctail) * H := by linarith

end GouQualitativeRatiosSquareIntervals
