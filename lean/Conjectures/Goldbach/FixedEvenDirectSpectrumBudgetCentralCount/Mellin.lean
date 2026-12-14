import Mathlib
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Window

open MeasureTheory Real Filter Set Topology
open FixedEvenDirectSpectrumBudgetCentralCount.Window

noncomputable section
namespace FixedEvenDirectSpectrumBudgetCentralCount.Mellin

/-!
### Definitions of radial kernels and model Mellin transforms
-/

def Pwin (B v r : ℝ) : ℝ := W B (1 / 2) (v * r) * W B (1 / 2) (v * (1 - r))

def H0 (B r : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (101 / 100 : ℝ) * Pwin B v r

def Hlog (B r : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r

def Hc (B r u : ℝ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
    ((v * Pwin B v r : ℝ) : ℂ)

def Mod (B v : ℝ) : ℝ :=
  v * ∫ r in Icc (0 : ℝ) 1, Pwin B v r

def ModC (B u : ℝ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
    ((Mod B v : ℝ) : ℂ)

/-!
### Elementary real inequalities and change of variables
-/

lemma integral_Ioi_zero_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ v in Ioi (0 : ℝ), f v) = ∫ τ : ℝ, Real.exp τ • f (Real.exp τ) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ Real.exp_pos y, fun hx => ⟨Real.log x, Real.exp_log hx⟩⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos τ)]

lemma integrableOn_Ioi_zero_iff_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    IntegrableOn f (Ioi (0 : ℝ)) ↔ Integrable (fun τ : ℝ => Real.exp τ • f (Real.exp τ)) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ Real.exp_pos y, fun hx => ⟨Real.log x, Real.exp_log hx⟩⟩
  rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    integrableOn_univ]
  refine integrable_congr (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos τ)]

lemma abs_half_log_ratio_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * |r - 1 / 2| ≤ |(1 / 2 : ℝ) * Real.log (r / (1 - r))| := by
  have hlog_ge : ∀ x : ℝ, 0 ≤ x → x < 1 → 2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
    intro x hx0 hx1
    let φ : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
    have hderiv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt φ (2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h1p : 0 < 1 + t := by linarith [ht.1]
      have h1m : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
      have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).log h1m.ne'
      have h3 : HasDerivAt (fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u)
          (1 / (1 + t) - (-1 / (1 - t)) - 2) t :=
        (h1.sub h2).sub (by simpa using (hasDerivAt_id t).const_mul 2)
      have hEq : φ =ᶠ[𝓝 t] fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [ht.1], ht.2⟩)] with u hu
        unfold φ
        rw [Real.log_div (by linarith [hu.1]) (by linarith [hu.2])]
      have h4 := h3.congr_of_eventuallyEq hEq
      refine h4.congr_deriv ?_
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1p.ne', h1m.ne', hne]; ring
    have hmono : MonotoneOn φ (Ico (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        exact (hderiv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv]
        have h1m : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        positivity
    have h0 : φ 0 ≤ φ x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
    simp only [φ, add_zero, sub_zero, div_one, Real.log_one, mul_zero] at h0
    linarith
  set x : ℝ := 2 * |r - 1 / 2|
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have : |r - 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    unfold x; linarith
  have habs_log : |Real.log (r / (1 - r))| = Real.log ((1 + x) / (1 - x)) := by
    rcases le_total (1 / 2) r with hr | hr
    · have hx_eq : x = 2 * r - 1 := by unfold x; rw [abs_of_nonneg (by linarith)]; ring
      have hrat : (1 + x) / (1 - x) = r / (1 - r) := by
        rw [hx_eq]
        have h1 : 1 - (2 * r - 1) = 2 * (1 - r) := by ring
        have h2 : 1 + (2 * r - 1) = 2 * r := by ring
        rw [h1, h2]; field_simp [(by linarith : 1 - r ≠ 0)]
      have hge1 : 1 ≤ r / (1 - r) := (one_le_div (by linarith)).mpr (by linarith)
      rw [hrat, abs_of_nonneg (Real.log_nonneg hge1)]
    · have hx_eq : x = 1 - 2 * r := by unfold x; rw [abs_of_nonpos (by linarith)]; ring
      have hrat : (1 + x) / (1 - x) = (1 - r) / r := by
        rw [hx_eq]
        have h1 : 1 + (1 - 2 * r) = 2 * (1 - r) := by ring
        have h2 : 1 - (1 - 2 * r) = 2 * r := by ring
        rw [h1, h2]; field_simp [hr0.ne']
      have hge1 : 1 ≤ (1 - r) / r := (one_le_div hr0).mpr (by linarith)
      have hneg : Real.log (r / (1 - r)) = -Real.log ((1 - r) / r) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg hge1), hrat]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), habs_log]
  linarith [hlog_ge x hx0 hx1]

lemma integral_inv_one_add_B_abs_sq {B : ℝ} (hB : 0 < B) :
    (∫ y : ℝ, (1 + B * |y|)⁻¹ ^ 2) = 2 / B := by
  have h1 : (∫ u in Ioi (0 : ℝ), (1 + u)⁻¹ ^ 2) = 1 := by
    let F : ℝ → ℝ := fun u => -(1 + u)⁻¹
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F ((1 + u)⁻¹ ^ 2) u := by
      intro u hu
      have hpos : 0 < 1 + u := by linarith [mem_Ici.mp hu]
      have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hinv := hd.inv hpos.ne'
      refine hinv.fun_neg.congr_deriv ?_
      rw [inv_pow]; field_simp [hpos.ne']
    have htend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => (1 + u)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
      simpa [F] using h1.neg
    have hint : IntegrableOn (fun u : ℝ => (1 + u)⁻¹ ^ 2) (Ioi (0 : ℝ)) := by
      have hcont : ContinuousOn (fun u : ℝ => (1 + u)⁻¹ ^ 2) (Ioi (0 : ℝ)) := by
        refine (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_).pow 2
        intro u hu
        have hu0 : 0 < u := mem_Ioi.mp hu
        exact (by linarith : 0 < 1 + u).ne'
      refine (integrable_inv_one_add_sq.integrableOn.const_mul 2).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [Real.norm_of_nonneg (by positivity), inv_pow, inv_eq_one_div,
        show 2 * (1 + u ^ 2)⁻¹ = 2 / (1 + u ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (u - 1)]
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa [F] using hval
  have h2 : (∫ u : ℝ, (1 + |u|)⁻¹ ^ 2) = 2 := by
    rw [integral_comp_abs (f := fun u => (1 + u)⁻¹ ^ 2), h1]; ring
  have hsub := Measure.integral_comp_mul_left (fun u : ℝ => (1 + |u|)⁻¹ ^ 2) B
  rw [smul_eq_mul, abs_inv, abs_of_pos hB, h2] at hsub
  have heq : (fun y : ℝ => (1 + B * |y|)⁻¹ ^ 2) = fun y : ℝ => (1 + |B * y|)⁻¹ ^ 2 := by
    funext y; rw [abs_mul, abs_of_pos hB]
  rw [heq, hsub]; ring

lemma integrable_inv_one_add_B_abs_sq {B : ℝ} (hB : 0 < B) :
    Integrable (fun y : ℝ => (1 + B * |y|)⁻¹ ^ 2) := by
  have h0 : Integrable (fun u : ℝ => (1 + |u|)⁻¹ ^ 2) := by
    have hcont : Continuous (fun u : ℝ => (1 + |u|)⁻¹ ^ 2) :=
      ((continuous_const.add continuous_abs).inv₀
        (fun u => (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg u)).ne')).pow 2
    refine (integrable_inv_one_add_sq.const_mul 2).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity), inv_pow, inv_eq_one_div,
      show 2 * (1 + u ^ 2)⁻¹ = 2 / (1 + u ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]
  have h1 := h0.comp_mul_left' hB.ne'
  refine h1.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [abs_mul, abs_of_pos hB]

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h1.cexp
  have hcont : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbd : ‖∫ y in (0 : ℝ)..θ, Complex.exp ((y : ℂ) * Complex.I) * Complex.I‖ ≤ 1 * |θ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa using hbd

/-!
### Core algebraic reduction for `H0` and `Hlog`
-/

private lemma exp_cancel_core (y δ : ℝ) :
    (101 / 100 : ℝ) * y + (201 / 100 : ℝ) * |δ| - 2 * η₀ * (|y + δ| + |y - δ|) ≤
      -(3 / 100 : ℝ) * |y| - (3 / 100 : ℝ) * |δ| := by
  have hmax : |y + δ| + |y - δ| = 2 * max |y| |δ| := by
    rcases le_total |y| |δ| with h | h
    · rw [max_eq_right h]
      rcases le_total 0 δ with hδ | hδ
      · rw [abs_of_nonneg hδ] at h ⊢
        rw [abs_of_nonneg (by linarith [(abs_le.mp h).1]),
            abs_of_nonpos (by linarith [(abs_le.mp h).2])]; ring
      · rw [abs_of_nonpos hδ] at h ⊢
        rw [abs_of_nonpos (by linarith [(abs_le.mp h).2]),
            abs_of_nonneg (by linarith [(abs_le.mp h).1])]; ring
    · rw [max_eq_left h]
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy] at h ⊢
        rw [abs_of_nonneg (by linarith [(abs_le.mp h).1]),
            abs_of_nonneg (by linarith [(abs_le.mp h).2])]; ring
      · rw [abs_of_nonpos hy] at h ⊢
        rw [abs_of_nonpos (by linarith [(abs_le.mp h).2]),
            abs_of_nonpos (by linarith [(abs_le.mp h).1])]; ring
  rw [hmax]
  unfold η₀
  have h1 : y ≤ |y| := le_abs_self y
  have h2 : |y| ≤ max |y| |δ| := le_max_left _ _
  have h3 : |δ| ≤ max |y| |δ| := le_max_right _ _
  linarith

private lemma cosh_half_log_ratio {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.cosh ((1 / 2 : ℝ) * Real.log (r / (1 - r))) = (4 * r * (1 - r)) ^ (-(1 / 2 : ℝ)) := by
  have h1r : 0 < 1 - r := by linarith
  have h4 : 0 < 4 * r * (1 - r) := by positivity
  rw [Real.cosh_eq, Real.rpow_def_of_pos h4]
  have hpos1 : Real.exp ((1 / 2 : ℝ) * Real.log (r / (1 - r))) = Real.sqrt r / Real.sqrt (1 - r) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hr0 h1r), Real.div_rpow hr0.le h1r.le,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hpos2 : Real.exp (-((1 / 2 : ℝ) * Real.log (r / (1 - r)))) = Real.sqrt (1 - r) / Real.sqrt r := by
    rw [Real.exp_neg, hpos1, inv_div]
  have hpos3 : Real.exp (Real.log (4 * r * (1 - r)) * -(1 / 2)) =
      1 / (2 * Real.sqrt r * Real.sqrt (1 - r)) := by
    rw [← Real.rpow_def_of_pos h4, Real.rpow_neg h4.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * r), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [hpos1, hpos2, hpos3]
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  have hs1r : Real.sqrt (1 - r) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
  field_simp [hsr, hs1r]
  rw [Real.sq_sqrt hr0.le, Real.sq_sqrt h1r.le]
  ring

private lemma neg_c_le_abs_delta {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ -((1 / 2 : ℝ) * Real.log (4 * r * (1 - r))) ∧
    -((1 / 2 : ℝ) * Real.log (4 * r * (1 - r))) ≤ |(1 / 2 : ℝ) * Real.log (r / (1 - r))| := by
  have h4_pos : 0 < 4 * r * (1 - r) := by nlinarith
  have h4_le1 : 4 * r * (1 - r) ≤ 1 := by nlinarith [sq_nonneg (2 * r - 1)]
  have h0 : 0 ≤ -((1 / 2 : ℝ) * Real.log (4 * r * (1 - r))) := by
    have := Real.log_nonpos h4_pos.le h4_le1; linarith
  have hcosh := cosh_half_log_ratio hr0 hr1
  have hcosh_le : Real.cosh ((1 / 2 : ℝ) * Real.log (r / (1 - r))) ≤
      Real.exp |(1 / 2 : ℝ) * Real.log (r / (1 - r))| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have : Real.exp (-|(1 / 2 : ℝ) * Real.log (r / (1 - r))|) ≤
        Real.exp |(1 / 2 : ℝ) * Real.log (r / (1 - r))| :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg ((1 / 2 : ℝ) * Real.log (r / (1 - r)))])
    linarith
  have hexp_c : Real.exp (-((1 / 2 : ℝ) * Real.log (4 * r * (1 - r)))) =
      (4 * r * (1 - r)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos h4_pos]; congr 1; ring
  rw [hcosh, ← hexp_c, Real.exp_le_exp] at hcosh_le
  exact ⟨h0, hcosh_le⟩

lemma Pwin_nonneg {B : ℝ} (hM : 0 < M B (1 / 2)) (v r : ℝ) : 0 ≤ Pwin B v r :=
  mul_nonneg (W_nonneg hM.le _) (W_nonneg hM.le _)

private lemma Pwin_exp_bound {B C_W : ℝ} (hB : 1 ≤ B) (hCW : 0 < C_W)
    (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (τ : ℝ) :
    let c := (1 / 2 : ℝ) * Real.log (4 * r * (1 - r))
    let δ := (1 / 2 : ℝ) * Real.log (r / (1 - r))
    let y := τ + c
    Real.exp τ * ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r) ≤
      C_W ^ 2 * B ^ 2 * Real.exp (-(3 / 100 : ℝ) * |y| - (3 / 100 : ℝ) * |δ|) /
        ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) := by
  intro c δ y
  have h1r : 0 < 1 - r := by linarith
  have h4 : 0 < 4 * r * (1 - r) := by positivity
  have heτ : 0 < Real.exp τ := Real.exp_pos τ
  have hW1 := hW (Real.exp τ * r) (mul_pos heτ hr0)
  have hW2 := hW (Real.exp τ * (1 - r)) (mul_pos heτ h1r)
  have hlog1 : Real.log (2 * (Real.exp τ * r)) = y + δ := by
    have hmul : 2 * (Real.exp τ * r) = Real.exp τ * (2 * r) := by ring
    rw [hmul, Real.log_mul heτ.ne' (by positivity), Real.log_exp]
    have h1 : Real.log (4 * r * (1 - r)) = Real.log (2 * r) + Real.log (2 * (1 - r)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    have h2 : Real.log (r / (1 - r)) = Real.log (2 * r) - Real.log (2 * (1 - r)) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
    unfold y c δ; linarith
  have hlog2 : Real.log (2 * (Real.exp τ * (1 - r))) = y - δ := by
    have hmul : 2 * (Real.exp τ * (1 - r)) = Real.exp τ * (2 * (1 - r)) := by ring
    rw [hmul, Real.log_mul heτ.ne' (by positivity), Real.log_exp]
    have h1 : Real.log (4 * r * (1 - r)) = Real.log (2 * r) + Real.log (2 * (1 - r)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    have h2 : Real.log (r / (1 - r)) = Real.log (2 * r) - Real.log (2 * (1 - r)) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
    unfold y c δ; linarith
  rw [hlog1] at hW1
  rw [hlog2] at hW2
  have hW1_nn : 0 ≤ W B (1 / 2) (Real.exp τ * r) := W_nonneg hM.le _
  have hW2_nn : 0 ≤ W B (1 / 2) (Real.exp τ * (1 - r)) := W_nonneg hM.le _
  have hpow_r : (2 * (Real.exp τ * r)) ^ (-(1 / 2 : ℝ)) *
      (2 * (Real.exp τ * (1 - r))) ^ (-(1 / 2 : ℝ)) =
      Real.exp (-τ) * Real.exp (-c) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hprod : 2 * (Real.exp τ * r) * (2 * (Real.exp τ * (1 - r))) =
        (Real.exp τ) ^ 2 * (4 * r * (1 - r)) := by ring
    rw [hprod, Real.mul_rpow (by positivity) h4.le,
      ← Real.rpow_natCast (Real.exp τ) 2, ← Real.rpow_mul heτ.le]
    have hex1 : (Real.exp τ) ^ ((2 : ℕ) * -(1 / 2 : ℝ)) = Real.exp (-τ) := by
      rw [← Real.exp_mul]; congr 1; norm_num
    have hex2 : (4 * r * (1 - r)) ^ (-(1 / 2 : ℝ)) = Real.exp (-c) := by
      rw [Real.rpow_def_of_pos h4]; unfold c; congr 1; ring
    rw [hex1, hex2]
  have hP_le : Pwin B (Real.exp τ) r ≤
      C_W ^ 2 * B ^ 2 * Real.exp (-τ) * Real.exp (-c) *
        Real.exp (-2 * η₀ * (|y + δ| + |y - δ|)) /
        ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) := by
    have hmul := mul_le_mul hW1 hW2 hW2_nn (by positivity)
    refine hmul.trans_eq ?_
    rw [div_mul_div_comm]
    congr 1
    calc C_W * B * (2 * (Real.exp τ * r)) ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * η₀ * |y + δ|) *
            (C_W * B * (2 * (Real.exp τ * (1 - r))) ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * η₀ * |y - δ|))
        = C_W ^ 2 * B ^ 2 *
            ((2 * (Real.exp τ * r)) ^ (-(1 / 2 : ℝ)) * (2 * (Real.exp τ * (1 - r))) ^ (-(1 / 2 : ℝ))) *
            (Real.exp (-2 * η₀ * |y + δ|) * Real.exp (-2 * η₀ * |y - δ|)) := by ring
      _ = C_W ^ 2 * B ^ 2 * (Real.exp (-τ) * Real.exp (-c)) *
            Real.exp (-2 * η₀ * (|y + δ| + |y - δ|)) := by
          rw [hpow_r]
          congr 1
          rw [← Real.exp_add]
          congr 1; ring
      _ = C_W ^ 2 * B ^ 2 * Real.exp (-τ) * Real.exp (-c) *
            Real.exp (-2 * η₀ * (|y + δ| + |y - δ|)) := by ring
  have hfac_eq : Real.exp τ * (Real.exp τ) ^ (101 / 100 : ℝ) * Real.exp (-τ) =
      Real.exp ((101 / 100 : ℝ) * τ) := by
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hc_bd := neg_c_le_abs_delta hr0 hr1
  have hexp_le : Real.exp ((101 / 100 : ℝ) * τ) * Real.exp (-c) *
      Real.exp (-2 * η₀ * (|y + δ| + |y - δ|)) ≤
      Real.exp (-(3 / 100 : ℝ) * |y| - (3 / 100 : ℝ) * |δ|) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hτ : τ = y - c := by unfold y; ring
    rw [hτ]
    have hcore := exp_cancel_core y δ
    have hcd : -c ≤ |δ| := hc_bd.2
    have hc1 : (101 / 100 : ℝ) * (y - c) + -c = (101 / 100 : ℝ) * y + (201 / 100 : ℝ) * (-c) := by ring
    linarith
  have hB0 : 0 < B := by linarith
  calc Real.exp τ * ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r)
      = (Real.exp τ * (Real.exp τ) ^ (101 / 100 : ℝ)) * Pwin B (Real.exp τ) r := by ring
    _ ≤ (Real.exp τ * (Real.exp τ) ^ (101 / 100 : ℝ)) *
          (C_W ^ 2 * B ^ 2 * Real.exp (-τ) * Real.exp (-c) *
            Real.exp (-2 * η₀ * (|y + δ| + |y - δ|)) /
            ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2)) :=
        mul_le_mul_of_nonneg_left hP_le (by positivity)
    _ = C_W ^ 2 * B ^ 2 *
          (Real.exp τ * (Real.exp τ) ^ (101 / 100 : ℝ) * Real.exp (-τ) * Real.exp (-c) *
            Real.exp (-2 * η₀ * (|y + δ| + |y - δ|))) /
          ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) := by ring
    _ = C_W ^ 2 * B ^ 2 *
          (Real.exp ((101 / 100 : ℝ) * τ) * Real.exp (-c) *
            Real.exp (-2 * η₀ * (|y + δ| + |y - δ|))) /
          ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) := by rw [hfac_eq]
    _ ≤ C_W ^ 2 * B ^ 2 * Real.exp (-(3 / 100 : ℝ) * |y| - (3 / 100 : ℝ) * |δ|) /
          ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) := by gcongr

lemma continuousOn_Pwin (B r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun v => Pwin B v r) (Ioi (0 : ℝ)) := by
  have h1r : 0 < 1 - r := by linarith
  have hW_cont (a : ℝ) (ha : 0 < a) : ContinuousOn (fun v : ℝ => W B (1 / 2) (v * a)) (Ioi (0 : ℝ)) := by
    have heq : EqOn (fun v : ℝ => W B (1 / 2) (v * a))
        (fun v : ℝ => (v * a / (1 / 2)) ^ (-(1 / 2 : ℝ)) *
          (g B (Real.log (v * a / (1 / 2)))) ^ 2 / ((1 / 2) * M B (1 / 2))) (Ioi (0 : ℝ)) := by
      intro v hv; dsimp only; unfold W; rw [ite_eq_left (mul_pos (mem_Ioi.mp hv) ha)]
    refine ContinuousOn.congr ?_ heq
    have hpos : ∀ v ∈ Ioi (0 : ℝ), v * a / (1 / 2) ≠ 0 := fun v hv => by
      have : 0 < v := mem_Ioi.mp hv; positivity
    have h1 : ContinuousOn (fun v : ℝ => (v * a / (1 / 2)) ^ (-(1 / 2 : ℝ))) (Ioi (0 : ℝ)) :=
      (continuousOn_id.mul continuousOn_const |>.div_const _).rpow_const (fun v hv => Or.inl (hpos v hv))
    have h2 : ContinuousOn (fun v : ℝ => (g B (Real.log (v * a / (1 / 2)))) ^ 2) (Ioi (0 : ℝ)) :=
      (((continuous_g B).comp_continuousOn
        ((continuousOn_id.mul continuousOn_const |>.div_const _).log hpos))).pow 2
    exact (h1.mul h2).div_const _
  exact (hW_cont r hr0).mul (hW_cont (1 - r) h1r)

private lemma inv_sq_prod_bound {B : ℝ} (hB : 0 < B) (y δ : ℝ) :
    1 / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) ≤
      (1 + B * |δ|)⁻¹ ^ 2 * ((1 + B * |y + δ|)⁻¹ ^ 2 + (1 + B * |y - δ|)⁻¹ ^ 2) := by
  have h1 : 0 < 1 + B * |y + δ| := by positivity
  have h2 : 0 < 1 + B * |y - δ| := by positivity
  have hmax : |δ| ≤ max |y + δ| |y - δ| := by
    have : 2 * |δ| ≤ |y + δ| + |y - δ| := by
      have htri := abs_sub (y + δ) (y - δ)
      have hsub : (y + δ) - (y - δ) = 2 * δ := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      exact htri
    rcases le_total |y + δ| |y - δ| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rcases le_total |y + δ| |y - δ| with h | h
  · have hδ : |δ| ≤ |y - δ| := hmax.trans (by rw [max_eq_right h])
    have hle : (1 + B * |y - δ|)⁻¹ ^ 2 ≤ (1 + B * |δ|)⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    calc 1 / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2)
        = (1 + B * |y - δ|)⁻¹ ^ 2 * (1 + B * |y + δ|)⁻¹ ^ 2 := by rw [inv_pow, inv_pow, one_div, mul_inv]; ring
      _ ≤ (1 + B * |δ|)⁻¹ ^ 2 * (1 + B * |y + δ|)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (1 + B * |δ|)⁻¹ ^ 2 * ((1 + B * |y + δ|)⁻¹ ^ 2 + (1 + B * |y - δ|)⁻¹ ^ 2) := by
          gcongr; linarith [sq_nonneg (1 + B * |y - δ|)⁻¹]
  · have hδ : |δ| ≤ |y + δ| := hmax.trans (by rw [max_eq_left h])
    have hle : (1 + B * |y + δ|)⁻¹ ^ 2 ≤ (1 + B * |δ|)⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    calc 1 / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2)
        = (1 + B * |y + δ|)⁻¹ ^ 2 * (1 + B * |y - δ|)⁻¹ ^ 2 := by rw [inv_pow, inv_pow, one_div, mul_inv]
      _ ≤ (1 + B * |δ|)⁻¹ ^ 2 * (1 + B * |y - δ|)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (1 + B * |δ|)⁻¹ ^ 2 * ((1 + B * |y + δ|)⁻¹ ^ 2 + (1 + B * |y - δ|)⁻¹ ^ 2) := by
          gcongr; linarith [sq_nonneg (1 + B * |y + δ|)⁻¹]

private lemma log_inv_sq_prod_bound {B : ℝ} (hB : 0 < B) (y δ : ℝ) :
    (|y + δ| + |y - δ|) / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) ≤
      (2 / B) * (1 + B * |δ|)⁻¹ * ((1 + B * |y + δ|)⁻¹ ^ 2 + (1 + B * |y - δ|)⁻¹ ^ 2) := by
  have h1 : 0 < 1 + B * |y + δ| := by positivity
  have h2 : 0 < 1 + B * |y - δ| := by positivity
  have hmax : |δ| ≤ max |y + δ| |y - δ| := by
    have : 2 * |δ| ≤ |y + δ| + |y - δ| := by
      have htri := abs_sub (y + δ) (y - δ)
      have hsub : (y + δ) - (y - δ) = 2 * δ := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      exact htri
    rcases le_total |y + δ| |y - δ| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rcases le_total |y + δ| |y - δ| with h | h
  · have hδ : |δ| ≤ |y - δ| := hmax.trans (by rw [max_eq_right h])
    have hnum : |y + δ| + |y - δ| ≤ (2 / B) * (1 + B * |y - δ|) := by
      have : 2 * |y - δ| = (2 / B) * (B * |y - δ|) := by field_simp [hB.ne']
      linarith [show (0 : ℝ) < 2 / B by positivity]
    have hinv : (1 + B * |y - δ|)⁻¹ ≤ (1 + B * |δ|)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    calc (|y + δ| + |y - δ|) / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2)
        ≤ ((2 / B) * (1 + B * |y - δ|)) / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 / B) * (1 + B * |y - δ|)⁻¹ * (1 + B * |y + δ|)⁻¹ ^ 2 := by
          rw [inv_pow]; field_simp [h1.ne', h2.ne']
      _ ≤ (2 / B) * (1 + B * |δ|)⁻¹ * (1 + B * |y + δ|)⁻¹ ^ 2 := by gcongr
      _ ≤ (2 / B) * (1 + B * |δ|)⁻¹ * ((1 + B * |y + δ|)⁻¹ ^ 2 + (1 + B * |y - δ|)⁻¹ ^ 2) := by
          gcongr; linarith [sq_nonneg (1 + B * |y - δ|)⁻¹]
  · have hδ : |δ| ≤ |y + δ| := hmax.trans (by rw [max_eq_left h])
    have hnum : |y + δ| + |y - δ| ≤ (2 / B) * (1 + B * |y + δ|) := by
      have : 2 * |y + δ| = (2 / B) * (B * |y + δ|) := by field_simp [hB.ne']
      linarith [show (0 : ℝ) < 2 / B by positivity]
    have hinv : (1 + B * |y + δ|)⁻¹ ≤ (1 + B * |δ|)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    calc (|y + δ| + |y - δ|) / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2)
        ≤ ((2 / B) * (1 + B * |y + δ|)) / ((1 + B * |y + δ|) ^ 2 * (1 + B * |y - δ|) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 / B) * (1 + B * |y + δ|)⁻¹ * (1 + B * |y - δ|)⁻¹ ^ 2 := by
          rw [inv_pow]; field_simp [h1.ne', h2.ne']
      _ ≤ (2 / B) * (1 + B * |δ|)⁻¹ * (1 + B * |y - δ|)⁻¹ ^ 2 := by gcongr
      _ ≤ (2 / B) * (1 + B * |δ|)⁻¹ * ((1 + B * |y + δ|)⁻¹ ^ 2 + (1 + B * |y - δ|)⁻¹ ^ 2) := by
          gcongr; linarith [sq_nonneg (1 + B * |y + δ|)⁻¹]

lemma H0_integrable_and_bound {B C_W : ℝ} (hB : 1 ≤ B) (hCW : 0 < C_W)
    (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun v : ℝ => v ^ (101 / 100 : ℝ) * Pwin B v r) (Ioi (0 : ℝ)) ∧
    H0 B r ≤ 4 * C_W ^ 2 * B / (1 + 2 * B * |r - 1 / 2|) ^ 2 := by
  have hB0 : 0 < B := by linarith
  set c := (1 / 2 : ℝ) * Real.log (4 * r * (1 - r))
  set δ := (1 / 2 : ℝ) * Real.log (r / (1 - r))
  let dom : ℝ → ℝ := fun τ =>
    C_W ^ 2 * B ^ 2 * (1 + B * |δ|)⁻¹ ^ 2 *
      ((1 + B * |(τ + c) + δ|)⁻¹ ^ 2 + (1 + B * |(τ + c) - δ|)⁻¹ ^ 2)
  have hdom_int : Integrable dom := by
    have h1 : Integrable (fun τ : ℝ => (1 + B * |τ + (c + δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c + δ)
    have h2 : Integrable (fun τ : ℝ => (1 + B * |τ + (c - δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c - δ)
    have hsum := (h1.add h2).const_mul (C_W ^ 2 * B ^ 2 * (1 + B * |δ|)⁻¹ ^ 2)
    refine hsum.congr (Eventually.of_forall fun τ => ?_)
    simp only [dom, Pi.add_apply, add_assoc, add_sub_assoc]
  have hpt : ∀ τ : ℝ, ‖Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r)‖ ≤ dom τ := by
    intro τ
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by positivity) (Pwin_nonneg hM _ _)))]
    have h1 := Pwin_exp_bound hB hCW hM hW hr0 hr1 τ
    have hexp1 : Real.exp (-(3 / 100 : ℝ) * |τ + c| - (3 / 100 : ℝ) * |δ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (τ + c), abs_nonneg δ])
    have h2 : C_W ^ 2 * B ^ 2 * Real.exp (-(3 / 100 : ℝ) * |τ + c| - (3 / 100 : ℝ) * |δ|) /
        ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2) ≤
        C_W ^ 2 * B ^ 2 * (1 / ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ C_W ^ 2 * B ^ 2))
        (by positivity)
    exact (h1.trans h2).trans (by
      have h3 := inv_sq_prod_bound hB0 (τ + c) δ
      calc C_W ^ 2 * B ^ 2 * (1 / ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2))
          ≤ C_W ^ 2 * B ^ 2 * ((1 + B * |δ|)⁻¹ ^ 2 *
              ((1 + B * |(τ + c) + δ|)⁻¹ ^ 2 + (1 + B * |(τ + c) - δ|)⁻¹ ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = dom τ := by unfold dom; ring)
  have hcont : Continuous (fun τ : ℝ => Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r)) := by
    have hP := (continuousOn_Pwin B r hr0 hr1).comp_continuous Real.continuous_exp (fun τ => Real.exp_pos τ)
    have hpow : Continuous (fun τ : ℝ => (Real.exp τ) ^ (101 / 100 : ℝ)) :=
      Real.continuous_exp.rpow_const (fun τ => Or.inl (Real.exp_pos τ).ne')
    exact Real.continuous_exp.smul (hpow.mul hP)
  have hint_exp : Integrable (fun τ : ℝ => Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r)) :=
    hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨(integrableOn_Ioi_zero_iff_exp _).mpr hint_exp, ?_⟩
  unfold H0
  rw [integral_Ioi_zero_eq_exp]
  have hdom_val : (∫ τ : ℝ, dom τ) = 4 * C_W ^ 2 * B / (1 + B * |δ|) ^ 2 := by
    have h1 : Integrable (fun τ : ℝ => (1 + B * |τ + (c + δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c + δ)
    have h2 : Integrable (fun τ : ℝ => (1 + B * |τ + (c - δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c - δ)
    have heq : (∫ τ : ℝ, dom τ) = C_W ^ 2 * B ^ 2 * (1 + B * |δ|)⁻¹ ^ 2 *
        ((∫ τ : ℝ, (1 + B * |τ + (c + δ)|)⁻¹ ^ 2) + (∫ τ : ℝ, (1 + B * |τ + (c - δ)|)⁻¹ ^ 2)) := by
      rw [← integral_add h1 h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only [dom, add_assoc, add_sub_assoc]
    rw [heq, integral_add_right_eq_self (fun y => (1 + B * |y|)⁻¹ ^ 2),
      integral_add_right_eq_self (fun y => (1 + B * |y|)⁻¹ ^ 2),
      integral_inv_one_add_B_abs_sq hB0, inv_pow]
    field_simp [hB0.ne']
    ring
  have hle_dom : (∫ τ : ℝ, Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r)) ≤
      ∫ τ : ℝ, dom τ :=
    integral_mono hint_exp hdom_int (fun τ => (le_abs_self _).trans (by simpa using hpt τ))
  rw [hdom_val] at hle_dom
  refine hle_dom.trans ?_
  have hδ_ge : 2 * |r - 1 / 2| ≤ |δ| := abs_half_log_ratio_ge hr0 hr1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)

lemma Hlog_integrable_and_bound {B C_W : ℝ} (hB : 1 ≤ B) (hCW : 0 < C_W)
    (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun v : ℝ => v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r) (Ioi (0 : ℝ)) ∧
    Hlog B r ≤ 8 * C_W ^ 2 / (1 + 2 * B * |r - 1 / 2|) := by
  have hB0 : 0 < B := by linarith
  set c := (1 / 2 : ℝ) * Real.log (4 * r * (1 - r))
  set δ := (1 / 2 : ℝ) * Real.log (r / (1 - r))
  let dom : ℝ → ℝ := fun τ =>
    C_W ^ 2 * B ^ 2 * (2 / B) * (1 + B * |δ|)⁻¹ *
      ((1 + B * |(τ + c) + δ|)⁻¹ ^ 2 + (1 + B * |(τ + c) - δ|)⁻¹ ^ 2)
  have hdom_int : Integrable dom := by
    have h1 : Integrable (fun τ : ℝ => (1 + B * |τ + (c + δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c + δ)
    have h2 : Integrable (fun τ : ℝ => (1 + B * |τ + (c - δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c - δ)
    have hsum := (h1.add h2).const_mul (C_W ^ 2 * B ^ 2 * (2 / B) * (1 + B * |δ|)⁻¹)
    refine hsum.congr (Eventually.of_forall fun τ => ?_)
    simp only [dom, Pi.add_apply, add_assoc, add_sub_assoc]
  have hc_bd := neg_c_le_abs_delta hr0 hr1
  have hτ_le : ∀ τ : ℝ, |τ| ≤ |(τ + c) + δ| + |(τ + c) - δ| := by
    intro τ
    have h1 : |τ| ≤ |τ + c| + |c| := by
      have := abs_add_le (τ + c) (-c); simpa using this
    have hc_abs : |c| ≤ |δ| := by
      rw [← abs_neg c, abs_of_nonneg hc_bd.1]; exact hc_bd.2
    have h2 : |τ + c| + |δ| ≤ |(τ + c) + δ| + |(τ + c) - δ| := by
      have ha : 2 * |τ + c| ≤ |(τ + c) + δ| + |(τ + c) - δ| := by
        have := abs_add_le ((τ + c) + δ) ((τ + c) - δ)
        have heq : (τ + c) + δ + ((τ + c) - δ) = 2 * (τ + c) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        exact this
      have hb : 2 * |δ| ≤ |(τ + c) + δ| + |(τ + c) - δ| := by
        have := abs_sub ((τ + c) + δ) ((τ + c) - δ)
        have heq : (τ + c) + δ - ((τ + c) - δ) = 2 * δ := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        exact this
      linarith
    linarith
  have hpt : ∀ τ : ℝ, ‖Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * |Real.log (Real.exp τ)| * Pwin B (Real.exp τ) r)‖ ≤ dom τ := by
    intro τ
    rw [Real.log_exp, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (Pwin_nonneg hM _ _)))]
    have h1 := Pwin_exp_bound hB hCW hM hW hr0 hr1 τ
    have hexp1 : Real.exp (-(3 / 100 : ℝ) * |τ + c| - (3 / 100 : ℝ) * |δ|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (τ + c), abs_nonneg δ])
    have hrew : Real.exp τ * ((Real.exp τ) ^ (101 / 100 : ℝ) * |τ| * Pwin B (Real.exp τ) r) =
        |τ| * (Real.exp τ * ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r)) := by ring
    rw [hrew]
    have h2 : |τ| * (Real.exp τ * ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r)) ≤
        C_W ^ 2 * B ^ 2 * ((|(τ + c) + δ| + |(τ + c) - δ|) /
          ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2)) := by
      have ha : Real.exp τ * ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r) ≤
          C_W ^ 2 * B ^ 2 / ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2) :=
        h1.trans (div_le_div_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ C_W ^ 2 * B ^ 2))
          (by positivity))
      calc |τ| * (Real.exp τ * ((Real.exp τ) ^ (101 / 100 : ℝ) * Pwin B (Real.exp τ) r))
          ≤ (|(τ + c) + δ| + |(τ + c) - δ|) *
              (C_W ^ 2 * B ^ 2 / ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2)) :=
            mul_le_mul (hτ_le τ) ha
              (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
                (mul_nonneg (W_nonneg hM.le _) (W_nonneg hM.le _)))) (by positivity)
        _ = C_W ^ 2 * B ^ 2 * ((|(τ + c) + δ| + |(τ + c) - δ|) /
              ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2)) := by ring
    exact h2.trans (by
      have h3 := log_inv_sq_prod_bound hB0 (τ + c) δ
      calc C_W ^ 2 * B ^ 2 * ((|(τ + c) + δ| + |(τ + c) - δ|) /
              ((1 + B * |(τ + c) + δ|) ^ 2 * (1 + B * |(τ + c) - δ|) ^ 2))
          ≤ C_W ^ 2 * B ^ 2 * ((2 / B) * (1 + B * |δ|)⁻¹ *
              ((1 + B * |(τ + c) + δ|)⁻¹ ^ 2 + (1 + B * |(τ + c) - δ|)⁻¹ ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = dom τ := by unfold dom; ring)
  have hcont : Continuous (fun τ : ℝ =>
      Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * |Real.log (Real.exp τ)| * Pwin B (Real.exp τ) r)) := by
    have hP := (continuousOn_Pwin B r hr0 hr1).comp_continuous Real.continuous_exp (fun τ => Real.exp_pos τ)
    have hpow : Continuous (fun τ : ℝ => (Real.exp τ) ^ (101 / 100 : ℝ)) :=
      Real.continuous_exp.rpow_const (fun τ => Or.inl (Real.exp_pos τ).ne')
    have hlg : Continuous (fun τ : ℝ => |Real.log (Real.exp τ)|) := by
      simpa only [Real.log_exp] using continuous_abs
    exact Real.continuous_exp.smul ((hpow.mul hlg).mul hP)
  have hint_exp : Integrable (fun τ : ℝ =>
      Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * |Real.log (Real.exp τ)| * Pwin B (Real.exp τ) r)) :=
    hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨(integrableOn_Ioi_zero_iff_exp _).mpr hint_exp, ?_⟩
  unfold Hlog
  rw [integral_Ioi_zero_eq_exp]
  have hdom_val : (∫ τ : ℝ, dom τ) = 8 * C_W ^ 2 / (1 + B * |δ|) := by
    have h1 : Integrable (fun τ : ℝ => (1 + B * |τ + (c + δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c + δ)
    have h2 : Integrable (fun τ : ℝ => (1 + B * |τ + (c - δ)|)⁻¹ ^ 2) :=
      (integrable_inv_one_add_B_abs_sq hB0).comp_add_right (c - δ)
    have heq : (∫ τ : ℝ, dom τ) = C_W ^ 2 * B ^ 2 * (2 / B) * (1 + B * |δ|)⁻¹ *
        ((∫ τ : ℝ, (1 + B * |τ + (c + δ)|)⁻¹ ^ 2) + (∫ τ : ℝ, (1 + B * |τ + (c - δ)|)⁻¹ ^ 2)) := by
      rw [← integral_add h1 h2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only [dom, add_assoc, add_sub_assoc]
    rw [heq, integral_add_right_eq_self (fun y => (1 + B * |y|)⁻¹ ^ 2),
      integral_add_right_eq_self (fun y => (1 + B * |y|)⁻¹ ^ 2),
      integral_inv_one_add_B_abs_sq hB0]
    field_simp [hB0.ne']
    ring
  have hle_dom : (∫ τ : ℝ, Real.exp τ • ((Real.exp τ) ^ (101 / 100 : ℝ) * |Real.log (Real.exp τ)| *
      Pwin B (Real.exp τ) r)) ≤ ∫ τ : ℝ, dom τ :=
    integral_mono hint_exp hdom_int (fun τ => (le_abs_self _).trans (by simpa using hpt τ))
  rw [hdom_val] at hle_dom
  refine hle_dom.trans ?_
  have hδ_ge : 2 * |r - 1 / 2| ≤ |δ| := abs_half_log_ratio_ge hr0 hr1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

lemma Hc_norm_le {B : ℝ} (hM : 0 < M B (1 / 2)) {r : ℝ}
    (hint : IntegrableOn (fun v : ℝ => v ^ (101 / 100 : ℝ) * Pwin B v r) (Ioi (0 : ℝ))) (u : ℝ) :
    ‖Hc B r u‖ ≤ H0 B r := by
  unfold Hc H0
  refine norm_integral_le_of_norm_le hint ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
  have hv0 : 0 < v := mem_Ioi.mp hv
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hv0.le (Pwin_nonneg hM _ _))]
  have hre : ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1).re = 1 / 100 := by
    simp; norm_num
  rw [hre, ← mul_assoc]
  have hpow : v ^ (1 / 100 : ℝ) * v = v ^ (101 / 100 : ℝ) := by
    rw [← Real.rpow_add_one hv0.ne']; norm_num
  rw [hpow]

lemma Hc_integrableOn {B : ℝ} (hM : 0 < M B (1 / 2)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hint : IntegrableOn (fun v : ℝ => v ^ (101 / 100 : ℝ) * Pwin B v r) (Ioi (0 : ℝ))) (u : ℝ) :
    IntegrableOn (fun v : ℝ =>
      (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
        ((v * Pwin B v r : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun v : ℝ =>
      (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
        ((v * Pwin B v r : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun v : ℝ =>
        (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1)) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const ?_
      intro v hv
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using mem_Ioi.mp hv))
    have h2 : ContinuousOn (fun v : ℝ => ((v * Pwin B v r : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul (continuousOn_Pwin B r hr0 hr1))
    exact h1.mul h2
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
  have hv0 : 0 < v := mem_Ioi.mp hv
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hv0.le (Pwin_nonneg hM _ _))]
  have hre : ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1).re = 1 / 100 := by
    simp; norm_num
  rw [hre, ← mul_assoc]
  have hpow : v ^ (1 / 100 : ℝ) * v = v ^ (101 / 100 : ℝ) := by
    rw [← Real.rpow_add_one hv0.ne']; norm_num
  rw [hpow]

lemma Hc_sub_norm_le {B : ℝ} (hM : 0 < M B (1 / 2)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hint0 : IntegrableOn (fun v : ℝ => v ^ (101 / 100 : ℝ) * Pwin B v r) (Ioi (0 : ℝ)))
    (hintL : IntegrableOn (fun v : ℝ => v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r) (Ioi (0 : ℝ)))
    (u t : ℝ) (ht : |t| ≤ 1) :
    ‖Hc B r (u + t) - Hc B r u‖ ≤ Hlog B r := by
  unfold Hc Hlog
  rw [← integral_sub (Hc_integrableOn hM hr0 hr1 hint0 (u + t)) (Hc_integrableOn hM hr0 hr1 hint0 u)]
  refine norm_integral_le_of_norm_le hintL ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
  have hv0 : 0 < v := mem_Ioi.mp hv
  rw [← sub_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hv0.le (Pwin_nonneg hM _ _))]
  set z : ℂ := (((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1
  have hcpow : (v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + ((u + t : ℝ) : ℂ) * Complex.I) - 1) =
      (v : ℂ) ^ z * Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv0.ne'),
      ← Complex.exp_add, ← Complex.ofReal_log hv0.le]
    congr 1; unfold z; push_cast; ring
  rw [hcpow, show (v : ℂ) ^ z * Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - (v : ℂ) ^ z =
      (v : ℂ) ^ z * (Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - 1) by ring,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
  have hre : z.re = 1 / 100 := by unfold z; simp; norm_num
  rw [hre]
  have he : ‖Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |Real.log v| := by
    calc ‖Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ |t * Real.log v| := norm_cexp_I_mul_sub_one_le _
      _ = |t| * |Real.log v| := abs_mul _ _
      _ ≤ 1 * |Real.log v| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = |Real.log v| := one_mul _
  have hpow : v ^ (1 / 100 : ℝ) * v = v ^ (101 / 100 : ℝ) := by
    rw [← Real.rpow_add_one hv0.ne']; norm_num
  calc v ^ (1 / 100 : ℝ) * ‖Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) - 1‖ *
          (v * Pwin B v r)
      ≤ v ^ (1 / 100 : ℝ) * |Real.log v| * (v * Pwin B v r) := by
        gcongr
        exact mul_nonneg hv0.le (mul_nonneg (W_nonneg hM.le _) (W_nonneg hM.le _))
    _ = (v ^ (1 / 100 : ℝ) * v) * |Real.log v| * Pwin B v r := by ring
    _ = v ^ (101 / 100 : ℝ) * |Real.log v| * Pwin B v r := by rw [hpow]

/-!
### Exponential frequency decay `‖Hc B r u‖ ≤ C_B * exp(-|u|)` via contour shift
-/

lemma Hc_exp_decay {B : ℝ} (hM : 0 < M B (1 / 2)) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ,
      ‖Hc B r u‖ ≤ C_B * Real.exp (-|u|) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := gC_strip_bound B
  -- Set C_B = (4 / M^2) * Cg^4 * (200 / 3)
  set C_B : ℝ := (4 / (M B (1 / 2)) ^ 2) * Cg ^ 4 * (200 / 3)
  refine ⟨C_B, by positivity, fun r ⟨hr0, hr1⟩ u => ?_⟩
  have h1r : 0 < 1 - r := by linarith
  have h4 : 0 < 4 * r * (1 - r) := by positivity
  set c := (1 / 2 : ℝ) * Real.log (4 * r * (1 - r))
  set δ := (1 / 2 : ℝ) * Real.log (r / (1 - r))
  have hc_bd := neg_c_le_abs_delta hr0 hr1
  -- Rewrite Hc B r u via v = exp τ and τ = y - c
  let Φ : ℂ → ℂ := fun z =>
    Complex.exp ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) * z) *
      (gC B (z + (δ : ℂ))) ^ 2 * (gC B (z - (δ : ℂ))) ^ 2
  have hΦ_diff : Differentiable ℂ Φ := by
    have h1 : Differentiable ℂ (fun z : ℂ =>
        Complex.exp ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) * z)) :=
      (differentiable_id.const_mul _).cexp
    have h2 : Differentiable ℂ (fun z : ℂ => (gC B (z + (δ : ℂ))) ^ 2) :=
      ((gC_differentiable B).comp (differentiable_id.add_const _)).pow 2
    have h3 : Differentiable ℂ (fun z : ℂ => (gC B (z - (δ : ℂ))) ^ 2) :=
      ((gC_differentiable B).comp (differentiable_id.sub_const _)).pow 2
    exact (h1.mul h2).mul h3
  -- Strip bound on Φ(y + i * s) for |s| ≤ 1:
  have hΦ_strip : ∀ y s : ℝ, |s| ≤ 1 →
      ‖Φ ((y : ℂ) + (s : ℂ) * Complex.I)‖ ≤
        Cg ^ 4 * Real.exp (-u * s) * Real.exp (-(201 / 100 : ℝ) * |δ|) *
          Real.exp (-(3 / 100 : ℝ) * |y|) := by
    intro y s hs
    unfold Φ
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_exp]
    have hre : ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) * ((y : ℂ) + (s : ℂ) * Complex.I)).re =
        (101 / 100 : ℝ) * y - u * s := by
      simp [Complex.mul_re]
    rw [hre]
    have hg1 := hCg ((y : ℂ) + (s : ℂ) * Complex.I + (δ : ℂ)) (by simpa using hs)
    have hg2 := hCg ((y : ℂ) + (s : ℂ) * Complex.I - (δ : ℂ)) (by simpa using hs)
    have hre1 : ((y : ℂ) + (s : ℂ) * Complex.I + (δ : ℂ)).re = y + δ := by simp
    have hre2 : ((y : ℂ) + (s : ℂ) * Complex.I - (δ : ℂ)).re = y - δ := by simp
    rw [hre1] at hg1; rw [hre2] at hg2
    have h1sq : ‖gC B ((y : ℂ) + (s : ℂ) * Complex.I + (δ : ℂ))‖ ^ 2 ≤
        Cg ^ 2 * Real.exp (-2 * η₀ * |y + δ|) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hg1 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have h2sq : ‖gC B ((y : ℂ) + (s : ℂ) * Complex.I - (δ : ℂ))‖ ^ 2 ≤
        Cg ^ 2 * Real.exp (-2 * η₀ * |y - δ|) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hg2 2).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hcore := exp_cancel_core y δ
    calc Real.exp ((101 / 100 : ℝ) * y - u * s) *
            ‖gC B ((y : ℂ) + (s : ℂ) * Complex.I + (δ : ℂ))‖ ^ 2 *
            ‖gC B ((y : ℂ) + (s : ℂ) * Complex.I - (δ : ℂ))‖ ^ 2
        ≤ Real.exp ((101 / 100 : ℝ) * y - u * s) *
            (Cg ^ 2 * Real.exp (-2 * η₀ * |y + δ|)) *
            (Cg ^ 2 * Real.exp (-2 * η₀ * |y - δ|)) := by gcongr
      _ = Cg ^ 4 * Real.exp (-u * s) *
            Real.exp ((101 / 100 : ℝ) * y - 2 * η₀ * (|y + δ| + |y - δ|)) := by
          have hex : Real.exp ((101 / 100 : ℝ) * y - u * s) *
              Real.exp (-2 * η₀ * |y + δ|) * Real.exp (-2 * η₀ * |y - δ|) =
              Real.exp (-u * s) * Real.exp ((101 / 100 : ℝ) * y - 2 * η₀ * (|y + δ| + |y - δ|)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp ((101 / 100 : ℝ) * y - u * s) * (Cg ^ 2 * Real.exp (-2 * η₀ * |y + δ|)) *
                  (Cg ^ 2 * Real.exp (-2 * η₀ * |y - δ|))
              = Cg ^ 4 * (Real.exp ((101 / 100 : ℝ) * y - u * s) *
                  Real.exp (-2 * η₀ * |y + δ|) * Real.exp (-2 * η₀ * |y - δ|)) := by ring
            _ = _ := by rw [hex]; ring
      _ ≤ Cg ^ 4 * Real.exp (-u * s) *
            Real.exp (-(201 / 100 : ℝ) * |δ| + -(3 / 100 : ℝ) * |y|) := by
          gcongr; linarith
      _ = Cg ^ 4 * Real.exp (-u * s) * Real.exp (-(201 / 100 : ℝ) * |δ|) *
            Real.exp (-(3 / 100 : ℝ) * |y|) := by
          rw [Real.exp_add]; ring
  -- Express Hc B r u as prefactor * ∫ y, Φ y
  have hHc_eq : Hc B r u =
      ((4 / (M B (1 / 2)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((((201 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (c : ℂ))) *
        ∫ y : ℝ, Φ (y : ℂ) := by
    unfold Hc
    rw [integral_Ioi_zero_eq_exp]
    have hshift : (∫ τ : ℝ, Real.exp τ •
        ((Real.exp τ : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
          ((Real.exp τ * Pwin B (Real.exp τ) r : ℝ) : ℂ))) =
        ∫ y : ℝ, Real.exp (y - c) •
          ((Real.exp (y - c) : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
            ((Real.exp (y - c) * Pwin B (Real.exp (y - c)) r : ℝ) : ℂ)) :=
      (integral_sub_right_eq_self _ c).symm
    rw [hshift, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    set τ : ℝ := y - c
    have heτ : 0 < Real.exp τ := Real.exp_pos τ
    have hlog1 : Real.log (2 * (Real.exp τ * r)) = y + δ := by
      have hmul : 2 * (Real.exp τ * r) = Real.exp τ * (2 * r) := by ring
      rw [hmul, Real.log_mul heτ.ne' (by positivity), Real.log_exp]
      have h1 : Real.log (4 * r * (1 - r)) = Real.log (2 * r) + Real.log (2 * (1 - r)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
      have h2 : Real.log (r / (1 - r)) = Real.log (2 * r) - Real.log (2 * (1 - r)) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      unfold τ c δ; linarith
    have hlog2 : Real.log (2 * (Real.exp τ * (1 - r))) = y - δ := by
      have hmul : 2 * (Real.exp τ * (1 - r)) = Real.exp τ * (2 * (1 - r)) := by ring
      rw [hmul, Real.log_mul heτ.ne' (by positivity), Real.log_exp]
      have h1 : Real.log (4 * r * (1 - r)) = Real.log (2 * r) + Real.log (2 * (1 - r)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
      have h2 : Real.log (r / (1 - r)) = Real.log (2 * r) - Real.log (2 * (1 - r)) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      unfold τ c δ; linarith
    have hPwin_eq : Pwin B (Real.exp τ) r =
        (4 / (M B (1 / 2)) ^ 2) * Real.exp (-τ) * Real.exp (-c) *
          (g B (y + δ)) ^ 2 * (g B (y - δ)) ^ 2 := by
      unfold Pwin W
      rw [ite_eq_left (mul_pos heτ hr0), ite_eq_left (mul_pos heτ h1r),
        show Real.exp τ * r / (1 / 2 : ℝ) = 2 * (Real.exp τ * r) by ring,
        show Real.exp τ * (1 - r) / (1 / 2 : ℝ) = 2 * (Real.exp τ * (1 - r)) by ring,
        hlog1, hlog2]
      have hpow_r : (2 * (Real.exp τ * r)) ^ (-(1 / 2 : ℝ)) *
          (2 * (Real.exp τ * (1 - r))) ^ (-(1 / 2 : ℝ)) =
          Real.exp (-τ) * Real.exp (-c) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hprod : 2 * (Real.exp τ * r) * (2 * (Real.exp τ * (1 - r))) =
            (Real.exp τ) ^ 2 * (4 * r * (1 - r)) := by ring
        rw [hprod, Real.mul_rpow (by positivity) h4.le,
          ← Real.rpow_natCast (Real.exp τ) 2, ← Real.rpow_mul heτ.le]
        have hex1 : (Real.exp τ) ^ ((2 : ℕ) * -(1 / 2 : ℝ)) = Real.exp (-τ) := by
          rw [← Real.exp_mul]; congr 1; norm_num
        have hex2 : (4 * r * (1 - r)) ^ (-(1 / 2 : ℝ)) = Real.exp (-c) := by
          rw [Real.rpow_def_of_pos h4]; unfold c; congr 1; ring
        rw [hex1, hex2]
      have hMne : M B (1 / 2) ≠ 0 := hM.ne'
      calc (2 * (Real.exp τ * r)) ^ (-(1 / 2 : ℝ)) * g B (y + δ) ^ 2 / (1 / 2 * M B (1 / 2)) *
              ((2 * (Real.exp τ * (1 - r))) ^ (-(1 / 2 : ℝ)) * g B (y - δ) ^ 2 / (1 / 2 * M B (1 / 2)))
          = (4 / (M B (1 / 2)) ^ 2) *
              ((2 * (Real.exp τ * r)) ^ (-(1 / 2 : ℝ)) * (2 * (Real.exp τ * (1 - r))) ^ (-(1 / 2 : ℝ))) *
              g B (y + δ) ^ 2 * g B (y - δ) ^ 2 := by field_simp [hMne]; ring
        _ = _ := by rw [hpow_r]; ring
    dsimp only
    rw [Complex.real_smul, hPwin_eq]
    have hcpow : ((Real.exp τ : ℝ) : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) =
        Complex.exp ((τ : ℂ) * ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr heτ.ne'),
        ← Complex.ofReal_log heτ.le, Real.log_exp]
    rw [hcpow]
    have hg1 : ((g B (y + δ) : ℝ) : ℂ) = gC B ((y : ℂ) + (δ : ℂ)) := by
      rw [← Complex.ofReal_add, gC_ofReal]
    have hg2 : ((g B (y - δ) : ℝ) : ℂ) = gC B ((y : ℂ) - (δ : ℂ)) := by
      rw [← Complex.ofReal_sub, gC_ofReal]
    push_cast
    rw [hg1, hg2]
    unfold Φ
    have hexp_comb : Complex.exp (τ : ℂ) *
        Complex.exp ((τ : ℂ) * ((101 / 100 : ℂ) + (u : ℂ) * Complex.I - 1)) *
        Complex.exp (τ : ℂ) * Complex.exp (-(τ : ℂ)) * Complex.exp (-(c : ℂ)) =
        Complex.exp (-(((201 / 100 : ℂ) + (u : ℂ) * Complex.I) * (c : ℂ))) *
        Complex.exp (((101 / 100 : ℂ) + (u : ℂ) * Complex.I) * (y : ℂ)) := by
      simp only [← Complex.exp_add]
      congr 1; unfold τ; push_cast; ring
    have hyc : (y : ℂ) - (c : ℂ) = (τ : ℂ) := by unfold τ; push_cast; ring
    rw [hyc]
    have h101 : (((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) = (101 / 100 : ℂ) + (u : ℂ) * Complex.I := by
      push_cast; rfl
    rw [h101]
    linear_combination (4 / ((M B (1 / 2) : ℂ) ^ 2)) * gC B (↑y + ↑δ) ^ 2 * gC B (↑y - ↑δ) ^ 2 * hexp_comb
  -- Shift contour y ↦ y + i * s where s = if 0 ≤ u then 1 else -1
  set s : ℝ := if 0 ≤ u then 1 else -1
  have hs_abs : |s| ≤ 1 := by by_cases h : 0 ≤ u <;> simp [s, h]
  have hus : -u * s = -|u| := by
    by_cases h : 0 ≤ u
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  have hint_exp3 : Integrable (fun y : ℝ => Real.exp (-(3 / 100 : ℝ) * |y|)) := by
    have h := integrable_exp_neg_abs.comp_mul_left' (by norm_num : (3 / 100 : ℝ) ≠ 0)
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100)]; ring_nf
  have hval_exp3 : (∫ y : ℝ, Real.exp (-(3 / 100 : ℝ) * |y|)) = 200 / 3 := by
    have hsub := Measure.integral_comp_mul_left (fun x : ℝ => Real.exp (-|x|)) (3 / 100 : ℝ)
    rw [smul_eq_mul, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100), integral_exp_neg_abs] at hsub
    have heq : (fun y : ℝ => Real.exp (-(3 / 100 : ℝ) * |y|)) =
        fun y : ℝ => Real.exp (-|(3 / 100 : ℝ) * y|) := by
      funext y; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 100)]; ring_nf
    rw [heq, hsub]; norm_num
  have hint_line (s' : ℝ) (hs' : |s'| ≤ 1) : Integrable (fun y : ℝ => Φ ((y : ℂ) + (s' : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun y : ℝ => Φ ((y : ℂ) + (s' : ℂ) * Complex.I)) :=
      hΦ_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    refine (hint_exp3.const_mul (Cg ^ 4 * Real.exp (-u * s') * Real.exp (-(201 / 100 : ℝ) * |δ|))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => hΦ_strip y s' hs')
  have hshift_int : (∫ y : ℝ, Φ (y : ℂ)) = ∫ y : ℝ, Φ ((y : ℂ) + (s : ℂ) * Complex.I) := by
    have hrect (R : ℝ) :
        (∫ x in (-R)..R, Φ ((x : ℂ) + (0 : ℂ) * Complex.I)) -
        (∫ x in (-R)..R, Φ ((x : ℂ) + (s : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..s, Φ ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..s, Φ (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
        ((-R : ℝ) : ℂ) ((R : ℂ) + (s : ℂ) * Complex.I) hΦ_diff.differentiableOn
      simpa [smul_eq_mul, mul_comm Complex.I] using h
    set K_s : ℝ := Cg ^ 4 * Real.exp |u| * Real.exp (-(201 / 100 : ℝ) * |δ|)
    have hside (x : ℝ) :
        ‖∫ y in (0 : ℝ)..s, Φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          |s| * K_s * Real.exp (-(3 / 100 : ℝ) * |x|) := by
      have hbd : ∀ y ∈ Set.uIoc (0 : ℝ) s,
          ‖Φ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K_s * Real.exp (-(3 / 100 : ℝ) * |x|) := by
        intro y hy
        have hy_abs : |y| ≤ 1 := by
          have hm := Set.uIoc_subset_uIcc hy
          rw [Set.mem_uIcc] at hm
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1]; exact h2.trans ((le_abs_self s).trans hs_abs)
          · rw [abs_of_nonpos h2]; linarith [(abs_le.mp hs_abs).1]
        refine (hΦ_strip x y hy_abs).trans ?_
        have hus_le : -u * y ≤ |u| := by
          calc -u * y ≤ |-u * y| := le_abs_self _
            _ = |u| * |y| := by rw [abs_mul, abs_neg]
            _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hy_abs (abs_nonneg _)
            _ = |u| := mul_one _
        unfold K_s; gcongr
      simpa [sub_zero, mul_comm, mul_left_comm, mul_assoc] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hdec : Tendsto (fun R : ℝ => |s| * K_s * Real.exp (-(3 / 100 : ℝ) * |R|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => Real.exp (-(3 / 100 : ℝ) * R)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_mul] using
          tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 100))
      refine (by simpa using h1.const_mul (|s| * K_s) :
          Tendsto (fun R => |s| * K_s * Real.exp (-(3 / 100 : ℝ) * R)) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [abs_of_nonneg hR]
    have hR1 : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..s, Φ ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) :=
      squeeze_zero_norm hside hdec
    have hR2 : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..s, Φ (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R => by simpa [abs_neg] using hside (-R)) hdec
    have hT0 := intervalIntegral_tendsto_integral (hint_line 0 (by simp)) tendsto_neg_atTop_atBot tendsto_id
    have hTs := intervalIntegral_tendsto_integral (hint_line s hs_abs) tendsto_neg_atTop_atBot tendsto_id
    have hcomb := ((hT0.sub hTs).add (hR1.const_mul Complex.I)).sub (hR2.const_mul Complex.I)
    have hzero : Tendsto (fun R : ℝ =>
        (∫ x in (-R)..R, Φ ((x : ℂ) + (0 : ℂ) * Complex.I)) -
        (∫ x in (-R)..R, Φ ((x : ℂ) + (s : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..s, Φ ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..s, Φ (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
      simp_rw [hrect]; exact tendsto_const_nhds
    have heq := tendsto_nhds_unique hcomb hzero
    simp only [mul_zero, add_zero, sub_zero] at heq
    have hsub0 := sub_eq_zero.mp heq
    simpa using hsub0
  rw [hHc_eq, hshift_int, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 4 / (M B (1 / 2)) ^ 2), Complex.norm_exp]
  have hre_c : (-((((201 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (c : ℂ))).re =
      (201 / 100 : ℝ) * (-c) := by simp
  rw [hre_c]
  have hint_bd : ‖∫ y : ℝ, Φ ((y : ℂ) + (s : ℂ) * Complex.I)‖ ≤
      Cg ^ 4 * Real.exp (-|u|) * Real.exp (-(201 / 100 : ℝ) * |δ|) * (200 / 3) := by
    refine (norm_integral_le_of_norm_le
      (hint_exp3.const_mul (Cg ^ 4 * Real.exp (-|u|) * Real.exp (-(201 / 100 : ℝ) * |δ|)))
      (Eventually.of_forall fun y => by simpa [hus] using hΦ_strip y s hs_abs)).trans_eq ?_
    rw [integral_const_mul, hval_exp3]
  have hexp_c_cancel : Real.exp ((201 / 100 : ℝ) * (-c)) * Real.exp (-(201 / 100 : ℝ) * |δ|) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hcd : -c ≤ |δ| := hc_bd.2
    linarith
  calc (4 / (M B (1 / 2)) ^ 2) * Real.exp ((201 / 100 : ℝ) * (-c)) *
          ‖∫ y : ℝ, Φ ((y : ℂ) + (s : ℂ) * Complex.I)‖
      ≤ (4 / (M B (1 / 2)) ^ 2) * Real.exp ((201 / 100 : ℝ) * (-c)) *
          (Cg ^ 4 * Real.exp (-|u|) * Real.exp (-(201 / 100 : ℝ) * |δ|) * (200 / 3)) := by gcongr
    _ = C_B * Real.exp (-|u|) *
          (Real.exp ((201 / 100 : ℝ) * (-c)) * Real.exp (-(201 / 100 : ℝ) * |δ|)) := by
        unfold C_B; ring
    _ ≤ C_B * Real.exp (-|u|) * 1 := by gcongr
    _ = C_B * Real.exp (-|u|) := mul_one _

/-!
### Elementary integrals of the model envelopes and block Riemann-sum inequalities
-/

lemma integral_H0_kernel_tail {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    (∫ x in {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ C / B ≤ |x - 1 / 2|},
      B / (1 + 2 * B * |x - 1 / 2|) ^ 2) ≤ 1 / (1 + 2 * C) := by
  have hint_full : Integrable (fun x : ℝ => B / (1 + 2 * B * |x - 1 / 2|) ^ 2) := by
    have h0 := (integrable_inv_one_add_B_abs_sq (show 0 < 2 * B by positivity)).comp_sub_right (1 / 2)
    refine (h0.const_mul B).congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [inv_pow]; ring
  have hsub : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ C / B ≤ |x - 1 / 2|} ⊆
      Iic (1 / 2 - C / B) ∪ Ici (1 / 2 + C / B) := by
    intro x hx
    rcases le_abs.mp hx.2 with h1 | h1
    · exact Or.inr (mem_Ici.mpr (by linarith))
    · exact Or.inl (mem_Iic.mpr (by linarith))
  have h1 : (∫ x in {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ C / B ≤ |x - 1 / 2|},
        B / (1 + 2 * B * |x - 1 / 2|) ^ 2) ≤
      ∫ x in Iic (1 / 2 - C / B) ∪ Ici (1 / 2 + C / B),
        B / (1 + 2 * B * |x - 1 / 2|) ^ 2 :=
    setIntegral_mono_set hint_full.integrableOn (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hsub)
  have hunion : (∫ x in Iic (1 / 2 - C / B) ∪ Ici (1 / 2 + C / B),
        B / (1 + 2 * B * |x - 1 / 2|) ^ 2) ≤
      (∫ x in Iic (1 / 2 - C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) +
      (∫ x in Ici (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) := by
    rw [← integral_indicator (measurableSet_Iic.union measurableSet_Ici),
      ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_add (hint_full.indicator measurableSet_Iic) (hint_full.indicator measurableSet_Ici)]
    refine integral_mono (hint_full.indicator (measurableSet_Iic.union measurableSet_Ici))
      ((hint_full.indicator measurableSet_Iic).add (hint_full.indicator measurableSet_Ici))
      (fun x => ?_)
    have hnn : 0 ≤ B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by positivity
    by_cases h1 : x ∈ Iic (1 / 2 - C / B)
    · by_cases h2 : x ∈ Ici (1 / 2 + C / B)
      · rw [indicator_of_mem (Or.inl h1), indicator_of_mem h1, indicator_of_mem h2]; linarith
      · rw [indicator_of_mem (Or.inl h1), indicator_of_mem h1, indicator_of_notMem h2, add_zero]
    · by_cases h2 : x ∈ Ici (1 / 2 + C / B)
      · rw [indicator_of_mem (Or.inr h2), indicator_of_notMem h1, indicator_of_mem h2, zero_add]
      · rw [indicator_of_notMem (by rintro (h | h) <;> contradiction),
          indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
  have hright : (∫ x in Ici (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) =
      1 / (2 * (1 + 2 * C)) := by
    rw [integral_Ici_eq_integral_Ioi]
    let F : ℝ → ℝ := fun x => -(1 / 2) * (1 + 2 * B * (x - 1 / 2))⁻¹
    have hderiv : ∀ x ∈ Ici (1 / 2 + C / B),
        HasDerivAt F (B / (1 + 2 * B * (x - 1 / 2)) ^ 2) x := by
      intro x hx
      have hge : 1 / 2 + C / B ≤ x := mem_Ici.mp hx
      have hpos : 0 < 1 + 2 * B * (x - 1 / 2) := by
        have : 0 ≤ x - 1 / 2 := by linarith [div_nonneg hC hB.le]
        positivity
      have hd1 : HasDerivAt (fun t => 1 + 2 * B * (t - 1 / 2)) (2 * B) x := by
        have := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).sub_const (1 / 2)).const_mul (2 * B))
        exact this.congr_deriv (by ring)
      have hd2 := (hd1.inv hpos.ne').const_mul (-(1 / 2 : ℝ))
      refine hd2.congr_deriv ?_
      field_simp [hpos.ne']
    have htend : Tendsto F atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => 1 + 2 * B * (x - 1 / 2)) atTop atTop :=
        tendsto_const_nhds.add_atTop
          ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity : 0 < 2 * B))
      simpa [F] using (tendsto_inv_atTop_zero.comp hlin).const_mul (-(1 / 2 : ℝ))
    have hcongr : (∫ x in Ioi (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) =
        ∫ x in Ioi (1 / 2 + C / B), B / (1 + 2 * B * (x - 1 / 2)) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 ≤ x - 1 / 2 := by linarith [mem_Ioi.mp hx, div_nonneg hC hB.le]
      rw [abs_of_nonneg hx0]
    have hint_r : IntegrableOn (fun x => B / (1 + 2 * B * (x - 1 / 2)) ^ 2) (Ioi (1 / 2 + C / B)) := by
      refine hint_full.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
      dsimp only
      have hx0 : 0 ≤ x - 1 / 2 := by linarith [mem_Ioi.mp hx, div_nonneg hC hB.le]
      rw [abs_of_nonneg hx0]
    rw [hcongr, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_r htend]
    simp only [F, zero_sub, neg_mul, neg_neg, add_sub_cancel_left]
    have hBC : 2 * B * (C / B) = 2 * C := by field_simp [hB.ne']
    rw [hBC]
    field_simp [(by positivity : (1 + 2 * C) ≠ 0)]
  have hleft : (∫ x in Iic (1 / 2 - C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2) =
      ∫ x in Ici (1 / 2 + C / B), B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
    have htrans := integral_sub_left_eq_self
      (fun x => (Ici (1 / 2 + C / B)).indicator (fun x => B / (1 + 2 * B * |x - 1 / 2|) ^ 2) x) volume (1 : ℝ)
    rw [← htrans]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hmem : 1 - x ∈ Ici (1 / 2 + C / B) ↔ x ∈ Iic (1 / 2 - C / B) := by
      simp only [mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    have habs : |(1 - x) - 1 / 2| = |x - 1 / 2| := by
      rw [show (1 - x) - 1 / 2 = -(x - 1 / 2) by ring, abs_neg]
    dsimp only
    by_cases hx : x ∈ Iic (1 / 2 - C / B)
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), habs]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]
  have hsum_eq : 1 / (2 * (1 + 2 * C)) + 1 / (2 * (1 + 2 * C)) = 1 / (1 + 2 * C) := by
    field_simp [(by positivity : (1 + 2 * C) ≠ 0)]; ring
  linarith

lemma integral_H0_kernel_full {B : ℝ} (hB : 0 < B) :
    (∫ x in Icc (0 : ℝ) 1, B / (1 + 2 * B * |x - 1 / 2|) ^ 2) ≤ 1 := by
  have h := integral_H0_kernel_tail hB (le_refl (0 : ℝ))
  have hset : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) / B ≤ |x - 1 / 2|} = Icc (0 : ℝ) 1 := by
    ext x; simp [abs_nonneg]
  rw [hset] at h
  simpa using h

lemma integral_Hlog_kernel_full {B : ℝ} (hB : 0 < B) :
    (∫ x in Icc (0 : ℝ) 1, 1 / (1 + 2 * B * |x - 1 / 2|)) = Real.log (1 + B) / B := by
  have hcont : Continuous (fun x : ℝ => 1 / (1 + 2 * B * |x - 1 / 2|)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).abs))
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hright : (∫ x in (1 / 2 : ℝ)..1, 1 / (1 + 2 * B * |x - 1 / 2|)) =
      Real.log (1 + B) / (2 * B) := by
    have hcongr : (∫ x in (1 / 2 : ℝ)..1, 1 / (1 + 2 * B * |x - 1 / 2|)) =
        ∫ x in (1 / 2 : ℝ)..1, 1 / (1 + 2 * B * (x - 1 / 2)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [hcongr]
    let F : ℝ → ℝ := fun x => Real.log (1 + 2 * B * (x - 1 / 2)) / (2 * B)
    have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt F (1 / (1 + 2 * B * (x - 1 / 2))) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      have hpos : 0 < 1 + 2 * B * (x - 1 / 2) := by
        have : 0 ≤ x - 1 / 2 := by linarith [hx.1]
        positivity
      have hd1 : HasDerivAt (fun t : ℝ => 1 + 2 * B * (t - 1 / 2)) (2 * B) x := by
        have := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).sub_const (1 / 2)).const_mul (2 * B))
        exact this.congr_deriv (by ring)
      have hd2 := (hd1.log hpos.ne').div_const (2 * B)
      refine hd2.congr_deriv ?_
      field_simp [hB.ne', hpos.ne']
    have hint : IntervalIntegrable (fun x => 1 / (1 + 2 * B * (x - 1 / 2))) volume (1 / 2) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      refine continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        (fun x hx => (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (sub_nonneg.mpr hx.1))).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, sub_self, mul_zero, add_zero, Real.log_one, zero_div, sub_zero]
    congr 2; ring
  have hleft : (∫ x in (0 : ℝ)..(1 / 2), 1 / (1 + 2 * B * |x - 1 / 2|)) =
      ∫ x in (1 / 2 : ℝ)..1, 1 / (1 + 2 * B * |x - 1 / 2|) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => 1 / (1 + 2 * B * |x - 1 / 2|)) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show 1 - x - 1 / 2 = -(x - 1 / 2) by ring, abs_neg]
  rw [hleft, hright]; ring

lemma block_H0_bound {B a b r : ℝ} (hB : 0 < B) (hab : a ≤ b) (hlen : b - a ≤ 1 / B)
    (hr : r ∈ Icc a b) :
    (b - a) * (B / (1 + 2 * B * |r - 1 / 2|) ^ 2) ≤
      9 * ∫ x in Icc a b, B / (1 + 2 * B * |x - 1 / 2|) ^ 2 := by
  have hcont : Continuous (fun x : ℝ => B / (1 + 2 * B * |x - 1 / 2|) ^ 2) :=
    continuous_const.div (((continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).abs)).pow 2))
      (fun x => pow_ne_zero 2 (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
  have hpt : ∀ x ∈ Icc a b,
      B / (1 + 2 * B * |r - 1 / 2|) ^ 2 ≤ 9 * (B / (1 + 2 * B * |x - 1 / 2|) ^ 2) := by
    intro x hx
    have hxr : |x - r| ≤ 1 / B := by
      have : -(b - a) ≤ x - r ∧ x - r ≤ b - a := ⟨by linarith [hx.1, hr.2], by linarith [hx.2, hr.1]⟩
      exact (abs_le.mpr this).trans hlen
    have htri : |x - 1 / 2| ≤ |r - 1 / 2| + 1 / B := by
      have := abs_add_le (x - r) (r - 1 / 2)
      rw [show x - r + (r - 1 / 2) = x - 1 / 2 by ring] at this
      linarith
    have hmul : 1 + 2 * B * |x - 1 / 2| ≤ 3 * (1 + 2 * B * |r - 1 / 2|) := by
      have h1 : 2 * B * (1 / B) = 2 := by field_simp [hB.ne']
      have h2 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 2 * B)
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg (r - 1 / 2))]
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow] at hsq
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hint := setIntegral_mono_on (integrableOn_const (hs := (measure_Icc_lt_top (μ := volume)).ne))
    (hcont.integrableOn_Icc.const_mul 9) measurableSet_Icc hpt
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul,
    integral_const_mul] at hint
  exact hint

lemma block_Hlog_bound {B a b r : ℝ} (hB : 0 < B) (hab : a ≤ b) (hlen : b - a ≤ 1 / B)
    (hr : r ∈ Icc a b) :
    (b - a) * (1 / (1 + 2 * B * |r - 1 / 2|)) ≤
      3 * ∫ x in Icc a b, 1 / (1 + 2 * B * |x - 1 / 2|) := by
  have hcont : Continuous (fun x : ℝ => 1 / (1 + 2 * B * |x - 1 / 2|)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).abs))
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
  have hpt : ∀ x ∈ Icc a b,
      1 / (1 + 2 * B * |r - 1 / 2|) ≤ 3 * (1 / (1 + 2 * B * |x - 1 / 2|)) := by
    intro x hx
    have hxr : |x - r| ≤ 1 / B := by
      have : -(b - a) ≤ x - r ∧ x - r ≤ b - a := ⟨by linarith [hx.1, hr.2], by linarith [hx.2, hr.1]⟩
      exact (abs_le.mpr this).trans hlen
    have htri : |x - 1 / 2| ≤ |r - 1 / 2| + 1 / B := by
      have := abs_add_le (x - r) (r - 1 / 2)
      rw [show x - r + (r - 1 / 2) = x - 1 / 2 by ring] at this
      linarith
    have hmul : 1 + 2 * B * |x - 1 / 2| ≤ 3 * (1 + 2 * B * |r - 1 / 2|) := by
      have h1 : 2 * B * (1 / B) = 2 := by field_simp [hB.ne']
      have h2 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 2 * B)
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg (r - 1 / 2))]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hint := setIntegral_mono_on (integrableOn_const (hs := (measure_Icc_lt_top (μ := volume)).ne))
    (hcont.integrableOn_Icc.const_mul 3) measurableSet_Icc hpt
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul,
    integral_const_mul] at hint
  exact hint

/-!
### Model radial bounds, Fubini, and Mellin limit `ModC`
-/

end FixedEvenDirectSpectrumBudgetCentralCount.Mellin
end
