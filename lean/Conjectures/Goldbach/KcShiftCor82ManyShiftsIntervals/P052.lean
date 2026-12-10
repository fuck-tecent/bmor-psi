import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P029
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Original component Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesPerronA.
Source SHA256 65d7c8f156c0b0770114873584c7c0a2ca3287a16bdd4dc47b089e536edfb78d; Git blob 05bbc53ed95f23f05821c960222b51b657387a63.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001
-- Ported from AnalyticNumberTheory.DirichletSeries.Perron in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


open Complex Filter MeasureTheory Topology

namespace AnalyticNumberTheory.DirichletSeries

private theorem norm_cexp_sub_one_le (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * w))
      (w * Complex.exp ((t : ℂ) * w)) t := by
    intro t
    have hmul : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    simpa [mul_comm] using hmul.cexp
  have hcont : Continuous fun x : ℝ ↦ w * Complex.exp ((x : ℂ) * w) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hint :
      (∫ x : ℝ in (0 : ℝ)..1, w * Complex.exp ((x : ℂ) * w)) = Complex.exp w - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv x) (hcont.intervalIntegrable 0 1)
  rw [← hint]
  have hle :
      ‖∫ x : ℝ in (0 : ℝ)..1, w * Complex.exp ((x : ℂ) * w)‖ ≤
        ∫ x : ℝ in (0 : ℝ)..1, ‖w * Complex.exp ((x : ℂ) * w)‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hbound :
      (∫ x : ℝ in (0 : ℝ)..1, ‖w * Complex.exp ((x : ℂ) * w)‖) ≤
        ∫ _ : ℝ in (0 : ℝ)..1, ‖w‖ * Real.exp ‖w‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
      intervalIntegrable_const fun x hx ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre_le : ((x : ℂ) * w).re ≤ ‖w‖ := by
      calc
        ((x : ℂ) * w).re ≤ ‖(x : ℂ) * w‖ := Complex.re_le_norm _
        _ = |x| * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = x * ‖w‖ := by rw [abs_of_nonneg hx.1]
        _ ≤ 1 * ‖w‖ := by gcongr; exact hx.2
        _ = ‖w‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (norm_nonneg w)
  simpa using hle.trans hbound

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

private theorem differentiableAt_ofReal_cpow_const {y : ℝ} (hy : 0 < y) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ z) s := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hfun : (fun z : ℂ ↦ (y : ℂ) ^ z) = fun z : ℂ ↦ Complex.exp (Complex.log (y : ℂ) * z) := by
    funext z
    exact Complex.cpow_def_of_ne_zero hy0 z
  rw [hfun]
  exact (differentiableAt_id.const_mul _).cexp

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

private theorem continuous_ofReal_add_mul_I_cpow {y : ℝ} (hy : 0 < y) (y0 : ℝ) :
    Continuous fun x : ℝ ↦ (y : ℂ) ^ ((x : ℂ) + (y0 : ℂ) * I) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hfun : (fun x : ℝ ↦ (y : ℂ) ^ ((x : ℂ) + (y0 : ℂ) * I)) =
      fun x : ℝ ↦ Complex.exp (Complex.log (y : ℂ) * ((x : ℂ) + (y0 : ℂ) * I)) := by
    funext x
    exact Complex.cpow_def_of_ne_zero hy0 _
  rw [hfun]
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))

private theorem integral_rpow_base_const {y a b : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) :
    (∫ σ : ℝ in a..b, y ^ σ) = (y ^ b - y ^ a) / Real.log y := by
  have hlog : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hfun : (fun σ : ℝ ↦ y ^ σ) = fun σ : ℝ ↦ Real.exp (Real.log y * σ) := by
    funext σ
    rw [Real.rpow_def_of_pos hy, mul_comm]
  rw [hfun]
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log y * t) / Real.log y)
      (Real.exp (Real.log y * σ)) σ := by
    intro σ
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.log y * t) (Real.log y) σ := by
      simpa using (hasDerivAt_id σ).const_mul (Real.log y)
    have hexp := hmul.exp.div_const (Real.log y)
    refine hexp.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hlog]
  have hcont : Continuous fun σ : ℝ ↦ Real.exp (Real.log y * σ) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ ↦ hderiv σ) (hcont.intervalIntegrable a b)
  rw [hint, ← sub_div]
  congr 1
  simp_rw [Real.rpow_def_of_pos hy]

private theorem arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hcont : Continuous fun x : ℝ ↦ 1 / (1 + x ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun x ↦
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))
  have hint :
      (∫ x : ℝ in (0 : ℝ)..u, 1 / (1 + x ^ 2)) = Real.arctan u := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_arctan x) (hcont.intervalIntegrable 0 u)
    rw [Real.arctan_zero, sub_zero] at h
    exact h
  rw [← hint]
  have hmono :
      (∫ x : ℝ in (0 : ℝ)..u, 1 / (1 + x ^ 2)) ≤ ∫ _ : ℝ in (0 : ℝ)..u, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable 0 u)
      intervalIntegrable_const fun x _ ↦ ?_
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
  simpa using hmono

private theorem integral_const_div_add_sq {r a b : ℝ} (hr : r ≠ 0) :
    (∫ x : ℝ in a..b, r / (x ^ 2 + r ^ 2)) = Real.arctan (b / r) - Real.arctan (a / r) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.arctan (t / r)) (r / (x ^ 2 + r ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t / r) (1 / r) x := (hasDerivAt_id x).div_const r
    have h2 := (Real.hasDerivAt_arctan (x / r)).comp x h1
    refine h2.congr_deriv ?_
    field_simp [hr]
    ring
  have hcont : Continuous fun x : ℝ ↦ r / (x ^ 2 + r ^ 2) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) fun x ↦
      ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hr))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable a b)

private theorem integral_odd_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ∀ t : ℝ, f (-t) = -f t) (T : ℝ) :
    (∫ t in (-T)..T, f t) = 0 := by
  have hneg : -(∫ t in (-T)..T, f t) = ∫ t in (-T)..T, f t := by
    rw [← intervalIntegral.integral_neg]
    have hcomp := intervalIntegral.integral_comp_neg f (a := -T) (b := T)
    rw [neg_neg] at hcomp
    calc
      ∫ t in (-T)..T, -f t = ∫ t in (-T)..T, f (-t) :=
        intervalIntegral.integral_congr fun t _ ↦ (hf t).symm
      _ = ∫ t in (-T)..T, f t := hcomp
  have htwo : (2 : ℝ) • (∫ t in (-T)..T, f t) = 0 := by
    rw [two_smul]
    nth_rw 2 [← hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

private theorem integral_even_symm (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf : ∀ t : ℝ, f (-t) = f t) (T : ℝ) :
    (∫ t in (-T)..T, f t) = 2 * ∫ t in (0 : ℝ)..T, f t := by
  have hsplit : (∫ t in (-T)..T, f t) = (∫ t in (-T)..0, f t) + ∫ t in (0 : ℝ)..T, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-T) 0) (hf_cont.intervalIntegrable 0 T)).symm
  have hneg_eq : (∫ t in (-T)..0, f t) = ∫ t in (0 : ℝ)..T, f t := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := -T) (b := 0)
    rw [neg_zero, neg_neg] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ (hf t).symm
  rw [hsplit, hneg_eq]
  ring

noncomputable def perronKernel (y c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)

theorem perronKernel_eq_div_two_pi_mul_I (y c T : ℝ) :
    (1 / (2 * Real.pi * I)) *
        (I * ∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
      perronKernel y c T := by
  rw [perronKernel]
  field_simp [Complex.I_ne_zero]

noncomputable def perronLimit (y : ℝ) : ℝ :=
  if 1 < y then 1 else if y = 1 then 1 / 2 else 0

theorem perronKernel_one {c : ℝ} (hc : 0 < c) (T : ℝ) :
    perronKernel 1 c T = ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) := by
  rw [perronKernel]
  simp only [Complex.ofReal_one]
  have hcongr :
      (∫ t in (-T)..T, (1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
        ∫ t in (-T)..T,
          (((c / (t ^ 2 + c ^ 2) : ℝ) : ℂ) - (((t / (t ^ 2 + c ^ 2) : ℝ) : ℂ) * I)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.one_cpow]
    have hdenom : (c : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
    have hsq : (t ^ 2 + c ^ 2 : ℝ) ≠ 0 := by positivity
    have hcc : ((c : ℂ) - (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I) = (t : ℂ) ^ 2 + (c : ℂ) ^ 2 := by
      calc ((c : ℂ) - (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I)
          = (c : ℂ) ^ 2 - (t : ℂ) ^ 2 * I ^ 2 := by ring
        _ = (t : ℂ) ^ 2 + (c : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    have hsqc : (t : ℂ) ^ 2 + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hsq
    rw [div_eq_iff hdenom]
    push_cast
    calc (1 : ℂ) = ((t : ℂ) ^ 2 + (c : ℂ) ^ 2) * ((t : ℂ) ^ 2 + (c : ℂ) ^ 2)⁻¹ :=
          (mul_inv_cancel₀ hsqc).symm
      _ = (((c : ℂ) - (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I)) * ((t : ℂ) ^ 2 + (c : ℂ) ^ 2)⁻¹ := by
          rw [hcc]
      _ = _ := by ring
  have hcont1 : Continuous fun t : ℝ ↦ ((c / (t ^ 2 + c ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div ((continuous_pow 2).add continuous_const) fun t ↦
        ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)))
  have hcont2 : Continuous fun t : ℝ ↦ (((t / (t ^ 2 + c ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp
      (continuous_id.div ((continuous_pow 2).add continuous_const) fun t ↦
        ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)))).mul
      continuous_const
  have hodd :
      (∫ t in (-T)..T, (((t / (t ^ 2 + c ^ 2) : ℝ) : ℂ) * I)) = 0 := by
    refine integral_odd_symm _ (fun t ↦ ?_) T
    push_cast
    ring
  have hreal_int :
      (∫ t in (-T)..T, ((c / (t ^ 2 + c ^ 2) : ℝ) : ℂ)) =
        (((2 * Real.arctan (T / c) : ℝ) : ℂ)) := by
    have hofReal :
        (∫ t in (-T)..T, ((c / (t ^ 2 + c ^ 2) : ℝ) : ℂ)) =
          ((∫ t in (-T)..T, c / (t ^ 2 + c ^ 2) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hofReal, integral_const_div_add_sq hc.ne', neg_div, Real.arctan_neg]
    push_cast
    ring
  rw [hcongr, intervalIntegral.integral_sub (hcont1.intervalIntegrable (-T) T)
      (hcont2.intervalIntegrable (-T) T), hodd, sub_zero, hreal_int]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

theorem norm_perronKernel_one_sub_half_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel 1 c T - 1 / 2‖ ≤ c / (Real.pi * T) := by
  rw [perronKernel_one hc T]
  have heq : ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) - 1 / 2 =
      ((Real.arctan (T / c) / Real.pi - 1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hinv := Real.arctan_inv_of_pos (div_pos hT hc)
  rw [inv_div] at hinv
  have hdiff : Real.arctan (T / c) / Real.pi - 1 / 2 = -(Real.arctan (c / T) / Real.pi) := by
    rw [hinv]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr (div_pos hc hT).le)
    Real.pi_pos.le)]
  calc
    Real.arctan (c / T) / Real.pi ≤ (c / T) / Real.pi := by
      gcongr
      exact arctan_le_self_of_nonneg (div_pos hc hT).le
    _ = c / (Real.pi * T) := by ring

theorem norm_perronKernel_one_sub_one_le_one {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel 1 c T - 1‖ ≤ 1 := by
  rw [perronKernel_one hc T]
  have heq : ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) - 1 =
      ((Real.arctan (T / c) / Real.pi - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 ≤ Real.arctan (T / c) / Real.pi :=
    div_nonneg (Real.arctan_nonneg.mpr (div_pos hT hc).le) Real.pi_pos.le
  have hle : Real.arctan (T / c) / Real.pi ≤ 1 / 2 := by
    have hat : Real.arctan (T / c) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    calc
      Real.arctan (T / c) / Real.pi ≤ (Real.pi / 2) / Real.pi := by gcongr
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [abs_le]
  constructor <;> linarith

private noncomputable def rectBoundary (g : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, g ((x : ℂ) + (y₁ : ℂ) * I)) -
    (∫ x : ℝ in x₁..x₂, g ((x : ℂ) + (y₂ : ℂ) * I)) +
      I * (∫ t : ℝ in y₁..y₂, g ((x₂ : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ in y₁..y₂, g ((x₁ : ℂ) + (t : ℂ) * I))

private theorem rectBoundary_eq_zero_of_differentiableOn {g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hg : DifferentiableOn ℂ g (Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂)) :
    rectBoundary g x₁ x₂ y₁ y₂ = 0 := by
  have hu : Set.uIcc ((x₁ : ℂ) + (y₁ : ℂ) * I).re ((x₂ : ℂ) + (y₂ : ℂ) * I).re ×ℂ
      Set.uIcc ((x₁ : ℂ) + (y₁ : ℂ) * I).im ((x₂ : ℂ) + (y₂ : ℂ) * I).im =
      Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂ := by
    simp [Set.uIcc_of_le hx, Set.uIcc_of_le hy]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) (hu ▸ hg)
  simpa [rectBoundary, smul_eq_mul] using h

private theorem rectBoundary_inv_square {r : ℝ} (hr : 0 < r) :
    rectBoundary (fun s : ℂ ↦ s⁻¹) (-r) r (-r) r = 2 * Real.pi * I := by
  have hhoriz :
      (∫ x : ℝ in (-r)..r, ((x : ℂ) + ((-r : ℝ) : ℂ) * I)⁻¹) -
          (∫ x : ℝ in (-r)..r, ((x : ℂ) + (r : ℂ) * I)⁻¹) =
        Real.pi * I := by
    have hc1 : Continuous fun x : ℝ ↦ ((x : ℂ) + ((-r : ℝ) : ℂ) * I)⁻¹ :=
      Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x h ↦ by
        have him := congr_arg Complex.im h
        simp at him
        linarith
    have hc2 : Continuous fun x : ℝ ↦ ((x : ℂ) + (r : ℂ) * I)⁻¹ :=
      Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x h ↦ by
        have him := congr_arg Complex.im h
        simp at him
        linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable (-r) r)
      (hc2.intervalIntegrable (-r) r)]
    have hcongr :
        (∫ x : ℝ in (-r)..r, (((x : ℂ) + ((-r : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (r : ℂ) * I)⁻¹)) =
          (2 * I) * ((∫ x : ℝ in (-r)..r, r / (x ^ 2 + r ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hz1 : (x : ℂ) + ((-r : ℝ) : ℂ) * I ≠ 0 := by
        intro h
        have him := congr_arg Complex.im h
        simp at him
        linarith
      have hz2 : (x : ℂ) + (r : ℂ) * I ≠ 0 := by
        intro h
        have him := congr_arg Complex.im h
        simp at him
        linarith
      have hsq : (x ^ 2 + r ^ 2 : ℝ) ≠ 0 := by
        have := sq_pos_of_pos hr
        positivity
      rw [inv_sub_inv hz1 hz2, div_eq_mul_inv]
      have hden : ((x : ℂ) + ((-r : ℝ) : ℂ) * I) * ((x : ℂ) + (r : ℂ) * I) =
          ((x ^ 2 + r ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring_nf
        simp [Complex.I_sq]
      rw [hden]
      push_cast
      ring
    rw [hcongr, integral_const_div_add_sq hr.ne', div_self hr.ne', neg_div, div_self hr.ne',
      Real.arctan_neg, Real.arctan_one]
    push_cast
    ring
  have hvert :
      I * (∫ t : ℝ in (-r)..r, ((r : ℂ) + (t : ℂ) * I)⁻¹) -
          I * (∫ t : ℝ in (-r)..r, (((-r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) =
        Real.pi * I := by
    have hc1 : Continuous fun t : ℝ ↦ ((r : ℂ) + (t : ℂ) * I)⁻¹ :=
      Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun t h ↦ by
          have hre := congr_arg Complex.re h
          simp at hre
          linarith
    have hc2 : Continuous fun t : ℝ ↦ (((-r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ :=
      Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun t h ↦ by
          have hre := congr_arg Complex.re h
          simp at hre
          linarith
    rw [← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable (-r) r)
      (hc2.intervalIntegrable (-r) r)]
    have hcongr :
        (∫ t : ℝ in (-r)..r, (((r : ℂ) + (t : ℂ) * I)⁻¹ - (((-r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹)) =
          2 * ((∫ t : ℝ in (-r)..r, r / (t ^ 2 + r ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hz1 : (r : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h
        have hre := congr_arg Complex.re h
        simp at hre
        linarith
      have hz2 : ((-r : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := by
        intro h
        have hre := congr_arg Complex.re h
        simp at hre
        linarith
      have hsq : (t ^ 2 + r ^ 2 : ℝ) ≠ 0 := by
        have := sq_pos_of_pos hr
        positivity
      rw [inv_sub_inv hz1 hz2, div_eq_mul_inv]
      have hden : ((r : ℂ) + (t : ℂ) * I) * (((-r : ℝ) : ℂ) + (t : ℂ) * I) =
          -(((t ^ 2 + r ^ 2 : ℝ) : ℂ)) := by
        push_cast
        ring_nf
        simp [Complex.I_sq]
        ring
      rw [hden, inv_neg]
      push_cast
      ring
    rw [hcongr, integral_const_div_add_sq hr.ne', div_self hr.ne', neg_div, div_self hr.ne',
      Real.arctan_neg, Real.arctan_one]
    push_cast
    ring
  unfold rectBoundary
  calc
    (∫ x : ℝ in (-r)..r, ((x : ℂ) + ((-r : ℝ) : ℂ) * I)⁻¹) -
          (∫ x : ℝ in (-r)..r, ((x : ℂ) + (r : ℂ) * I)⁻¹) +
        I * (∫ t : ℝ in (-r)..r, ((r : ℂ) + (t : ℂ) * I)⁻¹) -
      I * (∫ t : ℝ in (-r)..r, (((-r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹)
        = ((∫ x : ℝ in (-r)..r, ((x : ℂ) + ((-r : ℝ) : ℂ) * I)⁻¹) -
            (∫ x : ℝ in (-r)..r, ((x : ℂ) + (r : ℂ) * I)⁻¹)) +
          (I * (∫ t : ℝ in (-r)..r, ((r : ℂ) + (t : ℂ) * I)⁻¹) -
            I * (∫ t : ℝ in (-r)..r, (((-r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹)) := by ring
    _ = Real.pi * I + Real.pi * I := by rw [hhoriz, hvert]
    _ = 2 * Real.pi * I := by ring

private theorem rectBoundary_sub_hole_eq_zero {g : ℂ → ℂ} {R c T r : ℝ}
    (hR : r < R) (hc : r < c) (hT : r < T) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g ((Set.Icc (-R) c ×ℂ Set.Icc (-T) T) \ {0})) :
    rectBoundary g (-R) c (-T) T = rectBoundary g (-r) r (-r) r := by
  have hnot0_left : (0 : ℂ) ∉ Set.Icc (-R) (-r) ×ℂ Set.Icc (-T) T := fun h ↦ by
    have := h.1.2
    simp at this
    linarith
  have hnot0_right : (0 : ℂ) ∉ Set.Icc r c ×ℂ Set.Icc (-T) T := fun h ↦ by
    have := h.1.1
    simp at this
    linarith
  have hnot0_bot : (0 : ℂ) ∉ Set.Icc (-r) r ×ℂ Set.Icc (-T) (-r) := fun h ↦ by
    have := h.2.2
    simp at this
    linarith
  have hnot0_top : (0 : ℂ) ∉ Set.Icc (-r) r ×ℂ Set.Icc r T := fun h ↦ by
    have := h.2.1
    simp at this
    linarith
  have hd_left : DifferentiableOn ℂ g (Set.Icc (-R) (-r) ×ℂ Set.Icc (-T) T) :=
    hg.mono fun z hz ↦ ⟨⟨⟨hz.1.1, hz.1.2.trans (by linarith)⟩, hz.2⟩,
      fun h0 ↦ hnot0_left (h0 ▸ hz)⟩
  have hd_right : DifferentiableOn ℂ g (Set.Icc r c ×ℂ Set.Icc (-T) T) :=
    hg.mono fun z hz ↦ ⟨⟨⟨(by linarith : -R ≤ r).trans hz.1.1, hz.1.2⟩, hz.2⟩,
      fun h0 ↦ hnot0_right (h0 ▸ hz)⟩
  have hd_bot : DifferentiableOn ℂ g (Set.Icc (-r) r ×ℂ Set.Icc (-T) (-r)) :=
    hg.mono fun z hz ↦ ⟨⟨⟨(by linarith : -R ≤ -r).trans hz.1.1,
        hz.1.2.trans (by linarith : r ≤ c)⟩, ⟨hz.2.1, hz.2.2.trans (by linarith)⟩⟩,
      fun h0 ↦ hnot0_bot (h0 ▸ hz)⟩
  have hd_top : DifferentiableOn ℂ g (Set.Icc (-r) r ×ℂ Set.Icc r T) :=
    hg.mono fun z hz ↦ ⟨⟨⟨(by linarith : -R ≤ -r).trans hz.1.1,
        hz.1.2.trans (by linarith : r ≤ c)⟩, ⟨(by linarith : -T ≤ r).trans hz.2.1, hz.2.2⟩⟩,
      fun h0 ↦ hnot0_top (h0 ▸ hz)⟩
  have h0_left := rectBoundary_eq_zero_of_differentiableOn (by linarith : -R ≤ -r)
    (by linarith : -T ≤ T) hd_left
  have h0_right := rectBoundary_eq_zero_of_differentiableOn hc.le (by linarith : -T ≤ T) hd_right
  have h0_bot := rectBoundary_eq_zero_of_differentiableOn (by linarith : -r ≤ r)
    (by linarith : -T ≤ -r) hd_bot
  have h0_top := rectBoundary_eq_zero_of_differentiableOn (by linarith : -r ≤ r) hT.le hd_top
  have hint_x (y : ℝ) (hy_mem : y = -T ∨ y = T) :
      (∫ x : ℝ in (-R)..c, g ((x : ℂ) + (y : ℂ) * I)) =
        (∫ x : ℝ in (-R)..(-r), g ((x : ℂ) + (y : ℂ) * I)) +
          (∫ x : ℝ in (-r)..r, g ((x : ℂ) + (y : ℂ) * I)) +
            (∫ x : ℝ in r..c, g ((x : ℂ) + (y : ℂ) * I)) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) c) := by
      have hm : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) (Set.Icc (-R) c) :=
        (Complex.continuous_ofReal.add continuous_const).continuousOn
      refine (hg.continuousOn).comp hm fun x hx ↦ ?_
      refine ⟨?_, ?_⟩
      · have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
        have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
        rw [Complex.mem_reProdIm, hre, him]
        refine ⟨hx, ?_⟩
        rcases hy_mem with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      · intro h0
        have him := congr_arg Complex.im h0
        simp at him
        rcases hy_mem with rfl | rfl <;> linarith
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) volume (-R) (-r) :=
      (hcont.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) volume (-r) r :=
      (hcont.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) volume r c :=
      (hcont.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    calc
      ∫ x : ℝ in (-R)..c, g ((x : ℂ) + (y : ℂ) * I)
          = (∫ x : ℝ in (-R)..r, g ((x : ℂ) + (y : ℂ) * I)) +
              ∫ x : ℝ in r..c, g ((x : ℂ) + (y : ℂ) * I) :=
        (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
      _ = (∫ x : ℝ in (-R)..(-r), g ((x : ℂ) + (y : ℂ) * I)) +
            (∫ x : ℝ in (-r)..r, g ((x : ℂ) + (y : ℂ) * I)) +
              ∫ x : ℝ in r..c, g ((x : ℂ) + (y : ℂ) * I) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hint_t (x : ℝ) (hx_mem : x = -r ∨ x = r) :
      (∫ t : ℝ in (-T)..T, g ((x : ℂ) + (t : ℂ) * I)) =
        (∫ t : ℝ in (-T)..(-r), g ((x : ℂ) + (t : ℂ) * I)) +
          (∫ t : ℝ in (-r)..r, g ((x : ℂ) + (t : ℂ) * I)) +
            (∫ t : ℝ in r..T, g ((x : ℂ) + (t : ℂ) * I)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ g ((x : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      have hm : ContinuousOn (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) (Set.Icc (-T) T) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      refine (hg.continuousOn).comp hm fun t ht ↦ ?_
      refine ⟨?_, ?_⟩
      · have hre : ((x : ℂ) + (t : ℂ) * I).re = x := by simp
        have him : ((x : ℂ) + (t : ℂ) * I).im = t := by simp
        rw [Complex.mem_reProdIm, hre, him]
        refine ⟨?_, ht⟩
        rcases hx_mem with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      · intro h0
        have hre := congr_arg Complex.re h0
        simp at hre
        rcases hx_mem with rfl | rfl <;> linarith
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ g ((x : ℂ) + (t : ℂ) * I)) volume (-T) (-r) :=
      (hcont.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ g ((x : ℂ) + (t : ℂ) * I)) volume (-r) r :=
      (hcont.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ g ((x : ℂ) + (t : ℂ) * I)) volume r T :=
      (hcont.mono (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    calc
      ∫ t : ℝ in (-T)..T, g ((x : ℂ) + (t : ℂ) * I)
          = (∫ t : ℝ in (-T)..r, g ((x : ℂ) + (t : ℂ) * I)) +
              ∫ t : ℝ in r..T, g ((x : ℂ) + (t : ℂ) * I) :=
        (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
      _ = (∫ t : ℝ in (-T)..(-r), g ((x : ℂ) + (t : ℂ) * I)) +
            (∫ t : ℝ in (-r)..r, g ((x : ℂ) + (t : ℂ) * I)) +
              ∫ t : ℝ in r..T, g ((x : ℂ) + (t : ℂ) * I) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hsum_zero :
      rectBoundary g (-R) (-r) (-T) T + rectBoundary g r c (-T) T +
          rectBoundary g (-r) r (-T) (-r) + rectBoundary g (-r) r r T = 0 := by
    rw [h0_left, h0_right, h0_bot, h0_top]
    ring
  rw [← sub_eq_zero, ← hsum_zero]
  unfold rectBoundary
  rw [hint_x (-T) (Or.inl rfl), hint_x T (Or.inr rfl), hint_t (-r) (Or.inl rfl),
    hint_t r (Or.inr rfl)]
  ring

private theorem norm_horiz_integral_cpow_div_le {y a b y0 : ℝ} (hy : 0 < y) (hy1 : y ≠ 1)
    (hab : a ≤ b) (hy0 : y0 ≠ 0) :
    ‖∫ σ : ℝ in a..b, (y : ℂ) ^ ((σ : ℂ) + (y0 : ℂ) * I) / ((σ : ℂ) + (y0 : ℂ) * I)‖ ≤
      (y ^ b - y ^ a) / (|y0| * Real.log y) := by
  have hy0_abs : 0 < |y0| := abs_pos.mpr hy0
  have hdenom_ne : ∀ σ : ℝ, (σ : ℂ) + (y0 : ℂ) * I ≠ 0 := by
    intro σ h
    have him := congr_arg Complex.im h
    simp at him
    exact hy0 him
  have hcont_c : Continuous fun σ : ℝ ↦
      (y : ℂ) ^ ((σ : ℂ) + (y0 : ℂ) * I) / ((σ : ℂ) + (y0 : ℂ) * I) :=
    (continuous_ofReal_add_mul_I_cpow hy y0).div
      (Complex.continuous_ofReal.add continuous_const) hdenom_ne
  have hle1 :
      ‖∫ σ : ℝ in a..b, (y : ℂ) ^ ((σ : ℂ) + (y0 : ℂ) * I) / ((σ : ℂ) + (y0 : ℂ) * I)‖ ≤
        ∫ σ : ℝ in a..b, ‖(y : ℂ) ^ ((σ : ℂ) + (y0 : ℂ) * I) / ((σ : ℂ) + (y0 : ℂ) * I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have hcont_r : Continuous fun σ : ℝ ↦ y ^ σ / |y0| :=
    (continuous_const.rpow continuous_id (fun _ ↦ Or.inl hy.ne')).div_const _
  have hle2 :
      (∫ σ : ℝ in a..b, ‖(y : ℂ) ^ ((σ : ℂ) + (y0 : ℂ) * I) / ((σ : ℂ) + (y0 : ℂ) * I)‖) ≤
        ∫ σ : ℝ in a..b, y ^ σ / |y0| := by
    refine intervalIntegral.integral_mono_on hab (hcont_c.norm.intervalIntegrable a b)
      (hcont_r.intervalIntegrable a b) fun σ _ ↦ ?_
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have him_le : |y0| ≤ ‖(σ : ℂ) + (y0 : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y0 : ℂ) * I)
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le σ) hy0_abs him_le
  have hint_r :
      (∫ σ : ℝ in a..b, y ^ σ / |y0|) = (y ^ b - y ^ a) / (|y0| * Real.log y) := by
    rw [intervalIntegral.integral_div, integral_rpow_base_const hy hy1]
    ring
  exact (hle1.trans hle2).trans_eq hint_r

private theorem norm_vert_integral_cpow_div_le {y x0 T : ℝ} (hy : 0 < y) (hx0 : x0 ≠ 0)
    (hT : 0 ≤ T) :
    ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) / ((x0 : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * T * y ^ x0) / |x0| := by
  have hx0_abs : 0 < |x0| := abs_pos.mpr hx0
  have hdenom_ne : ∀ t : ℝ, (x0 : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have hre := congr_arg Complex.re h
    simp at hre
    exact hx0 hre
  have hcont_c : Continuous fun t : ℝ ↦
      (y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) / ((x0 : ℂ) + (t : ℂ) * I) :=
    (continuous_ofReal_cpow_add_mul_I hy x0).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) hdenom_ne
  have hle1 :
      ‖∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) / ((x0 : ℂ) + (t : ℂ) * I)‖ ≤
        ∫ t : ℝ in (-T)..T, ‖(y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) / ((x0 : ℂ) + (t : ℂ) * I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hle2 :
      (∫ t : ℝ in (-T)..T, ‖(y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) / ((x0 : ℂ) + (t : ℂ) * I)‖) ≤
        ∫ _ : ℝ in (-T)..T, y ^ x0 / |x0| := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont_c.norm.intervalIntegrable (-T) T) intervalIntegrable_const fun t _ ↦ ?_
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hre_le : |x0| ≤ ‖(x0 : ℂ) + (t : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((x0 : ℂ) + (t : ℂ) * I)
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x0) hx0_abs hre_le
  have hconst : (∫ _ : ℝ in (-T)..T, y ^ x0 / |x0|) = (2 * T * y ^ x0) / |x0| := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact (hle1.trans hle2).trans_eq hconst

theorem norm_perronKernel_lt_one_le {y c T : ℝ} (hy : 0 < y) (hy1 : y < 1)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T‖ ≤ y ^ c / (Real.pi * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy hy1
  have hlog_abs : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hbound_R : ∀ R : ℝ, c ≤ R →
      ‖perronKernel y c T‖ ≤
        (y ^ c - y ^ R) / (Real.pi * T * (-Real.log y)) + T * y ^ R / (Real.pi * R) := by
    intro R hR
    have hR_pos : 0 < R := hc.trans_le hR
    let f : ℂ → ℂ := fun s ↦ (y : ℂ) ^ s / s
    have hf_diff : DifferentiableOn ℂ f (Set.Icc c R ×ℂ Set.Icc (-T) T) := by
      intro s hs
      have hs0 : s ≠ 0 := by
        intro h0
        have := hs.1.1
        rw [h0, Complex.zero_re] at this
        linarith
      exact ((differentiableAt_ofReal_cpow_const hy s).div differentiableAt_id hs0).differentiableWithinAt
    have hrect := rectBoundary_eq_zero_of_differentiableOn hR (by linarith : -T ≤ T) hf_diff
    unfold rectBoundary at hrect
    have hleft_eq :
        I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) =
          (∫ σ : ℝ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
            (∫ σ : ℝ in c..R, f ((σ : ℂ) + (T : ℂ) * I)) +
              I * (∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)) := by
      linear_combination -hrect
    have hmul := congr_arg (fun z : ℂ ↦ (-I) * z) hleft_eq
    have hlhs : (-I) * (I * ∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I) := by
      rw [← mul_assoc]
      simp
    rw [hlhs] at hmul
    have hnorm_int :
        ‖∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
          ‖∫ σ : ℝ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
            ‖∫ σ : ℝ in c..R, f ((σ : ℂ) + (T : ℂ) * I)‖ +
              ‖∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)‖ := by
      rw [hmul]
      calc
        ‖(-I) * ((∫ σ : ℝ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
              (∫ σ : ℝ in c..R, f ((σ : ℂ) + (T : ℂ) * I)) +
                I * (∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)))‖
            = ‖(∫ σ : ℝ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
                (∫ σ : ℝ in c..R, f ((σ : ℂ) + (T : ℂ) * I)) +
                  I * (∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I))‖ := by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        _ ≤ ‖(∫ σ : ℝ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
              (∫ σ : ℝ in c..R, f ((σ : ℂ) + (T : ℂ) * I))‖ +
                ‖I * (∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I))‖ := norm_add_le _ _
        _ ≤ (‖∫ σ : ℝ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
              ‖∫ σ : ℝ in c..R, f ((σ : ℂ) + (T : ℂ) * I)‖) +
                ‖∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_mul, Complex.norm_I, one_mul]
    have hbot := norm_horiz_integral_cpow_div_le hy hy1.ne hR (neg_ne_zero.mpr hT.ne')
    have htop := norm_horiz_integral_cpow_div_le hy hy1.ne hR hT.ne'
    have hright := norm_vert_integral_cpow_div_le hy hR_pos.ne' hT.le
    rw [abs_neg, abs_of_pos hT] at hbot
    rw [abs_of_pos hT] at htop
    rw [abs_of_pos hR_pos] at hright
    have hcomb :
        ‖∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
          2 * ((y ^ R - y ^ c) / (T * Real.log y)) + (2 * T * y ^ R) / R := by
      have h1 : ‖∫ σ : ℝ in c..R, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
          (y ^ R - y ^ c) / (T * Real.log y) := hbot
      have h2 : ‖∫ σ : ℝ in c..R, f ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          (y ^ R - y ^ c) / (T * Real.log y) := htop
      have h3 : ‖∫ t : ℝ in (-T)..T, f ((R : ℂ) + (t : ℂ) * I)‖ ≤
          (2 * T * y ^ R) / R := hright
      linarith
    have hperron_norm :
        ‖perronKernel y c T‖ =
          (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖ := by
      rw [perronKernel, norm_mul]
      congr 1
      rw [show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hperron_norm]
    calc
      (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖
          ≤ (1 / (2 * Real.pi)) * (2 * ((y ^ R - y ^ c) / (T * Real.log y)) +
              (2 * T * y ^ R) / R) := by gcongr
      _ = (y ^ c - y ^ R) / (Real.pi * T * (-Real.log y)) + T * y ^ R / (Real.pi * R) := by
        field_simp [Real.pi_ne_zero, hT.ne', hlog_neg.ne, hR_pos.ne']
        ring
  have hlim_pow : Tendsto (fun R : ℝ ↦ y ^ R) atTop (𝓝 0) :=
    tendsto_rpow_atTop_of_base_lt_one y (by linarith) hy1
  have hlim_rhs :
      Tendsto (fun R : ℝ ↦
          (y ^ c - y ^ R) / (Real.pi * T * (-Real.log y)) + T * y ^ R / (Real.pi * R))
        atTop (𝓝 (y ^ c / (Real.pi * T * (-Real.log y)))) := by
    have h1 : Tendsto (fun R : ℝ ↦ (y ^ c - y ^ R) / (Real.pi * T * (-Real.log y)))
        atTop (𝓝 ((y ^ c - 0) / (Real.pi * T * (-Real.log y)))) :=
      (tendsto_const_nhds.sub hlim_pow).div_const _
    have h2 : Tendsto (fun R : ℝ ↦ T * y ^ R / (Real.pi * R)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun R : ℝ ↦ (T / Real.pi) * y ^ R * R⁻¹)
          atTop (𝓝 ((T / Real.pi) * 0 * 0)) :=
        (tendsto_const_nhds.mul hlim_pow).mul tendsto_inv_atTop_zero
      simp only [mul_zero] at hmul
      refine hmul.congr fun R ↦ ?_
      ring
    simpa using h1.add h2
  have hle_lim : ‖perronKernel y c T‖ ≤ y ^ c / (Real.pi * T * (-Real.log y)) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs ((eventually_ge_atTop c).mono hbound_R)
  rwa [← hlog_abs] at hle_lim

theorem norm_perronKernel_gt_one_sub_one_le {y c T : ℝ} (hy1 : 1 < y)
    (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T - 1‖ ≤ y ^ c / (Real.pi * T * Real.log y) := by
  have hy : 0 < y := zero_lt_one.trans hy1
  have hlog_pos : 0 < Real.log y := Real.log_pos hy1
  let f : ℂ → ℂ := fun s ↦ (y : ℂ) ^ s / s
  have hf_diff : ∀ {S : Set ℂ}, (0 : ℂ) ∉ S → DifferentiableOn ℂ f S := by
    intro S h0 s hs
    have hs0 : s ≠ 0 := fun h ↦ h0 (h ▸ hs)
    exact ((differentiableAt_ofReal_cpow_const hy s).div differentiableAt_id hs0).differentiableWithinAt
  have hrect_outer : ∀ R : ℝ, 0 < R →
      rectBoundary f (-R) c (-T) T = 2 * Real.pi * I := by
    intro R hR
    let M : ℝ := min (min R c) T
    have hM : 0 < M := lt_min (lt_min hR hc) hT
    have hsub_eq : ∀ r : ℝ, 0 < r → r < M →
        rectBoundary f (-R) c (-T) T =
          2 * Real.pi * I + rectBoundary (fun s ↦ ((y : ℂ) ^ s - 1) / s) (-r) r (-r) r := by
      intro r hr hrM
      have hrR : r < R := hrM.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hrc : r < c := hrM.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hrT : r < T := hrM.trans_le (min_le_right _ _)
      have hh := rectBoundary_sub_hole_eq_zero hrR hrc hrT hr
        (hf_diff (S := (Set.Icc (-R) c ×ℂ Set.Icc (-T) T) \ {0}) fun h ↦ h.2 rfl)
      rw [hh]
      have hdecomp : ∀ s : ℂ, s ≠ 0 → f s = s⁻¹ + ((y : ℂ) ^ s - 1) / s := by
        intro s hs0
        dsimp [f]
        field_simp [hs0]
        ring
      have hc_inv_x (y0 : ℝ) (hy0 : y0 ≠ 0) :
          Continuous fun x : ℝ ↦ ((x : ℂ) + (y0 : ℂ) * I)⁻¹ :=
        Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x h ↦ by
          have him := congr_arg Complex.im h
          simp at him
          exact hy0 him
      have hc_inv_t (x0 : ℝ) (hx0 : x0 ≠ 0) :
          Continuous fun t : ℝ ↦ ((x0 : ℂ) + (t : ℂ) * I)⁻¹ :=
        Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          fun t h ↦ by
            have hre := congr_arg Complex.re h
            simp at hre
            exact hx0 hre
      have hc_rem_x (y0 : ℝ) (hy0 : y0 ≠ 0) :
          Continuous fun x : ℝ ↦ ((y : ℂ) ^ ((x : ℂ) + (y0 : ℂ) * I) - 1) /
            ((x : ℂ) + (y0 : ℂ) * I) :=
        ((continuous_ofReal_add_mul_I_cpow hy y0).sub continuous_const).div
          (Complex.continuous_ofReal.add continuous_const) fun x h ↦ by
            have him := congr_arg Complex.im h
            simp at him
            exact hy0 him
      have hc_rem_t (x0 : ℝ) (hx0 : x0 ≠ 0) :
          Continuous fun t : ℝ ↦ ((y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) - 1) /
            ((x0 : ℂ) + (t : ℂ) * I) :=
        ((continuous_ofReal_cpow_add_mul_I hy x0).sub continuous_const).div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h ↦ by
            have hre := congr_arg Complex.re h
            simp at hre
            exact hx0 hre
      have hsplit_rect :
          rectBoundary f (-r) r (-r) r =
            rectBoundary (fun s ↦ s⁻¹) (-r) r (-r) r +
              rectBoundary (fun s ↦ ((y : ℂ) ^ s - 1) / s) (-r) r (-r) r := by
        have hbot_eq :
            (∫ x : ℝ in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) =
              (∫ x : ℝ in (-r)..r, ((x : ℂ) + ((-r : ℝ) : ℂ) * I)⁻¹) +
                ∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + ((-r : ℝ) : ℂ) * I) - 1) /
                  ((x : ℂ) + ((-r : ℝ) : ℂ) * I) := by
          have hcongr :
              (∫ x : ℝ in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) =
                ∫ x : ℝ in (-r)..r, (((x : ℂ) + ((-r : ℝ) : ℂ) * I)⁻¹ +
                  ((y : ℂ) ^ ((x : ℂ) + ((-r : ℝ) : ℂ) * I) - 1) /
                    ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) :=
            intervalIntegral.integral_congr fun x _ ↦ hdecomp _ fun h ↦ by
              have him := congr_arg Complex.im h; simp at him; linarith
          rw [hcongr, intervalIntegral.integral_add
            ((hc_inv_x (-r) (neg_ne_zero.mpr hr.ne')).intervalIntegrable (-r) r)
            ((hc_rem_x (-r) (neg_ne_zero.mpr hr.ne')).intervalIntegrable (-r) r)]
        have htop_eq :
            (∫ x : ℝ in (-r)..r, f ((x : ℂ) + (r : ℂ) * I)) =
              (∫ x : ℝ in (-r)..r, ((x : ℂ) + (r : ℂ) * I)⁻¹) +
                ∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + (r : ℂ) * I) - 1) /
                  ((x : ℂ) + (r : ℂ) * I) := by
          have hcongr :
              (∫ x : ℝ in (-r)..r, f ((x : ℂ) + (r : ℂ) * I)) =
                ∫ x : ℝ in (-r)..r, (((x : ℂ) + (r : ℂ) * I)⁻¹ +
                  ((y : ℂ) ^ ((x : ℂ) + (r : ℂ) * I) - 1) / ((x : ℂ) + (r : ℂ) * I)) :=
            intervalIntegral.integral_congr fun x _ ↦ hdecomp _ fun h ↦ by
              have him := congr_arg Complex.im h; simp at him; linarith
          rw [hcongr, intervalIntegral.integral_add
            ((hc_inv_x r hr.ne').intervalIntegrable (-r) r)
            ((hc_rem_x r hr.ne').intervalIntegrable (-r) r)]
        have hright_eq :
            (∫ t : ℝ in (-r)..r, f ((r : ℂ) + (t : ℂ) * I)) =
              (∫ t : ℝ in (-r)..r, ((r : ℂ) + (t : ℂ) * I)⁻¹) +
                ∫ t : ℝ in (-r)..r, ((y : ℂ) ^ ((r : ℂ) + (t : ℂ) * I) - 1) /
                  ((r : ℂ) + (t : ℂ) * I) := by
          have hcongr :
              (∫ t : ℝ in (-r)..r, f ((r : ℂ) + (t : ℂ) * I)) =
                ∫ t : ℝ in (-r)..r, (((r : ℂ) + (t : ℂ) * I)⁻¹ +
                  ((y : ℂ) ^ ((r : ℂ) + (t : ℂ) * I) - 1) / ((r : ℂ) + (t : ℂ) * I)) :=
            intervalIntegral.integral_congr fun t _ ↦ hdecomp _ fun h ↦ by
              have hre := congr_arg Complex.re h; simp at hre; linarith
          rw [hcongr, intervalIntegral.integral_add
            ((hc_inv_t r hr.ne').intervalIntegrable (-r) r)
            ((hc_rem_t r hr.ne').intervalIntegrable (-r) r)]
        have hleft_eq :
            (∫ t : ℝ in (-r)..r, f (((-r : ℝ) : ℂ) + (t : ℂ) * I)) =
              (∫ t : ℝ in (-r)..r, (((-r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹) +
                ∫ t : ℝ in (-r)..r, ((y : ℂ) ^ (((-r : ℝ) : ℂ) + (t : ℂ) * I) - 1) /
                  (((-r : ℝ) : ℂ) + (t : ℂ) * I) := by
          have hcongr :
              (∫ t : ℝ in (-r)..r, f (((-r : ℝ) : ℂ) + (t : ℂ) * I)) =
                ∫ t : ℝ in (-r)..r, ((((-r : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ +
                  ((y : ℂ) ^ (((-r : ℝ) : ℂ) + (t : ℂ) * I) - 1) /
                    (((-r : ℝ) : ℂ) + (t : ℂ) * I)) :=
            intervalIntegral.integral_congr fun t _ ↦ hdecomp _ fun h ↦ by
              have hre := congr_arg Complex.re h; simp at hre; linarith
          rw [hcongr, intervalIntegral.integral_add
            ((hc_inv_t (-r) (neg_ne_zero.mpr hr.ne')).intervalIntegrable (-r) r)
            ((hc_rem_t (-r) (neg_ne_zero.mpr hr.ne')).intervalIntegrable (-r) r)]
        unfold rectBoundary
        rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
        ring
      rw [hsplit_rect, rectBoundary_inv_square hr]
    have hrem_bound : ∀ r : ℝ, 0 < r → r < M →
        ‖rectBoundary (fun s ↦ ((y : ℂ) ^ s - 1) / s) (-r) r (-r) r‖ ≤
          8 * r * Real.log y * Real.exp (2 * r * Real.log y) := by
      intro r hr _
      have hpt : ∀ s : ℂ, |s.re| ≤ r → |s.im| ≤ r → s ≠ 0 →
          ‖((y : ℂ) ^ s - 1) / s‖ ≤ Real.log y * Real.exp (2 * r * Real.log y) := by
        intro s hre him hs0
        have hy0c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        have hcpow : (y : ℂ) ^ s = Complex.exp ((Real.log y : ℂ) * s) := by
          rw [Complex.cpow_def_of_ne_zero hy0c, ← Complex.ofReal_log hy.le, mul_comm]
        have hsnorm : ‖s‖ ≤ 2 * r := by
          calc
            ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * I‖ := by rw [Complex.re_add_im]
            _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
            _ = |s.re| + |s.im| := by simp [Complex.norm_real]
            _ ≤ r + r := add_le_add hre him
            _ = 2 * r := by ring
        have hwnorm : ‖(Real.log y : ℂ) * s‖ = Real.log y * ‖s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
        rw [hcpow, norm_div]
        calc
          ‖Complex.exp ((Real.log y : ℂ) * s) - 1‖ / ‖s‖
              ≤ (‖(Real.log y : ℂ) * s‖ * Real.exp ‖(Real.log y : ℂ) * s‖) / ‖s‖ :=
            div_le_div_of_nonneg_right (norm_cexp_sub_one_le _) (norm_nonneg s)
          _ = Real.log y * Real.exp (Real.log y * ‖s‖) := by
            rw [hwnorm]
            field_simp [norm_ne_zero_iff.mpr hs0]
          _ ≤ Real.log y * Real.exp (2 * r * Real.log y) := by
            have hmul : Real.log y * ‖s‖ ≤ 2 * r * Real.log y :=
              (mul_le_mul_of_nonneg_left hsnorm hlog_pos.le).trans_eq (by ring)
            gcongr
      have hside_x (y0 : ℝ) (hy0_abs : |y0| ≤ r) (hy0 : y0 ≠ 0) :
          ‖∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + (y0 : ℂ) * I) - 1) /
              ((x : ℂ) + (y0 : ℂ) * I)‖ ≤
            2 * r * Real.log y * Real.exp (2 * r * Real.log y) := by
        have hcont : Continuous fun x : ℝ ↦
            ((y : ℂ) ^ ((x : ℂ) + (y0 : ℂ) * I) - 1) / ((x : ℂ) + (y0 : ℂ) * I) :=
          ((continuous_ofReal_add_mul_I_cpow hy y0).sub continuous_const).div
            (Complex.continuous_ofReal.add continuous_const) fun x h ↦ by
              have him := congr_arg Complex.im h; simp at him; exact hy0 him
        have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun x : ℝ ↦ ((y : ℂ) ^ ((x : ℂ) + (y0 : ℂ) * I) - 1) /
            ((x : ℂ) + (y0 : ℂ) * I)) (by linarith : -r ≤ r)
        have hle2 :
            (∫ x : ℝ in (-r)..r, ‖((y : ℂ) ^ ((x : ℂ) + (y0 : ℂ) * I) - 1) /
                ((x : ℂ) + (y0 : ℂ) * I)‖) ≤
              ∫ _ : ℝ in (-r)..r, Real.log y * Real.exp (2 * r * Real.log y) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcont.norm.intervalIntegrable (-r) r) intervalIntegrable_const fun x hx ↦ ?_
          apply hpt
          · simpa [abs_le] using hx
          · simpa using hy0_abs
          · intro h; have him := congr_arg Complex.im h; simp at him; exact hy0 him
        have hconst :
            (∫ _ : ℝ in (-r)..r, Real.log y * Real.exp (2 * r * Real.log y)) =
              2 * r * Real.log y * Real.exp (2 * r * Real.log y) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        exact (hle1.trans hle2).trans_eq hconst
      have hside_t (x0 : ℝ) (hx0_abs : |x0| ≤ r) (hx0 : x0 ≠ 0) :
          ‖∫ t : ℝ in (-r)..r, ((y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) - 1) /
              ((x0 : ℂ) + (t : ℂ) * I)‖ ≤
            2 * r * Real.log y * Real.exp (2 * r * Real.log y) := by
        have hcont : Continuous fun t : ℝ ↦
            ((y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) - 1) / ((x0 : ℂ) + (t : ℂ) * I) :=
          ((continuous_ofReal_cpow_add_mul_I hy x0).sub continuous_const).div
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h ↦ by
              have hre := congr_arg Complex.re h; simp at hre; exact hx0 hre
        have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun t : ℝ ↦ ((y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) - 1) /
            ((x0 : ℂ) + (t : ℂ) * I)) (by linarith : -r ≤ r)
        have hle2 :
            (∫ t : ℝ in (-r)..r, ‖((y : ℂ) ^ ((x0 : ℂ) + (t : ℂ) * I) - 1) /
                ((x0 : ℂ) + (t : ℂ) * I)‖) ≤
              ∫ _ : ℝ in (-r)..r, Real.log y * Real.exp (2 * r * Real.log y) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcont.norm.intervalIntegrable (-r) r) intervalIntegrable_const fun t ht ↦ ?_
          apply hpt
          · simpa using hx0_abs
          · simpa [abs_le] using ht
          · intro h; have hre := congr_arg Complex.re h; simp at hre; exact hx0 hre
        have hconst :
            (∫ _ : ℝ in (-r)..r, Real.log y * Real.exp (2 * r * Real.log y)) =
              2 * r * Real.log y * Real.exp (2 * r * Real.log y) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        exact (hle1.trans hle2).trans_eq hconst
      unfold rectBoundary
      have hb1 := hside_x (-r) (by rw [abs_neg, abs_of_pos hr]) (neg_ne_zero.mpr hr.ne')
      have hb2 := hside_x r (by rw [abs_of_pos hr]) hr.ne'
      have hb3 := hside_t r (by rw [abs_of_pos hr]) hr.ne'
      have hb4 := hside_t (-r) (by rw [abs_neg, abs_of_pos hr]) (neg_ne_zero.mpr hr.ne')
      have hsub := norm_sub_le
        (∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + ((-r : ℝ) : ℂ) * I) - 1) /
          ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
        (∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + (r : ℂ) * I) - 1) /
          ((x : ℂ) + (r : ℂ) * I))
      have hadd := norm_add_le
        ((∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + ((-r : ℝ) : ℂ) * I) - 1) /
          ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + (r : ℂ) * I) - 1) /
            ((x : ℂ) + (r : ℂ) * I)))
        (I * (∫ t : ℝ in (-r)..r, ((y : ℂ) ^ ((r : ℂ) + (t : ℂ) * I) - 1) /
          ((r : ℂ) + (t : ℂ) * I)))
      have hall := norm_sub_le
        ((∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + ((-r : ℝ) : ℂ) * I) - 1) /
          ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-r)..r, ((y : ℂ) ^ ((x : ℂ) + (r : ℂ) * I) - 1) /
            ((x : ℂ) + (r : ℂ) * I)) +
          I * (∫ t : ℝ in (-r)..r, ((y : ℂ) ^ ((r : ℂ) + (t : ℂ) * I) - 1) /
            ((r : ℂ) + (t : ℂ) * I)))
        (I * (∫ t : ℝ in (-r)..r, ((y : ℂ) ^ (((-r : ℝ) : ℂ) + (t : ℂ) * I) - 1) /
          (((-r : ℝ) : ℂ) + (t : ℂ) * I)))
      rw [norm_mul, Complex.norm_I, one_mul] at hadd hall
      linarith
    have hnorm_diff : ∀ ε : ℝ, 0 < ε → ‖rectBoundary f (-R) c (-T) T - 2 * Real.pi * I‖ < ε := by
      intro ε hε
      have ht0 : Tendsto (fun r : ℝ ↦ 8 * r * Real.log y * Real.exp (2 * r * Real.log y))
          (𝓝 0) (𝓝 0) := by
        have hcont : Continuous fun r : ℝ ↦ 8 * r * Real.log y * Real.exp (2 * r * Real.log y) :=
          ((continuous_const.mul continuous_id).mul continuous_const).mul
            (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const))
        simpa using (hcont.continuousAt (x := 0)).tendsto
      obtain ⟨δ0, hδ0, hball⟩ := Metric.tendsto_nhds_nhds.mp ht0 ε hε
      let r := min (M / 2) (δ0 / 2)
      have hr : 0 < r := lt_min (half_pos hM) (half_pos hδ0)
      have hrM : r < M := (min_le_left _ _).trans_lt (half_lt_self hM)
      have hrδ : dist r 0 < δ0 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ0)
      have hbd := hball hrδ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
      have heq := hsub_eq r hr hrM
      rw [heq, add_sub_cancel_left]
      exact (hrem_bound r hr hrM).trans_lt hbd
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using (hnorm_diff ε hε).le))
  have hbound_R : ∀ R : ℝ, 0 < R →
      ‖perronKernel y c T - 1‖ ≤
        (y ^ c - y ^ (-R)) / (Real.pi * T * Real.log y) + T * y ^ (-R) / (Real.pi * R) := by
    intro R hR
    have hrect := hrect_outer R hR
    unfold rectBoundary at hrect
    have hright_eq :
        I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * Real.pi * I =
          (∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)) -
            (∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
              I * (∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)) := by
      linear_combination hrect
    have hmul := congr_arg (fun z : ℂ ↦ (1 / (2 * Real.pi * I)) * z) hright_eq
    have hlhs :
        (1 / (2 * Real.pi * I)) *
            (I * (∫ t : ℝ in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - 2 * Real.pi * I) =
          perronKernel y c T - 1 := by
      rw [mul_sub, perronKernel_eq_div_two_pi_mul_I]
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [div_mul_cancel₀ _ hpi]
    rw [hlhs] at hmul
    have hbot := norm_horiz_integral_cpow_div_le hy hy1.ne' (by linarith : -R ≤ c)
      (neg_ne_zero.mpr hT.ne')
    have htop := norm_horiz_integral_cpow_div_le hy hy1.ne' (by linarith : -R ≤ c) hT.ne'
    have hleft := norm_vert_integral_cpow_div_le hy (neg_ne_zero.mpr hR.ne') hT.le
    rw [abs_neg, abs_of_pos hT] at hbot
    rw [abs_of_pos hT] at htop
    rw [abs_neg, abs_of_pos hR] at hleft
    have hnorm_num : ‖(1 / (2 * Real.pi * I) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, norm_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg Real.pi_pos.le]
    rw [hmul, norm_mul, hnorm_num]
    have hsum :
        ‖(∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)) -
            (∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
              I * (∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
          2 * ((y ^ c - y ^ (-R)) / (T * Real.log y)) + (2 * T * y ^ (-R)) / R := by
      have h1 : ‖∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          (y ^ c - y ^ (-R)) / (T * Real.log y) := htop
      have h2 : ‖∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
          (y ^ c - y ^ (-R)) / (T * Real.log y) := hbot
      have h3 : ‖∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          (2 * T * y ^ (-R)) / R := hleft
      have hsub := norm_sub_le
        (∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I))
        (∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I))
      have hadd := norm_add_le
        ((∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
        (I * (∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I)))
      rw [norm_mul, Complex.norm_I, one_mul] at hadd
      linarith
    calc
      (1 / (2 * Real.pi)) *
          ‖(∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + (T : ℂ) * I)) -
              (∫ σ : ℝ in (-R)..c, f ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
                I * (∫ t : ℝ in (-T)..T, f (((-R : ℝ) : ℂ) + (t : ℂ) * I))‖
          ≤ (1 / (2 * Real.pi)) *
              (2 * ((y ^ c - y ^ (-R)) / (T * Real.log y)) + (2 * T * y ^ (-R)) / R) := by
        gcongr
      _ = (y ^ c - y ^ (-R)) / (Real.pi * T * Real.log y) + T * y ^ (-R) / (Real.pi * R) := by
        field_simp [Real.pi_ne_zero, hT.ne', hlog_pos.ne, hR.ne']
  have hlim_pow : Tendsto (fun R : ℝ ↦ y ^ (-R)) atTop (𝓝 0) := by
    have hinv : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    have ht := tendsto_rpow_atTop_of_base_lt_one y⁻¹ (by linarith [inv_pos.mpr hy]) hinv
    refine ht.congr fun R ↦ ?_
    rw [Real.rpow_neg hy.le, Real.inv_rpow hy.le]
  have hlim_rhs :
      Tendsto (fun R : ℝ ↦
          (y ^ c - y ^ (-R)) / (Real.pi * T * Real.log y) + T * y ^ (-R) / (Real.pi * R))
        atTop (𝓝 (y ^ c / (Real.pi * T * Real.log y))) := by
    have h1 : Tendsto (fun R : ℝ ↦ (y ^ c - y ^ (-R)) / (Real.pi * T * Real.log y))
        atTop (𝓝 ((y ^ c - 0) / (Real.pi * T * Real.log y))) :=
      (tendsto_const_nhds.sub hlim_pow).div_const _
    have h2 : Tendsto (fun R : ℝ ↦ T * y ^ (-R) / (Real.pi * R)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun R : ℝ ↦ (T / Real.pi) * y ^ (-R) * R⁻¹)
          atTop (𝓝 ((T / Real.pi) * 0 * 0)) :=
        (tendsto_const_nhds.mul hlim_pow).mul tendsto_inv_atTop_zero
      simp only [mul_zero] at hmul
      refine hmul.congr fun R ↦ ?_
      ring
    simpa using h1.add h2
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
    ((eventually_gt_atTop (0 : ℝ)).mono hbound_R)

theorem tendsto_perronKernel {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Tendsto (perronKernel y c) atTop (𝓝 (perronLimit y : ℂ)) := by
  rcases lt_trichotomy y 1 with hy_lt | rfl | hy_gt
  · have hlim : Tendsto (fun T : ℝ ↦ y ^ c / (Real.pi * T * |Real.log y|)) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.const_mul (y ^ c / (Real.pi * |Real.log y|))
      rw [mul_zero] at hinv
      refine hinv.congr fun T ↦ ?_
      ring
    rw [perronLimit, ite_eq_right hy_lt.not_gt, ite_eq_right hy_lt.ne, Complex.ofReal_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa using norm_perronKernel_lt_one_le hy hy_lt hc hT
  · have hlim : Tendsto (fun T : ℝ ↦ c / (Real.pi * T)) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.const_mul (c / Real.pi)
      rw [mul_zero] at hinv
      refine hinv.congr fun T ↦ ?_
      ring
    have heq : (perronLimit 1 : ℂ) = 1 / 2 := by
      simp [perronLimit]
    rw [heq, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact norm_perronKernel_one_sub_half_le hc hT
  · have hlim : Tendsto (fun T : ℝ ↦ y ^ c / (Real.pi * T * Real.log y)) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.const_mul (y ^ c / (Real.pi * Real.log y))
      rw [mul_zero] at hinv
      refine hinv.congr fun T ↦ ?_
      ring
    have heq : (perronLimit y : ℂ) = 1 := by
      simp [perronLimit, hy_gt]
    rw [heq, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact norm_perronKernel_gt_one_sub_one_le hy_gt hc hT

theorem norm_perronKernel_le {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T‖ ≤ (y ^ c / Real.pi) * (1 + Real.log (max T c / c)) := by
  have hcont_c : Continuous fun t : ℝ ↦ (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) :=
    (continuous_ofReal_cpow_add_mul_I hy c).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t h ↦ by
        have hre := congr_arg Complex.re h
        simp at hre
        linarith
  have hnorm_pt (t : ℝ) :
      ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ =
        y ^ c * (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹ := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, div_eq_mul_inv]
    have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    rw [hre]
  have hle1 :
      ‖∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        y ^ c * ∫ t in (-T)..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ ↦ (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I))
      (by linarith : -T ≤ T)
    have h2 : (∫ t in (-T)..T, ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖) =
        y ^ c * ∫ t in (-T)..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ hnorm_pt t
    exact h1.trans_eq h2
  have hcont_inv : Continuous fun t : ℝ ↦ (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹ :=
    Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm
      fun t h ↦ by
        have hre := congr_arg Complex.re (norm_eq_zero.mp h)
        simp at hre
        linarith
  have heven : ∀ t : ℝ, (‖(c : ℂ) + ((-t : ℝ) : ℂ) * I‖)⁻¹ = (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹ := by
    intro t
    congr 1
    have heq : (c : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ ((c : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [heq, Complex.norm_conj]
  rw [integral_even_symm _ hcont_inv heven T] at hle1
  let m : ℝ := min T c
  have hm0 : 0 ≤ m := le_min hT.le hc.le
  have hmT : m ≤ T := min_le_left T c
  have hsplit :
      (∫ t in (0 : ℝ)..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) =
        (∫ t in (0 : ℝ)..m, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) +
          ∫ t in m..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_inv.intervalIntegrable 0 m) (hcont_inv.intervalIntegrable m T)).symm
  have hpart1 : (∫ t in (0 : ℝ)..m, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) ≤ 1 := by
    have hmono :
        (∫ t in (0 : ℝ)..m, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) ≤ ∫ _ in (0 : ℝ)..m, c⁻¹ := by
      refine intervalIntegral.integral_mono_on hm0 (hcont_inv.intervalIntegrable 0 m)
        intervalIntegrable_const fun t _ ↦ ?_
      have hre : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa [abs_of_pos hc] using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
      exact inv_anti₀ hc hre
    have hconst : (∫ _ in (0 : ℝ)..m, c⁻¹) = m / c := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_eq_mul_inv]
    rw [hconst] at hmono
    have hle_one : m / c ≤ 1 := (div_le_one hc).mpr (min_le_right T c)
    exact hmono.trans hle_one
  have hpart2 : (∫ t in m..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) ≤ Real.log (max T c / c) := by
    rcases le_or_gt T c with hTc | hcT
    · have hm_eq : m = T := min_eq_left hTc
      have hmax_eq : max T c = c := max_eq_right hTc
      rw [hm_eq, hmax_eq, div_self hc.ne', Real.log_one, intervalIntegral.integral_same]
    · have hm_eq : m = c := min_eq_right hcT.le
      have hmax_eq : max T c = T := max_eq_left hcT.le
      rw [hm_eq, hmax_eq]
      have hcont_t : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.uIcc c T) := by
        refine continuousOn_inv₀.mono fun t ht ↦ ?_
        rw [Set.uIcc_of_le hcT.le] at ht
        exact (lt_of_lt_of_le hc ht.1).ne'
      have hmono :
          (∫ t in c..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) ≤ ∫ t in c..T, t⁻¹ := by
        refine intervalIntegral.integral_mono_on hcT.le (hcont_inv.intervalIntegrable c T)
          hcont_t.intervalIntegrable fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hc ht.1
        have him : t ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
          simpa [abs_of_pos ht_pos] using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
        exact inv_anti₀ ht_pos him
      have hlog : (∫ t in c..T, t⁻¹) = Real.log (T / c) := by
        rw [integral_inv_of_pos hc hT]
      exact hmono.trans_eq hlog
  have hsum_inv : (∫ t in (0 : ℝ)..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹) ≤ 1 + Real.log (max T c / c) :=
    hsplit.trans_le (add_le_add hpart1 hpart2)
  have hperron_norm :
      ‖perronKernel y c T‖ =
        (1 / (2 * Real.pi)) *
          ‖∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖ := by
    rw [perronKernel, norm_mul]
    congr 1
    rw [show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hperron_norm]
  calc
    (1 / (2 * Real.pi)) *
        ‖∫ t in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)‖
        ≤ (1 / (2 * Real.pi)) * (y ^ c * (2 * ∫ t in (0 : ℝ)..T, (‖(c : ℂ) + (t : ℂ) * I‖)⁻¹)) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (y ^ c * (2 * (1 + Real.log (max T c / c)))) := by
      gcongr
    _ = (y ^ c / Real.pi) * (1 + Real.log (max T c / c)) := by
      field_simp [Real.pi_ne_zero]

end AnalyticNumberTheory.DirichletSeries
end

end SourcePart001

