import Conjectures.Tfc.Route252Part01.Stereo
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route252Helpers

noncomputable def potentialFun (u : X3 → ℝ) (x : X3) : ℝ :=
  ∫ y : X3, KFun (x - y) * |u y| ^ (3 / 2 : ℝ)

lemma potentialFun_congr_ae {u₁ u₂ : X3 → ℝ} (h : u₁ =ᵐ[volume] u₂) (x : X3) :
    potentialFun u₁ x = potentialFun u₂ x := by
  dsimp only [potentialFun]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- Integrability of the scale-invariant 1D Riesz kernel t^(1 - γ) * log |(1+t)/(1-t)| on (0, ∞)
    for every γ ∈ (1, 3). -/
lemma integrableOn_log_ratio_rpow {γ : ℝ} (h1 : 1 < γ) (h3 : γ < 3) :
    IntegrableOn (fun t : ℝ => t ^ (1 - γ) * Real.log (|(1 + t) / (1 - t)|)) (Ioi (0 : ℝ)) := by
  -- Split Ioi 0 = Ioc 0 (1/2) ∪ Ioc (1/2) 2 ∪ Ioi 2
  have hunion : Ioi (0 : ℝ) = (Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 2) ∪ Ioi 2 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases h12 : t ≤ 1 / 2
      · exact Or.inl (Or.inl ⟨ht, h12⟩)
      · by_cases h2 : t ≤ 2
        · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
        · exact Or.inr (by linarith)
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ht) <;> linarith
  rw [hunion]
  have hmeas_fn : Measurable (fun t : ℝ => t ^ (1 - γ) * Real.log (|(1 + t) / (1 - t)|)) :=
    (measurable_id.pow_const (1 - γ)).mul (Real.measurable_log.comp (by fun_prop))
  refine (IntegrableOn.union (IntegrableOn.union ?_ ?_) ?_)
  · -- Piece 1: t ∈ (0, 1/2], log |(1+t)/(1-t)| = log (1 + 2t/(1-t)) <= 2t/(1-t) <= 4 t
    have hdom : IntegrableOn (fun t : ℝ => 4 * t ^ (2 - γ)) (Ioc (0 : ℝ) (1 / 2)) := by
      have hi : IntervalIntegrable (fun t : ℝ => t ^ (2 - γ)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi).const_mul 4
    refine hdom.mono' hmeas_fn.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 / 2 := ht.2
    have hrat_eq : |(1 + t) / (1 - t)| = 1 + 2 * t / (1 - t) := by
      rw [abs_of_pos (div_pos (by linarith) (by linarith))]
      field_simp [(show 1 - t ≠ 0 by linarith)]; ring
    have hfrac_nn : 0 ≤ 2 * t / (1 - t) := div_nonneg (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log |(1 + t) / (1 - t)| := by
      rw [hrat_eq]; apply Real.log_nonneg; linarith
    have hlog_le : Real.log |(1 + t) / (1 - t)| ≤ 4 * t := by
      rw [hrat_eq]
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * t / (1 - t))
      have h2 : 2 * t / (1 - t) ≤ 4 * t := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - t)]; nlinarith
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hlog_nn)]
    have hrp : t ^ (1 - γ) * (4 * t) = 4 * t ^ (2 - γ) := by
      calc t ^ (1 - γ) * (4 * t) = 4 * (t ^ (1 - γ) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * t ^ ((1 - γ) + 1) := by rw [← Real.rpow_add ht0]
        _ = 4 * t ^ (2 - γ) := by congr 2; ring
    calc t ^ (1 - γ) * Real.log |(1 + t) / (1 - t)|
        ≤ t ^ (1 - γ) * (4 * t) := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg ht0.le _)
      _ = 4 * t ^ (2 - γ) := hrp
  · -- Piece 2: t ∈ (1/2, 2], t^(1 - γ) <= max ((1/2)^(1-γ)) (2^(1-γ)), and log |(1+t)/(1-t)| <= log 3 + |log |t - 1||
    set M : ℝ := max ((1 / 2 : ℝ) ^ (1 - γ)) ((2 : ℝ) ^ (1 - γ))
    have hM_nn : 0 ≤ M := le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
    have hlog_int : IntegrableOn (fun t : ℝ => |Real.log (|t - 1|)|) (Ioc (1 / 2 : ℝ) 2) := by
      have hbase : IntervalIntegrable (fun x : ℝ => |Real.log x|) volume (1 / 2 - 1) (2 - 1) :=
        (intervalIntegral.intervalIntegrable_log' (a := 1 / 2 - 1) (b := 2 - 1)).abs
      have hshift : IntervalIntegrable (fun x : ℝ => |Real.log (x - 1)|) volume (1 / 2) 2 := by
        simpa [sub_eq_add_neg] using hbase.comp_sub_right 1
      have hshift' : IntervalIntegrable (fun x : ℝ => |Real.log (|x - 1|)|) volume (1 / 2) 2 := by
        simpa only [Real.log_abs] using hshift
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hshift'
    have hdom : IntegrableOn (fun t : ℝ => M * (Real.log 3 + |Real.log (|t - 1|)|)) (Ioc (1 / 2 : ℝ) 2) :=
      ((integrableOn_const (by simp : volume (Ioc (1 / 2 : ℝ) 2) ≠ ∞)).add hlog_int).const_mul M
    refine hdom.mono' hmeas_fn.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hae : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hae] with t hne ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hrp_le : t ^ (1 - γ) ≤ M := by
      rcases le_total 0 (1 - γ) with h | h
      · exact le_trans (Real.rpow_le_rpow ht0.le ht.2 h) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1.le h) (le_max_left _ _)
    have hlog_nn : 0 ≤ Real.log |(1 + t) / (1 - t)| := by
      apply Real.log_nonneg
      rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), abs_of_pos (by linarith : 0 < 1 + t)]
      rcases le_total 1 t with h | h
      · rw [abs_of_nonpos (by linarith : 1 - t ≤ 0)]; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t)]; linarith
    have hlog_le : Real.log |(1 + t) / (1 - t)| ≤ Real.log 3 + |Real.log (|t - 1|)| := by
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by linarith)) (abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm)),
        abs_of_pos (by linarith : 0 < 1 + t), abs_sub_comm 1 t]
      have h13 : Real.log (1 + t) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith [ht.2])
      linarith [neg_abs_le (Real.log |t - 1|)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hlog_nn)]
    exact mul_le_mul hrp_le hlog_le hlog_nn hM_nn
  · -- Piece 3: t ∈ (2, ∞), log |(1+t)/(1-t)| = log (1 + 2/(t-1)) <= 2/(t-1) <= 4 / t
    have hdom : IntegrableOn (fun t : ℝ => 4 * t ^ (-γ)) (Ioi (2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -γ < -1) (by norm_num : (0 : ℝ) < 2)).const_mul 4
    refine hdom.mono' hmeas_fn.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := by linarith [ht.out]
    have hrat_eq : |(1 + t) / (1 - t)| = 1 + 2 / (t - 1) := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + t), abs_of_neg (by linarith [ht.out] : 1 - t < 0)]
      field_simp [(show 1 - t ≠ 0 by linarith [ht.out]), (show t - 1 ≠ 0 by linarith [ht.out])]; ring
    have hfrac_nn : 0 ≤ 2 / (t - 1) := div_nonneg (by norm_num) (by linarith [ht.out])
    have hlog_nn : 0 ≤ Real.log |(1 + t) / (1 - t)| := by
      rw [hrat_eq]; apply Real.log_nonneg; linarith
    have hlog_le : Real.log |(1 + t) / (1 - t)| ≤ 4 / t := by
      rw [hrat_eq]
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 / (t - 1))
      have h2 : 2 / (t - 1) ≤ 4 / t := by
        rw [div_le_div_iff₀ (by linarith [ht.out] : 0 < t - 1) ht0]; linarith [ht.out]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hlog_nn)]
    have hrp : t ^ (1 - γ) * (4 / t) = 4 * t ^ (-γ) := by
      calc t ^ (1 - γ) * (4 / t) = 4 * (t ^ (1 - γ) * t ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = 4 * t ^ ((1 - γ) + (-1)) := by rw [← Real.rpow_add ht0]
        _ = 4 * t ^ (-γ) := by congr 2; ring
    calc t ^ (1 - γ) * Real.log |(1 + t) / (1 - t)|
        ≤ t ^ (1 - γ) * (4 / t) := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg ht0.le _)
      _ = 4 * t ^ (-γ) := hrp

/-- Scale-invariant bound on the 3D Riesz potential of a radial power-law function:
    if f s <= C * s^(-γ) on (0, ∞) with γ ∈ (1, 3), then potential ≤ A * ‖x‖^(1 - γ). -/
lemma lintegral_K_rpow_le {γ : ℝ} (h1 : 1 < γ) (h3 : γ < 3) {x : X3} (hx : x ≠ 0) :
    ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (‖y‖ ^ (-γ)) =
      ENNReal.ofReal (‖x‖ ^ (1 - γ) / Real.pi *
        ∫ t in Ioi (0 : ℝ), t ^ (1 - γ) * Real.log (|(1 + t) / (1 - t)|)) := by
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  rw [lintegral_K_radial_3d hx (g := fun s => ENNReal.ofReal (s ^ (-γ))) (by fun_prop)]
  have himg : (fun t : ℝ => r * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hr ht
    · intro hs; exact ⟨s / r, div_pos hs hr, mul_div_cancel₀ s hr.ne'⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => r * t) r (Ioi 0) t := fun t _ =>
    (show HasDerivAt (fun t : ℝ => r * t) r t by simpa using (hasDerivAt_id t).const_mul r).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => r * t) (Ioi 0) := fun a _ b _ hab => mul_left_cancel₀ hr.ne' hab
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hker_nn : ∀ t ∈ Ioi (0 : ℝ), t ≠ 1 → 0 ≤ Real.log |(1 + t) / (1 - t)| := by
    intro t ht hne
    apply Real.log_nonneg
    rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), abs_of_pos (by linarith [ht.out] : 0 < 1 + t)]
    rcases le_total 1 t with h | h
    · rw [abs_of_nonpos (by linarith : 1 - t ≤ 0)]; linarith [ht.out]
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t)]; linarith [ht.out]
  have hcongr : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal |r| *
        (ENNReal.ofReal (r * t / (Real.pi * r) * Real.log |(r + r * t) / (r - r * t)|) *
          ENNReal.ofReal ((r * t) ^ (-γ))) =
      ENNReal.ofReal (r ^ (1 - γ) / Real.pi) *
        ENNReal.ofReal (t ^ (1 - γ) * Real.log |(1 + t) / (1 - t)|) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    have hae : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hae] with t hne ht
    have ht0 : 0 < t := ht
    have hrat : (r + r * t) / (r - r * t) = (1 + t) / (1 - t) := by
      have h1 : r + r * t = r * (1 + t) := by ring
      have h2 : r - r * t = r * (1 - t) := by ring
      rw [h1, h2, mul_div_mul_left _ _ hr.ne']
    rw [hrat, abs_of_pos hr,
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (mul_nonneg hr.le ht0.le) (by positivity)) (hker_nn t ht hne)),
      ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hr.le ht0.le]
    have hr1 : r * r ^ (-γ) = r ^ (1 - γ) := by
      calc r * r ^ (-γ) = r ^ (1 : ℝ) * r ^ (-γ) := by rw [Real.rpow_one]
        _ = r ^ (1 - γ) := by rw [← Real.rpow_add hr]; rfl
    have ht1 : t * t ^ (-γ) = t ^ (1 - γ) := by
      calc t * t ^ (-γ) = t ^ (1 : ℝ) * t ^ (-γ) := by rw [Real.rpow_one]
        _ = t ^ (1 - γ) := by rw [← Real.rpow_add ht0]; rfl
    have hsimp : r * (r * t / (Real.pi * r) * Real.log |(1 + t) / (1 - t)| * (r ^ (-γ) * t ^ (-γ))) =
        (r * r ^ (-γ)) / Real.pi * ((t * t ^ (-γ)) * Real.log |(1 + t) / (1 - t)|) := by
      field_simp [hr.ne', Real.pi_pos.ne']
    rw [hsimp, hr1, ht1]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop)]
  have hint := integrableOn_log_ratio_rpow h1 h3
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← ENNReal.ofReal_mul (by positivity)]
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    have hae : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hae] with t hne ht
    exact mul_nonneg (Real.rpow_nonneg ht.out.le _) (hker_nn t ht hne)

/-- Volume of an open annulus {x : X3 | a < ‖x‖ ∧ ‖x‖ < b} is strictly positive for 0 < a < b. -/
lemma volume_annulus_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < volume {x : X3 | a < ‖x‖ ∧ ‖x‖ < b} := by
  have hopen : IsOpen {x : X3 | a < ‖x‖ ∧ ‖x‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hne : ({x : X3 | a < ‖x‖ ∧ ‖x‖ < b}).Nonempty := by
    refine ⟨((a + b) / 2) • e2, ?_⟩
    simp only [mem_setOf_eq, norm_smul, Real.norm_eq_abs, norm_e2, mul_one,
      abs_of_pos (by linarith : 0 < (a + b) / 2)]
    exact ⟨by linarith, by linarith⟩
  exact hopen.measure_pos volume hne

/-- Elementary algebraic consequences of y + y^3 = P * y^(1/2) for y >= 0, P >= 0. -/
lemma el_pointwise_bounds {y P : ℝ} (hy : 0 ≤ y) (hP : 0 ≤ P)
    (hel : y + y ^ ((4 : ℝ) - 1) = P * y ^ ((3 / 2 : ℝ) - 1)) :
    y ≤ P ^ (2 / 5 : ℝ) ∧ y ≤ P ^ 2 := by
  by_cases hy0 : y = 0
  · subst hy0; exact ⟨Real.rpow_nonneg hP _, sq_nonneg P⟩
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have h41 : (4 : ℝ) - 1 = 3 := by norm_num
    have h32 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [h41, h32] at hel
    have hy12_pos : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy_pos _
    have hy_div : y ^ (1 / 2 : ℝ) + y ^ (5 / 2 : ℝ) = P := by
      have hmul : (y ^ (1 / 2 : ℝ) + y ^ (5 / 2 : ℝ)) * y ^ (1 / 2 : ℝ) = P * y ^ (1 / 2 : ℝ) := by
        rw [add_mul, ← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]
        have ha : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        have hb : (5 / 2 : ℝ) + 1 / 2 = 3 := by norm_num
        rw [ha, hb, Real.rpow_one]; exact hel
      exact mul_right_cancel₀ hy12_pos.ne' hmul
    have hle1 : y ^ (1 / 2 : ℝ) ≤ P := by linarith [Real.rpow_nonneg hy (5 / 2 : ℝ)]
    have hle2 : y ^ (5 / 2 : ℝ) ≤ P := by linarith [Real.rpow_nonneg hy (1 / 2 : ℝ)]
    constructor
    · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hy _) hle2 (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [← Real.rpow_mul hy] at hpow
      simpa [show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num] using hpow
    · have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hy _) hle1 2
      rw [← Real.rpow_natCast (y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hy] at hsq
      simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hsq

/-- Integral of KFun over Metric.ball 0 R equals (2 / π) * R. -/
lemma lintegral_KFun_ball {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball (0 : X3) R, ENNReal.ofReal (KFun z) = ENNReal.ofReal (2 / Real.pi * R) := by
  rw [← lintegral_indicator measurableSet_ball]
  let g : ℝ → ℝ≥0∞ := fun s => if s < R then 1 else 0
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  have hrew : ∀ z : X3, (Metric.ball (0 : X3) R).indicator (fun z => ENNReal.ofReal (KFun z)) z =
      ENNReal.ofReal (KFun (0 - z)) * g ‖z‖ := by
    intro z
    rw [zero_sub, KFun_symm]
    by_cases h : ‖z‖ < R <;> simp [Set.indicator, Metric.mem_ball, dist_zero_right, g, h]
  simp_rw [hrew]
  rw [lintegral_K_radial_zero hg]
  have h1 : ∫⁻ s in Ioi (0 : ℝ), g s = ENNReal.ofReal R := by
    have hrew2 : ∀ s ∈ Ioi (0 : ℝ), g s = (Ioo (0 : ℝ) R).indicator (fun _ => (1 : ℝ≥0∞)) s := by
      intro s hs
      by_cases hlt : s < R <;> simp [g, Set.indicator, mem_Ioo, hs.out, hlt]
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew2, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun s (hs : s ∈ Ioo (0 : ℝ) R) => hs.1),
      setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]
  rw [h1, ← ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 400000 in
/-- Part 1 of regularity: L^1 integrability of |u|^(3/2), radial representative fRad,
    uniform L^∞ bound, and O(s^(-15/4)) tail decay. -/
lemma ground_L1_and_bdd (u : X3 → ℝ)
    (hu2 : MemLp u 2 volume) (hu4 : MemLp u (ENNReal.ofReal 4) volume)
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hu_el : ∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1))
    (hdec : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x‖) :
    ∃ (fRad : ℝ → ℝ) (M1 B2 : ℝ),
      Measurable fRad ∧
      (∀ s : ℝ, 0 ≤ fRad s) ∧
      (∀ᵐ y : X3 ∂volume, |u y| ^ (3 / 2 : ℝ) = fRad ‖y‖) ∧
      Integrable (fun y : X3 => fRad ‖y‖) ∧
      Integrable (fun y : X3 => |u y| ^ (3 / 2 : ℝ)) ∧
      0 ≤ M1 ∧ (∀ s : ℝ, fRad s ≤ M1) ∧
      0 ≤ B2 ∧ (∀ s : ℝ, 0 < s → fRad s ≤ B2 * s ^ (-(15 / 4 : ℝ))) := by
  obtain ⟨g, hg_anti, hu_eq⟩ := hdec
  -- Step 1: g r >= 0 for all r > 0
  have hg_nn : ∀ r : ℝ, 0 < r → 0 ≤ g r := by
    intro r hr
    by_contra hneg
    push Not at hneg
    have hpos_vol := volume_annulus_pos hr (by linarith : r < r + 1)
    have hzero : volume {x : X3 | r < ‖x‖ ∧ ‖x‖ < r + 1} = 0 := by
      have hae : ∀ᵐ (x : X3) ∂volume, ¬ (r < ‖x‖ ∧ ‖x‖ < r + 1) := by
        filter_upwards [hu_eq, hu_nn] with x hux hxnn hmem
        have hle : g ‖x‖ ≤ g r := hg_anti (Set.mem_Ici.mpr hr.le) (Set.mem_Ici.mpr (norm_nonneg x)) hmem.1.le
        linarith
      exact measure_mono_null (fun x hx => by simpa using hx) (ae_iff.mp hae)
    rw [hzero] at hpos_vol
    exact lt_irrefl _ hpos_vol
  -- Measurable radial representative f_rad(s) = (g s)^(3/2) for s > 0
  let g0 : ℝ → ℝ := fun r => g (max r 0)
  have hg0_anti : Antitone g0 := fun a b hab =>
    hg_anti (Set.mem_Ici.mpr (le_max_right a 0)) (Set.mem_Ici.mpr (le_max_right b 0)) (max_le_max_right 0 hab)
  have hg0_meas : Measurable g0 := hg0_anti.measurable
  have hg0_eq : ∀ r : ℝ, 0 ≤ r → g0 r = g r := fun r hr => by dsimp only [g0]; rw [max_eq_left hr]
  let fRad : ℝ → ℝ := fun s => if 0 < s then (g0 s) ^ (3 / 2 : ℝ) else 0
  have hfRad_meas : Measurable fRad :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have hfRad_nn : ∀ s : ℝ, 0 ≤ fRad s := by
    intro s; dsimp only [fRad]
    split_ifs with hs
    · rw [hg0_eq s hs.le]; exact Real.rpow_nonneg (hg_nn s hs) _
    · exact le_rfl
  have hfRad_ae : ∀ᵐ y : X3 ∂volume, |u y| ^ (3 / 2 : ℝ) = fRad ‖y‖ := by
    have hne0 : ∀ᵐ y : X3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hu_eq, hu_nn, hne0] with y hux hy_nn hy0
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    dsimp only [fRad]
    rw [if_pos hr, hg0_eq ‖y‖ hr.le, abs_of_nonneg hy_nn, hux]
  -- Step 2: Ball-volume L^2 and L^4 bounds on g(r) for all r > 0
  have hg_ball_bound : ∀ {p : ℝ}, 0 < p → MemLp u (ENNReal.ofReal p) volume →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → g r ≤ C * r ^ (-(3 / p) : ℝ) := by
    intro p hp hup
    have hlt : ∫⁻ x : X3, ‖u x‖ₑ ^ p < ∞ := by
      have hsn := hup.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith)
        ENNReal.ofReal_ne_top hup.aestronglyMeasurable] at hsn
      rw [ENNReal.toReal_ofReal hp.le] at hsn
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hsn
      exact lt_irrefl _ hsn
    set Ip : ℝ := (∫⁻ x : X3, ‖u x‖ₑ ^ p).toReal
    have hIp_nn : 0 ≤ Ip := ENNReal.toReal_nonneg
    refine ⟨(Ip / (4 / 3 * Real.pi)) ^ (1 / p), Real.rpow_nonneg (div_nonneg hIp_nn (by positivity)) _, fun r hr => ?_⟩
    have hball_le : ENNReal.ofReal (4 / 3 * Real.pi * r ^ 3) * ENNReal.ofReal ((g r) ^ p) ≤
        ∫⁻ x : X3, ‖u x‖ₑ ^ p := by
      have hvol : volume (Metric.ball (0 : X3) r) = ENNReal.ofReal (4 / 3 * Real.pi * r ^ 3) := by
        rw [EuclideanSpace.volume_ball_fin_three (0 : X3) r]
        rw [show (4 / 3 : ℝ) * Real.pi * r ^ 3 = r ^ 3 * (Real.pi * 4 / 3) by ring,
          ENNReal.ofReal_mul (pow_nonneg hr.le 3), ENNReal.ofReal_pow hr.le]
      rw [← hvol, mul_comm, ← setLIntegral_const]
      calc
        ∫⁻ _ in Metric.ball (0 : X3) r, ENNReal.ofReal ((g r) ^ p)
          ≤ ∫⁻ x in Metric.ball (0 : X3) r, ‖u x‖ₑ ^ p := by
            refine setLIntegral_mono_ae' measurableSet_ball ?_
            filter_upwards [hu_eq, hu_nn] with x hux hxnn hxball
            rw [Metric.mem_ball, dist_zero_right] at hxball
            have hgr_le : g r ≤ u x := by
              rw [hux]; exact hg_anti (Set.mem_Ici.mpr (norm_nonneg x)) (Set.mem_Ici.mpr hr.le) hxball.le
            rw [Real.eNorm_eq_ofReal hxnn, ENNReal.ofReal_rpow_of_nonneg hxnn hp.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hg_nn r hr) hgr_le hp.le)
        _ ≤ ∫⁻ x : X3, ‖u x‖ₑ ^ p := setLIntegral_le_lintegral _ _
    have hreal : (4 / 3 * Real.pi * r ^ 3) * (g r) ^ p ≤ Ip := by
      have hto := ENNReal.toReal_mono hlt.ne hball_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (hg_nn r hr) _)] at hto
      exact hto
    have hgp : (g r) ^ p ≤ (Ip / (4 / 3 * Real.pi)) * r ^ (-3 : ℝ) := by
      have h1 : (g r) ^ p ≤ Ip / (4 / 3 * Real.pi * r ^ 3) :=
        (le_div_iff₀ (by positivity : 0 < 4 / 3 * Real.pi * r ^ 3)).mpr (by linarith)
      have h2 : Ip / (4 / 3 * Real.pi * r ^ 3) = (Ip / (4 / 3 * Real.pi)) * r ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hr.le]
        norm_cast; field_simp [Real.pi_pos.ne', hr.ne']
      linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hg_nn r hr) _) hgp (one_div_pos.mpr hp).le
    rw [← Real.rpow_mul (hg_nn r hr), mul_one_div_cancel hp.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg hIp_nn (by positivity)) (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le] at hpow
    have hexp : (-3 : ℝ) * (1 / p) = -(3 / p) := by ring
    rwa [hexp] at hpow
  obtain ⟨C2, hC2_nn, hC2⟩ := hg_ball_bound (p := 2) (by norm_num) (by simpa using hu2)
  obtain ⟨C4, hC4_nn, hC4⟩ := hg_ball_bound (p := 4) (by norm_num) hu4
  -- Step 3: Scale-invariant bounds on potentialFun u x using γ₁ = 9/8 and γ₂ = 9/4
  have hpot_rpow : ∀ {γ C : ℝ}, 1 < γ → γ < 3 → 0 ≤ C →
      (∀ s : ℝ, 0 < s → fRad s ≤ C * s ^ (-γ)) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ x : X3, x ≠ 0 → potentialFun u x ≤ A * ‖x‖ ^ (1 - γ) := by
    intro γ C h1 h3 hC hbd
    set Jγ := ∫ t in Ioi (0 : ℝ), t ^ (1 - γ) * Real.log (|(1 + t) / (1 - t)|)
    have hJγ_nn : 0 ≤ Jγ := by
      refine setIntegral_nonneg_of_ae_restrict ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      have hae : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [hae] with t hne ht
      have hlog : 0 ≤ Real.log |(1 + t) / (1 - t)| := by
        apply Real.log_nonneg
        rw [abs_div, one_le_div (abs_pos.mpr (sub_ne_zero.mpr hne.symm)), abs_of_pos (by linarith [ht.out] : 0 < 1 + t)]
        rcases le_total 1 t with h | h
        · rw [abs_of_nonpos (by linarith : 1 - t ≤ 0)]; linarith [ht.out]
        · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t)]; linarith [ht.out]
      exact mul_nonneg (Real.rpow_nonneg ht.out.le _) hlog
    refine ⟨C * Jγ / Real.pi, by positivity, fun x hx => ?_⟩
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hlint_le : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * fRad ‖y‖) ≤
        ENNReal.ofReal (C * Jγ / Real.pi * ‖x‖ ^ (1 - γ)) := by
      have hm_kr : Measurable (fun y : X3 => ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (‖y‖ ^ (-γ))) :=
        ((measurable_KFun.comp (measurable_const.sub measurable_id)).ennreal_ofReal).mul (by fun_prop)
      calc
        ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * fRad ‖y‖)
          ≤ ∫⁻ y : X3, ENNReal.ofReal C * (ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (‖y‖ ^ (-γ))) := by
            refine lintegral_mono_ae ?_
            have hne0 : ∀ᵐ y : X3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
            filter_upwards [hne0] with y hy0
            rw [ENNReal.ofReal_mul (KFun_nonneg _), mul_comm (ENNReal.ofReal C), mul_assoc,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg y) _), mul_comm (‖y‖ ^ (-γ))]
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hbd ‖y‖ (norm_pos_iff.mpr hy0)))
        _ = ENNReal.ofReal C * ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y)) * ENNReal.ofReal (‖y‖ ^ (-γ)) :=
            lintegral_const_mul _ hm_kr
        _ = ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ (1 - γ) / Real.pi * Jγ) := by
            rw [lintegral_K_rpow_le h1 h3 hx]
        _ = ENNReal.ofReal (C * Jγ / Real.pi * ‖x‖ ^ (1 - γ)) := by
            rw [← ENNReal.ofReal_mul hC]; congr 1; ring
    have hpot_eq : potentialFun u x = ∫ y : X3, KFun (x - y) * fRad ‖y‖ := by
      dsimp only [potentialFun]
      refine integral_congr_ae ?_
      filter_upwards [hfRad_ae] with y hy
      rw [hy]
    have hmeas_Kf : Measurable (fun y : X3 => KFun (x - y) * fRad ‖y‖) :=
      (measurable_KFun.comp (measurable_const.sub measurable_id)).mul (hfRad_meas.comp continuous_norm.measurable)
    rw [hpot_eq, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖)))
      hmeas_Kf.aestronglyMeasurable]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  have hf_98 : ∀ s : ℝ, 0 < s → fRad s ≤ C4 ^ (3 / 2 : ℝ) * s ^ (-(9 / 8 : ℝ)) := by
    intro s hs
    dsimp only [fRad]; rw [if_pos hs, hg0_eq s hs.le]
    have h := Real.rpow_le_rpow (hg_nn s hs) (hC4 s hs) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow hC4_nn (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le] at h
    convert h using 2; norm_num
  have hf_94 : ∀ s : ℝ, 0 < s → fRad s ≤ C2 ^ (3 / 2 : ℝ) * s ^ (-(9 / 4 : ℝ)) := by
    intro s hs
    dsimp only [fRad]; rw [if_pos hs, hg0_eq s hs.le]
    have h := Real.rpow_le_rpow (hg_nn s hs) (hC2 s hs) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow hC2_nn (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le] at h
    convert h using 2; norm_num
  obtain ⟨A1, hA1_nn, hA1⟩ := hpot_rpow (γ := 9 / 8) (by norm_num) (by norm_num) (Real.rpow_nonneg hC4_nn _) hf_98
  obtain ⟨A2, hA2_nn, hA2⟩ := hpot_rpow (γ := 9 / 4) (by norm_num) (by norm_num) (Real.rpow_nonneg hC2_nn _) hf_94
  -- Step 4: One-step bootstrap via Euler-Lagrange + annulus (r/2, r) antitone trick
  have hg_boot : ∀ r : ℝ, 0 < r →
      g r ≤ (A1 * (r / 2) ^ (1 - (9 / 8 : ℝ))) ^ (2 / 5 : ℝ) ∧
      g r ≤ (A2 * (r / 2) ^ (1 - (9 / 4 : ℝ))) ^ 2 := by
    intro r hr
    have hpos_vol := volume_annulus_pos (half_pos hr) (half_lt_self hr)
    have hex : ∃ x : X3, (r / 2 < ‖x‖ ∧ ‖x‖ < r) ∧ u x = g ‖x‖ ∧ 0 ≤ u x ∧
        u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1) := by
      by_contra hnot
      push Not at hnot
      have hae : ∀ᵐ (x : X3) ∂volume, ¬ (r / 2 < ‖x‖ ∧ ‖x‖ < r) := by
        filter_upwards [hu_eq, hu_nn, hu_el] with x h1 h2 h3 hmem
        exact hnot x hmem h1 h2 h3
      have hzero : volume {x : X3 | r / 2 < ‖x‖ ∧ ‖x‖ < r} = 0 :=
        measure_mono_null (fun x hx => by simpa using hx) (ae_iff.mp hae)
      rw [hzero] at hpos_vol
      exact lt_irrefl _ hpos_vol
    obtain ⟨x, ⟨hx1, hx2⟩, hux, hxnn, hxel⟩ := hex
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [half_pos hr])
    have hP_nn : 0 ≤ potentialFun u x :=
      integral_nonneg (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    have hbd := el_pointwise_bounds hxnn hP_nn hxel
    have hgr_le : g r ≤ u x := by
      rw [hux]; exact hg_anti (Set.mem_Ici.mpr (norm_nonneg x)) (Set.mem_Ici.mpr hr.le) hx2.le
    have hP1 : potentialFun u x ≤ A1 * (r / 2) ^ (1 - (9 / 8 : ℝ)) :=
      le_trans (hA1 x hx_ne) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hr) hx1.le (by norm_num)) hA1_nn)
    have hP2 : potentialFun u x ≤ A2 * (r / 2) ^ (1 - (9 / 4 : ℝ)) :=
      le_trans (hA2 x hx_ne) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hr) hx1.le (by norm_num)) hA2_nn)
    exact ⟨le_trans hgr_le (le_trans hbd.1 (Real.rpow_le_rpow hP_nn hP1 (by norm_num))),
      le_trans hgr_le (le_trans hbd.2 (pow_le_pow_left₀ hP_nn hP2 2))⟩
  -- Extract clean power-law bounds on fRad: fRad s <= B1 * s^(-3/40) and fRad s <= B2 * s^(-15/4)
  set B1 : ℝ := (A1 * (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ (3 / 5 : ℝ)
  set B2 : ℝ := (A2 * (1 / 2 : ℝ) ^ (-(5 / 4 : ℝ))) ^ 3
  have hB1_nn : 0 ≤ B1 := Real.rpow_nonneg (by positivity) _
  have hB2_nn : 0 ≤ B2 := pow_nonneg (by positivity) 3
  have hf_boot1 : ∀ s : ℝ, 0 < s → fRad s ≤ B1 * s ^ (-(3 / 40 : ℝ)) := by
    intro s hs
    dsimp only [fRad]; rw [if_pos hs, hg0_eq s hs.le]
    have h1 := Real.rpow_le_rpow (hg_nn s hs) (hg_boot s hs).1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hmul : (2 / 5 : ℝ) * (3 / 2) = 3 / 5 := by norm_num
    rw [hmul, show s / 2 = (1 / 2 : ℝ) * s by ring, show (1 : ℝ) - 9 / 8 = -(1 / 8 : ℝ) by norm_num,
      Real.mul_rpow (by norm_num) hs.le, ← mul_assoc,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le] at h1
    convert h1 using 2; norm_num
  have hf_boot2 : ∀ s : ℝ, 0 < s → fRad s ≤ B2 * s ^ (-(15 / 4 : ℝ)) := by
    intro s hs
    dsimp only [fRad]; rw [if_pos hs, hg0_eq s hs.le]
    have h2 := Real.rpow_le_rpow (hg_nn s hs) (hg_boot s hs).2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h2
    have hmul : ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hmul, Real.rpow_natCast, show s / 2 = (1 / 2 : ℝ) * s by ring,
      show (1 : ℝ) - 9 / 4 = -(5 / 4 : ℝ) by norm_num,
      Real.mul_rpow (by norm_num) hs.le, ← mul_assoc, mul_pow,
      ← Real.rpow_natCast (s ^ (-(5 / 4 : ℝ))) 3, ← Real.rpow_mul hs.le] at h2
    convert h2 using 2; norm_num
  -- Step 5: Prove fRad ‖·‖ ∈ L^1(X3), hence |u|^(3/2) ∈ L^1(X3)
  have hfRad_L1 : Integrable (fun y : X3 => fRad ‖y‖) := by
    refine ⟨(hfRad_meas.comp continuous_norm.measurable).aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ y : X3, ‖fRad ‖y‖‖ₑ = ∫⁻ y : X3, ENNReal.ofReal (fRad ‖y‖) :=
      lintegral_congr (fun y => Real.eNorm_eq_ofReal (hfRad_nn ‖y‖))
    rw [HasFiniteIntegral, heq, lintegral_radial_3d (h := fun s => ENNReal.ofReal (fRad s)) (by fun_prop)]
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hs; by_cases h1 : s ≤ 1; exact Or.inl ⟨hs, h1⟩; exact Or.inr (by linarith)
      · rintro (⟨hs, _⟩ | hs) <;> linarith
    have hpart1 : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (fRad s) < ∞ := by
      have hdom : IntegrableOn (fun s : ℝ => B1 * s ^ (77 / 40 : ℝ)) (Ioc (0 : ℝ) 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < 77 / 40))).const_mul B1
      refine lt_of_le_of_lt ?_ hdom.2
      refine setLIntegral_mono_ae (by fun_prop) ?_
      filter_upwards with s hs
      rw [← ENNReal.ofReal_mul (sq_nonneg s), Real.eNorm_eq_ofReal (mul_nonneg hB1_nn (Real.rpow_nonneg hs.1.le _))]
      apply ENNReal.ofReal_le_ofReal
      calc s ^ 2 * fRad s ≤ s ^ 2 * (B1 * s ^ (-(3 / 40 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hf_boot1 s hs.1) (sq_nonneg s)
        _ = B1 * (s ^ (2 : ℝ) * s ^ (-(3 / 40 : ℝ))) := by rw [Real.rpow_two]; ring
        _ = B1 * s ^ (77 / 40 : ℝ) := by rw [← Real.rpow_add hs.1]; congr 2; norm_num
    have hpart2 : ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (fRad s) < ∞ := by
      have hdom : IntegrableOn (fun s : ℝ => B2 * s ^ (-(7 / 4 : ℝ))) (Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1) zero_lt_one).const_mul B2
      refine lt_of_le_of_lt ?_ hdom.2
      refine setLIntegral_mono_ae (by fun_prop) ?_
      filter_upwards with s hs
      have hs0 : 0 < s := by linarith [hs.out]
      rw [← ENNReal.ofReal_mul (sq_nonneg s), Real.eNorm_eq_ofReal (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc s ^ 2 * fRad s ≤ s ^ 2 * (B2 * s ^ (-(15 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hf_boot2 s hs0) (sq_nonneg s)
        _ = B2 * (s ^ (2 : ℝ) * s ^ (-(15 / 4 : ℝ))) := by rw [Real.rpow_two]; ring
        _ = B2 * s ^ (-(7 / 4 : ℝ)) := by rw [← Real.rpow_add hs0]; congr 2; norm_num
    have htot : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (fRad s) < ∞ := by
      rw [hsplit]
      exact lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htot
  have hu32_int : Integrable (fun y : X3 => |u y| ^ (3 / 2 : ℝ)) :=
    hfRad_L1.congr (Filter.EventuallyEq.symm hfRad_ae)
  -- Step 6: Uniform L^∞ bound on potentialFun u (hence on fRad!)
  have hpot_bdd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ x : X3, potentialFun u x ≤ M0 := by
    have h83 : ∫⁻ z in Metric.closedBall (0 : X3) 1, ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ))) < ∞ := by
      rw [← lintegral_indicator measurableSet_closedBall]
      let h : ℝ → ℝ≥0∞ := fun s => if s ≤ 1 then ENNReal.ofReal (s ^ (-(83 / 40 : ℝ))) else 0
      have hh : Measurable h := Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) measurable_const
      have hrew : ∀ z : X3, (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) z = h ‖z‖ := by
        intro z; by_cases hz : ‖z‖ ≤ 1 <;> simp [Set.indicator, Metric.mem_closedBall, dist_zero_right, h, hz]
      simp_rw [hrew]
      rw [lintegral_radial_3d hh]
      have hsub : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * h s =
          ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(3 / 40 : ℝ))) := by
        have hsub_set : Ioc (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun s hs => hs.1
        rw [← Set.inter_eq_left.mpr hsub_set,
          ← Measure.restrict_restrict measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
        by_cases h1 : s ≤ 1
        · have hm : s ∈ Ioc (0 : ℝ) 1 := ⟨hs, h1⟩
          simp only [h, Set.indicator, if_pos h1, if_pos hm]
          rw [← ENNReal.ofReal_mul (sq_nonneg s)]
          congr 1
          calc s ^ 2 * s ^ (-(83 / 40 : ℝ)) = s ^ (2 : ℝ) * s ^ (-(83 / 40 : ℝ)) := by rw [Real.rpow_two]
            _ = s ^ (-(3 / 40 : ℝ)) := by rw [← Real.rpow_add hs]; congr 1; norm_num
        · have hm : s ∉ Ioc (0 : ℝ) 1 := fun hm => h1 hm.2
          simp only [h, Set.indicator, if_neg h1, if_neg hm, mul_zero]
      rw [hsub]
      have hi : IntegrableOn (fun s : ℝ => s ^ (-(3 / 40 : ℝ))) (Ioc (0 : ℝ) 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(3 / 40 : ℝ)))
      have hlt : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(3 / 40 : ℝ))) < ∞ := by
        refine lt_of_le_of_lt ?_ hi.2
        refine setLIntegral_mono_ae (by fun_prop) ?_
        filter_upwards with s hs
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hs.1.le _)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt
    set I83 : ℝ := (∫⁻ z in Metric.closedBall (0 : X3) 1, ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))).toReal
    set If1 : ℝ := ∫ y : X3, fRad ‖y‖
    have hM0_nn : 0 ≤ B1 / (2 * Real.pi ^ 2) * (2 * I83) + B2 * (2 / Real.pi) + If1 / (2 * Real.pi ^ 2) := by
      have : 0 ≤ I83 := ENNReal.toReal_nonneg
      have : 0 ≤ If1 := integral_nonneg (fun y => hfRad_nn ‖y‖)
      positivity
    refine ⟨B1 / (2 * Real.pi ^ 2) * (2 * I83) + B2 * (2 / Real.pi) + If1 / (2 * Real.pi ^ 2), hM0_nn, fun x => ?_⟩
    have hpot_eq : potentialFun u x = ∫ y : X3, KFun (x - y) * fRad ‖y‖ :=
      integral_congr_ae (by filter_upwards [hfRad_ae] with y hy; rw [hy])
    have hmeas_Kf : Measurable (fun y : X3 => KFun (x - y) * fRad ‖y‖) :=
      (measurable_KFun.comp (measurable_const.sub measurable_id)).mul (hfRad_meas.comp continuous_norm.measurable)
    rw [hpot_eq, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖)))
      hmeas_Kf.aestronglyMeasurable]
    have hpt : ∀ᵐ y : X3 ∂volume,
        ENNReal.ofReal (KFun (x - y) * fRad ‖y‖) ≤
          ENNReal.ofReal (B1 / (2 * Real.pi ^ 2)) *
            ((Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) y +
             (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) (x - y)) +
          ENNReal.ofReal B2 * (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) (x - y) +
          ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) * ENNReal.ofReal (fRad ‖y‖) := by
      have hne0 : ∀ᵐ y : X3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
      have hnex : ∀ᵐ y : X3 ∂volume, y ≠ x := by rw [ae_iff]; simp
      filter_upwards [hne0, hnex] with y hy0 hyx
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
      by_cases hy1 : ‖y‖ ≤ 1
      · refine le_trans ?_ (le_self_add.trans le_self_add)
        rw [KFun_eq hxy]
        have h1 : 1 / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) * fRad ‖y‖ ≤
            B1 / (2 * Real.pi ^ 2) * (‖x - y‖ ^ (-2 : ℝ) * ‖y‖ ^ (-(3 / 40 : ℝ))) := by
          have hb := hf_boot1 ‖y‖ (norm_pos_iff.mpr hy0)
          have hpow : (‖x - y‖ ^ 2)⁻¹ = ‖x - y‖ ^ (-2 : ℝ) := by
            rw [Real.rpow_neg (norm_nonneg _)]; norm_cast
          calc 1 / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) * fRad ‖y‖
              ≤ 1 / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) * (B1 * ‖y‖ ^ (-(3 / 40 : ℝ))) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = B1 / (2 * Real.pi ^ 2) * ((‖x - y‖ ^ 2)⁻¹ * ‖y‖ ^ (-(3 / 40 : ℝ))) := by ring
            _ = B1 / (2 * Real.pi ^ 2) * (‖x - y‖ ^ (-2 : ℝ) * ‖y‖ ^ (-(3 / 40 : ℝ))) := by rw [hpow]
        have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        rcases le_total ‖y‖ ‖x - y‖ with hcmp | hcmp
        · have h2 : ‖x - y‖ ^ (-2 : ℝ) * ‖y‖ ^ (-(3 / 40 : ℝ)) ≤ ‖y‖ ^ (-(83 / 40 : ℝ)) := by
            have ha := Real.rpow_le_rpow_of_nonpos hy_pos hcmp (by norm_num : (-2 : ℝ) ≤ 0)
            calc ‖x - y‖ ^ (-2 : ℝ) * ‖y‖ ^ (-(3 / 40 : ℝ))
                ≤ ‖y‖ ^ (-2 : ℝ) * ‖y‖ ^ (-(3 / 40 : ℝ)) :=
                  mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hy_pos.le _)
              _ = ‖y‖ ^ (-(83 / 40 : ℝ)) := by rw [← Real.rpow_add hy_pos]; congr 1; norm_num
          have hmem : y ∈ Metric.closedBall (0 : X3) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy1
          calc ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) * fRad ‖y‖)
              ≤ ENNReal.ofReal (B1 / (2 * Real.pi ^ 2) * ‖y‖ ^ (-(83 / 40 : ℝ))) :=
                ENNReal.ofReal_le_ofReal (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
            _ = ENNReal.ofReal (B1 / (2 * Real.pi ^ 2)) * ENNReal.ofReal (‖y‖ ^ (-(83 / 40 : ℝ))) :=
                ENNReal.ofReal_mul (by positivity)
            _ ≤ _ := mul_le_mul' le_rfl (by rw [Set.indicator_of_mem hmem]; exact le_self_add)
        · have h2 : ‖x - y‖ ^ (-2 : ℝ) * ‖y‖ ^ (-(3 / 40 : ℝ)) ≤ ‖x - y‖ ^ (-(83 / 40 : ℝ)) := by
            have ha := Real.rpow_le_rpow_of_nonpos hxy_pos hcmp (by norm_num : -(3 / 40 : ℝ) ≤ 0)
            calc ‖x - y‖ ^ (-2 : ℝ) * ‖y‖ ^ (-(3 / 40 : ℝ))
                ≤ ‖x - y‖ ^ (-2 : ℝ) * ‖x - y‖ ^ (-(3 / 40 : ℝ)) :=
                  mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hxy_pos.le _)
              _ = ‖x - y‖ ^ (-(83 / 40 : ℝ)) := by rw [← Real.rpow_add hxy_pos]; congr 1; norm_num
          have hmem : x - y ∈ Metric.closedBall (0 : X3) 1 := by
            simp only [Metric.mem_closedBall, dist_zero_right]; linarith
          calc ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) * fRad ‖y‖)
              ≤ ENNReal.ofReal (B1 / (2 * Real.pi ^ 2) * ‖x - y‖ ^ (-(83 / 40 : ℝ))) :=
                ENNReal.ofReal_le_ofReal (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
            _ = ENNReal.ofReal (B1 / (2 * Real.pi ^ 2)) * ENNReal.ofReal (‖x - y‖ ^ (-(83 / 40 : ℝ))) :=
                ENNReal.ofReal_mul (by positivity)
            _ ≤ _ := mul_le_mul' le_rfl (by rw [Set.indicator_of_mem hmem]; exact le_add_self)
      · push Not at hy1
        have hf_le_B2 : fRad ‖y‖ ≤ B2 := by
          have hb := hf_boot2 ‖y‖ (by linarith)
          have h1 : ‖y‖ ^ (-(15 / 4 : ℝ)) ≤ 1 := by
            have := Real.rpow_le_rpow_of_nonpos zero_lt_one hy1.le (by norm_num : -(15 / 4 : ℝ) ≤ 0)
            simpa using this
          nlinarith
        by_cases hxy1 : ‖x - y‖ < 1
        · have hmem : x - y ∈ Metric.ball (0 : X3) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxy1
          refine le_trans ?_ (le_trans le_add_self le_self_add)
          rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul hB2_nn]
          exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hf_le_B2 (KFun_nonneg _))
        · push Not at hxy1
          refine le_trans ?_ le_add_self
          rw [← ENNReal.ofReal_mul (by positivity), KFun_eq hxy]
          apply ENNReal.ofReal_le_ofReal
          have hK_le : 1 / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) ≤ 1 / (2 * Real.pi ^ 2) := by
            have hsq : 1 ≤ ‖x - y‖ ^ 2 := by nlinarith
            have h1 : 2 * Real.pi ^ 2 ≤ 2 * Real.pi ^ 2 * ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg Real.pi]
            exact one_div_le_one_div_of_le (by positivity) h1
          exact mul_le_mul_of_nonneg_right hK_le (hfRad_nn ‖y‖)
    have hshift1 : ∫⁻ y : X3, (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) (x - y) =
        ∫⁻ z in Metric.closedBall (0 : X3) 1, ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ))) := by
      rw [lintegral_sub_left_eq_self (μ := volume)
        (fun z => (Metric.closedBall (0 : X3) 1).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(83 / 40 : ℝ)))) z) x,
        lintegral_indicator measurableSet_closedBall]
    have hshift2 : ∫⁻ y : X3, (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) (x - y) =
        ENNReal.ofReal (2 / Real.pi) := by
      rw [lintegral_sub_left_eq_self (μ := volume)
        (fun z => (Metric.ball (0 : X3) 1).indicator (fun w => ENNReal.ofReal (KFun w)) z) x,
        lintegral_indicator measurableSet_ball, lintegral_KFun_ball zero_lt_one, mul_one]
    have hI83_nn : 0 ≤ I83 := ENNReal.toReal_nonneg
    have hIf1_nn : 0 ≤ If1 := integral_nonneg (fun y => hfRad_nn ‖y‖)
    have hlint_tot : ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * fRad ‖y‖) ≤
        ENNReal.ofReal (B1 / (2 * Real.pi ^ 2) * (2 * I83) + B2 * (2 / Real.pi) + If1 / (2 * Real.pi ^ 2)) := by
      have hmeas_ind1 : Measurable (fun y : X3 =>
          (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) y) :=
        (by fun_prop : Measurable (fun z : X3 => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ))))).indicator measurableSet_closedBall
      have hmeas_ind2 : Measurable (fun y : X3 =>
          (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) (x - y)) :=
        hmeas_ind1.comp (measurable_const.sub measurable_id)
      have hmeas_ind12 : Measurable (fun y : X3 =>
          (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) y +
          (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) (x - y)) :=
        hmeas_ind1.add hmeas_ind2
      have hmeas_ind3 : Measurable (fun y : X3 =>
          (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) (x - y)) :=
        ((measurable_KFun.ennreal_ofReal).indicator measurableSet_ball).comp (measurable_const.sub measurable_id)
      have hmeas_t1 : Measurable (fun y : X3 =>
          ENNReal.ofReal (B1 / (2 * Real.pi ^ 2)) *
            ((Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) y +
             (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) (x - y))) :=
        hmeas_ind12.const_mul _
      have hmeas_t12 : Measurable (fun y : X3 =>
          ENNReal.ofReal (B1 / (2 * Real.pi ^ 2)) *
            ((Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) y +
             (Metric.closedBall (0 : X3) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ)))) (x - y)) +
          ENNReal.ofReal B2 * (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) (x - y)) :=
        hmeas_t1.add (hmeas_ind3.const_mul _)
      have hmeas_f : Measurable (fun y : X3 => ENNReal.ofReal (fRad ‖y‖)) :=
        (hfRad_meas.comp continuous_norm.measurable).ennreal_ofReal
      refine le_trans (lintegral_mono_ae hpt) ?_
      rw [lintegral_add_left hmeas_t12, lintegral_add_left hmeas_t1,
        lintegral_const_mul _ hmeas_ind12, lintegral_add_left hmeas_ind1,
        lintegral_indicator measurableSet_closedBall, hshift1,
        lintegral_const_mul _ hmeas_ind3, hshift2,
        lintegral_const_mul _ hmeas_f]
      have hI83_eq : ∫⁻ z in Metric.closedBall (0 : X3) 1, ENNReal.ofReal (‖z‖ ^ (-(83 / 40 : ℝ))) = ENNReal.ofReal I83 := by
        dsimp only [I83]; rw [ENNReal.ofReal_toReal h83.ne]
      have hIf1_eq : ∫⁻ y : X3, ENNReal.ofReal (fRad ‖y‖) = ENNReal.ofReal If1 := by
        dsimp only [If1]
        rw [ofReal_integral_eq_lintegral_ofReal hfRad_L1 (Filter.Eventually.of_forall (fun y => hfRad_nn ‖y‖))]
      rw [hI83_eq, hIf1_eq,
        ← ENNReal.ofReal_add hI83_nn hI83_nn,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB2_nn,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_tot
    rwa [ENNReal.toReal_ofReal hM0_nn] at hto
  obtain ⟨M0, hM0_nn, hM0⟩ := hpot_bdd
  -- Step 7: fRad is uniformly bounded on (0, ∞)!
  set M1 : ℝ := (M0 ^ (2 / 5 : ℝ)) ^ (3 / 2 : ℝ)
  have hM1_nn : 0 ≤ M1 := Real.rpow_nonneg (Real.rpow_nonneg hM0_nn _) _
  have hfRad_bdd : ∀ s : ℝ, fRad s ≤ M1 := by
    intro s
    by_cases hs : 0 < s
    · dsimp only [fRad]; rw [if_pos hs, hg0_eq s hs.le]
      have hpos_vol := volume_annulus_pos (half_pos hs) (half_lt_self hs)
      have hex : ∃ x : X3, (s / 2 < ‖x‖ ∧ ‖x‖ < s) ∧ u x = g ‖x‖ ∧ 0 ≤ u x ∧
          u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1) := by
        by_contra hnot; push Not at hnot
        have hae : ∀ᵐ (x : X3) ∂volume, ¬ (s / 2 < ‖x‖ ∧ ‖x‖ < s) := by
          filter_upwards [hu_eq, hu_nn, hu_el] with x h1 h2 h3 hmem
          exact hnot x hmem h1 h2 h3
        have hzero : volume {x : X3 | s / 2 < ‖x‖ ∧ ‖x‖ < s} = 0 :=
          measure_mono_null (fun x hx => by simpa using hx) (ae_iff.mp hae)
        rw [hzero] at hpos_vol
        exact lt_irrefl _ hpos_vol
      obtain ⟨x, ⟨_, hx2⟩, hux, hxnn, hxel⟩ := hex
      have hP_nn : 0 ≤ potentialFun u x :=
        integral_nonneg (fun y => mul_nonneg (KFun_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
      have hgr_le : g s ≤ M0 ^ (2 / 5 : ℝ) :=
        le_trans (by rw [hux]; exact hg_anti (Set.mem_Ici.mpr (norm_nonneg x)) (Set.mem_Ici.mpr hs.le) hx2.le)
          (le_trans (el_pointwise_bounds hxnn hP_nn hxel).1 (Real.rpow_le_rpow hP_nn (hM0 x) (by norm_num)))
      exact Real.rpow_le_rpow (hg_nn s hs) hgr_le (by norm_num)
    · dsimp only [fRad]; rw [if_neg hs]; exact hM1_nn
  exact ⟨fRad, M1, B2, hfRad_meas, hfRad_nn, hfRad_ae, hfRad_L1, hu32_int, hM1_nn, hfRad_bdd, hB2_nn, hf_boot2⟩

/-- Part 2 of regularity: given a radial nonnegative L^1 ∩ L^∞ source fRad with O(s^(-15/4)) tail,
    potentialFun u is radial, continuous, and extends continuously via stereographic projection to W : FieldT. -/
lemma potential_embed_of_radial_L1_bdd (u : X3 → ℝ) (fRad : ℝ → ℝ) (M1 B2 : ℝ)
    (hfRad_meas : Measurable fRad)
    (hfRad_nn : ∀ s : ℝ, 0 ≤ fRad s)
    (hfRad_ae : ∀ᵐ y : X3 ∂volume, |u y| ^ (3 / 2 : ℝ) = fRad ‖y‖)
    (hfRad_L1 : Integrable (fun y : X3 => fRad ‖y‖))
    (hM1_nn : 0 ≤ M1) (hfRad_bdd : ∀ s : ℝ, fRad s ≤ M1)
    (hB2_nn : 0 ≤ B2) (hf_boot2 : ∀ s : ℝ, 0 < s → fRad s ≤ B2 * s ^ (-(15 / 4 : ℝ))) :
    ∃ W : FieldT, (∀ x : X3, potentialFun u x = vfFun x * W (tpFun x)) := by
  -- Helper: Integrability of KFun (x - y) * fRad ‖y‖ for EVERY x : X3!
  have hKf_int : ∀ x : X3, Integrable (fun y : X3 => KFun (x - y) * fRad ‖y‖) := by
    intro x
    refine ⟨((measurable_KFun.comp (measurable_const.sub measurable_id)).mul
      (hfRad_meas.comp continuous_norm.measurable)).aestronglyMeasurable, ?_⟩
    have hpt : ∀ y : X3, ‖KFun (x - y) * fRad ‖y‖‖ₑ ≤
        ENNReal.ofReal M1 * (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) (x - y) +
        ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) * ENNReal.ofReal (fRad ‖y‖) := by
      intro y
      rw [Real.eNorm_eq_ofReal (mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖))]
      by_cases hxy1 : ‖x - y‖ < 1
      · refine le_trans ?_ le_self_add
        have hmem : x - y ∈ Metric.ball (0 : X3) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxy1
        rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul hM1_nn]
        exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hfRad_bdd ‖y‖) (KFun_nonneg _))
      · push Not at hxy1
        refine le_trans ?_ le_add_self
        have hxy : x - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        rw [← ENNReal.ofReal_mul (by positivity), KFun_eq hxy]
        apply ENNReal.ofReal_le_ofReal
        have hsq : 1 ≤ ‖x - y‖ ^ 2 := by nlinarith
        have hK_le : 1 / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) ≤ 1 / (2 * Real.pi ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg Real.pi])
        exact mul_le_mul_of_nonneg_right hK_le (hfRad_nn ‖y‖)
    have hshift : ∫⁻ y : X3, (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) (x - y) =
        ENNReal.ofReal (2 / Real.pi) := by
      rw [lintegral_sub_left_eq_self (fun z => (Metric.ball (0 : X3) 1).indicator (fun w => ENNReal.ofReal (KFun w)) z) x,
        lintegral_indicator measurableSet_ball, lintegral_KFun_ball zero_lt_one, mul_one]
    have hmeas1 : Measurable (fun y : X3 => (Metric.ball (0 : X3) 1).indicator (fun z => ENNReal.ofReal (KFun z)) (x - y)) :=
      ((measurable_KFun.ennreal_ofReal).indicator measurableSet_ball).comp (measurable_const.sub measurable_id)
    have hmeas_f : Measurable (fun y : X3 => ENNReal.ofReal (fRad ‖y‖)) :=
      (hfRad_meas.comp continuous_norm.measurable).ennreal_ofReal
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_add_left (hmeas1.const_mul _), lintegral_const_mul _ hmeas1, hshift,
      lintegral_const_mul _ hmeas_f]
    have hIf_lt : ∫⁻ y : X3, ENNReal.ofReal (fRad ‖y‖) < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfRad_L1 (Filter.Eventually.of_forall (fun y => hfRad_nn ‖y‖))]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIf_lt⟩
  -- Step 8: potentialFun u is radial and continuous on X3!
  have hpot_rad : ∀ x : X3, potentialFun u x = potentialFun u (‖x‖ • e2) := by
    intro x
    obtain ⟨R, hRx⟩ := exists_rot_to_e2 x
    have h1 : potentialFun u x = ∫ y : X3, KFun (x - y) * fRad ‖y‖ :=
      integral_congr_ae (by filter_upwards [hfRad_ae] with y hy; rw [hy])
    have h2 : potentialFun u (‖x‖ • e2) = ∫ y : X3, KFun (‖x‖ • e2 - y) * fRad ‖y‖ :=
      integral_congr_ae (by filter_upwards [hfRad_ae] with y hy; rw [hy])
    rw [h1, h2]
    have hcomp : (fun y : X3 => KFun (x - y) * fRad ‖y‖) =
        fun y => (fun z : X3 => KFun (‖x‖ • e2 - z) * fRad ‖z‖) (R y) := by
      ext y
      simp only [LinearIsometryEquiv.norm_map]
      congr 1
      apply KFun_of_norm_eq
      rw [← hRx, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hcomp]
    have hmp : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume := R.measurePreserving
    exact hmp.integral_comp' (fun z : X3 => KFun (‖x‖ • e2 - z) * fRad ‖z‖)
  have hpot_cont : Continuous (potentialFun u) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    -- Choose δ > 0 so that M1 * (2 / π) * (3 δ) < ε / 4
    set δ : ℝ := min 1 (ε / (8 * (M1 * (6 / Real.pi) + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hsmall : M1 * (2 / Real.pi * (3 * δ)) < ε / 4 := by
      have hδ2 : δ ≤ ε / (8 * (M1 * (6 / Real.pi) + 1)) := min_le_right _ _
      have h1 : M1 * (2 / Real.pi * (3 * δ)) = (M1 * (6 / Real.pi)) * δ := by ring
      rw [h1]
      have hden : 0 < 8 * (M1 * (6 / Real.pi) + 1) := by positivity
      calc (M1 * (6 / Real.pi)) * δ
          ≤ (M1 * (6 / Real.pi)) * (ε / (8 * (M1 * (6 / Real.pi) + 1))) :=
            mul_le_mul_of_nonneg_left hδ2 (by positivity)
        _ < (M1 * (6 / Real.pi) + 1) * (ε / (8 * (M1 * (6 / Real.pi) + 1))) := by
            have : 0 < ε / (8 * (M1 * (6 / Real.pi) + 1)) := div_pos hε hden
            nlinarith
        _ = ε / 8 := by field_simp [(show M1 * (6 / Real.pi) + 1 ≠ 0 by positivity)]
        _ < ε / 4 := by linarith
    -- Outer integral (on (Metric.ball x (2 * δ))ᶜ) is continuous at x by DCT!
    let S : Set X3 := Metric.ball x (2 * δ)
    have houter_tend : Tendsto (fun x' : X3 => ∫ y in Sᶜ, KFun (x' - y) * fRad ‖y‖) (𝓝 x)
        (𝓝 (∫ y in Sᶜ, KFun (x - y) * fRad ‖y‖)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => (1 / (2 * Real.pi ^ 2 * δ ^ 2)) * fRad ‖y‖) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall (fun x' => (hKf_int x').1.restrict)
      · filter_upwards [Metric.ball_mem_nhds x hδ_pos] with x' hx'
        rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards with y hy
        rw [Metric.mem_ball] at hx'
        simp only [S, mem_compl_iff, Metric.mem_ball, not_lt] at hy
        have hge : δ ≤ ‖x' - y‖ := by
          have htri := dist_triangle y x' x
          simp only [dist_eq_norm] at htri hx' hy
          rw [norm_sub_rev y x'] at htri
          linarith
        have hne : x' - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖)), KFun_eq hne]
        refine mul_le_mul_of_nonneg_right ?_ (hfRad_nn ‖y‖)
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hge 2) (by positivity))
      · exact (hfRad_L1.const_mul _).integrableOn
      · rw [ae_restrict_iff' measurableSet_ball.compl]
        filter_upwards with y hy
        simp only [mem_compl_iff, Metric.mem_ball, not_lt] at hy
        have hne : x - y ≠ 0 := by
          intro h0; rw [sub_eq_zero] at h0; subst h0; simp at hy; linarith
        have hK_cont : ContinuousAt (fun z : X3 => KFun (z - y)) x := by
          have hev : (fun z : X3 => KFun (z - y)) =ᶠ[𝓝 x]
              fun z => 1 / (2 * Real.pi ^ 2 * ‖z - y‖ ^ 2) := by
            filter_upwards [Metric.ball_mem_nhds x hδ_pos] with z hz
            have hzne : z - y ≠ 0 := by
              rw [Metric.mem_ball, dist_eq_norm] at hz
              rw [dist_eq_norm] at hy
              have htri := norm_sub_le_norm_sub_add_norm_sub y z x
              rw [norm_sub_rev y z] at htri
              exact norm_ne_zero_iff.mp (by linarith)
            exact KFun_eq hzne
          refine ContinuousAt.congr ?_ hev.symm
          have hden_ne : 2 * Real.pi ^ 2 * ‖x - y‖ ^ 2 ≠ 0 :=
            (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hne))).ne'
          exact continuousAt_const.div (continuousAt_const.mul ((continuous_id.sub continuous_const).norm.pow 2).continuousAt)
            hden_ne
        exact hK_cont.tendsto.mul_const _
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp houter_tend (ε / 2) (half_pos hε)
    refine ⟨min δ η, lt_min hδ_pos hη_pos, fun x' hx' => ?_⟩
    have hx'δ : dist x' x < δ := lt_of_lt_of_le hx' (min_le_left _ _)
    have hx'η : dist x' x < η := lt_of_lt_of_le hx' (min_le_right _ _)
    have houter_diff : |(∫ y in Sᶜ, KFun (x' - y) * fRad ‖y‖) - ∫ y in Sᶜ, KFun (x - y) * fRad ‖y‖| < ε / 2 := by
      simpa [Real.dist_eq] using hη hx'η
    have hinner_bd : ∀ z : X3, dist z x < δ →
        ∫ y in S, KFun (z - y) * fRad ‖y‖ ≤ M1 * (2 / Real.pi * (3 * δ)) := by
      intro z hz
      have hsub : S ⊆ Metric.ball z (3 * δ) := by
        intro y hy
        simp only [S, Metric.mem_ball] at hy ⊢
        calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
          _ = dist y x + dist z x := by rw [dist_comm x z]
          _ < 2 * δ + δ := add_lt_add hy hz
          _ = 3 * δ := by ring
      have hle1 : ∫ y in S, KFun (z - y) * fRad ‖y‖ ≤ ∫ y in Metric.ball z (3 * δ), KFun (z - y) * fRad ‖y‖ :=
        setIntegral_mono_set (hKf_int z).integrableOn
          (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖)))
          (ae_le_set.mpr (by rw [Set.diff_eq_empty.mpr hsub, measure_empty]))
      have hle2 : ∫ y in Metric.ball z (3 * δ), KFun (z - y) * fRad ‖y‖ ≤
          M1 * (2 / Real.pi * (3 * δ)) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall (fun y => mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖)))
          (hKf_int z).1.restrict]
        have hlint_le : ∫⁻ y in Metric.ball z (3 * δ), ENNReal.ofReal (KFun (z - y) * fRad ‖y‖) ≤
            ENNReal.ofReal (M1 * (2 / Real.pi * (3 * δ))) := by
          calc
            ∫⁻ y in Metric.ball z (3 * δ), ENNReal.ofReal (KFun (z - y) * fRad ‖y‖)
              ≤ ∫⁻ y in Metric.ball z (3 * δ), ENNReal.ofReal M1 * ENNReal.ofReal (KFun (z - y)) := by
                refine lintegral_mono (fun y => ?_)
                rw [← ENNReal.ofReal_mul hM1_nn]
                exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hfRad_bdd ‖y‖) (KFun_nonneg _))
            _ = ENNReal.ofReal M1 * ∫⁻ y in Metric.ball z (3 * δ), ENNReal.ofReal (KFun (z - y)) := by
                have hmk : Measurable (fun y : X3 => ENNReal.ofReal (KFun (z - y))) :=
                  (measurable_KFun.comp (measurable_const.sub measurable_id)).ennreal_ofReal
                exact lintegral_const_mul _ hmk
            _ = ENNReal.ofReal M1 * ∫⁻ w in Metric.ball (0 : X3) (3 * δ), ENNReal.ofReal (KFun w) := by
                congr 1
                rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
                have hsh := lintegral_sub_left_eq_self (μ := volume)
                  (fun w => (Metric.ball (0 : X3) (3 * δ)).indicator (fun v => ENNReal.ofReal (KFun v)) w) z
                rw [← hsh]
                refine lintegral_congr (fun y => ?_)
                have hiff : y ∈ Metric.ball z (3 * δ) ↔ z - y ∈ Metric.ball (0 : X3) (3 * δ) := by
                  simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
                by_cases h1 : y ∈ Metric.ball z (3 * δ)
                · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
                · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]
            _ = ENNReal.ofReal (M1 * (2 / Real.pi * (3 * δ))) := by
                rw [lintegral_KFun_ball (by positivity), ← ENNReal.ofReal_mul hM1_nn]
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
        rwa [ENNReal.toReal_ofReal (by positivity)] at hto
      exact le_trans hle1 hle2
    have hsplit_eq : ∀ z : X3, potentialFun u z =
        (∫ y in S, KFun (z - y) * fRad ‖y‖) + ∫ y in Sᶜ, KFun (z - y) * fRad ‖y‖ := by
      intro z
      have h1 : potentialFun u z = ∫ y : X3, KFun (z - y) * fRad ‖y‖ :=
        integral_congr_ae (by filter_upwards [hfRad_ae] with y hy; rw [hy])
      rw [h1, integral_add_compl measurableSet_ball (hKf_int z)]
    rw [Real.dist_eq, hsplit_eq x', hsplit_eq x]
    have hi1_nn : 0 ≤ ∫ y in S, KFun (x' - y) * fRad ‖y‖ :=
      setIntegral_nonneg measurableSet_ball (fun y _ => mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖))
    have hi2_nn : 0 ≤ ∫ y in S, KFun (x - y) * fRad ‖y‖ :=
      setIntegral_nonneg measurableSet_ball (fun y _ => mul_nonneg (KFun_nonneg _) (hfRad_nn ‖y‖))
    have hi1 := hinner_bd x' hx'δ
    have hi2 := hinner_bd x (by rw [dist_self]; exact hδ_pos)
    have hsub_eq : (∫ y in S, KFun (x' - y) * fRad ‖y‖) + (∫ y in Sᶜ, KFun (x' - y) * fRad ‖y‖) -
        ((∫ y in S, KFun (x - y) * fRad ‖y‖) + ∫ y in Sᶜ, KFun (x - y) * fRad ‖y‖) =
        ((∫ y in S, KFun (x' - y) * fRad ‖y‖) - ∫ y in S, KFun (x - y) * fRad ‖y‖) +
        ((∫ y in Sᶜ, KFun (x' - y) * fRad ‖y‖) - ∫ y in Sᶜ, KFun (x - y) * fRad ‖y‖) := by ring
    rw [hsub_eq]
    have htri := abs_add_le
      ((∫ y in S, KFun (x' - y) * fRad ‖y‖) - ∫ y in S, KFun (x - y) * fRad ‖y‖)
      ((∫ y in Sᶜ, KFun (x' - y) * fRad ‖y‖) - ∫ y in Sᶜ, KFun (x - y) * fRad ‖y‖)
    have habs_in : |(∫ y in S, KFun (x' - y) * fRad ‖y‖) - ∫ y in S, KFun (x - y) * fRad ‖y‖| < ε / 2 := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  -- Step 9: Limit at infinity: (1 + r^2/100) * potentialFun u (r • e2) → (1 / (200 π^2)) * ∫ fRad ‖y‖
  set Wneg1 : ℝ := (1 / (200 * Real.pi ^ 2)) * ∫ y : X3, fRad ‖y‖
  have hlim_inf : Tendsto (fun r : ℝ => (1 + r ^ 2 / 100) * potentialFun u (r • e2)) atTop (𝓝 Wneg1) := by
    -- Split ∫_y KFun(r•e2 - y) fRad ‖y‖ into ‖y‖ <= r/2 (DCT → Wneg1) and ‖y‖ > r/2 (→ 0)
    have hpot_re : ∀ r : ℝ, (1 + r ^ 2 / 100) * potentialFun u (r • e2) =
        (∫ y : X3, (Metric.closedBall (0 : X3) (r / 2)).indicator
          (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) +
        (∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
          (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) := by
      intro r
      have h1 : potentialFun u (r • e2) = ∫ y : X3, KFun (r • e2 - y) * fRad ‖y‖ :=
        integral_congr_ae (by filter_upwards [hfRad_ae] with y hy; rw [hy])
      rw [h1, ← integral_const_mul]
      have hint_r : Integrable (fun y : X3 => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) := by
        simpa only [mul_assoc] using (hKf_int (r • e2)).const_mul (1 + r ^ 2 / 100)
      have hadd := integral_add_compl (s := Metric.closedBall (0 : X3) (r / 2)) measurableSet_closedBall hint_r
      rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall.compl] at hadd
      simpa only [mul_assoc] using hadd.symm
    have hpartA : Tendsto (fun r : ℝ => ∫ y : X3, (Metric.closedBall (0 : X3) (r / 2)).indicator
        (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) atTop (𝓝 Wneg1) := by
      have hW_eq : Wneg1 = ∫ y : X3, (1 / (200 * Real.pi ^ 2)) * fRad ‖y‖ := by
        dsimp only [Wneg1]; rw [integral_const_mul]
      rw [hW_eq]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => (1 / (25 * Real.pi ^ 2)) * fRad ‖y‖) ?_ ?_ (hfRad_L1.const_mul _) ?_
      · exact Filter.Eventually.of_forall (fun r =>
          (((hKf_int (r • e2)).const_mul (1 + r ^ 2 / 100)).1.congr (Filter.Eventually.of_forall (fun y => by ring))).indicator measurableSet_closedBall)
      · filter_upwards [eventually_ge_atTop (10 : ℝ)] with r hr
        filter_upwards with y
        by_cases hy : y ∈ Metric.closedBall (0 : X3) (r / 2)
        · rw [Set.indicator_of_mem hy]
          simp only [Metric.mem_closedBall, dist_zero_right] at hy
          have hge : r / 2 ≤ ‖r • e2 - y‖ := by
            have h1 := norm_sub_norm_le (r • e2) y
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_e2, mul_one] at h1
            linarith
          have hne : r • e2 - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (KFun_nonneg _)) (hfRad_nn ‖y‖)),
            KFun_eq hne]
          refine mul_le_mul_of_nonneg_right ?_ (hfRad_nn ‖y‖)
          have h1 : 1 + r ^ 2 / 100 ≤ r ^ 2 / 50 := by nlinarith
          have h2 : (r / 2) ^ 2 ≤ ‖r • e2 - y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hge 2
          have h3 : 1 / (2 * Real.pi ^ 2 * ‖r • e2 - y‖ ^ 2) ≤ 1 / (2 * Real.pi ^ 2 * (r / 2) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
          calc (1 + r ^ 2 / 100) * (1 / (2 * Real.pi ^ 2 * ‖r • e2 - y‖ ^ 2))
              ≤ (r ^ 2 / 50) * (1 / (2 * Real.pi ^ 2 * (r / 2) ^ 2)) :=
                mul_le_mul h1 h3 (by positivity) (by positivity)
            _ = 1 / (25 * Real.pi ^ 2) := by field_simp [Real.pi_pos.ne', (show r ≠ 0 by linarith)]; ring
        · rw [Set.indicator_of_notMem hy, norm_zero]
          exact mul_nonneg (by positivity) (hfRad_nn ‖y‖)
      · filter_upwards with y
        have hlim_ratio : Tendsto (fun r : ℝ => (1 + r ^ 2 / 100) * KFun (r • e2 - y)) atTop
            (𝓝 (1 / (200 * Real.pi ^ 2))) := by
          have hev : (fun r : ℝ => (1 + r ^ 2 / 100) * KFun (r • e2 - y)) =ᶠ[atTop]
              fun r => (1 / r ^ 2 + 1 / 100) / (2 * Real.pi ^ 2 * (1 - 2 * y 2 / r + ‖y‖ ^ 2 / r ^ 2)) := by
            filter_upwards [eventually_ge_atTop (2 * ‖y‖ + 1)] with r hr
            have hr_pos : 0 < r := by linarith [norm_nonneg y]
            have hne : r • e2 - y ≠ 0 := by
              have h1 := norm_sub_norm_le (r • e2) y
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_e2, mul_one] at h1
              exact norm_ne_zero_iff.mp (by linarith [norm_nonneg y])
            rw [KFun_eq hne]
            have hnsq : ‖r • e2 - y‖ ^ 2 = r ^ 2 * (1 - 2 * y 2 / r + ‖y‖ ^ 2 / r ^ 2) := by
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_e2, mul_one,
                inner_smul_left, inner_e2]
              simp only [conj_trivial]
              field_simp [hr_pos.ne']
            rw [hnsq]
            field_simp [hr_pos.ne', Real.pi_pos.ne']
          refine Tendsto.congr' hev.symm ?_
          have hinv1 : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
          have hinv2 : Tendsto (fun r : ℝ => (1 : ℝ) / r ^ 2) atTop (𝓝 0) := by
            simpa only [one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using hinv1.pow 2
          have hnum : Tendsto (fun r : ℝ => (1 : ℝ) / r ^ 2 + 1 / 100) atTop (𝓝 (0 + 1 / 100)) :=
            hinv2.add tendsto_const_nhds
          have hd1 : Tendsto (fun r : ℝ => 2 * y 2 / r) atTop (𝓝 0) := by
            simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv1
          have hd2 : Tendsto (fun r : ℝ => ‖y‖ ^ 2 / r ^ 2) atTop (𝓝 0) := by
            simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero] using
              tendsto_const_nhds.mul (hinv1.pow 2)
          have hden : Tendsto (fun r : ℝ => 2 * Real.pi ^ 2 * (1 - 2 * y 2 / r + ‖y‖ ^ 2 / r ^ 2)) atTop
              (𝓝 (2 * Real.pi ^ 2 * (1 - 0 + 0))) :=
            tendsto_const_nhds.mul ((tendsto_const_nhds.sub hd1).add hd2)
          have hdiv := hnum.div hden (by positivity)
          convert hdiv using 2
          field_simp [Real.pi_pos.ne']
          ring
        have hev_ind : (fun r : ℝ => (Metric.closedBall (0 : X3) (r / 2)).indicator
            (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) =ᶠ[atTop]
            fun r => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖ := by
          filter_upwards [eventually_ge_atTop (2 * ‖y‖)] with r hr
          rw [Set.indicator_of_mem (by simp [Metric.mem_closedBall, dist_zero_right]; linarith)]
        exact (hlim_ratio.mul_const (fRad ‖y‖)).congr' hev_ind.symm
    have hpartB : Tendsto (fun r : ℝ => ∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
        (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) atTop (𝓝 0) := by
      -- Bound by O(r^(-3/4)) + (1/(25 π^2)) * ∫_{‖y‖ > r/2} fRad ‖y‖ → 0!
      have htail_f : Tendsto (fun r : ℝ => ∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
          (fun y => fRad ‖y‖) y) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∫ _ : X3, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_integral_filter_of_dominated_convergence (fun y => fRad ‖y‖)
          (Filter.Eventually.of_forall (fun r => hfRad_L1.1.indicator measurableSet_closedBall.compl))
          (Filter.Eventually.of_forall (fun r => Filter.Eventually.of_forall (fun y => by
            by_cases hy : y ∈ (Metric.closedBall (0 : X3) (r / 2))ᶜ
            · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hfRad_nn ‖y‖)]
            · rw [Set.indicator_of_notMem hy, norm_zero]; exact hfRad_nn ‖y‖)))
          hfRad_L1 ?_
        filter_upwards with y
        have hev : (fun r : ℝ => (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator (fun y => fRad ‖y‖) y) =ᶠ[atTop]
            fun _ => (0 : ℝ) := by
          filter_upwards [eventually_ge_atTop (2 * ‖y‖)] with r hr
          rw [Set.indicator_of_notMem (by simp [Metric.mem_closedBall, dist_zero_right]; linarith)]
        exact tendsto_const_nhds.congr' hev.symm
      have hr_pow : Tendsto (fun r : ℝ => (B2 * 2 ^ (15 / 4 : ℝ) / (50 * Real.pi)) * r ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ => r ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
        simpa only [mul_zero] using tendsto_const_nhds.mul h0
      have hdom_tend : Tendsto (fun r : ℝ =>
          (B2 * 2 ^ (15 / 4 : ℝ) / (50 * Real.pi)) * r ^ (-(3 / 4 : ℝ)) +
          (1 / (25 * Real.pi ^ 2)) * ∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
            (fun y => fRad ‖y‖) y) atTop (𝓝 0) := by
        simpa only [add_zero, mul_zero] using hr_pow.add (tendsto_const_nhds.mul htail_f)
      refine squeeze_zero' ?_ ?_ hdom_tend
      · filter_upwards with r
        refine integral_nonneg (fun y => ?_)
        dsimp only [Set.indicator]; split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (KFun_nonneg _)) (hfRad_nn ‖y‖)
        · exact le_rfl
      · filter_upwards [eventually_ge_atTop (10 : ℝ)] with r hr
        have hr_pos : 0 < r := by linarith
        have haesm_ind : AEStronglyMeasurable (fun y : X3 => (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
            (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) volume := by
          have hbase : AEStronglyMeasurable (fun y : X3 => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) volume :=
            ((hKf_int (r • e2)).const_mul (1 + r ^ 2 / 100)).1.congr
              (Filter.Eventually.of_forall (fun y => (mul_assoc _ _ _).symm))
          exact hbase.indicator measurableSet_closedBall.compl
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall (fun y => by
            dsimp only [Set.indicator]; split_ifs
            · exact mul_nonneg (mul_nonneg (by positivity) (KFun_nonneg _)) (hfRad_nn ‖y‖)
            · exact le_rfl))
          haesm_ind]
        have hpt : ∀ y : X3,
            ENNReal.ofReal ((Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
              (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) ≤
            ENNReal.ofReal ((r ^ 2 / 50) * (B2 * (r / 2) ^ (-(15 / 4 : ℝ)))) *
              (Metric.ball (0 : X3) (r / 2)).indicator (fun z => ENNReal.ofReal (KFun z)) (r • e2 - y) +
            ENNReal.ofReal (1 / (25 * Real.pi ^ 2)) *
              (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator (fun y => ENNReal.ofReal (fRad ‖y‖)) y := by
          intro y
          by_cases hy : y ∈ (Metric.closedBall (0 : X3) (r / 2))ᶜ
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
            have h1r : 1 + r ^ 2 / 100 ≤ r ^ 2 / 50 := by nlinarith
            by_cases hnear : ‖r • e2 - y‖ < r / 2
            · refine le_trans ?_ le_self_add
              have hmem : r • e2 - y ∈ Metric.ball (0 : X3) (r / 2) := by
                simpa [Metric.mem_ball, dist_zero_right] using hnear
              rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hf_le : fRad ‖y‖ ≤ B2 * (r / 2) ^ (-(15 / 4 : ℝ)) :=
                le_trans (hf_boot2 ‖y‖ (by linarith))
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hr_pos) hy.le (by norm_num)) hB2_nn)
              have hmul := mul_le_mul h1r hf_le (hfRad_nn ‖y‖) (by positivity)
              have hK := KFun_nonneg (r • e2 - y)
              nlinarith
            · push Not at hnear
              refine le_trans ?_ le_add_self
              have hne : r • e2 - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
              rw [← ENNReal.ofReal_mul (by positivity), KFun_eq hne]
              apply ENNReal.ofReal_le_ofReal
              have h2 : (r / 2) ^ 2 ≤ ‖r • e2 - y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hnear 2
              have h3 : 1 / (2 * Real.pi ^ 2 * ‖r • e2 - y‖ ^ 2) ≤ 1 / (2 * Real.pi ^ 2 * (r / 2) ^ 2) :=
                one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
              have h4 : (1 + r ^ 2 / 100) * (1 / (2 * Real.pi ^ 2 * ‖r • e2 - y‖ ^ 2)) ≤ 1 / (25 * Real.pi ^ 2) := by
                calc (1 + r ^ 2 / 100) * (1 / (2 * Real.pi ^ 2 * ‖r • e2 - y‖ ^ 2))
                    ≤ (r ^ 2 / 50) * (1 / (2 * Real.pi ^ 2 * (r / 2) ^ 2)) :=
                      mul_le_mul h1r h3 (by positivity) (by positivity)
                  _ = 1 / (25 * Real.pi ^ 2) := by field_simp [Real.pi_pos.ne', hr_pos.ne']; ring
              exact mul_le_mul_of_nonneg_right h4 (hfRad_nn ‖y‖)
          · rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero]; exact bot_le
        have hmeas1 : Measurable (fun y : X3 =>
            (Metric.ball (0 : X3) (r / 2)).indicator (fun z => ENNReal.ofReal (KFun z)) (r • e2 - y)) :=
          ((measurable_KFun.ennreal_ofReal).indicator measurableSet_ball).comp (measurable_const.sub measurable_id)
        have hmeas2 : Measurable (fun y : X3 =>
            (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator (fun y => ENNReal.ofReal (fRad ‖y‖)) y) :=
          (hfRad_meas.comp continuous_norm.measurable |>.ennreal_ofReal).indicator measurableSet_closedBall.compl
        have hsh : ∫⁻ y : X3, (Metric.ball (0 : X3) (r / 2)).indicator (fun z => ENNReal.ofReal (KFun z)) (r • e2 - y) =
            ENNReal.ofReal (2 / Real.pi * (r / 2)) := by
          rw [lintegral_sub_left_eq_self (fun z => (Metric.ball (0 : X3) (r / 2)).indicator (fun w => ENNReal.ofReal (KFun w)) z) (r • e2),
            lintegral_indicator measurableSet_ball, lintegral_KFun_ball (half_pos hr_pos)]
        have htail_nn : 0 ≤ ∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator (fun y => fRad ‖y‖) y :=
          integral_nonneg (fun y => by dsimp only [Set.indicator]; split_ifs; exact hfRad_nn ‖y‖; exact le_rfl)
        have htail_eq : ∫⁻ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator (fun y => ENNReal.ofReal (fRad ‖y‖)) y =
            ENNReal.ofReal (∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator (fun y => fRad ‖y‖) y) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hfRad_L1.indicator measurableSet_closedBall.compl)
            (Filter.Eventually.of_forall (fun y => by
              dsimp only [Set.indicator]; split_ifs; exact hfRad_nn ‖y‖; exact le_rfl))]
          refine lintegral_congr (fun y => ?_)
          dsimp only [Set.indicator]; split_ifs <;> simp
        have hlint_bd : ∫⁻ y : X3, ENNReal.ofReal ((Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
              (fun y => (1 + r ^ 2 / 100) * KFun (r • e2 - y) * fRad ‖y‖) y) ≤
            ENNReal.ofReal ((B2 * 2 ^ (15 / 4 : ℝ) / (50 * Real.pi)) * r ^ (-(3 / 4 : ℝ)) +
              (1 / (25 * Real.pi ^ 2)) * ∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator
                (fun y => fRad ‖y‖) y) := by
          refine le_trans (lintegral_mono hpt) ?_
          rw [lintegral_add_left (hmeas1.const_mul _), lintegral_const_mul _ hmeas1, hsh,
            lintegral_const_mul _ hmeas2, htail_eq,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have halg : r ^ 2 / 50 * (B2 * (r / 2) ^ (-(15 / 4 : ℝ))) * (2 / Real.pi * (r / 2)) =
              (B2 * 2 ^ (15 / 4 : ℝ) / (50 * Real.pi)) * r ^ (-(3 / 4 : ℝ)) := by
            rw [Real.div_rpow hr_pos.le (by norm_num : (0 : ℝ) ≤ 2),
              show (2 : ℝ) ^ (-(15 / 4 : ℝ)) = ((2 : ℝ) ^ (15 / 4 : ℝ))⁻¹ by rw [Real.rpow_neg (by norm_num)]]
            have hr3 : r ^ 2 * r * r ^ (-(15 / 4 : ℝ)) = r ^ (-(3 / 4 : ℝ)) := by
              calc r ^ 2 * r * r ^ (-(15 / 4 : ℝ)) = r ^ (3 : ℝ) * r ^ (-(15 / 4 : ℝ)) := by
                    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
                _ = r ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hr_pos]; congr 1; norm_num
            calc r ^ 2 / 50 * (B2 * (r ^ (-(15 / 4 : ℝ)) / ((2 : ℝ) ^ (15 / 4 : ℝ))⁻¹)) * (2 / Real.pi * (r / 2))
                = B2 * (2 : ℝ) ^ (15 / 4 : ℝ) / (50 * Real.pi) * (r ^ 2 * r * r ^ (-(15 / 4 : ℝ))) := by
                  field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
              _ = B2 * 2 ^ (15 / 4 : ℝ) / (50 * Real.pi) * r ^ (-(3 / 4 : ℝ)) := by rw [hr3]
          rw [halg]
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_bd
        have hnn_rhs : 0 ≤ (B2 * 2 ^ (15 / 4 : ℝ) / (50 * Real.pi)) * r ^ (-(3 / 4 : ℝ)) +
            (1 / (25 * Real.pi ^ 2)) * ∫ y : X3, (Metric.closedBall (0 : X3) (r / 2))ᶜ.indicator (fun y => fRad ‖y‖) y := by
          positivity
        rwa [ENNReal.toReal_ofReal hnn_rhs] at hto
    simpa only [add_zero, hpot_re] using hpartA.add hpartB
  -- Step 10: Construct ContinuousMap W : FieldT and prove potentialFun u x = vfFun x * W (tpFun x)
  let rOfT : ISet → ℝ := fun t => 10 * Real.sqrt ((1 - t.val) / (1 + t.val))
  let Wfun : ISet → ℝ := fun t =>
    if t.val = -1 then Wneg1 else (1 / vFun t) * potentialFun u (rOfT t • e2)
  have hW_cont : Continuous Wfun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases ht0 : t₀.val = -1
    · -- Continuity at t₀ = -1: as t → -1⁺, rOfT t → +∞
      have hr_tend : Tendsto rOfT (𝓝[≠] t₀) atTop := by
        have h1pt_tend : Tendsto (fun t : ISet => 1 + t.val) (𝓝[≠] t₀) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : (1 : ℝ) + t₀.val = 0 := by linarith
            rw [← this]
            exact ((continuous_const.add continuous_subtype_val).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            have hne : t.val ≠ -1 := fun h => ht (Subtype.ext (by linarith))
            show (0 : ℝ) < 1 + t.val
            exact lt_of_le_of_ne (by linarith [t.property.1]) (Ne.symm (by intro h; exact hne (by linarith)))
        have h1mt_tend : Tendsto (fun t : ISet => 1 - t.val) (𝓝[≠] t₀) (𝓝 2) := by
          have : (1 : ℝ) - t₀.val = 2 := by linarith
          rw [← this]
          exact ((continuous_const.sub continuous_subtype_val).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hinv_tend : Tendsto (fun t : ISet => (1 + t.val)⁻¹) (𝓝[≠] t₀) atTop :=
          tendsto_inv_nhdsGT_zero.comp h1pt_tend
        have hq_tend : Tendsto (fun t : ISet => (1 - t.val) / (1 + t.val)) (𝓝[≠] t₀) atTop := by
          simp_rw [div_eq_mul_inv]
          exact Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) h1mt_tend hinv_tend
        have hsqrt_tend : Tendsto (fun t : ISet => Real.sqrt ((1 - t.val) / (1 + t.val))) (𝓝[≠] t₀) atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hq_tend |>.congr (fun t => (Real.sqrt_eq_rpow _).symm)
        exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 10) hsqrt_tend
      have hcomp := hlim_inf.comp hr_tend
      have hW_eq_nhds : Wfun =ᶠ[𝓝[≠] t₀] fun t => (1 + (rOfT t) ^ 2 / 100) * potentialFun u (rOfT t • e2) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : t.val ≠ -1 := fun h => ht (Subtype.ext (by linarith))
        have hpos : 0 < 1 + t.val := lt_of_le_of_ne (by linarith [t.property.1]) (Ne.symm (by intro h; exact hne (by linarith)))
        dsimp only [Wfun]
        rw [if_neg hne]
        congr 1
        dsimp only [vFun, rOfT]
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith [t.property.2]) hpos.le)]
        field_simp [hpos.ne']; ring
      have hlim_within : Tendsto Wfun (𝓝[≠] t₀) (𝓝 (Wfun t₀)) := by
        have hWt0 : Wfun t₀ = Wneg1 := by dsimp only [Wfun]; rw [if_pos ht0]
        rw [hWt0]
        exact hcomp.congr' hW_eq_nhds.symm
      exact continuousWithinAt_compl_self.mp hlim_within
    · -- Continuity at t₀ > -1
      have hpos : 0 < 1 + t₀.val := lt_of_le_of_ne (by linarith [t₀.property.1]) (Ne.symm (by intro h; exact ht0 (by linarith)))
      have hev : Wfun =ᶠ[𝓝 t₀] fun t => (1 / vFun t) * potentialFun u (rOfT t • e2) := by
        have hopen : IsOpen {t : ISet | -1 < t.val} := isOpen_lt continuous_const continuous_subtype_val
        filter_upwards [hopen.mem_nhds (by linarith : -1 < t₀.val)] with t ht
        dsimp only [Wfun]; rw [if_neg (ne_of_gt ht)]
      refine ContinuousAt.congr ?_ hev.symm
      have hv_pos : vFun t₀ ≠ 0 := by dsimp only [vFun]; linarith
      have hr_cont : ContinuousAt rOfT t₀ := by
        dsimp only [rOfT]
        exact continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
          ((continuous_const.sub continuous_subtype_val).continuousAt.div
            (continuous_const.add continuous_subtype_val).continuousAt hpos.ne'))
      exact (continuousAt_const.div continuous_vFun.continuousAt hv_pos).mul
        (hpot_cont.continuousAt.comp (hr_cont.smul continuousAt_const))
  refine ⟨⟨Wfun, hW_cont⟩, fun x => ?_⟩
  have htp_gt : -1 < (tpFun x).val := by
    rw [tpFun_val]; linarith [vfFun_pos x]
  have hr_eq : rOfT (tpFun x) = ‖x‖ := by
    dsimp only [rOfT]
    rw [tpFun_val]
    have hvf := vfFun_pos x
    have hfrac : (1 - (2 * vfFun x - 1)) / (1 + (2 * vfFun x - 1)) = ‖x‖ ^ 2 / 100 := by
      dsimp only [vfFun]
      have hden : (0 : ℝ) < 1 + ‖x‖ ^ 2 / 100 := by positivity
      field_simp [hden.ne']; ring
    rw [hfrac, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg x),
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    ring
  change potentialFun u x = vfFun x * Wfun (tpFun x)
  dsimp only [Wfun]
  rw [if_neg (ne_of_gt htp_gt), hr_eq, vFun_tpFun x, ← mul_assoc,
    mul_one_div_cancel (vfFun_pos x).ne', one_mul, hpot_rad x]

/-- Core regularity, integrability, and continuous stereographic embedding for any radial decreasing
    ground-state solution u of u + u^3 = (K * |u|^(3/2)) * u^(1/2). -/
theorem ground_regularity_and_embed (u : X3 → ℝ)
    (hu2 : MemLp u 2 volume) (hu4 : MemLp u (ENNReal.ofReal 4) volume)
    (hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hu_el : ∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1))
    (hdec : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x‖) :
    Integrable (fun y : X3 => |u y| ^ (3 / 2 : ℝ)) ∧
    ∃ W : FieldT, (∀ x : X3, potentialFun u x = vfFun x * W (tpFun x)) := by
  obtain ⟨fRad, M1, B2, hfRad_meas, hfRad_nn, hfRad_ae, hfRad_L1, hu32_int,
    hM1_nn, hfRad_bdd, hB2_nn, hf_boot2⟩ := ground_L1_and_bdd u hu2 hu4 hu_nn hu_el hdec
  exact ⟨hu32_int, potential_embed_of_radial_L1_bdd u fRad M1 B2
    hfRad_meas hfRad_nn hfRad_ae hfRad_L1 hM1_nn hfRad_bdd hB2_nn hf_boot2⟩

end Route252Helpers
