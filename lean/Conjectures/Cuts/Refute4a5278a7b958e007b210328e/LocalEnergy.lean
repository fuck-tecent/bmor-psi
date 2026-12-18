import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Halfplane

open Filter Topology MeasureTheory Set Real Metric
open Complex (I)

noncomputable section
namespace Shift18
namespace Half

private lemma small_log : -3 ≤ Real.log (1/4) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  rw [one_div, Real.log_inv]
  linarith

lemma wt_le (t : ℝ) : wt t ≤ 1 := by
  rw [wt, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg t]

lemma wt_ge {t : ℝ} (ht : |t| ≤ 7) : 1 / 32 ≤ wt t := by
  rw [wt, le_div_iff₀ (by positivity)]
  have h := abs_le.mp ht
  nlinarith [mul_nonneg (show 0 ≤ 7 + t by linarith) (show 0 ≤ 7 - t by linarith)]

theorem box_weight : π - 7/8 ≤ ∫ t in Icc (-4:ℝ) 4, wt t := by
  have hwt : ∀ t, wt t = 7/4 * ((7/4)^2+t^2)⁻¹ := fun _ => div_eq_mul_inv _ _
  simp only [hwt]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul, integral_inv_sq_add_sq (by norm_num : (7/4:ℝ) ≠ 0),
    neg_div, Real.arctan_neg]
  have h := Real.arctan_le_self (by norm_num : 0 ≤ (4 / (7/4:ℝ))⁻¹)
  rw [Real.arctan_inv_of_pos (by norm_num)] at h
  norm_num at *
  linarith

private def powt (t : ℝ) := 2 / (4 + t^2)

private lemma wt_compare (t : ℝ) : wt t ≤ 2 * powt t ∧ powt t ≤ 2 * wt t := by
  unfold wt powt
  constructor <;> field_simp <;> nlinarith [sq_nonneg t]

private lemma powt_int : Integrable powt := by
  refine (weight_integrable.const_mul 2).mono' ?_ ?_
  · have h : Continuous powt := by unfold powt; fun_prop (disch := intro t; positivity)
    exact h.aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold powt; positivity : 0 ≤ powt t)]
    exact (wt_compare t).2

private lemma energy (K : ℕ) (y v : ℝ) (hv : |v| ≤ 1/100) :
    Integrable (fun t : ℝ => powt t * (amp K y v t)^2) := by
  refine (powt_int.mul_const ((K:ℝ)^2)).mono' ?_ ?_
  · exact powt_int.aestronglyMeasurable.mul ((amp_cont K y v).pow 2).aestronglyMeasurable
  · filter_upwards with t
    have h₀ : 0 ≤ powt t := by unfold powt; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₀ (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (amp_bound K y v t hv) _) h₀

private lemma log_major {r B u : ℝ} (hr : 0 < r) (_hu : 0 ≤ u)
    (hB : 2 ≤ B) (hr1 : r ≤ 1) :
    2 * Real.log (max 1 (u / r)) ≤
      Real.log B - 2 * Real.log r + u^2 / B := by
  have hB₀ : 0 < B := by linarith
  rcases le_total (u/r) 1 with h|h
  · rw [max_eq_left h, Real.log_one]
    linarith [Real.log_nonneg (show 1 ≤ B by linarith),
      Real.log_nonpos hr.le hr1, div_nonneg (sq_nonneg u) hB₀.le]
  · have hu' : 0 < u := lt_of_lt_of_le hr ((one_le_div hr).mp h)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < u^2 / B)
    rw [Real.log_div (by positivity) hB₀.ne', Real.log_pow] at hlog
    rw [max_eq_right h, Real.log_div hu'.ne' hr.ne']
    norm_num at *
    linarith

private lemma log_inside {r u : ℝ} (hr : 0 < r) (_hu : 0 ≤ u) :
    2 * Real.log (max 1 (u / r)) ≤ u^2 / r^2 := by
  rcases le_total (u/r) 1 with h|h
  · rw [max_eq_left h, Real.log_one]
    simpa using (div_nonneg (sq_nonneg u) (sq_nonneg r))
  · have hu' : 0 < u := lt_of_lt_of_le hr ((one_le_div hr).mp h)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (u/r)^2)
    rw [Real.log_pow] at hlog
    rw [max_eq_right h, ← div_pow]
    norm_num at *
    linarith

/-- A local price on E, with a free nonnegative majorant on E. -/
theorem energy_ineq {K : ℕ} {y v r B : ℝ} (hk : 1 ≤ K) (hv : |v| ≤ 1/100)
    (hb : 2 ≤ B) (hp : pressure K y v ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    {E : Set ℝ} (hm : MeasurableSet E) {U : ℝ → ℝ} (hi : Integrable U)
    (hu : ∀ t, 0 ≤ U t)
    (he : ∀ t ∈ E, wt t * (2 * Real.log (max 1 (amp K y v t / r))) ≤ U t) :
    (∫ t in E, wt t) * (Real.log B - 2 * Real.log r)
      ≤ π * Real.log B + 26 + ∫ t, U t := by
  let V (t : ℝ) := wt t * Real.log (max 1 (amp K y v t / r))
  let P (t : ℝ) := powt t * (amp K y v t)^2
  let C := Real.log B - 2 * Real.log r
  have hc : 0 ≤ C := sub_nonneg.mpr (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hr.le hr1))
    (Real.log_nonneg (by linarith)))
  have hB : 0 < B := by linarith
  have hI : Integrable P := energy K y v hv
  have hcc := weight_integrable.mul_const C
  have hE := hcc.indicator hm
  have hii : Integrable (fun t => wt t * C - E.indicator (fun s => wt s * C) t) :=
    hcc.sub hE
  have hii' : Integrable (fun t => wt t * C - E.indicator (fun s => wt s * C) t +
      (2/B)*P t) := hii.add (hI.const_mul _)
  have hupp : Integrable (fun t => wt t * C - E.indicator (fun s => wt s * C) t +
      (2/B)*P t + U t) := hii'.add hi
  have h : (∫ t : ℝ, 2 * V t) ≤ ∫ t : ℝ, wt t * C -
      E.indicator (fun s => wt s * C) t + (2/B)*P t + U t := by
    refine integral_mono_of_nonneg ?_ hupp ?_
    · filter_upwards with t
      exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (wt_pos t).le
        (Real.log_nonneg (le_max_left 1 (amp K y v t / r))))
    · filter_upwards with t
      have hP : 0 ≤ (2/B)*P t := by unfold P powt; positivity
      by_cases ht : t ∈ E
      · rw [indicator_of_mem ht]
        unfold V
        linarith [he t ht]
      · rw [indicator_of_notMem ht]
        have hp' : wt t * (amp K y v t ^2 / B) ≤ (2/B) * P t := by
          calc
            _ ≤ 2 * powt t * (amp K y v t ^2 / B) := by
              exact mul_le_mul_of_nonneg_right (wt_compare t).1 (by positivity)
            _ = _ := by unfold P; ring
        have hlog : 2 * Real.log (max 1 (amp K y v t / r)) ≤ C + amp K y v t ^2 / B :=
          log_major hr (norm_nonneg _) hb hr1
        unfold V
        linarith [mul_le_mul_of_nonneg_left hlog (wt_pos t).le, hu t]
  rw [integral_const_mul, integral_add hii' hi,
    integral_add hii (hI.const_mul (2/B)), integral_sub hcc hE, integral_indicator hm,
    integral_mul_const, integral_mul_const, weight_int, integral_const_mul] at h
  have hP : 2/B * (∫ t, P t) ≤ 2 := by
    calc
      _ ≤ 2 / B * B := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := div_mul_cancel₀ _ hB.ne'
  have hj : π * (Real.log (1/4) - Real.log r) ≤ ∫ t, V t :=
    scale_jensen K y v r hk hv hr hr1
  unfold C at h
  linarith [mul_le_mul_of_nonneg_left small_log pi_pos.le, Real.pi_lt_four]

end Half

open Half

theorem local_mass : ∃ c : ℝ, 0<c ∧ ∀ (K : ℕ) (y B : ℝ), 1 ≤ K → 2 ≤ B →
    pressure K y 0 ≤ B → c*B^(-(45:ℝ)/100) ≤ M (fun x => ‖F K x‖^2) y := by
  refine ⟨Real.exp (-10)^2 / 100, by positivity, ?_⟩
  intro K y B hK hB hp
  let r := Real.exp (-10) * B ^ (-(45:ℝ)/200)
  have hb : 0 < B := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    unfold r
    refine le_trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by norm_num : (-10:ℝ) ≤ 0)) (by positivity)) ?_
    rw [one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  let U (t : ℝ) := (100 / r^2) * (g t * (amp K y 0 t)^2)
  have hu (t) : 0 ≤ U t :=
    mul_nonneg (by positivity) (mul_nonneg (g_range t).1 (sq_nonneg _))
  have hi : Integrable U := by
    have hh : Continuous U := continuous_const.mul (g_cont.mul ((amp_cont K y 0).pow 2))
    refine hh.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -a) (b := a)) ?_)
    intro t ht
    by_contra h
    have ha : a ≤ |t| := (not_le.mp (by simpa only [abs_le, mem_Icc] using h)).le
    exact ht (by simp [U, g_zero ha])
  have hin := energy_ineq hK (by norm_num : |(0:ℝ)| ≤ 1/100) hB hp hr hr1
    (measurableSet_Icc (a := (-4:ℝ)) (b := 4)) hi hu (by
      intro t ht
      have hg := g_lower (abs_le.mpr ht)
      calc
        _ ≤ wt t * (amp K y 0 t ^2/r^2) :=
          mul_le_mul_of_nonneg_left (Half.log_inside hr (norm_nonneg _)) (wt_pos t).le
        _ ≤ (100 * g t) * (amp K y 0 t ^2/r^2) := by
          exact mul_le_mul_of_nonneg_right (by linarith [wt_le t]) (by positivity)
        _ = U t := by unfold U; ring)
  have hlog : Real.log r = -10 + (-(45:ℝ)/200) * Real.log B := by
    rw [show r = _ from rfl, Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_rpow hb]
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  rw [hlog] at hin
  have hl : (1:ℝ) ≤ ∫ t, U t := by
    have hh := mul_le_mul_of_nonneg_right box_weight
      (show 0 ≤ Real.log B - 2 * (-10 + -45/200*Real.log B) by linarith)
    linarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hlogB]
  have hmass : (∫ t, U t) = (100/r^2) * M (fun x => ‖F K x‖^2) y := by
    unfold U M
    rw [integral_const_mul, ← integral_add_left_eq_self
      (fun x : ℝ => g (x-y) * ‖F K x‖^2) y]
    simp [amp]
  rw [hmass, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hl
  have h2 : r ^ 2 = Real.exp (-10)^2 * B ^ (-(45:ℝ)/100) := by
    rw [show r = _ from rfl, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ B)]
    norm_num
  rw [h2] at hl
  linarith

theorem local_small_full : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (y v B : ℝ),
    100 ≤ K → |v|≤1/100 → 2 ≤ B → pressure K y v ≤ B →
    (volume {t : ℝ | |t|≤7 ∧ ‖F K ((y+t:ℝ)+I*(v:ℂ))‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}).toReal
      ≤ C * Real.log B / Real.log K := by
  refine ⟨5000, by norm_num, ?_⟩
  intro K y v B hK hv hB hp
  have hk : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  let r := (K:ℝ)^(-(1:ℝ)/5)
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk.le (by norm_num)
  let E := {t : ℝ | |t|≤7 ∧ amp K y v t ≤ r}
  have hm : MeasurableSet E :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_le (amp_cont K y v) continuous_const).measurableSet
  have hfin : volume E ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume) (a := (-7:ℝ)) (b := 7)).ne ?_
    exact measure_mono (fun _ ht => abs_le.mp ht.1)
  have hh := energy_ineq (by omega : 1 ≤ K) hv hB hp hr hr1 hm
    (U := fun _ => 0) (integrable_zero _ _ _) (fun _ => le_rfl)
    (fun t ht => by rw [max_eq_left ((div_le_one hr).mpr ht.2), Real.log_one]; simp)
  have hlog : Real.log r = -1/5 * Real.log K := Real.log_rpow (by linarith) _
  rw [hlog, integral_zero, add_zero] at hh
  have hwt : (volume E).toReal * (1/32) ≤ ∫ t in E, wt t := by
    have h := integral_mono_ae (μ := volume.restrict E) (g := wt) (f := fun _ => (1/32:ℝ))
      (integrableOn_const (μ := volume) (C := (1/32:ℝ)) hfin (by finiteness))
      (weight_integrable.integrableOn (s := E))
      (by filter_upwards [ae_restrict_mem hm] with t ht; exact wt_ge ht.1)
    simpa only [setIntegral_const, smul_eq_mul, Measure.real] using h
  have hkb := Real.log_pos hk
  have hbb : 1/2 ≤ Real.log B := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hB]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ Real.log B by linarith)
  have hmul := mul_le_mul_of_nonneg_right hwt
    (show 0 ≤ Real.log B - 2 * (-1 / 5 * Real.log K) by linarith)
  change (volume E).toReal ≤ _
  rw [le_div_iff₀ hkb]
  linarith [mul_nonneg (ENNReal.toReal_nonneg (a := volume E))
    (show 0 ≤ Real.log B by linarith)]

theorem local_small : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (y v B : ℝ),
    100 ≤ K → |v|≤1/100 → 2 ≤ B → pressure K y v ≤ B →
    (volume {t : ℝ | |t|≤6 ∧ ‖F K ((y+t:ℝ)+I*(v:ℂ))‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}).toReal
      ≤ C * Real.log B / Real.log K := by
  obtain ⟨C,hC,hbig⟩ := local_small_full
  refine ⟨C,hC,?_⟩
  intro K y v B hK hv hB hp
  refine le_trans ?_ (hbig K y v B hK hv hB hp)
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume) (a := (-7:ℝ)) (b := 7)).ne
      (measure_mono (fun _ ht => abs_le.mp ht.1))
  · exact measure_mono (fun _ ht => ⟨ht.1.trans (by norm_num),ht.2⟩)

end Shift18
