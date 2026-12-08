import Conjectures.Erdos.P1038.Part020L

section
open Set Filter
open scoped Topology
namespace Erdos1038
noncomputable section
def exteriorFunction (q u : ℝ) : ℝ :=
  A q * Real.log ((u - q) / |1 - q * u|) - Real.log u
theorem exteriorEquation_iff_exteriorFunction_eq_zero {q u : ℝ} :
    exteriorEquation q u ↔ exteriorFunction q u = 0 := by
  rw [exteriorEquation, exteriorFunction, sub_eq_zero]
theorem q_mem_Ioo_of_pos_le_qSoft {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    q ∈ Ioo (0 : ℝ) qCeiling :=
  ⟨hq, hqs.trans_lt qSoft_mem_Ioo.2⟩
theorem q_lt_one_of_pos_le_qSoft {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) : q < 1 :=
  mem_Ioo_zero_qCeiling_imp_lt_one (q_mem_Ioo_of_pos_le_qSoft hq hqs)
theorem A_pos_of_pos_le_qSoft {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) : 0 < A q :=
  A_pos_of_mem_Ioo (q_mem_Ioo_of_pos_le_qSoft hq hqs)
theorem A_lt_s_of_pos_lt_qSoft {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    A q < s q := by
  have hqdom : q ∈ Ioo (0 : ℝ) qCeiling :=
    q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hf : softFunction qSoft < softFunction q :=
    softFunction_strictAntiOn_Ioo_zero_qCeiling hqdom qSoft_mem_Ioo hqs
  exact (A_lt_s_iff_softFunction_pos hq
    (mem_Ioo_zero_qCeiling_imp_lt_one hqdom)).2 (by
      rw [softFunction_qSoft_eq_zero] at hf
      exact hf)
theorem A_le_s_of_pos_le_qSoft {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    A q ≤ s q := by
  rcases hqs.eq_or_lt with rfl | hlt
  · exact A_qSoft_eq_s_qSoft.le
  · exact (A_lt_s_of_pos_lt_qSoft hq hlt).le
theorem abs_one_sub_q_mul_of_lt_inv {q u : ℝ} (hq : 0 < q) (hu : u < q⁻¹) :
    |1 - q * u| = 1 - q * u := by
  rw [abs_of_pos]
  have hmul := mul_lt_mul_of_pos_left hu hq
  rw [mul_inv_cancel₀ hq.ne'] at hmul
  linarith
theorem abs_one_sub_q_mul_of_inv_lt {q u : ℝ} (hq : 0 < q) (hu : q⁻¹ < u) :
    |1 - q * u| = q * u - 1 := by
  rw [abs_of_neg]
  · ring
  rw [sub_neg]
  have hmul := mul_lt_mul_of_pos_left hu hq
  rw [mul_inv_cancel₀ hq.ne'] at hmul
  linarith
theorem inv_q_pos {q : ℝ} (hq : 0 < q) : 0 < q⁻¹ := inv_pos.mpr hq
theorem one_lt_inv_q {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : 1 < q⁻¹ := by
  exact (one_lt_inv₀ hq).2 hq1
theorem hasDerivAt_exteriorFunction_inner {q u : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hqu_lower : q < u)
    (huq : u < q⁻¹) :
    HasDerivAt (exteriorFunction q)
      ((q * u ^ 2 - (1 + q ^ 2 - A q * (1 - q ^ 2)) * u + q) /
        (u * (u - q) * (1 - q * u))) u := by
  have hqu : 0 < 1 - q * u := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have huqpos : 0 < u - q := sub_pos.mpr hqu_lower
  have habs_ne : |1 - q * u| ≠ 0 := (abs_pos.mpr hqu.ne').ne'
  have harg_pos : 0 < (u - q) / |1 - q * u| :=
    div_pos huqpos (abs_pos.mpr hqu.ne')
  have hnum : HasDerivAt (fun x : ℝ ↦ x - q) 1 u :=
    (hasDerivAt_id u).sub_const q
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - q * x) (-q) u := by
    simpa using! (hasDerivAt_const u (1 : ℝ)).sub
      ((hasDerivAt_id u).const_mul q)
  have habs : HasDerivAt (fun x : ℝ ↦ |1 - q * x|) (-q) u := by
    simpa [Function.comp_def] using! (hasDerivAt_abs_pos hqu).comp u hlin
  have hquot := hnum.div habs habs_ne
  have hlog := hquot.log harg_pos.ne'
  have hmain := hlog.const_mul (A q)
  have hres := hmain.sub (Real.hasDerivAt_log hu.ne')
  convert! hres using 1
  simp only [Pi.div_apply]
  rw [abs_of_pos hqu]
  field_simp [hu.ne', huqpos.ne', hqu.ne']
  ring
theorem hasDerivAt_exteriorFunction_outer {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (huq : q⁻¹ < u) :
    HasDerivAt (exteriorFunction q)
      (-A q * (1 - q ^ 2) / ((u - q) * (q * u - 1)) - 1 / u) u := by
  have hinvpos : 0 < q⁻¹ := inv_pos.mpr hq
  have hu : 0 < u := hinvpos.trans huq
  have hqu : 0 < q * u - 1 := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have huqpos : 0 < u - q := by
    have hqinv : q < q⁻¹ :=
      hq1.trans (one_lt_inv_q hq hq1)
    linarith
  have habs_ne : |1 - q * u| ≠ 0 := by
    rw [abs_one_sub_q_mul_of_inv_lt hq huq]
    exact hqu.ne'
  have harg_pos : 0 < (u - q) / |1 - q * u| := by
    rw [abs_one_sub_q_mul_of_inv_lt hq huq]
    exact div_pos huqpos hqu
  have hnum : HasDerivAt (fun x : ℝ ↦ x - q) 1 u :=
    (hasDerivAt_id u).sub_const q
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - q * x) (-q) u := by
    simpa using! (hasDerivAt_const u (1 : ℝ)).sub
      ((hasDerivAt_id u).const_mul q)
  have habs : HasDerivAt (fun x : ℝ ↦ |1 - q * x|) q u := by
    simpa [Function.comp_def] using!
      (hasDerivAt_abs_neg (by linarith : 1 - q * u < 0)).comp u hlin
  have hquot := hnum.div habs habs_ne
  have hlog := hquot.log harg_pos.ne'
  have hmain := hlog.const_mul (A q)
  have hres := hmain.sub (Real.hasDerivAt_log hu.ne')
  convert! hres using 1
  simp only [Pi.div_apply]
  rw [abs_one_sub_q_mul_of_inv_lt hq huq]
  field_simp [hu.ne', huqpos.ne', hqu.ne']
  ring
theorem exteriorFunction_outer_deriv_neg {q u : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) (huq : q⁻¹ < u) :
    deriv (exteriorFunction q) u < 0 := by
  rw [(hasDerivAt_exteriorFunction_outer hq
    (q_lt_one_of_pos_le_qSoft hq hqs) huq).deriv]
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs
  have hfirst : -A q * (1 - q ^ 2) / ((u - q) * (q * u - 1)) < 0 := by
    have hqinv : q < q⁻¹ := hq1.trans (one_lt_inv_q hq hq1)
    have huqpos : 0 < u - q := by linarith
    have hqupos : 0 < q * u - 1 := by
      have hmul := mul_lt_mul_of_pos_left huq hq
      rw [mul_inv_cancel₀ hq.ne'] at hmul
      linarith
    have hden : 0 < (u - q) * (q * u - 1) := mul_pos huqpos hqupos
    have hnum : -A q * (1 - q ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hA) (by nlinarith)
    exact div_neg_of_neg_of_pos hnum hden
  have hu : 0 < u := (inv_pos.mpr hq).trans huq
  have hsecond : -(1 / u) < 0 := neg_neg_of_pos (one_div_pos.mpr hu)
  linarith
theorem exteriorFunction_continuousOn_outer {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) :
    ContinuousOn (exteriorFunction q) (Ioi q⁻¹) := by
  intro u hu
  exact (hasDerivAt_exteriorFunction_outer hq
    (q_lt_one_of_pos_le_qSoft hq hqs) hu).continuousAt.continuousWithinAt
theorem exteriorFunction_strictAntiOn_outer {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) :
    StrictAntiOn (exteriorFunction q) (Ioi q⁻¹) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi q⁻¹)
    (exteriorFunction_continuousOn_outer hq hqs)
  rw [interior_Ioi]
  intro u hu
  exact exteriorFunction_outer_deriv_neg hq hqs hu
def exteriorB (q : ℝ) : ℝ := 1 + q ^ 2 - A q * (1 - q ^ 2)
def innerNumerator (q u : ℝ) : ℝ := q * u ^ 2 - exteriorB q * u + q
def innerCritical (q : ℝ) : ℝ :=
  (exteriorB q + Real.sqrt ((exteriorB q) ^ 2 - 4 * q ^ 2)) / (2 * q)
theorem exteriorB_gt_two_mul {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    2 * q < exteriorB q := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hAs : A q < s q := A_lt_s_of_pos_lt_qSoft hq hqs
  have hden : 1 + q ≠ 0 := by linarith
  have hsidentity : s q * (1 - q ^ 2) = (1 - q) ^ 2 := by
    rw [s]
    field_simp [hden]
    ring
  rw [exteriorB]
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hAs hd]
theorem exteriorB_lt_two {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    exteriorB q < 2 := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs.le
  rw [exteriorB]
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  nlinarith [mul_pos hA hd]
theorem innerDiscriminant_pos {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < (exteriorB q) ^ 2 - 4 * q ^ 2 := by
  have hB := exteriorB_gt_two_mul hq hqs
  nlinarith [sq_pos_of_pos hq]
theorem innerCritical_gt_one {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    1 < innerCritical q := by
  have hB := exteriorB_gt_two_mul hq hqs
  have hsqrt : 0 < Real.sqrt ((exteriorB q) ^ 2 - 4 * q ^ 2) :=
    Real.sqrt_pos.2 (innerDiscriminant_pos hq hqs)
  rw [innerCritical, lt_div_iff₀ (by positivity : 0 < 2 * q)]
  nlinarith
theorem innerCritical_lt_inv {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    innerCritical q < q⁻¹ := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs.le
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  have hB2 : exteriorB q < 2 := exteriorB_lt_two hq hqs
  have hsq : (exteriorB q) ^ 2 - 4 * q ^ 2 < (2 - exteriorB q) ^ 2 := by
    rw [exteriorB]
    nlinarith [mul_pos hA hd]
  have hsqrt : Real.sqrt ((exteriorB q) ^ 2 - 4 * q ^ 2) < 2 - exteriorB q :=
    (Real.sqrt_lt' (by linarith)).2 hsq
  rw [innerCritical, div_lt_iff₀ (by positivity : 0 < 2 * q)]
  field_simp [hq.ne']
  nlinarith
theorem innerNumerator_innerCritical {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    innerNumerator q (innerCritical q) = 0 := by
  have hdisc : 0 ≤ (exteriorB q) ^ 2 - 4 * q ^ 2 :=
    (innerDiscriminant_pos hq hqs).le
  have hsqrt := Real.sq_sqrt hdisc
  rw [innerNumerator, innerCritical]
  field_simp [hq.ne']
  ring_nf at hsqrt ⊢
  nlinarith
theorem innerCritical_ne_zero {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    innerCritical q ≠ 0 := (lt_trans (by norm_num) (innerCritical_gt_one hq hqs)).ne'
theorem exteriorB_eq_q_mul_critical_add_inv {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    exteriorB q = q * (innerCritical q + (innerCritical q)⁻¹) := by
  have hroot := innerNumerator_innerCritical hq hqs
  rw [innerNumerator] at hroot
  field_simp [innerCritical_ne_zero hq hqs]
  nlinarith
theorem innerNumerator_factor {q u : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    innerNumerator q u =
      q * (u - innerCritical q) * (u - (innerCritical q)⁻¹) := by
  rw [innerNumerator, exteriorB_eq_q_mul_critical_add_inv hq hqs]
  field_simp [innerCritical_ne_zero hq hqs]
  ring
theorem innerCritical_inv_lt_one {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    (innerCritical q)⁻¹ < 1 := by
  have hcpos : 0 < innerCritical q :=
    (by norm_num : (0 : ℝ) < 1).trans (innerCritical_gt_one hq hqs)
  exact (inv_lt_one₀ hcpos).2 (innerCritical_gt_one hq hqs)
theorem innerNumerator_neg_before_critical {q u : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (hu1 : 1 < u) (huc : u < innerCritical q) :
    innerNumerator q u < 0 := by
  rw [innerNumerator_factor hq hqs]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hq (sub_neg.mpr huc))
    (sub_pos.mpr ((innerCritical_inv_lt_one hq hqs).trans hu1))
theorem innerNumerator_pos_after_critical {q u : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (hcu : innerCritical q < u) :
    0 < innerNumerator q u := by
  rw [innerNumerator_factor hq hqs]
  exact mul_pos (mul_pos hq (sub_pos.mpr hcu))
    (sub_pos.mpr ((innerCritical_inv_lt_one hq hqs).trans
      ((innerCritical_gt_one hq hqs).trans hcu)))
theorem exteriorFunction_continuousOn_inner {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ContinuousOn (exteriorFunction q) (Ioo q q⁻¹) := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  intro u hu
  exact (hasDerivAt_exteriorFunction_inner hq (hq.trans hu.1) hu.1 hu.2).continuousAt
    |>.continuousWithinAt
theorem exteriorFunction_inner_deriv_neg_before_critical {q u : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (hu1 : 1 < u) (huc : u < innerCritical q) :
    deriv (exteriorFunction q) u < 0 := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have huq : u < q⁻¹ := huc.trans (innerCritical_lt_inv hq hqs)
  rw [(hasDerivAt_exteriorFunction_inner hq
    ((by norm_num : (0 : ℝ) < 1).trans hu1) (hq1.trans hu1) huq).deriv]
  change innerNumerator q u / (u * (u - q) * (1 - q * u)) < 0
  have hden : 0 < u * (u - q) * (1 - q * u) := by
    have hqu : 0 < 1 - q * u := by
      have hmul := mul_lt_mul_of_pos_left huq hq
      rw [mul_inv_cancel₀ hq.ne'] at hmul
      linarith
    exact mul_pos (mul_pos ((by norm_num : (0 : ℝ) < 1).trans hu1)
      (sub_pos.mpr (hq1.trans hu1))) hqu
  exact div_neg_of_neg_of_pos (innerNumerator_neg_before_critical hq hqs hu1 huc) hden
theorem exteriorFunction_inner_deriv_pos_after_critical {q u : ℝ}
    (hq : 0 < q) (hqs : q < qSoft)
    (hcu : innerCritical q < u) (huq : u < q⁻¹) :
    0 < deriv (exteriorFunction q) u := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hu1 : 1 < u := (innerCritical_gt_one hq hqs).trans hcu
  rw [(hasDerivAt_exteriorFunction_inner hq
    ((by norm_num : (0 : ℝ) < 1).trans hu1) (hq1.trans hu1) huq).deriv]
  change 0 < innerNumerator q u / (u * (u - q) * (1 - q * u))
  have hden : 0 < u * (u - q) * (1 - q * u) := by
    have hqu : 0 < 1 - q * u := by
      have hmul := mul_lt_mul_of_pos_left huq hq
      rw [mul_inv_cancel₀ hq.ne'] at hmul
      linarith
    exact mul_pos (mul_pos ((by norm_num : (0 : ℝ) < 1).trans hu1)
      (sub_pos.mpr (hq1.trans hu1))) hqu
  exact div_pos (innerNumerator_pos_after_critical hq hqs hcu) hden
theorem exteriorFunction_strictAntiOn_one_critical {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    StrictAntiOn (exteriorFunction q) (Icc 1 (innerCritical q)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 1 (innerCritical q))
  · exact (exteriorFunction_continuousOn_inner hq hqs).mono fun u hu ↦ by
      exact ⟨(q_lt_one_of_pos_le_qSoft hq hqs.le).trans_le hu.1,
        hu.2.trans_lt (innerCritical_lt_inv hq hqs)⟩
  · rw [interior_Icc]
    intro u hu
    exact exteriorFunction_inner_deriv_neg_before_critical hq hqs hu.1 hu.2
theorem exteriorFunction_strictMonoOn_critical_to {q b : ℝ}
    (hq : 0 < q) (hqs : q < qSoft)
    (hbq : b < q⁻¹) :
    StrictMonoOn (exteriorFunction q) (Icc (innerCritical q) b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (innerCritical q) b)
  · exact (exteriorFunction_continuousOn_inner hq hqs).mono fun u hu ↦ by
      exact ⟨((q_lt_one_of_pos_le_qSoft hq hqs.le).trans
        (innerCritical_gt_one hq hqs)).trans_le hu.1,
        hu.2.trans_lt hbq⟩
  · rw [interior_Icc]
    intro u hu
    exact exteriorFunction_inner_deriv_pos_after_critical hq hqs hu.1
      (hu.2.trans hbq)
theorem exteriorFunction_strictMonoOn_after_critical {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    StrictMonoOn (exteriorFunction q) (Ico (innerCritical q) q⁻¹) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico (innerCritical q) q⁻¹)
  · exact (exteriorFunction_continuousOn_inner hq hqs).mono fun u hu ↦ by
      exact ⟨((q_lt_one_of_pos_le_qSoft hq hqs.le).trans
        (innerCritical_gt_one hq hqs)).trans_le hu.1, hu.2⟩
  · rw [interior_Ico]
    intro u hu
    exact exteriorFunction_inner_deriv_pos_after_critical hq hqs hu.1 hu.2
theorem exteriorFunction_one {q : ℝ} (hq1 : q < 1) :
    exteriorFunction q 1 = 0 := by
  rw [exteriorFunction, abs_of_pos (by nlinarith : 0 < 1 - q * 1)]
  have hne : 1 - q ≠ 0 := by linarith
  field_simp [hne]
  simp
theorem exteriorFunction_innerCritical_neg {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    exteriorFunction q (innerCritical q) < 0 := by
  have hanti := exteriorFunction_strictAntiOn_one_critical hq hqs
    (by exact ⟨le_rfl, (innerCritical_gt_one hq hqs).le⟩)
    (by exact ⟨(innerCritical_gt_one hq hqs).le, le_rfl⟩)
    (innerCritical_gt_one hq hqs)
  rw [exteriorFunction_one (q_lt_one_of_pos_le_qSoft hq hqs.le)] at hanti
  exact hanti
theorem exists_inner_point_exteriorFunction_pos {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ∃ u : ℝ, 1 < u ∧ u < q⁻¹ ∧ 0 < exteriorFunction q u := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs.le
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  let C : ℝ := Real.exp (Real.log q⁻¹ / A q)
  have hC : 0 < C := Real.exp_pos _
  let e : ℝ := (1 - q ^ 2) / (2 * (q * C + 1))
  have hden : 0 < 2 * (q * C + 1) := by positivity
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hden_two : (2 : ℝ) < 2 * (q * C + 1) := by
    nlinarith [mul_pos hq hC]
  have he_half : e < (1 - q ^ 2) / 2 := by
    dsimp [e]
    exact div_lt_div_of_pos_left hd (by norm_num) hden_two
  have he_q : e < 1 - q := by
    have hid : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [hid] at he_half
    nlinarith [mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hq1)]
  let u : ℝ := (1 - e) / q
  have hu1 : 1 < u := by
    dsimp [u]
    rw [lt_div_iff₀ hq]
    linarith
  have huq : u < q⁻¹ := by
    dsimp [u]
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr hq]
  have hu : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu1
  have hinvpos : 0 < q⁻¹ := inv_pos.mpr hq
  have hqu : 1 - q * u = e := by
    dsimp [u]
    field_simp [hq.ne']
    ring
  have hu_sub : u - q = (1 - q ^ 2 - e) / q := by
    dsimp [u]
    field_simp [hq.ne']
    ring
  have hratio : C < (u - q) / |1 - q * u| := by
    rw [abs_one_sub_q_mul_of_lt_inv hq huq, hqu, hu_sub]
    rw [lt_div_iff₀ he, lt_div_iff₀ hq]
    dsimp [e]
    field_simp [hden.ne']
    nlinarith [mul_pos hq hC, mul_pos hC hd]
  have hratio_pos : 0 < (u - q) / |1 - q * u| := hC.trans hratio
  have hlogratio : Real.log C < Real.log ((u - q) / |1 - q * u|) :=
    Real.strictMonoOn_log hC hratio_pos hratio
  have hlogC : Real.log C = Real.log q⁻¹ / A q := by
    dsimp [C]
    rw [Real.log_exp]
  have hmain : Real.log q⁻¹ <
      A q * Real.log ((u - q) / |1 - q * u|) := by
    calc
      Real.log q⁻¹ = A q * (Real.log q⁻¹ / A q) := by field_simp [hA.ne']
      _ = A q * Real.log C := by rw [hlogC]
      _ < A q * Real.log ((u - q) / |1 - q * u|) :=
        mul_lt_mul_of_pos_left hlogratio hA
  have hlogu : Real.log u < Real.log q⁻¹ :=
    Real.strictMonoOn_log hu hinvpos huq
  refine ⟨u, hu1, huq, ?_⟩
  rw [exteriorFunction]
  linarith
theorem exists_inner_point_after_critical_pos {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ∃ b : ℝ, innerCritical q < b ∧ b < q⁻¹ ∧ 0 < exteriorFunction q b := by
  obtain ⟨b, hb1, hbq, hbpos⟩ := exists_inner_point_exteriorFunction_pos hq hqs
  have hcb : innerCritical q < b := by
    by_contra hn
    have hbc : b ≤ innerCritical q := le_of_not_gt hn
    have hanti := exteriorFunction_strictAntiOn_one_critical hq hqs
      (by exact ⟨le_rfl, (innerCritical_gt_one hq hqs).le⟩)
      (by exact ⟨hb1.le, hbc⟩) hb1
    rw [exteriorFunction_one (q_lt_one_of_pos_le_qSoft hq hqs.le)] at hanti
    linarith
  exact ⟨b, hcb, hbq, hbpos⟩
theorem existsUnique_exteriorFunction_inner_root {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ∃! u : ℝ, 1 < u ∧ u < q⁻¹ ∧ exteriorFunction q u = 0 := by
  obtain ⟨b, hcb, hbq, hbpos⟩ := exists_inner_point_after_critical_pos hq hqs
  have hcneg := exteriorFunction_innerCritical_neg hq hqs
  have hcont : ContinuousOn (exteriorFunction q) (Icc (innerCritical q) b) :=
    (exteriorFunction_continuousOn_inner hq hqs).mono fun u hu ↦ by
      exact ⟨((q_lt_one_of_pos_le_qSoft hq hqs.le).trans
        (innerCritical_gt_one hq hqs)).trans_le hu.1, hu.2.trans_lt hbq⟩
  have hzero : (0 : ℝ) ∈
      Icc (exteriorFunction q (innerCritical q)) (exteriorFunction q b) :=
    ⟨hcneg.le, hbpos.le⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hcb.le hcont hzero
  have hu1 : 1 < u := (innerCritical_gt_one hq hqs).trans_le hu.1
  have huq : u < q⁻¹ := hu.2.trans_lt hbq
  refine ⟨u, ⟨hu1, huq, hu0⟩, ?_⟩
  intro v hv
  have hcv : innerCritical q < v := by
    by_contra hn
    have hvc : v ≤ innerCritical q := le_of_not_gt hn
    have hanti := exteriorFunction_strictAntiOn_one_critical hq hqs
      (by exact ⟨le_rfl, (innerCritical_gt_one hq hqs).le⟩)
      (by exact ⟨hv.1.le, hvc⟩) hv.1
    rw [exteriorFunction_one (q_lt_one_of_pos_le_qSoft hq hqs.le), hv.2.2] at hanti
    linarith
  exact (exteriorFunction_strictMonoOn_after_critical hq hqs).injOn
    ⟨hcv.le, hv.2.1⟩ ⟨hu.1, huq⟩ (hv.2.2.trans hu0.symm)
theorem existsUnique_exteriorEquation_inner {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ∃! u : ℝ, 1 < u ∧ u < q⁻¹ ∧ exteriorEquation q u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_exteriorFunction_inner_root hq hqs
  refine ⟨u, ⟨hu.1, hu.2.1,
    exteriorEquation_iff_exteriorFunction_eq_zero.2 hu.2.2⟩, ?_⟩
  intro v hv
  exact huniq v ⟨hv.1, hv.2.1,
    exteriorEquation_iff_exteriorFunction_eq_zero.1 hv.2.2⟩
theorem exteriorB_qSoft : exteriorB qSoft = 2 * qSoft := by
  have hq := qSoft_mem_Ioo.1
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one qSoft_mem_Ioo
  have hden : 1 + qSoft ≠ 0 := by linarith
  rw [exteriorB, A_qSoft_eq_s_qSoft, s]
  field_simp [hden]
  ring
theorem innerNumerator_qSoft (u : ℝ) :
    innerNumerator qSoft u = qSoft * (u - 1) ^ 2 := by
  rw [innerNumerator, exteriorB_qSoft]
  ring
theorem uPlus_qSoft : uPlus qSoft = 1 := by
  simp [uPlus]
theorem exteriorEquation_qSoft_one : exteriorEquation qSoft 1 := by
  rw [exteriorEquation_iff_exteriorFunction_eq_zero]
  exact exteriorFunction_one (mem_Ioo_zero_qCeiling_imp_lt_one qSoft_mem_Ioo)
theorem exteriorEquation_qSoft_uPlus : exteriorEquation qSoft (uPlus qSoft) := by
  rw [uPlus_qSoft]
  exact exteriorEquation_qSoft_one
theorem uPlus_eq_inner_root {q r : ℝ}
    (hq : 0 < q) (hqs : q < qSoft)
    (hr : 1 < r ∧ r < q⁻¹ ∧ exteriorEquation q r) :
    uPlus q = r := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_exteriorEquation_inner hq hqs
  have hur : u = r := (huniq r hr).symm
  subst r
  have hset :
      {v : ℝ | 1 < v ∧ v < q⁻¹ ∧ exteriorEquation q v} = {u} := by
    ext v
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · exact huniq v
    · rintro rfl
      exact hu
  rw [uPlus, if_neg hqs.ne, hset, csInf_singleton]
theorem uPlus_spec {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    1 < uPlus q ∧ uPlus q < q⁻¹ ∧ exteriorEquation q (uPlus q) := by
  obtain ⟨r, hr, _⟩ := existsUnique_exteriorEquation_inner hq hqs
  rwa [uPlus_eq_inner_root hq hqs hr]
theorem exteriorEquation_inner_iff_eq_uPlus {q u : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (hu1 : 1 < u) (huq : u < q⁻¹) :
    exteriorEquation q u ↔ u = uPlus q := by
  constructor
  · intro heq
    exact (uPlus_eq_inner_root hq hqs ⟨hu1, huq, heq⟩).symm
  · rintro rfl
    exact (uPlus_spec hq hqs).2.2
theorem tendsto_outer_ratio_at_inv {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun u : ℝ ↦ (u - q) / |1 - q * u|) (𝓝[>] (q⁻¹)) atTop := by
  have hU : Tendsto (fun u : ℝ ↦ u) (𝓝[>] (q⁻¹)) (𝓝 q⁻¹) :=
    tendsto_id.mono_left inf_le_left
  have hden0 : Tendsto (fun u : ℝ ↦ q * u - 1) (𝓝[>] (q⁻¹)) (𝓝 0) := by
    simpa [hq.ne'] using! (hU.const_mul q).sub_const 1
  have hdenpos : ∀ᶠ u : ℝ in 𝓝[>] (q⁻¹), 0 < q * u - 1 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hmul : q * q⁻¹ < q * u :=
      mul_lt_mul_of_pos_left (show q⁻¹ < u from hu) hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have hden : Tendsto (fun u : ℝ ↦ q * u - 1) (𝓝[>] (q⁻¹)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hden0, hdenpos⟩
  have hnum : Tendsto (fun u : ℝ ↦ u - q) (𝓝[>] (q⁻¹)) (𝓝 (q⁻¹ - q)) :=
    hU.sub_const q
  have hnumpos : 0 < q⁻¹ - q := by
    have : q < q⁻¹ := hq1.trans (one_lt_inv_q hq hq1)
    linarith
  have hratio : Tendsto (fun u : ℝ ↦ (u - q) * (q * u - 1)⁻¹)
      (𝓝[>] (q⁻¹)) atTop :=
    hnum.pos_mul_atTop hnumpos hden.inv_tendsto_nhdsGT_zero
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [abs_one_sub_q_mul_of_inv_lt hq hu, div_eq_mul_inv]
theorem tendsto_exteriorFunction_outer_at_inv {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) :
    Tendsto (exteriorFunction q) (𝓝[>] (q⁻¹)) atTop := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs
  have hlogratio : Tendsto
      (fun u : ℝ ↦ Real.log ((u - q) / |1 - q * u|)) (𝓝[>] (q⁻¹)) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_outer_ratio_at_inv hq hq1)
  have hmain : Tendsto
      (fun u : ℝ ↦ A q * Real.log ((u - q) / |1 - q * u|))
      (𝓝[>] (q⁻¹)) atTop := hlogratio.const_mul_atTop hA
  have hU : Tendsto (fun u : ℝ ↦ u) (𝓝[>] (q⁻¹)) (𝓝 q⁻¹) :=
    tendsto_id.mono_left inf_le_left
  have hlogu : Tendsto (fun u : ℝ ↦ Real.log u) (𝓝[>] (q⁻¹))
      (𝓝 (Real.log q⁻¹)) := hU.log (inv_ne_zero hq.ne')
  simpa [exteriorFunction, sub_eq_add_neg] using! hmain.atTop_add hlogu.neg
theorem tendsto_inner_ratio_at_inv {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (fun u : ℝ ↦ (u - q) / |1 - q * u|) (𝓝[<] (q⁻¹)) atTop := by
  have hU : Tendsto (fun u : ℝ ↦ u) (𝓝[<] (q⁻¹)) (𝓝 q⁻¹) :=
    tendsto_id.mono_left inf_le_left
  have hden0 : Tendsto (fun u : ℝ ↦ 1 - q * u) (𝓝[<] (q⁻¹)) (𝓝 0) := by
    simpa [hq.ne'] using! (hU.const_mul q).const_sub 1
  have hdenpos : ∀ᶠ u : ℝ in 𝓝[<] (q⁻¹), 0 < 1 - q * u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hmul : q * u < q * q⁻¹ :=
      mul_lt_mul_of_pos_left (show u < q⁻¹ from hu) hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have hden : Tendsto (fun u : ℝ ↦ 1 - q * u) (𝓝[<] (q⁻¹)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hden0, hdenpos⟩
  have hnum : Tendsto (fun u : ℝ ↦ u - q) (𝓝[<] (q⁻¹)) (𝓝 (q⁻¹ - q)) :=
    hU.sub_const q
  have hnumpos : 0 < q⁻¹ - q := by
    have : q < q⁻¹ := hq1.trans (one_lt_inv_q hq hq1)
    linarith
  have hratio : Tendsto (fun u : ℝ ↦ (u - q) * (1 - q * u)⁻¹)
      (𝓝[<] (q⁻¹)) atTop :=
    hnum.pos_mul_atTop hnumpos hden.inv_tendsto_nhdsGT_zero
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [abs_one_sub_q_mul_of_lt_inv hq hu, div_eq_mul_inv]
theorem tendsto_exteriorFunction_inner_at_inv {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    Tendsto (exteriorFunction q) (𝓝[<] (q⁻¹)) atTop := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs.le
  have hlogratio : Tendsto
      (fun u : ℝ ↦ Real.log ((u - q) / |1 - q * u|)) (𝓝[<] (q⁻¹)) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inner_ratio_at_inv hq hq1)
  have hmain : Tendsto
      (fun u : ℝ ↦ A q * Real.log ((u - q) / |1 - q * u|))
      (𝓝[<] (q⁻¹)) atTop := hlogratio.const_mul_atTop hA
  have hU : Tendsto (fun u : ℝ ↦ u) (𝓝[<] (q⁻¹)) (𝓝 q⁻¹) :=
    tendsto_id.mono_left inf_le_left
  have hlogu : Tendsto (fun u : ℝ ↦ Real.log u) (𝓝[<] (q⁻¹))
      (𝓝 (Real.log q⁻¹)) := hU.log (inv_ne_zero hq.ne')
  simpa [exteriorFunction, sub_eq_add_neg] using! hmain.atTop_add hlogu.neg
theorem tendsto_outer_ratio_atTop {q : ℝ} (hq : 0 < q) :
    Tendsto (fun u : ℝ ↦ (u - q) / |1 - q * u|) atTop (𝓝 q⁻¹) := by
  have hInv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun u : ℝ ↦ 1 - q * u⁻¹) atTop (𝓝 1) := by
    simpa using! (hInv.const_mul q).const_sub 1
  have hden : Tendsto (fun u : ℝ ↦ q - u⁻¹) atTop (𝓝 q) := by
    simpa using! hInv.const_sub q
  have hratio : Tendsto (fun u : ℝ ↦ (1 - q * u⁻¹) / (q - u⁻¹))
      atTop (𝓝 (1 / q)) := hnum.div hden hq.ne'
  have hratio' : Tendsto (fun u : ℝ ↦ (1 - q * u⁻¹) / (q - u⁻¹))
      atTop (𝓝 q⁻¹) := by simpa [one_div] using! hratio
  refine hratio'.congr' ?_
  filter_upwards [eventually_gt_atTop q⁻¹] with u hu
  have hu0 : u ≠ 0 := ((inv_pos.mpr hq).trans hu).ne'
  rw [abs_one_sub_q_mul_of_inv_lt hq hu]
  field_simp [hu0, hq.ne']
theorem tendsto_exteriorFunction_outer_atTop {q : ℝ}
    (hq : 0 < q) :
    Tendsto (exteriorFunction q) atTop atBot := by
  have hratio := tendsto_outer_ratio_atTop hq
  have hlogratio : Tendsto
      (fun u : ℝ ↦ Real.log ((u - q) / |1 - q * u|)) atTop
      (𝓝 (Real.log q⁻¹)) := hratio.log (inv_ne_zero hq.ne')
  have hmain : Tendsto
      (fun u : ℝ ↦ A q * Real.log ((u - q) / |1 - q * u|)) atTop
      (𝓝 (A q * Real.log q⁻¹)) := hlogratio.const_mul (A q)
  have hneglog : Tendsto (fun u : ℝ ↦ -Real.log u) atTop atBot :=
    tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop
  simpa [exteriorFunction, sub_eq_add_neg] using! hmain.add_atBot hneglog
theorem exists_outer_point_exteriorFunction_pos {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) :
    ∃ u : ℝ, q⁻¹ < u ∧ 0 < exteriorFunction q u := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs
  have hd : 0 < 1 - q ^ 2 := by nlinarith
  let C : ℝ := Real.exp (Real.log (2 / q) / A q)
  have hC : 0 < C := Real.exp_pos _
  let e : ℝ := (1 - q ^ 2) / (2 * q * C + (1 - q ^ 2))
  have hden : 0 < 2 * q * C + (1 - q ^ 2) := by positivity
  have he : 0 < e := by
    dsimp [e]
    positivity
  have he1 : e < 1 := by
    dsimp [e]
    rw [div_lt_one hden]
    nlinarith [mul_pos hq hC]
  let u : ℝ := (1 + e) / q
  have huq : q⁻¹ < u := by
    dsimp [u]
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr hq]
  have hu_two : u < 2 / q := by
    dsimp [u]
    exact (div_lt_div_iff_of_pos_right hq).2 (by linarith)
  have hu : 0 < u := (inv_pos.mpr hq).trans huq
  have htwo : 0 < 2 / q := div_pos (by norm_num) hq
  have hqu : q * u - 1 = e := by
    dsimp [u]
    field_simp [hq.ne']
    ring
  have hu_sub : u - q = (1 - q ^ 2 + e) / q := by
    dsimp [u]
    field_simp [hq.ne']
    ring
  have hratio : C < (u - q) / |1 - q * u| := by
    rw [abs_one_sub_q_mul_of_inv_lt hq huq, hqu, hu_sub]
    rw [lt_div_iff₀ he]
    rw [lt_div_iff₀ hq]
    dsimp [e]
    field_simp [hden.ne']
    nlinarith [mul_pos hq hC, mul_pos hq hd, mul_pos hC hd]
  have hratio_pos : 0 < (u - q) / |1 - q * u| := hC.trans hratio
  have hlogratio : Real.log C < Real.log ((u - q) / |1 - q * u|) :=
    Real.strictMonoOn_log hC hratio_pos hratio
  have hlogC : Real.log C = Real.log (2 / q) / A q := by
    dsimp [C]
    rw [Real.log_exp]
  have hmain : Real.log (2 / q) <
      A q * Real.log ((u - q) / |1 - q * u|) := by
    calc
      Real.log (2 / q) = A q * (Real.log (2 / q) / A q) := by
        field_simp [hA.ne']
      _ = A q * Real.log C := by rw [hlogC]
      _ < A q * Real.log ((u - q) / |1 - q * u|) :=
        mul_lt_mul_of_pos_left hlogratio hA
  have hlogu : Real.log u < Real.log (2 / q) :=
    Real.strictMonoOn_log hu htwo hu_two
  refine ⟨u, huq, ?_⟩
  rw [exteriorFunction]
  linarith
theorem exists_outer_point_exteriorFunction_neg {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) :
    ∃ u : ℝ, q⁻¹ < u ∧ exteriorFunction q u < 0 := by
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs
  have hA : 0 < A q := A_pos_of_pos_le_qSoft hq hqs
  let C : ℝ := 2 / q
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hC1 : 1 < C := by
    dsimp [C]
    rw [lt_div_iff₀ hq]
    linarith
  have hlogC : 0 < Real.log C := Real.log_pos hC1
  let T : ℝ := A q * Real.log C + 1
  have hT : 0 < T := by
    dsimp [T]
    positivity
  let u : ℝ := C * Real.exp T
  have hexp1 : 1 < Real.exp T := Real.one_lt_exp_iff.2 hT
  have hCu : C < u := by
    dsimp [u]
    nlinarith [mul_pos hC (sub_pos.mpr hexp1)]
  have hinvC : q⁻¹ < C := by
    dsimp [C]
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr hq]
  have huq : q⁻¹ < u := hinvC.trans hCu
  have hu : 0 < u := hC.trans hCu
  have hqu : 0 < q * u - 1 := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have huqpos : 0 < u - q := by
    have hqinv : q < q⁻¹ := hq1.trans (one_lt_inv_q hq hq1)
    linarith
  have hratio_pos : 0 < (u - q) / |1 - q * u| := by
    rw [abs_one_sub_q_mul_of_inv_lt hq huq]
    exact div_pos huqpos hqu
  have hratio : (u - q) / |1 - q * u| < C := by
    rw [abs_one_sub_q_mul_of_inv_lt hq huq]
    rw [div_lt_iff₀ hqu]
    dsimp [C] at hCu ⊢
    have hCu_mul : 2 < u * q := (div_lt_iff₀ hq).1 hCu
    rw [div_mul_eq_mul_div, lt_div_iff₀ hq]
    nlinarith [sq_pos_of_pos hq]
  have hlogratio : Real.log ((u - q) / |1 - q * u|) < Real.log C :=
    Real.strictMonoOn_log hratio_pos hC hratio
  have hlogu : Real.log u = Real.log C + T := by
    dsimp [u]
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero T), Real.log_exp]
  refine ⟨u, huq, ?_⟩
  rw [exteriorFunction, hlogu]
  have hmul := mul_lt_mul_of_pos_left hlogratio hA
  dsimp [T]
  linarith
theorem existsUnique_exteriorFunction_outer_root {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) :
    ∃! u : ℝ, q⁻¹ < u ∧ exteriorFunction q u = 0 := by
  obtain ⟨a, haq, ha⟩ := exists_outer_point_exteriorFunction_pos hq hqs
  obtain ⟨b, hbq, hb⟩ := exists_outer_point_exteriorFunction_neg hq hqs
  have hab : a < b := by
    by_contra hn
    have hba : b ≤ a := le_of_not_gt hn
    rcases hba.eq_or_lt with rfl | hba
    · linarith
    · have hanti := exteriorFunction_strictAntiOn_outer hq hqs hbq haq hba
      linarith
  have hcont : ContinuousOn (exteriorFunction q) (Icc a b) :=
    (exteriorFunction_continuousOn_outer hq hqs).mono fun u hu ↦ haq.trans_le hu.1
  have hzero : (0 : ℝ) ∈ Icc (exteriorFunction q b) (exteriorFunction q a) :=
    ⟨hb.le, ha.le⟩
  obtain ⟨u, huab, hu0⟩ := intermediate_value_Icc' hab.le hcont hzero
  have huq : q⁻¹ < u := haq.trans_le huab.1
  refine ⟨u, ⟨huq, hu0⟩, ?_⟩
  intro v hv
  exact ((exteriorFunction_strictAntiOn_outer hq hqs).injOn huq hv.1
    (hu0.trans hv.2.symm)).symm
theorem existsUnique_exteriorEquation_outer {q : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) :
    ∃! u : ℝ, q⁻¹ < u ∧ exteriorEquation q u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_exteriorFunction_outer_root hq hqs
  refine ⟨u, ⟨hu.1, exteriorEquation_iff_exteriorFunction_eq_zero.2 hu.2⟩, ?_⟩
  intro v hv
  exact huniq v ⟨hv.1, exteriorEquation_iff_exteriorFunction_eq_zero.1 hv.2⟩
theorem uMinus_eq_outer_root {q r : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft)
    (hr : q⁻¹ < r ∧ exteriorEquation q r) :
    uMinus q = r := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_exteriorEquation_outer hq hqs
  have hur : u = r := (huniq r hr).symm
  subst r
  have hset : {v : ℝ | q⁻¹ < v ∧ exteriorEquation q v} = {u} := by
    ext v
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · exact huniq v
    · rintro rfl
      exact hu
  rw [uMinus, hset, csInf_singleton]
theorem uMinus_spec {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    q⁻¹ < uMinus q ∧ exteriorEquation q (uMinus q) := by
  obtain ⟨r, hr, _⟩ := existsUnique_exteriorEquation_outer hq hqs
  rwa [uMinus_eq_outer_root hq hqs hr]
theorem exteriorEquation_outer_iff_eq_uMinus {q u : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) (hu : q⁻¹ < u) :
    exteriorEquation q u ↔ u = uMinus q := by
  constructor
  · intro heq
    exact (uMinus_eq_outer_root hq hqs ⟨hu, heq⟩).symm
  · rintro rfl
    exact (uMinus_spec hq hqs).2
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
theorem mainTheorem_exterior_clause :
    ∀ q ∈ Ioc (0 : ℝ) qSoft,
      (∃! u : ℝ, q⁻¹ < u ∧ exteriorEquation q u) ∧
      (q = qSoft → uPlus q = 1) ∧
      (q < qSoft →
        ∃! u : ℝ, 1 < u ∧ u < q⁻¹ ∧ exteriorEquation q u) := by
  intro q hq
  refine ⟨existsUnique_exteriorEquation_outer hq.1 hq.2, ?_, ?_⟩
  · intro h
    subst q
    exact uPlus_qSoft
  · intro hlt
    exact existsUnique_exteriorEquation_inner hq.1 hlt
end
end Erdos1038
end
section
open Set Filter
open scoped Topology ContDiff
namespace Erdos1038
noncomputable section
def innerResidual (p : ℝ × ℝ) : ℝ :=
  A p.1 * Real.log ((p.2 - p.1) / (1 - p.1 * p.2)) - Real.log p.2
def outerResidual (p : ℝ × ℝ) : ℝ :=
  A p.1 * Real.log ((p.2 - p.1) / (p.1 * p.2 - 1)) - Real.log p.2
theorem innerResidual_eq_exteriorFunction {q u : ℝ}
    (hq : 0 < q) (huq : u < q⁻¹) :
    innerResidual (q, u) = exteriorFunction q u := by
  rw [innerResidual, exteriorFunction, abs_one_sub_q_mul_of_lt_inv hq huq]
theorem outerResidual_eq_exteriorFunction {q u : ℝ}
    (hq : 0 < q) (huq : q⁻¹ < u) :
    outerResidual (q, u) = exteriorFunction q u := by
  rw [outerResidual, exteriorFunction, abs_one_sub_q_mul_of_inv_lt hq huq]
theorem contDiffAt_H {q : ℝ} (hq : q ≠ -1) : ContDiffAt ℝ ⊤ H q := by
  unfold H
  have hden : (1 + q) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h
    apply hq
    linarith
  exact (contDiffAt_const.mul contDiffAt_id).div
    ((contDiffAt_const.add contDiffAt_id).pow 2) hden
theorem contDiffAt_A {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ContDiffAt ℝ ⊤ A q := by
  have hq0 : q ≠ 0 := hq.ne'
  have hqneg : q ≠ -1 := by linarith
  have hH : H q ≠ 0 := (H_pos hq).ne'
  have hlog : Real.log q ≠ 0 := log_q_ne_zero hq hq1
  unfold A
  exact ((contDiffAt_H hqneg).log hH).div (contDiffAt_id.log hq0) hlog
theorem contDiffAt_innerResidual {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 0 < u)
    (hqu : q < u) (huq : u < q⁻¹) :
    ContDiffAt ℝ ⊤ innerResidual (q, u) := by
  have hden : 1 - q * u ≠ 0 := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have hnum : u - q ≠ 0 := (sub_pos.mpr hqu).ne'
  have harg : (u - q) / (1 - q * u) ≠ 0 := div_ne_zero hnum hden
  have hA : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ A p.1) (q, u) :=
    ContDiffAt.comp (f := fun p : ℝ × ℝ ↦ p.1) (g := A)
      (q, u) (contDiffAt_A hq hq1) contDiffAt_fst
  have hnumcd : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 - p.1) (q, u) :=
    contDiffAt_snd.sub contDiffAt_fst
  have hdencd : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 - p.1 * p.2) (q, u) :=
    contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd)
  have hlogarg : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ Real.log ((p.2 - p.1) / (1 - p.1 * p.2))) (q, u) :=
    (hnumcd.div hdencd hden).log harg
  have hlogu : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.log p.2) (q, u) :=
    contDiffAt_snd.log hu.ne'
  exact hA.mul hlogarg |>.sub hlogu
theorem contDiffAt_outerResidual {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (huq : q⁻¹ < u) :
    ContDiffAt ℝ ⊤ outerResidual (q, u) := by
  have hu : 0 < u := (inv_pos.mpr hq).trans huq
  have hden : q * u - 1 ≠ 0 := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have hqinv : q < q⁻¹ := hq1.trans (one_lt_inv_q hq hq1)
  have hnum : u - q ≠ 0 := (sub_pos.mpr (hqinv.trans huq)).ne'
  have harg : (u - q) / (q * u - 1) ≠ 0 := div_ne_zero hnum hden
  have hA : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ A p.1) (q, u) :=
    ContDiffAt.comp (f := fun p : ℝ × ℝ ↦ p.1) (g := A)
      (q, u) (contDiffAt_A hq hq1) contDiffAt_fst
  have hnumcd : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 - p.1) (q, u) :=
    contDiffAt_snd.sub contDiffAt_fst
  have hdencd : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 * p.2 - 1) (q, u) :=
    (contDiffAt_fst.mul contDiffAt_snd).sub contDiffAt_const
  have hlogarg : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ Real.log ((p.2 - p.1) / (p.1 * p.2 - 1))) (q, u) :=
    (hnumcd.div hdencd hden).log harg
  have hlogu : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.log p.2) (q, u) :=
    contDiffAt_snd.log hu.ne'
  exact hA.mul hlogarg |>.sub hlogu
structure ScalarImplicitData (f : ℝ × ℝ → ℝ) (f' : ℝ × ℝ →L[ℝ] ℝ)
    (u : ℝ × ℝ) : Prop where
  hasFDerivAt : HasFDerivAt f f' u
  contDiffAt : ContDiffAt ℝ ⊤ f u
  bijective : Function.Bijective (f'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))
  ne_zero : (⊤ : ℕ∞ω) ≠ 0
namespace ScalarImplicitData
variable {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {u : ℝ × ℝ}
theorem invertible (h : ScalarImplicitData f f' u) :
    ((fderiv ℝ f u).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
  rw [h.hasFDerivAt.fderiv]
  exact ⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr h.bijective.1)
    (LinearMap.range_eq_top.mpr h.bijective.2), rfl⟩
noncomputable def implicitFunction (h : ScalarImplicitData f f' u) : ℝ → ℝ :=
  h.contDiffAt.implicitFunction h.ne_zero h.invertible
theorem eventually_implicitFunction_apply_eq (h : ScalarImplicitData f f' u) :
    ∀ᶠ v in 𝓝 u, f v = f u ↔ h.implicitFunction v.1 = v.2 :=
  h.contDiffAt.eventually_apply_eq_iff_implicitFunction h.ne_zero h.invertible
theorem contDiffAt_implicitFunction (h : ScalarImplicitData f f' u) :
    ContDiffAt ℝ ⊤ h.implicitFunction u.1 :=
  h.contDiffAt.contDiffAt_implicitFunction h.ne_zero h.invertible
theorem apply_implicitFunction (h : ScalarImplicitData f f' u) :
    ∀ᶠ x in 𝓝 u.1, f (x, h.implicitFunction x) = f u :=
  h.contDiffAt.eventually_apply_implicitFunction h.ne_zero h.invertible
end ScalarImplicitData
theorem isContDiffImplicitAt_of_slice_deriv
    {f : ℝ × ℝ → ℝ} {q u Fu : ℝ}
    (hf : ContDiffAt ℝ ⊤ f (q, u))
    (hslice : HasDerivAt (fun v : ℝ ↦ f (q, v)) Fu u)
    (hFu : Fu ≠ 0) :
    ScalarImplicitData f (fderiv ℝ f (q, u)) (q, u) := by
  have hfd : HasFDerivAt f (fderiv ℝ f (q, u)) (q, u) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hembed : HasDerivAt (fun v : ℝ ↦ (q, v)) (0, 1) u :=
    (hasDerivAt_const u q).prodMk (hasDerivAt_id u)
  have hslice' : HasDerivAt (fun v : ℝ ↦ f (q, v))
      ((fderiv ℝ f (q, u)) (0, 1)) u := by
    convert! hfd.comp_hasDerivAt u hembed using 1
  have heval : (fderiv ℝ f (q, u)) (0, 1) = Fu := hslice'.unique hslice
  let L : ℝ →L[ℝ] ℝ :=
    (fderiv ℝ f (q, u)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hL (x : ℝ) : L x = x * Fu := by
    calc
      L x = (fderiv ℝ f (q, u)) (0, x) := by
        simp [L, ContinuousLinearMap.inr_apply]
      _ = (fderiv ℝ f (q, u)) (x • (0, 1)) := by
        congr 1
        ext <;> simp
      _ = x • (fderiv ℝ f (q, u)) (0, 1) :=
        (fderiv ℝ f (q, u)).map_smul x (0, 1)
      _ = x * Fu := by rw [heval]; simp [smul_eq_mul]
  refine ⟨hfd, hf, ?_, by simp⟩
  constructor
  · intro x y hxy
    rw [hL, hL] at hxy
    exact mul_right_cancel₀ hFu hxy
  · intro y
    refine ⟨y / Fu, ?_⟩
    rw [hL]
    exact div_mul_cancel₀ y hFu
def innerPartialU (q u : ℝ) : ℝ :=
  innerNumerator q u / (u * (u - q) * (1 - q * u))
def outerPartialU (q u : ℝ) : ℝ :=
  -A q * (1 - q ^ 2) / ((u - q) * (q * u - 1)) - 1 / u
def innerPartialQ (q u : ℝ) : ℝ := deriv (fun r : ℝ ↦ innerResidual (r, u)) q
def outerPartialQ (q u : ℝ) : ℝ := deriv (fun r : ℝ ↦ outerResidual (r, u)) q
theorem hasDerivAt_innerResidual_right {q u : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hqu : q < u) (huq : u < q⁻¹) :
    HasDerivAt (fun v : ℝ ↦ innerResidual (q, v)) (innerPartialU q u) u := by
  have hext := hasDerivAt_exteriorFunction_inner hq hu hqu huq
  have heq : (fun v : ℝ ↦ innerResidual (q, v)) =ᶠ[𝓝 u] exteriorFunction q := by
    filter_upwards [Iio_mem_nhds huq] with v hv
    exact innerResidual_eq_exteriorFunction hq hv
  exact hext.congr_of_eventuallyEq heq
theorem hasDerivAt_outerResidual_right {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (huq : q⁻¹ < u) :
    HasDerivAt (fun v : ℝ ↦ outerResidual (q, v)) (outerPartialU q u) u := by
  have hext := hasDerivAt_exteriorFunction_outer hq hq1 huq
  have heq : (fun v : ℝ ↦ outerResidual (q, v)) =ᶠ[𝓝 u] exteriorFunction q := by
    filter_upwards [Ioi_mem_nhds huq] with v hv
    exact outerResidual_eq_exteriorFunction hq hv
  exact hext.congr_of_eventuallyEq heq
theorem innerCritical_lt_uPlus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    innerCritical q < uPlus q := by
  have hup := uPlus_spec hq hqs
  by_contra hn
  have hle : uPlus q ≤ innerCritical q := le_of_not_gt hn
  have hanti := exteriorFunction_strictAntiOn_one_critical hq hqs
    (by exact ⟨le_rfl, (innerCritical_gt_one hq hqs).le⟩)
    (by exact ⟨hup.1.le, hle⟩) hup.1
  rw [exteriorFunction_one (q_lt_one_of_pos_le_qSoft hq hqs.le)] at hanti
  have hzero := exteriorEquation_iff_exteriorFunction_eq_zero.1 hup.2.2
  linarith
theorem innerPartialU_uPlus_pos {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < innerPartialU q (uPlus q) := by
  have hup := uPlus_spec hq hqs
  have hderiv := exteriorFunction_inner_deriv_pos_after_critical hq hqs
    (innerCritical_lt_uPlus hq hqs) hup.2.1
  rw [(hasDerivAt_exteriorFunction_inner hq
    ((by norm_num : (0 : ℝ) < 1).trans hup.1)
    ((q_lt_one_of_pos_le_qSoft hq hqs.le).trans hup.1) hup.2.1).deriv] at hderiv
  exact hderiv
theorem outerPartialU_uMinus_neg {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    outerPartialU q (uMinus q) < 0 := by
  have hum := uMinus_spec hq hqs
  have hderiv := exteriorFunction_outer_deriv_neg hq hqs hum.1
  rw [(hasDerivAt_exteriorFunction_outer hq
    (q_lt_one_of_pos_le_qSoft hq hqs) hum.1).deriv] at hderiv
  exact hderiv
theorem innerImplicitData {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    ScalarImplicitData innerResidual
      (fderiv ℝ innerResidual (q, uPlus q)) (q, uPlus q) := by
  have hup := uPlus_spec hq hqs
  apply isContDiffImplicitAt_of_slice_deriv
  · exact contDiffAt_innerResidual hq (q_lt_one_of_pos_le_qSoft hq hqs.le)
      ((by norm_num : (0 : ℝ) < 1).trans hup.1)
      ((q_lt_one_of_pos_le_qSoft hq hqs.le).trans hup.1) hup.2.1
  · exact hasDerivAt_innerResidual_right hq
      ((by norm_num : (0 : ℝ) < 1).trans hup.1)
      ((q_lt_one_of_pos_le_qSoft hq hqs.le).trans hup.1) hup.2.1
  · exact (innerPartialU_uPlus_pos hq hqs).ne'
theorem outerImplicitData {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    ScalarImplicitData outerResidual
      (fderiv ℝ outerResidual (q, uMinus q)) (q, uMinus q) := by
  have hum := uMinus_spec hq hqs
  apply isContDiffImplicitAt_of_slice_deriv
  · exact contDiffAt_outerResidual hq (q_lt_one_of_pos_le_qSoft hq hqs) hum.1
  · exact hasDerivAt_outerResidual_right hq (q_lt_one_of_pos_le_qSoft hq hqs) hum.1
  · exact (outerPartialU_uMinus_neg hq hqs).ne
theorem uPlus_eventuallyEq_implicitFunction {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    uPlus =ᶠ[𝓝 q] (innerImplicitData hq hqs).implicitFunction := by
  let h := innerImplicitData hq hqs
  let φ : ℝ → ℝ := h.implicitFunction
  have hup := uPlus_spec hq hqs
  have hbase : innerResidual (q, uPlus q) = 0 := by
    rw [innerResidual_eq_exteriorFunction hq hup.2.1]
    exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hup.2.2
  have hφq : φ q = uPlus q := by
    exact h.eventually_implicitFunction_apply_eq.self_of_nhds.mp rfl
  have hφcont : ContinuousAt φ q := h.contDiffAt_implicitFunction.continuousAt
  have hφgt : ∀ᶠ r in 𝓝 q, 1 < φ r := by
    apply hφcont.eventually
    rw [hφq]
    exact Ioi_mem_nhds hup.1
  have hqmul : q * uPlus q < 1 := by
    have hmul := mul_lt_mul_of_pos_left hup.2.1 hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    exact hmul
  have hmulcont : ContinuousAt (fun r : ℝ ↦ r * φ r) q :=
    continuousAt_id.mul hφcont
  have hmul : ∀ᶠ r in 𝓝 q, r * φ r < 1 := by
    have hnh : Iio (1 : ℝ) ∈ 𝓝 (q * φ q) := by
      rw [hφq]
      exact Iio_mem_nhds hqmul
    exact hmulcont.eventually hnh
  have heq : ∀ᶠ r in 𝓝 q, innerResidual (r, φ r) = 0 := by
    filter_upwards [h.apply_implicitFunction] with r hr
    rwa [hbase] at hr
  filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs, hφgt, hmul, heq] with
    r hr0 hrs hφ1 hrmul hres
  have hφinv : φ r < r⁻¹ := by
    rw [← one_div]
    rw [lt_div_iff₀ hr0]
    nlinarith
  have hext : exteriorFunction r (φ r) = 0 := by
    rw [← innerResidual_eq_exteriorFunction hr0 hφinv]
    exact hres
  have hroot : exteriorEquation r (φ r) :=
    exteriorEquation_iff_exteriorFunction_eq_zero.2 hext
  exact (exteriorEquation_inner_iff_eq_uPlus hr0 hrs hφ1 hφinv).1 hroot |>.symm
theorem uMinus_eventuallyEq_implicitFunction {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    uMinus =ᶠ[𝓝 q] (outerImplicitData hq hqs.le).implicitFunction := by
  let h := outerImplicitData hq hqs.le
  let φ : ℝ → ℝ := h.implicitFunction
  have hum := uMinus_spec hq hqs.le
  have hbase : outerResidual (q, uMinus q) = 0 := by
    rw [outerResidual_eq_exteriorFunction hq hum.1]
    exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hum.2
  have hφq : φ q = uMinus q := by
    exact h.eventually_implicitFunction_apply_eq.self_of_nhds.mp rfl
  have hφcont : ContinuousAt φ q := h.contDiffAt_implicitFunction.continuousAt
  have hqmul : 1 < q * uMinus q := by
    have hmul := mul_lt_mul_of_pos_left hum.1 hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    exact hmul
  have hmulcont : ContinuousAt (fun r : ℝ ↦ r * φ r) q :=
    continuousAt_id.mul hφcont
  have hmul : ∀ᶠ r in 𝓝 q, 1 < r * φ r := by
    have hnh : Ioi (1 : ℝ) ∈ 𝓝 (q * φ q) := by
      rw [hφq]
      exact Ioi_mem_nhds hqmul
    exact hmulcont.eventually hnh
  have heq : ∀ᶠ r in 𝓝 q, outerResidual (r, φ r) = 0 := by
    filter_upwards [h.apply_implicitFunction] with r hr
    rwa [hbase] at hr
  filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs, hmul, heq] with
    r hr0 hrs hrmul hres
  have hinvφ : r⁻¹ < φ r := by
    rw [← one_div]
    rw [div_lt_iff₀ hr0]
    nlinarith
  have hext : exteriorFunction r (φ r) = 0 := by
    rw [← outerResidual_eq_exteriorFunction hr0 hinvφ]
    exact hres
  have hroot : exteriorEquation r (φ r) :=
    exteriorEquation_iff_exteriorFunction_eq_zero.2 hext
  exact (exteriorEquation_outer_iff_eq_uMinus hr0 hrs.le hinvφ).1 hroot |>.symm
theorem differentiableAt_uPlus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    DifferentiableAt ℝ uPlus q := by
  let h := innerImplicitData hq hqs
  have hdiff : DifferentiableAt ℝ h.implicitFunction q :=
    h.contDiffAt_implicitFunction.differentiableAt (by simp)
  exact hdiff.congr_of_eventuallyEq (uPlus_eventuallyEq_implicitFunction hq hqs)
theorem differentiableAt_uMinus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    DifferentiableAt ℝ uMinus q := by
  let h := outerImplicitData hq hqs.le
  have hdiff : DifferentiableAt ℝ h.implicitFunction q :=
    h.contDiffAt_implicitFunction.differentiableAt (by simp)
  exact hdiff.congr_of_eventuallyEq (uMinus_eventuallyEq_implicitFunction hq hqs)
theorem continuousAt_uPlus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    ContinuousAt uPlus q := (differentiableAt_uPlus hq hqs).continuousAt
theorem continuousAt_uMinus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    ContinuousAt uMinus q := (differentiableAt_uMinus hq hqs).continuousAt
theorem implicit_derivative_eq
    {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ}
    {q u Fq Fu g' : ℝ}
    (hf : HasFDerivAt f f' (q, u))
    (hqx : HasDerivAt (fun r : ℝ ↦ f (r, u)) Fq q)
    (huy : HasDerivAt (fun v : ℝ ↦ f (q, v)) Fu u)
    (hg : HasDerivAt g g' q) (hgu : g q = u)
    (heq : (fun r : ℝ ↦ f (r, g r)) =ᶠ[𝓝 q] fun _ ↦ f (q, u))
    (hFu : Fu ≠ 0) :
    g' = -Fq / Fu := by
  have hxembed : HasDerivAt (fun r : ℝ ↦ (r, u)) (1, 0) q :=
    (hasDerivAt_id q).prodMk (hasDerivAt_const q u)
  have hyembed : HasDerivAt (fun v : ℝ ↦ (q, v)) (0, 1) u :=
    (hasDerivAt_const u q).prodMk (hasDerivAt_id u)
  have hqx' : HasDerivAt (fun r : ℝ ↦ f (r, u)) (f' (1, 0)) q := by
    convert! hf.comp_hasDerivAt q hxembed using 1
  have huy' : HasDerivAt (fun v : ℝ ↦ f (q, v)) (f' (0, 1)) u := by
    convert! hf.comp_hasDerivAt u hyembed using 1
  have hfx : f' (1, 0) = Fq := hqx'.unique hqx
  have hfy : f' (0, 1) = Fu := huy'.unique huy
  have hpair : HasDerivAt (fun r : ℝ ↦ (r, g r)) (1, g') q :=
    (hasDerivAt_id q).prodMk hg
  have hcomp : HasDerivAt (fun r : ℝ ↦ f (r, g r)) (f' (1, g')) q := by
    convert! hf.comp_hasDerivAt_of_eq q hpair (by simp [hgu]) using 1
  have hconst : HasDerivAt (fun r : ℝ ↦ f (r, g r)) 0 q :=
    (hasDerivAt_const q (f (q, u))).congr_of_eventuallyEq heq
  have htotal : f' (1, g') = 0 := hcomp.unique hconst
  have hsplit : f' (1, g') = Fq + g' * Fu := by
    calc
      f' (1, g') = f' ((1, 0) + g' • (0, 1)) := by
        congr 1
        ext <;> simp [smul_eq_mul]
      _ = f' (1, 0) + g' • f' (0, 1) := by rw [map_add, map_smul]
      _ = Fq + g' * Fu := by rw [hfx, hfy]; simp [smul_eq_mul]
  rw [hsplit] at htotal
  apply (eq_div_iff hFu).2
  nlinarith
theorem hasDerivAt_innerResidual_left {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 0 < u)
    (hqu : q < u) (huq : u < q⁻¹) :
    HasDerivAt (fun r : ℝ ↦ innerResidual (r, u)) (innerPartialQ q u) q := by
  have hbase : ContDiffAt ℝ ⊤ innerResidual (q, u) :=
    contDiffAt_innerResidual hq hq1 hu hqu huq
  have hembed : ContDiffAt ℝ ⊤ (fun r : ℝ ↦ (r, u)) q :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcd : ContDiffAt ℝ ⊤ (fun r : ℝ ↦ innerResidual (r, u)) q :=
    ContDiffAt.comp (𝕜 := ℝ) (n := ⊤)
      (f := fun r : ℝ ↦ (r, u)) (g := innerResidual) q hbase hembed
  exact hcd.differentiableAt (by simp) |>.hasDerivAt
theorem hasDerivAt_outerResidual_left {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (huq : q⁻¹ < u) :
    HasDerivAt (fun r : ℝ ↦ outerResidual (r, u)) (outerPartialQ q u) q := by
  have hbase : ContDiffAt ℝ ⊤ outerResidual (q, u) :=
    contDiffAt_outerResidual hq hq1 huq
  have hembed : ContDiffAt ℝ ⊤ (fun r : ℝ ↦ (r, u)) q :=
    contDiffAt_id.prodMk contDiffAt_const
  have hcd : ContDiffAt ℝ ⊤ (fun r : ℝ ↦ outerResidual (r, u)) q :=
    ContDiffAt.comp (𝕜 := ℝ) (n := ⊤)
      (f := fun r : ℝ ↦ (r, u)) (g := outerResidual) q hbase hembed
  exact hcd.differentiableAt (by simp) |>.hasDerivAt
theorem innerResidual_uPlus_eventually_zero {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ∀ᶠ r in 𝓝 q, innerResidual (r, uPlus r) = 0 := by
  filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs] with r hr hrs
  have hur := uPlus_spec hr hrs
  rw [innerResidual_eq_exteriorFunction hr hur.2.1]
  exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hur.2.2
theorem outerResidual_uMinus_eventually_zero {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    ∀ᶠ r in 𝓝 q, outerResidual (r, uMinus r) = 0 := by
  filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs] with r hr hrs
  have hur := uMinus_spec hr hrs.le
  rw [outerResidual_eq_exteriorFunction hr hur.1]
  exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hur.2
theorem hasDerivAt_uPlus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt uPlus
      (-innerPartialQ q (uPlus q) / innerPartialU q (uPlus q)) q := by
  have hup := uPlus_spec hq hqs
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hu : 0 < uPlus q := (by norm_num : (0 : ℝ) < 1).trans hup.1
  have hqu : q < uPlus q := hq1.trans hup.1
  have hf : HasFDerivAt innerResidual (fderiv ℝ innerResidual (q, uPlus q))
      (q, uPlus q) :=
    ((contDiffAt_innerResidual hq hq1 hu hqu hup.2.1).differentiableAt (by simp)).hasFDerivAt
  have hqx := hasDerivAt_innerResidual_left hq hq1 hu hqu hup.2.1
  have huy := hasDerivAt_innerResidual_right hq hu hqu hup.2.1
  have hg := (differentiableAt_uPlus hq hqs).hasDerivAt
  have hbase : innerResidual (q, uPlus q) = 0 :=
    (innerResidual_uPlus_eventually_zero hq hqs).self_of_nhds
  have heq : (fun r : ℝ ↦ innerResidual (r, uPlus r)) =ᶠ[𝓝 q]
      fun _ ↦ innerResidual (q, uPlus q) := by
    filter_upwards [innerResidual_uPlus_eventually_zero hq hqs] with r hr
    rw [hr, hbase]
  have hderiv := implicit_derivative_eq hf hqx huy hg rfl heq
    (innerPartialU_uPlus_pos hq hqs).ne'
  rwa [hderiv] at hg
theorem hasDerivAt_uMinus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt uMinus
      (-outerPartialQ q (uMinus q) / outerPartialU q (uMinus q)) q := by
  have hum := uMinus_spec hq hqs.le
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hf : HasFDerivAt outerResidual (fderiv ℝ outerResidual (q, uMinus q))
      (q, uMinus q) :=
    ((contDiffAt_outerResidual hq hq1 hum.1).differentiableAt (by simp)).hasFDerivAt
  have hqx := hasDerivAt_outerResidual_left hq hq1 hum.1
  have huy := hasDerivAt_outerResidual_right hq hq1 hum.1
  have hg := (differentiableAt_uMinus hq hqs).hasDerivAt
  have hbase : outerResidual (q, uMinus q) = 0 :=
    (outerResidual_uMinus_eventually_zero hq hqs).self_of_nhds
  have heq : (fun r : ℝ ↦ outerResidual (r, uMinus r)) =ᶠ[𝓝 q]
      fun _ ↦ outerResidual (q, uMinus q) := by
    filter_upwards [outerResidual_uMinus_eventually_zero hq hqs] with r hr
    rw [hr, hbase]
  have hderiv := implicit_derivative_eq hf hqx huy hg rfl heq
    (outerPartialU_uMinus_neg hq hqs.le).ne
  rwa [hderiv] at hg
def Hprime (q : ℝ) : ℝ := 2 * (1 - q) / (1 + q) ^ 3
def reciprocalSum (u : ℝ) : ℝ := u + u⁻¹
def uPlusSlope (q : ℝ) : ℝ :=
  -innerPartialQ q (uPlus q) / innerPartialU q (uPlus q)
def uMinusSlope (q : ℝ) : ℝ :=
  -outerPartialQ q (uMinus q) / outerPartialU q (uMinus q)
def LambdaDerivative (q : ℝ) : ℝ :=
  Hprime q * (reciprocalSum (uMinus q) - reciprocalSum (uPlus q)) +
    H q * ((1 - (uMinus q)⁻¹ ^ 2) * uMinusSlope q -
      (1 - (uPlus q)⁻¹ ^ 2) * uPlusSlope q)
theorem hasDerivAt_H {q : ℝ} (hq : q ≠ -1) : HasDerivAt H (Hprime q) q := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 q := by
    simpa using! (hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_id q)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + q)) q := by
    convert! hadd.pow 2 using 1
    all_goals ring
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 q := by
    simpa using! (hasDerivAt_id q).const_mul 2
  unfold H Hprime
  convert! hnum.div hpow (pow_ne_zero 2 hden) using 1
  field_simp [hden]
  ring
def Aprime (q : ℝ) : ℝ :=
  ((Hprime q / H q) * Real.log q - Real.log (H q) * (1 / q)) /
    (Real.log q) ^ 2
def innerPartialQFormula (q u : ℝ) : ℝ :=
  Aprime q * Real.log ((u - q) / (1 - q * u)) +
    A q * (u ^ 2 - 1) / ((u - q) * (1 - q * u))
def outerPartialQFormula (q u : ℝ) : ℝ :=
  Aprime q * Real.log ((u - q) / (q * u - 1)) +
    A q * (1 - u ^ 2) / ((u - q) * (q * u - 1))
theorem hasDerivAt_A {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt A (Aprime q) q := by
  have hH : H q ≠ 0 := (H_pos hq).ne'
  have hlogq : Real.log q ≠ 0 := log_q_ne_zero hq hq1
  have hlogH := (hasDerivAt_H (by linarith : q ≠ -1)).log hH
  have hlog := Real.hasDerivAt_log hq.ne'
  unfold A Aprime
  convert! hlogH.div hlog hlogq using 1
  ring
theorem hasDerivAt_innerResidual_left_formula {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hqu : q < u) (huq : u < q⁻¹) :
    HasDerivAt (fun r : ℝ ↦ innerResidual (r, u))
      (innerPartialQFormula q u) q := by
  have hdenpos : 0 < 1 - q * u := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have hnumpos : 0 < u - q := sub_pos.mpr hqu
  have hnum : HasDerivAt (fun r : ℝ ↦ u - r) (-1) q := by
    simpa using! (hasDerivAt_const q u).sub (hasDerivAt_id q)
  have hden : HasDerivAt (fun r : ℝ ↦ 1 - r * u) (-u) q := by
    simpa using! (hasDerivAt_const q (1 : ℝ)).sub ((hasDerivAt_id q).mul_const u)
  have hquot := hnum.div hden hdenpos.ne'
  have harg : (u - q) / (1 - q * u) ≠ 0 :=
    div_ne_zero hnumpos.ne' hdenpos.ne'
  have hlog := hquot.log harg
  have hmain := (hasDerivAt_A hq hq1).mul hlog
  have hres := hmain.sub (hasDerivAt_const q (Real.log u))
  convert! hres using 1
  simp only [Pi.div_apply]
  rw [innerPartialQFormula]
  field_simp [hnumpos.ne', hdenpos.ne']
  ring
theorem innerPartialQ_eq_formula {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 0 < u)
    (hqu : q < u) (huq : u < q⁻¹) :
    innerPartialQ q u = innerPartialQFormula q u :=
  (hasDerivAt_innerResidual_left hq hq1 hu hqu huq).unique
    (hasDerivAt_innerResidual_left_formula hq hq1 hqu huq)
theorem hasDerivAt_outerResidual_left_formula {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (huq : q⁻¹ < u) :
    HasDerivAt (fun r : ℝ ↦ outerResidual (r, u))
      (outerPartialQFormula q u) q := by
  have hdenpos : 0 < q * u - 1 := by
    have hmul := mul_lt_mul_of_pos_left huq hq
    rw [mul_inv_cancel₀ hq.ne'] at hmul
    linarith
  have hqinv : q < q⁻¹ := hq1.trans (one_lt_inv_q hq hq1)
  have hnumpos : 0 < u - q := sub_pos.mpr (hqinv.trans huq)
  have hnum : HasDerivAt (fun r : ℝ ↦ u - r) (-1) q := by
    simpa using! (hasDerivAt_const q u).sub (hasDerivAt_id q)
  have hden : HasDerivAt (fun r : ℝ ↦ r * u - 1) u q := by
    simpa using! ((hasDerivAt_id q).mul_const u).sub_const 1
  have hquot := hnum.div hden hdenpos.ne'
  have harg : (u - q) / (q * u - 1) ≠ 0 :=
    div_ne_zero hnumpos.ne' hdenpos.ne'
  have hlog := hquot.log harg
  have hmain := (hasDerivAt_A hq hq1).mul hlog
  have hres := hmain.sub (hasDerivAt_const q (Real.log u))
  convert! hres using 1
  simp only [Pi.div_apply]
  rw [outerPartialQFormula]
  field_simp [hnumpos.ne', hdenpos.ne']
  ring
theorem outerPartialQ_eq_formula {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (huq : q⁻¹ < u) :
    outerPartialQ q u = outerPartialQFormula q u :=
  (hasDerivAt_outerResidual_left hq hq1 huq).unique
    (hasDerivAt_outerResidual_left_formula hq hq1 huq)
def uPlusSlopeFormula (q : ℝ) : ℝ :=
  -innerPartialQFormula q (uPlus q) / innerPartialU q (uPlus q)
def uMinusSlopeFormula (q : ℝ) : ℝ :=
  -outerPartialQFormula q (uMinus q) / outerPartialU q (uMinus q)
def LambdaDerivativeFormula (q : ℝ) : ℝ :=
  Hprime q * (reciprocalSum (uMinus q) - reciprocalSum (uPlus q)) +
    H q * ((1 - (uMinus q)⁻¹ ^ 2) * uMinusSlopeFormula q -
      (1 - (uPlus q)⁻¹ ^ 2) * uPlusSlopeFormula q)
theorem uPlusSlope_eq_formula {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    uPlusSlope q = uPlusSlopeFormula q := by
  have hup := uPlus_spec hq hqs
  rw [uPlusSlope, uPlusSlopeFormula,
    innerPartialQ_eq_formula hq (q_lt_one_of_pos_le_qSoft hq hqs.le)
      ((by norm_num : (0 : ℝ) < 1).trans hup.1)
      ((q_lt_one_of_pos_le_qSoft hq hqs.le).trans hup.1) hup.2.1]
theorem uMinusSlope_eq_formula {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    uMinusSlope q = uMinusSlopeFormula q := by
  have hum := uMinus_spec hq hqs.le
  rw [uMinusSlope, uMinusSlopeFormula,
    outerPartialQ_eq_formula hq (q_lt_one_of_pos_le_qSoft hq hqs.le) hum.1]
theorem LambdaDerivative_eq_formula {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    LambdaDerivative q = LambdaDerivativeFormula q := by
  rw [LambdaDerivative, LambdaDerivativeFormula,
    uPlusSlope_eq_formula hq hqs, uMinusSlope_eq_formula hq hqs]
def zPlus (q : ℝ) : ℝ := q * uPlus q
def zMinus (q : ℝ) : ℝ := q * uMinus q
def scaledLambdaExpression (q zp zm : ℝ) : ℝ :=
  2 * (zm - zp) / (1 + q) ^ 2 +
    2 * q ^ 2 / (1 + q) ^ 2 * (zm⁻¹ - zp⁻¹)
def scaledD (q : ℝ) : ℝ := Real.log (2 / (1 + q) ^ 2)
def scaledResidual (q z : ℝ) : ℝ :=
  A q * Real.log ((z - q ^ 2) / |1 - z|) - Real.log z - scaledD q
theorem A_mul_log_q {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    A q * Real.log q = Real.log (H q) := by
  rw [A]
  field_simp [log_q_ne_zero hq hq1]
theorem scaledD_eq_log_H_sub_log_q {q : ℝ} (hq : 0 < q) :
    scaledD q = Real.log (H q) - Real.log q := by
  have hq0 : q ≠ 0 := hq.ne'
  have hH0 : H q ≠ 0 := (H_pos hq).ne'
  have hratio : 2 / (1 + q) ^ 2 = H q / q := by
    rw [H]
    field_simp [hq0]
  rw [scaledD, hratio, Real.log_div hH0 hq0]
theorem scaledResidual_mul_eq_exteriorFunction {q u : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hu : 0 < u)
    (hqu : q < u) (hpole : q * u ≠ 1) :
    scaledResidual q (q * u) = exteriorFunction q u := by
  have habs : |1 - q * u| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hpole.symm)
  have hratio : 0 < (u - q) / |1 - q * u| :=
    div_pos (sub_pos.mpr hqu) (abs_pos.mpr (sub_ne_zero.mpr hpole.symm))
  have hfactor : (q * u - q ^ 2) / |1 - q * u| =
      q * ((u - q) / |1 - q * u|) := by
    field_simp [habs]
  rw [scaledResidual, exteriorFunction, scaledD_eq_log_H_sub_log_q hq,
    hfactor, Real.log_mul hq.ne' hratio.ne', Real.log_mul hq.ne' hu.ne']
  rw [mul_add, A_mul_log_q hq hq1]
  ring
theorem zPlus_pos {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < zPlus q := by
  rw [zPlus]
  exact mul_pos hq ((by norm_num : (0 : ℝ) < 1).trans (uPlus_spec hq hqs).1)
theorem zPlus_lt_one {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    zPlus q < 1 := by
  rw [zPlus]
  have hmul := mul_lt_mul_of_pos_left (uPlus_spec hq hqs).2.1 hq
  rw [mul_inv_cancel₀ hq.ne'] at hmul
  exact hmul
theorem one_lt_zMinus {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    1 < zMinus q := by
  rw [zMinus]
  have hmul := mul_lt_mul_of_pos_left (uMinus_spec hq hqs).1 hq
  rw [mul_inv_cancel₀ hq.ne'] at hmul
  exact hmul
theorem scaledResidual_zPlus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    scaledResidual q (zPlus q) = 0 := by
  have hup := uPlus_spec hq hqs
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hpole : q * uPlus q ≠ 1 := by
    intro heq
    have hz := zPlus_lt_one hq hqs
    rw [zPlus, heq] at hz
    exact (lt_irrefl 1) hz
  rw [zPlus, scaledResidual_mul_eq_exteriorFunction hq hq1
    ((by norm_num : (0 : ℝ) < 1).trans hup.1) (hq1.trans hup.1)
    hpole]
  exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hup.2.2
theorem scaledResidual_zMinus {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    scaledResidual q (zMinus q) = 0 := by
  have hum := uMinus_spec hq hqs
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs
  have hpole : q * uMinus q ≠ 1 := by
    intro heq
    have hz := one_lt_zMinus hq hqs
    rw [zMinus, heq] at hz
    exact (lt_irrefl 1) hz
  rw [zMinus, scaledResidual_mul_eq_exteriorFunction hq hq1
    ((inv_pos.mpr hq).trans hum.1)
    (hq1.trans (one_lt_inv_q hq hq1) |>.trans hum.1)
    hpole]
  exact exteriorEquation_iff_exteriorFunction_eq_zero.1 hum.2
theorem Lambda_eq_scaledLambdaExpression {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    Lambda q = scaledLambdaExpression q (zPlus q) (zMinus q) := by
  have hup0 : uPlus q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1).trans (uPlus_spec hq hqs).1).ne'
  have hum0 : uMinus q ≠ 0 :=
    ((inv_pos.mpr hq).trans (uMinus_spec hq hqs.le).1).ne'
  have hden : 1 + q ≠ 0 := by linarith
  rw [Lambda, scaledLambdaExpression, zPlus, zMinus, H]
  field_simp [hq.ne', hup0, hum0, hden]
  ring
theorem hasDerivAt_reciprocalSum {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt reciprocalSum (1 - u⁻¹ ^ 2) u := by
  unfold reciprocalSum
  convert! (hasDerivAt_id u).add (hasDerivAt_inv hu) using 1
  field_simp [hu]
  ring
theorem hasDerivAt_reciprocalSum_uPlus {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt (fun r : ℝ ↦ reciprocalSum (uPlus r))
      ((1 - (uPlus q)⁻¹ ^ 2) * uPlusSlope q) q := by
  have hup := uPlus_spec hq hqs
  have hcomp := (hasDerivAt_reciprocalSum
    ((lt_trans (by norm_num) hup.1).ne')).comp q (hasDerivAt_uPlus hq hqs)
  simpa [uPlusSlope, Function.comp_def] using! hcomp
theorem hasDerivAt_reciprocalSum_uMinus {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt (fun r : ℝ ↦ reciprocalSum (uMinus r))
      ((1 - (uMinus q)⁻¹ ^ 2) * uMinusSlope q) q := by
  have hum := uMinus_spec hq hqs.le
  have hu : 0 < uMinus q := (inv_pos.mpr hq).trans hum.1
  have hcomp := (hasDerivAt_reciprocalSum hu.ne').comp q (hasDerivAt_uMinus hq hqs)
  simpa [uMinusSlope, Function.comp_def] using! hcomp
theorem hasDerivAt_Lambda {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt Lambda (LambdaDerivative q) q := by
  have hH := hasDerivAt_H (by linarith : q ≠ -1)
  have hm := hasDerivAt_reciprocalSum_uMinus hq hqs
  have hp := hasDerivAt_reciprocalSum_uPlus hq hqs
  have hdiff := hm.sub hp
  have hprod := hH.mul hdiff
  convert! hprod using 1
  funext r
  simp only [Lambda, reciprocalSum, Pi.mul_apply, Pi.sub_apply]
  ring
theorem Lambda_deriv {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    deriv Lambda q = LambdaDerivative q := (hasDerivAt_Lambda hq hqs).deriv
theorem differentiableAt_Lambda {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    DifferentiableAt ℝ Lambda q := (hasDerivAt_Lambda hq hqs).differentiableAt
theorem continuousAt_Lambda {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    ContinuousAt Lambda q := (hasDerivAt_Lambda hq hqs).continuousAt
theorem continuousOn_Lambda_Ioo : ContinuousOn Lambda (Ioo (0 : ℝ) qSoft) := by
  intro q hq
  exact (continuousAt_Lambda hq.1 hq.2).continuousWithinAt
theorem Lambda_strictAntiOn_Ioc_of_deriv_neg {c : ℝ}
    (hcs : c < qSoft)
    (hneg : ∀ q ∈ Ioo (0 : ℝ) c, deriv Lambda q < 0) :
    StrictAntiOn Lambda (Ioc (0 : ℝ) c) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 c)
  · intro q hq
    exact (continuousAt_Lambda hq.1 (hq.2.trans_lt hcs)).continuousWithinAt
  · rw [interior_Ioc]
    exact hneg
theorem Lambda_strictMonoOn_Icc_of_deriv_pos {c b : ℝ}
    (hc0 : 0 < c) (hbs : b < qSoft)
    (hpos : ∀ q ∈ Ioo c qSoft, 0 < deriv Lambda q) :
    StrictMonoOn Lambda (Icc c b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc c b)
  · intro q hq
    exact (continuousAt_Lambda (hc0.trans_le hq.1) (hq.2.trans_lt hbs)).continuousWithinAt
  · rw [interior_Icc]
    intro q hq
    exact hpos q ⟨hq.1, hq.2.trans hbs⟩
theorem lambda_lt_of_ne_of_deriv_sign {c q : ℝ}
    (hc0 : 0 < c) (hcs : c < qSoft)
    (hq : q ∈ Ioc (0 : ℝ) qSoft) (hqc : q ≠ c)
    (hneg : ∀ r ∈ Ioo (0 : ℝ) c, deriv Lambda r < 0)
    (hpos : ∀ r ∈ Ioo c qSoft, 0 < deriv Lambda r)
    (hend : Lambda c < Lambda qSoft) :
    Lambda c < Lambda q := by
  rcases lt_or_gt_of_ne hqc with hqclt | hcqlt
  · exact Lambda_strictAntiOn_Ioc_of_deriv_neg hcs hneg
      ⟨hq.1, hqclt.le⟩ ⟨hc0, le_rfl⟩ hqclt
  · rcases hq.2.eq_or_lt with rfl | hqsoft
    · exact hend
    · exact Lambda_strictMonoOn_Icc_of_deriv_pos hc0 hqsoft hpos
        ⟨le_rfl, hcqlt.le⟩ ⟨hcqlt.le, le_rfl⟩ hcqlt
theorem unique_lambda_minimizer_of_deriv_sign {c : ℝ}
    (hc0 : 0 < c) (hcs : c < qSoft)
    (hneg : ∀ q ∈ Ioo (0 : ℝ) c, deriv Lambda q < 0)
    (hpos : ∀ q ∈ Ioo c qSoft, 0 < deriv Lambda q)
    (hend : Lambda c < Lambda qSoft) :
    (∃! q : ℝ, IsLambdaMinimizer q) ∧ IsLambdaMinimizer qStar ∧ qStar = c := by
  have hcmin : IsLambdaMinimizer c := by
    refine ⟨⟨hc0, hcs.le⟩, ?_⟩
    intro q hq
    rcases eq_or_ne q c with rfl | hne
    · exact le_rfl
    · exact (lambda_lt_of_ne_of_deriv_sign hc0 hcs hq hne hneg hpos hend).le
  have huniq : ∀ q : ℝ, IsLambdaMinimizer q → q = c := by
    intro q hq
    by_contra hne
    have hstrict := lambda_lt_of_ne_of_deriv_sign hc0 hcs hq.1 hne hneg hpos hend
    exact (not_lt_of_ge (hq.2 c hcmin.1)) hstrict
  have hex : ∃! q : ℝ, IsLambdaMinimizer q := ⟨c, hcmin, huniq⟩
  have hset : {q : ℝ | IsLambdaMinimizer q} = {c} := by
    ext q
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · exact huniq q
    · rintro rfl
      exact hcmin
  have hqstar : qStar = c := by
    rw [qStar, hset, csInf_singleton]
  exact ⟨hex, hqstar.symm ▸ hcmin, hqstar⟩
def qStarLowerRat : Rat := 25715536866527 / 1000000000000000
def qStarUpperRat : Rat := 25715536866528 / 1000000000000000
def lambdaLowerRat : Rat := 1834430475762661 / 1000000000000000
def lambdaUpperRat : Rat := 1834430475762662 / 1000000000000000
theorem qStar_decimal_interval_nonempty :
    (qStarLowerRat : ℝ) < (qStarUpperRat : ℝ) := by
  norm_num [qStarLowerRat, qStarUpperRat]
theorem lambda_decimal_interval_nonempty :
    (lambdaLowerRat : ℝ) < (lambdaUpperRat : ℝ) := by
  norm_num [lambdaLowerRat, lambdaUpperRat]
theorem qStar_candidate_interval_in_domain :
    (0 : ℝ) < (qStarLowerRat : ℝ) ∧ (qStarUpperRat : ℝ) < qSoft := by
  constructor
  · norm_num [qStarLowerRat]
  · exact (by
      norm_num [qStarUpperRat, qSoftLowerRat] :
        (qStarUpperRat : ℝ) < (qSoftLowerRat : ℝ)).trans qSoftLower_lt_qSoft
theorem oneCut_global_certificate_reduction {c : ℝ}
    (hcbox : (qStarLowerRat : ℝ) < c ∧ c < (qStarUpperRat : ℝ))
    (hneg : ∀ q ∈ Ioo (0 : ℝ) c, LambdaDerivativeFormula q < 0)
    (hpos : ∀ q ∈ Ioo c qSoft, 0 < LambdaDerivativeFormula q)
    (hend : Lambda c < Lambda qSoft)
    (hLbox : (lambdaLowerRat : ℝ) < Lambda c ∧
      Lambda c < (lambdaUpperRat : ℝ)) :
    (∃! q : ℝ, IsLambdaMinimizer q) ∧
      IsLambdaMinimizer qStar ∧
      (25715536866527 / 10 ^ 15 : ℝ) < qStar ∧
      qStar < (25715536866528 / 10 ^ 15 : ℝ) ∧
      (1834430475762661 / 10 ^ 15 : ℝ) < L ∧
      L < (1834430475762662 / 10 ^ 15 : ℝ) := by
  have hc0 : 0 < c := qStar_candidate_interval_in_domain.1.trans hcbox.1
  have hcs : c < qSoft :=
    hcbox.2.trans qStar_candidate_interval_in_domain.2
  have hneg' : ∀ q ∈ Ioo (0 : ℝ) c, deriv Lambda q < 0 := by
    intro q hq
    rw [Lambda_deriv hq.1 (hq.2.trans hcs)]
    rw [LambdaDerivative_eq_formula hq.1 (hq.2.trans hcs)]
    exact hneg q hq
  have hpos' : ∀ q ∈ Ioo c qSoft, 0 < deriv Lambda q := by
    intro q hq
    rw [Lambda_deriv (hc0.trans hq.1) hq.2]
    rw [LambdaDerivative_eq_formula (hc0.trans hq.1) hq.2]
    exact hpos q hq
  obtain ⟨hex, hmin, hqstar⟩ :=
    unique_lambda_minimizer_of_deriv_sign hc0 hcs hneg' hpos' hend
  have hqlo : (25715536866527 / 10 ^ 15 : ℝ) < qStar := by
    rw [hqstar]
    have heq : (25715536866527 / 10 ^ 15 : ℝ) = (qStarLowerRat : ℝ) := by
      norm_num [qStarLowerRat]
    rw [heq]
    exact hcbox.1
  have hqhi : qStar < (25715536866528 / 10 ^ 15 : ℝ) := by
    rw [hqstar]
    have heq : (25715536866528 / 10 ^ 15 : ℝ) = (qStarUpperRat : ℝ) := by
      norm_num [qStarUpperRat]
    rw [heq]
    exact hcbox.2
  have hL : L = Lambda c := by rw [L, hqstar]
  have hLlo : (1834430475762661 / 10 ^ 15 : ℝ) < L := by
    rw [hL]
    have heq : (1834430475762661 / 10 ^ 15 : ℝ) = (lambdaLowerRat : ℝ) := by
      norm_num [lambdaLowerRat]
    rw [heq]
    exact hLbox.1
  have hLhi : L < (1834430475762662 / 10 ^ 15 : ℝ) := by
    rw [hL]
    have heq : (1834430475762662 / 10 ^ 15 : ℝ) = (lambdaUpperRat : ℝ) := by
      norm_num [lambdaUpperRat]
    rw [heq]
    exact hLbox.2
  exact ⟨hex, hmin, hqlo, hqhi, hLlo, hLhi⟩
end
end Erdos1038
end
section
open scoped ENNReal Real BigOperators
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
theorem roots_ne_zero {f : Polynomial ℝ} (hf : IsAdmissible f) :
    f.roots ≠ 0 := by
  intro hz
  have hdegree : f.natDegree = 0 := by
    rw [← hf.2.2]
    simp [hz]
  exact (hf.1.natDegree_pos.mpr hf.2.1).ne' hdegree
/-- Each occurrence in the multiset has mass `1 / s.card`.
    In particular, repeated roots retain their multiplicity. -/
def multisetCountPMF {α : Type*} (s : Multiset α) (hs : s ≠ 0) : PMF α := by
  classical
  refine PMF.ofFinset
    (fun a ↦ (s.count a : ℝ≥0∞) / (s.card : ℝ≥0∞)) s.toFinset ?_ ?_
  · rw [← ENNReal.sum_div]
    have hsum : (∑ a ∈ s.toFinset, (s.count a : ℝ≥0∞)) = (s.card : ℝ≥0∞) := by
      exact_mod_cast (Multiset.toFinset_sum_count_eq s)
    rw [hsum]
    exact ENNReal.div_self
      (by exact_mod_cast (Multiset.card_pos.mpr hs).ne')
      (ENNReal.natCast_ne_top _)
  · intro a ha
    have ha' : a ∉ s := by simpa only [Multiset.mem_toFinset] using ha
    rw [Multiset.count_eq_zero.mpr ha']
    simp

open scoped Classical in
@[simp] theorem multisetCountPMF_apply {α : Type*} (s : Multiset α)
    (hs : s ≠ 0) (a : α) :
    multisetCountPMF s hs a = (s.count a : ℝ≥0∞) / (s.card : ℝ≥0∞) := rfl

open scoped Classical in
@[simp] theorem multisetCountPMF_support {α : Type*} (s : Multiset α)
    (hs : s ≠ 0) :
    (multisetCountPMF s hs).support = (↑s.toFinset : Set α) := by
  ext a
  simp [PMF.mem_support_iff, multisetCountPMF_apply, ENNReal.div_eq_zero_iff]

def empiricalRootPMF (f : Polynomial ℝ) (hf : IsAdmissible f) : PMF ℝ :=
  multisetCountPMF f.roots (roots_ne_zero hf)
def empiricalRootProbability (f : Polynomial ℝ) (hf : IsAdmissible f) :
    ProbabilityMeasure ℝ :=
  ⟨(empiricalRootPMF f hf).toMeasure, inferInstance⟩
theorem empiricalRootPMF_support (f : Polynomial ℝ) (hf : IsAdmissible f) :
    (empiricalRootPMF f hf).support = rootSet f := by
  simpa only [empiricalRootPMF, rootSet] using
    (multisetCountPMF_support f.roots (roots_ne_zero hf))
theorem empiricalRootProbability_apply_rootSet (f : Polynomial ℝ)
    (hf : IsAdmissible f) :
    (empiricalRootProbability f hf : Measure ℝ) (rootSet f) = 1 := by
  change (empiricalRootPMF f hf).toMeasure (rootSet f) = 1
  rw [← empiricalRootPMF_support f hf]
  have hmeas : MeasurableSet (empiricalRootPMF f hf).support :=
    (empiricalRootPMF f hf).support_countable.measurableSet
  rw [← Measure.restrict_apply_univ, PMF.restrict_toMeasure_support]
  simp
theorem empiricalRootProbability_supported_Icc (f : Polynomial ℝ)
    (hf : IsAdmissible f) :
    (empiricalRootProbability f hf : Measure ℝ) (Icc (-1 : ℝ) 1) = 1 := by
  have hroot : rootSet f ⊆ Icc (-1 : ℝ) 1 := by
    intro r hr
    exact hf.root_mem_Icc (mem_rootSet_iff.mp hr)
  apply le_antisymm
  · calc
      (empiricalRootProbability f hf : Measure ℝ) (Icc (-1 : ℝ) 1) ≤
          (empiricalRootProbability f hf : Measure ℝ) univ :=
        measure_mono (subset_univ _)
      _ = 1 := measure_univ
  · calc
      1 = (empiricalRootProbability f hf : Measure ℝ) (rootSet f) :=
        (empiricalRootProbability_apply_rootSet f hf).symm
      _ ≤ (empiricalRootProbability f hf : Measure ℝ) (Icc (-1 : ℝ) 1) :=
        measure_mono hroot
theorem integral_empiricalRootProbability (f : Polynomial ℝ)
    (hf : IsAdmissible f) (g : ℝ → ℝ) :
    ∫ r, g r ∂(empiricalRootProbability f hf : Measure ℝ) =
      (f.roots.map g).sum / (f.natDegree : ℝ) := by
  let p : PMF ℝ := empiricalRootPMF f hf
  have hfinite : p.support.Finite := by
    rw [empiricalRootPMF_support f hf]
    exact rootSet_finite f
  have hintOn : IntegrableOn g p.support p.toMeasure :=
    MeasureTheory.IntegrableOn.of_finite hfinite
  have hint : Integrable g p.toMeasure := by
    rw [← p.restrict_toMeasure_support]
    exact hintOn
  change ∫ r, g r ∂p.toMeasure = _
  rw [PMF.integral_eq_tsum p g hint]
  classical
  rw [tsum_eq_sum (s := f.roots.toFinset)]
  · rw [Finset.sum_multiset_map_count]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [p, empiricalRootPMF, multisetCountPMF_apply]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [hf.card_roots_eq_natDegree]
    simp only [nsmul_eq_mul]
    ring
  · intro r hr
    have hr' : r ∉ f.roots := by simpa using! hr
    simp only [p, empiricalRootPMF, multisetCountPMF_apply]
    rw [Multiset.count_eq_zero.mpr hr']
    simp
theorem integral_logKernel_empiricalRootProbability (f : Polynomial ℝ)
    (hf : IsAdmissible f) (x : ℝ) :
    ∫ r, Real.log |x - r| ∂(empiricalRootProbability f hf : Measure ℝ) =
      empiricalPotential f x := by
  rw [integral_empiricalRootProbability]
  rw [empiricalPotential]
  have hn : (f.natDegree : ℝ) ≠ 0 := by
    exact_mod_cast (hf.monic.natDegree_pos.mpr hf.ne_one).ne'
  field_simp
def taoEmpiricalPotential (f : Polynomial ℝ) (hf : IsAdmissible f)
    (x : ℝ) : ℝ :=
  -∫ r, Real.log |x - r| ∂(empiricalRootProbability f hf : Measure ℝ)
theorem taoEmpiricalPotential_eq_neg_empiricalPotential
    (f : Polynomial ℝ) (hf : IsAdmissible f) (x : ℝ) :
    taoEmpiricalPotential f hf x = -empiricalPotential f x := by
  rw [taoEmpiricalPotential, integral_logKernel_empiricalRootProbability]
theorem taoEmpiricalPotential_pos_iff_sublevel {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∉ rootSet f) :
    0 < taoEmpiricalPotential f hf x ↔ x ∈ sublevelSet f := by
  rw [taoEmpiricalPotential_eq_neg_empiricalPotential, neg_pos]
  exact empiricalPotential_neg_iff_sublevel hf hx
theorem sublevelVolume_eq_volume_taoEmpiricalPotential_pos
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    sublevelVolume f = volume {x | 0 < taoEmpiricalPotential f hf x} := by
  rw [sublevelVolume]
  apply MeasureTheory.measure_congr
  have hae : ∀ᵐ x : ℝ ∂volume, x ∉ rootSet f := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not] using! volume_rootSet f
  filter_upwards [hae] with x hx
  exact (taoEmpiricalPotential_pos_iff_sublevel hf hx).symm
end
end Erdos1038
end
section
open scoped ENNReal Real BigOperators
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def endpointRootMultiset : Multiset ℝ := {(-1 : ℝ), 1}
theorem endpointRootMultiset_ne_zero : endpointRootMultiset ≠ 0 := by
  simp [endpointRootMultiset]
def endpointRootPMF : PMF ℝ :=
  multisetCountPMF endpointRootMultiset endpointRootMultiset_ne_zero
def endpointRootProbability : ProbabilityMeasure ℝ :=
  ⟨endpointRootPMF.toMeasure, inferInstance⟩
theorem support_endpointRootPMF :
    endpointRootPMF.support = ({-1, 1} : Set ℝ) := by
  simpa [endpointRootPMF, endpointRootMultiset] using
    (multisetCountPMF_support endpointRootMultiset endpointRootMultiset_ne_zero)
theorem empiricalRootProbability_eq_endpoint_imp_rootSet
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hP : empiricalRootProbability f hf = endpointRootProbability) :
    rootSet f = ({-1, 1} : Set ℝ) := by
  have hm : (empiricalRootPMF f hf).toMeasure = endpointRootPMF.toMeasure :=
    congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) hP
  have hp : empiricalRootPMF f hf = endpointRootPMF :=
    PMF.toMeasure_injective hm
  rw [← empiricalRootPMF_support f hf, hp, support_endpointRootPMF]
theorem empiricalRootProbability_eq_endpoint_counts
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hP : empiricalRootProbability f hf = endpointRootProbability) :
    2 * f.roots.count (-1) = f.roots.card ∧
      2 * f.roots.count 1 = f.roots.card := by
  have hm : (empiricalRootPMF f hf).toMeasure = endpointRootPMF.toMeasure :=
    congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) hP
  have hp : empiricalRootPMF f hf = endpointRootPMF :=
    PMF.toMeasure_injective hm
  have hneg : (f.roots.count (-1) : ℝ≥0∞) / f.roots.card =
      (endpointRootMultiset.count (-1) : ℝ≥0∞) / endpointRootMultiset.card := by
    simpa only [empiricalRootPMF, endpointRootPMF, multisetCountPMF_apply] using
      congrArg (fun p : PMF ℝ ↦ p (-1)) hp
  have hpos : (f.roots.count 1 : ℝ≥0∞) / f.roots.card =
      (endpointRootMultiset.count 1 : ℝ≥0∞) / endpointRootMultiset.card := by
    simpa only [empiricalRootPMF, endpointRootPMF, multisetCountPMF_apply] using
      congrArg (fun p : PMF ℝ ↦ p 1) hp
  norm_num [endpointRootMultiset] at hneg hpos
  have hcardposN : 0 < f.roots.card := Multiset.card_pos.mpr (roots_ne_zero hf)
  have hcardposR : 0 < (f.roots.card : ℝ) := by exact_mod_cast hcardposN
  have hnegR := congrArg ENNReal.toReal hneg
  have hposR := congrArg ENNReal.toReal hpos
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast] at hnegR hposR
  norm_num at hnegR hposR
  field_simp [ne_of_gt hcardposR] at hnegR hposR
  constructor
  · rw [Polynomial.count_roots, mul_comm]
    exact_mod_cast hnegR
  · rw [Polynomial.count_roots]
    exact_mod_cast hposR
theorem roots_eq_replicate_endpoints_of_rootSet
    {f : Polynomial ℝ} (hroot : rootSet f = ({-1, 1} : Set ℝ)) :
    f.roots = Multiset.replicate (f.roots.count (-1)) (-1) +
      Multiset.replicate (f.roots.count 1) 1 := by
  classical
  rw [Multiset.ext]
  intro r
  by_cases hrn : r = -1
  · subst r
    simp only [Multiset.count_add, Multiset.count_replicate]
    norm_num
  by_cases hrp : r = 1
  · subst r
    simp only [Multiset.count_add, Multiset.count_replicate]
    norm_num
  have hrnot : r ∉ f.roots := by
    intro hr
    have : r ∈ ({-1, 1} : Set ℝ) := by
      rw [← hroot, mem_rootSet_iff]
      exact hr
    simp only [mem_insert_iff, mem_singleton_iff] at this
    exact this.elim hrn hrp
  rw [Multiset.count_eq_zero.mpr hrnot, Multiset.count_add,
    Multiset.count_replicate, Multiset.count_replicate]
  simp [Ne.symm hrn, Ne.symm hrp]
theorem empiricalRootProbability_eq_endpoint_imp_extremal
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hP : empiricalRootProbability f hf = endpointRootProbability) :
    ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m := by
  let m := f.roots.count (-1)
  have hcounts := empiricalRootProbability_eq_endpoint_counts hf hP
  have hrootset := empiricalRootProbability_eq_endpoint_imp_rootSet hf hP
  have hmpos : 0 < m := by
    have hmem : (-1 : ℝ) ∈ f.roots := by
      rw [← mem_rootSet_iff, hrootset]
      simp
    exact Multiset.count_pos.mpr hmem
  have hcountEq : f.roots.count 1 = m := by
    dsimp [m]
    omega
  have hroots := roots_eq_replicate_endpoints_of_rootSet hrootset
  rw [hcountEq] at hroots
  refine ⟨m, hmpos, ?_⟩
  rw [hf.splits.eq_prod_roots_of_monic hf.monic, hroots]
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate]
  change (X - C (-1 : ℝ)) ^ m * (X - C (1 : ℝ)) ^ m =
    (X ^ 2 - 1) ^ m
  rw [← mul_pow]
  congr 1
  simp only [map_neg, map_one]
  ring
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Polynomial
namespace Erdos1038
noncomputable section
def TaoSharpUpperEmpirical : Prop :=
  ∀ f : Polynomial ℝ, ∀ hf : IsAdmissible f,
    volume {x | 0 < taoEmpiricalPotential f hf x} ≤
        ENNReal.ofReal (2 * Real.sqrt 2) ∧
      (volume {x | 0 < taoEmpiricalPotential f hf x} =
          ENNReal.ofReal (2 * Real.sqrt 2) →
        empiricalRootProbability f hf = endpointRootProbability)
theorem polynomial_upper_bound_of_taoSharpUpperEmpirical
    (hTao : TaoSharpUpperEmpirical) (f : Polynomial ℝ)
    (hf : IsAdmissible f) :
    sublevelVolume f ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
  rw [sublevelVolume_eq_volume_taoEmpiricalPotential_pos hf]
  exact (hTao f hf).1
theorem polynomial_upper_equality_iff_of_taoSharpUpperEmpirical
    (hTao : TaoSharpUpperEmpirical) (f : Polynomial ℝ)
    (hf : IsAdmissible f) :
    sublevelVolume f = ENNReal.ofReal (2 * Real.sqrt 2) ↔
      ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m := by
  constructor
  · intro hvolume
    have hpotential :
        volume {x | 0 < taoEmpiricalPotential f hf x} =
          ENNReal.ofReal (2 * Real.sqrt 2) := by
      rw [← sublevelVolume_eq_volume_taoEmpiricalPotential_pos hf]
      exact hvolume
    exact empiricalRootProbability_eq_endpoint_imp_extremal hf
      ((hTao f hf).2 hpotential)
  · rintro ⟨m, hm, rfl⟩
    exact sublevelVolume_extremal hm
theorem mainTheorem_upper_clauses_of_taoSharpUpperEmpirical
    (hTao : TaoSharpUpperEmpirical) :
    supremumLength = ENNReal.ofReal (2 * Real.sqrt 2) ∧
    (∀ m : ℕ, 0 < m →
      IsAdmissible ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) ∧
      sublevelVolume ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ m) =
        ENNReal.ofReal (2 * Real.sqrt 2)) ∧
    (∀ f : Polynomial ℝ, IsAdmissible f →
      (sublevelVolume f = ENNReal.ofReal (2 * Real.sqrt 2) ↔
        ∃ m : ℕ, 0 < m ∧ f = (Polynomial.X ^ 2 - 1) ^ m)) := by
  refine ⟨supremumLength_eq_proposed
    (polynomial_upper_bound_of_taoSharpUpperEmpirical hTao), ?_, ?_⟩
  · exact extremalPolynomial_attains
  · exact polynomial_upper_equality_iff_of_taoSharpUpperEmpirical hTao
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def taoTwoAtomTrialPotential (M C t : ℝ) : ℝ :=
  -Real.log t - C * Real.log (M - t)
def taoUpperEdge : ℝ := 2 * Real.sqrt 2
def taoCaseOneCeiling : ℝ := 2203 / 1250
lemma seven_fifths_lt_sqrt_two : (7 / 5 : ℝ) < Real.sqrt 2 := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_sq]
lemma taoTwoAtomTrialPotential_eq_log_reciprocals
    {M C t : ℝ} :
    taoTwoAtomTrialPotential M C t =
      Real.log (1 / t) + C * Real.log (1 / (M - t)) := by
  simp only [taoTwoAtomTrialPotential, one_div, Real.log_inv]
  ring
theorem taoTwoAtomTrialPotential_convexOn_Icc
    {M C l r : ℝ} (hl : 0 < l)
    (hrM : r < M) (hC : 0 ≤ C) :
    ConvexOn ℝ (Icc l r) (taoTwoAtomTrialPotential M C) := by
  refine ⟨convex_Icc l r, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : x ∈ Ioi (0 : ℝ) := hl.trans_le hx.1
  have hy0 : y ∈ Ioi (0 : ℝ) := hl.trans_le hy.1
  have hMx0 : M - x ∈ Ioi (0 : ℝ) := by
    exact sub_pos.mpr (hx.2.trans_lt hrM)
  have hMy0 : M - y ∈ Ioi (0 : ℝ) := by
    exact sub_pos.mpr (hy.2.trans_lt hrM)
  have hlogFirst := strictConcaveOn_log_Ioi.concaveOn.2
    hx0 hy0 ha hb hab
  have hlogSecond := strictConcaveOn_log_Ioi.concaveOn.2
    hMx0 hMy0 ha hb hab
  simp only [smul_eq_mul] at hlogFirst hlogSecond ⊢
  have hcombo :
      a * (M - x) + b * (M - y) =
        M - (a * x + b * y) := by
    calc
      a * (M - x) + b * (M - y) =
          (a + b) * M - (a * x + b * y) := by ring
      _ = M - (a * x + b * y) := by rw [hab]; ring
  rw [hcombo] at hlogSecond
  have hfirst :
      -Real.log (a * x + b * y) ≤
        a * (-Real.log x) + b * (-Real.log y) := by
    linarith
  have hsecond :
      -Real.log (M - (a * x + b * y)) ≤
        a * (-Real.log (M - x)) + b * (-Real.log (M - y)) := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hsecond hC
  unfold taoTwoAtomTrialPotential
  linarith
theorem taoTwoAtomTrialPotential_le_endpoint_max
    {M C l r t : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hrM : r < M) (hC : 0 ≤ C) (ht : t ∈ Icc l r) :
    taoTwoAtomTrialPotential M C t ≤
      max (taoTwoAtomTrialPotential M C l)
        (taoTwoAtomTrialPotential M C r) := by
  exact (taoTwoAtomTrialPotential_convexOn_Icc hl hrM hC).le_max_of_mem_Icc
    ⟨le_rfl, hlr⟩ ⟨hlr, le_rfl⟩ ht
theorem taoTwoAtomTrialPotential_neg_on_Icc_of_endpoints
    {M C l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hrM : r < M) (hC : 0 ≤ C)
    (hleft : taoTwoAtomTrialPotential M C l < 0)
    (hright : taoTwoAtomTrialPotential M C r < 0) :
    ∀ t ∈ Icc l r, taoTwoAtomTrialPotential M C t < 0 := by
  intro t ht
  exact (taoTwoAtomTrialPotential_le_endpoint_max
    hl hlr hrM hC ht).trans_lt (max_lt hleft hright)
lemma taoTwoAtomTrialPotential_left_neg_of_ratio
    {M C l : ℝ} (hMl : 1 < M - l)
    (hC : -Real.log l / Real.log (M - l) < C) :
    taoTwoAtomTrialPotential M C l < 0 := by
  have hlog : 0 < Real.log (M - l) := Real.log_pos hMl
  have hmul := (div_lt_iff₀ hlog).1 hC
  unfold taoTwoAtomTrialPotential
  nlinarith
lemma taoTwoAtomTrialPotential_right_neg_of_ratio
    {M C r : ℝ} (hMr0 : 0 < M - r)
    (hMr1 : M - r < 1)
    (hC : C < Real.log r / (-Real.log (M - r))) :
    taoTwoAtomTrialPotential M C r < 0 := by
  have hlogNeg : Real.log (M - r) < 0 := Real.log_neg hMr0 hMr1
  have hden : 0 < -Real.log (M - r) := neg_pos.mpr hlogNeg
  have hmul := (lt_div_iff₀ hden).1 hC
  unfold taoTwoAtomTrialPotential
  nlinarith
theorem taoTwoAtomTrialPotential_neg_on_Icc_of_ratio_bounds
    {M C l r : ℝ} (hl : 0 < l)
    (hlr : l ≤ r) (hrM : r < M)
    (hMl : 1 < M - l) (hMr1 : M - r < 1) (hC0 : 0 ≤ C)
    (hClower : -Real.log l / Real.log (M - l) < C)
    (hCupper : C < Real.log r / (-Real.log (M - r))) :
    ∀ t ∈ Icc l r, taoTwoAtomTrialPotential M C t < 0 := by
  have hMr0 : 0 < M - r := sub_pos.mpr hrM
  apply taoTwoAtomTrialPotential_neg_on_Icc_of_endpoints
    hl hlr hrM hC0
  · exact taoTwoAtomTrialPotential_left_neg_of_ratio hMl hClower
  · exact taoTwoAtomTrialPotential_right_neg_of_ratio hMr0 hMr1 hCupper
lemma tao_case_one_interval_geometry {t0 : ℝ}
    (ht0Lower : Real.sqrt 2 < t0)
    (ht0Upper : t0 < taoCaseOneCeiling) :
    0 < t0 - 1 ∧ t0 - 1 ≤ t0 + 1 ∧
      t0 + 1 < taoUpperEdge ∧
      1 < taoUpperEdge - (t0 - 1) ∧
      taoUpperEdge - (t0 + 1) < 1 ∧
      t0 - 1 < 1 := by
  have hsqrtLtTwo : Real.sqrt 2 < 2 := by
    nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
  unfold taoUpperEdge taoCaseOneCeiling at *
  constructor
  · linarith [one_lt_sqrt_two]
  constructor
  · linarith
  constructor
  · linarith [seven_fifths_lt_sqrt_two]
  constructor
  · linarith [eleven_eighths_lt_sqrt_two]
  constructor
  · linarith [hsqrtLtTwo]
  · norm_num at ht0Upper ⊢
    linarith
theorem exists_tao_case_one_twoAtomTrial
    {t0 : ℝ} (ht0Lower : Real.sqrt 2 < t0)
    (ht0Upper : t0 < taoCaseOneCeiling)
    (hratio :
      -Real.log (t0 - 1) /
          Real.log (taoUpperEdge - (t0 - 1)) <
        Real.log (t0 + 1) /
          (-Real.log (taoUpperEdge - (t0 + 1)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (t0 - 1) (t0 + 1),
        taoTwoAtomTrialPotential taoUpperEdge C t < 0 := by
  rcases tao_case_one_interval_geometry ht0Lower ht0Upper with
    ⟨hl, hlr, hrM, hMl, hMr1, hl1⟩
  let lower := -Real.log (t0 - 1) /
    Real.log (taoUpperEdge - (t0 - 1))
  let upper := Real.log (t0 + 1) /
    (-Real.log (taoUpperEdge - (t0 + 1)))
  let C := (lower + upper) / 2
  have hlowerUpper : lower < upper := by
    simpa [lower, upper] using! hratio
  have hlogl : Real.log (t0 - 1) < 0 := Real.log_neg hl hl1
  have hden : 0 < Real.log (taoUpperEdge - (t0 - 1)) :=
    Real.log_pos hMl
  have hlower : 0 < lower := by
    unfold lower
    exact div_pos (neg_pos.mpr hlogl) hden
  have hlowerC : lower < C := by
    dsimp [C]
    linarith [hlowerUpper]
  have hCupper : C < upper := by
    dsimp [C]
    linarith [hlowerUpper]
  refine ⟨C, hlower.le.trans hlowerC.le, ?_⟩
  apply taoTwoAtomTrialPotential_neg_on_Icc_of_ratio_bounds
    hl hlr hrM hMl hMr1 (hlower.le.trans hlowerC.le)
  · simpa [lower] using! hlowerC
  · simpa [upper] using! hCupper
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
private theorem one_lt_multiset_map_prod
    {α : Type*} (s : Multiset α) (g : α → ℝ)
    (hs : s ≠ 0) (hg : ∀ x ∈ s, 1 < g x) :
    1 < (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hs rfl)
  | @cons x s ih =>
      have hx : 1 < g x := hg x (by simp)
      by_cases hsEmpty : s = 0
      · subst s
        simpa using! hx
      · rw [Multiset.map_cons, Multiset.prod_cons]
        apply one_lt_mul_of_lt_of_le hx
        exact (ih hsEmpty (fun y hy ↦ hg y (by simp [hy]))).le
def closedUnitSublevelSet (f : Polynomial ℝ) : Set ℝ :=
  {x | |f.eval x| ≤ 1}
theorem isClosed_closedUnitSublevelSet (f : Polynomial ℝ) :
    IsClosed (closedUnitSublevelSet f) := by
  exact isClosed_le f.continuous.abs continuous_const
theorem closedUnitSublevelSet_rootReflection (f : Polynomial ℝ) :
    closedUnitSublevelSet (rootReflection f) =
      (fun x : ℝ ↦ -x) ⁻¹' closedUnitSublevelSet f := by
  ext x
  simp only [closedUnitSublevelSet, Set.mem_ofPred_eq, Set.mem_preimage]
  rw [abs_eval_rootReflection]
theorem sublevelSet_subset_closedUnitSublevelSet (f : Polynomial ℝ) :
    sublevelSet f ⊆ closedUnitSublevelSet f := by
  intro x hx
  change |f.eval x| < 1 at hx
  change |f.eval x| ≤ 1
  exact hx.le
theorem closedUnitSublevelSet_diff_sublevelSet_subset_levelSet
    (f : Polynomial ℝ) :
    closedUnitSublevelSet f \ sublevelSet f ⊆
      {x | |f.eval x| = 1} := by
  intro x hx
  exact le_antisymm hx.1 (le_of_not_gt hx.2)
theorem unitLevelSet_subset_rootSet_sq_sub_one
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    {x | |f.eval x| = 1} ⊆ rootSet (f ^ 2 - 1) := by
  intro x hx
  rw [mem_rootSet_iff, Polynomial.mem_roots (sq_sub_one_ne_zero hf)]
  change (f ^ 2 - 1).eval x = 0
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
  have hsquare : (f.eval x) ^ 2 = 1 := by
    rw [← sq_abs, hx]
    norm_num
  linarith
theorem volume_closedUnitSublevelSet_diff_sublevelSet
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    volume (closedUnitSublevelSet f \ sublevelSet f) = 0 := by
  apply measure_mono_null
    (closedUnitSublevelSet_diff_sublevelSet_subset_levelSet f |>.trans
      (unitLevelSet_subset_rootSet_sq_sub_one hf))
  exact volume_rootSet (f ^ 2 - 1)
theorem volume_closedUnitSublevelSet
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    volume (closedUnitSublevelSet f) = sublevelVolume f := by
  rw [sublevelVolume]
  exact (measure_eq_measure_of_null_diff
    (sublevelSet_subset_closedUnitSublevelSet f)
    (volume_closedUnitSublevelSet_diff_sublevelSet hf)).symm
theorem closedUnitSublevelSet_subset_Icc
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    closedUnitSublevelSet f ⊆ Icc (-2 : ℝ) 2 := by
  intro x hx
  have hroots : f.roots ≠ 0 := roots_ne_zero hf
  constructor
  · apply le_of_not_gt
    intro hxLeft
    have hfactor : ∀ r ∈ f.roots, (1 : ℝ) < |x - r| := by
      intro r hr
      have hrIcc := hf.root_mem_Icc hr
      rw [abs_of_nonpos (by linarith [hrIcc.1])]
      linarith [hrIcc.1]
    have hprod := one_lt_multiset_map_prod f.roots
      (fun r ↦ |x - r|) hroots hfactor
    have habs : 1 < |f.eval x| := by
      rw [hf.abs_eval_eq_prod_abs_roots]
      simpa using! hprod
    exact (not_lt_of_ge hx) habs
  · apply le_of_not_gt
    intro hxRight
    have hfactor : ∀ r ∈ f.roots, (1 : ℝ) < |x - r| := by
      intro r hr
      have hrIcc := hf.root_mem_Icc hr
      rw [abs_of_nonneg (by linarith [hrIcc.2])]
      linarith [hrIcc.2]
    have hprod := one_lt_multiset_map_prod f.roots
      (fun r ↦ |x - r|) hroots hfactor
    have habs : 1 < |f.eval x| := by
      rw [hf.abs_eval_eq_prod_abs_roots]
      simpa using! hprod
    exact (not_lt_of_ge hx) habs
theorem isCompact_closedUnitSublevelSet
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    IsCompact (closedUnitSublevelSet f) :=
  isCompact_Icc.of_isClosed_subset
    (isClosed_closedUnitSublevelSet f)
    (closedUnitSublevelSet_subset_Icc hf)
theorem closedUnitSublevelSet_nonempty
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    (closedUnitSublevelSet f).Nonempty := by
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (roots_ne_zero hf)
  refine ⟨r, ?_⟩
  change |f.eval r| ≤ 1
  rw [(Polynomial.mem_roots hf.monic.ne_zero).mp hr]
  norm_num
def closedUnitSublevelLeft (f : Polynomial ℝ) (hf : IsAdmissible f) : ℝ :=
  Classical.choose ((isCompact_closedUnitSublevelSet hf).exists_isLeast
    (closedUnitSublevelSet_nonempty hf))
def closedUnitSublevelRight (f : Polynomial ℝ) (hf : IsAdmissible f) : ℝ :=
  Classical.choose ((isCompact_closedUnitSublevelSet hf).exists_isGreatest
    (closedUnitSublevelSet_nonempty hf))
theorem closedUnitSublevelLeft_isLeast
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    IsLeast (closedUnitSublevelSet f) (closedUnitSublevelLeft f hf) :=
  Classical.choose_spec ((isCompact_closedUnitSublevelSet hf).exists_isLeast
    (closedUnitSublevelSet_nonempty hf))
theorem closedUnitSublevelRight_isGreatest
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    IsGreatest (closedUnitSublevelSet f) (closedUnitSublevelRight f hf) :=
  Classical.choose_spec ((isCompact_closedUnitSublevelSet hf).exists_isGreatest
    (closedUnitSublevelSet_nonempty hf))
theorem closedUnitSublevelSet_subset_endpoints
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    closedUnitSublevelSet f ⊆
      Icc (closedUnitSublevelLeft f hf) (closedUnitSublevelRight f hf) := by
  intro x hx
  exact ⟨(closedUnitSublevelLeft_isLeast hf).2 hx,
    (closedUnitSublevelRight_isGreatest hf).2 hx⟩
theorem closedUnitSublevelLeft_rootReflection
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    closedUnitSublevelLeft (rootReflection f) hf.reflection =
      -closedUnitSublevelRight f hf := by
  have hleast : IsLeast (closedUnitSublevelSet (rootReflection f))
      (-closedUnitSublevelRight f hf) := by
    constructor
    · rw [closedUnitSublevelSet_rootReflection]
      change -(-closedUnitSublevelRight f hf) ∈ closedUnitSublevelSet f
      simpa using! (closedUnitSublevelRight_isGreatest hf).1
    · intro x hx
      rw [closedUnitSublevelSet_rootReflection] at hx
      change -x ∈ closedUnitSublevelSet f at hx
      have hmax := (closedUnitSublevelRight_isGreatest hf).2 hx
      linarith
  exact (closedUnitSublevelLeft_isLeast hf.reflection).unique hleast
theorem closedUnitSublevelRight_rootReflection
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    closedUnitSublevelRight (rootReflection f) hf.reflection =
      -closedUnitSublevelLeft f hf := by
  have hgreatest : IsGreatest (closedUnitSublevelSet (rootReflection f))
      (-closedUnitSublevelLeft f hf) := by
    constructor
    · rw [closedUnitSublevelSet_rootReflection]
      change -(-closedUnitSublevelLeft f hf) ∈ closedUnitSublevelSet f
      simpa using! (closedUnitSublevelLeft_isLeast hf).1
    · intro x hx
      rw [closedUnitSublevelSet_rootReflection] at hx
      change -x ∈ closedUnitSublevelSet f at hx
      have hmin := (closedUnitSublevelLeft_isLeast hf).2 hx
      linarith
  exact (closedUnitSublevelRight_isGreatest hf.reflection).unique hgreatest
theorem closedUnitSublevel_diameter_gt_of_volume_gt
    {f : Polynomial ℝ} (hf : IsAdmissible f) {c : ℝ}
    (hc : 0 ≤ c)
    (hvolume : ENNReal.ofReal c < sublevelVolume f) :
    c < closedUnitSublevelRight f hf - closedUnitSublevelLeft f hf := by
  rw [← volume_closedUnitSublevelSet hf] at hvolume
  have hmeasure := measure_mono (μ := volume)
    (closedUnitSublevelSet_subset_endpoints hf)
  rw [Real.volume_Icc] at hmeasure
  have hofReal :
      ENNReal.ofReal c < ENNReal.ofReal
        (closedUnitSublevelRight f hf - closedUnitSublevelLeft f hf) :=
    hvolume.trans_le hmeasure
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).mp hofReal
theorem closedUnitSublevel_extreme_dichotomy
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hvolume : ENNReal.ofReal (2 * Real.sqrt 2) < sublevelVolume f) :
    closedUnitSublevelLeft f hf < -Real.sqrt 2 ∨
      Real.sqrt 2 < closedUnitSublevelRight f hf := by
  have hdiam := closedUnitSublevel_diameter_gt_of_volume_gt hf
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hvolume
  by_cases hleft : closedUnitSublevelLeft f hf < -Real.sqrt 2
  · exact Or.inl hleft
  · right
    have hleft' : -Real.sqrt 2 ≤ closedUnitSublevelLeft f hf :=
      le_of_not_gt hleft
    linarith
theorem exists_left_oriented_of_volume_gt
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hvolume : ENNReal.ofReal (2 * Real.sqrt 2) < sublevelVolume f) :
    ∃ g : Polynomial ℝ, ∃ hg : IsAdmissible g,
      sublevelVolume g = sublevelVolume f ∧
        closedUnitSublevelLeft g hg < -Real.sqrt 2 := by
  rcases closedUnitSublevel_extreme_dichotomy hf hvolume with
    hleft | hright
  · exact ⟨f, hf, rfl, hleft⟩
  · refine ⟨rootReflection f, hf.reflection,
      sublevelVolume_rootReflection f, ?_⟩
    rw [closedUnitSublevelLeft_rootReflection hf]
    linarith
def leftNormalizedClosedTarget
    (f : Polynomial ℝ) (hf : IsAdmissible f) : Set ℝ :=
  {x | x + closedUnitSublevelLeft f hf ∈ closedUnitSublevelSet f}
def taoNormalizedCenter (f : Polynomial ℝ) (hf : IsAdmissible f) : ℝ :=
  -closedUnitSublevelLeft f hf
def taoNormalizedSourceLeft
    (f : Polynomial ℝ) (hf : IsAdmissible f) : ℝ :=
  taoNormalizedCenter f hf - 1
def taoNormalizedRightTarget
    (f : Polynomial ℝ) (hf : IsAdmissible f) : Set ℝ :=
  leftNormalizedClosedTarget f hf ∩ Ici (taoNormalizedSourceLeft f hf)
theorem isClosed_leftNormalizedClosedTarget
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    IsClosed (leftNormalizedClosedTarget f hf) := by
  exact (isClosed_closedUnitSublevelSet f).preimage
    (continuous_id.add continuous_const)
theorem volume_leftNormalizedClosedTarget
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    volume (leftNormalizedClosedTarget f hf) = sublevelVolume f := by
  rw [leftNormalizedClosedTarget]
  change volume ((fun x : ℝ ↦ x + closedUnitSublevelLeft f hf) ⁻¹'
    closedUnitSublevelSet f) = _
  rw [measure_preimage_add_right]
  exact volume_closedUnitSublevelSet hf
theorem leftNormalizedClosedTarget_subset_Ici_zero
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    leftNormalizedClosedTarget f hf ⊆ Ici (0 : ℝ) := by
  intro x hx
  have hleast := (closedUnitSublevelLeft_isLeast hf).2 hx
  change 0 ≤ x
  linarith
theorem zero_mem_leftNormalizedClosedTarget
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    0 ∈ leftNormalizedClosedTarget f hf := by
  change 0 + closedUnitSublevelLeft f hf ∈ closedUnitSublevelSet f
  simpa only [zero_add] using!
    (closedUnitSublevelLeft_isLeast hf).1
theorem taoNormalizedCenter_gt_sqrt_two
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : closedUnitSublevelLeft f hf < -Real.sqrt 2) :
    Real.sqrt 2 < taoNormalizedCenter f hf := by
  unfold taoNormalizedCenter
  linarith
theorem taoNormalizedSourceLeft_pos
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : closedUnitSublevelLeft f hf < -Real.sqrt 2) :
    0 < taoNormalizedSourceLeft f hf := by
  unfold taoNormalizedSourceLeft taoNormalizedCenter
  linarith [one_lt_sqrt_two]
theorem taoNormalizedSourceLeft_lt_upperEdge
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    taoNormalizedSourceLeft f hf < taoUpperEdge := by
  have hleftMem := (closedUnitSublevelLeft_isLeast hf).1
  have hleftBound := (closedUnitSublevelSet_subset_Icc hf hleftMem).1
  unfold taoNormalizedSourceLeft taoNormalizedCenter taoUpperEdge
  linarith [one_lt_sqrt_two]
theorem taoNormalizedRightTarget_subset_Ici
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    taoNormalizedRightTarget f hf ⊆
      Ici (taoNormalizedSourceLeft f hf) :=
  inter_subset_right
theorem taoNormalizedRightTarget_mass
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hvolume : ENNReal.ofReal taoUpperEdge < sublevelVolume f) :
    ENNReal.ofReal
        (taoUpperEdge - taoNormalizedSourceLeft f hf) <
      volume (taoNormalizedRightTarget f hf) := by
  let A := leftNormalizedClosedTarget f hf
  let l := taoNormalizedSourceLeft f hf
  let E := taoNormalizedRightTarget f hf
  have hl0 : 0 ≤ l := (taoNormalizedSourceLeft_pos hf hleft).le
  have hlM : l ≤ taoUpperEdge :=
    (taoNormalizedSourceLeft_lt_upperEdge hf).le
  have hAvolume : volume A = sublevelVolume f :=
    volume_leftNormalizedClosedTarget hf
  have hAsubset : A ⊆ Ici (0 : ℝ) :=
    leftNormalizedClosedTarget_subset_Ici_zero hf
  have hsplit : A = (A ∩ Iio l) ∪ E := by
    ext x
    constructor
    · intro hx
      by_cases hxl : x < l
      · exact Or.inl ⟨hx, hxl⟩
      · exact Or.inr ⟨hx, le_of_not_gt hxl⟩
    · rintro (hx | hx) <;> exact hx.1
  have hleftPart : volume (A ∩ Iio l) ≤ ENNReal.ofReal l := by
    calc
      volume (A ∩ Iio l) ≤ volume (Ico (0 : ℝ) l) := by
        apply measure_mono
        intro x hx
        exact ⟨hAsubset hx.1, hx.2⟩
      _ = ENNReal.ofReal l := by
        rw [Real.volume_Ico]
        simp
  by_contra hnot
  have hE : volume E ≤ ENNReal.ofReal (taoUpperEdge - l) :=
    le_of_not_gt hnot
  have hAle : volume A ≤ ENNReal.ofReal taoUpperEdge := by
    calc
      volume A = volume ((A ∩ Iio l) ∪ E) :=
        congrArg volume hsplit
      _ ≤ volume (A ∩ Iio l) + volume E :=
        measure_union_le (μ := (volume : Measure ℝ))
          (A ∩ Iio l) E
      _ ≤ ENNReal.ofReal l + ENNReal.ofReal (taoUpperEdge - l) :=
        show _ from add_le_add hleftPart hE
      _ = ENNReal.ofReal taoUpperEdge := by
        rw [← ENNReal.ofReal_add hl0 (sub_nonneg.mpr hlM)]
        congr 1
        ring
  rw [hAvolume] at hAle
  exact (not_le_of_gt hvolume) hAle
theorem taoEmpiricalPotential_nonneg_iff_mem_closedUnitSublevelSet
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    {x : ℝ} (hx : x ∉ rootSet f) :
    0 ≤ taoEmpiricalPotential f hf x ↔
      x ∈ closedUnitSublevelSet f := by
  have hdegree : 0 < (f.natDegree : ℝ) := by
    exact_mod_cast hf.monic.natDegree_pos.mpr hf.ne_one
  have hinv : 0 < (f.natDegree : ℝ)⁻¹ := inv_pos.mpr hdegree
  rw [taoEmpiricalPotential_eq_neg_empiricalPotential,
    empiricalPotential, ← log_abs_eval_eq_sum_log_abs_roots hf hx]
  simp only [neg_nonneg]
  change (f.natDegree : ℝ)⁻¹ * Real.log |f.eval x| ≤ 0 ↔
    |f.eval x| ≤ 1
  constructor
  · intro hproduct
    apply (Real.log_nonpos_iff (abs_nonneg (f.eval x))).mp
    by_contra hlog
    have hlogPos : 0 < Real.log |f.eval x| := lt_of_not_ge hlog
    exact (not_lt_of_ge hproduct) (mul_pos hinv hlogPos)
  · intro habs
    exact mul_nonpos_of_nonneg_of_nonpos hinv.le
      ((Real.log_nonpos_iff (abs_nonneg (f.eval x))).mpr habs)
theorem ae_taoEmpiricalPotential_nonneg_on_closedUnitSublevelSet
    {f : Polynomial ℝ} (hf : IsAdmissible f) (ν : Measure ℝ)
    (hroots : ν (rootSet f) = 0) :
    ∀ᵐ x ∂ν, x ∈ closedUnitSublevelSet f →
      0 ≤ taoEmpiricalPotential f hf x := by
  have hnotRoot : ∀ᵐ x ∂ν, x ∉ rootSet f := by
    apply ae_iff.mpr
    simpa only [not_not] using! hroots
  filter_upwards [hnotRoot] with x hx hclosed
  exact (taoEmpiricalPotential_nonneg_iff_mem_closedUnitSublevelSet
    hf hx).mpr hclosed
end
end Erdos1038
end
section
open scoped BigOperators
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def taoFiniteTrialPotential {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * (-Real.log |t - a i|)
def taoTrialMeasurePotential (ν : Measure ℝ) (t : ℝ) : ℝ :=
  -∫ x, Real.log |t - x| ∂ν
private lemma integrable_multiset_kernel_sum
    (ν : Measure ℝ) (s : Multiset ℝ) (g : ℝ → ℝ → ℝ)
    (hg : ∀ r ∈ s, Integrable (g r) ν) :
    Integrable (fun x ↦ (s.map fun r ↦ g r x).sum) ν := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
      have hr : Integrable (g r) ν := hg r (by simp)
      have hs : ∀ q ∈ s, Integrable (g q) ν := by
        intro q hq
        exact hg q (by simp [hq])
      simpa only [Multiset.map_cons, Multiset.sum_cons] using! hr.add (ih hs)
private lemma integral_multiset_kernel_sum
    (ν : Measure ℝ) (s : Multiset ℝ) (g : ℝ → ℝ → ℝ)
    (hg : ∀ r ∈ s, Integrable (g r) ν) :
    (∫ x, (s.map fun r ↦ g r x).sum ∂ν) =
      (s.map fun r ↦ ∫ x, g r x ∂ν).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
      have hr : Integrable (g r) ν := hg r (by simp)
      have hs : ∀ q ∈ s, Integrable (g q) ν := by
        intro q hq
        exact hg q (by simp [hq])
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [integral_add hr (integrable_multiset_kernel_sum ν s g hs), ih hs]
theorem tao_empirical_measure_trial_duality
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (hkernel : ∀ r ∈ f.roots,
      Integrable (fun x ↦ Real.log |x - r|) ν) :
    (∫ x, taoEmpiricalPotential f hf x ∂ν) =
      (f.natDegree : ℝ)⁻¹ *
        (f.roots.map (taoTrialMeasurePotential ν)).sum := by
  have hkernelNeg : ∀ r ∈ f.roots,
      Integrable (fun x ↦ -Real.log |x - r|) ν := by
    intro r hr
    exact (hkernel r hr).neg
  have hsum := integral_multiset_kernel_sum ν f.roots
    (fun r x ↦ -Real.log |x - r|) hkernelNeg
  calc
    (∫ x, taoEmpiricalPotential f hf x ∂ν) =
        ∫ x, (f.natDegree : ℝ)⁻¹ *
          (f.roots.map fun r ↦ -Real.log |x - r|).sum ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [taoEmpiricalPotential_eq_neg_empiricalPotential,
        empiricalPotential, Multiset.sum_map_neg]
      ring
    _ = (f.natDegree : ℝ)⁻¹ *
        (∫ x, (f.roots.map fun r ↦ -Real.log |x - r|).sum ∂ν) := by
      rw [integral_const_mul]
    _ = (f.natDegree : ℝ)⁻¹ *
        (f.roots.map fun r ↦
          ∫ x, -Real.log |x - r| ∂ν).sum := by
      rw [hsum]
    _ = (f.natDegree : ℝ)⁻¹ *
        (f.roots.map (taoTrialMeasurePotential ν)).sum := by
      congr 1
      congr 1
      apply Multiset.map_congr rfl
      intro r _
      unfold taoTrialMeasurePotential
      rw [integral_neg]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      rw [abs_sub_comm]
theorem tao_empirical_measure_trial_pairing_neg
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (hkernel : ∀ r ∈ f.roots,
      Integrable (fun x ↦ Real.log |x - r|) ν)
    (htrial : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoTrialMeasurePotential ν t < 0) :
    (∫ x, taoEmpiricalPotential f hf x ∂ν) < 0 := by
  rw [tao_empirical_measure_trial_duality f hf ν hkernel]
  have hroots : f.roots ≠ 0 := roots_ne_zero hf
  have hsum :
      (f.roots.map (taoTrialMeasurePotential ν)).sum < 0 := by
    have hlt := Multiset.sum_lt_sum_of_nonempty
      (s := f.roots) (f := taoTrialMeasurePotential ν)
      (g := fun _ ↦ (0 : ℝ)) hroots
      (fun r hr ↦ htrial r (hf.root_mem_Icc hr))
    simpa using! hlt
  have hdegree : 0 < (f.natDegree : ℝ) := by
    exact_mod_cast hf.monic.natDegree_pos.mpr hf.ne_one
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hdegree) hsum
theorem not_taoEmpiricalPotential_nonneg_ae_of_measure_trial
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (hkernel : ∀ r ∈ f.roots,
      Integrable (fun x ↦ Real.log |x - r|) ν)
    (htrial : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoTrialMeasurePotential ν t < 0) :
    ¬ ∀ᵐ x ∂ν, 0 ≤ taoEmpiricalPotential f hf x := by
  have hpair := tao_empirical_measure_trial_pairing_neg
    f hf ν hkernel htrial
  intro hnonneg
  exact (not_lt_of_ge (integral_nonneg_of_ae hnonneg)) hpair
private lemma multiset_sum_finset_sum_comm
    {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (s : Multiset ℝ) (F : ι → ℝ → α) :
    (s.map fun r ↦ ∑ i, F i r).sum =
      ∑ i, (s.map fun r ↦ F i r).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih,
        Finset.sum_add_distrib]
theorem tao_empirical_finite_trial_duality
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ) :
    (∑ i, w i * taoEmpiricalPotential f hf (a i)) =
      (f.natDegree : ℝ)⁻¹ *
        (f.roots.map (taoFiniteTrialPotential w a)).sum := by
  simp_rw [taoEmpiricalPotential_eq_neg_empiricalPotential,
    empiricalPotential]
  have hcomm := multiset_sum_finset_sum_comm f.roots
    (fun i r ↦ w i * (-Real.log |r - a i|))
  calc
    ∑ i, w i *
        (-((f.natDegree : ℝ)⁻¹ *
          (f.roots.map fun r ↦ Real.log |a i - r|).sum)) =
        (f.natDegree : ℝ)⁻¹ *
          ∑ i, w i *
            (-(f.roots.map fun r ↦ Real.log |a i - r|).sum) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (f.natDegree : ℝ)⁻¹ *
          ∑ i, (f.roots.map fun r ↦
            w i * (-Real.log |r - a i|)).sum := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Multiset.sum_map_mul_left]
      congr 1
      calc
        -(f.roots.map fun r ↦ Real.log |a i - r|).sum =
            (f.roots.map fun r ↦ -Real.log |a i - r|).sum := by
          rw [Multiset.sum_map_neg]
        _ = (f.roots.map fun r ↦ -Real.log |r - a i|).sum := by
          congr 1
          apply Multiset.map_congr rfl
          intro r _
          rw [abs_sub_comm]
    _ = (f.natDegree : ℝ)⁻¹ *
        (f.roots.map (taoFiniteTrialPotential w a)).sum := by
      rw [← hcomm]
      rfl
theorem tao_empirical_finite_trial_pairing_neg
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ)
    (htrial : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w a t < 0) :
    (∑ i, w i * taoEmpiricalPotential f hf (a i)) < 0 := by
  rw [tao_empirical_finite_trial_duality f hf w a]
  have hroots : f.roots ≠ 0 := roots_ne_zero hf
  have hsum :
      (f.roots.map (taoFiniteTrialPotential w a)).sum < 0 := by
    have hlt := Multiset.sum_lt_sum_of_nonempty
      (s := f.roots) (f := taoFiniteTrialPotential w a)
      (g := fun _ ↦ (0 : ℝ)) hroots
      (fun r hr ↦ htrial r (hf.root_mem_Icc hr))
    simpa using! hlt
  have hdegree : 0 < (f.natDegree : ℝ) := by
    exact_mod_cast hf.monic.natDegree_pos.mpr hf.ne_one
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hdegree) hsum
theorem exists_positive_trial_atom_taoEmpiricalPotential_neg
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (htrial : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w a t < 0) :
    ∃ i, 0 < w i ∧ taoEmpiricalPotential f hf (a i) < 0 := by
  have hpair := tao_empirical_finite_trial_pairing_neg f hf w a htrial
  have hex : ∃ i, w i * taoEmpiricalPotential f hf (a i) < 0 := by
    by_cases h : ∃ i, w i * taoEmpiricalPotential f hf (a i) < 0
    · exact h
    · push_neg at h
      exact False.elim
        ((not_lt_of_ge (Finset.sum_nonneg fun i _ ↦ h i)) hpair)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_, ?_⟩
  · rcases (mul_neg_iff.mp hi) with hcase | hcase
    · exact hcase.1
    · exact False.elim ((not_lt_of_ge (hw i)) hcase.1)
  · rcases (mul_neg_iff.mp hi) with hcase | hcase
    · exact hcase.2
    · exact False.elim ((not_lt_of_ge (hw i)) hcase.1)
theorem finite_trial_support_not_subset_taoEmpiricalPotential_nonneg
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (htrial : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w a t < 0) :
    ¬ {x | ∃ i, 0 < w i ∧ a i = x} ⊆
      {x | 0 ≤ taoEmpiricalPotential f hf x} := by
  obtain ⟨i, hwi, hi⟩ :=
    exists_positive_trial_atom_taoEmpiricalPotential_neg
      f hf w a hw htrial
  intro hsubset
  exact (not_le_of_gt hi) (hsubset ⟨i, hwi, rfl⟩)
theorem taoFiniteTrialPotential_locations_sub
    {ι : Type*} [Fintype ι] (w a : ι → ℝ) (c r : ℝ) :
    taoFiniteTrialPotential w (fun i ↦ a i - c) r =
      taoFiniteTrialPotential w a (r + c) := by
  unfold taoFiniteTrialPotential
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  congr 1
  ring_nf
theorem exists_translated_trial_atom_taoEmpiricalPotential_neg
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (htrial : ∀ t ∈ Icc (c - 1) (c + 1),
      taoFiniteTrialPotential w a t < 0) :
    ∃ i, 0 < w i ∧
      taoEmpiricalPotential f hf (a i - c) < 0 := by
  have hshifted : ∀ r ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w (fun i ↦ a i - c) r < 0 := by
    intro r hr
    rw [taoFiniteTrialPotential_locations_sub]
    apply htrial (r + c)
    constructor <;> linarith [hr.1, hr.2]
  exact exists_positive_trial_atom_taoEmpiricalPotential_neg
    f hf w (fun i ↦ a i - c) hw hshifted
def taoTwoAtomWeights (C : ℝ) : Fin 2 → ℝ := ![1, C]
def taoTwoAtomLocations (M : ℝ) : Fin 2 → ℝ := ![0, M]
theorem taoFiniteTrialPotential_twoAtom
    {M C t : ℝ} :
    taoFiniteTrialPotential (taoTwoAtomWeights C)
      (taoTwoAtomLocations M) t = taoTwoAtomTrialPotential M C t := by
  have hlog : Real.log (t - M) = Real.log (M - t) := by
    rw [show t - M = -(M - t) by ring, Real.log_neg_eq_log]
  simp [taoFiniteTrialPotential, taoTwoAtomWeights, taoTwoAtomLocations,
    Fin.sum_univ_two, hlog]
  unfold taoTwoAtomTrialPotential
  ring_nf
theorem exists_twoAtom_taoEmpiricalPotential_neg_of_translated_trial
    (f : Polynomial ℝ) (hf : IsAdmissible f) {M C c : ℝ}
    (hC : 0 ≤ C)
    (htrial : ∀ t ∈ Icc (c - 1) (c + 1),
      taoTwoAtomTrialPotential M C t < 0) :
    ∃ x, (x = -c ∨ x = M - c) ∧
      taoEmpiricalPotential f hf x < 0 := by
  have hw : ∀ i, 0 ≤ taoTwoAtomWeights C i := by
    intro i
    fin_cases i <;> simp [taoTwoAtomWeights, hC]
  have hfinite : ∀ t ∈ Icc (c - 1) (c + 1),
      taoFiniteTrialPotential (taoTwoAtomWeights C)
        (taoTwoAtomLocations M) t < 0 := by
    intro t ht
    rw [taoFiniteTrialPotential_twoAtom]
    exact htrial t ht
  obtain ⟨i, hwi, hi⟩ :=
    exists_translated_trial_atom_taoEmpiricalPotential_neg
      f hf (taoTwoAtomWeights C) (taoTwoAtomLocations M) c hw hfinite
  refine ⟨taoTwoAtomLocations M i - c, ?_, hi⟩
  fin_cases i
  · left
    simp [taoTwoAtomLocations]
  · right
    simp [taoTwoAtomLocations]
theorem exists_tao_case_one_point_taoEmpiricalPotential_neg
    (f : Polynomial ℝ) (hf : IsAdmissible f) {t0 : ℝ}
    (ht0Lower : Real.sqrt 2 < t0)
    (ht0Upper : t0 < taoCaseOneCeiling)
    (hratio :
      -Real.log (t0 - 1) /
          Real.log (taoUpperEdge - (t0 - 1)) <
        Real.log (t0 + 1) /
          (-Real.log (taoUpperEdge - (t0 + 1)))) :
    ∃ x, (x = -t0 ∨ x = taoUpperEdge - t0) ∧
      taoEmpiricalPotential f hf x < 0 := by
  obtain ⟨C, hC, htrial⟩ :=
    exists_tao_case_one_twoAtomTrial ht0Lower ht0Upper hratio
  exact exists_twoAtom_taoEmpiricalPotential_neg_of_translated_trial
    f hf hC htrial
theorem taoFiniteTrialPotential_comp_le
    {ι : Type*} [Fintype ι] (w a : ι → ℝ)
    (φ : ℝ → ℝ) {s₀ t : ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hdistance : ∀ i, 0 < w i →
      0 < |s₀ - a i| ∧ |s₀ - a i| ≤ |t - φ (a i)|) :
    taoFiniteTrialPotential w (φ ∘ a) t ≤
      taoFiniteTrialPotential w a s₀ := by
  unfold taoFiniteTrialPotential
  apply Finset.sum_le_sum
  intro i _
  by_cases hwi : w i = 0
  · simp [hwi]
  · have hwiPos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
    have hdist := hdistance i hwiPos
    have hlog :
        Real.log |s₀ - a i| ≤ Real.log |t - φ (a i)| :=
      Real.log_le_log hdist.1 hdist.2
    have hneg :
        -Real.log |t - φ (a i)| ≤ -Real.log |s₀ - a i| :=
      neg_le_neg hlog
    simpa only [Function.comp_apply] using!
      mul_le_mul_of_nonneg_left hneg (hw i)
theorem exists_pushed_trial_atom_taoEmpiricalPotential_neg
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ) (φ : ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (htrial : ∀ s ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w a s < 0)
    (hseparator : ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ s₀ ∈ Icc (-1 : ℝ) 1, ∀ i, 0 < w i →
        0 < |s₀ - a i| ∧ |s₀ - a i| ≤ |t - φ (a i)|) :
    ∃ i, 0 < w i ∧
      taoEmpiricalPotential f hf (φ (a i)) < 0 := by
  have hpushed : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w (φ ∘ a) t < 0 := by
    intro t ht
    obtain ⟨s₀, hs₀, hdistance⟩ := hseparator t ht
    exact (taoFiniteTrialPotential_comp_le w a φ hw hdistance).trans_lt
      (htrial s₀ hs₀)
  simpa only [Function.comp_apply] using!
    exists_positive_trial_atom_taoEmpiricalPotential_neg
      f hf w (φ ∘ a) hw hpushed
theorem not_all_pushed_trial_atoms_taoEmpiricalPotential_nonneg
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ) (φ : ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (htrial : ∀ s ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w a s < 0)
    (hseparator : ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ s₀ ∈ Icc (-1 : ℝ) 1, ∀ i, 0 < w i →
        0 < |s₀ - a i| ∧ |s₀ - a i| ≤ |t - φ (a i)|) :
    ¬ ∀ i, 0 < w i →
      0 ≤ taoEmpiricalPotential f hf (φ (a i)) := by
  obtain ⟨i, hwi, hi⟩ :=
    exists_pushed_trial_atom_taoEmpiricalPotential_neg
      f hf w a φ hw htrial hseparator
  intro hall
  exact (not_le_of_gt hi) (hall i hwi)
end
end Erdos1038
end
