import Mathlib

open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace IwaniecShift.ContinuousMass

/-- In the coordinate x = sqrt(s), each row integrates columns of constant height. -/
def radius (v : ℝ) := Real.sqrt (1+v^2)
def column (a : ℝ) (h : ℝ → ℝ≥0∞) (x v : ℝ) :=
  if x ∈ Icc a (radius v) then h v / ENNReal.ofReal (radius v) else 0
def step (a : ℝ) (h : ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ v, column a h x v
def mass (h : ℝ → ℝ≥0∞) := ∫⁻ x, h x

private theorem radius_one (v : ℝ) : 1 ≤ radius v := by
  unfold radius
  rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg v]

private theorem measurable_column (a : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (Function.uncurry (column a h)) := by
  change Measurable (fun p : ℝ × ℝ => if a ≤ p.1 ∧ p.1 ≤ radius p.2 then
    h p.2 / ENNReal.ofReal (radius p.2) else 0)
  have hr : Measurable (fun p : ℝ × ℝ => radius p.2) := by unfold radius; fun_prop
  exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst hr)) ((hh.comp measurable_snd).div hr.ennreal_ofReal) measurable_const

private theorem measurable_step (a : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (step a h) := (measurable_column a hh).lintegral_prod_right

/-- The lost interval has length a and its entire height equals the endpoint value. -/
theorem mass_step {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    mass (step a h) + ENNReal.ofReal a * step a h a = mass h := by
  have hr (v : ℝ) := ha'.trans (radius_one v)
  have hp (v : ℝ) : 0 < radius v := zero_lt_one.trans_le (radius_one v)
  have hheight : Measurable (fun v => h v / ENNReal.ofReal (radius v)) := by
    unfold radius; fun_prop
  unfold mass step
  rw [lintegral_lintegral_swap (measurable_column a hh).aemeasurable]
  have hcol (v : ℝ) : (∫⁻ x, column a h x v) =
      h v / ENNReal.ofReal (radius v) * ENNReal.ofReal (radius v-a) := by
    have eq (x : ℝ) : column a h x v = (Icc a (radius v)).indicator (fun _ => h v / ENNReal.ofReal (radius v)) x := by
      by_cases hx : x ∈ Icc a (radius v) <;> simp [column,hx]
    simp_rw [eq]
    rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
  simp_rw [hcol]
  have haC (v : ℝ) : column a h a v = h v / ENNReal.ofReal (radius v) := by
    simp [column,hr v]
  simp_rw [haC]
  rw [← lintegral_const_mul _ hheight,← lintegral_add_right (fun v : ℝ => h v / ENNReal.ofReal (radius v) * ENNReal.ofReal (radius v-a)) (g:=fun v : ℝ => ENNReal.ofReal a * (h v / ENNReal.ofReal (radius v))) (measurable_const.mul hheight)]
  apply lintegral_congr
  intro v
  rw [mul_comm (ENNReal.ofReal a),←mul_add,←ENNReal.ofReal_add (sub_nonneg.mpr (hr v)) ha,
    sub_add_cancel,ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (hp v)).ne' ENNReal.ofReal_ne_top]

def first (x : ℝ) : ℝ≥0∞ :=
  (Icc 0 (Real.sqrt 2)).indicator (fun x => ENNReal.ofReal (Real.sqrt 2-x)) x

private theorem first_measurable : Measurable first := by
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

private theorem first_mass : mass first = 1 := by
  let r := Real.sqrt 2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hc : Continuous (fun x : ℝ => r-x) := by fun_prop
  change (∫⁻ x, (Icc 0 r).indicator (fun x => ENNReal.ofReal (r-x)) x) = _
  rw [lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc) ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (fun x hx => sub_nonneg.mpr hx.2)))]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_sub (f:=fun _ : ℝ => r) (g:=fun x : ℝ => x) (continuous_const.intervalIntegrable 0 r) (continuous_id.intervalIntegrable 0 r),
    intervalIntegral.integral_const,integral_id]
  simp only [sub_zero,smul_eq_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  rw [show r*r - r^2/2 = 1 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]]
  simp

/-- Each pair starts with the lower row (s at least one), then takes an upper row. -/
def oddRow : ℕ → ℝ → ℝ≥0∞
  | 0 => first
  | n+1 => step 0 (step 1 (oddRow n))

def evenEndpoint (n : ℕ) := step 1 (oddRow n) 1

private theorem rows_measurable (n : ℕ) : Measurable (oddRow n) := by
  induction n with
  | zero => exact first_measurable
  | succ n ih => exact measurable_step _ (measurable_step _ ih)

/-- Every finite sum of continuous lower terminal coefficients is at most one. -/
theorem endpoint_budget (n : ℕ) :
    mass (oddRow n) + ∑ j ∈ range n, evenEndpoint j = 1 := by
  induction n with
  | zero => simpa [oddRow] using first_mass
  | succ n ih =>
    have hU := mass_step (a:=0) (by norm_num) (by norm_num) (measurable_step 1 (rows_measurable n))
    have hL := mass_step (a:=1) (by norm_num) (by norm_num) (rows_measurable n)
    simp only [ENNReal.ofReal_zero,zero_mul,add_zero] at hU
    simp only [ENNReal.ofReal_one,one_mul] at hL
    rw [oddRow,hU,sum_range_succ,add_comm (∑ j ∈ range n, evenEndpoint j),←add_assoc]
    change mass (step 1 (oddRow n)) + step 1 (oddRow n) 1 + _ = _
    rw [hL,ih]

end IwaniecShift.ContinuousMass
