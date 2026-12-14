import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

def shortMean (f : ℕ → ℂ) (x H : ℝ) : ℂ :=
  ((1 / H : ℝ) : ℂ) * ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n

def closedMean (f : ℕ → ℂ) (x H : ℝ) : ℂ :=
  ((1 / H : ℝ) : ℂ) * ∑ n ∈ Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊, f n

def phaseMean (t x H : ℝ) : ℂ :=
  ((1 / H : ℝ) : ℂ) * ∫ u in x..x + H, halaszPowerPhase (-t) u

def residual (f : ℕ → ℂ) (t : ℝ) (c : ℂ) (H x : ℝ) : ℂ :=
  shortMean f x H - phaseMean t x H * c

def errorRate (X H : ℝ) : ℝ :=
  (Real.log (Real.log H) / Real.log H) ^ 2 + 1 / (Real.log X) ^ (1 / 50 : ℝ)

theorem norm_shortMean_le (f : ℕ → ℂ) (hf : OneBounded f)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 0 < H) :
    ‖shortMean f x H‖ ≤ (H + 1) / H := by
  have hsum : ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ ≤
      ((Ioc ⌊x⌋₊ ⌊x + H⌋₊).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (norm_sum_le _ f).trans (sum_le_sum fun n hn =>
        hf n (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hn).1))
  rw [shortMean, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simpa only [one_div, inv_mul_eq_div] using
    mul_le_mul_of_nonneg_left (hsum.trans (mellin_short_interval_card_le hx hH.le))
      (by positivity : 0 ≤ 1 / H)

private theorem closedWindow_card_le {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    ((Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊).card : ℝ) ≤ H + 1 := by
  let a := max 1 ⌈x⌉₊
  let b := ⌊x + H⌋₊
  change ((Icc a b).card : ℝ) ≤ H + 1
  by_cases hab : a ≤ b
  · have hlo : x ≤ (a : ℝ) :=
      (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 1 ⌈x⌉₊)
    have hhi : (b : ℝ) ≤ x + H := Nat.floor_le (add_nonneg hx hH)
    rw [Nat.card_Icc, Nat.cast_sub (hab.trans (Nat.le_succ b)), Nat.cast_succ]
    linarith
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab), card_empty, Nat.cast_zero]
    linarith

theorem norm_closedMean_le (f : ℕ → ℂ) (hf : OneBounded f)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 0 < H) :
    ‖closedMean f x H‖ ≤ (H + 1) / H := by
  have hsum : ‖∑ n ∈ Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊, f n‖ ≤
      ((Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (norm_sum_le _ f).trans (sum_le_sum fun n hn =>
        hf n ((le_max_left 1 ⌈x⌉₊).trans (mem_Icc.mp hn).1))
  rw [closedMean, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simpa only [one_div, inv_mul_eq_div] using
    mul_le_mul_of_nonneg_left (hsum.trans (closedWindow_card_le hx hH.le))
      (by positivity : 0 ≤ 1 / H)

theorem norm_phaseMean_le (t x : ℝ) {H : ℝ} (hH : 0 < H) :
    ‖phaseMean t x H‖ ≤ 1 := by
  rw [phaseMean, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h := halasz_power_phase_integral_norm (-t) x (x + H)
  rw [add_sub_cancel_left, abs_of_pos hH] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

theorem intervalIntegrable_powerPhase (t a b : ℝ) :
    IntervalIntegrable (halaszPowerPhase t) volume a b := by
  apply (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
  · unfold halaszPowerPhase
    fun_prop
  · exact Filter.Eventually.of_forall (fun x => by simp)

theorem continuous_phaseMean (t H : ℝ) : Continuous (fun x => phaseMean t x H) := by
  have hi := intervalIntegrable_powerPhase (-t)
  let F := fun y : ℝ => ∫ u in (0 : ℝ)..y, halaszPowerPhase (-t) u
  have hF : Continuous F := intervalIntegral.continuous_primitive hi 0
  have he (x : ℝ) : phaseMean t x H = ((1 / H : ℝ) : ℂ) * (F (x + H) - F x) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x + H))
    unfold phaseMean
    congr 1
    dsimp only [F]
    exact eq_sub_of_add_eq' h
  simp_rw [he]
  exact continuous_const.mul ((hF.comp (continuous_id.add_const H)).sub hF)

theorem measurable_shortMean (f : ℕ → ℂ) (H : ℝ) : Measurable (fun x => shortMean f x H) := by
  have hm : Measurable (fun p : ℕ × ℕ => ∑ n ∈ Ioc p.1 p.2, f n) :=
    measurable_of_countable _
  exact (hm.comp (Nat.measurable_floor.prodMk
    (measurable_id.add_const H).nat_floor)).const_mul _

theorem measurable_closedMean (f : ℕ → ℂ) (H : ℝ) : Measurable (fun x => closedMean f x H) := by
  have hm : Measurable (fun p : ℕ × ℕ => ∑ n ∈ Icc (max 1 p.1) p.2, f n) :=
    measurable_of_countable _
  exact (hm.comp (Nat.measurable_ceil.prodMk
    (measurable_id.add_const H).nat_floor)).const_mul _

theorem intervalIntegrable_residual_sq (f : ℕ → ℂ) (hf : OneBounded f)
    (t : ℝ) (c : ℂ) {H a b : ℝ} (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => ‖residual f t c H x‖ ^ 2) volume a b := by
  have hm := (measurable_shortMean f H).sub ((continuous_phaseMean t H).measurable.mul_const c)
  refine (intervalIntegrable_const (c := ((H + 1) / H + ‖c‖) ^ 2)).mono_fun'
    ((hm.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hx' : min a b < x := (show x ∈ Set.Ioc (min a b) (max a b) from hx).1
  have h := norm_shortMean_le f hf ((le_min ha hb).trans hx'.le) hH
  have hp := norm_phaseMean_le t x hH
  have ht : ‖residual f t c H x‖ ≤ (H + 1) / H + ‖c‖ := by
    unfold residual
    exact (norm_sub_le _ _).trans (add_le_add h
      (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hp))
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using
    pow_le_pow_left₀ (norm_nonneg _) ht 2

theorem closedMean_eq_shortMean {x H : ℝ} (hx : 0 < x)
    (hxn : x ∉ Set.range (fun n : ℕ => (n : ℝ))) (f : ℕ → ℂ) :
    closedMean f x H = shortMean f x H := by
  have hf : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx.le)
    (fun he => hxn ⟨_, he⟩)
  have hc : ⌈x⌉₊ = ⌊x⌋₊ + 1 :=
    le_antisymm (Nat.ceil_le_floor_add_one x) (Nat.add_one_le_ceil_iff.mpr hf)
  unfold closedMean shortMean
  congr 2
  rw [max_eq_right (Nat.one_le_ceil_iff.mpr hx), hc]
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

private theorem closedMean_sub_shortMean_le (f : ℕ → ℂ) (hf : OneBounded f)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    ‖closedMean f x H - shortMean f x H‖ ≤ 1 / H := by
  by_cases hh : x ∈ Set.range (fun n : ℕ => (n : ℝ))
  · obtain ⟨n, rfl⟩ := hh
    change (0 : ℝ) < (n : ℝ) at hx
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hx)
    have hn' : n ≤ ⌊(n : ℝ) + H⌋₊ := Nat.le_floor (by linarith)
    rw [closedMean, shortMean, Nat.ceil_natCast, Nat.floor_natCast, max_eq_right hn,
      Icc_eq_cons_Ioc hn', sum_cons, mul_add, add_sub_cancel_right, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hf n hn)
  · rw [closedMean_eq_shortMean hx hh, sub_self, norm_zero]
    positivity

theorem closedVariance_le (f : ℕ → ℂ) (hf : OneBounded f) (t : ℝ)
    {X H : ℝ} (hX : 0 < X) (hH : 0 < H) :
    (∫ x in X..2 * X,
      ‖closedMean f x H - phaseMean t x H * closedMean (fun n => f n * halaszPowerPhase t n) X X‖ ^ 2)
      ≤ 2 * (∫ x in X..2 * X,
        ‖residual f t (shortMean (fun n => f n * halaszPowerPhase t n) X X) H x‖ ^ 2)
        + 2 / X := by
  let g := fun n : ℕ => f n * halaszPowerPhase t n
  have hg : OneBounded g := by
    intro n hn
    simpa only [g, norm_mul, halasz_power_phase_norm, mul_one] using hf n hn
  have hd := closedMean_sub_shortMean_le g hg hX hX
  let c := shortMean g X X
  let d := closedMean g X X
  let A := fun x => ‖residual f t c H x‖ ^ 2
  have hi : IntervalIntegrable A volume X (2 * X) :=
    intervalIntegrable_residual_sq f hf t c hH hX.le (by linarith)
  have hcount : (Set.range (fun n : ℕ => (n : ℝ))).Countable := Set.countable_range _
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range (fun n : ℕ => (n : ℝ)) :=
    hcount.ae_notMem volume
  have hbound (x : ℝ) : ‖shortMean f x H - phaseMean t x H * d‖ ^ 2 ≤
      2 * A x + 2 * (1 / X) ^ 2 := by
    have hp : ‖phaseMean t x H * (d - c)‖ ≤ 1 / X := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_phaseMean_le t x hH)).trans hd
    have he : shortMean f x H - phaseMean t x H * d =
        residual f t c H x - phaseMean t x H * (d - c) := by
      unfold residual
      ring
    have hn := (norm_sub_le (residual f t c H x) (phaseMean t x H * (d - c))).trans
      (add_le_add le_rfl hp)
    rw [← he] at hn
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    dsimp only [A]
    nlinarith [sq_nonneg (‖residual f t c H x‖ - 1 / X)]
  have hj : IntervalIntegrable (fun x => ‖shortMean f x H - phaseMean t x H * d‖ ^ 2)
      volume X (2 * X) := intervalIntegrable_residual_sq f hf t d hH hX.le (by linarith)
  calc
    _ = ∫ x in X..2 * X, ‖shortMean f x H - phaseMean t x H * d‖ ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      rw [Set.uIoc_of_le (show X ≤ 2 * X by linarith)]
      filter_upwards [hae] with x hx hxI
      rw [closedMean_eq_shortMean (hX.trans (Set.mem_Ioc.mp hxI).1) hx]
    _ ≤ ∫ x in X..2 * X, 2 * A x + 2 * (1 / X) ^ 2 :=
      intervalIntegral.integral_mono (by linarith) hj
        ((hi.const_mul 2).add intervalIntegrable_const) hbound
    _ = _ := by
      rw [intervalIntegral.integral_add (hi.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      field_simp
      ring

theorem log_gt_one {x : ℝ} (hx : 10 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr
    (Real.exp_one_lt_three.trans_le (by linarith))

theorem errorRate_pos {X H : ℝ} (hX : 10 ≤ X) : 0 < errorRate X H := by
  unfold errorRate
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by have := log_gt_one hX; positivity)

theorem trivial_variance (f : ℕ → ℂ) (hf : OneBounded f) (t : ℝ)
    {X H : ℝ} (hH : 10 ≤ H) (hHX : H ≤ X) :
    (∫ x in X..2 * X,
      ‖closedMean f x H - phaseMean t x H * closedMean (fun n => f n * halaszPowerPhase t n) X X‖ ^ 2)
      ≤ 9 * X := by
  have hX : 10 ≤ X := hH.trans hHX
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  let g := fun n : ℕ => f n * halaszPowerPhase t n
  have hg : OneBounded g := by
    intro n hn
    simpa only [g, norm_mul, halasz_power_phase_norm, mul_one] using hf n hn
  let c := closedMean g X X
  have hfrac {s : ℝ} (hs : 10 ≤ s) : (s + 1) / s ≤ 3 / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < s)).mpr
    linarith
  have hc : ‖c‖ ≤ 3 / 2 := (norm_closedMean_le g hg hX0.le hX0).trans (hfrac hX)
  let A := fun x => ‖closedMean f x H - phaseMean t x H * c‖ ^ 2
  have hA (x : ℝ) (hx : 0 ≤ x) : A x ≤ 9 := by
    have hp := norm_phaseMean_le t x hH0
    have hpc : ‖phaseMean t x H * c‖ ≤ 3 / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans hc
    have hn := (norm_sub_le (closedMean f x H) (phaseMean t x H * c)).trans
      (add_le_add ((norm_closedMean_le f hf hx hH0).trans (hfrac hH)) hpc)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by norm_num)
  have hi : IntervalIntegrable A volume X (2 * X) := by
    have hm := (measurable_closedMean f H).sub ((continuous_phaseMean t H).measurable.mul_const c)
    refine (intervalIntegrable_const (c := (9 : ℝ))).mono_fun'
      ((hm.norm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Set.uIoc_of_le (show X ≤ 2 * X by linarith)] at hx
    have hx0 : 0 ≤ x := hX0.le.trans (Set.mem_Ioc.mp hx).1.le
    change ‖A x‖ ≤ 9
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hA x hx0
  calc
    _ ≤ ∫ _x in X..2 * X, (9 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
      intro x hx
      exact hA x (hX0.le.trans hx.1)
    _ = 9 * X := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

theorem bounded_scale_variance (R : ℝ) (hR : 10 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℕ → ℂ), OneBounded f →
      ∀ (X H : ℝ), 10 ≤ H → H ≤ X → H ≤ R →
      (∫ x in X..2 * X, ‖closedMean f x H - phaseMean 0 x H *
        closedMean (fun n => f n * halaszPowerPhase 0 n) X X‖ ^ 2)
        ≤ B * X * errorRate X H := by
  let r := Real.log (Real.log 10) / Real.log R
  have hr : 0 < r := by
    unfold r
    have h₁ := log_gt_one (x := 10) le_rfl
    have h₂ := log_gt_one hR
    exact div_pos (Real.log_pos h₁) (by linarith)
  refine ⟨9 / r ^ 2, by positivity, ?_⟩
  intro f hf X H hH hHX hHR
  have hlogH := log_gt_one hH
  have hlogR := log_gt_one hR
  have hrr : r ≤ Real.log (Real.log H) / Real.log H := by
    unfold r
    have hlog10 := log_gt_one (x := 10) le_rfl
    have hll : Real.log (Real.log 10) ≤ Real.log (Real.log H) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hH)
    exact (div_le_div_of_nonneg_right hll (by linarith)).trans
      (div_le_div_of_nonneg_left (Real.log_nonneg hlogH.le) (by linarith)
        (Real.log_le_log (by linarith) hHR))
  have he : r ^ 2 ≤ errorRate X H := by
    unfold errorRate
    have := log_gt_one (hH.trans hHX)
    exact (pow_le_pow_left₀ hr.le hrr 2).trans (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ 9 * X := trivial_variance f hf 0 hH hHX
    _ = (9 / r ^ 2) * X * r ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he
      (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg r)) (by linarith))

end

end MrtShortVariance
