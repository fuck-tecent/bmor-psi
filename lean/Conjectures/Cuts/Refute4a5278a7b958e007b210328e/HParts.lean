import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.HAvg

open MeasureTheory Complex
noncomputable section
namespace Shift18.High

def integr (K : ℕ) (ω y : ℝ) (g : ℝ → ℝ) (c d : ℕ → ℂ) (t : ℝ) : ℂ :=
  (g t:ℂ) * pair K c d (t+y) * e (ω*t)

theorem integr_cont {K : ℕ} (hK : 100 ≤ K) {g : ℝ → ℝ} (hg : Continuous g)
    (c d : ℕ → ℂ) (ω y : ℝ) : Continuous (integr K ω y g c d) := by
  have h := pair_cont hK c d
  have he := e_cont
  unfold integr
  fun_prop

theorem integr_deriv {K : ℕ} (hK : 100 ≤ K) {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (c d : ℕ → ℂ) (ω y t : ℝ) :
    HasDerivAt (integr K ω y g c d)
      (I * ω * integr K ω y g c d t +
       integr K ω y g' c d t +
       ((Real.log K / 2:ℝ):ℂ) *
         (integr K ω y g (step K c) d t + integr K ω y g c (step K d) t)) t := by
  have hd := (pair_deriv hK c d (t+y)).comp_add_const t y
  have he := ((((hasDerivAt_id' t).const_mul ω).ofReal_comp).const_mul I).cexp
  convert ((hg t).ofReal_comp.mul hd).mul he using 1
  · rfl
  · simp only [integr, e, Pi.mul_apply, ofReal_mul, ofReal_one]
    ring

theorem amp_parts {K : ℕ} (hK : 100 ≤ K) {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgc : Continuous g')
    (c d : ℕ → ℂ) (ω y : ℝ) :
    I * ω * amp K ω g c d y =
      (integr K ω y g c d a - integr K ω y g c d (-a)) -
      amp K ω g' c d y -
      ((Real.log K/2:ℝ):ℂ)*(amp K ω g (step K c) d y + amp K ω g c (step K d) y) := by
  have hg0 := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hi (c d : ℕ → ℂ) := (integr_cont hK hg0 c d ω y).intervalIntegrable (μ := volume) (-a) a
  have hj := (integr_cont hK hgc c d ω y).intervalIntegrable (μ := volume) (-a) a
  have h1 := (hi c d).const_mul (I*(ω:ℂ))
  have h2 := (hi (step K c) d).add (hi c (step K d))
  have h3 := h2.const_mul ((Real.log K / 2 : ℝ):ℂ)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => integr_deriv hK hg c d ω y t) ((h1.add hj).add h3)
  rw [intervalIntegral.integral_add (h1.add hj) h3, intervalIntegral.integral_add h1 hj,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi (step K c) d) (hi c (step K d))] at h
  rw [← h]
  unfold amp integr
  ring

theorem amp_parts_le {K : ℕ} (hK : 100 ≤ K) {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgc : Continuous g')
    (c d : ℕ → ℂ) {ω : ℝ} (hw : 0 ≤ ω) (y : ℝ) :
    ω * ‖amp K ω g c d y‖ ≤
      (|g a| * ‖pair K c d (a+y)‖ + |g (-a)| * ‖pair K c d (-a+y)‖) +
      ‖amp K ω g' c d y‖ +
      (Real.log K/2)*(‖amp K ω g (step K c) d y‖ + ‖amp K ω g c (step K d) y‖) := by
  have hp : 0 ≤ Real.log K / 2 := by linarith [mass_log hK]
  have h := congrArg norm (amp_parts hK hg hgc c d ω y)
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hw] at h
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans ?_
    simp [integr, e_norm]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hp


theorem total_parts {K : ℕ} (hK : 100 ≤ K) {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgc : Continuous g')
    (c d : ℕ → ℂ) {ω : ℝ} (hw : 0 ≤ ω) (u : ℝ) :
    ω * total K u ω g c d ≤
      (|g a| * (∫ y in u..(u+K), ‖pair K c d (a+y)‖) +
       |g (-a)| * (∫ y in u..(u+K), ‖pair K c d (-a+y)‖)) +
      total K u ω g' c d +
      (Real.log K/2)*(total K u ω g (step K c) d + total K u ω g c (step K d)) := by
  have hg0 := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hi (c d : ℕ → ℂ) := (amp_cont hK hg0 c d ω).norm.intervalIntegrable
    (μ := volume) u (u+K)
  have hj := (amp_cont hK hgc c d ω).norm.intervalIntegrable (μ := volume) u (u+K)
  have ht (t : ℝ) : IntervalIntegrable (fun y => |g t| * ‖pair K c d (t+y)‖)
      volume u (u+K) := by
    have hp := pair_cont hK c d
    exact (show Continuous (fun y => |g t| * ‖pair K c d (t+y)‖) by fun_prop).intervalIntegrable _ _
  have h1 := (ht a).add (ht (-a))
  have h2 := (hi (step K c) d).add (hi c (step K d))
  have h3 := h2.const_mul (Real.log K/2)
  have h := intervalIntegral.integral_mono_on (show u ≤ u+(K:ℝ) by simp)
    ((hi c d).const_mul ω) ((h1.add hj).add h3)
    (fun y _ => amp_parts_le hK hg hgc c d hw y)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h1.add hj) h3,
    intervalIntegral.integral_add h1 hj, intervalIntegral.integral_add (ht a) (ht (-a)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi (step K c) d)
      (hi c (step K d))] at h
  exact h

theorem top_parts {K : ℕ} (hK : 100 ≤ K) {g g' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgc : Continuous g')
    {ω : ℝ} (hw : 11/10 * Real.log K ≤ ω) (u : ℝ) :
    Real.log K * top K u ω g ≤
      10 * ((|g a| + |g (-a)|) * (massConst * K * Real.log K) + top K u ω g') := by
  have hg0 := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hL := mass_log hK
  have hLp : 0 < Real.log K := by linarith
  have hw0 : 0 < ω := by linarith
  have ht : top K u ω g ≤
      ((|g a| + |g (-a)|) * (massConst * K * Real.log K) + top K u ω g' +
        Real.log K * top K u ω g) / ω := by
    apply top_le
    intro c d hc hd
    rw [le_div_iff₀ hw0, mul_comm]
    refine (total_parts hK hg hgc c d hw0.le u).trans ?_
    rw [add_mul, show Real.log K * top K u ω g =
      Real.log K/2 * (top K u ω g + top K u ω g) by ring]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pair_mean hK hc hd u a) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (pair_mean hK hc hd u (-a)) (abs_nonneg _)))
      (le_top hK hgc hc hd u ω))
      (mul_le_mul_of_nonneg_left (add_le_add (le_top hK hg0 (hc.step' hK) hd u ω)
        (le_top hK hg0 hc (hd.step' hK) u ω)) (by positivity))
  linarith [(le_div_iff₀ hw0).mp ht, mul_le_mul_of_nonneg_right hw (top_nn hK hg0 u ω)]

end Shift18.High
