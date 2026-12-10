import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Basic

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

namespace GoldbachSquareRatios

private theorem paramIntegralDiff
    {V : Set ℂ} (hV : IsOpen V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (a b : ℝ)
    {F F' : ℂ → ℝ → ℂ}
    (hc : ∀ z ∈ V, Continuous (F z))
    (hdc : ∀ z ∈ V, ∀ x, ContinuousAt (fun w : ℂ × ℝ => F' w.1 w.2) (z,x))
    (hd : ∀ z ∈ V, ∀ x, HasDerivAt (fun w => F w x) (F' z x) z) :
    DifferentiableAt ℂ (fun z => ∫ x in a..b, F z x) z₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  let K := Metric.closedBall z₀ (r / 2)
  have hK : K ⊆ V := (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub
  have hcp : IsCompact (K ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall z₀ (r / 2)).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcp.exists_bound_of_continuousOn (f := fun w : ℂ × ℝ => F' w.1 w.2)
    (fun w hw => (hdc w.1 (hK hw.1) w.2).continuousWithinAt)
  have hcx : Continuous (F' z₀) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hdc z₀ hz₀ x).comp (continuousAt_const.prodMk continuousAt_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (bound := fun _ => C)
    (Metric.closedBall_mem_nhds z₀ (by linarith : 0 < r / 2))
    (Filter.mem_of_superset (hV.mem_nhds hz₀) (fun z hz => (hc z hz).aestronglyMeasurable))
    ((hc _ hz₀).intervalIntegrable a b) hcx.aestronglyMeasurable
    (ae_of_all _ fun t ht z hz => hC (z,t) ⟨hz, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t _ z hz => hd z (hK hz) t)).2.differentiableAt

theorem phase_continuous {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Continuous (phase k l) := by
  unfold phase
  apply Continuous.const_cpow
  · fun_prop
  · left
    exact div_ne_zero (by exact_mod_cast hl.ne') (by exact_mod_cast hk.ne')

theorem phase_norm {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (x : ℝ) :
    ‖phase k l x‖ = 1 := by
  have hpos : 0 < (l : ℝ) / (k : ℝ) := by positivity
  unfold phase
  rw [show (l : ℂ) / k = (((l : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp [Complex.mul_re]

theorem integrand_continuous
    (ha : AnalyticOnNhd ℂ invZeta {s | 1 / 2 < s.re})
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (a b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Continuous (integrand k l a b z) := by
  have hc (t : ℝ → ℝ) (ht : Continuous t) :
      Continuous (fun x => invZeta (argument z (t x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hs : 1 / 2 < (argument z (t x)).re := by rw [argument_re]; linarith
    exact (ha _ hs).continuousAt.comp (f := fun y => argument z (t y))
      (show Continuous (fun y => argument z (t y)) by unfold argument; fun_prop).continuousAt
  exact ((phase_continuous hk hl).mul (hc _ (by fun_prop))).mul (hc _ (by fun_prop))

set_option maxHeartbeats 1200000 in
theorem integralError_differentiableAt
    (ha : AnalyticOnNhd ℂ invZeta {s | 1 / 2 < s.re})
    (U : ℝ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (a b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (integralError U k l a b) z := by
  let V : Set ℂ := {w | 0 < w.re}
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  let A := fun (w : ℂ) (x : ℝ) => argument w (a + x)
  let B := fun (w : ℂ) (x : ℝ) => argument w (b - x)
  let F' := fun (w : ℂ) (x : ℝ) =>
    phase k l x * deriv invZeta (A w x) * invZeta (B w x) +
      phase k l x * invZeta (A w x) * deriv invZeta (B w x)
  have hargs (w : ℂ) (hw : w ∈ V) (t : ℝ) : 1 / 2 < (argument w t).re := by
    rw [argument_re]
    exact lt_add_of_pos_right _ hw
  have hA (w : ℂ) (hw : w ∈ V) (x : ℝ) : AnalyticAt ℂ invZeta (A w x) :=
    ha _ (hargs w hw _)
  have hB (w : ℂ) (hw : w ∈ V) (x : ℝ) : AnalyticAt ℂ invZeta (B w x) :=
    ha _ (hargs w hw _)
  have hAc : Continuous (fun v : ℂ × ℝ => A v.1 v.2) := by dsimp [A, argument]; fun_prop
  have hBc : Continuous (fun v : ℂ × ℝ => B v.1 v.2) := by dsimp [B, argument]; fun_prop
  have hInt : DifferentiableAt ℂ (fun w => ∫ x in (0:ℝ)..U, integrand k l a b w x) z := by
    apply paramIntegralDiff hV hz (0 : ℝ) U (F' := F')
    · exact fun w hw => integrand_continuous ha hk hl a b hw
    · intro w hw x
      have ph := ((phase_continuous hk hl).comp continuous_snd).continuousAt (x := (w,x))
      have ac : ContinuousAt (fun u : ℂ × ℝ => invZeta (A u.1 u.2)) (w,x) :=
        (hA w hw x).continuousAt.comp' (f := fun v : ℂ × ℝ => A v.1 v.2) (x := (w,x)) hAc.continuousAt
      have bc : ContinuousAt (fun u : ℂ × ℝ => invZeta (B u.1 u.2)) (w,x) :=
        (hB w hw x).continuousAt.comp' (f := fun v : ℂ × ℝ => B v.1 v.2) (x := (w,x)) hBc.continuousAt
      have adc : ContinuousAt (fun u : ℂ × ℝ => deriv invZeta (A u.1 u.2)) (w,x) :=
        (hA w hw x).deriv.continuousAt.comp' (f := fun v : ℂ × ℝ => A v.1 v.2) (x := (w,x)) hAc.continuousAt
      have bdc : ContinuousAt (fun u : ℂ × ℝ => deriv invZeta (B u.1 u.2)) (w,x) :=
        (hB w hw x).deriv.continuousAt.comp' (f := fun v : ℂ × ℝ => B v.1 v.2) (x := (w,x)) hBc.continuousAt
      exact ((ph.mul adc).mul bc).add ((ph.mul ac).mul bdc)
    · intro w hw x
      have harg (t : ℝ) : HasDerivAt (fun u => argument u t) 1 w := by
        unfold argument
        simpa using (((hasDerivAt_id w).const_add (1 / 2 : ℂ)).add_const ((t : ℂ) * Complex.I))
      have da := (hA w hw x).differentiableAt.hasDerivAt.comp w (harg (a+x))
      have db := (hB w hw x).differentiableAt.hasDerivAt.comp w (harg (b-x))
      simpa only [integrand, F', A, B, Function.comp_def, Pi.mul_apply, mul_one] using
        ((da.const_mul (phase k l x)).fun_mul db)
  unfold integralError
  apply hInt.sub
  by_cases heq : k = l
  · simp only [heq, ite_true]
    apply DifferentiableAt.const_mul
    have hC : DifferentiableAt ℂ (center a b) z := by unfold center; fun_prop
    have h1 : 1 < (1 + center a b z).re := by simp [center_re, hz]
    have h2 : 1 < (2 + 2 * center a b z).re := by
      simp [Complex.add_re, Complex.mul_re, center_re]
      linarith
    have hne {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
      rintro rfl
      simp at hs
    have dc1 : DifferentiableAt ℂ (fun w => 1 + center a b w) z := hC.const_add 1
    have dc2 : DifferentiableAt ℂ (fun w => 2 + 2 * center a b w) z :=
      (hC.const_mul (2 : ℂ)).const_add 2
    exact ((differentiableAt_riemannZeta (hne h1)).comp z dc1).div
      ((differentiableAt_riemannZeta (hne h2)).comp z dc2)
      (riemannZeta_ne_zero_of_one_lt_re h2)
  · simp only [heq, ite_false]
    exact differentiableAt_const _

theorem integralError_strip
    (ha : AnalyticOnNhd ℂ invZeta {s | 1 / 2 < s.re}) {l u : ℝ} (hl : 0 < l)
    (U : ℝ) {k j : ℕ} (hk : 0 < k) (hj : 0 < j) (a b : ℝ) :
    DiffContOnCl ℂ (integralError U k j a b) (Complex.HadamardThreeLines.verticalStrip l u) := by
  constructor
  · intro z hz
    exact (integralError_differentiableAt ha U hk hj a b (hl.trans hz.1)).differentiableWithinAt
  · have hsub : closure (Complex.HadamardThreeLines.verticalStrip l u) ⊆ {w : ℂ | l ≤ w.re} :=
      closure_minimal (fun _ hv => hv.1.le) (isClosed_le continuous_const Complex.continuous_re)
    intro z hz
    exact (integralError_differentiableAt ha U hk hj a b (hl.trans_le (hsub hz))).continuousAt.continuousWithinAt

end GoldbachSquareRatios
