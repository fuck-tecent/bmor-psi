import Conjectures.TriangleLogSaving.SM12.Defs
open Filter Metric MeasureTheory Set Real
open scoped Topology
noncomputable section
namespace Mesh12.Jensen

/-- Isolated positive-order zeros in a compact set form a finite set. -/
theorem roots {V : Set ℂ} {f : ℂ → ℂ} (hV : IsCompact V)
    (hf : ∀ z ∈ V, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤) :
    ∃ s : Finset ℂ, ∀ z : ℂ, z ∈ s ↔ z ∈ V ∧ f z = 0 := by
  have h : {z : ℂ | f z ≠ 0} ∈ codiscreteWithin V := by
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z hz
    have hz' := (hf z hz).1.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => (hf z hz).2 (analyticOrderAt_eq_top.mpr h))
    filter_upwards [hz'] with w hw using Or.inl hw
  have hfin := hV.finite_sdiff_of_mem_codiscreteWithin h
  exact ⟨hfin.toFinset, fun z => by simp⟩

def kern (r : ℝ) (z : ℂ) : ℝ := if ‖z‖ ≤ r then Real.log (r * ‖z‖⁻¹) else 0
def cap (z : ℂ) : ℝ := if ‖z‖ ≤ 1 then ‖z‖⁻¹ else 0

theorem cap_nonneg (z : ℂ) : 0 ≤ cap z := by
  unfold cap
  split <;> positivity

theorem kern_nonneg (r : ℝ) (z : ℂ) : 0 ≤ kern r z := by
  unfold kern
  split
  next h =>
    rcases eq_or_ne z 0 with e|e
    · simp [e]
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr e)).mpr h)
  · exact le_rfl

theorem kern_le {r : ℝ} (hr : r ≤ 1) (z : ℂ) : kern r z ≤ cap z := by
  unfold kern
  split
  next h =>
    rcases eq_or_ne z 0 with e|e
    · simp [e, cap]
    have hp := norm_pos_iff.mpr e
    rw [cap, ite_eq_left (h.trans hr)]
    exact (Real.log_le_self (mul_nonneg (hp.le.trans h) (by positivity))).trans
      (mul_le_of_le_one_left (by positivity) hr)
  · exact cap_nonneg _

theorem cap_integrable : Integrable cap := by
  have h : IntegrableOn cap (ball 0 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
      (by simp) (by norm_num) ?_ ?_
    · apply ae_of_all
      intro z
      simp only [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_nonneg (cap_nonneg z), one_mul]
      unfold cap
      split <;> simp [inv_nonneg]
    · unfold cap
      exact (Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) (by fun_prop)).aestronglyMeasurable
  rw [← integrable_indicator_iff measurableSet_ball] at h
  convert h using 1
  ext z
  by_cases hz : ‖z‖ ≤ 1
  · rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < (2:ℝ)))]
  · simp [Set.indicator,cap,hz]

theorem kern_integrable {r : ℝ} (hr : r ≤ 1) : Integrable (kern r) := by
  refine cap_integrable.mono' ?_ (ae_of_all _ fun z => ?_)
  · unfold kern
    exact (Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) (by fun_prop)).aestronglyMeasurable
  · simpa [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg r z)] using kern_le hr z

theorem identity {V : Set ℂ} {f : ℂ → ℂ} {s : Finset ℂ} {r : ℝ} {c : ℂ}
    (hf : ∀ z ∈ V, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤)
    (hs : ∀ z : ℂ, z ∈ s ↔ z ∈ V ∧ f z = 0)
    (hr : 0 < r) (hb : closedBall c r ⊆ V) (hc : f c ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖f z‖) c r - Real.log ‖f c‖ =
      ∑ u ∈ s, (analyticOrderNatAt f u : ℝ) * kern r (c-u) := by
  have ha : AnalyticOnNhd ℂ f (closedBall c |r|) := by
    rw [abs_of_pos hr]
    exact fun z hz => (hf z (hb hz)).1
  rw [ha.circleAverage_log_norm hc, add_sub_cancel_right]
  have he (z : ℂ) (hz : z ∈ closedBall c |r|) :
      MeromorphicOn.divisor f (closedBall c |r|) z = (analyticOrderNatAt f z:ℤ) := by
    have h := (hf z (hb (by rwa [abs_of_pos hr] at hz))).2
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha hz, ← Nat.cast_analyticOrderNatAt h]
    simp
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
  · refine Finset.sum_congr rfl fun z hz => ?_
    by_cases h : z ∈ closedBall c |r|
    · rw [he z h, kern, ite_eq_left (by simpa [mem_closedBall,dist_eq_norm',abs_of_pos hr] using h)]
      simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h, kern,
        ite_eq_right (by simpa [mem_closedBall, dist_eq_norm',abs_of_pos hr] using h)]
      simp
  · intro z hz
    simp only [Function.mem_support] at hz
    by_cases h : z ∈ closedBall c |r|
    · rw [he z h] at hz
      exact (hs z).mpr ⟨hb (by rwa [abs_of_pos hr] at h),
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (fun e => hz (by simp [e]))⟩
    · exact False.elim (hz (by simp [h]))

end Mesh12.Jensen
