import Conjectures.TriangleLogSaving.SM12.JCount

open Filter Metric MeasureTheory Set Real
open scoped Topology
noncomputable section
namespace Mesh12.Jensen

theorem kern_log {r : ℝ} (hr : r ≤ 1) (z : ℂ) : kern r z ≤ log (1 + cap z) := by
  have hm : 0 ≤ log (1 + cap z) := log_nonneg (by linarith [cap_nonneg z])
  unfold kern
  split
  next h =>
    rcases eq_or_ne z 0 with e|e
    · simpa [e] using hm
    have hp := norm_pos_iff.mpr e
    apply Real.log_le_log (mul_pos (hp.trans_le h) (by positivity))
    rw [cap,ite_eq_left (h.trans hr)]
    linarith [mul_le_of_le_one_left (show 0 ≤ ‖z‖⁻¹ by positivity) hr]
  · exact hm

def budget (f : ℂ → ℂ) (s : Finset ℂ) (z : ℂ) : ℝ :=
  ∑ a ∈ s, (analyticOrderNatAt f a : ℝ) * cap (z-a)

theorem budget_nn (f : ℂ → ℂ) (s : Finset ℂ) (z : ℂ) : 0 ≤ budget f s z :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (cap_nonneg _))

theorem budget_int (f : ℂ → ℂ) (s : Finset ℂ) :
    Integrable (budget f s) ∧
    (∫ z, budget f s z) = (∑ a ∈ s, (analyticOrderNatAt f a : ℝ)) * ∫ z, cap z := by
  have h (a : ℂ) (_ : a ∈ s) : Integrable (fun z => (analyticOrderNatAt f a : ℝ) * cap (z-a)) :=
    (cap_integrable.comp_sub_right a).const_mul _
  refine ⟨integrable_finsetSum s h,?_⟩
  unfold budget
  rw [integral_finsetSum s h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_sub_right_eq_self]

theorem log_sum_le {r : ℝ} (hr : r ≤ 1) (f : ℂ → ℂ) (s : Finset ℂ) (z : ℂ) :
    (∑ a ∈ s, (analyticOrderNatAt f a : ℝ) * kern r (z-a)) ≤
    (∑ a ∈ s, (analyticOrderNatAt f a : ℝ)) * log (1 + budget f s z) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases h : analyticOrderNatAt f a = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_left ((kern_log hr (z-a)).trans ?_) (Nat.cast_nonneg _)
  refine log_le_log (by linarith [cap_nonneg (z-a)]) (add_le_add_right ?_ _)
  calc
    _ ≤ (analyticOrderNatAt f a : ℝ) * cap (z-a) := le_mul_of_one_le_left
      (cap_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    _ ≤ _ := Finset.single_le_sum (f := fun b => (analyticOrderNatAt f b : ℝ) * cap (z-b))
      (fun b _ => mul_nonneg (Nat.cast_nonneg _) (cap_nonneg _)) ha

theorem from_log {δ N m M F : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) (hM : 0 ≤ M)
    (hN : δ*N ≤ 1) (h : log m ≤ log F + N*log (1+M)) (hF : 0 < F) :
    F^(-δ) ≤ exp |log m| * (1+M) := by
  rw [rpow_def_of_pos hF, ← exp_log (show 0 < 1+M by linarith), ← exp_add, exp_le_exp]
  have h₂ := mul_le_of_le_one_left (log_nonneg (show 1 ≤ 1+M by linarith)) hN
  have h₃ := (mul_le_mul_of_nonneg_left (neg_le_abs (log m)) hd.le).trans
    (mul_le_of_le_one_left (abs_nonneg _) h1)
  linarith [mul_le_mul_of_nonneg_left h hd.le]

theorem local_est {f : ℂ → ℂ} {c z : ℂ} {r m δ : ℝ} {s : Finset ℂ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hm : 0 < m)
    (ha : ∀ u ∈ closedBall c (2*r), AnalyticAt ℂ f u ∧ analyticOrderAt f u ≠ ⊤)
    (hb : ∀ u : ℂ, r/2 ≤ ‖u-c‖ → ‖u-c‖ ≤ 2*r → m ≤ ‖f u‖)
    (hs : ∀ u : ℂ, u ∈ s ↔ u ∈ closedBall c (2*r) ∧ f u = 0)
    (hd : 0 < δ) (h1 : δ ≤ 1) (hN : δ * (∑ a ∈ s, (analyticOrderNatAt f a : ℝ)) ≤ 1)
    (hz : z ∈ ball c (r/2)) :
    ‖f z‖^(-δ) ≤ exp |log m| * (1+budget f s z) := by
  by_cases hf : f z = 0
  · rw [hf,norm_zero,Real.zero_rpow (neg_ne_zero.mpr hd.ne')]
    exact mul_nonneg (exp_pos _).le (add_nonneg zero_le_one (budget_nn ..))
  have hsub : closedBall z r ⊆ closedBall c (2*r) := by
    intro u hu
    rw [mem_ball] at hz
    rw [mem_closedBall] at hu ⊢
    linarith [dist_triangle u z c]
  have hh : AnalyticOnNhd ℂ f (closedBall z |r|) := by
    rw [abs_of_pos hr]
    exact fun u hu => (ha u (hsub hu)).1
  have hlow : log m ≤ circleAverage (fun u => log ‖f u‖) z r := by
    nth_rw 1 [← circleAverage_const (log m) z r]
    apply circleAverage_mono (circleIntegrable_const ..)
      ((hh.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
    intro u hu
    rw [mem_sphere,abs_of_pos hr] at hu
    rw [mem_ball] at hz
    apply log_le_log hm
    apply hb <;> rw [← dist_eq_norm] <;>
      linarith [dist_triangle u z c,dist_triangle u c z,dist_comm z c]
  apply from_log hd h1 (budget_nn ..) hN _ (norm_pos_iff.mpr hf)
  linarith [identity ha hs hr hsub hf,log_sum_le hr1 f s z]

end Mesh12.Jensen
