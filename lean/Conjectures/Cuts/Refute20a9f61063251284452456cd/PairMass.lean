import Conjectures.Cuts.Refute20a9f61063251284452456cd.MassDefs
import Conjectures.Cuts.Refute20a9f61063251284452456cd.ShellSum

noncomputable section
namespace Shift20.Dir
open MeasureTheory

theorem Budget.pair_mass {m K X R P H : ℕ} {u C : ℝ} (h : Budget m K X R P H u C) :
    (∫ s in Set.Icc (-14:ℝ) 14, ∫ t in box K,
      saved m K X R P H u t * saved m K X R P H u (t+s)) ≤
    28 * m * (200 * K * (2 * reserve C P * (Real.log K)^2 * u^(12*m))) := by
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one h.hu
  have hr := reserve_pos C P
  have hs := saved_cont m K X R P H u
  have hn (t : ℝ) : 0 ≤ saved m K X R P H u t := Energy.retain_nonneg _ _ _ _ _ _
  refine sum_shells (by have := h.hm; omega) h.hu (by positivity) _ ?_ ?_ ?_
  · apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact (hs.comp continuous_snd).mul (hs.comp (continuous_snd.add continuous_fst))
  · intro s
    exact integral_nonneg (fun t => mul_nonneg (hn t) (hn (t+s)))
  intro s ht j hj
  let D := pair m H (low m P u j) (high m P u j) s
  have hint : IntegrableOn (fun t => saved m K X R P H u t * saved m K X R P H u (t+s)) (box K) :=
    (hs.mul (hs.comp (continuous_id.add (continuous_const (y := s))))).integrableOn_Icc
  have hi' : IntegrableOn (fun t => u^(2*j*m+12*m) * ‖eval K D t‖^2) (box K) :=
    (continuous_const.mul ((eval_cont K D).norm.pow 2)).integrableOn_Icc
  calc
    _ ≤ ∫ t in box K, u^(2*j*m+12*m) * ‖eval K D t‖^2 := by
      refine integral_mono hint hi' ?_
      intro t
      dsimp only [D]
      rw [(h.decode hj.1).corr]
      unfold saved
      have hp := Energy.pair hj.1 hu (Shift18.F X t) (other m K R P u t)
        (fun i => lo m K P H u i t) (fun i => hi m K P H u i t)
        (Shift18.F X ((t+s:ℝ):ℂ)) (other m K R P u (t+s))
        (fun i => lo m K P H u i (t+s)) (fun i => hi m K P H u i (t+s))
      simpa only [lo,hi] using hp
    _ ≤ u^(2*j*m+12*m) * (200 * K * diagonal K D) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mean_bound h.hk D) (by positivity)
    _ = 200 * K * (u^(2*j*m+12*m) * diagonal K D) := by ring
    _ ≤ _ := by
      rw [mul_assoc (200 * (K:ℝ)) _ (level m u j)]
      exact mul_le_mul_of_nonneg_left (h.cost_pair hj ht) (by positivity)

end Shift20.Dir
