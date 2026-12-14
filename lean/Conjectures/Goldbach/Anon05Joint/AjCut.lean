import Conjectures.Goldbach.Anon05Joint.AjBase
import Conjectures.Goldbach.Anon05Joint.AdPTail

open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

lemma cut_point {X : ℕ} (hx : 1 ≤ (X:ℝ)) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (s t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (s * (omega (As05.Z w) : ℝ) + t * (omega (As05.Z w + 1) : ℝ)) -
      phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))‖ ≤
      2 * max |s| |t| * (p_rest X (As05.Z w) + p_rest X (As05.Z w + 1)) := by
  refine (p_phase _ _).trans ?_
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
  have h := p_rest_nn X hP (p_in X hx hw).1
  have h' := p_rest_nn X hP (p_in X hx hw).2
  rw [abs_mul,abs_mul,mul_add]
  change |s| * |p_rest X (As05.Z w)| + |t| * |p_rest X (As05.Z w + 1)| ≤ _
  rw [abs_of_nonneg h,abs_of_nonneg h']
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h')

theorem dropped : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
    ‖cf X s t - cut X s t‖ ≤ C * max |s| |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  refine ⟨752*(C+1),by positivity,?_⟩
  filter_upwards [h,p_y_event,eventually_ge_atTop 10000] with X hx hv hg
  intro s t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hs : 0 < ((As05.S X).card:ℝ) := by linarith
  have hm : (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      188 * (As05.S X).card * ((C+1)*log (V X)) := by
    refine (p_mean X hx.1).trans ?_
    push_cast
    have hl := hv.2.1
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1 ≤ (C+1)*log (V X)
        by linarith [hx.2]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (p_pull X hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (p_pull X hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  rw [cf,cut,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ hw => cut_point hX hx.1 s t hw)).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ 2 * max |s| |t|)).trans_eq ?_
  ring

end Aj05
