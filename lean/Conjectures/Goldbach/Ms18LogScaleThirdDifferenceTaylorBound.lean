import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped ContDiff

private def backDiff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x - f (x - h)

private theorem backDiff_deriv (h : ℝ) {f d : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (d x) x) (x : ℝ) :
    HasDerivAt (backDiff h f) (backDiff h d x) x :=
  (hf x).sub ((hf (x - h)).comp_sub_const x h)

private theorem backDiff_bound {f d : ℝ → ℝ} {x h M : ℝ} (hh : 0 ≤ h)
    (hf : ∀ t, HasDerivAt f (d t) t)
    (hd : ∀ t, x - h ≤ t → t ≤ x → |d t| ≤ M) :
    |backDiff h f x| ≤ M * h := by
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := d)
    (a := x - h) (b := x) (C := M) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hd t ht.1 ht.2.le)
    x ⟨sub_le_self _ hh, le_rfl⟩
  simpa only [Real.norm_eq_abs, sub_sub_cancel, backDiff] using H

theorem Conjectures.Goldbach.Ms18LogScaleThirdDifferenceTaylorBound : (∀ (g : ℝ → ℝ), ContDiff ℝ 3 g →
  ∀ (u a b c K : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
  (∀ t : ℝ, u - a - b - c ≤ t → t ≤ u → |iteratedDeriv 3 g t| ≤ K) →
  |g u - g (u - a) - g (u - b) - g (u - c)
      + g (u - a - b) + g (u - a - c) + g (u - b - c) - g (u - a - b - c)| ≤ K * a * b * c) := by
  intro g hg u a b c K ha hb hc hK
  have hD (n : ℕ) (hn : (n : ℕ∞ω) < 3) (x : ℝ) :
      HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g x) x := by
    rw [iteratedDeriv_succ]
    exact (hg.differentiable_iteratedDeriv n hn x).hasDerivAt
  have h0 : ∀ x, HasDerivAt g (iteratedDeriv 1 g x) x := by
    simpa only [iteratedDeriv_zero] using hD 0 (by norm_num)
  suffices |backDiff c (backDiff b (backDiff a g)) u| ≤ K * a * b * c by
    unfold backDiff at this
    rw [sub_right_comm u b a, sub_right_comm u c a, sub_right_comm u c b,
        sub_right_comm (u - b) c a, sub_right_comm u b a] at this
    convert this using 2 <;> ring
  apply backDiff_bound hc (backDiff_deriv b (backDiff_deriv a h0))
  intro x hx hx'
  apply backDiff_bound hb (backDiff_deriv a (hD 1 (by norm_num)))
  intro y hy hy'
  apply backDiff_bound ha (hD 2 (by norm_num))
  intro z hz hz'
  exact hK z (by linarith) (hz'.trans (hy'.trans hx'))
