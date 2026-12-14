import Conjectures.Goldbach.Anon13Eventual.ApQDefs
import Conjectures.Goldbach.Anon13Eventual.ApSign

/-! One-sided signs of a polynomial near a real root of prescribed multiplicity. -/
namespace AP.Q

open Filter Polynomial
open scoped Topology

private theorem sign_eval_near (x : ℝ) (r : Polynomial ℝ) (hr : r.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sg (r.eval y) = sg (r.eval x) := by
  have ht : Tendsto (fun y => r.eval y) (𝓝 x) (𝓝 (r.eval x)) := r.continuousAt
  rcases hr.lt_or_gt with hx | hx
  · filter_upwards [ht.eventually_lt_const hx] with y hy
    simp [sg, hx.ne, hy.ne, hx.not_gt, hy.not_gt]
  · filter_upwards [ht.eventually_const_lt hx] with y hy
    simp [sg, hx.ne', hy.ne', hx, hy]

private theorem sign_of_pow (t : ℝ) (n : ℕ) : sg (t^n) = (sg t)^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sg_one]
  | succ n ih => rw [pow_succ, sg_mul, ih, pow_succ]

theorem sign_pow_right (x : ℝ) (n : ℕ) (r : Polynomial ℝ) (hr : r.eval x ≠ 0) :
    ∀ᶠ y in 𝓝[>] x, sg (((X-C x)^n*r).eval y) = sg (r.eval x) := by
  filter_upwards [(sign_eval_near x r hr).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin] with y he hy
  have hp := sub_pos.mpr hy
  have hs : sg (y-x) = 1 := by simp [sg, hp.ne', hp]
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sg_mul, sign_of_pow, hs, he, one_pow, one_mul]

theorem sign_pow_left (x : ℝ) (n : ℕ) (r : Polynomial ℝ) (hr : r.eval x ≠ 0) :
    ∀ᶠ y in 𝓝[<] x, sg (((X-C x)^n*r).eval y) = (-1)^n * sg (r.eval x) := by
  filter_upwards [(sign_eval_near x r hr).filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin] with y he hy
  have hn := sub_neg.mpr hy
  have hs : sg (y-x) = -1 := by simp [sg, hn.ne, hn.not_gt]
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sg_mul, sign_of_pow, hs, he]

end AP.Q
