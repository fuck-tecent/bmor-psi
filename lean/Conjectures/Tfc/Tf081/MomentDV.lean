import Conjectures.Tfc.Tf081.MomentData
import Conjectures.Tfc.Tf081.PotBound

open MeasureTheory Filter Topology Real
namespace TF081

private theorem smallRatio {t e : ℕ → ℝ}
    (ht : ∀ n, 0<t n) (he : ∀ n, 0<e n) (he' : ∀ n, e n ≤ t n/256)
    (he0 : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => e n ^ 2 / t n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 ?_ ?_
  · intro n
    exact div_nonneg (sq_nonneg _) (ht n).le
  · intro n
    rw [div_le_iff₀ (ht n),pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith [he' n,ht n]) (he n).le

theorem dvLimit {k t e x y H : ℕ → ℝ} {h : ℝ} (s : ℝ)
    (hk : ∀ n, 1/2 ≤ k n) (hk' : ∀ n, k n ≤ 2)
    (ht : ∀ n, 0<t n) (ht' : ∀ n,t n≤1/100) (he : ∀ n, 0<e n) (he' : ∀ n, e n ≤ t n/256)
    (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hx : ∀ n, 0<x n) (hy : ∀ n, 0<y n) (hs : ∀ n, s ≤ -2/3*log (max (x n) (y n)) + 1)
    (hh : Tendsto H atTop (𝓝 h)) :
    ∀ a, a < 800*h^2 → ∀ᶠ n in atTop, a ≤ DV (k n) (e n) (t n) (H n) s (x n) (y n) := by
  have hl := ((((ht0.const_mul 50).const_add 1).const_mul 352).mul
    (smallRatio ht he he' he0)).neg.add_const 800
  have hl' := hl.mul (hh.pow 2)
  rw [mul_zero,neg_zero,zero_add] at hl'
  intro a ha
  filter_upwards [hl'.eventually (le_mem_nhds ha)] with n hh'
  apply le_trans hh'
  have hn := ht n
  have hp := sec_bound (hk n) (hk' n) (he n) (by linarith [ht' n,he' n])
    hn (by linarith [ht' n]) (hx n) (hy n)
  have h1 := mul_le_mul_of_nonneg_left hp (exp_pos (-(k n*e n^2)*s)).le
  rw [←exp_add] at h1
  have hz : 1-22*e n^2 ≤ exp (-(k n*e n^2)*s)*sec (k n) (e n) (t n) (x n) (y n) := by
    apply le_trans _ ((add_one_le_exp _).trans h1)
    linarith only [mul_le_mul_of_nonneg_left (hs n)
      (mul_nonneg (show 0≤k n by linarith [hk n]) (sq_nonneg (e n))),
      mul_le_mul_of_nonneg_right (hk' n) (sq_nonneg (e n))]
  unfold DV
  field_simp
  rw [show -(k n*e n^2)*s= -(e n^2*k n*s) by ring] at hz
  linarith only [mul_le_mul_of_nonneg_right hz (show 0≤(1+50*t n)*H n^2 by positivity)]

noncomputable def paid (k e t : ℝ) (x y H : ℝ→ℝ) (s : ℝ) :=
  Real.exp (-(k*e^2)*s)*sec k e t (x s) (y s)*(H s)^2

theorem dvInt {k t e : ℕ → ℝ} {x y H : ℕ → ℝ → ℝ} {C : ℝ}
    (ht : ∀ n, 0<t n) (he : ∀ n, 0<e n) (he' : ∀ n, e n ≤ t n/256)
    (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hi : ∀n, MemLp (H n) 2 volume) (hn : ∀n,(∫s,(H n s)^2)=1)
    (hp : ∀n, Integrable (paid (k n) (e n) (t n) (x n) (y n) (H n)) volume)
    (hb : ∀n,(∫s,paid (k n) (e n) (t n) (x n) (y n) (H n) s) ≤ 1+C*(e n)^2) :
    (∀n, Integrable (fun s => DV (k n) (e n) (t n) (H n s) s (x n s) (y n s)) volume) ∧
    ∀ a : ℝ, 800<a → ∀ᶠ n in atTop, (∫s,DV (k n) (e n) (t n) (H n s) s (x n s) (y n s))≤a := by
  constructor
  · intro n
    exact ((((hp n).const_mul (1+50*t n)).sub (hi n).integrable_sq).const_mul 16).div_const (t n)
  intro a ha
  have hl := ((((ht0.const_mul 50).const_add 1).const_mul (16*C)).mul
    (smallRatio ht he he' he0)).const_add 800
  rw [mul_zero,add_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds ha)] with n h
  change (∫ s, 16*((1+50*t n)*paid (k n) (e n) (t n) (x n) (y n) (H n) s - (H n s)^2)/t n) ≤ a
  rw [integral_div,integral_const_mul,integral_sub ((hp n).const_mul _) (hi n).integrable_sq,
    integral_const_mul,hn]
  have ht1 := ht n
  refine le_trans ?_ h.le
  rw [div_le_iff₀ ht1]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (hb n) (show 0≤1+50*t n by positivity)]

end TF081
