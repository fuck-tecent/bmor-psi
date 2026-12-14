import Conjectures.Tfc.Tf080.MomentData
import Conjectures.Tfc.Tf080.PotLimit

open MeasureTheory Filter Topology Real
namespace TF080

private theorem smallRatio {t e : ℕ → ℝ}
    (ht : ∀ n, 0<t n) (he : ∀ n, 0<e n) (he' : ∀ n, e n ≤ t n/64)
    (he0 : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => e n ^ 2 / t n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0 ?_ ?_
  · intro n
    exact div_nonneg (sq_nonneg _) (ht n).le
  · intro n
    rw [div_le_iff₀ (ht n),pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith [he' n,ht n]) (he n).le

theorem dvLimit {t e x y H : ℕ → ℝ} {z h : ℝ} (s : ℝ)
    (ht : ∀ n, 0<t n) (he : ∀ n, 0<e n) (he' : ∀ n, e n ≤ t n/64)
    (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hx : ∀ n, 0<x n) (hy : ∀ n, 0<y n) (hz : 0<z)
    (hx0 : Tendsto x atTop (𝓝 z)) (hy0 : Tendsto y atTop (𝓝 z))
    (hh : Tendsto H atTop (𝓝 h)) :
    Tendsto (fun n => DV (e n) (t n) (H n) s (x n) (y n)) atTop (𝓝 (800*h^2)) := by
  have h1 : Tendsto (fun n => (1-1)/e n^2) atTop (𝓝 (0:ℝ)) := by simp
  have hp := pot_limit (Q:=fun _ => 1) (m:=fun _ => 1) s he ht he0 ht0 h1 h1 hx hy hz hx0 hy0
  have hl := ((((ht0.const_mul 50).const_add 1).const_mul 8).mul
    (smallRatio ht he he' he0)).mul hp
  have hh' := (hl.const_add 800).mul (hh.pow 2)
  simp only [mul_zero,zero_mul,add_zero] at hh'
  apply hh'.congr'
  filter_upwards with n
  have he1 := he n
  have ht1 := ht n
  unfold DV pot
  field_simp
  ring

noncomputable def paid (e t : ℝ) (x y H : ℝ→ℝ) (s : ℝ) :=
  Real.exp (-(e^2)*s)*sec e t (x s) (y s)*(H s)^2

theorem dvInt {t e : ℕ → ℝ} {x y H : ℕ → ℝ → ℝ} {C : ℝ}
    (ht : ∀ n, 0<t n) (he : ∀ n, 0<e n) (he' : ∀ n, e n ≤ t n/64)
    (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hi : ∀n, MemLp (H n) 2 volume) (hn : ∀n,(∫s,(H n s)^2)=1)
    (hp : ∀n, Integrable (paid (e n) (t n) (x n) (y n) (H n)) volume)
    (hb : ∀n,(∫s,paid (e n) (t n) (x n) (y n) (H n) s) ≤ 1+C*(e n)^2) :
    (∀n, Integrable (fun s => DV (e n) (t n) (H n s) s (x n s) (y n s)) volume) ∧
    ∀ a : ℝ, 800<a → ∀ᶠ n in atTop, (∫s,DV (e n) (t n) (H n s) s (x n s) (y n s))≤a := by
  constructor
  · intro n
    exact ((((hp n).const_mul (1+50*t n)).sub (hi n).integrable_sq).const_mul 16).div_const (t n)
  intro a ha
  have hl := ((((ht0.const_mul 50).const_add 1).const_mul (16*C)).mul
    (smallRatio ht he he' he0)).const_add 800
  rw [mul_zero,add_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds ha)] with n h
  change (∫ s, 16*((1+50*t n)*paid (e n) (t n) (x n) (y n) (H n) s - (H n s)^2)/t n) ≤ a
  rw [integral_div,integral_const_mul,integral_sub ((hp n).const_mul _) (hi n).integrable_sq,
    integral_const_mul,hn]
  have ht1 := ht n
  refine le_trans ?_ h.le
  rw [div_le_iff₀ ht1]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (hb n) (show 0≤1+50*t n by positivity)]

end TF080
