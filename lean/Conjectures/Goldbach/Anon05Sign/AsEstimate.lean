import Conjectures.Goldbach.Anon05Sign.AsPoint
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


lemma axes_nonempty {a : ℕ} (ha : 0 < (a:ℝ)) : (axes a).Nonempty := by
  have ha' : 0 < a := by exact_mod_cast ha
  refine ⟨(1,1),?_⟩
  simp only [axes,mem_product,mem_Icc]
  omega

lemma offset_size {r : ℝ} (hr : 40 ≤ r) {a : ℕ} (ha : (a:ℝ) ≤ r^18)
    {k : G} (hk : ‖ι k‖ ≤ 2*r^1998) {p : AxisIndex × AxisIndex}
    (hp : p ∈ axes a ×ˢ axes a) :
    ‖ι (doubleAxis k p)‖ ≤ r^2046 := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hr1 : 1 ≤ r := by linarith
  rw [doubleAxis,map_add]
  refine (norm_add_le _ _).trans ?_
  have h1 := (offset_norm k hx).trans (step_size hr ha hk)
  have h2 := (offset_norm (perp k) hy).trans (step_size hr ha ((perp_norm k).le.trans hk))
  refine (add_le_add h1 h2).trans ?_
  rw [←two_mul]
  calc
    _ ≤ r * r^2035 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = r^2036 := by ring
    _ ≤ _ := pow_le_pow_right₀ hr1 (by decide)

set_option maxRecDepth 20000 in
lemma Regime.estimate {r : ℝ} {m : ℤ} {t : ℝ} (h : Regime r (freq m t))
    {q : G} {χ : Fn} (hχ : Twist q χ m) (hq : ‖ι q‖ ≤ r^1998) :
    ‖∑ z ∈ (disk (r^4096)).erase 0, wave χ m t z‖ ≤
      47*r^4096*exp (-√(log r)) + 247*r^4094 := by
  have hr : 1 ≤ r := by linarith [h.big]
  have hr0 : 0 < r := by linarith
  obtain ⟨k,hk,hk₁,hk₂⟩ := choose_axis hχ.nz (one_le_pow₀ hr) hq
  let a := ⌈r^17⌉₊
  have ha : r^17 ≤ (a:ℝ) := Nat.le_ceil _
  have ha' : (a:ℝ) ≤ r^18 := by
    calc
      _ ≤ r^17 + 1 := (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ r^17)).le
      _ ≤ r^17 + r^17 := by gcongr; exact one_le_pow₀ hr
      _ = 2 * r^17 := by ring
      _ ≤ r * r^17 := mul_le_mul_of_nonneg_right (by linarith [h.big]) (by positivity)
      _ = _ := by ring
  have hne := axes_nonempty ((pow_pos hr0 _).trans_le ha)
  have hs : √(r^4096) = r^2048 := by rw [show r^4096 = (r^2048)^2 by ring,sqrt_sq (by positivity)]
  have hz : √(r^4094) = r^2047 := by rw [show r^4094 = (r^2047)^2 by ring,sqrt_sq (by positivity)]
  have hle : r^2046 ≤ √(r^4096) := by rw [hs]; exact pow_le_pow_right₀ hr (by decide)
  rw [sum_erase_eq_sub (mem_disk.mpr (by rw [N_zero]; positivity) : (0:G) ∈ disk (r^4096)),
    wave_zero,sub_zero]
  refine (averaged_disk (axes a ×ˢ axes a) (hne.product hne)
    (doubleAxis k) _ (wave_bound hχ t)
    (one_le_pow₀ hr) (one_le_pow₀ hr : 1 ≤ r^4094) (one_le_pow₀ hr) hle (exp_pos (-√(log r))).le
    (fun p hp => offset_size h.big ha' hk₂ hp) ?_).trans_eq ?_
  · intro z hx ho
    rw [mem_sqrt (by positivity),hs] at hx
    rw [mem_sqrt (by positivity),hz] at ho
    exact h.point hχ ha ha' hk hk₁ hk₂ (le_of_not_ge ho) hx
  · rw [hs]
    ring

end As05
