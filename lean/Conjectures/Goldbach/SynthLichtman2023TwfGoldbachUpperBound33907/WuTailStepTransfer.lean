import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailKernel

/- SPDX-License-Identifier: Apache-2.0
   An upper approximation with a horizontal displacement and a
   multiplicative error. No uniform convergence estimate is required. -/

open Set MeasureTheory
noncomputable section
namespace WuChen.Tail

variable {a b d e r v w : ℝ} {f : ℝ → ℝ}

theorem shift_regular (hf : Regular a f) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    Regular a (fun u => b * f (u + d)) := by
  have hx : ∀ u, a ≤ u → a ≤ u + d := fun _ hu => hu.trans (le_add_of_nonneg_right hd)
  have hc : ContinuousOn (fun u : ℝ => u + d) (Ici a) := by fun_prop
  exact ⟨continuousOn_const.mul (hf.cont.comp hc hx),
    fun u hu => mul_nonneg hb (hf.nn (u + d) (hx u hu))⟩

theorem shift_weight (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f) (hw : a ≤ w)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    b * f (w + d) / (w - 1 + r) ≤
      b * (1 + d) * (f (w + d) / (w + d - 1 + r)) := by
  have hp := weight_pos ha hr hw
  have hw' : a ≤ w + d := hw.trans (le_add_of_nonneg_right hd)
  have hp' := weight_pos ha hr hw'
  have he : w + d - 1 + r ≤ (1 + d) * (w - 1 + r) := by
    nlinarith [mul_nonneg hd (show 0 ≤ w - 2 + r by linarith)]
  have hq := mul_le_mul_of_nonneg_left he (mul_nonneg hb (hf.nn _ hw'))
  field_simp
  nlinarith only [hq]

theorem shift_integral (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f) (hv : a ≤ v)
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (∫ w in a..v, b * f (w + d) / (w - 1 + r)) ≤
      b * (1 + d) * (∫ u in (a + d)..(v + d), f u / (u - 1 + r)) := by
  have hc : ContinuousOn (fun w : ℝ => w + d) (Ici a) := by fun_prop
  have hm : MapsTo (fun w : ℝ => w + d) (Ici a) (Ici a) :=
    fun _ hw => (show a ≤ _ from hw).trans (le_add_of_nonneg_right hd)
  have hi : ContinuousOn (fun w => b * (1 + d) * (f (w + d) / (w + d - 1 + r))) (Ici a) :=
    continuousOn_const.mul ((weight_cont ha hr hf.cont).comp hc hm)
  calc
    _ ≤ ∫ w in a..v, b * (1 + d) * (f (w + d) / (w + d - 1 + r)) := by
      exact intervalIntegral.integral_mono_on hv
        (weight_int ha hr (shift_regular hf hd hb).cont le_rfl hv)
        (ContinuousOn.intervalIntegrable_of_Icc hv (hi.mono fun _ hw => hw.1))
        (fun _ hw => shift_weight ha hr hf hw.1 hb hd)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun x => b * (1 + d) * x)
        (intervalIntegral.integral_comp_add_right (fun u => f u / (u - 1 + r)) d)

theorem shift_lower (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f) (hd : 0 ≤ d)
    (hv : a + d ≤ v + 1) :
    (∫ u in (a + d)..(v + 1), f u / (u - 1 + r)) ≤ step a r f v := by
  have h : a ≤ a + d := le_add_of_nonneg_right hd
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (weight_int ha hr hf.cont le_rfl h) (weight_int ha hr hf.cont h hv)
  unfold step
  rw [← hi]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg h
    fun _ hu => weight_nn ha hr hf hu.1)

theorem shift_amplitude (j : ℕ) (he : 0 ≤ e) :
    (1 + e) * ((1 + e) ^ (j ^ 2) * (1 + (j : ℝ) * e)) ≤ (1 + e) ^ ((j + 1) ^ 2) := by
  calc
    _ ≤ (1 + e) * ((1 + e) ^ (j ^ 2) * (1 + e) ^ j) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ e) j)
          (by positivity)) (by positivity)
    _ = (1 + e) ^ (j ^ 2 + j + 1) := by
      rw [pow_succ (1 + e) (j ^ 2 + j), pow_add, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem step_transfer (j : ℕ) (ha : 2 ≤ a) (hv : a ≤ v + 1 + e)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hf : Regular a f) :
    (1 + e) * (∫ w in a..(v + 1 + e), (1 + e) ^ (j ^ 2) * f (w + j * e) / (w - 1 + r)) ≤
      (1 + e) ^ ((j + 1) ^ 2) * step a r f (v + ((j : ℝ) + 1) * e) := by
  have hd : 0 ≤ (j : ℝ) * e := by positivity
  have hb : 0 ≤ (1 + e) ^ (j ^ 2) := by positivity
  have hh := shift_integral ha hr hf hv hb hd
  have hv' : a + j * e ≤ v + ((j : ℝ) + 1) * e + 1 := by linarith
  rw [show v + 1 + e + j * e = v + ((j : ℝ) + 1) * e + 1 by ring] at hh
  have hi := shift_lower ha hr hf hd hv'
  have h := hh.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + e)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shift_amplitude j he) (step_nn ha hr hf (by linarith))

theorem step_transfer_plain (j : ℕ) (ha : 2 ≤ a) (hv : a ≤ v + 1 + e)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hf : Regular a f) :
    (∫ w in a..(v + 1 + e), (1 + e) ^ (j ^ 2) * f (w + j * e) / (w - 1 + r)) ≤
      (1 + e) ^ ((j + 1) ^ 2) * step a r f (v + ((j : ℝ) + 1) * e) := by
  refine le_trans (le_mul_of_one_le_left ?_ (by linarith : 1 ≤ 1 + e))
    (step_transfer j ha hv he hr hf)
  have h := shift_regular hf (by positivity : 0 ≤ (j : ℝ) * e)
    (by positivity : 0 ≤ (1 + e) ^ (j ^ 2))
  exact intervalIntegral.integral_nonneg hv fun _ hx => weight_nn ha hr h hx.1

theorem kernel_transfer {j : ℕ} (hj : 2 ≤ j)
    (hv : 2 + (↑(j % 2) : ℝ) ≤ v + 1 + e) (he : 0 ≤ e) (hr : 0 ≤ r) (hf : Regular 2 f) :
    (1 + e) * (∫ w in (2 + (↑(j % 2) : ℝ))..(v + 1 + e),
      (1 + e) ^ (j ^ 2) * kernel r f j (w + j * e) / (w - 1 + r)) ≤
      (1 + e) ^ ((j + 1) ^ 2) * kernel r f (j + 1) (v + ((j : ℝ) + 1) * e) := by
  rw [kernel_succ r f hj]
  exact step_transfer j (by simp) hv he hr (kernel_regular hr hf j)

theorem upper_transfer {D x t : ℝ} (hD : 0 < D) (hv : 2 ≤ v) (he : 0 ≤ e)
    (hx : 0 < x) (hb : x ≤ b) (ht : t ≤ x * (1 + e)) (hcut : (D - t) / x ≤ v) :
    D / x ≤ upper D b (v + e) := by
  have h : D - t ≤ v * x := (div_le_iff₀ hx).mp hcut
  refine div_le_div_of_nonneg_left hD.le (upper_den_pos hD b (by linarith : 2 ≤ v + e))
    (max_le ?_ ?_)
  · apply (div_le_iff₀ (show 0 < v + e + 1 by linarith)).mpr
    nlinarith only [h, ht]
  · nlinarith only [h, ht, mul_le_mul_of_nonneg_right hb (show 0 ≤ v + e by linarith)]

theorem seed_transfer {D : ℝ} (ha : 0 < a) (hb : 0 < b) (haD : 2 * a ≤ D)
    (hbD : 2 * b ≤ D) (hr : 0 ≤ r) (hv : 2 ≤ v) (he : 0 ≤ e) :
    (1 + e) * seed D a b r (v + e) ≤ (1 + e) ^ (2 ^ 2 : ℕ) * seed D a b r (v + 2 * e) := by
  have h₁ : 2 ≤ v + e := by linarith
  have h₂ : 2 ≤ v + 2 * e := by linarith
  have hs := seed_mono ha hb haD hbD hr h₁ h₂ (show v + e ≤ v + 2 * e by linarith)
  have hp : 1 + e ≤ (1 + e) ^ (2 ^ 2 : ℕ) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (show 1 ≤ 1 + e by linarith) (by norm_num : 1 ≤ (2 ^ 2 : ℕ))
  exact mul_le_mul hp hs ((seed_regular ha hb haD hbD hr).nn _ h₁) (by positivity)

end WuChen.Tail
