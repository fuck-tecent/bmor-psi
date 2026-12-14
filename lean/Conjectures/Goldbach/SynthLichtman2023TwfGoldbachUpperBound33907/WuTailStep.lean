import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   Estimates for a pair of alternating integral operators.
   The odd operator starts at 3, and the even operator starts at 2. -/

open Set MeasureTheory

noncomputable section
namespace WuChen.Tail

def step (a r : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ x in a..(v + 1), f x / (x - 1 + r)

structure Regular (a : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ici a)
  nn : ∀ x, a ≤ x → 0 ≤ f x

variable {a b c r v w : ℝ} {f g : ℝ → ℝ}

theorem weight_pos (ha : 2 ≤ a) (hr : 0 ≤ r) (hx : a ≤ w) :
    0 < w - 1 + r := by linarith

theorem weight_cont (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : ContinuousOn f (Ici a)) :
    ContinuousOn (fun x => f x / (x - 1 + r)) (Ici a) := by
  refine hf.div (by fun_prop) ?_
  exact fun _ hx => (weight_pos ha hr hx).ne'

theorem weight_int (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : ContinuousOn f (Ici a))
    (hb : a ≤ b) (hc : b ≤ c) :
    IntervalIntegrable (fun x => f x / (x - 1 + r)) volume b c := by
  apply ContinuousOn.intervalIntegrable_of_Icc hc
  exact (weight_cont ha hr hf).mono fun _ hx => hb.trans hx.1

theorem weight_nn (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f) (hx : a ≤ w) :
    0 ≤ f w / (w - 1 + r) :=
  div_nonneg (hf.nn w hx) (weight_pos ha hr hx).le

theorem step_cont (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : ContinuousOn f (Ici a))
    (hb : a ≤ b + 1) : ContinuousOn (step a r f) (Ici b) := by
  let h : ℝ → ℝ := fun t => f (max a t) / (max a t - 1 + r)
  have hh : Continuous h :=
    (weight_cont ha hr hf).comp_continuous
      (show Continuous (fun t : ℝ => max a t) by fun_prop) (fun t => le_max_left a t)
  have hi : Continuous (fun z => ∫ t in a..z, h t) :=
    intervalIntegral.continuous_primitive (fun x y => hh.intervalIntegrable x y) a
  have hc : Continuous (fun v => ∫ t in a..(v + 1), h t) :=
    hi.comp (show Continuous (fun v : ℝ => v + 1) by fun_prop)
  apply hc.continuousOn.congr
  intro x hx
  have hax : a ≤ x + 1 := hb.trans (add_le_add_left (show b ≤ x from hx) 1)
  unfold step
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hax] at ht
  simp only [h, max_eq_right ht.1]

theorem step_nn (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f) (hv : a ≤ v + 1) :
    0 ≤ step a r f v := by
  apply intervalIntegral.integral_nonneg hv
  exact fun _ hx => weight_nn ha hr hf hx.1

theorem step_regular (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f) (hb : a ≤ b + 1) :
    Regular b (step a r f) :=
  ⟨step_cont ha hr hf.cont hb, fun _ hx => step_nn ha hr hf (by linarith)⟩

theorem step_mono (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f)
    (hv : a ≤ v + 1) (hvw : v ≤ w) : step a r f v ≤ step a r f w := by
  have hw : v + 1 ≤ w + 1 := by linarith
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (weight_int ha hr hf.cont le_rfl hv) (weight_int ha hr hf.cont hv hw)
  have hn : 0 ≤ ∫ x in v + 1..(w + 1), f x / (x - 1 + r) :=
    intervalIntegral.integral_nonneg hw fun _ hx => weight_nn ha hr hf (hv.trans hx.1)
  unfold step
  exact hs ▸ le_add_of_nonneg_right hn

theorem step_bound (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : ContinuousOn f (Ici a))
    (hv : a ≤ v + 1) (hg : IntervalIntegrable g volume a (v + 1))
    (h : ∀ x ∈ Icc a (v + 1), f x ≤ g x * (x - 1 + r)) :
    step a r f v ≤ ∫ x in a..(v + 1), g x := by
  refine intervalIntegral.integral_mono_on hv (weight_int ha hr hf le_rfl hv) hg ?_
  exact fun x hx => (div_le_iff₀ (weight_pos ha hr hx.1)).2 (h x hx)

def odd (r : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => step 2 r f
  | n + 1 => step 2 r (step 3 r (odd r f n))

theorem odd_regular (hr : 0 ≤ r) (hf : Regular 2 f) (n : ℕ) : Regular 3 (odd r f n) := by
  induction n with
  | zero => exact step_regular le_rfl hr hf (by norm_num)
  | succ n ih =>
    exact step_regular le_rfl hr (step_regular (by norm_num) hr ih (by norm_num)) (by norm_num)

theorem odd_mono (hr : 0 ≤ r) (hf : Regular 2 f) (n : ℕ) :
    MonotoneOn (odd r f n) (Ici 3) := by
  intro v hv w _ hvw
  have h : 2 ≤ v + 1 := by linarith [show (3 : ℝ) ≤ v from hv]
  cases n with
  | zero => exact step_mono le_rfl hr hf h hvw
  | succ n =>
    exact step_mono le_rfl hr (step_regular (by norm_num) hr (odd_regular hr hf n)
      (by norm_num)) h hvw

end WuChen.Tail
