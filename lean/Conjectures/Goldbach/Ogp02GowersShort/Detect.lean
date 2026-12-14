import Conjectures.Goldbach.Ogp02GowersShort.OrderTwo
import Conjectures.Goldbach.Ogp02GowersShort.Descent

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem log_budget {d η : ℝ} (hd : 128 ≤ d) (hp : 0 < η) (hu : η ≤ 1) (n : ℕ) :
    Real.log (d / η ^ n) ≤ (Real.log d + (n : ℝ)) * height η := by
  have hd' : 1 ≤ d := by linarith
  have hh := mul_le_mul_of_nonneg_left (height_one hp hu) (Real.log_nonneg hd')
  rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
  unfold height at *
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem height_budget {D H c : ℝ} (hp : 0 < D) (hH : 1 ≤ H) (hc : Real.log D ≤ c * H)
    (L : ℕ) : height (1 / D ^ L) ≤ (1 + (L : ℝ) * c) * H := by
  rw [height, Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) L)]

theorem detect_next (s : ℕ) (hs : 2 ≤ s) (h : Detection s 1) : Detection (s + 1) 1 := by
  obtain ⟨d, L, hd, hstep⟩ := eta_step s hs
  obtain ⟨K, hk, hdet⟩ := h
  let n := (2 ^ (s + 1) : ℕ)
  let c := Real.log d + (n : ℝ)
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  let T := max (50 * c) (K * (1 + (L : ℝ) * c))
  have hT : 0 < T := lt_of_lt_of_le (by positivity : 0 < K * (1 + (L : ℝ) * c))
    (le_max_right _ _)
  refine ⟨T, hT, ?_⟩
  intro X f hx hf hf1 η hp hu
  rw [Real.rpow_one]
  have hx' : 1 ≤ X := by omega
  have hxR : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hη := hu.trans (U_le_one hx' hf)
  have hh := height_one hp hη
  have hh0 : 0 ≤ height η := by linarith
  let D := d / η ^ n
  have hlog : Real.log D ≤ c * height η := log_budget hd hp hη n
  obtain ⟨hD, hor⟩ := hstep hx' hf hp hu
  change 128 ≤ D at hD
  have hD' : 0 < D := by linarith
  rcases hor with hsmall | hlarge
  · left
    have hll := Real.log_le_log (by linarith [log_one hxR] : 0 < Real.log X)
      (show Real.log X ≤ D ^ 50 from hsmall)
    rw [Real.log_pow] at hll
    push_cast at hll
    have ht : 50 * c ≤ T := le_max_left _ _
    linarith only [hll, hlog, mul_le_mul_of_nonneg_right ht hh0]
  have hxη := height_budget hD' hh hlog L
  have ht : K * (1 + (L : ℝ) * c) ≤ T := le_max_right _ _
  have hK : K * height (1 / D ^ L) ≤ T * height η := by
    linarith only [mul_le_mul_of_nonneg_left hxη hk.le, mul_le_mul_of_nonneg_right ht hh0]
  have prev := hdet X f hx hf hf1 (1 / D ^ L) (by positivity) hlarge
  rw [Real.rpow_one] at prev
  exact prev.imp (fun h' => h'.trans hK) (fun h' => h'.mono (Real.exp_pos _) (Real.exp_le_exp.mpr hK))

theorem detect (s : ℕ) (hs : 2 ≤ s) : Detection s 1 := by
  induction s, hs using Nat.le_induction with
  | base => exact detect_two
  | succ s hs ih => exact detect_next s hs ih

theorem all_orders (s : ℕ) (hs : 2 ≤ s) : Bound s 1 :=
  (detect s hs).bound le_rfl

end OGPWindow.High
