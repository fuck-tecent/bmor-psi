import Conjectures.Erdos.EpsMrtL2ShortVariance.Windows

namespace MrtShortVariance

open Finset MeasureTheory OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

private theorem sum_adjacent (F : ℝ → ℝ → ℂ)
    (hzero : ∀ x, F x x = 0)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → F a b + F b c = F a c)
    (x h : ℝ) (hh : 0 ≤ h) (m : ℕ) :
    (∑ j ∈ range m, F (x + (j : ℝ) * h) (x + ((j : ℝ) + 1) * h)) =
      F x (x + (m : ℝ) * h) := by
  induction m with
  | zero => simp [hzero]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    exact hadd _ _ _ (le_add_of_nonneg_right (by positivity)) (by linarith)

private theorem sum_Ioc_adjacent (f : ℕ → ℂ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n) + (∑ n ∈ Ioc ⌊b⌋₊ ⌊c⌋₊, f n) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊c⌋₊, f n := by
  rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
    Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hab) (Nat.floor_mono hbc)]

private theorem residual_sum (f : ℕ → ℂ) (t : ℝ) (c : ℂ) (x h : ℝ)
    (hh : 0 < h) (m : ℕ) (hm : 0 < m) :
    (∑ j ∈ range m, residual f t c h (x + (j : ℝ) * h)) =
      (m : ℂ) * residual f t c ((m : ℝ) * h) x := by
  have hi (a b : ℝ) : IntervalIntegrable (halaszPowerPhase (-t)) volume a b :=
    intervalIntegrable_powerPhase (-t) a b
  have hs := sum_adjacent
    (fun a b => ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n) (fun a => by simp)
    (fun _ _ _ => sum_Ioc_adjacent f) x h hh.le m
  have hp := sum_adjacent
    (fun a b => ∫ y in a..b, halaszPowerPhase (-t) y) (fun a => by simp)
    (fun a b c _ _ => intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c))
    x h hh.le m
  unfold residual shortMean phaseMean
  simp_rw [show ∀ j : ℕ, x + (j : ℝ) * h + h = x + ((j : ℝ) + 1) * h from
    fun _ => by ring]
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum, hs, hp]
  push_cast
  have hmℂ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hhℂ : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

theorem stretch_residual (f : ℕ → ℂ) (hf : OneBounded f) (t : ℝ) (c : ℂ)
    {X h : ℝ} (hX : 0 ≤ X) (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    (hlen : (m : ℝ) * h ≤ X) :
    (∫ x in X..2 * X, ‖residual f t c ((m : ℝ) * h) x‖ ^ 2) ≤
      ∫ x in X..3 * X, ‖residual f t c h x‖ ^ 2 := by
  let E := fun x => ‖residual f t c h x‖ ^ 2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hE : IntervalIntegrable E volume X (3 * X) :=
    intervalIntegrable_residual_sq f hf t c hh hX (by positivity)
  have hInt (j : ℕ) : IntervalIntegrable (fun x => E (x + (j : ℝ) * h))
      volume X (2 * X) := by
    have hi := intervalIntegrable_residual_sq f hf t c hh
      (a := X + (j : ℝ) * h) (b := 2 * X + (j : ℝ) * h) (by positivity) (by positivity)
    have he := hi.comp_add_right ((j : ℝ) * h) (by finiteness)
    simpa only [add_sub_cancel_right] using he
  have hpoint (x : ℝ) :
      ‖residual f t c ((m : ℝ) * h) x‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ j ∈ range m, E (x + (j : ℝ) * h) := by
    have hs := mrt_norm_sum_sq_le_card (range m)
      (fun j => residual f t c h (x + (j : ℝ) * h))
    rw [residual_sum f t c x h hh m hm, card_range, norm_mul, Complex.norm_natCast,
      mul_pow] at hs
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hmR).mpr
    have h' : (m : ℝ) * (‖residual f t c ((m : ℝ) * h) x‖ ^ 2 * (m : ℝ)) ≤
        (m : ℝ) * ∑ j ∈ range m, E (x + (j : ℝ) * h) := by
      calc
        _ = (m : ℝ) ^ 2 * ‖residual f t c ((m : ℝ) * h) x‖ ^ 2 := by ring
        _ ≤ _ := hs
    exact le_of_mul_le_mul_left h' hmR
  calc
    _ ≤ ∫ x in X..2 * X, (1 / (m : ℝ)) * ∑ j ∈ range m, E (x + (j : ℝ) * h) := by
      have hi := (IntervalIntegrable.sum (range m) (fun j _ => hInt j)).const_mul (1 / (m : ℝ))
      simp only [Finset.sum_apply] at hi
      refine intervalIntegral.integral_mono (by linarith)
        (intervalIntegrable_residual_sq f hf t c (mul_pos hmR hh) hX (by positivity))
        hi hpoint
    _ = (1 / (m : ℝ)) * ∑ j ∈ range m, ∫ x in X..2 * X, E (x + (j : ℝ) * h) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => hInt j)]
    _ ≤ (1 / (m : ℝ)) * ∑ _j ∈ range m, ∫ x in X..3 * X, E x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro j hj
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
      have hjh := (mul_le_mul_of_nonneg_right hjm hh.le).trans hlen
      rw [intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_mono_interval (le_add_of_nonneg_right (by positivity)) (by linarith)
        (by linarith) (Filter.Eventually.of_forall fun _ => sq_nonneg _) hE
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp
      rfl

theorem exists_subdivision {H R : ℝ} (hR : 0 < R) (hRH : R ≤ H) :
    ∃ (m : ℕ) (h : ℝ), 0 < m ∧ R / 2 ≤ h ∧ h ≤ R ∧ (m : ℝ) * h = H := by
  let m := ⌈H / R⌉₊
  have hH : 0 < H := hR.trans_le hRH
  have hratio : 1 ≤ H / R := (le_div_iff₀ hR).mpr (by simpa)
  have him : 1 ≤ (m : ℝ) := hratio.trans (Nat.le_ceil _)
  have hm : 0 < m := by exact_mod_cast him
  have hmR : 0 < (m : ℝ) := by positivity
  have hu : (m : ℝ) ≤ 2 * (H / R) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ H / R by positivity)
    change (m : ℝ) < H / R + 1 at h
    linarith
  refine ⟨m, H / (m : ℝ), hm, ?_, ?_, by field_simp⟩
  · apply (le_div_iff₀ hmR).mpr
    have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ R / 2 by positivity)
    convert hh using 1
    field_simp
  · apply (div_le_iff₀ hmR).mpr
    have h := (div_le_iff₀ hR).mp (Nat.le_ceil (H / R))
    simpa only [mul_comm] using h

end

end MrtShortVariance
