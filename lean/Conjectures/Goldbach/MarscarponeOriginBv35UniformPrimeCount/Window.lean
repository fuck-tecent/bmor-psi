import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Abel

namespace OriginBV
open Finset Real MeasureTheory

lemma count_interval (q a T : ℕ) :
    count q a (5 * (T : ℝ) / 4) - count q a T =
      (((Ioc T (5 * T / 4)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) := by
  have hf : ⌊5 * (T : ℝ) / 4⌋₊ = 5 * T / 4 := by
    have hh := (Nat.floor_div_natCast (K := ℝ) (↑(5 * T : ℕ)) 4)
    rw [Nat.floor_natCast] at hh
    simpa using hh
  let F := fun N : ℕ => (range (N + 1)).filter (fun p => p.Prime ∧ Nat.ModEq q p a)
  have hsub : F T ⊆ F (5 * T / 4) :=
    filter_subset_filter _ (range_mono (by omega))
  have he : F (5 * T / 4) \ F T =
      (Ioc T (5 * T / 4)).filter (fun p => p.Prime ∧ p % q = a % q) := by
    ext p
    simp only [F, mem_sdiff, mem_filter, mem_Ioc, Nat.ModEq]
    grind
  unfold count
  rw [hf, Nat.floor_natCast, ← he, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]

lemma li_integrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl := (log_pos (show 1 < t by linarith [ht.1])).ne'
  exact (continuousAt_const.div (continuousAt_log ht0) hl).continuousWithinAt

lemma count_difference (q a T : ℕ) (hT : 2 ≤ (T : ℝ)) :
    countError q a (5 * (T : ℝ) / 4) - countError q a T =
      (((Ioc T (5 * T / 4)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) -
        ∫ t in (T : ℝ)..(5 * (T : ℝ) / 4), (1 / (q.totient : ℝ)) / log t := by
  unfold countError
  rw [← count_interval, sub_sub_sub_comm, ← sub_div, intervalIntegral.integral_interval_sub_left
    (li_integrable (by linarith)) (li_integrable hT), ← intervalIntegral.integral_div]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by ring

lemma abel_bound {q a : ℕ} {X y x B : ℝ} (hX : 2 ≤ X) (hl : 1 ≤ log X)
    (hy : X ≤ y) (hyx : y ≤ x) (hx : x ≤ 2 * X)
    (hb : ∀ t : ℝ, X ≤ t → t ≤ 2 * X → |thetaError q a t| ≤ B) :
    |countError q a x - countError q a y| ≤ 3 * B := by
  have hp : 0 < X := by linarith
  have hb0 := (abs_nonneg _).trans (hb y hy (hyx.trans hx))
  have hlog (t : ℝ) (ht : X ≤ t) : 1 ≤ log t := hl.trans (log_le_log hp ht)
  have hend (t : ℝ) (ht : X ≤ t) (ht' : t ≤ 2 * X) :
      |thetaError q a t / log t| ≤ B := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le (hlog _ ht))]
    exact (div_le_self (abs_nonneg _) (hlog _ ht)).trans (hb t ht ht')
  have hi : |∫ t in y..x, thetaError q a t / (t * log t ^ 2)| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := B / X) ?_) ?_
    · intro t ht
      rw [Set.uIoc_of_le hyx] at ht
      have ht' := hy.trans ht.1.le
      have hd : X ≤ t * log t ^ 2 :=
        ht'.trans (le_mul_of_one_le_right (hp.le.trans ht') (one_le_pow₀ (hlog _ ht')))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp.trans_le hd)]
      exact div_le_div₀ hb0 (hb t ht' (ht.2.trans hx)) hp hd
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact (mul_le_mul_of_nonneg_left (show x - y ≤ X by linarith)
        (div_nonneg hb0 hp.le)).trans_eq (div_mul_cancel₀ _ hp.ne')
  rw [countError_sub_eq q a (hX.trans hy) hyx]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (hend x (hy.trans hyx) hx) (hend y hy (hyx.trans hx)))) hi).trans_eq (by ring))

end OriginBV
