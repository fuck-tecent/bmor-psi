import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common
/- Abel identities adapted from Conjectures.Goldbach.JsLemma51Assembly. -/
namespace OriginBV
open Finset Real MeasureTheory


noncomputable def count (d a : ℕ) (x : ℝ) : ℝ :=
  (((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ)

private noncomputable def weight (d a n : ℕ) : ℝ :=
  if n.Prime ∧ Nat.ModEq d n a then log n else 0

noncomputable def theta (d a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, weight d a n

theorem theta_eq_sum (d a : ℕ) (x : ℝ) :
    theta d a x = ∑ p ∈ (range (⌊x⌋₊ + 1)).filter
      (fun n => n.Prime ∧ Nat.ModEq d n a), log (p : ℝ) := by
  simp [theta, weight, sum_filter, Nat.range_succ_eq_Icc_zero]

theorem count_eq_theta_div_log_add_integral (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    count d a x = theta d a x / log x + ∫ t in 2..x, theta d a t / (t * log t ^ 2) := by
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (log (n : ℝ))⁻¹ * weight d a n
  · simp only [count, card_eq_sum_ones, Nat.range_succ_eq_Icc_zero, sum_filter]
    push_cast
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime ∧ Nat.ModEq d n a
    · have hp : log (n : ℝ) ≠ 0 := log_ne_zero_of_pos_of_ne_one
          (by exact_mod_cast hn.1.pos) (by exact_mod_cast hn.1.ne_one)
      simp [weight, hn, hp]
    · simp [weight, hn]
  rw [sum_mul_eq_sub_integral_mul₁ (weight d a) (f := fun t : ℝ => (log t)⁻¹)
    (by simp [weight]) (by simp [weight]), ← intervalIntegral.integral_of_le hx]
  · change (log x)⁻¹ * theta d a x - _ = _
    have h : (∫ t in 2..x, deriv (fun z : ℝ => (log z)⁻¹) t * theta d a t) =
        -(∫ t in 2..x, theta d a t / (t * log t ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => by simp [field]
    change (log x)⁻¹ * theta d a x -
      (∫ t in 2..x, deriv (fun z : ℝ => (log z)⁻¹) t * theta d a t) = _
    rw [h]
    ring
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl := (log_pos (show 1 < t by linarith [ht.1])).ne'
    fun_prop
  · refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.congr ?_
      (fun _ _ => deriv_inv_log_apply) deriv_inv_log_apply
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl := (log_pos (show 1 < t by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt <| by fun_prop (disch := positivity)

private theorem theta_integrable (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => theta d a t / (t * log t ^ 2)) volume 2 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  simp only [theta, div_eq_inv_mul]
  apply integrableOn_mul_sum_Icc _ (by norm_num)
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl := (log_pos (show 1 < t by linarith [ht.1])).ne'
  exact ContinuousAt.continuousWithinAt <| by fun_prop (disch := positivity)

theorem count_sub_integral_eq (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    count d a x - (∫ t in (2 : ℝ)..x, 1 / log t) / d.totient =
      (theta d a x - x / d.totient) / log x +
      (∫ t in (2 : ℝ)..x, (theta d a t - t / d.totient) / (t * log t ^ 2)) +
      (2 / log 2) / d.totient := by
  have htpos (t : ℝ) (ht : t ∈ Set.uIcc 2 x) : 1 < t := by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  have hi : IntervalIntegrable (fun t : ℝ => 1 / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht0 : t ≠ 0 := by linarith [htpos t ht]
    have hl := (log_pos (htpos t ht)).ne'
    exact (continuousAt_const.div (continuousAt_log ht0) hl).continuousWithinAt
  have hj := Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num : (1:ℝ)<2)
    (show 1 < x by linarith)
  have main := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (2 : ℝ)) (b := x) (f := fun t : ℝ => t / log t)
    (f' := fun t => 1 / log t - 1 / log t ^ 2) (fun t ht => by
      have ht0 : t ≠ 0 := by linarith [htpos t ht]
      have hl := (log_pos (htpos t ht)).ne'
      have eq : 1 / log t - 1 / log t ^ 2 =
          (1 * log t - id t * t⁻¹) / log t ^ 2 := by
        simp only [id_eq]
        field_simp
      rw [eq]
      exact (hasDerivAt_id t).div (hasDerivAt_log ht0) hl) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at main
  have split : (∫ t in (2 : ℝ)..x, (theta d a t - t / d.totient) / (t * log t ^ 2)) =
      (∫ t in (2 : ℝ)..x, theta d a t / (t * log t ^ 2)) -
      (∫ t in (2 : ℝ)..x, 1 / log t ^ 2) / d.totient := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (theta_integrable d a hx)
      (hj.div_const _)]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : t ≠ 0 := by linarith [htpos t ht]
    dsimp only
    rw [sub_div]
    simp [field]
  rw [count_eq_theta_div_log_add_integral d a hx, split]
  linear_combination -(↑d.totient : ℝ)⁻¹ * main


noncomputable def countError (d a : ℕ) (x : ℝ) : ℝ :=
  count d a x - (∫ t in (2 : ℝ)..x, 1 / log t) / d.totient

noncomputable def thetaError (d a : ℕ) (x : ℝ) : ℝ :=
  theta d a x - x / d.totient

private theorem kernel_integrable (d a : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => thetaError d a t / (t * log t ^ 2)) volume 2 x := by
  have hj := Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num : (1:ℝ)<2)
    (show 1 < x by linarith)
  apply ((theta_integrable d a hx).sub (hj.div_const (d.totient : ℝ))).congr
  intro t ht
  rw [Set.uIoc_of_le hx] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  dsimp [thetaError]
  rw [sub_div]
  simp [field]


theorem countError_sub_eq (d a : ℕ) {y x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    countError d a x - countError d a y =
      thetaError d a x / log x - thetaError d a y / log y +
      ∫ t in y..x, thetaError d a t / (t * log t ^ 2) := by
  rw [← intervalIntegral.integral_interval_sub_left (kernel_integrable d a (hy.trans hyx))
    (kernel_integrable d a hy)]
  unfold countError thetaError
  rw [count_sub_integral_eq d a (hy.trans hyx), count_sub_integral_eq d a hy]
  ring


end OriginBV

namespace OriginBV
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

noncomputable def psi (d a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a), vonMangoldt n

theorem psi_sub_theta_eq (d a : ℕ) (x : ℝ) :
    psi d a x - theta d a x =
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ Nat.ModEq d n a), vonMangoldt n := by
  rw [theta_eq_sum, psi]
  have hi : Icc (1 : ℕ) ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    exact Finset.Icc_succ_left_eq_Ioc 0 _
  rw [hi, Nat.range_succ_eq_Icc_zero]
  simp only [sum_filter]
  have tweak : (∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime ∧ Nat.ModEq d n a then log (n:ℝ) else 0) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, if n.Prime ∧ Nat.ModEq d n a then log (n:ℝ) else 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩ : 0 ∈ Icc 0 ⌊x⌋₊)]
    simp [Finset.Icc_erase_left]
  rw [tweak, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by
    by_cases hp : n.Prime <;> by_cases ha : Nat.ModEq d n a <;>
      simp [hp, ha, vonMangoldt_apply_prime]

end OriginBV
