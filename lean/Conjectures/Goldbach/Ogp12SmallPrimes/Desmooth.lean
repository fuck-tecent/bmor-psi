import Conjectures.Goldbach.Ogp12SmallPrimes.Layers

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay
open OAI.LargePrimeGaps
open scoped Classical nonZeroDivisors
noncomputable section

lemma window_tau {X : ℝ} (hX : 2 ≤ X) (hL : 1 ≤ Real.log X) {n : ℕ} (hn : 1 ≤ (n : ℝ))
    (hnX : (n : ℝ) ≤ X) (j : ℕ) (h : ℝ) (he : h = n / Real.log X ^ (2 * j + 16)) :
    ∑ m ∈ Ioc n ⌊(n : ℝ) + h⌋₊, tau m ^ 2 ≤ 2 * 3 ^ 8 * n / Real.log X ^ j := by
  have hl : 0 < Real.log X := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hh : 0 < h := by rw [he]; positivity
  have hh' : h ≤ n := he.le.trans (div_le_self hn0.le (one_le_pow₀ hL))
  let S := Ioc n ⌊(n : ℝ) + h⌋₊
  have hcard : (S.card : ℝ) ≤ h := by
    have hle : n ≤ ⌊(n : ℝ) + h⌋₊ := Nat.le_floor (by linarith)
    unfold S
    rw [Nat.card_Ioc, Nat.cast_sub hle]
    linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) + h)]
  have hsub : S ⊆ Icc 1 ⌊2 * (n : ℝ)⌋₊ := by
    intro m hm
    obtain ⟨hm, hm'⟩ := mem_Ioc.mp hm
    exact mem_Icc.mpr ⟨by omega, hm'.trans (Nat.floor_mono (by linarith))⟩
  have hlog : 1 + Real.log (2 * (n : ℝ)) ≤ 3 * Real.log X := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith [Real.log_le_log (by norm_num) hX, Real.log_le_log hn0 hnX]
  have h4 : ∑ m ∈ S, (tau m ^ 2) ^ 2 ≤ 2 * n * (3 * Real.log X) ^ 16 := by
    simp only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans ?_
    refine (tau_moment (show 1 ≤ 2 * (n : ℝ) by linarith) 4).trans ?_
    have : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 16) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine (sq_sum_le_card_mul_sum_sq (s := S) (f := fun m => tau m ^ 2)).trans ?_
  refine (mul_le_mul hcard h4 (by positivity) hh.le).trans ?_
  rw [he, pow_add _ (2 * j) 16, mul_comm 2 j, pow_mul]
  calc
    _ = 2 * 3 ^ 16 * ((n : ℝ) / Real.log X ^ j) ^ 2 := by field_simp
    _ ≤ _ := by
      rw [mul_div_assoc (2 * 3 ^ 8 : ℝ), mul_pow (2 * 3 ^ 8 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

lemma unsmooth_tau {X : ℝ} (hX : 2 ≤ X) (hL : 1 ≤ Real.log X) {n : ℕ} (hn : 1 ≤ (n : ℝ))
    (hnX : (n : ℝ) ≤ X) (j : ℕ) (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ tau m ^ 2)
    {P : ℝ} (hw : ∀ y : ℝ, (n : ℝ) ≤ y → y ≤ 2 * n →
      ‖weightedPrefix a y‖ ≤ P * n ^ 2 / Real.log X ^ ((2 * j + 16) + j)) :
    ‖∑ m ∈ Icc 1 n, a m‖ ≤ (2 * P + 2 * 3 ^ 8) * n / Real.log X ^ j := by
  have hl : 0 < Real.log X := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  let h : ℝ := n / Real.log X ^ (2 * j + 16)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ n := div_le_self hn0.le (one_le_pow₀ hL)
  let T := ∑ m ∈ Ioc n ⌊(n : ℝ) + h⌋₊, ((((n : ℝ) + h - m : ℝ) : ℂ) * a m)
  have htail : ‖T‖ ≤ h * (2 * 3 ^ 8 * n / Real.log X ^ j) := by
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (window_tau hX hL hn hnX j h rfl) hh.le))
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hm, hm'⟩ := mem_Ioc.mp hm
    have hnm : (n : ℝ) < m := by exact_mod_cast hm
    have hmle : (m : ℝ) ≤ (n : ℝ) + h := (Nat.le_floor_iff (by positivity)).mp hm'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmle)]
    exact mul_le_mul (by linarith) (ha m) (norm_nonneg _) hh.le
  have hd := weightedPrefix_difference (x := (n : ℝ)) hh.le a
  rw [Nat.floor_natCast, show Ioc 0 n = Icc 1 n by exact (Icc_succ_left_eq_Ioc _ _).symm] at hd
  have heq : (h : ℂ) * ∑ m ∈ Icc 1 n, a m =
      (weightedPrefix a (n + h) - weightedPrefix a n) - T := by
    rw [hd, add_sub_cancel_right]
  apply le_of_mul_le_mul_left _ hh
  calc
    _ = ‖(h : ℂ) * ∑ m ∈ Icc 1 n, a m‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    _ ≤ ‖weightedPrefix a (n + h)‖ + ‖weightedPrefix a n‖ + ‖T‖ := by
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      refine (add_le_add (add_le_add (hw _ (by linarith) (by linarith))
        (hw _ le_rfl (by linarith))) htail).trans_eq ?_
      unfold h
      rw [pow_add _ (2 * j + 16) j]
      field_simp
      ring

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
