import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctScale
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part040
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part041

/-!
Transfer the initial segment cut estimate of PrimeHalfGapShortWindowU3.Part040 to
the weight with all primes at most m deleted. This uses an L¹ comparison,
before the passage to a cube average.
-/

namespace GBDiag.Oct
open MrtTt2018 GreenTao Filter Finset ArithmeticFunction

private theorem discrepancy_le (w b m : ℕ) {P : ℕ} [NeZero P] (x : ZMod P) :
    |wTrickedDiffOnZMod w b (H w m) P x - bal w b m (x.val : ℤ)| ≤
      |vonMangoldt (gtW w * x.val + b) - truncTheta m (gtW w * x.val + b)| := by
  have hc : (x.val : ℤ) ∈ seg (H w m) ↔ 1 ≤ x.val ∧ x.val ≤ H w m := by
    rw [seg, mem_Icc]
    omega
  simp only [wTrickedDiffOnZMod, wTrickedLamOnZMod, intervalIndReal, bal, ← gtW_eq_primorialW, hc,
    Int.toNat_natCast]
  by_cases ht : 1 ≤ x.val ∧ x.val ≤ H w m
  · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, sub_sub_sub_cancel_right,
      delta, ← mul_sub, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (Nat.cast_pos.mpr (TZPS.primorial_pos _))).mpr
      (Nat.cast_le.mpr (Nat.totient_le _))
  · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, sub_zero, sub_zero, abs_zero]
    exact abs_nonneg _

theorem cut_bal (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ (P : ℕ) [NeZero P], P.Prime → 10 * H w m < P → P ≤ 20 * H w m →
    ∀ b ∈ unitsOf (gtW w), CutSmall3 P (fun x : ZMod P => bal w b m (x.val : ℤ)) ε := by
  obtain ⟨w₀, _, hw₀⟩ := cutSmall3_all_large_w_uniform (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop w₀] with w hw
  obtain ⟨H₀, _, hH₀⟩ := hw₀ w hw 10 (by decide)
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1 (trunc_tail (W := gtW w) (TZPS.primorial_pos w)
    (half_pos hε))
  filter_upwards [H_large w, (eventually_H w).eventually_ge_atTop H₀,
    (eventually_H w).eventually_ge_atTop P₀] with m hm hH hP
  intro P _ hp hlo hhi b hb
  obtain ⟨hbW, hcop⟩ := mem_filter.mp hb
  have hb' := mem_range.mp hbW
  have htail := hP₀ P (by omega) b m hb' (hm.2.1.trans (by omega))
  have herr : CutSmall3 P
      (fun x => wTrickedDiffOnZMod w b (H w m) P x - bal w b m (x.val : ℤ)) (ε / 2) := by
    apply cutSmall3_of_l1
    apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos P))).mpr
    exact (sum_le_sum fun x _ => discrepancy_le w b m x).trans htail
  rw [gtW_eq_primorialW] at hb' hcop
  have hfull := hH₀ (H w m) hH P hp hlo hhi b hb' hcop
  simpa only [sub_sub_cancel, add_halves] using cutSmall3_sub hfull herr

end GBDiag.Oct
