import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.Projection

open Finset
open scoped ArithmeticFunction

namespace IsolatedGoldbachFourier

theorem apBound_from_main : ∃ C : ℝ, 1 ≤ C ∧ APBound C := by
  obtain ⟨C, hC, hpnt⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C + 8, by linarith, ?_⟩
  intro q a hq ha t ht
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφpos : (0 : ℝ) < q.totient := by linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * (q : ℝ) * (t + 1)) := by
    refine (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans ?_
    apply Real.log_le_log (by norm_num)
    nlinarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (t + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ t + 1 by linarith)
  have hbudget : (1 / 4 : ℝ) ≤
      Real.sqrt (t + 1) * (Real.log (2 * (q : ℝ) * (t + 1))) ^ 2 := by
    calc
      _ = 1 * (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have habove : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  change |apPrefix q a t - t / (q.totient : ℝ)| ≤
    (C + 8) * Real.sqrt (t + 1) * (Real.log (2 * (q : ℝ) * (t + 1))) ^ 2
  by_cases hbig : 2 ≤ ⌊t⌋₊
  · have hm := hpnt q a ⌊t⌋₊ hq ha hbig
    have hlogNat : 0 ≤ Real.log (2 * (q : ℝ) * (⌊t⌋₊ : ℝ)) := by
      apply Real.log_nonneg
      have hbigR : (2 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hbig
      nlinarith
    have herr : |((⌊t⌋₊ : ℝ) - t) / (q.totient : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_nonpos (sub_nonpos.mpr hfloor), abs_of_pos hφpos]
      apply (div_le_iff₀ hφpos).mpr
      linarith
    calc
      _ ≤ |apPrefix q a t - (⌊t⌋₊ : ℝ) / (q.totient : ℝ)| +
          |((⌊t⌋₊ : ℝ) - t) / (q.totient : ℝ)| := by
        convert abs_add_le (apPrefix q a t - (⌊t⌋₊ : ℝ) / (q.totient : ℝ))
          (((⌊t⌋₊ : ℝ) - t) / (q.totient : ℝ)) using 2
        ring
      _ ≤ C * Real.sqrt (⌊t⌋₊ : ℝ) * (Real.log (2 * (q : ℝ) * (⌊t⌋₊ : ℝ))) ^ 2 + 1 := by
        exact add_le_add hm herr
      _ ≤ C * Real.sqrt (t + 1) * (Real.log (2 * (q : ℝ) * (t + 1))) ^ 2 + 1 := by
        gcongr
        all_goals linarith
      _ ≤ _ := by nlinarith
  · have hzero : apPrefix q a t = 0 := by
      unfold apPrefix
      apply Finset.sum_eq_zero
      intro n hn
      have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      have : n ≤ 1 := by omega
      interval_cases n <;> simp
    have hfloorSmall : (⌊t⌋₊ : ℝ) ≤ 1 := by exact_mod_cast (show ⌊t⌋₊ ≤ 1 by omega)
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg (div_nonneg ht hφpos.le)]
    calc
      t / (q.totient : ℝ) ≤ 2 := by rw [div_le_iff₀ hφpos]; linarith
      _ ≤ (C + 8) * Real.sqrt (t + 1) * (Real.log (2 * (q : ℝ) * (t + 1))) ^ 2 := by
        nlinarith [mul_nonneg hC.le ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hbudget)]

theorem projected_major_arc_from_main :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X q W a : ℕ) [NeZero W], 1 ≤ X → 0 < q →
      ∀ (b : ZMod W) (β : ℝ),
        ‖restrictedSum W b X ((a : ℝ) / (q * W : ℕ) + β) -
          projectedCoeff q W a b * kernel X β‖ ≤ errorBound C X (q * W) β := by
  obtain ⟨C, hC, hAP⟩ := apBound_from_main
  exact ⟨C, hC, projected_major_arc C hC hAP⟩

end IsolatedGoldbachFourier
