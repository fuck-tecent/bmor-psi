import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.DeviationEvent
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.QuantitativeTail
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Model.PrimeComparison
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.ModelCountAux1

/- Original goldbach-frontier authors and contributors; Apache-2.0.
Quantitative combination of the original divisor-sum model and mixed bound. -/
namespace Goldbach.GlobalDeviation

open Finset

noncomputable section

set_option maxHeartbeats 4000000 in
theorem model_square_error {X n : ℕ} (hX : 1 ≤ X) (hn1 : 1 ≤ n) (hnN : n ≤ Y X) :
    |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * ModelCount.sing (Q₀ X) n| ≤
      18 * x X ^ (2 / 3 : ℝ) * L X ^ 4 := by
  have hQpos := Goldbach.PowerSavingShell.cutoff_pos hX
  obtain ⟨hw, -⟩ := ps_model_weights_of (Q₀ X) hQpos
  have hm := ModelCount.addCount_model_approx (Q₀ X) (Y X) n (weightBound (Q₀ X)) hw hn1 hnN
  change |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * ModelCount.sing (Q₀ X) n| ≤
    2 * ((Q₀ X : ℝ) * weightBound (Q₀ X)) ^ 2 at hm
  have hx1 : 1 ≤ x X := Goldbach.PowerSavingShell.one_le_x hX
  have hx0 : 0 < x X := by linarith
  have hQ : (Q₀ X : ℝ) ≤ x X ^ (1 / 3 : ℝ) :=
    Goldbach.PowerSavingShell.cutoff_le X
  have hroot : x X ^ (1 / 3 : ℝ) ≤ x X := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hQ2 : (Q₀ X : ℝ) ≤ 2 * x X := by linarith
  have hlog := Goldbach.PowerSavingShell.one_add_log_le_L hQpos hQ2
  have hlog0 : 0 ≤ 1 + Real.log (Q₀ X) := by
    have := Real.log_natCast_nonneg (Q₀ X)
    linarith
  have hB : weightBound (Q₀ X) ≤ 3 * L X ^ 2 := by
    unfold weightBound
    have := pow_le_pow_left₀ hlog0 hlog 2
    linarith
  have hB0 : 0 ≤ weightBound (Q₀ X) := by unfold weightBound; positivity
  have hQB := mul_le_mul hQ hB hB0 (Real.rpow_nonneg hx0.le _)
  have hsquare := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg (Q₀ X)) hB0) hQB 2
  have hT : (x X ^ (1 / 3 : ℝ)) ^ 2 = x X ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  calc
    _ ≤ 2 * ((Q₀ X : ℝ) * weightBound (Q₀ X)) ^ 2 := hm
    _ ≤ 2 * (x X ^ (1 / 3 : ℝ) * (3 * L X ^ 2)) ^ 2 := by linarith
    _ = 18 * (x X ^ (1 / 3 : ℝ)) ^ 2 * L X ^ 4 := by ring
    _ = _ := by rw [hT]

set_option maxHeartbeats 4000000 in
theorem mixed_power_error (hGRH : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 3 ≤ X → 1 ≤ n → n ≤ Y X →
      |(addCount (f X) (g X) (Y X) n).re| ≤
        (3 * C + 9) * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by
  obtain ⟨C, hC, hmix⟩ := ps_mixed_coefficient_of hGRH
  refine ⟨C, hC, ?_⟩
  intro X n hX3 hn1 hnN
  have hx1 : 1 ≤ x X := Goldbach.PowerSavingShell.one_le_x (by omega)
  have hx0 : 0 < x X := by linarith
  have h := hmix X n hX3 hn1 hnN
  have hW := LinnikAssembly.weightTotal_le (X := X) (by omega)
  have hW0 := LinnikAssembly.weightTotal_nonneg (Q₀ X)
  change ‖addCount (f X) (g X) (Y X) n‖ ≤
    weightTotal (Q₀ X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X)) at h
  have hsq : Real.sqrt (x X) = x X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have h56 : x X ^ (1 / 3 : ℝ) * x X ^ (1 / 2 : ℝ) = x X ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h23 : x X ^ (1 / 3 : ℝ) * x X ^ (1 / 3 : ℝ) ≤ x X ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hL1 : 1 ≤ L X := Goldbach.PowerSavingShell.one_le_L (by omega)
  have hL0 : 0 ≤ L X := by linarith
  have hbound : weightTotal (Q₀ X) * (C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X)) ≤
      (3 * C + 9) * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by
    have hinner : C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X) ≤
        C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2 := by linarith
    have hinner0 : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 + weightTotal (Q₀ X) := by positivity
    calc
      _ ≤ (3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) *
          (C * Real.sqrt (x X) * L X ^ 2 + 3 * x X ^ (1 / 3 : ℝ) * L X ^ 2) :=
        mul_le_mul hW hinner hinner0 (by positivity)
      _ = 3 * C * (x X ^ (1 / 3 : ℝ) * x X ^ (1 / 2 : ℝ)) * L X ^ 4 +
          9 * (x X ^ (1 / 3 : ℝ) * x X ^ (1 / 3 : ℝ)) * L X ^ 4 := by rw [hsq]; ring
      _ ≤ 3 * C * x X ^ (5 / 6 : ℝ) * L X ^ 4 + 9 * x X ^ (5 / 6 : ℝ) * L X ^ 4 := by
        rw [h56]
        gcongr
      _ = _ := by ring
  exact (Complex.abs_re_le_norm _).trans (h.trans hbound)

set_option maxHeartbeats 4000000 in
theorem coefficient_model_error (hGRH : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 8 ≤ X → X ≤ n → n ≤ 2 * X → Even n →
      |(addCount (f X) (f X) (Y X) n).re - (Rprime n - (n : ℝ) * S n)| ≤
        K * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by
  obtain ⟨K, hK, htail⟩ := singularTrunc_deviation_bound
  obtain ⟨C, hC, hmix⟩ := mixed_power_error hGRH
  refine ⟨400000 + 18 + 2 * (3 * C + 9) + 2 * K, by positivity, ?_⟩
  intro X n hX hnlo hnhi he
  have hn1 : 1 ≤ n := by omega
  have hnN : n ≤ Y X := hnhi
  have hx1 : 1 ≤ x X := Goldbach.PowerSavingShell.one_le_x (by omega)
  have hx0 : 0 < x X := by linarith
  have hL1 : 1 ≤ L X := Goldbach.PowerSavingShell.one_le_L (by omega)
  have hL4 : 1 ≤ L X ^ 4 := one_le_pow₀ hL1
  have hxdom (e : ℝ) (he : e ≤ 23 / 24) : x X ^ e ≤ x X ^ (23 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 he
  have hprime0 := prime_power_error (N := x X) (n := n)
    (by change (4 : ℝ) ≤ (X : ℝ); exact_mod_cast (show 4 ≤ X by omega))
    (by change (X : ℝ) ≤ (n : ℝ); exact_mod_cast hnlo)
    (by change (n : ℝ) ≤ 2 * (X : ℝ); exact_mod_cast hnhi)
  have hprime : |Goldbach.goldbachR n - Rprime n| ≤
      400000 * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by
    calc
      _ ≤ 400000 * x X ^ (11 / 16 : ℝ) := hprime0
      _ ≤ 400000 * x X ^ (23 / 24 : ℝ) :=
        mul_le_mul_of_nonneg_left (hxdom _ (by norm_num)) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL4
  have hgg := model_square_error (X := X) (by omega) hn1 hnN
  have hgg' : |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * ModelCount.sing (Q₀ X) n| ≤
      18 * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by
    apply hgg.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hxdom _ (by norm_num)) (by norm_num)) (by positivity)
  have htail0 := htail X n hX (by omega) hnN he
  have hnreal : (n : ℝ) ≤ 2 * x X := by
    change (n : ℝ) ≤ 2 * (X : ℝ)
    exact_mod_cast hnhi
  have htailn : |(n : ℝ) * (ModelCount.sing (Q₀ X) n - S n)| ≤
      2 * K * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      _ ≤ (2 * x X) * (K * x X ^ (-(1 / 24 : ℝ))) :=
        mul_le_mul hnreal htail0 (abs_nonneg _) (by positivity)
      _ = 2 * K * x X ^ (23 / 24 : ℝ) := by
        have hpow : x X * x X ^ (-(1 / 24 : ℝ)) = x X ^ (23 / 24 : ℝ) := by
          nth_rw 1 [← Real.rpow_one (x X)]
          rw [← Real.rpow_add hx0]
          norm_num
        calc
          _ = 2 * K * (x X * x X ^ (-(1 / 24 : ℝ))) := by ring
          _ = _ := by rw [hpow]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL4
  have hggtotal : |(addCount (g X) (g X) (Y X) n).re - (n : ℝ) * S n| ≤
      (18 + 2 * K) * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by
    calc
      _ = |((addCount (g X) (g X) (Y X) n).re - (n : ℝ) * ModelCount.sing (Q₀ X) n) +
          (n : ℝ) * (ModelCount.sing (Q₀ X) n - S n)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hgg' htailn)
      _ = _ := by ring
  have hmix0 := hmix X n (by omega) hn1 hnN
  have hmix' : |(addCount (f X) (g X) (Y X) n).re| ≤
      (3 * C + 9) * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by
    apply hmix0.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hxdom _ (by norm_num)) (by positivity)) (by positivity)
  have hid := LinnikAssembly.goldbachR_split X hnN
  have hdecomp : (addCount (f X) (f X) (Y X) n).re - (Rprime n - (n : ℝ) * S n) =
      (Goldbach.goldbachR n - Rprime n) +
      (-((addCount (g X) (g X) (Y X) n).re - (n : ℝ) * S n)) +
      (-2 * (addCount (f X) (g X) (Y X) n).re) := by linarith only [hid]
  rw [hdecomp]
  have hneg : |-((addCount (g X) (g X) (Y X) n).re - (n : ℝ) * S n)| ≤
      (18 + 2 * K) * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by simpa only [abs_neg] using hggtotal
  have htwomix : |-2 * (addCount (f X) (g X) (Y X) n).re| ≤
      2 * (3 * C + 9) * x X ^ (23 / 24 : ℝ) * L X ^ 4 := by
    rw [abs_mul]
    norm_num only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hmix']
  have ht := LinnikAssembly.three_term_le hprime hneg htwomix
  nlinarith only [ht]

set_option maxHeartbeats 4000000 in
theorem coefficient_error_eventually (hGRH : DirichletLZerosOnLine)
    (τ : ℝ) (hτ : τ < 1 / 24) :
    ∃ X₀ : ℕ, 8 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ n : ℕ, X ≤ n → n ≤ 2 * X → Even n →
        |(addCount (f X) (f X) (Y X) n).re - (Rprime n - (n : ℝ) * S n)| ≤
          (X : ℝ) ^ (1 - τ) / 2 := by
  obtain ⟨K, hK, herror⟩ := coefficient_model_error hGRH
  obtain ⟨X₁, -, hbudget⟩ := ps_log_budget_of (2 * K) (1 / 24 - τ) 4 (by linarith)
  refine ⟨max 8 X₁, le_max_left _ _, ?_⟩
  intro X hX n hnlo hnhi he
  have hX8 : 8 ≤ X := (le_max_left _ _).trans hX
  have hx0 : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hb := hbudget X ((le_max_right _ _).trans hX)
  rw [abs_of_pos (by positivity : 0 < 2 * K)] at hb
  have hp : x X ^ (23 / 24 : ℝ) * x X ^ (1 / 24 - τ) = x X ^ (1 - τ) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le (23 / 24 : ℝ))
  have ha := herror X n hX8 hnlo hnhi he
  change |(addCount (f X) (f X) (Y X) n).re - (Rprime n - (n : ℝ) * S n)| ≤
    x X ^ (1 - τ) / 2
  rw [hp] at hm
  nlinarith only [hm, ha]

end
end Goldbach.GlobalDeviation
