import Mathlib
import Conjectures.Goldbach.Li2025ShiftedPrimeLargestFactor0Part679

open scoped BigOperators
open KcOmegaShiftEven KcOmegaShiftOdd

namespace BakerHarman677

-- The threshold and its positive multinomial mass follow the verified Li 2025 argument.

private noncomputable def threshold (index : ℕ) : ℝ := if 7 ≤ index then 1 / 36 else 0

private theorem threshold_mono : Monotone threshold := by
  intro lower upper hle
  by_cases hl : 7 ≤ lower
  · simp only [threshold, ite_eq_left hl, ite_eq_left (hl.trans hle), le_refl]
  · rw [show threshold lower = 0 from ite_eq_right hl]
    unfold threshold
    split <;> norm_num

private theorem mass_pos_of_vector {rank : ℕ} {weight : ℕ → ℝ} (vector : Fin rank → ℕ)
    (hrange : ∀ index, vector index < rank + 1)
    (hsum : ∑ index, vector index ≤ rank) (hgood : ¬ isBadOcc rank vector)
    (hinc : ∀ index : Fin rank, 0 ≤ weight ((index : ℕ) + 1) - weight index)
    (hprod : 0 < ∏ index : Fin rank, (weight ((index : ℕ) + 1) - weight index) ^ vector index)
    (hout : 0 < 1 - weight rank) : 0 < multinomGood rank weight := by
  classical
  have hfac (num : ℕ) : 0 < (Nat.factorial num : ℝ) := by exact_mod_cast Nat.factorial_pos num
  unfold multinomGood
  refine Finset.sum_pos' (fun other _ => ?_) ⟨vector, Fintype.mem_piFinset.mpr
    (fun index => Finset.mem_range.mpr (hrange index)), ?_⟩
  · split_ifs
    · unfold multinomTerm
      exact mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun index _ => pow_nonneg (hinc index) _)) (pow_nonneg hout.le _)
    · exact le_rfl
  · rw [ite_eq_left ⟨hsum, hgood⟩]
    unfold multinomTerm
    exact mul_pos (mul_pos (div_pos (hfac _)
      (mul_pos (Finset.prod_pos fun _ _ => hfac _) (hfac _))) hprod) (pow_pos hout _)

private theorem mass_pos {rank : ℕ} (hrank : 7 ≤ rank) : 0 < multinomGood rank threshold := by
  classical
  let bucket : Fin rank := ⟨6, by omega⟩
  let hits : Fin rank → ℕ := fun index => if index = bucket then rank else 0
  have hrange (index : Fin rank) : hits index < rank + 1 := by
    dsimp only [hits]
    split <;> omega
  have hsum : ∑ index : Fin rank, hits index = rank := by simp [hits]
  have hbad : ¬ isBadOcc rank hits := by
    intro hbad
    have hlast := hbad.2 rank (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hall : Finset.univ.filter (fun index : Fin rank => (index : ℕ) < rank) = Finset.univ :=
      Finset.filter_true_of_mem (fun index _ => index.isLt)
    rw [hall, hsum] at hlast
    omega
  have hinc (index : Fin rank) : 0 ≤ threshold ((index : ℕ) + 1) - threshold (index : ℕ) :=
    sub_nonneg.mpr (threshold_mono (Nat.le_succ _))
  have hweight : 0 < ∏ index : Fin rank,
      (threshold ((index : ℕ) + 1) - threshold (index : ℕ)) ^ hits index := by
    apply Finset.prod_pos
    intro index _
    by_cases heq : index = bucket
    · subst index
      apply pow_pos
      norm_num [bucket, threshold]
    · simp [hits, heq]
  exact mass_pos_of_vector (weight := threshold) hits hrange hsum.le hbad hinc
    hweight (by norm_num [threshold, hrank])

set_option maxHeartbeats 1800000 in
private theorem count_large_factors {rank : ℕ} (hrank : 7 ≤ rank) :
letI := Classical.propDecidable;
∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
  ((((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p - 1) ∧ (q : ℝ) > (p : ℝ) ^ ((677 : ℝ) / 1000))).card : ℝ)
    ≥ c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
  classical
  have hzero (index : ℕ) (hindex : index < 7) : threshold index = 0 :=
    ite_eq_right (Nat.not_le_of_lt hindex)
  have hpos (index : ℕ) (hindex : index ∈ Finset.Icc 7 rank) : 0 < threshold index := by
    norm_num [threshold, (Finset.mem_Icc.mp hindex).1]
  have hlt (index : ℕ) (hindex : index ∈ Finset.Icc 7 rank) : threshold index < gamma index := by
    have hlow := (Finset.mem_Icc.mp hindex).1
    exact lt_of_lt_of_le (show threshold index < gamma 7 by norm_num [threshold, hlow, gamma])
      (gamma_mono hlow)
  have hmono (index : ℕ) (_ : index ∈ Finset.Icc 7 (rank - 1)) :
      threshold index ≤ threshold (index + 1) := threshold_mono (Nat.le_succ _)
  let mass := multinomGood rank threshold
  have htau : 0 < mass / 4 := div_pos (mass_pos hrank) (by norm_num)
  obtain ⟨exponent, hexp, hexp', htot⟩ :=
    sum_inv_totient_Munion_close hrank hzero hpos hlt hmono
      (τ := (mass / 4) / 8) (div_pos htau (by norm_num))
  obtain ⟨base, hbase, hmid⟩ :=
    count_mid_shift_bounds_odd (b := 1) (by norm_num) ⟨0, by norm_num⟩
      hrank hzero hpos hlt hmono hexp hexp'
      (δd := 1 / 200) (by norm_num) le_rfl htau
  obtain ⟨midMin, hmidMin⟩ := hmid base le_rfl (1 / 4) (by norm_num) le_rfl
    (htot exponent le_rfl hexp' base (1 / 200) hbase (by norm_num) le_rfl)
  obtain ⟨auxMin, hauxMin⟩ :=
    Munion_properties hrank hpos hlt hmono hbase hexp hexp'
      (δd := 1 / 200) (by norm_num) le_rfl (η := 1 / 4) (by norm_num) le_rfl
  let coeff : ℝ := (1 - 1 / 4) * mass - mass / 4
  have hcoeff : 0 < coeff := by dsimp only [coeff]; linarith only [htau]
  let c : ℝ := coeff * (Sb 1 / 2) / (Nat.factorial rank : ℝ)
  have hc : 0 < c := div_pos (mul_pos hcoeff (div_pos (Sb_pos 1) (by norm_num))) (by positivity)
  obtain ⟨logMin, hlogMin⟩ := exists_nat_gt (Real.exp (Real.exp 1))
  refine ⟨c, hc, max (max midMin auxMin) (max 1024 logMin), by omega, ?_⟩
  intro bound hbound
  have hmidB : midMin ≤ bound := by omega
  have hauxB : auxMin ≤ bound := by omega
  have hbpos : 0 < (bound : ℝ) := by exact_mod_cast (show 0 < bound by omega)
  have hexp : Real.exp (Real.exp 1) ≤ (bound : ℝ) :=
    hlogMin.le.trans (by exact_mod_cast (show logMin ≤ bound by omega))
  have hlog := (Real.le_log_iff_exp_le hbpos).2 hexp
  have hloglog : 1 ≤ Real.log (Real.log (bound : ℝ)) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hlog)).2 hlog
  have hpow : 1 ≤ (Real.log (Real.log (bound : ℝ))) ^ rank := one_le_pow₀ hloglog
  -- Above the logarithmic cutoff, the seventh-rank estimate retains its full counting scale.
  have hnorm : c * (bound : ℝ) / (Real.log (bound : ℝ)) ^ 2 ≤
      coeff * HbOdd 1 (rank + 2) bound := by
    calc
      _ ≤ (c * (bound : ℝ) / (Real.log (bound : ℝ)) ^ 2) *
          (Real.log (Real.log (bound : ℝ))) ^ rank :=
        le_mul_of_one_le_right (by positivity) hpow
      _ = _ := by
        simp only [c, HbOdd, Nat.add_sub_cancel, div_eq_mul_inv, mul_inv_rev]
        ring
  refine (hnorm.trans (hmidMin bound hmidB).2.1).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro prime hmem
  obtain ⟨hin, hprime, hcentral, _, marker, hmarker, hdvd, hfactor⟩ := Finset.mem_filter.mp hmem
  have htop : prime ≤ bound := by have := Finset.mem_range.mp hin; omega
  have hcent : bound ≤ 4 * prime := by
    exact_mod_cast (show (bound : ℝ) ≤ 4 * (prime : ℝ) by linarith)
  have hp : 256 ≤ prime := by omega
  have hd : Int.natAbs ((prime : ℤ) - 1) = prime - 1 := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ prime)]
    rfl
  rw [hd] at hdvd hfactor
  let factor := (prime - 1) / (2 * marker)
  have hprod : 2 * marker * factor = prime - 1 := Nat.mul_div_cancel' hdvd
  have haux := Naux_le 1 bound
  norm_num at haux
  have hauxSq : (Naux 1 bound : ℝ) ≤ (prime : ℝ) ^ 2 := by
    have hlinear : Naux 1 bound ≤ 9 * prime := by omega
    have hsquare : 9 * prime ≤ prime ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right prime (show 9 ≤ prime by omega)
    exact_mod_cast hlinear.trans hsquare
  have hsize := (hauxMin (Naux 1 bound) (hauxB.trans (by
    have := Naux_ge 1 bound
    omega))).2.1 marker hmarker
  have hstrong := Li679.large_factor hp hauxSq hsize hprod
  have hweak : (prime : ℝ) ^ ((677 : ℝ) / 1000) ≤ (prime : ℝ) ^ ((679 : ℝ) / 1000) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ prime by omega)) (by norm_num)
  apply (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mpr
  exact ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, htop⟩, hprime, factor, hfactor,
    ⟨2 * marker, by simpa only [mul_comm factor] using hprod.symm⟩, hweak.trans_lt hstrong⟩

end BakerHarman677

theorem Conjectures.Goldbach.BakerHarman1998ShiftedPrimeLargestFactor0Part677 : (letI := Classical.propDecidable;
∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
  ((((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ (p - 1) ∧ (q : ℝ) > (p : ℝ) ^ ((677 : ℝ) / 1000))).card : ℝ)
    ≥ c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by
  exact BakerHarman677.count_large_factors (rank := 7) le_rfl
