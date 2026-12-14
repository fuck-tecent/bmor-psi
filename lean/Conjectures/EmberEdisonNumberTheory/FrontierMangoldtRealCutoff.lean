import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

/-
SPDX-License-Identifier: Apache-2.0
Real-cutoff restatement of the archived progression discrepancy.
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierMangoldtRealCutoff :
    (∃ K : ℝ, 0 < K ∧ ∀ (q a : ℕ) (u : ℝ), 0 < q → Nat.Coprime a q → 2 ≤ u →
      |((Finset.Icc 1 ⌊u⌋₊).filter (fun n => n % q = a % q)).sum
          (fun n => ArithmeticFunction.vonMangoldt n) - u / (q.totient : ℝ)| ≤
        K * Real.sqrt u * Real.log (2 * (q : ℝ) * u) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C + 1, by linarith, ?_⟩
  intro q a u hq ha hu
  let X : ℕ := ⌊u⌋₊
  let S := ((Finset.range (X + 1)).filter (fun n => n % q = a % q)).sum
    (fun n => ArithmeticFunction.vonMangoldt n)
  have hu0 : 0 ≤ u := by linarith
  have hX2 : 2 ≤ X := (Nat.le_floor_iff hu0).mpr (by simpa using hu)
  have hXu : (X : ℝ) ≤ u := Nat.floor_le hu0
  have huX : u < (X : ℝ) + 1 := Nat.lt_floor_add_one u
  have hsum : ((Finset.Icc 1 X).filter (fun n => n % q = a % q)).sum
      (fun n => ArithmeticFunction.vonMangoldt n) = S := by
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      exact ⟨by omega, hn.2⟩
    · intro n hn hnot
      have hz : n = 0 := by
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn hnot
        by_contra hne
        exact hnot ⟨⟨by omega, by omega⟩, hn.2⟩
      subst n
      simp
  change |((Finset.Icc 1 X).filter (fun n => n % q = a % q)).sum
      (fun n => ArithmeticFunction.vonMangoldt n) - u / (q.totient : ℝ)| ≤ _
  rw [hsum]
  have ht : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.totient_pos.mpr hq))
  have ht₀ : 0 < (q.totient : ℝ) := by linarith
  have hfrac : |(X : ℝ) / (q.totient : ℝ) - u / (q.totient : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos ht₀, abs_of_nonpos (sub_nonpos.mpr hXu)]
    apply (div_le_iff₀ ht₀).mpr
    linarith
  let xlog := 2 * (q : ℝ) * (X : ℝ)
  let ulog := 2 * (q : ℝ) * u
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hq)
  have hx₂ : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hxl : 4 ≤ xlog := by
    calc
      (4 : ℝ) = 2 * 1 * 2 := by norm_num
      _ ≤ xlog := by
        dsimp [xlog]
        gcongr
  have hxu : xlog ≤ ulog := mul_le_mul_of_nonneg_left hXu (by positivity)
  have hul : 4 ≤ ulog := hxl.trans hxu
  have hlx : 0 ≤ Real.log xlog := Real.log_nonneg (by linarith)
  have hlogs : Real.log xlog ^ 2 ≤ Real.log ulog ^ 2 :=
    pow_le_pow_left₀ hlx (Real.log_le_log (by linarith) hxu) 2
  have hscale : 1 ≤ Real.sqrt u * Real.log ulog ^ 2 := by
    have hroot : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
    have hlog : 1 ≤ Real.log ulog := (Real.le_log_iff_exp_le (by linarith)).mpr
      (Real.exp_one_lt_d9.le.trans (by linarith))
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul hroot (one_le_pow₀ hlog) (by norm_num) (Real.sqrt_nonneg _)
  have hnatural : |S - (X : ℝ) / (q.totient : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * Real.log xlog ^ 2 := hbound q a X hq ha hX2
  have hrescale : C * Real.sqrt (X : ℝ) * Real.log xlog ^ 2 ≤
      C * (Real.sqrt u * Real.log ulog ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hXu) hlogs (sq_nonneg _) (Real.sqrt_nonneg _)) hC.le
  calc
    |S - u / (q.totient : ℝ)| ≤
        |S - (X : ℝ) / (q.totient : ℝ)| + |(X : ℝ) / (q.totient : ℝ) - u / (q.totient : ℝ)| :=
      abs_sub_le _ _ _
    _ ≤ C * (Real.sqrt u * Real.log ulog ^ 2) + 1 := add_le_add (hnatural.trans hrescale) hfrac
    _ ≤ C * (Real.sqrt u * Real.log ulog ^ 2) + Real.sqrt u * Real.log ulog ^ 2 :=
      (add_le_add le_rfl hscale)
    _ = _ := by dsimp [ulog]; ring
