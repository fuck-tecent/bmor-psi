import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators

theorem small_radical_criterion :
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ N : ℕ, 3 ≤ N →
      (∀ p ∈ N.primeFactors,
        (p : ℝ) < Real.log (Real.log (N : ℝ)) / (2 * As)) →
      rad N ≤ (Real.log (N : ℝ)) ^ As := by
  classical
  dsimp only
  intro As hAs N hN hp
  have hA : 0 < As := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let y : ℝ := Real.log (Real.log (N : ℝ)) / (2 * As)
  obtain ⟨p, hpN⟩ := Nat.nonempty_primeFactors.mpr (show 1 < N by omega)
  have hy : 0 ≤ y := le_of_lt (lt_trans (by exact_mod_cast (Nat.pos_of_mem_primeFactors hpN)) (hp p hpN))
  have hll : 0 ≤ Real.log (Real.log (N : ℝ)) := by
    have he : Real.log (Real.log (N : ℝ)) = y * (2 * As) := by
      dsimp only [y]
      field_simp
    rw [he]
    positivity
  have hsub : N.primeFactors ⊆ (Finset.range (Nat.floor y + 1)).filter Nat.Prime := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_of_mem_primeFactors hq⟩
    have hq' : q ≤ Nat.floor y := Nat.le_floor (le_of_lt (hp q hq))
    omega
  have hprod : N.primeFactors.prod id ≤ primorial (Nat.floor y) := by
    unfold primorial
    exact Finset.prod_le_prod_of_subset_of_one_le hsub (by
      intro q hq _
      exact (Finset.mem_filter.mp hq).2.one_lt.le)
  have hprod4 : (N.primeFactors.prod id : ℕ) ≤ 4 ^ Nat.floor y :=
    hprod.trans (primorial_le_four_pow _)
  have hprodpos : (0 : ℝ) < ((N.primeFactors.prod id : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun q hq => Nat.pos_of_mem_primeFactors hq)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have he : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hb : Real.log (((N.primeFactors.prod id : ℕ) : ℝ)) ≤
      (Nat.floor y : ℝ) * Real.log 4 := by
    have hh := Real.log_le_log hprodpos (show ((N.primeFactors.prod id : ℕ) : ℝ) ≤
      (4 : ℝ) ^ Nat.floor y by exact_mod_cast hprod4)
    simpa only [Real.log_pow] using hh
  have hfloor : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy
  have hscale : 2 * y ≤ As * Real.log (Real.log (N : ℝ)) := by
    dsimp only [y]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * As)).mpr
    nlinarith [sq_nonneg (As - 1), mul_nonneg hll (show 0 ≤ As ^ 2 - 1 by nlinarith)]
  apply (Real.log_le_log_iff hprodpos (Real.rpow_pos_of_pos hlog As)).mp
  rw [Real.log_rpow hlog]
  calc
    Real.log (((N.primeFactors.prod id : ℕ) : ℝ)) ≤ (Nat.floor y : ℝ) * Real.log 4 := hb
    _ ≤ y * Real.log 4 := mul_le_mul_of_nonneg_right hfloor (Real.log_nonneg (by norm_num))
    _ ≤ 2 * y := by nlinarith
    _ ≤ As * Real.log (Real.log (N : ℝ)) := hscale


theorem Conjectures.Goldbach.KcRadicalSmallRadicalCriterion :
by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ N : ℕ, 3 ≤ N →
      (∀ p ∈ N.primeFactors, (p : ℝ) < Real.log (Real.log (N : ℝ)) / (2 * As)) →
      rad N ≤ (Real.log (N : ℝ)) ^ As := by
  exact small_radical_criterion
