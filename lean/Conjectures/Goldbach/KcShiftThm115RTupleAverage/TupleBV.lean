import Conjectures.Goldbach.KcShiftThm115RTupleAverage.BrunRemainder
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairBV

open Finset Filter

namespace KcShiftTuple

private theorem root_divisor_bound {r d : ℕ} (N : ℤ) (a : Fin r → ℕ) (hd : Squarefree d)
    (hp : ∀ p ∈ d.primeFactors, (roots N a p).card ≤ r) :
    (roots N a d).card ≤ d.divisors.card ^ r := by
  rw [card_roots_squarefree N a hd, Nat.card_divisors hd.ne_zero, ← prod_pow]
  apply Finset.prod_le_prod
  intro p h
  have hfac := (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors h)
    hd.ne_zero).mp (Nat.dvd_of_mem_primeFactors h)
  have hle : r ≤ 2 ^ r := (Nat.lt_two_pow_self).le
  exact (hp _ h).trans (hle.trans (Nat.pow_le_pow_left (by omega) _))

/-- Both endpoint discrepancies, with the multiplicity of every reduced
residue class. The implied constant is independent of the tuple. -/
theorem tuple_root_ap_error (r : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ (N : ℤ) (a : Fin r → ℕ) (D : Finset ℕ),
      D ⊆ Icc 1 ⌊Y ^ (9 / 20 : ℝ)⌋₊ →
      (∀ d ∈ D, Squarefree d ∧ ∀ p ∈ d.primeFactors, (roots N a p).card ≤ r) →
      (∑ d ∈ D, ((roots N a d).card : ℝ) * (ChenCore.maxPrimeAPError Y d +
        ChenCore.maxPrimeAPError Y 1 / d.totient)) ≤ C * Y * Real.log Y ^ (-A) := by
  let J := 2^r + 1
  have hAJ : 0 < A + (J : ℝ) := by positivity
  obtain ⟨C₁,h₁,hBV⟩ := PrimeBV.max_prime_bv_weighted (9/20 : ℝ) (by norm_num) r A hA
  obtain ⟨C₂,h₂,hE⟩ := PrimeBV.max_prime_bv_weighted 0 (by norm_num) 0 _ hAJ
  refine ⟨C₁ + 2 * 2^J * C₂, by positivity, ?_⟩
  filter_upwards [hBV,hE,eventually_ge_atTop (Real.exp 1)] with Y hBY hEY heY
  have hY1 := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans heY
  have hY : 0 < Y := zero_lt_one.trans_le hY1
  have hL : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le hY).mpr heY
  have hL0 : 0 < Real.log Y := zero_lt_one.trans_le hL
  have he : ChenCore.maxPrimeAPError Y 1 ≤ C₂ * Y * Real.log Y ^ (-(A + J)) := by simpa using hEY
  let M := ⌊Y ^ (9/20 : ℝ)⌋₊
  have hM : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_rpow hY1 (by norm_num : (0:ℝ) ≤ 9/20))
  have hMY : (M : ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY.le _)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (9/20 : ℝ) ≤ 1))
  have hlM := Real.log_le_log (by exact_mod_cast hM : (0 : ℝ) < M) hMY
  have hlog := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M)
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log M)
    (by linarith : 1 + Real.log M ≤ 2 * Real.log Y) J
  have ht := (ExceptionalModuli.sum_divisors_pow_div_totient_le r M hM).trans
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))
  have hnn := PrimeBV.maxPrimeAPError_nonneg Y
  intro N a D hsub hroot
  let w := fun n : ℕ => (n.divisors.card : ℝ)^r
  let e := fun n : ℕ => ChenCore.maxPrimeAPError Y n + ChenCore.maxPrimeAPError Y 1 / n.totient
  have hen (n : ℕ) : 0 ≤ e n := add_nonneg (hnn _) (div_nonneg (hnn _) (by positivity))
  have hdom : (∑ d ∈ D, ((roots N a d).card : ℝ) * e d) ≤ ∑ d ∈ Icc 1 M, w d * e d := by
    calc _ ≤ ∑ d ∈ D, w d * e d := sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
            (by dsimp [w]; exact_mod_cast root_divisor_bound N a (hroot _ hd).1 (hroot _ hd).2) (hen d)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg (by dsimp [w]; positivity) (hen d))
  have hnorm := mul_le_mul he ht (sum_nonneg (fun n _ => by positivity)) (by positivity)
  have hcancel : (C₂ * Y * Real.log Y ^ (-(A+J)) * (2 * (2 * Real.log Y)^J)) =
      2 * 2^J * C₂ * Y * Real.log Y ^ (-A) := by
    rw [mul_pow, ← Real.rpow_natCast (Real.log Y) J]
    have h := Real.rpow_add hL0 (-(A+J)) (J : ℝ)
    rw [show -(A+(J:ℝ)) + J = -A by ring] at h
    linear_combination -(2 * 2^(J:ℕ) * C₂ * Y) * h
  have hparts : (∑ d ∈ Icc 1 M, w d * e d) =
      (∑ d ∈ Icc 1 M, w d * ChenCore.maxPrimeAPError Y d) +
      ChenCore.maxPrimeAPError Y 1 * (∑ d ∈ Icc 1 M, w d / d.totient) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    dsimp [e]; ring
  exact hdom.trans (hparts.le.trans ((add_le_add hBY (hnorm.trans_eq hcancel)).trans_eq (by ring)))

end KcShiftTuple
