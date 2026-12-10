import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairScale

open Finset Filter KcShiftP71.TypeI

namespace KcShiftTuple

/-- The two-index progression estimate at the actual Vaughan and Brun
cutoffs. The range of the intermediate modulus is discharged here. -/
theorem pair_bv_at_scale {A ζ T : ℝ} (hA : 0 < A) (hζ : ζ < 1) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x ^ (9/10 : ℝ) ≤ Y →
      ∀ (P : ℕ) (N : ℤ) (a : Fin 2 → ℕ), Squarefree P →
      (∀ p ∈ P.primeFactors, (p : ℝ) ≤ Real.exp ((Real.log x)^ζ) ∧ ¬(p : ℤ) ∣ N) →
      let U := x ^ (1/10 : ℝ)
      let R := ⌈T * Real.log (Real.log x)⌉₊
      let D := P.divisors.filter (fun d => d.primeFactors.card ≤ R+1)
      ∑ i ∈ I12 U, ∑ j ∈ I12 U, ∑ e ∈ D, ((∏ p ∈ e.primeFactors, (roots N a p).card : ℕ) : ℝ) *
        (ChenCore.maxPrimeAPError Y (hS i * hS j * e) +
         ChenCore.maxPrimeAPError Y 1 / ((hS i * hS j * e).totient : ℝ)) ≤ C * Y * Real.log Y ^ (-A) := by
  obtain ⟨C,hC,hBV⟩ := pair_sieve_ap_error A hA
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp hBV
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/10)).eventually (eventually_ge_atTop Y₀),
    brun_cutoff_scale hζ hT (by norm_num : (0 : ℝ) < 1/200)] with x hx hx₀ hcut
  intro Y hY P N a hP hp U R D
  apply hY₀ Y (hx₀.trans hY) U D N a
  · intro e he p hpe
    exact (hp _ (Nat.primeFactors_mono (Nat.mem_divisors.mp (mem_filter.mp he).1).1 hP.ne_zero hpe)).2
  · intro i hi j hj e he
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx
    exact pair_modulus_scale hx hY (Real.one_le_exp (Real.rpow_nonneg hl _)) hP
      (fun p h => (hp p h).1) hcut hi hj (Nat.mem_divisors.mp (mem_filter.mp he).1).1
      (mem_filter.mp he).2

end KcShiftTuple
