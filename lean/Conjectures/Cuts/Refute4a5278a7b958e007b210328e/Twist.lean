import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs

namespace Shift18

/-- A logarithmic phase vector implements a horizontal translation of the polynomial. -/
noncomputable def translation (K : ℕ) (d : ℝ) (p : Fin (K+1)) : ℝ :=
  d * Real.log p.val / (2 * Real.pi)

@[simp] theorem translation_zero (K : ℕ) (d : ℝ) : translation K d 0 = 0 := by
  simp [translation]

private theorem sum_log_factors {n K : ℕ} (hn : 1 ≤ n) (hk : n ≤ K) :
    (∑ p : Fin (K+1), (n.factorization p.val : ℝ) * Real.log p.val) = Real.log n := by
  let f : ℕ → ℝ := fun p => (n.factorization p : ℝ) * Real.log p
  change (∑ p : Fin (K+1), f p.val) = Real.log n
  rw [Fin.sum_univ_eq_sum_range f, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    rw [Finset.mem_range]
    exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans_lt (by omega)
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]

theorem twist (K : ℕ) (d : ℝ) (z : ℂ) :
    (∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
      (n.factorization p.val:ℝ)*(2*Real.pi*translation K d p)) *
        (n:ℂ)^(-1/2-Complex.I*z)) = F K (z-(d:ℂ)) := by
  unfold F
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn, hnk⟩ := Finset.mem_Icc.mp hn
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have hh : (∑ p : Fin (K+1), (n.factorization p.val:ℝ)*(2*Real.pi*translation K d p)) =
      d * Real.log n := by
    rw [← sum_log_factors hn hnk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold translation
    field_simp
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnr : 0 ≤ (n:ℝ) := by positivity
  have hlog : Complex.log (n:ℂ) = (Real.log n:ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnr).symm
  rw [hh, e, Complex.cpow_def_of_ne_zero hnc, Complex.cpow_def_of_ne_zero hnc, ← Complex.exp_add,
    hlog]
  congr 1
  push_cast
  ring

end Shift18
