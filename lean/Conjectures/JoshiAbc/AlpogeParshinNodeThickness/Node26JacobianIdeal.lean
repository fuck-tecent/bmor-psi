import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.ParshinJacobian

open MvPolynomial ParshinJacobian
open scoped BigOperators

namespace ParshinThickness

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}

noncomputable def maximalMinor (P : Algebra.Presentation R S (Fin (n+1)) (Fin n))
    (j : Fin (n+1)) : S :=
  aeval P.val (Matrix.of fun (i t : Fin n) => pderiv (j.succAbove t) (P.relation i)).det

theorem signed_minor_on_coordinate (P : Algebra.Presentation R S (Fin (n+1)) (Fin n))
    (j : Fin (n+1)) : descended P (P.val j) = (-1 : S) ^ (j : ℕ) * maximalMinor P j := by
  classical
  rw [← show aeval (R := R) P.val (X j) = P.val j from aeval_X .., descended_aeval,
    ← polynomialDerivation_apply]
  simp only [polynomialDerivation, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [maximalMinor]
  · intro i _ hij
    simp [pderiv_X_of_ne hij.symm]
  · simp

/-- The scheme-theoretic chart ideal in the task equals the ideal of maximal
Jacobian minors, including multiplicities. -/
theorem chart_ideal_eq_maximal_minors (P : Algebra.Presentation R S (Fin (n+1)) (Fin n))
    (d : Derivation R S S) (hd : ∀ p, d (aeval P.val p) = aeval P.val (determinant P.relation p)) :
    Ideal.span (Set.range d) = Ideal.span (Set.range (maximalMinor P)) := by
  classical
  have ed : descended P = d := by
    ext x
    obtain ⟨p,rfl⟩ := P.aeval_val_surjective x
    exact (descended_aeval P p).trans (hd p).symm
  subst d
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨p,rfl⟩ := P.aeval_val_surjective x
    rw [descended_aeval, ← polynomialDerivation_apply]
    simp only [polynomialDerivation, sum_apply, smul_apply, smul_eq_mul, map_sum, map_mul]
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_left
    exact Ideal.subset_span (Set.mem_range_self j)
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h := Ideal.subset_span (Set.mem_range_self (f := descended P) (P.val j))
    rw [signed_minor_on_coordinate] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (isUnit_neg_one.pow (j : ℕ))).mp h

end ParshinThickness
