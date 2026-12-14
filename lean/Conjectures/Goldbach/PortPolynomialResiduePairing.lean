import Mathlib

open Polynomial

-- Independent remainder proof of the pairQ_nondegenerate task (CappuChira, 03a02ca).
theorem Conjectures.Goldbach.PortPolynomialResiduePairing : (by
  classical
  exact
    ∀ (K : Type) [Field K] (M p : Polynomial K), M.Monic →
      p %ₘ M ≠ 0 →
      ∃ j : ℕ, ((p * Polynomial.X^j) %ₘ M).coeff (M.natDegree-1) ≠ 0) := by
  intro K inst M p hM hne
  have hlt := natDegree_lt_natDegree hne (degree_modByMonic_lt p hM)
  let shift := M.natDegree - 1 - (p %ₘ M).natDegree
  have hslot : M.natDegree - 1 = (p %ₘ M).natDegree + shift := by unfold shift; omega
  have hsmall : ((p %ₘ M) * X ^ shift).degree < M.degree := by
    apply degree_lt_degree
    rw [natDegree_mul_X_pow shift hne, ← hslot]
    omega
  have hcongr : ((p %ₘ M) * X ^ shift) %ₘ M = (p * X ^ shift) %ₘ M := by
    apply modByMonic_eq_of_dvd_sub hM
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub p M) _
  refine ⟨shift, ?_⟩
  rw [← hcongr, (modByMonic_eq_self_iff hM).mpr hsmall, hslot,
    coeff_mul_X_pow, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hne
