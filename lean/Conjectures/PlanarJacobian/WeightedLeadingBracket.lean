import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.SplitIfs

open MvPolynomial Finsupp

namespace PlanarWeightedBracket

private theorem leading_product {k : Type*} [Field k]
    (P Q : MvPolynomial (Fin 2) k) (w : Fin 2 → ℕ) (i j : Fin 2) (d : Fin 2 →₀ ℕ) :
    let m := weightedTotalDegree w P
    let n := weightedTotalDegree w Q
    (pderiv i (weightedHomogeneousComponent w m P) *
      pderiv j (weightedHomogeneousComponent w n Q)).coeff d =
      if weight w d + w i + w j = m + n then (pderiv i P * pderiv j Q).coeff d else 0 := by
  classical
  intro m n
  simp only [coeff_mul]
  have term (x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) (hx : x ∈ Finset.antidiagonal d) :
      (pderiv i (weightedHomogeneousComponent w m P)).coeff x.1 *
        (pderiv j (weightedHomogeneousComponent w n Q)).coeff x.2 =
      if weight w d + w i + w j = m + n then
        (pderiv i P).coeff x.1 * (pderiv j Q).coeff x.2 else 0 := by
    have he := congrArg (weight w) (Finset.mem_antidiagonal.mp hx)
    rw [map_add] at he
    simp only [coeff_pderiv, coeff_weightedHomogeneousComponent, map_add, weight_single, one_smul]
    by_cases hp : P.coeff (x.1 + single i 1) = 0
    · simp [hp, apply_ite]
    by_cases hq : Q.coeff (x.2 + single j 1) = 0
    · simp [hq]
    have hp' := le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr hp)
    have hq' := le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr hq)
    simp only [map_add, weight_single, one_smul] at hp' hq'
    change _ ≤ m at hp'
    change _ ≤ n at hq'
    split_ifs <;> first | rfl | omega | simp_all
  rw [Finset.sum_congr rfl term]
  split <;> simp_all

end PlanarWeightedBracket


theorem Conjectures.PlanarJacobian.WeightedLeadingBracket : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (P Q : A) (w : Fin 2 → ℕ), (∀ i, 0 < w i) → IsUnit (J P Q) →
    let m := MvPolynomial.weightedTotalDegree w P
    let n := MvPolynomial.weightedTotalDegree w Q
    w 0 + w 1 < m + n →
      J (MvPolynomial.weightedHomogeneousComponent w m P)
        (MvPolynomial.weightedHomogeneousComponent w n Q) = 0) := by
  classical
  intro k _ _ A J P Q w _ hu m n hmn
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  ext d
  change (_ - _ : MvPolynomial (Fin 2) k).coeff d = _
  rw [coeff_sub, PlanarWeightedBracket.leading_product, PlanarWeightedBracket.leading_product]
  change _ - _ = (0 : k)
  have he : weight w d + w 1 + w 0 = weight w d + w 0 + w 1 := by omega
  simp only [he]
  split_ifs with hd
  · have hd0 : d ≠ 0 := by
      intro h
      subst d
      simp only [map_zero, zero_add] at hd
      change w 0 + w 1 < weightedTotalDegree w P + weightedTotalDegree w Q at hmn
      omega
    have h := congrArg (fun r : MvPolynomial (Fin 2) k => r.coeff d) hc
    simpa only [J, coeff_sub, coeff_C_of_ne_zero hd0] using h
  · simp
