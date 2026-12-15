import Conjectures.Erdos.Oai14Nagell.Frame
import Conjectures.Erdos.Oai14Nagell.Frame
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

namespace NagellFive

open NumberField Polynomial IsCyclotomicExtension

private theorem direct_repr {R : Type} [CommRing R] {n : ℕ} (h : n=4) (r : R)
    (u : R) (v : Fin n → ℤ) (e : ∑ i : Fin n, (v i:R)*r^i.val=u) :
    ∃ a b c d : ℤ, u=(a:R)+(b:R)*r+(c:R)*r^2+(d:R)*r^3 := by
  subst n
  refine ⟨v 0,v 1,v 2,v 3,?_⟩
  rw [←e]
  simp [Fin.sum_univ_succ]
  ring

private theorem vanish {R : Type} [CommRing R] (y : R) (p : 1+y+y^2+y^3+y^4=0) :
    aeval y (cyclotomic 5 ℤ) = 0 := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [Polynomial.cyclotomic_prime]
  simpa only [map_add, map_one, map_sum, map_pow, aeval_X, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one] using p

private def fromBasis {R : Type} [CommRing R] [IsDomain R] [CharZero R] (B : PowerBasis ℤ R)
    (dim : B.dim=4) (h : IsPrimitiveRoot B.gen 5) : Fifth R where
  z := B.gen
  phi := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      using h.geom_sum_eq_zero (by decide)
  repr u := by
    apply direct_repr dim _ u (B.basis.repr u)
    simpa only [PowerBasis.basis_eq_pow, zsmul_eq_mul] using B.basis.sum_repr u
  lift {S} _ y p := by
    have q : cyclotomic 5 ℤ = minpoly ℤ B.gen := by
      apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic B.isIntegral_gen)
        (cyclotomic.monic _ _)
      · apply minpoly.isIntegrallyClosed_dvd B.isIntegral_gen
        apply vanish
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          using h.geom_sum_eq_zero (by decide)
      · rw [Polynomial.natDegree_cyclotomic, B.natDegree_minpoly, dim, Nat.totient_prime Nat.prime_five]
    have ey : aeval y (minpoly ℤ B.gen) = 0 := by rw [←q]; exact vanish _ p
    exact ⟨(B.lift y ey).toRingHom,B.lift_gen _ ey⟩

theorem realize (goal : Prop)
    (step : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsPrincipalIdealRing R],
      Fifth R → goal) : goal := by
  letI : NeZero (5:ℚ) := ⟨by norm_num⟩
  letI : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  letI := IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ)
  let h := zeta_spec 5 ℚ (CyclotomicField 5 ℚ)
  apply step (𝓞 (CyclotomicField 5 ℚ))
  refine fromBasis h.integralPowerBasis ?_ ?_
  · rw [h.integralPowerBasis_dim,Nat.totient_prime Nat.prime_five]
  · rw [h.integralPowerBasis_gen]
    exact h.toInteger_isPrimitiveRoot

end NagellFive
end

