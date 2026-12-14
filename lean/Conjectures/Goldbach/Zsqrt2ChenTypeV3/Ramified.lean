import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Base

/-! Ramification of two in the integral basis consisting of one and
one plus the square root of two. -/

namespace RootTwoDot

open HinzBridge

private noncomputable instance : IsDomain R2Int :=
  QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square

private noncomputable instance : IsPrincipalIdealRing R2Int := golden_principal_ideals

private noncomputable instance : Infinite R2Int := Module.Free.infinite ℤ R2Int

def P₂ : Ideal R2Int := Ideal.span ({⟨-1,1⟩} : Set R2Int)

theorem sqrt_two_sq : (⟨-1,1⟩ : R2Int) ^ 2 = 2 := by
  rw [sq, show (2 : R2Int) = 1 + 1 by norm_num]
  ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem P₂_sq : P₂ ^ 2 = Ideal.span ({2} : Set R2Int) := by
  rw [sq, P₂, Ideal.span_singleton_mul_span_singleton, ← sq, sqrt_two_sq]

theorem absNorm_P₂ : Ideal.absNorm P₂ = 2 := by
  rw [P₂, Ideal.absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply,
    QuadraticAlgebra.norm_def]
  norm_num

theorem prime_P₂ : Prime P₂ := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  apply Ideal.irreducible_of_irreducible_absNorm
  rw [absNorm_P₂]
  exact (Nat.irreducible_iff_nat_prime _).mpr Nat.prime_two

theorem card_P₂ : Nat.card (R2Int ⧸ P₂) = 2 := by
  rw [← Ideal.absNorm_eq_natCard, absNorm_P₂]

theorem card_eq_two_iff {p : Ideal R2Int} : Nat.card (R2Int ⧸ p) = 2 ↔ p = P₂ := by
  rw [← Ideal.absNorm_eq_natCard]
  refine ⟨fun h => ?_, fun h => h.symm ▸ absNorm_P₂⟩
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm (by
      rw [h]
      exact (Nat.irreducible_iff_nat_prime _).mpr Nat.prime_two))
  have hd : p ∣ P₂ ^ 2 := by
    rw [P₂_sq, Ideal.dvd_iff_le]
    simpa only [h, Nat.cast_ofNat] using Ideal.span_singleton_absNorm_le p
  exact associated_iff_eq.mp (hp.irreducible.associated_of_dvd prime_P₂.irreducible
    (hp.dvd_of_dvd_pow hd))

/-- A single exceptional index costs at most a single factor in a product. -/
theorem prod_le_prod_one_exception {α : Type*} (S : Finset α) (f g : α → ℝ)
    {C : ℝ} (hC : 1 ≤ C) (hf : ∀ i ∈ S, 0 ≤ f i) (P : α → Prop)
    (huniq : ∀ i ∈ S, ∀ j ∈ S, P i → P j → i = j)
    (h : ∀ i ∈ S, ¬ P i → f i ≤ g i) (he : ∀ i ∈ S, P i → f i ≤ C * g i) :
    (∏ i ∈ S, f i) ≤ C * ∏ i ∈ S, g i := by
  classical
  by_cases hex : ∃ i ∈ S, P i
  · obtain ⟨j, hj, hP⟩ := hex
    rw [← Finset.mul_prod_erase S f hj, ← Finset.mul_prod_erase S g hj, ← mul_assoc]
    have hsub : ∀ i ∈ S.erase j, i ∈ S := fun _ hi => (Finset.mem_erase.mp hi).2
    exact mul_le_mul (he j hj hP)
      (Finset.prod_le_prod₀ (fun i hi => hf i (hsub i hi)) (fun i hi =>
        h i (hsub i hi) (fun hPi => (Finset.mem_erase.mp hi).1 (huniq i (hsub i hi) j hj hPi hP))))
      (Finset.prod_nonneg (fun i hi => hf i (hsub i hi))) ((hf j hj).trans (he j hj hP))
  · have hall : ∀ i ∈ S, f i ≤ g i := fun i hi => h i hi (fun hPi => hex ⟨i, hi, hPi⟩)
    exact (Finset.prod_le_prod₀ hf hall).trans
      (le_mul_of_one_le_left (Finset.prod_nonneg (fun i hi => (hf i hi).trans (hall i hi))) hC)

end RootTwoDot
