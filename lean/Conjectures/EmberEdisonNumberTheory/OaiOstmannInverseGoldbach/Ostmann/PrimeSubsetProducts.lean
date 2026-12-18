import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseProductCharacter
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/SquarefreeEulerBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem squarefree_weighted_reciprocal_le_product (S P : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hP : ∀ s ∈ S, s.primeFactors ⊆ P)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤
      ∏ p ∈ P, (1 + u / (p : ℝ)) := by
  classical
  have hinj : Set.InjOn Nat.primeFactors (↑S : Set ℕ) := by
    intro a ha b hb he
    calc
      a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hS a ha)).symm
      _ = ∏ p ∈ b.primeFactors, p := by rw [he]
      _ = b := Nat.prod_primeFactors_of_squarefree (hS b hb)
  have hterm (s : ℕ) (hs : s ∈ S) :
      u ^ s.primeFactors.card / (s : ℝ) = ∏ p ∈ s.primeFactors, u / (p : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (hS s hs)]
  calc
    _ = ∑ s ∈ S, ∏ p ∈ s.primeFactors, u / (p : ℝ) :=
      Finset.sum_congr rfl hterm
    _ = ∑ Q ∈ S.image Nat.primeFactors, ∏ p ∈ Q, u / (p : ℝ) :=
      (Finset.sum_image (f := fun Q : Finset ℕ => ∏ p ∈ Q, u / (p : ℝ)) hinj).symm
    _ ≤ ∑ Q ∈ P.powerset, ∏ p ∈ Q, u / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro Q hQ
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
        exact Finset.mem_powerset.mpr (hP s hs)
      · intro Q hQ hnot
        exact Finset.prod_nonneg (fun p hp => div_nonneg hu (Nat.cast_nonneg _))
    _ = _ := (Finset.prod_one_add P).symm

theorem squarefree_weighted_reciprocal_le_exp (S P : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hP : ∀ s ∈ S, s.primeFactors ⊆ P)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ s ∈ S, u ^ s.primeFactors.card / (s : ℝ)) ≤
      Real.exp (u * ∑ p ∈ P, (p : ℝ)⁻¹) := by
  apply (squarefree_weighted_reciprocal_le_product S P hS hP u hu).trans
  calc
    _ ≤ ∏ p ∈ P, Real.exp (u / (p : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        positivity
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (u / (p : ℝ))
    _ = Real.exp (∑ p ∈ P, u / (p : ℝ)) := (Real.exp_sum P _).symm
    _ = _ := by simp only [div_eq_mul_inv, Finset.mul_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/TernaryProductPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical
open Polynomial

noncomputable def ternaryProduct {A : Type*} (S : Finset A) (y : A → ℝ) : ℝ[X] :=
  ∏ i ∈ S, (1 + C (y i) * X)

theorem ternaryProduct_coeff {A : Type*} [DecidableEq A]
    (S : Finset A) (y : A → ℝ) (k : ℕ) :
    (ternaryProduct S y).coeff k = ∑ T ∈ S.powersetCard k, ∏ i ∈ T, y i := by
  have hexp : ternaryProduct S y =
      ∑ T ∈ S.powerset, C (∏ i ∈ T, y i) * X ^ T.card := by
    unfold ternaryProduct
    simp_rw [add_comm (1 : ℝ[X])]
    rw [Finset.prod_add_one]
    apply Finset.sum_congr rfl
    intro T _
    simp only [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
  rw [hexp, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  simp only [eq_comm]

theorem distinct_tuple_product_coeff {A : Type*} [Fintype A] [DecidableEq A]
    (y : A → ℝ) (k : ℕ) :
    (∑ e : Fin k ↪ A, ∏ i, y (e i)) =
      (k.factorial : ℝ) * (ternaryProduct Finset.univ y).coeff k := by
  rw [ternaryProduct_coeff, distinct_tuple_sum]

theorem ternaryProduct_differential {A : Type*} [DecidableEq A]
    (S : Finset A) (y : A → ℝ) (hy : ∀ i ∈ S, (y i) ^ 3 = y i) :
    (1 - X ^ 2) * derivative (ternaryProduct S y) =
      (C (∑ i ∈ S, y i) - C (∑ i ∈ S, (y i) ^ 2) * X) * ternaryProduct S y := by
  have hterm (i : A) (hi : i ∈ S) :
      (1 - X ^ 2) * C (y i) =
        (C (y i) - C ((y i) ^ 2) * X) * (1 + C (y i) * X) := by
    have hc : C (y i) ^ 3 = (C (y i) : ℝ[X]) := by rw [← map_pow, hy i hi]
    simp only [map_pow]
    linear_combination X ^ 2 * hc
  unfold ternaryProduct
  rw [derivative_prod_finset, Finset.mul_sum]
  calc
    _ = ∑ i ∈ S, (C (y i) - C ((y i) ^ 2) * X) *
        ∏ j ∈ S, (1 + C (y j) * X) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [derivative_add, derivative_one, derivative_mul, derivative_C,
        zero_mul, derivative_X, mul_one, zero_add]
      rw [show (1 - X ^ 2) * ((∏ j ∈ S.erase i, (1 + C (y j) * X)) * C (y i)) =
          ((1 - X ^ 2) * C (y i)) * ∏ j ∈ S.erase i, (1 + C (y j) * X) by ring,
        hterm i hi, mul_assoc, Finset.mul_prod_erase S (fun j => (1 + C (y j) * X : ℝ[X])) hi]
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, ← map_sum]

theorem ternaryProduct_coeff_recurrence {A : Type*} [DecidableEq A]
    (S : Finset A) (y : A → ℝ) (hy : ∀ i ∈ S, (y i) ^ 3 = y i) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * (ternaryProduct S y).coeff (n + 2) =
      (∑ i ∈ S, y i) * (ternaryProduct S y).coeff (n + 1) -
      ((∑ i ∈ S, (y i) ^ 2) - n) * (ternaryProduct S y).coeff n := by
  have h := congrArg (fun p : ℝ[X] => p.coeff (n + 1))
    (ternaryProduct_differential S y hy)
  simp only [sub_mul, one_mul, coeff_sub, coeff_derivative, coeff_C_mul] at h
  have hx : (X ^ 2 * derivative (ternaryProduct S y)).coeff (n + 1) =
      n * (ternaryProduct S y).coeff n := by
    cases n with
    | zero => simp [coeff_X_pow_mul']
    | succ n =>
      rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul]
      simp only [coeff_derivative]
      push_cast
      ring
  have hx' : (C (∑ i ∈ S, (y i) ^ 2) * X * ternaryProduct S y).coeff (n + 1) =
      (∑ i ∈ S, (y i) ^ 2) * (ternaryProduct S y).coeff n := by
    rw [mul_assoc, coeff_C_mul, coeff_X_mul]
  rw [hx, hx'] at h
  push_cast at h ⊢
  nlinarith only [h]

noncomputable def ternaryDistinct {A : Type*} (S : Finset A) (y : A → ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (ternaryProduct S y).coeff k

@[simp] theorem ternaryDistinct_zero {A : Type*} (S : Finset A) (y : A → ℝ) :
    ternaryDistinct S y 0 = 1 := by
  simp [ternaryDistinct, ternaryProduct, coeff_zero_prod]

@[simp] theorem ternaryDistinct_one {A : Type*} [DecidableEq A]
    (S : Finset A) (y : A → ℝ) :
    ternaryDistinct S y 1 = ∑ i ∈ S, y i := by
  rw [ternaryDistinct, ternaryProduct_coeff]
  simp [Finset.powersetCard_one]

theorem ternaryDistinct_recurrence {A : Type*} [DecidableEq A]
    (S : Finset A) (y : A → ℝ) (hy : ∀ i ∈ S, (y i) ^ 3 = y i) (n : ℕ) :
    ternaryDistinct S y (n + 2) =
      (∑ i ∈ S, y i) * ternaryDistinct S y (n + 1) -
      (n + 1) * ((∑ i ∈ S, (y i) ^ 2) - n) * ternaryDistinct S y n := by
  have h := ternaryProduct_coeff_recurrence S y hy n
  push_cast at h
  unfold ternaryDistinct
  rw [show (n + 2).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ (n + 1)]
  push_cast
  rw [mul_assoc, mul_left_comm ((n : ℝ) + 2), h, Nat.factorial_succ]
  push_cast
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Supply/PrimeSubsetProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def primeSubsetProducts (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image fun Q => ∏ p ∈ Q, p

theorem primeSubset_product_injective (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun Q : Finset ℕ => ∏ p ∈ Q, p) {Q | Q ⊆ P} := by
  intro Q hQ R hR heq
  have h := congrArg Nat.primeFactors heq
  rwa [Nat.primeFactors_prod (fun p hp => hP p (hQ hp)),
    Nat.primeFactors_prod (fun p hp => hP p (hR hp))] at h

theorem primeSubsetProducts_card (P : Finset ℕ) (k : ℕ)
    (hP : ∀ p ∈ P, p.Prime) : (primeSubsetProducts P k).card = P.card.choose k := by
  rw [primeSubsetProducts, Finset.card_image_iff.mpr]
  · exact Finset.card_powersetCard k P
  · intro Q hQ R hR h
    exact primeSubset_product_injective P hP
      (Finset.mem_powersetCard.mp hQ).1 (Finset.mem_powersetCard.mp hR).1 h

theorem primeSubset_product_squarefree (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) : Squarefree (∏ p ∈ Q, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ p hp) (hQ q hq)).mpr hpq)
  · intro p hp
    exact (hQ p hp).squarefree

theorem primeSubsetProducts_mem_range (P : Finset ℕ) (k Z : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p)
    (hZ : ∀ p ∈ P, p ≤ Z) : primeSubsetProducts P k ⊆ oddSquarefreeRange (Z ^ k) := by
  intro s hs
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hQP, hcard⟩ := Finset.mem_powersetCard.mp hQ
  have hprime : ∀ p ∈ Q, p.Prime := fun p hp => hP p (hQP hp)
  have hsf := primeSubset_product_squarefree Q hprime
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsf.ne_zero, ?_⟩, ?_, hsf⟩
  · simpa only [hcard] using Finset.prod_le_pow_card Q (fun p => p) Z (fun p hp => hZ p (hQP hp))
  · have ho : ∀ p ∈ Q, Odd p := fun p hp => hodd p (hQP hp)
    clear hprime hsf hcard hQP hQ hs
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert p Q hp ih =>
      rw [Finset.prod_insert hp]
      exact (ho p (Finset.mem_insert_self _ _)).mul
        (ih (fun q hq => ho q (Finset.mem_insert_of_mem hq)))

end Ostmann

end OAI

end
