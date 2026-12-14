import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Ring.Associated
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Squarefree.lean
-/

section

namespace TauCeti.Int

 
theorem not_four_dvd_of_squarefree {n : ℤ} (hn : Squarefree n) : ¬ (4 : ℤ) ∣ n :=
  fun h => (Int.isUnit_iff.not.mpr (by decide)) (hn 2 (by simpa using h))

 
theorem emod_four_eq_two_or_three_of_squarefree {n : ℤ} (hn : Squarefree n)
    (h : n % 4 ≠ 1) : n % 4 = 2 ∨ n % 4 = 3 := by
  have := not_four_dvd_of_squarefree hn
  omega



 
theorem not_dvd_two_mul_and_sq_dvd_sq_sub_of_squarefree {p d : ℤ} (hp : Prime p)
    (hd : Squarefree d) (hd4 : d % 4 ≠ 1) (r : ℤ) :
    ¬ (p ∣ 2 * r ∧ p ^ 2 ∣ r ^ 2 - d) := by
  rintro ⟨h2r, hsq⟩
  by_cases hpr : p ∣ r
  · 
    have hpd : p * p ∣ d := by
      have := dvd_sub (pow_dvd_pow_of_dvd hpr 2) hsq
      rwa [sub_sub_cancel, sq] at this
    exact hp.not_isUnit (hd _ hpd)
  · 
    have h2 : p ∣ 2 := (hp.dvd_or_dvd h2r).resolve_right hpr
    have hp4 : p ^ 2 = 4 := by
      have habs : p.natAbs ∣ 2 := by simpa using Int.natAbs_dvd_natAbs.mpr h2
      rcases (Nat.dvd_prime Nat.prime_two).mp habs with h | h
      · exact absurd (Int.isUnit_iff_natAbs_eq.mpr h) hp.not_isUnit
      · rw [← Int.natAbs_sq, h]
        norm_num
    have hodd : r % 2 = 1 := by
      by_contra hev
      exact hpr (h2.trans (by omega))
    rw [hp4] at hsq
    obtain ⟨k, hk⟩ := hsq
    have : r ^ 2 % 4 = 1 := by
      have hr' : r = 2 * (r / 2) + 1 := by omega
      rw [hr']
      ring_nf
      omega
    omega



 
theorem not_dvd_two_mul_sub_one_and_sq_dvd_sq_sub_sub_of_squarefree {p d : ℤ} (hp : Prime p)
    (hd : Squarefree d) (hd4 : d % 4 = 1) (r : ℤ) :
    ¬ (p ∣ 2 * r - 1 ∧ p ^ 2 ∣ r ^ 2 - r - (d - 1) / 4) := by
  rintro ⟨⟨t, ht⟩, hsq⟩
  have h4 : d = (2 * r - 1) ^ 2 - 4 * (r ^ 2 - r - (d - 1) / 4) := by
    have : 4 * ((d - 1) / 4) = d - 1 := by omega
    linear_combination -this
  have hpd : p * p ∣ d := by
    rw [h4, ht, ← sq]
    exact dvd_sub (by rw [mul_pow]; exact dvd_mul_right _ _) (dvd_mul_of_dvd_right hsq _)
  exact hp.not_isUnit (hd _ hpd)

end TauCeti.Int

 
theorem Squarefree.not_isSquare {R : Type*} [Monoid R] {a : R}
    (ha : Squarefree a) (hu : ¬ IsUnit a) : ¬ IsSquare a := by
  rintro ⟨r, rfl⟩
  exact hu ((ha r dvd_rfl).mul (ha r dvd_rfl))

 
theorem Squarefree.neg {R : Type*} [Monoid R] [HasDistribNeg R] {n : R}
    (hn : Squarefree n) : Squarefree (-n) :=
  ((Associated.refl n).neg_left).squarefree_iff.mpr hn

 
@[simp]
theorem TauCeti.squarefree_map_iff {F M N : Type*} [Monoid M] [Monoid N] [EquivLike F M N]
    [MulEquivClass F M N] (f : F) {a : M} : Squarefree (f a) ↔ Squarefree a := by
  refine ⟨fun h x hx ↦ (isUnit_map_iff f x).mp (h _ (by simpa using map_dvd f hx)),
    fun h y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := EquivLike.surjective f y
  rw [← map_mul, map_dvd_iff] at hy
  exact (h x hy).map f

 
theorem not_isSquare_intCast_of_squarefree_of_ne_one {n : ℤ}
    (hsf : Squarefree n) (hne : n ≠ 1) : ¬ IsSquare ((n : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨a, ha⟩
  have hu : IsUnit a := hsf a (ha ▸ dvd_rfl)
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp_all


 
theorem isSquare_mul_sq_iff {G₀ : Type*} [CommGroupWithZero G₀] {x y : G₀} (hy : y ≠ 0) :
    IsSquare (x * y ^ 2) ↔ IsSquare x := by
  refine ⟨fun h => ?_, fun h => h.mul (IsSquare.sq y)⟩
  have h' := h.mul (IsSquare.sq y⁻¹)
  rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ hy, one_pow, mul_one] at h'




 
theorem Int.exists_squarefree_mul_sq {n : ℤ} (hn : n ≠ 0) :
    ∃ a b : ℤ, Squarefree a ∧ b ≠ 0 ∧ n = a * b ^ 2 := by
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree n
  refine ⟨a, b, ha, ?_, ?_⟩
  · intro hb
    apply hn
    simpa [hb] using hab.symm
  · calc
      n = b ^ 2 * a := hab.symm
      _ = a * b ^ 2 := mul_comm _ _



 
theorem Rat.exists_squarefree_int_mul_sq {q : ℚ} (hq : q ≠ 0) :
    ∃ (a : ℤ) (c : ℚ), Squarefree a ∧ c ≠ 0 ∧ q = a * c ^ 2 := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  obtain ⟨a, b, ha, hb, hab⟩ :=
    Int.exists_squarefree_mul_sq (n := q.num * (q.den : ℤ))
      (mul_ne_zero (Rat.num_ne_zero.mpr hq) (by exact_mod_cast q.den_ne_zero))
  refine ⟨a, (b : ℚ) / (q.den : ℚ), ha, div_ne_zero (by exact_mod_cast hb) hden, ?_⟩
  have habQ : (q.num : ℚ) * (q.den : ℚ) = (a : ℚ) * (b : ℚ) ^ 2 := by exact_mod_cast hab
  have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden).mp (Rat.num_div_den q)
  rw [hnum] at habQ
  field_simp
  linear_combination habQ

namespace TauCeti.Int


 
theorem emod_eight_eq_of_eq_mul_sq_of_not_four_dvd {n s b : ℤ} (h : n = s * b ^ 2)
    (hn : ¬ (4 : ℤ) ∣ n) : n % 8 = s % 8 := by
  have hb : ¬ (2 : ℤ) ∣ b := by
    rintro ⟨k, rfl⟩
    apply hn
    refine ⟨s * k ^ 2, ?_⟩
    rw [h]
    ring
  have hsq : b ^ 2 % 8 = 1 := by
    have hodd : Odd b := Int.not_even_iff_odd.mp (fun h => hb h.two_dvd)
    have := Int.dvd_iff_emod_eq_zero.mp (Int.eight_dvd_sq_sub_one_of_odd hodd)
    omega
  rw [h, Int.mul_emod, hsq, mul_one, Int.emod_emod]


 
theorem emod_eight_eq_five_iff_exists_eq_mod_eight_eq_five_mul_sq {n : ℤ} (hn : Squarefree n) :
    n % 8 = 5 ↔ ∃ (c : ℤ) (q : ℚ), c % 8 = 5 ∧ q ≠ 0 ∧ (n : ℚ) = c * q ^ 2 := by
  refine ⟨fun h => ⟨n, 1, h, one_ne_zero, by simp⟩, ?_⟩
  rintro ⟨c, q, hc, -, h⟩
  have hsq : IsSquare (n * c) := Rat.isSquare_intCast_iff.mp (by
    refine ⟨(c : ℚ) * q, ?_⟩
    push_cast
    rw [h]
    ring)
  obtain ⟨z, hz⟩ := hsq
  obtain ⟨e, he⟩ : n ∣ z := (hn.dvd_pow_iff_dvd two_ne_zero).mp ⟨c, by
    simpa [sq] using hz.symm⟩
  have hce : c = n * e ^ 2 := by
    rw [he] at hz
    apply mul_left_cancel₀ hn.ne_zero
    linear_combination hz
  have hmod : c % 8 = (n % 8 * ((e % 8) ^ 2 % 8)) % 8 := by
    simp only [sq]
    rw [hce, sq, Int.mul_emod, Int.mul_emod e e]
  have hemod := Int.emod_nonneg e (by decide : (8 : ℤ) ≠ 0)
  have helt := Int.emod_lt_of_pos e (by decide : (0 : ℤ) < 8)
  interval_cases e % 8 <;> norm_num at hmod <;> omega



 
theorem exists_eq_mod_eight_eq_five_mul_sq_iff_exists_squarefree_mod_eight_eq_five_mul_sq
    {n : ℤ} :
    (∃ (c : ℤ) (q : ℚ), c % 8 = 5 ∧ q ≠ 0 ∧ (n : ℚ) = c * q ^ 2) ↔
      ∃ s b : ℤ, Squarefree s ∧ b ≠ 0 ∧ n = s * b ^ 2 ∧ s % 8 = 5 := by
  constructor
  · rintro ⟨c, q, hc, hq, h⟩
    have hn : n ≠ 0 := by
      intro hn
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      exact mul_ne_zero hc0 (pow_ne_zero 2 hq) (h.symm.trans (by simp [hn]))
    obtain ⟨s, b, hs, hb, hn⟩ := Int.exists_squarefree_mul_sq hn
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    refine ⟨s, b, hs, hb, hn, (emod_eight_eq_five_iff_exists_eq_mod_eight_eq_five_mul_sq hs).mpr
      ⟨c, q / b, hc, div_ne_zero hq hbQ, ?_⟩⟩
    have hnQ : (n : ℚ) = s * (b : ℚ) ^ 2 := by exact_mod_cast hn
    field_simp
    linear_combination h - hnQ
  · rintro ⟨s, b, -, hb, hn, hs⟩
    exact ⟨s, b, hs, by exact_mod_cast hb, by exact_mod_cast hn⟩

end TauCeti.Int

namespace Nat














 
theorem four_dvd_or_exists_odd_prime_and_dvd_of_squarefree {R : Type*} [Ring R] {n : ℕ}
    (hn : 2 < n) (hsf : ∀ p : ℕ, p.Prime → p ∣ n → Squarefree ((p : ℤ) : R)) :
    (4 ∣ n ∧ Squarefree (2 : R)) ∨
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ Squarefree ((p : ℤ) : R) := by
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn with h4 | ⟨p, hp, hpn, hodd⟩
  · exact Or.inl ⟨h4, by simpa using hsf 2 Nat.prime_two (dvd_trans ⟨2, rfl⟩ h4)⟩
  · have hp_ne_two : p ≠ 2 := by rintro rfl; rw [Nat.odd_iff] at hodd; omega
    exact Or.inr ⟨p, hp, hp_ne_two, hpn, hsf p hp hpn⟩

end Nat
