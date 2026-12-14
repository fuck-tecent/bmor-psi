import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.Algebra_Squarefree
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_Multiquadratic_Prime_Discriminant_Basic
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_Multiquadratic_Prime_Discriminant_Even
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.LinearCombination
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.Algebra_Prime_Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Multiquadratic/Prime/Discriminants.lean
-/

section

namespace TauCeti.Multiquadratic


 
def IsPrimeDiscriminant (D : ℤ) : Prop :=
  IsEvenPrimeDiscriminant D ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ D = oddPrimeDiscriminant p

 
theorem isPrimeDiscriminant_iff {D : ℤ} :
    IsPrimeDiscriminant D ↔
      IsEvenPrimeDiscriminant D ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ D = oddPrimeDiscriminant p :=
  Iff.rfl

 
theorem IsEvenPrimeDiscriminant.isPrimeDiscriminant {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    IsPrimeDiscriminant D :=
  Or.inl hD

 
@[simp] theorem isPrimeDiscriminant_neg_four :
    IsPrimeDiscriminant (-4) :=
  isEvenPrimeDiscriminant_neg_four.isPrimeDiscriminant

 
@[simp] theorem isPrimeDiscriminant_eight :
    IsPrimeDiscriminant 8 :=
  isEvenPrimeDiscriminant_eight.isPrimeDiscriminant

 
@[simp] theorem isPrimeDiscriminant_neg_eight :
    IsPrimeDiscriminant (-8) :=
  isEvenPrimeDiscriminant_neg_eight.isPrimeDiscriminant

 
theorem isPrimeDiscriminant_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    IsPrimeDiscriminant (oddPrimeDiscriminant p) :=
  Or.inr ⟨p, hp, hodd, rfl⟩

 
theorem IsPrimeDiscriminant.one_lt_natAbs {D : ℤ} (hD : IsPrimeDiscriminant D) :
    1 < D.natAbs := by
  rcases isPrimeDiscriminant_iff.mp hD with hD | ⟨p, hp, _, rfl⟩
  · rcases hD with rfl | rfl | rfl <;> norm_num
  · rw [oddPrimeDiscriminant_natAbs]
    exact hp.one_lt

 
theorem not_isEvenPrimeDiscriminant_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    ¬ IsEvenPrimeDiscriminant (oddPrimeDiscriminant p) := by
  intro hD
  have hp_ne_four : p ≠ 4 := by
    intro hp4
    have hodd4 : Odd 4 := hp4 ▸ hodd
    rcases hodd4 with ⟨k, hk⟩
    omega
  have hp_ne_eight : p ≠ 8 := by
    intro hp8
    have hodd8 : Odd 8 := hp8 ▸ hodd
    rcases hodd8 with ⟨k, hk⟩
    omega
  rcases hD with hD | hD | hD
  · have hnat : p = 4 := by
      simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs hD
    exact hp_ne_four hnat
  · have hnat : p = 8 := by
      simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs hD
    exact hp_ne_eight hnat
  · have hnat : p = 8 := by
      simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs hD
    exact hp_ne_eight hnat


 
def primeDiscriminantRadicand (D : ℤ) : ℤ :=
  if D = -4 ∨ D = 8 ∨ D = -8 then evenPrimeDiscriminantRadicand D else D

 
theorem primeDiscriminantRadicand_def (D : ℤ) :
    primeDiscriminantRadicand D =
      if D = -4 ∨ D = 8 ∨ D = -8 then evenPrimeDiscriminantRadicand D else D :=
  rfl

 
theorem primeDiscriminantRadicand_neg_four :
    primeDiscriminantRadicand (-4) = -1 := by
  simp [primeDiscriminantRadicand]

 
theorem primeDiscriminantRadicand_eight :
    primeDiscriminantRadicand 8 = 2 := by
  simp [primeDiscriminantRadicand]

 
theorem primeDiscriminantRadicand_neg_eight :
    primeDiscriminantRadicand (-8) = -2 := by
  simp [primeDiscriminantRadicand]

 
@[simp]
theorem primeDiscriminantRadicand_of_isEvenPrimeDiscriminant {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) :
    primeDiscriminantRadicand D = evenPrimeDiscriminantRadicand D := by
  rcases hD with rfl | rfl | rfl <;> simp [primeDiscriminantRadicand]

 
@[simp]
theorem primeDiscriminantRadicand_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    primeDiscriminantRadicand (oddPrimeDiscriminant p) = oddPrimeDiscriminant p := by
  have hnot : ¬ (oddPrimeDiscriminant p = -4 ∨
      oddPrimeDiscriminant p = 8 ∨ oddPrimeDiscriminant p = -8) := by
    simpa [IsEvenPrimeDiscriminant] using not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd
  simp [primeDiscriminantRadicand, hnot]



 
theorem primeDiscriminant_eq_radicand_or_eq_four_mul_radicand (D : ℤ) :
    D = primeDiscriminantRadicand D ∨ D = 4 * primeDiscriminantRadicand D := by
  by_cases hD : IsEvenPrimeDiscriminant D
  · exact Or.inr <| by
      rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hD]
      exact evenPrimeDiscriminant_eq_four_mul_radicand hD
  · have h : ¬ (D = -4 ∨ D = 8 ∨ D = -8) := hD
    exact Or.inl (by simp [primeDiscriminantRadicand, h])



 
theorem primeDiscriminant_eq_sq_mul_radicand (D : ℤ) :
    ∃ c : ℤ, c ≠ 0 ∧ D = c ^ 2 * primeDiscriminantRadicand D := by
  rcases primeDiscriminant_eq_radicand_or_eq_four_mul_radicand D with h | h
  · exact ⟨1, one_ne_zero, by linear_combination h⟩
  · exact ⟨2, two_ne_zero, by linear_combination h⟩

 
@[simp] theorem primeDiscriminantRadicand_neg_iff (D : ℤ) :
    primeDiscriminantRadicand D < 0 ↔ D < 0 := by
  by_cases hD : IsEvenPrimeDiscriminant D
  · rcases hD with rfl | rfl | rfl <;> simp
  · have h : ¬ (D = -4 ∨ D = 8 ∨ D = -8) := hD
    simp [primeDiscriminantRadicand, h]

variable {q : ℕ} [Fact q.Prime]




 
theorem dvd_primeDiscriminant_iff_dvd_radicand (D : ℤ) (hq : q ≠ 2) :
    (q : ℤ) ∣ D ↔ (q : ℤ) ∣ primeDiscriminantRadicand D := by
  have hq2 : ¬ (q : ℤ) ∣ (2 : ℤ) := by
    intro hdiv
    have hdiv_nat : q ∣ 2 := by exact_mod_cast hdiv
    exact hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdiv_nat)
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rcases eq_or_ne D (-4) with rfl | hneg4
  · simpa [pow_two] using hqZ.dvd_mul_pow_iff (a := (-1 : ℤ)) (n := 2) hq2
  rcases eq_or_ne D 8 with rfl | h8
  · simpa [pow_two] using hqZ.dvd_mul_pow_iff (a := (2 : ℤ)) (n := 2) hq2
  rcases eq_or_ne D (-8) with rfl | hneg8
  · simpa [pow_two] using hqZ.dvd_mul_pow_iff (a := (-2 : ℤ)) (n := 2) hq2
  · simp [primeDiscriminantRadicand, hneg4, h8, hneg8]


 
theorem forall_not_dvd_primeDiscriminant_iff_radicand {ι : Type*} (D : ι → ℤ) (hq : q ≠ 2) :
    (∀ i, ¬ (q : ℤ) ∣ D i) ↔
      ∀ i, ¬ (q : ℤ) ∣ primeDiscriminantRadicand (D i) := by
  refine forall_congr' fun i => ?_
  exact not_congr (dvd_primeDiscriminant_iff_dvd_radicand (q := q) (D i) hq)

 
theorem primeDiscriminantRadicand_ne_zero {D : ℤ} (hD : IsPrimeDiscriminant D) :
    primeDiscriminantRadicand D ≠ 0 := by
  rcases hD with hD | ⟨p, hp, hodd, rfl⟩
  · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hD]
    exact evenPrimeDiscriminantRadicand_ne_zero hD
  · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd]
    exact (oddPrimeDiscriminant_ne_zero).2 hp.ne_zero

 
theorem squarefree_primeDiscriminantRadicand {D : ℤ} (hD : IsPrimeDiscriminant D) :
    Squarefree (primeDiscriminantRadicand D) := by
  rcases hD with hD | ⟨p, hp, hodd, rfl⟩
  · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hD]
    exact squarefree_evenPrimeDiscriminantRadicand hD
  · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd]
    exact squarefree_oddPrimeDiscriminant_iff.mpr hp.squarefree

 
theorem not_isSquare_primeDiscriminantRadicand_rat {D : ℤ} (hD : IsPrimeDiscriminant D) :
    ¬ IsSquare ((primeDiscriminantRadicand D : ℤ) : ℚ) := by
  rcases hD with hD | ⟨p, hp, hodd, rfl⟩
  · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hD]
    exact not_isSquare_evenPrimeDiscriminantRadicand_rat hD
  · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd]
    rw [Rat.isSquare_intCast_iff]
    exact (squarefree_oddPrimeDiscriminant_iff.mpr hp.squarefree).not_isSquare
      (by
        rw [Int.isUnit_iff_natAbs_eq]
        simpa [oddPrimeDiscriminant_natAbs] using hp.ne_one)

 
theorem primeDiscriminantRadicand_mod_four_eq_one_of_odd {p : ℕ} (hodd : Odd p) :
    primeDiscriminantRadicand (oddPrimeDiscriminant p) % 4 = 1 := by
  rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd]
  exact oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd

 
theorem primeDiscriminantRadicand_mod_four_eq_three_or_two_of_even {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) :
    primeDiscriminantRadicand D % 4 = 3 ∨ primeDiscriminantRadicand D % 4 = 2 := by
  rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hD]
  exact evenPrimeDiscriminantRadicand_mod_four_eq_three_or_two hD


 
theorem isEvenPrimeDiscriminant_or_primeDiscriminantRadicand_mod_four_eq_one {D : ℤ}
    (hD : IsPrimeDiscriminant D) :
    IsEvenPrimeDiscriminant D ∨ primeDiscriminantRadicand D % 4 = 1 := by
  rcases isPrimeDiscriminant_iff.mp hD with hD | ⟨p, _, hodd, rfl⟩
  · exact Or.inl hD
  · exact Or.inr (primeDiscriminantRadicand_mod_four_eq_one_of_odd hodd)



 
theorem primeDiscriminantRadicand_natAbs_eq_one_iff {D : ℤ} (hD : IsPrimeDiscriminant D) :
    (primeDiscriminantRadicand D).natAbs = 1 ↔ D = -4 := by
  constructor
  · intro h
    rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, hp, hodd, rfl⟩
    · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hev] at h
      rcases hev with rfl | rfl | rfl
      · rfl
      · norm_num at h
      · norm_num at h
    · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd,
        oddPrimeDiscriminant_natAbs] at h
      exact False.elim (hp.ne_one h)
  · intro h
    rw [h, primeDiscriminantRadicand_neg_four]
    norm_num


 
theorem primeDiscriminantRadicand_eq_neg_one_iff {D : ℤ} (hD : IsPrimeDiscriminant D) :
    primeDiscriminantRadicand D = -1 ↔ D = -4 := by
  constructor
  · intro h
    exact (primeDiscriminantRadicand_natAbs_eq_one_iff hD).mp (by rw [h]; norm_num)
  · intro h
    rw [h, primeDiscriminantRadicand_neg_four]

 
theorem primeDiscriminantRadicand_eq_two_iff {D : ℤ} (hD : IsPrimeDiscriminant D) :
    primeDiscriminantRadicand D = 2 ↔ D = 8 := by
  constructor
  · intro h
    rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, _, hodd, rfl⟩
    · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hev] at h
      exact (evenPrimeDiscriminantRadicand_eq_two_iff hev).mp h
    · have hp2 : p = 2 := by
        simpa [primeDiscriminantRadicand_oddPrimeDiscriminant hodd,
          oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs h
      rcases hodd with ⟨k, hk⟩
      omega
  · intro h
    rw [h, primeDiscriminantRadicand_eight]


 
theorem primeDiscriminantRadicand_eq_neg_two_iff {D : ℤ} (hD : IsPrimeDiscriminant D) :
    primeDiscriminantRadicand D = -2 ↔ D = -8 := by
  constructor
  · intro h
    rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, _, hodd, rfl⟩
    · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hev] at h
      exact (evenPrimeDiscriminantRadicand_eq_neg_two_iff hev).mp h
    · have hp2 : p = 2 := by
        simpa [primeDiscriminantRadicand_oddPrimeDiscriminant hodd,
          oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs h
      rcases hodd with ⟨k, hk⟩
      omega
  · intro h
    rw [h, primeDiscriminantRadicand_neg_eight]



 
theorem eq_of_primeDiscriminantRadicand_eq {D E : ℤ}
    (hD : IsPrimeDiscriminant D) (hE : IsPrimeDiscriminant E)
    (h : primeDiscriminantRadicand D = primeDiscriminantRadicand E) :
    D = E := by
  rcases isPrimeDiscriminant_iff.mp hD with hevD | ⟨p, hp, hpodd, rfl⟩
  · rcases isPrimeDiscriminant_iff.mp hE with hevE | ⟨q, hq, hqodd, rfl⟩
    · rcases hevD with rfl | rfl | rfl
      · have hE' : E = -4 :=
          (primeDiscriminantRadicand_eq_neg_one_iff (Or.inl hevE)).mp (by simpa using h.symm)
        rw [hE']
      · have hE' : E = 8 :=
          (primeDiscriminantRadicand_eq_two_iff (Or.inl hevE)).mp (by simpa using h.symm)
        rw [hE']
      · have hE' : E = -8 :=
          (primeDiscriminantRadicand_eq_neg_two_iff (Or.inl hevE)).mp (by simpa using h.symm)
        rw [hE']
    · have habs := congrArg Int.natAbs h
      rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hevD,
        primeDiscriminantRadicand_oddPrimeDiscriminant hqodd,
        oddPrimeDiscriminant_natAbs] at habs
      rcases evenPrimeDiscriminantRadicand_natAbs_eq_one_or_two hevD with h1 | h2
      · rw [h1] at habs
        exact False.elim (hq.ne_one habs.symm)
      · rw [h2] at habs
        rcases hqodd with ⟨k, hk⟩
        omega
  · rcases isPrimeDiscriminant_iff.mp hE with hevE | ⟨q, _, hqodd, rfl⟩
    · have habs := congrArg Int.natAbs h
      rw [primeDiscriminantRadicand_oddPrimeDiscriminant hpodd,
        primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hevE,
        oddPrimeDiscriminant_natAbs] at habs
      rcases evenPrimeDiscriminantRadicand_natAbs_eq_one_or_two hevE with h1 | h2
      · rw [h1] at habs
        exact False.elim (hp.ne_one habs)
      · rw [h2] at habs
        rcases hpodd with ⟨k, hk⟩
        omega
    · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hpodd,
        primeDiscriminantRadicand_oddPrimeDiscriminant hqodd] at h
      have hpq : p = q := by
        simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs h
      rw [hpq]

 
theorem injOn_primeDiscriminantRadicand :
    Set.InjOn primeDiscriminantRadicand {D : ℤ | IsPrimeDiscriminant D} := by
  intro D hD E hE h
  exact eq_of_primeDiscriminantRadicand_eq hD hE h


 
theorem injective_primeDiscriminantRadicand_comp_iff {ι : Type*} {D : ι → ℤ}
    (hD : ∀ i, IsPrimeDiscriminant (D i)) :
    Function.Injective (fun i => primeDiscriminantRadicand (D i)) ↔
      Function.Injective D := by
  simpa only [Function.comp_def] using
    (Set.InjOn.injective_iff {D : ℤ | IsPrimeDiscriminant D} injOn_primeDiscriminantRadicand
      (by rintro _ ⟨i, rfl⟩; exact hD i))






 







 
def primeDiscriminantPrime (D : ℤ) : ℕ :=
  if D = -4 ∨ D = 8 ∨ D = -8 then 2 else D.natAbs



 
theorem primeDiscriminantPrime_def (D : ℤ) :
    primeDiscriminantPrime D = if D = -4 ∨ D = 8 ∨ D = -8 then 2 else D.natAbs := by
  rw [primeDiscriminantPrime]

 
@[simp]
theorem primeDiscriminantPrime_of_isEvenPrimeDiscriminant {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) : primeDiscriminantPrime D = 2 := by
  rcases hD with rfl | rfl | rfl <;> simp [primeDiscriminantPrime]

 
@[simp]
theorem primeDiscriminantPrime_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    primeDiscriminantPrime (oddPrimeDiscriminant p) = p := by
  have hnot : ¬ (oddPrimeDiscriminant p = -4 ∨
      oddPrimeDiscriminant p = 8 ∨ oddPrimeDiscriminant p = -8) := by
    simpa [IsEvenPrimeDiscriminant] using not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd
  simp [primeDiscriminantPrime, hnot]

 
theorem prime_primeDiscriminantPrime {D : ℤ} (hD : IsPrimeDiscriminant D) :
    (primeDiscriminantPrime D).Prime := by
  rcases hD with hev | ⟨p, hp, hodd, rfl⟩
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hev]
    exact Nat.prime_two
  · rwa [primeDiscriminantPrime_oddPrimeDiscriminant hodd]


 
theorem primeDiscriminantPrime_dvd (D : ℤ) : (primeDiscriminantPrime D : ℤ) ∣ D := by
  by_cases hev : IsEvenPrimeDiscriminant D
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hev]
    simpa using two_dvd_evenPrimeDiscriminant hev
  · have : ¬ (D = -4 ∨ D = 8 ∨ D = -8) := hev
    simp [primeDiscriminantPrime, this]



 
theorem natCast_dvd_primeDiscriminant_iff {D : ℤ} (hD : IsPrimeDiscriminant D) {p : ℕ}
    (hp : p.Prime) : (p : ℤ) ∣ D ↔ p = primeDiscriminantPrime D := by
  refine ⟨fun hdvd => ?_, fun h => h ▸ primeDiscriminantPrime_dvd D⟩
  rcases hD with hev | ⟨r, hr, hodd, rfl⟩
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hev]
    have hd8 : D ∣ (8 : ℤ) := by
      rcases hev with rfl | rfl | rfl
      · exact ⟨-2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    have hdvd8 : (p : ℤ) ∣ ((2 ^ 3 : ℕ) : ℤ) := by
      simpa using hdvd.trans hd8
    exact Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (Int.natCast_dvd_natCast.mp hdvd8)
  · rw [primeDiscriminantPrime_oddPrimeDiscriminant hodd]
    rw [dvd_oddPrimeDiscriminant_iff] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp hr).mp (Int.natCast_dvd_natCast.mp hdvd)


 
theorem eq_of_primeDiscriminantPrime_eq {D E : ℤ} (hD : IsPrimeDiscriminant D)
    (hE : IsPrimeDiscriminant E)
    (heven : IsEvenPrimeDiscriminant D → IsEvenPrimeDiscriminant E → D = E)
    (h : primeDiscriminantPrime D = primeDiscriminantPrime E) : D = E := by
  rcases hD with hevD | ⟨p, _hp, hpodd, rfl⟩ <;> rcases hE with hevE | ⟨r, _hr, hrodd, rfl⟩
  · exact heven hevD hevE
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hevD,
      primeDiscriminantPrime_oddPrimeDiscriminant hrodd] at h
    rcases hrodd with ⟨k, hk⟩
    omega
  · rw [primeDiscriminantPrime_oddPrimeDiscriminant hpodd,
      primeDiscriminantPrime_of_isEvenPrimeDiscriminant hevE] at h
    rcases hpodd with ⟨k, hk⟩
    omega
  · rw [primeDiscriminantPrime_oddPrimeDiscriminant hpodd,
      primeDiscriminantPrime_oddPrimeDiscriminant hrodd] at h
    rw [h]


 
theorem injOn_primeDiscriminantPrime {s : Set ℤ} (hs : ∀ D ∈ s, IsPrimeDiscriminant D)
    (heven : ∀ D ∈ s, ∀ E ∈ s, IsEvenPrimeDiscriminant D → IsEvenPrimeDiscriminant E → D = E) :
    Set.InjOn primeDiscriminantPrime s :=
  fun D hD E hE h => eq_of_primeDiscriminantPrime_eq (hs D hD) (hs E hE) (heven D hD E hE) h

 
theorem IsPrimeDiscriminant.ne_zero {D : ℤ} (hD : IsPrimeDiscriminant D) : D ≠ 0 := by
  rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, hp, _, rfl⟩
  · rcases hev with rfl | rfl | rfl <;> norm_num
  · exact oddPrimeDiscriminant_ne_zero.mpr hp.ne_zero

 
theorem prod_ne_zero_of_forall_isPrimeDiscriminant {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P) : ∏ P ∈ s, P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hs P hP).ne_zero

 
theorem prod_natAbs_ne_zero_of_forall_isPrimeDiscriminant {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P) : ∏ P ∈ s, P.natAbs ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P hP ↦ Int.natAbs_ne_zero.mpr (hs P hP).ne_zero

 
theorem neZero_natAbs_prod_of_forall_isPrimeDiscriminant {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P) : NeZero (∏ P ∈ s, P).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr (prod_ne_zero_of_forall_isPrimeDiscriminant hs)⟩

 
theorem isCoprime_evenPrimeDiscriminant_oddPrimeDiscriminant {D : ℤ} {p : ℕ}
    (hD : IsEvenPrimeDiscriminant D) (hp : Odd p) :
    IsCoprime D (oddPrimeDiscriminant p) := by
  rw [Int.isCoprime_iff_nat_coprime, oddPrimeDiscriminant_natAbs]
  rcases hD with rfl | rfl | rfl
  · exact hp.coprime_two_left.pow_left 2
  · exact hp.coprime_two_left.pow_left 3
  · exact hp.coprime_two_left.pow_left 3


 
theorem isCoprime_primeDiscriminant_of_ne_of_not_both_even {D E : ℤ}
    (hD : IsPrimeDiscriminant D) (hE : IsPrimeDiscriminant E) (hne : D ≠ E)
    (heven : ¬ (IsEvenPrimeDiscriminant D ∧ IsEvenPrimeDiscriminant E)) : IsCoprime D E := by
  rcases isPrimeDiscriminant_iff.mp hD with hDeven | ⟨p, hp, hpodd, rfl⟩
  · rcases isPrimeDiscriminant_iff.mp hE with hEeven | ⟨q, _hq, hqodd, rfl⟩
    · exact (heven ⟨hDeven, hEeven⟩).elim
    · exact isCoprime_evenPrimeDiscriminant_oddPrimeDiscriminant hDeven hqodd
  · rcases isPrimeDiscriminant_iff.mp hE with hEeven | ⟨q, hq, _hqodd, rfl⟩
    · exact (isCoprime_evenPrimeDiscriminant_oddPrimeDiscriminant hEeven hpodd).symm
    · rw [Int.isCoprime_iff_nat_coprime, oddPrimeDiscriminant_natAbs,
        oddPrimeDiscriminant_natAbs]
      exact (Nat.coprime_primes hp hq).mpr fun hpq => hne (by rw [hpq])


 
theorem lcm_natAbs_eq_natAbs_prod_of_forall_isPrimeDiscriminant_of_not_both_even
    {s : Finset ℤ} (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ Q ∈ s,
      IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant Q → P = Q) :
    s.lcm Int.natAbs = (∏ P ∈ s, P).natAbs := by
  rw [Finset.lcm_eq_prod fun P hP Q hQ hPQ ↦ Int.isCoprime_iff_nat_coprime.mp
    (isCoprime_primeDiscriminant_of_ne_of_not_both_even (hs P hP) (hs Q hQ) hPQ
      fun h ↦ hPQ (heven P hP Q hQ h.1 h.2))]
  exact (map_prod Int.natAbsHom _ s).symm

end TauCeti.Multiquadratic
