import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_FundamentalDiscriminant
import Conjectures.EmberEdisonNumberTheory.TauCetiQuadraticFieldDiscriminant.NumberTheory_Multiquadratic_Prime_Discriminants

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/NumberTheory/Multiquadratic/FundamentalDiscriminant/Basic.lean
-/

section

namespace TauCeti.Multiquadratic


 
theorem IsPrimeDiscriminant.isFundamentalDiscr {D : ℤ} (hD : IsPrimeDiscriminant D) :
    Int.IsFundamentalDiscr D := by
  rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, hp, hodd, rfl⟩
  · rw [evenPrimeDiscriminant_eq_four_mul_radicand hev]
    exact Int.isFundamentalDiscr_four_mul.mpr ⟨squarefree_evenPrimeDiscriminantRadicand hev,
      (evenPrimeDiscriminantRadicand_mod_four_eq_three_or_two hev).symm⟩
  · exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl
      ⟨oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd,
        squarefree_oddPrimeDiscriminant_iff.mpr hp.squarefree⟩)

 
private theorem IsPrimeDiscriminant.not_isUnit {D : ℤ} (hD : IsPrimeDiscriminant D) :
    ¬ IsUnit D := by
  rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, hp, -, rfl⟩
  · rcases hev with rfl | rfl | rfl <;> simp [Int.isUnit_iff]
  · exact (prime_oddPrimeDiscriminant_iff.mpr hp).not_isUnit


 
private theorem eq_oddPrimeDiscriminant_natAbs {D : ℤ} (hD : IsPrimeDiscriminant D)
    (hev : ¬ IsEvenPrimeDiscriminant D) :
    (D.natAbs).Prime ∧ Odd D.natAbs ∧ D = oddPrimeDiscriminant D.natAbs := by
  rcases isPrimeDiscriminant_iff.mp hD with h | ⟨p, hp, hpodd, rfl⟩
  · exact absurd h hev
  · rw [oddPrimeDiscriminant_natAbs]
    exact ⟨hp, hpodd, rfl⟩

section Products

variable {ι : Type*} {s : Finset ι} {p : ι → ℕ}


 
theorem prod_oddPrimeDiscriminant_mod_four_eq_one (hodd : ∀ i ∈ s, Odd (p i)) :
    (∏ i ∈ s, oddPrimeDiscriminant (p i)) % 4 = 1 := by
  rw [Finset.prod_int_mod,
    Finset.prod_congr rfl fun i hi => oddPrimeDiscriminant_mod_four_eq_one_iff.mpr (hodd i hi)]
  simp

 
theorem odd_prod_oddPrimeDiscriminant (hodd : ∀ i ∈ s, Odd (p i)) :
    Odd (∏ i ∈ s, oddPrimeDiscriminant (p i)) := by
  rw [Int.odd_iff]
  have h := prod_oddPrimeDiscriminant_mod_four_eq_one hodd
  omega

 
theorem squarefree_prod_oddPrimeDiscriminant (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) :
    Squarefree (∏ i ∈ s, oddPrimeDiscriminant (p i)) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij => ?_)
    fun i hi => squarefree_oddPrimeDiscriminant_iff.mpr (hp i hi).squarefree
  have hpij : p i ≠ p j := fun h => hij (hinj hi hj h)
  refine (Irreducible.isRelPrime_iff_not_dvd
    (Prime.irreducible (prime_oddPrimeDiscriminant_iff.mpr (hp i hi)))).mpr ?_
  simp only [oddPrimeDiscriminant_dvd_iff, dvd_oddPrimeDiscriminant_iff, Int.natCast_dvd_natCast]
  exact fun hdvd => hpij ((Nat.prime_dvd_prime_iff_eq (hp i hi) (hp j hj)).mp hdvd)



 
theorem isFundamentalDiscr_prod_oddPrimeDiscriminant (hp : ∀ i ∈ s, (p i).Prime)
    (hodd : ∀ i ∈ s, Odd (p i)) (hinj : Set.InjOn p s) :
    Int.IsFundamentalDiscr (∏ i ∈ s, oddPrimeDiscriminant (p i)) :=
  Int.isFundamentalDiscr_iff_squarefree.mpr <|
    Or.inl ⟨prod_oddPrimeDiscriminant_mod_four_eq_one hodd,
      squarefree_prod_oddPrimeDiscriminant hp hinj⟩





 
theorem isFundamentalDiscr_mul_prod_oddPrimeDiscriminant_of_isEvenPrimeDiscriminant {e : ℤ}
    (he : IsEvenPrimeDiscriminant e) (hp : ∀ i ∈ s, (p i).Prime) (hodd : ∀ i ∈ s, Odd (p i))
    (hinj : Set.InjOn p s) :
    Int.IsFundamentalDiscr (e * ∏ i ∈ s, oddPrimeDiscriminant (p i)) := by
  
  
  
  set Q : ℤ := ∏ i ∈ s, oddPrimeDiscriminant (p i)
  have hQ4 : Q % 4 = 1 := prod_oddPrimeDiscriminant_mod_four_eq_one hodd
  have hQsf : Squarefree Q := squarefree_prod_oddPrimeDiscriminant hp hinj
  have hQ2 : ¬ (2 : ℤ) ∣ Q := by omega
  have hsf2 : Squarefree (2 * Q) :=
    squarefree_mul_iff.mpr
      ⟨(Irreducible.isRelPrime_iff_not_dvd (Prime.irreducible Int.prime_two)).mpr hQ2,
        Prime.squarefree Int.prime_two, hQsf⟩
  rcases he with rfl | rfl | rfl
  · convert (Int.isFundamentalDiscr_four_mul (m := -Q)).mpr
      ⟨hQsf.neg, Or.inr (by omega)⟩ using 1
    ring
  · convert (Int.isFundamentalDiscr_four_mul (m := 2 * Q)).mpr
      ⟨hsf2, Or.inl (by omega)⟩ using 1
    ring
  · convert (Int.isFundamentalDiscr_four_mul (m := -(2 * Q))).mpr
      ⟨hsf2.neg, Or.inl (by omega)⟩ using 1
    ring




 
private theorem prod_oddPrimeDiscriminant_natAbs_of_not_isEvenPrimeDiscriminant {D : ι → ℤ}
    {t : Finset ι} (hD : ∀ i ∈ t, IsPrimeDiscriminant (D i))
    (hev : ∀ i ∈ t, ¬ IsEvenPrimeDiscriminant (D i)) (hDinj : Set.InjOn D t) :
    (∀ i ∈ t, ((D i).natAbs).Prime) ∧ (∀ i ∈ t, Odd (D i).natAbs) ∧
      Set.InjOn (fun i => (D i).natAbs) t ∧
      ∏ i ∈ t, D i = ∏ i ∈ t, oddPrimeDiscriminant (D i).natAbs := by
  have hrepr : ∀ i ∈ t, D i = oddPrimeDiscriminant (D i).natAbs := fun i hi =>
    (eq_oddPrimeDiscriminant_natAbs (hD i hi) (hev i hi)).2.2
  refine ⟨fun i hi => (eq_oddPrimeDiscriminant_natAbs (hD i hi) (hev i hi)).1,
    fun i hi => (eq_oddPrimeDiscriminant_natAbs (hD i hi) (hev i hi)).2.1, ?_,
    Finset.prod_congr rfl hrepr⟩
  intro i hi j hj hpij
  apply hDinj hi hj
  rw [hrepr i hi, hrepr j hj]
  exact congrArg oddPrimeDiscriminant hpij


 
theorem isFundamentalDiscr_prod {D : ι → ℤ} (hD : ∀ i ∈ s, IsPrimeDiscriminant (D i))
    (hDinj : Set.InjOn D s) (heven : ∀ i ∈ s, ∀ j ∈ s, IsEvenPrimeDiscriminant (D i) →
      IsEvenPrimeDiscriminant (D j) → D i = D j) :
    Int.IsFundamentalDiscr (∏ i ∈ s, D i) := by
  classical
  by_cases hev : ∃ i ∈ s, IsEvenPrimeDiscriminant (D i)
  · obtain ⟨i₀, hi₀, hev₀⟩ := hev
    have huniq : ∀ j ∈ s, IsEvenPrimeDiscriminant (D j) → j = i₀ := by
      intro j hj hevj
      exact hDinj hj hi₀ (heven j hj i₀ hi₀ hevj hev₀)
    have hoddset : ∀ j ∈ s.erase i₀, ¬ IsEvenPrimeDiscriminant (D j) := fun j hj hevj =>
      Finset.ne_of_mem_erase hj (huniq j (Finset.mem_of_mem_erase hj) hevj)
    obtain ⟨hpprime, hpodd, hpinj, hproderase⟩ :=
      prod_oddPrimeDiscriminant_natAbs_of_not_isEvenPrimeDiscriminant
        (fun j hj => hD j (Finset.mem_of_mem_erase hj)) hoddset
        (hDinj.mono (Finset.coe_subset.mpr (Finset.erase_subset i₀ s)))
    have hprod : ∏ i ∈ s, D i
        = D i₀ * ∏ i ∈ s.erase i₀, oddPrimeDiscriminant (D i).natAbs := by
      rw [← Finset.mul_prod_erase s D hi₀, hproderase]
    rw [hprod]
    exact isFundamentalDiscr_mul_prod_oddPrimeDiscriminant_of_isEvenPrimeDiscriminant
      (s := s.erase i₀) (p := fun i => (D i).natAbs) hev₀ hpprime hpodd hpinj
  · have hev' : ∀ j ∈ s, ¬ IsEvenPrimeDiscriminant (D j) := fun j hj hevj => hev ⟨j, hj, hevj⟩
    obtain ⟨hpprime, hpodd, hpinj, hprod⟩ :=
      prod_oddPrimeDiscriminant_natAbs_of_not_isEvenPrimeDiscriminant hD hev' hDinj
    rw [hprod]
    exact isFundamentalDiscr_prod_oddPrimeDiscriminant
      (p := fun i => (D i).natAbs) hpprime hpodd hpinj

 
theorem isFundamentalDiscr_prod_of_pairwise_isCoprime {D : ι → ℤ}
    (hD : ∀ i ∈ s, IsPrimeDiscriminant (D i))
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (D i) (D j)) :
    Int.IsFundamentalDiscr (∏ i ∈ s, D i) := by
  apply isFundamentalDiscr_prod hD
  · intro i hi j hj hij
    by_contra hne
    exact (hD i hi).not_isUnit
      ((hcop i hi j hj hne).isUnit_of_dvd' dvd_rfl ⟨1, by rw [mul_one]; exact hij.symm⟩)
  · intro i hi j hj hevi hevj
    by_cases hij : i = j
    · exact congrArg D hij
    · have h2i : (2 : ℤ) ∣ D i := by rcases hevi with h | h | h <;> rw [h] <;> norm_num
      have h2j : (2 : ℤ) ∣ D j := by rcases hevj with h | h | h <;> rw [h] <;> norm_num
      have h2 : IsUnit (2 : ℤ) := (hcop i hi j hj hij).isUnit_of_dvd' h2i h2j
      simp [Int.isUnit_iff] at h2

end Products



 
theorem eq_of_isEvenPrimeDiscriminant_of_prod_eq {s : Finset ℤ} {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hprod : ∏ P ∈ s, P = D) {P Q : ℤ} (hP : P ∈ s)
    (hQ : Q ∈ s) (hPe : IsEvenPrimeDiscriminant P) (hQe : IsEvenPrimeDiscriminant Q) : P = Q := by
  by_contra hne
  refine hD.not_sixteen_dvd (dvd_trans ?_ (hprod ▸ ?_ : P * Q ∣ _))
  · rcases hPe with rfl | rfl | rfl <;> rcases hQe with rfl | rfl | rfl <;> simp at hne <;> norm_num
  · simpa [Finset.prod_pair hne] using
      Finset.prod_dvd_prod_of_subset {P, Q} s id (by simp [Finset.insert_subset_iff, hP, hQ])

end TauCeti.Multiquadratic
