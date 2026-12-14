import Mathlib
import Conjectures.Goldbach.CommonPrimeSignVectorDiscrepancy

open Finset
namespace Sesame7.Typical

theorem project {I : Finset ℕ} {D N : ℕ}
    (hD : 0 < D) (hN : 2 ≤ N)
    {E : ℝ} (hE : 0 ≤ E) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i p, f i p = 1 ∨ f i p = -1)
    (mass : (2:ℝ)^I.card * E + Real.log D <
        ∑ p ∈ (Icc 2 N).filter Nat.Prime, Real.log p)
    (Q : Finset ℕ) (eq : ((Icc 2 N).filter Nat.Prime).filter (fun p => ¬ p ∣ D) = Q)
    (hW : ∀ S : Finset ℕ, S ⊆ I → S.Nonempty →
        |∑ p ∈ Q, Real.log p * ∏ i ∈ S, f i p| ≤ E)
    (a : ℕ → ℝ) (ha : ∀ i ∈ I, a i = 1 ∨ a i = -1) :
    ∃ p ∈ Q, ∀ i ∈ I, f i p = a i := by
  classical
  let e := I.equivFin.symm
  let g : Fin I.card → ℕ := fun i => (e i).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have W (S : Finset (Fin I.card)) (hS : S.Nonempty) :
      |∑ p ∈ Q, Real.log p * ∏ i ∈ S, f (g i) p| ≤ E := by
    have sub : S.image g ⊆ I := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (e i).property
    have h := hW _ sub (hS.image g)
    simp_rw [prod_image inj.injOn] at h
    exact h
  have hd := Conjectures.Goldbach.CommonPrimeSignVectorDiscrepancy I.card D N hD hN
    (fun i p => f (g i) p) (fun i => hf _) E hE
  rw [eq] at hd
  have bound := hd W (fun i => a (g i)) (fun i => ha _ (e i).property)
  by_contra hnone
  have emp : Q.filter (fun p => ∀ i : Fin I.card, f (g i) p = a (g i)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    apply hnone
    refine ⟨p,h1,fun i hi => ?_⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    simpa only [g,hj] using h2 j
  rw [emp, sum_empty, zero_sub, abs_neg] at bound
  have hh := (le_abs_self _).trans bound
  have pow : 0 < (2:ℝ)^I.card := by positivity
  apply not_le.mpr mass
  have q := (div_le_iff₀ pow).mp hh
  calc
    _ ≤ _ := q
    _ = (2:ℝ)^I.card * E + Real.log D - E := by field_simp; ring
    _ ≤ _ := sub_le_self _ hE

theorem good_primes (I : Finset ℕ) (m : ℕ → ℕ) (N : ℕ) :
    ((Icc 2 N).filter Nat.Prime).filter (fun p => ¬ p ∣ 2 * ∏ i ∈ I, m i) =
      (Icc 3 N).filter (fun p => Nat.Prime p ∧ ∀ i ∈ I, ¬ p ∣ m i) := by
  ext p
  simp only [mem_filter, mem_Icc]
  by_cases hp : Nat.Prime p
  · rw [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
      hp.prime.dvd_finsetProd_iff]
    simp only [not_or,not_exists,not_and]
    exact ⟨fun ⟨⟨⟨h2,hN⟩,_⟩,hne,h⟩ => ⟨⟨by omega,hN⟩,hp,h⟩,
      fun ⟨⟨h3,hN⟩,_,h⟩ => ⟨⟨⟨by omega,hN⟩,hp⟩,by omega,h⟩⟩
  · simp [hp]

end Sesame7.Typical
