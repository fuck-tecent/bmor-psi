import Mathlib
import Conjectures.Goldbach.PrivatePrimesRootDiscriminant
import Conjectures.Goldbach.LinnikTypicalPrivateSupport

namespace Sesame7.Typical
open Finset

theorem degree {u J : ℕ} {I : Finset ℕ} (sub : I ⊆ Icc 1 J)
    (own : ∀ i ∈ I, (LT.own u J i).Nonempty)
    (K : Type*) [Field K] [NumberField K] (x : ↥I → K)
    (hx : ∀ i : ↥I, x i ^ 2 = ((u-2^(i:ℕ) : ℕ) : K))
    (htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Module.finrank ℚ K = 2^I.card := by
  classical
  let e := I.equivFin.symm
  let m := fun j => u - 2 ^ (e j).val
  have hm : ∀ j, 0 < m j := by
    intro j
    obtain ⟨p,hp⟩ := own _ (e j).property
    exact Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.2
  have priv : ∀ i, ∃ p : ℕ, Nat.Prime p ∧ Odd ((m i).factorization p) ∧
      ∀ j, j ≠ i → ¬ p ∣ m j := by
    intro i
    obtain ⟨p,hp⟩ := own _ (e i).property
    obtain ⟨h,ho,hj⟩ := mem_filter.mp hp
    refine ⟨p, Nat.prime_of_mem_primeFactors h, ho, ?_⟩
    intro j hne
    exact hj _ (sub (e j).property) fun he => hne (e.injective (Subtype.ext he))
  have ran : Set.range (x ∘ e) = Set.range x := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i, by simp⟩
  have h := (PrivDisc.degrees m hm priv (x ∘ e) (fun i => hx (e i)) univ).1
  rw [Finset.coe_univ,Set.image_univ,ran,htop,IntermediateField.finrank_top',
    card_univ,Fintype.card_fin] at h
  exact h

end Sesame7.Typical
