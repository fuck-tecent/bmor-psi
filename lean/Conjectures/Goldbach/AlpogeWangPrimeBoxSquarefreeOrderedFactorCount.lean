import Mathlib
open Finset
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxSquarefreeOrderedFactorCount : (by
  classical
  exact
    ∀ (k n : ℕ) (T : Finset (Fin k → ℕ)), Squarefree n →
      (∀ p ∈ T, (∀ i, (p i).Prime) ∧ (∏ i, p i) = n) →
      T.card ≤ k.factorial) := by
  classical
  intro k n T _ h
  rcases T.eq_empty_or_nonempty with ht | ⟨p,hp⟩
  · simp [ht]
  have perm (u:Fin k → ℕ) (hu:u ∈ T) : (List.ofFn u).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique (by simpa only [List.prod_ofFn] using (h u hu).2)
      (List.forall_mem_ofFn_iff.mpr (h u hu).1)
  have len : n.primeFactorsList.length = k := by simpa using (perm p hp).length_eq.symm
  calc
    _ ≤ n.primeFactorsList.permutations.toFinset.card := by
      apply card_le_card_of_injOn List.ofFn
      · exact fun u hu => List.mem_toFinset.mpr (List.mem_permutations.mpr (perm u hu))
      · exact List.ofFn_injective.injOn
    _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
    _ = _ := by rw [List.length_permutations,len]

