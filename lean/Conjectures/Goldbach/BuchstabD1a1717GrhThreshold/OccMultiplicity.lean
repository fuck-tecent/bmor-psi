import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCore

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Multiplicity.lean.
The last cut has moved to one third.
-/

/-! Orders of a fixed multiset of prime factors, allowing repeated primes. -/

open Finset
namespace OC

theorem card_ordered_le {ι : Type} [Fintype ι] (S : Finset (ι → ℕ)) (n : ℕ)
    (h : ∀ q ∈ S, (∀ j, (q j).Prime) ∧ ∏ j, q j = n) :
    S.card ≤ (Fintype.card ι).factorial := by
  let e := (Fintype.equivFin ι).symm
  let order (q : ι → ℕ) := List.ofFn (q ∘ e)
  have hp (q) (hq : q ∈ S) : (order q).Perm n.primeFactorsList := by
    obtain ⟨hpr,hprod⟩ := h q hq
    apply Nat.primeFactorsList_unique
    · exact (Fin.prod_ofFn (q ∘ e)).trans ((e.prod_comp q).trans hprod)
    · intro p hmem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
      exact hpr (e i)
  rcases S.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · exact Nat.zero_le _
  calc
    S.card ≤ n.primeFactorsList.permutations.toFinset.card := by
      refine card_le_card_of_injOn order (fun q hq =>
        List.mem_toFinset.mpr (List.mem_permutations.mpr (hp q hq))) ?_
      intro q _ r _ he
      exact e.surjective.injective_comp_right (List.ofFn_injective he)
    _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
    _ = (Fintype.card ι).factorial := by
      rw [List.length_permutations, ← (hp u hu).length_eq]
      exact congrArg Nat.factorial List.length_ofFn

theorem multiplicity {r : ℕ} (T : Finset (Fin r → ℕ))
    (hp : ∀ q ∈ T, ∀ j, (q j).Prime) (n : ℕ) :
    (T.filter fun q => val q = n).card ≤ Nat.factorial r := by
  simpa only [Fintype.card_fin] using
    card_ordered_le (T.filter fun q => val q = n) n (fun q hq =>
      ⟨hp q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩)

theorem count_by_val {r : ℕ} (T : Finset (Fin r → ℕ))
    (hp : ∀ q ∈ T, ∀ j, (q j).Prime) (U : Finset ℕ) (h : ∀ q ∈ T, val q ∈ U) :
    T.card ≤ U.card * Nat.factorial r := by
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to h _ fun n _ => multiplicity T hp n

end OC
