import Mathlib

theorem Conjectures.Goldbach.Ms05MinimalWitnessSubcoverPrivateSingletons : (letI := Classical.propDecidable;
∀ (N_univ M_cap : ℕ) (U : Finset (Fin N_univ)) (F : Finset (Finset (Fin N_univ))),
  1 ≤ M_cap →
  U ⊆ F.biUnion (fun W => W) →
  (∀ W ∈ F, (W ∩ U).card ≤ M_cap) →
  ∃ F' : Finset (Finset (Fin N_univ)),
    F' ⊆ F ∧
    U ⊆ F'.biUnion (fun W => W) ∧
    (∀ W ∈ F', ∃ x ∈ U, x ∈ W ∧ ∀ W' ∈ F', W' ≠ W → x ∉ W') ∧
    U.card ≤ M_cap * F'.card) := by
  classical
  intro N M U F _ cover cap
  letI : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
  let P (k : ℕ) := ∃ S : Finset (Finset (Fin N)), S ⊆ F ∧ U ⊆ S.biUnion id ∧ S.card = k
  have ex : ∃ k, P k := ⟨F.card, F, Finset.Subset.rfl, cover, rfl⟩
  obtain ⟨S, hSF, hcov, hsize⟩ := Nat.find_spec ex
  refine ⟨S, hSF, hcov, ?_, ?_⟩
  · intro W hW
    by_contra! noPrivate
    have smaller : U ⊆ (S.erase W).biUnion id := by
      intro x hx
      obtain ⟨V, hV, hxV⟩ := Finset.mem_biUnion.mp (hcov hx)
      by_cases eq : V = W
      · subst V
        obtain ⟨V, hV, hVW, hxV⟩ := noPrivate x hx hxV
        exact Finset.mem_biUnion.mpr ⟨V, Finset.mem_erase.mpr ⟨hVW, hV⟩, hxV⟩
      · exact Finset.mem_biUnion.mpr ⟨V, Finset.mem_erase.mpr ⟨eq, hV⟩, hxV⟩
    have low := Nat.find_min' ex (show P (S.erase W).card from
      ⟨S.erase W, (Finset.erase_subset _ _).trans hSF, smaller, rfl⟩)
    have lt := Finset.card_erase_lt_of_mem hW
    omega
  · have coverInter : U ⊆ S.biUnion (fun W => W ∩ U) := by
      intro x hx
      obtain ⟨W, hW, hxW⟩ := Finset.mem_biUnion.mp (hcov hx)
      exact Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_inter.mpr ⟨hxW, hx⟩⟩
    calc
      U.card ≤ (S.biUnion (fun W => W ∩ U)).card := Finset.card_le_card coverInter
      _ ≤ ∑ W ∈ S, (W ∩ U).card := Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ S, M := Finset.sum_le_sum (fun W hW => cap W (hSF hW))
      _ = M * S.card := by simp [Nat.mul_comm]
