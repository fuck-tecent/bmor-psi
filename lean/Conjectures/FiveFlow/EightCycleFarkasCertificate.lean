import Mathlib
import Conjectures.FiveFlow.EightCycleFarkasCertificate.Verify

theorem Conjectures.FiveFlow.EightCycleFarkasCertificate : (by
  classical
  let K : Type := ZMod 5
  let IsPart2 : Finset (Finset (Fin 8)) → Prop := fun P =>
    (∀ B ∈ P, 2 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ i : Fin 8, ∃ B ∈ P, i ∈ B)
  let PartInd : Finset (Finset (Fin 8)) → (Fin 8 → K) → ℤ := fun P a =>
    if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
  let NZ0 : (Fin 8 → K) → Prop := fun a =>
    (∀ i : Fin 8, a i ≠ (0 : K)) ∧ (∑ i : Fin 8, a i) = (0 : K)
  let PrefixCard : (Fin 8 → K) → ℕ := fun a =>
    ((Finset.univ : Finset (Fin 8)).image
      (fun i : Fin 8 => ∑ j : Fin 8, if j.val < i.val then a j else (0 : K))).card
  exact ∃ y : (Fin 8 → K) → ℤ,
    (∀ P : Finset (Finset (Fin 8)), IsPart2 P →
      (∑ a : Fin 8 → K, if NZ0 a then y a * PartInd P a else (0 : ℤ)) = (0 : ℤ)) ∧
    (∀ a : Fin 8 → K, NZ0 a → PrefixCard a = 5 → (0 : ℤ) < y a)) := by
  classical
  refine ⟨Conjectures.FiveFlow.EightCycleFarkasCertificateAux.y, ?_, ?_⟩
  · intro P hP
    obtain ⟨r, s, Q, hQ_mem, hPQ⟩ :=
      Conjectures.FiveFlow.EightCycleFarkasCertificateAux.exists_dihedral_partRep hP
    obtain ⟨bl, hbl_mem, rfl⟩ := List.mem_map.mp hQ_mem
    have hsum1 :
        (∑ a : Fin 8 → Conjectures.FiveFlow.EightCycleFarkasCertificateAux.K,
          if Conjectures.FiveFlow.EightCycleFarkasCertificateAux.NZ0 a then
            Conjectures.FiveFlow.EightCycleFarkasCertificateAux.y a *
              Conjectures.FiveFlow.EightCycleFarkasCertificateAux.PartInd P a
          else (0 : ℤ)) = 0 := by
      rw [Conjectures.FiveFlow.EightCycleFarkasCertificateAux.sum_eq_of_dihedral_part hPQ,
          Conjectures.FiveFlow.EightCycleFarkasCertificateAux.sum_nz0_eq_four_mul_blockSum hbl_mem,
          Conjectures.FiveFlow.EightCycleFarkasCertificateAux.verify_all_partReps bl hbl_mem,
          mul_zero]
    rw [← hsum1]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp_all [Conjectures.FiveFlow.EightCycleFarkasCertificateAux.NZ0,
      Conjectures.FiveFlow.EightCycleFarkasCertificateAux.PartInd]
  · intro a ha hp
    exact Conjectures.FiveFlow.EightCycleFarkasCertificateAux.y_pos_of_prefixCard ha hp
