import Mathlib

namespace TwElem

open Finset

/-- Count a (k+1)-subset with a distinguished member by deleting that member. -/
theorem recurrence {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (w : ι → R) (k : ℕ) :
    ((k : R) + 1) * (∑ A ∈ s.powersetCard (k+1), ∏ i ∈ A, w i) =
      ∑ A ∈ s.powersetCard k, (∏ i ∈ A, w i) * ∑ i ∈ s \ A, w i := by
  calc
    _ = ∑ A ∈ s.powersetCard (k+1), ∑ _i ∈ A, ∏ j ∈ A, w j := by
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hA).2, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
        (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨A, i⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨(erase_subset _ _).trans h.1.1, by
          rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩,
          h.1.1 h.2, notMem_erase _ _⟩
      · rintro ⟨A, i⟩ h
        simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
        exact ⟨⟨insert_subset h.2.1 h.1.1, by
          rw [card_insert_of_notMem h.2.2, h.1.2]⟩, mem_insert_self _ _⟩
      · rintro ⟨A, i⟩ h
        simp only [mem_sigma] at h
        simp only [insert_erase h.2]
      · rintro ⟨A, i⟩ h
        simp only [mem_sigma, mem_sdiff] at h
        simp only [erase_insert h.2.2]
      · rintro ⟨A, i⟩ h
        exact (prod_erase_mul A w (mem_sigma.mp h).2).symm

end TwElem

theorem Conjectures.TwinPrimes.NegativeFiveLayerUnionCorrection : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      let S := ∑ i, w i
      let sets := fun k : ℕ => (Finset.univ : Finset (Fin n)).powersetCard k
      let mass := fun k : ℕ => ∑ A ∈ sets k, ∏ i ∈ A, w i

      S ≤ 1 → 0 < mass 2 →
        -mass 2 + 2*mass 3 - 3*mass 4 + 4*mass 5 ≤ -(1-2*S/3)*mass 2 ∧
        -(1-2*S/3)*mass 2 < 0) := by
  classical
  intro n w hw S sets mass hS h₂
  have hm (k : ℕ) : 0 ≤ mass k :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hw i
  have step (k : ℕ) : ((k : ℝ) + 1) * mass (k+1) ≤ mass k * S := by
    unfold mass sets
    rw [TwElem.recurrence, Finset.sum_mul]
    refine Finset.sum_le_sum fun A _ => ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hw)
      (Finset.prod_nonneg fun i _ => hw i)
  have h₃ := step 2
  have h₅ := (step 4).trans (mul_le_of_le_one_right (hm 4) hS)
  norm_num at h₃ h₅
  constructor
  · linarith only [h₃, h₅, hm 4]
  · exact mul_neg_of_neg_of_pos (by linarith only [hS]) h₂
