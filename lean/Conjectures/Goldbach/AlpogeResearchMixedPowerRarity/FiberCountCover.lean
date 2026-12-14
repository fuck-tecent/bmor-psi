import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.FiberCountSixth
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.EllScaling

/- FiberCountCover -/
section

/-! Each possible normalized sum accounts for at most the sixth root of X
distinct positive integers. The small exceptional integers are counted once. -/

namespace MixPow.FiberCount
open Finset Ell
noncomputable section

def ValueAt (P : EP (1:ℂ)) (n : ℕ) : Prop :=
  ∃ t : ℂ, t^6 = (n:ℂ) ∧ t ≠ 0 ∧ Scaled t P

theorem point_cover (X : ℕ) (P : EP (1:ℂ)) :
    ∃ S : Finset ℕ, S.card ≤ rad X ∧
      ∀ n : ℕ, 0 < n → n ≤ X → ValueAt P n → n ∈ S := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ ValueAt P n
  · obtain ⟨n₀,hn₀,t₀,ht₀,htp,hP⟩ := h
    obtain ⟨S,hS,hcover⟩ := sixth_cover X n₀ hn₀
    refine ⟨S,hS.trans (floor_le_rad X),?_⟩
    rintro n hn hX ⟨t,ht,hne,hQ⟩
    exact hcover n hn hX (norm_sum_eq_of ht₀ ht htp hne hP hQ rfl)
  · exact ⟨∅, by simp, fun n hn _ hP => (h ⟨n,hn,hP⟩).elim⟩

theorem finite_cover (X N : ℕ) (S : Finset (EP (1:ℂ))) :
    ∃ W : Finset ℕ, W.card ≤ N + S.card * rad X ∧
      ∀ n : ℕ, 0 < n → n ≤ X → (N ≤ n → ∃ P ∈ S, ValueAt P n) → n ∈ W := by
  classical
  choose V hV hcov using point_cover X
  refine ⟨range N ∪ S.biUnion V,?_,?_⟩
  · have hsum : (S.biUnion V).card ≤ S.card * rad X := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _P ∈ S, rad X := sum_le_sum fun P _ => hV P
        _ = _ := by rw [sum_const, smul_eq_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_range N).le hsum)
  · intro n hn hX h
    rcases lt_or_ge n N with hlt | hge
    · exact mem_union_left _ (mem_range.mpr hlt)
    obtain ⟨P,hP,hval⟩ := h hge
    exact mem_union_right _ (mem_biUnion.mpr ⟨P,hP,hcov P n hn hX hval⟩)

theorem count_of_values (X N : ℕ) (S : Finset (EP (1:ℂ))) (T : Finset (Index → ℚ))
    (hinj : Set.InjOn (fun x : Index → ℚ => x none) T)
    (he : ∀ x ∈ T, ∃ n : ℕ, x none = n ∧ 0 < n ∧ n ≤ X ∧
      (N ≤ n → ∃ P ∈ S, ValueAt P n)) :
    T.card ≤ N + S.card * rad X := by
  obtain ⟨W,hW,hcov⟩ := finite_cover X N S
  have hsub : T.image (fun x => x none) ⊆ W.image (fun n : ℕ => (n:ℚ)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨n,hn,hp,hX,hval⟩ := he x hx
    exact mem_image.mpr ⟨n,hcov n hp hX hval,hn.symm⟩
  rw [← card_image_iff.mpr hinj]
  exact (card_le_card hsub).trans (card_image_le.trans hW)

end
end MixPow.FiberCount

end
