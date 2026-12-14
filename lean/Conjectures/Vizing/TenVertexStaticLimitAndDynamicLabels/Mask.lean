import Conjectures.Vizing.TenVertexStaticLimitAndDynamicLabels.Base

open Finset

namespace VizingTen

theorem finsetOf_surjective : Function.Surjective finsetOf := by
  have hinj : Function.Injective finsetOf := by
    intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 10
    · have hh : (⟨i,hi⟩ : V) ∈ finsetOf a ↔ (⟨i,hi⟩ : V) ∈ finsetOf b := by rw [h]
      simp only [finsetOf,mem_filter,mem_univ,true_and] at hh
      exact Bool.eq_iff_iff.mpr hh
    · have he : 1024 ≤ 2^i := (show 1024 = 2^10 by decide) ▸
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
      rw [Nat.testBit_eq_false_of_lt (a.isLt.trans_le he),
          Nat.testBit_eq_false_of_lt (b.isLt.trans_le he)]
  have hf : (univ.image finsetOf) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_finset]
    simp [V]
  intro s
  obtain ⟨x,_,hx⟩ := mem_image.mp (hf.symm ▸ mem_univ s : s ∈ univ.image finsetOf)
  exact ⟨x,hx⟩

end VizingTen
