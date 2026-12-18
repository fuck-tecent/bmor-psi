import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS

 

theorem tricolor {V : Type} [Finite V] (f : V → V) :
    ∃ c : V → Fin 3, ∀ x, x ≠ f x → c x ≠ c (f x) := by
  classical
  let := Fintype.ofFinite V
  suffices ∀ S : Finset V, ∃ c : V → Fin 3,
      ∀ x ∈ S, f x ∈ S → x ≠ f x → c x ≠ c (f x) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hn : S.Nonempty
  case neg => exact ⟨fun _ => 0,by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩
  have small : ∃ x ∈ S, (S.filter (fun y => f y = x)).card ≤ 1 := by
    by_contra! big
    have sub : S ⊆ S.image f := by
      intro x hx
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (big _ hx))
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mp hy⟩
    have inj := Finset.card_image_iff.mp (le_antisymm Finset.card_image_le (Finset.card_le_card sub))
    obtain ⟨x,hx⟩ := hn
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (big x hx)
    obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,ev⟩ := Finset.mem_filter.mp hv
    exact ne (inj hu hv (eu.trans ev.symm))
  obtain ⟨x,hx,h⟩ := small
  obtain ⟨c,hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
  let bad := insert (c (f x)) ((S.filter (fun y => f y = x)).image c)
  have bd : bad.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans h))
  obtain ⟨b,hb⟩ : ∃ b, b ∉ bad := by
    by_contra! all
    have := Finset.card_le_card (show Finset.univ ⊆ bad from fun i _ => all i)
    simp at this
    omega
  refine ⟨fun i => if i = x then b else c i,?_⟩
  intro i hi hfi ne
  dsimp only
  split <;> split
  · exact (ne (by subst_vars; simp_all)).elim
  · subst i
    exact fun eq => hb (Finset.mem_insert.mpr (Or.inl eq))
  · rename_i hix he
    exact fun eq => hb (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩,eq⟩)))
  · exact hc i (Finset.mem_erase.mpr ⟨‹_›,hi⟩) (Finset.mem_erase.mpr ⟨‹_›,hfi⟩) ne
end GS
