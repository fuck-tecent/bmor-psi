import Mathlib

open Finset
open scoped Classical

namespace Four

/-- Strip one leaf edge at a time and extend the coloring in reverse order. -/
theorem peel {V : Type} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = 2) :
    ∃ (W S : Set V),
      (∀ v ∈ W, 2 ≤ (H.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ∈ W)).card) ∧
      ∀ e ∈ H, (∀ v ∈ e, v ∉ W) → (∃ u ∈ e, u ∈ S) ∧ ∃ u ∈ e, u ∉ S := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases leaf : ∃ v : V, (H.filter (fun e => v ∈ e)).card = 1
    · obtain ⟨v, hv⟩ := leaf
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hv
      have ev := Finset.mem_filter.mp (he.symm ▸ Finset.mem_singleton_self e :
        e ∈ H.filter (fun f => v ∈ f))
      have nv (f : Finset V) (hf : f ∈ H.erase e) : v ∉ f := by
        intro a
        have m : f ∈ H.filter (fun g => v ∈ g) := Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp hf).2, a⟩
        rw [he] at m
        exact (Finset.mem_erase.mp hf).1 (Finset.mem_singleton.mp m)
      obtain ⟨W, S, hw, hs⟩ := ih (H.erase e) (erase_ssubset ev.1)
        (fun f hf => h f (mem_erase.mp hf).2)
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (e.erase v).card by
        rw [Finset.card_erase_of_mem ev.2, h e ev.1]
        decide)
      obtain ⟨uv, ue⟩ := mem_erase.mp hu
      let S' : Set V := {x | if x = v then u ∉ S else x ∈ S}
      refine ⟨W, S', ?_, ?_⟩
      · intro x hx
        exact (hw x hx).trans (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))
      · intro f hf fw
        by_cases fe : f = e
        · subst f
          by_cases us : u ∈ S
          · exact ⟨⟨u, ue, by simp [S', uv, us]⟩, ⟨v, ev.2, by simp [S', us]⟩⟩
          · exact ⟨⟨v, ev.2, by simp [S', us]⟩, ⟨u, ue, by simp [S', uv, us]⟩⟩
        · have hf' := mem_erase.mpr ⟨fe, hf⟩
          obtain ⟨⟨a, af, ha⟩, b, bf, hb⟩ := hs f hf' fw
          have av : a ≠ v := fun eq => nv f hf' (eq ▸ af)
          have bv : b ≠ v := fun eq => nv f hf' (eq ▸ bf)
          exact ⟨⟨a, af, by simp [S', av, ha]⟩, ⟨b, bf, by simp [S', bv, hb]⟩⟩
    · let W : Set V := {v | ∃ e ∈ H, v ∈ e}
      have hW : ∀ v, v ∈ W ↔ ∃ e ∈ H, v ∈ e := fun _ => Iff.rfl
      clear_value W
      refine ⟨W, ∅, ?_, ?_⟩
      · intro v hv
        obtain ⟨e, he, ve⟩ := (hW v).mp hv
        have pos := Finset.card_pos.mpr (show (H.filter (fun f => v ∈ f)).Nonempty from
          ⟨e, mem_filter.mpr ⟨he, ve⟩⟩)
        have ne : (H.filter (fun f => v ∈ f)).card ≠ 1 := fun a => leaf ⟨v, a⟩
        apply Nat.le_trans (show 2 ≤ (H.filter (fun f => v ∈ f)).card by omega)
        apply card_le_card
        intro f hf
        obtain ⟨fh, vf⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨fh, vf, fun u uf => (hW u).mpr ⟨f, fh, uf⟩⟩
      · intro e he hw
        obtain ⟨v, ve⟩ := Finset.card_pos.mp (show 0 < e.card by rw [h e he]; decide)
        exact (hw v ve ((hW v).mpr ⟨e, he, ve⟩)).elim

end Four
