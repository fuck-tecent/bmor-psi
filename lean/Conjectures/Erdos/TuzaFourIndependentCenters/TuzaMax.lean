import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaBase

namespace Four
open Finset

theorem getMax {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Nonempty C] (E : Finset (Finset V)) (L : V → Finset C) (he : ∀ e ∈ E, e.card = 2) :
    ∃ (P : Finset (Finset V)) (p : Finset V → C), Maximal E P L p := by
  classical
  let A := E.powerset.filter fun M => ∃ q : Finset V → C, ok M L q
  obtain ⟨c⟩ := ‹Nonempty C›
  have ne : A.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset E), fun _ => c, by simp [ok]⟩⟩
  obtain ⟨P, hp, best⟩ := exists_max_image A Finset.card ne
  obtain ⟨hP, p, good⟩ := mem_filter.mp hp
  have sub := mem_powerset.mp hP
  refine ⟨P, p, he, sub, good, ?_⟩
  intro e he' hnot q hq
  have hi : insert e P ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he' sub), q, hq⟩
  have le := best (insert e P) hi
  rw [card_insert_of_notMem hnot] at le
  exact Nat.not_succ_le_self _ le

end Four
