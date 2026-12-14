import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaPeel
import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaBase

namespace Four
open Finset
open scoped Classical

private lemma badSub {V C : Type} [DecidableEq V] [DecidableEq C]
    (P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) :
    bad P L p ⊆ P := Finset.filter_subset _ _

theorem side {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
    {E P : Finset (Finset V)} {L : V → Finset C} {p : Finset V → C}
    (h : Release E P L p) :
    ∃ (W S : Set V),
      (∀ v ∈ W, 2 ≤ ((bad P L p).filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ∈ W)).card) ∧
      W ⊆ S ∧
      (∀ e ∈ bad P L p, (∀ v ∈ e, v ∈ S) → ∃ v ∈ e, v ∈ W) ∧
      (P.filter (fun e => (∀ u ∈ e, u ∉ S) ∧ common (Z P L p) e)).card ≤
        (P.filter (fun e => ∀ u ∈ e, u ∈ S ∧ p e ∈ R P L p u)).card := by
  have two : ∀ e ∈ bad P L p, e.card = 2 :=
    fun e he => h.he e (h.hp (badSub P L p he))
  obtain ⟨W, U, hw, hu⟩ := peel (bad P L p) two
  let A (S : Set V) := P.filter (fun e => (∀ u ∈ e, u ∉ S) ∧ common (Z P L p) e)
  let D (S : Set V) := P.filter (fun e => ∀ u ∈ e, u ∈ S ∧ p e ∈ R P L p u)
  have bound (S T : Set V) (cov : ∀ u, u ∉ S → u ∈ T) : (A S).card ≤ (D T).card := by
    apply card_le_card
    intro e he
    obtain ⟨ep, es, j, hj⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨ep, fun u ue => ⟨cov u (es u ue), ?_⟩⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (e.erase u).card by
      rw [Finset.card_erase_of_mem ue, h.he e (h.hp ep)]
      decide)
    obtain ⟨vu, ve⟩ := mem_erase.mp hv
    exact (h.rel e ep u ue v ve vu.symm).mpr ⟨j, (h.sub u).1 (hj u ue), hj v ve⟩
  have chooseSide : ∃ S : Set V, (S = W ∪ U ∨ S = W ∪ Uᶜ) ∧ (A S).card ≤ (D S).card := by
    rcases le_total (D (W ∪ U)).card (D (W ∪ Uᶜ)).card with le | le
    · exact ⟨W ∪ Uᶜ, Or.inr rfl, (bound _ _ (fun u hu' =>
        Or.inr (by by_contra hn; exact hu' (Or.inr hn)))).trans le⟩
    · exact ⟨W ∪ U, Or.inl rfl, (bound _ _ (fun u hu' =>
        Or.inr (fun hn => hu' (Or.inr hn)))).trans le⟩
  obtain ⟨S, hs, cost⟩ := chooseSide
  refine ⟨W, S, hw, ?_, ?_, cost⟩
  · rcases hs with rfl | rfl <;> exact Set.subset_union_left
  · intro e he es
    by_contra! none
    obtain ⟨⟨a, ae, au⟩, b, be, bu⟩ := hu e he none
    rcases hs with rfl | rfl
    · exact bu ((es b be).resolve_left (none b be))
    · exact ((es a ae).resolve_left (none a ae)) au

end Four
