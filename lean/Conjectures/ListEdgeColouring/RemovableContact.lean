import Mathlib

theorem Conjectures.ListEdgeColouring.RemovableContact : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Match : SetE → Prop := fun D => ∀ e ∈ D, ∀ f ∈ D, ¬ Adj e f
    let Short : SetE → ℕ → SetE → Prop := fun S k D => D ⊆ S ∧ Match D ∧ Plain (S \ D) (k-1) ∧ ∀ F ⊆ S, Match F → Plain (S \ F) (k-1) → D.card ≤ F.card
    (∀ S k D, Short S k D → 0 < k → ∀ c, Proper (S \ D) c → ((S \ D).image c).card ≤ k-1 → ∀ e ∈ D, ∀ a ∈ (S \ D).image c, ∃ f ∈ S \ D, c f = a ∧ Adj e f)) := by
  classical
  intro V E _ ends
  dsimp only
  intro S k D short _ c hc size e he a ha
  obtain ⟨sub, mat, _, least⟩ := short
  by_contra miss
  let T := S \ D.erase e
  let d (i : E) := if i = e then a else c i
  have old (i) (hi : i ∈ T) (hne : i ≠ e) : i ∈ S \ D := by
    obtain ⟨hs, no⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hs, fun h => no (Finset.mem_erase.mpr ⟨hne,h⟩)⟩
  have used : T.image d ⊆ (S \ D).image c := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    by_cases h : i = e
    · simpa [d,h] using ha
    · simpa [d,h] using Finset.mem_image_of_mem c (old i hi h)
  apply (Finset.card_erase_lt_of_mem he).not_ge
  have ds := Finset.erase_subset e D
  refine least (D.erase e) (ds.trans sub) (fun i hi j hj => mat i (ds hi) j (ds hj))
    ⟨d, ?_, (Finset.card_le_card used).trans size⟩
  intro i hi j hj adj eq
  by_cases p : i = e
  · subst i
    have q := adj.1.symm
    exact miss ⟨j, old j hj q, by simpa [d,q] using eq.symm, adj⟩
  by_cases q : j = e
  · subst j
    obtain ⟨v, vi, ve⟩ := adj.2
    exact miss ⟨i, old i hi p, by simpa [d,p] using eq, Ne.symm p, v, ve, vi⟩
  exact hc i (old i hi p) j (old j hj q) adj (by simpa [d,p,q] using eq)
