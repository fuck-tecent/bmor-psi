import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases

open Finset SimpleGraph

namespace Wall402

abbrev V := Fin 25

-- Vertices 0..9 form five disjoint pairs. Their common neighbour 10
-- attaches to exactly three vertices of the clique on 11..24.
def adj (x y : V) : Prop :=
  x ≠ y ∧ ((x.val < 10 ∧ y.val < 10 ∧ x.val / 2 = y.val / 2) ∨
    (x = 10 ∧ y.val < 14) ∨ (y = 10 ∧ x.val < 14) ∨ (11 ≤ x.val ∧ 11 ≤ y.val))

def G : SimpleGraph V where
  Adj := adj
  symm := ⟨by
    rintro x y ⟨hne,h⟩
    refine ⟨hne.symm,?_⟩
    rcases h with h | h | h | h
    · exact Or.inl ⟨h.2.1,h.1,h.2.2.symm⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h.symm))⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance : DecidableRel G.Adj := fun x y => by change Decidable (adj x y); unfold adj; infer_instance

lemma total : ∀ v : V, ∃ w ∈ ({10,11} : Finset V), G.Adj v w := by
  decide +kernel

lemma conn : G.Connected := by
  have reach (v : V) : G.Reachable v 10 := by
    obtain ⟨w,hw,h⟩ := total v
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact h.reachable
    · exact h.reachable.trans (show G.Adj 11 10 by decide).reachable
  exact (connected_iff G).mpr ⟨fun x y => (reach x).trans (reach y).symm, inferInstance⟩

lemma lower (D : Finset V) (h : ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card) :
    5 ≤ D.card := by
  have hs : range 5 ⊆ D.image (fun v => v.val / 2) := by
    intro i hi
    have hi' := mem_range.mp hi
    let x : V := ⟨2*i,by omega⟩
    have hx : x.val = 2*i := rfl
    by_contra hn
    have hn' (v : V) (hv : v ∈ D) : v.val / 2 ≠ i :=
      fun e => hn (mem_image.mpr ⟨v,hv,e⟩)
    have hh := h x (fun hv => hn' x hv (by omega))
    have ht : D.filter (G.Adj x) ⊆ ({10} : Finset V) := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      have := hn' y hy
      change adj x y at he
      unfold adj at he
      rw [mem_singleton]
      rcases he.2 with h | h | h | h
      · have ht := h.2.2
        omega
      · have ht := congrArg Fin.val h.1
        change x.val = 10 at ht
        omega
      · exact h.1
      · have ht := h.1
        omega
    have := hh.trans (card_le_card ht)
    simp at this
  exact (show 5 ≤ (D.image (fun v => v.val / 2)).card by simpa using card_le_card hs).trans card_image_le

def test {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
    let A := univ.filter (fun v => G.degree v = G.minDegree)
    let B := univ.filter (fun v => G.degree v = G.maxDegree)
    (A.filter (fun v => ∀ u ∈ A, ¬ G.Adj u v)).card = 0 ∧
    (univ.filter (fun v => (B.filter (G.Adj v)).card = 1)).card = 0

instance testDec {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    Decidable (test G) := by unfold test; dsimp only; infer_instance

set_option maxHeartbeats 4000000 in
lemma extremes : test G := by
  decide +kernel

lemma clash (g t i j : ℕ) (h : g ≤ 2*(i+j+t)) (hl : 5 ≤ g)
    (ht : t ≤ 2) (hi : i = 0) (hj : j = 0) : False := by omega


lemma impossible {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D₀ : Finset V) (hc : D₀.card = 2) (total : ∀ v : V, ∃ w ∈ D₀, G.Adj v w)
    (lower : ∀ D : Finset V, (∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card) → 5 ≤ D.card)
    (hx : test G)
    (conn : G.Connected) (hn : 2 < Fintype.card V)
    (H : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let τ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, ∃ w ∈ D, G.Adj v w}
      let A := Finset.univ.filter (fun v => G.degree v = G.minDegree)
      let B := Finset.univ.filter (fun v => G.degree v = G.maxDegree)
      let i := (A.filter (fun v => ∀ u ∈ A, ¬ G.Adj u v)).card
      let j := (Finset.univ.filter (fun v => (B.filter (G.Adj v)).card = 1)).card
      γ ≤ 2*(i+j+τ))) : False := by
  have h := H V G conn hn
  let S := {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
  let T := {k : ℕ | ∃ D : Finset V, D.card = k ∧ ∀ v : V, ∃ w ∈ D, G.Adj v w}
  have hS : S.Nonempty := ⟨_,univ,rfl,by simp⟩
  obtain ⟨D,hd,hD⟩ := Nat.sInf_mem hS
  have hlow : 5 ≤ sInf S := (lower D hD).trans_eq hd
  have ht : sInf T ≤ 2 := Nat.sInf_le (show 2 ∈ T from ⟨D₀,hc,total⟩)
  exact clash _ _ _ _ h hlow ht hx.1 hx.2

end Wall402

open Wall402

theorem Conjectures.Cuts.Refutec524297fb6bd0dd225cfddb4 : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let τ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, ∃ w ∈ D, G.Adj v w}
      let A := Finset.univ.filter (fun v => G.degree v = G.minDegree)
      let B := Finset.univ.filter (fun v => G.degree v = G.maxDegree)
      let i := (A.filter (fun v => ∀ u ∈ A, ¬ G.Adj u v)).card
      let j := (Finset.univ.filter (fun v => (B.filter (G.Adj v)).card = 1)).card
      γ ≤ 2*(i+j+τ)) := by
  intro H
  exact @impossible V _ _ G _ {10,11} (by decide) total lower extremes conn (by decide) H
