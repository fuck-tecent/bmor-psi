import Conjectures.ArxivProblems.DeanGeneral.ThreeWalks

/- Open Math Agents #81500, jeongminl and contributors, Apache 2.0.
   Only the connected component argument for moduli at least six is needed. -/
namespace OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 6 ≤ G.minDegree → ∃ m ∈ G.cycleLengths, 6 ∣ m

def H2 : Prop :=
  ∀ (k : ℕ), 5 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V),
      x ≠ y → 4 ≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected →
      (∀ r : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v : V, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
      ∃ a d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ i < k - 1, ∃ p : H.Walk x y, p.IsPath ∧ p.length = a + d * i

def H3 : Prop :=
  (∀ (k : ℕ), 5 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V),
      x ≠ y → 4 ≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected →
      (∀ r : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v : V, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
      ∃ a d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ i < k - 1, ∃ p : H.Walk x y, p.IsPath ∧ p.length = a + d * i) →
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    8 ≤ k → Even k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m

def H4 : Prop :=
  (∀ (k : ℕ), 5 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V),
      x ≠ y → 4 ≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected →
      (∀ r : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v : V, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
      ∃ a d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ i < k - 1, ∃ p : H.Walk x y, p.IsPath ∧ p.length = a + d * i) →
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    7 ≤ k → Odd k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m

open SimpleGraph

/- Part 1. The case of modulus at least six for all finite graphs.

The four lemmas below and the case analysis in `dean_six_le` are adapted from the `main`
theorems of the accepted reductions
Arxiv.2605.02731.dean_conjecture.variants.six_le.R1.lean (passage to a connected component,
even and odd split) and
Arxiv.2605.02731.dean_conjecture.variants.six_le.R1.H1.R1.lean (six versus at least eight). -/

lemma nonempty_of_pos_minDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 0 < G.minDegree) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : G.minDegree = 0 := by
    simp [SimpleGraph.minDegree]
  omega

lemma minDegree_le_induce_component {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    [DecidablePred (fun v : V => G.Reachable v₀ v)] :
    G.minDegree ≤ (G.induce {v | G.Reachable v₀ v}).minDegree := by
  let S : Set V := {v | G.Reachable v₀ v}
  have : Nonempty S := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  obtain ⟨u, hu⟩ := (G.induce S).exists_minimal_degree_vertex
  rw [hu]
  have hle : G.minDegree ≤ G.degree u.1 := G.minDegree_le_degree u.1
  refine le_trans hle ?_
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce S).card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ S then ⟨w, hw⟩ else u) ?_ ?_
  · intro w hw
    have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).1 hw
    have hwS : w ∈ S := u.2.trans hadj.reachable
    simp only [dite_eq_left hwS, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact hadj
  · intro w1 hw1 w2 hw2 h
    have hw1S : w1 ∈ S := u.2.trans ((G.mem_neighborFinset u.1 w1).1 hw1).reachable
    have hw2S : w2 ∈ S := u.2.trans ((G.mem_neighborFinset u.1 w2).1 hw2).reachable
    simp only [dite_eq_left hw1S, dite_eq_left hw2S] at h
    exact congrArg Subtype.val h

lemma reachable_induce_of_walk {V : Type} (G : SimpleGraph V) (v₀ : V)
    {x y : V} (w : G.Walk x y) (hx : G.Reachable v₀ x) :
    (G.induce {v | G.Reachable v₀ v}).Reachable ⟨x, hx⟩ ⟨y, hx.trans ⟨w⟩⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p ih =>
    have hb : G.Reachable v₀ b := hx.trans hab.reachable
    have hadj : (G.induce {v | G.Reachable v₀ v}).Adj ⟨a, hx⟩ ⟨b, hb⟩ := hab
    exact hadj.reachable.trans (ih hb)

lemma cycleLengths_induce_subset {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cycleLengths ⊆ G.cycleLengths := by
  intro m hm
  rcases hm with ⟨v, p, hp, rfl⟩
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  refine ⟨f v, p.map f.toHom, ?_, by simp⟩
  exact hp.map f.injective

lemma dean_six_le (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 6 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : k ≤ G.minDegree) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have hne : Nonempty V := nonempty_of_pos_minDegree G (by omega)
  obtain ⟨v₀⟩ := hne
  let S : Set V := {v | G.Reachable v₀ v}
  have : Nonempty S := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  have hconn : (G.induce S).Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := a.2.symm.trans b.2
    exact reachable_induce_of_walk G v₀ w a.2
  have hdeg : k ≤ (G.induce S).minDegree :=
    le_trans hG (minDegree_le_induce_component G v₀)
  have key : ∃ m ∈ (G.induce S).cycleLengths, k ∣ m := by
    rcases Nat.even_or_odd k with heven | hodd
    · by_cases h6 : k = 6
      · subst h6
        exact h1 (G.induce S) hconn hdeg
      · have hk8 : 8 ≤ k := by
          obtain ⟨j, hj⟩ := heven
          omega
        exact h3 h2 hk8 heven (G.induce S) hconn hdeg
    · have hk7 : 7 ≤ k := by
        rcases hodd with ⟨t, rfl⟩
        omega
      exact h4 h2 hk7 hodd (G.induce S) hconn hdeg
  obtain ⟨m, hm, hdvd⟩ := key
  exact ⟨m, cycleLengths_induce_subset G S hm, hdvd⟩

end OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1
