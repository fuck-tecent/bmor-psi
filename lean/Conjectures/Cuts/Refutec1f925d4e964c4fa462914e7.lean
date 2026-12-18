import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- Written on the Wall II, 392e (E. DeLaVina).
Prior refutation: Avon Labs, Subdivided Bipartite Branches Refute Two Matching
Bounds for 2-Domination, https://github.com/ronak14p/wowii-392e-lean .
This is an independent certificate. The local nine-vertex obstruction was
found by a separate adjacency search. A hub supports two odd branches and
one leaf. We count disjoint edge endpoints and integer domination costs
directly; no library matching-number identification is needed. -/

namespace OddFans392
open SimpleGraph Finset

abbrev V := Fin 20

def row (x : V) : Finset V :=
  match x.val with
  | 0 => {1, 3, 12}
  | 1 => {0}
  | 2 => {3, 5}
  | 3 => {0, 2, 4}
  | 4 => {3, 6}
  | 5 => {2, 9, 10}
  | 6 => {4, 7, 8}
  | 7 => {6, 9, 10}
  | 8 => {6, 9, 10}
  | 9 => {5, 7, 8}
  | 10 => {5, 7, 8}
  | 11 => {12, 14}
  | 12 => {0, 11, 13}
  | 13 => {12, 15}
  | 14 => {11, 18, 19}
  | 15 => {13, 16, 17}
  | 16 => {15, 18, 19}
  | 17 => {15, 18, 19}
  | 18 => {14, 16, 17}
  | _ => {14, 16, 17}

set_option maxHeartbeats 800000 in
def G : SimpleGraph V where
  Adj x y := y ∈ row x
  symm := by
    have t : ∀ x y : V, y ∈ row x → x ∈ row y := by decide +kernel
    exact ⟨t⟩
  loopless := ⟨by
    have t : ∀ x : V, x ∉ row x := by decide +kernel
    exact t⟩

instance : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (y ∈ row x))

theorem deg (x : V) : G.degree x = (row x).card := by
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset x = row x from ?_]
  ext y
  exact G.mem_neighborFinset x y

theorem linked : G.Connected := by
  have h0 : G.Reachable 0 0 := .refl _
  have h1 : G.Reachable 0 1 := h0.trans (show G.Adj 0 1 by decide).reachable
  have h3 : G.Reachable 0 3 := h0.trans (show G.Adj 0 3 by decide).reachable
  have h12 : G.Reachable 0 12 := h0.trans (show G.Adj 0 12 by decide).reachable
  have h2 : G.Reachable 0 2 := h3.trans (show G.Adj 3 2 by decide).reachable
  have h4 : G.Reachable 0 4 := h3.trans (show G.Adj 3 4 by decide).reachable
  have h11 : G.Reachable 0 11 := h12.trans (show G.Adj 12 11 by decide).reachable
  have h13 : G.Reachable 0 13 := h12.trans (show G.Adj 12 13 by decide).reachable
  have h5 : G.Reachable 0 5 := h2.trans (show G.Adj 2 5 by decide).reachable
  have h6 : G.Reachable 0 6 := h4.trans (show G.Adj 4 6 by decide).reachable
  have h14 : G.Reachable 0 14 := h11.trans (show G.Adj 11 14 by decide).reachable
  have h15 : G.Reachable 0 15 := h13.trans (show G.Adj 13 15 by decide).reachable
  have h9 : G.Reachable 0 9 := h5.trans (show G.Adj 5 9 by decide).reachable
  have h10 : G.Reachable 0 10 := h5.trans (show G.Adj 5 10 by decide).reachable
  have h7 : G.Reachable 0 7 := h6.trans (show G.Adj 6 7 by decide).reachable
  have h8 : G.Reachable 0 8 := h6.trans (show G.Adj 6 8 by decide).reachable
  have h18 : G.Reachable 0 18 := h14.trans (show G.Adj 14 18 by decide).reachable
  have h19 : G.Reachable 0 19 := h14.trans (show G.Adj 14 19 by decide).reachable
  have h16 : G.Reachable 0 16 := h15.trans (show G.Adj 15 16 by decide).reachable
  have h17 : G.Reachable 0 17 := h15.trans (show G.Adj 15 17 by decide).reachable
  have all : ∀ x, G.Reachable 0 x := by
    intro x
    fin_cases x <;> assumption
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

theorem least :
    (univ.filter (fun x : V => G.degree x = G.minDegree)).card ≤ 1 := by
  have hh := G.minDegree_le_degree 1
  rw [deg] at hh
  have small : ∀ x : V, (row x).card ≤ (row 1).card → x = 1 := by decide +kernel
  exact card_le_one.mpr fun _ ha _ hb =>
    (small _ ((deg _).symm.le.trans (((mem_filter.mp ha).2).le.trans hh))).trans
      (small _ ((deg _).symm.le.trans (((mem_filter.mp hb).2).le.trans hh))).symm

def pocket : Finset V := {3, 5, 6, 12, 14, 15}

def around : Finset V :=
  univ.filter (fun x : V => ∃ y ∈ univ.filter (fun y : V => G.degree y = 2), G.Adj x y)

set_option maxHeartbeats 800000 in
theorem around_subset : around ⊆ pocket := by
  have test : ∀ x y : V, (row y).card = 2 → y ∈ row x → x ∈ pocket := by decide +kernel
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (mem_filter.mp hx).2
  exact test x y ((deg y).symm.trans (mem_filter.mp hy).2) hxy

theorem independent : ∀ x y : V, x ∈ pocket → y ∈ pocket → ¬G.Adj x y := by
  decide +kernel

end OddFans392


namespace OddFans392
open SimpleGraph Finset

theorem meet {M : G.Subgraph} (hm : M.IsMatching)
    {e f : Sym2 V} (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) {x : V}
    (hx : x ∈ e) (hy : x ∈ f) : e = f := by
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hy
  rw [hm.eq_of_adj_left (Subgraph.mem_edgeSet.mp he) (Subgraph.mem_edgeSet.mp hf)]

theorem within {M : G.Subgraph} (hm : M.IsMatching) (U : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ M.edgeSet) (hU : ∀ e ∈ E, e.toFinset ⊆ U) :
    E.card * 2 ≤ U.card := by
  have hd : (E : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hne
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      hne (meet hm (hE e he) (hE f hf) (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy))
  have two (e : Sym2 V) (he : e ∈ E) : e.toFinset.card = 2 := by
    apply Sym2.card_toFinset_of_not_isDiag
    have h := hE e he
    clear he
    induction e using Sym2.ind with
    | _ u v => exact fun hh => (Subgraph.mem_edgeSet.mp h).ne (Sym2.mk_isDiag_iff.mp hh)
  have hsub : E.biUnion Sym2.toFinset ⊆ U := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact hU e he hxe
  have he := card_le_card hsub
  rw [card_biUnion hd, sum_congr rfl two, sum_const, smul_eq_mul] at he
  exact he

def firstFan : Finset V := {2,3,4,5,6,7,8,9,10}
def secondFan : Finset V := {11,12,13,14,15,16,17,18,19}

set_option maxHeartbeats 800000 in
theorem endpoints : ∀ x y : V, G.Adj x y →
    x = 0 ∨ y = 0 ∨ x ∈ firstFan ∧ y ∈ firstFan ∨ x ∈ secondFan ∧ y ∈ secondFan := by
  decide +kernel

theorem bound_edges (M : G.Subgraph) (hm : M.IsMatching) : M.edgeSet.ncard ≤ 9 := by
  classical
  let E := M.edgeSet.toFinset
  let F (U : Finset V) := E.filter fun e => e.toFinset ⊆ U
  let H := E.filter fun e => (0 : V) ∈ e
  have hE : ∀ e ∈ E, e ∈ M.edgeSet := fun e he => Set.mem_toFinset.mp he
  have hF (U : Finset V) : (F U).card * 2 ≤ U.card :=
    within hm U _ (fun e he => hE e (mem_filter.mp he).1) (fun _ he => (mem_filter.mp he).2)
  have hH : H.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact meet hm (hE a (mem_filter.mp ha).1) (hE b (mem_filter.mp hb).1)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have split : E ⊆ H ∪ F firstFan ∪ F secondFan := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      have hxy := endpoints x y (Subgraph.mem_edgeSet.mp (hE _ he)).adj_sub
      have put (U : Finset V) (h : x ∈ U ∧ y ∈ U) : s(x,y) ∈ F U := by
        refine mem_filter.mpr ⟨he, ?_⟩
        intro z hz
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl
        · exact h.1
        · exact h.2
      rcases hxy with h | h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨he, Sym2.mem_iff.mpr (.inl h.symm)⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨he, Sym2.mem_iff.mpr (.inr h.symm)⟩))
      · exact mem_union_left _ (mem_union_right _ (put _ h))
      · exact mem_union_right _ (put _ h)
  have h1 := hF firstFan
  have h2 := hF secondFan
  rw [show firstFan.card = 9 by decide] at h1
  rw [show secondFan.card = 9 by decide] at h2
  rw [Set.ncard_eq_toFinset_card']
  change E.card ≤ 9
  have := (card_le_card split).trans (card_union_le _ _)
  have := (card_union_le H (F firstFan))
  omega

noncomputable def cap (S : Finset V) := sSup {k : ℕ | ∃ M : G.Subgraph,
        M.IsMatching ∧ M.verts ⊆ (S : Set V) ∧ M.edgeSet.ncard = k}

theorem global : cap univ ≤ 9 := by
  apply csSup_le'
  rintro _ ⟨M, hm, _, rfl⟩
  exact bound_edges M hm

theorem local_zero : cap around ≤ 0 := by
  apply csSup_le'
  rintro _ ⟨M, _, hs, rfl⟩
  have he : M.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      have hxy := Subgraph.mem_edgeSet.mp h
      exact independent x y (around_subset (hs hxy.fst_mem))
        (around_subset (hs hxy.snd_mem)) hxy.adj_sub
  simp [he]

end OddFans392


namespace OddFans392
open SimpleGraph Finset

/- i,j,k subdivide a core edge u-v; the other four core vertices come
   in pairs p,q and r,s. Even with the hub paid for, the branch costs five. -/
theorem branch_price (i j k u v p q r s : ℕ)
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (ci : i = 1 ∨ 2 ≤ j + u)
    (ck : k = 1 ∨ 2 ≤ j + v)
    (cu : u = 1 ∨ 2 ≤ i + (r + s))
    (cv : v = 1 ∨ 2 ≤ k + (p + q))
    (cp : p = 1 ∨ 2 ≤ v + (r + s))
    (cq : q = 1 ∨ 2 ≤ v + (r + s))
    (cr : r = 1 ∨ 2 ≤ u + (p + q))
    (cs : s = 1 ∨ 2 ≤ u + (p + q)) :
    5 ≤ i + j + k + u + v + p + q + r + s := by
  have l : p + q = 2 ∨ 2 ≤ v + (r + s) := by
    exact cp.elim (fun pt => cq.imp_left (fun qt => by rw [pt, qt])) Or.inr
  clear cp cq
  have t : r + s = 2 ∨ 2 ≤ u + (p + q) := by
    exact cr.elim (fun rt => cs.imp_left (fun st => by rw [rt, st])) Or.inr
  clear cr cs
  have b : 2 ≤ p + q + r + s := by
    clear ci ck cu cv
    omega
  have c : 3 ≤ u + v + p + q + r + s := by
    clear ci ck
    omega
  clear l t cu cv
  omega

noncomputable def cost := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
  ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}

set_option maxHeartbeats 1000000 in
theorem lower : 11 ≤ cost := by
  classical
  have nonempty : {k : ℕ | ∃ D : Finset V, D.card = k ∧
      ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}.Nonempty :=
    ⟨_, univ, rfl, fun _ hv => False.elim (hv (mem_univ _))⟩
  obtain ⟨D, hcard, hdom⟩ := Nat.sInf_mem nonempty
  change D.card = cost at hcard
  let f := fun v : V => if v ∈ D then 1 else 0
  have le (v : V) : f v ≤ 1 := by simp [f]; split <;> decide
  have paid (v : V) : f v = 1 ∨ 2 ≤ ∑ w ∈ row v, f w := by
    by_cases hv : v ∈ D
    · left; simp [f, hv]
    right
    have he : D.filter (G.Adj v) = (row v).filter fun w => w ∈ D := by
      ext w
      exact mem_filter.trans (and_comm.trans mem_filter.symm)
    have hh := hdom v hv
    rw [he, card_filter] at hh
    exact hh
  have d1 := paid 1
  rw [show row 1 = {0} by decide, sum_singleton] at d1
  have d2 := paid 2
  rw [show row 2 = {3, 5} by decide, sum_insert (by decide), sum_singleton] at d2
  have d4 := paid 4
  rw [show row 4 = {3, 6} by decide, sum_insert (by decide), sum_singleton] at d4
  have d5 := paid 5
  rw [show row 5 = {2, 9, 10} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d5
  have d6 := paid 6
  rw [show row 6 = {4, 7, 8} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d6
  have d7 := paid 7
  rw [show row 7 = {6, 9, 10} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d7
  have d8 := paid 8
  rw [show row 8 = {6, 9, 10} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d8
  have d9 := paid 9
  rw [show row 9 = {5, 7, 8} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d9
  have d10 := paid 10
  rw [show row 10 = {5, 7, 8} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d10
  have d11 := paid 11
  rw [show row 11 = {12, 14} by decide, sum_insert (by decide), sum_singleton] at d11
  have d13 := paid 13
  rw [show row 13 = {12, 15} by decide, sum_insert (by decide), sum_singleton] at d13
  have d14 := paid 14
  rw [show row 14 = {11, 18, 19} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d14
  have d15 := paid 15
  rw [show row 15 = {13, 16, 17} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d15
  have d16 := paid 16
  rw [show row 16 = {15, 18, 19} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d16
  have d17 := paid 17
  rw [show row 17 = {15, 18, 19} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d17
  have d18 := paid 18
  rw [show row 18 = {14, 16, 17} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d18
  have d19 := paid 19
  rw [show row 19 = {14, 16, 17} by decide, sum_insert (by decide), sum_insert (by decide), sum_singleton] at d19
  have one := le 0
  have bill2 := branch_price (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10)
    (le 2) (le 3) (le 4) (le 5) (le 6)
    d2 d4 d5 d6 d7 d8 d9 d10
  have bill11 := branch_price (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17) (f 18) (f 19)
    (le 11) (le 12) (le 13) (le 14) (le 15)
    d11 d13 d14 d15 d16 d17 d18 d19
  have account : D.card = ∑ v : V, f v := by
    have h : (univ.filter fun v : V => v ∈ D) = D := by ext; simp
    exact (congrArg Finset.card h.symm).trans (card_filter (fun v : V => v ∈ D) univ)
  rw [show (univ : Finset V) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} by decide +kernel,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), 
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), 
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), 
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), 
    sum_singleton] at account
  clear d2 d4 d5 d6 d7 d8 d9 d10 d11 d13 d14 d15 d16 d17 d18 d19
  omega
end OddFans392

open OddFans392 in
theorem Conjectures.Cuts.Refutec1f925d4e964c4fa462914e7 : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let μ := fun S : Finset V => sSup {k : ℕ | ∃ M : G.Subgraph,
        M.IsMatching ∧ M.verts ⊆ (S : Set V) ∧ M.edgeSet.ncard = k}
      let N := fun S : Finset V => Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj v u)
      let A := Finset.univ.filter (fun v => G.degree v = G.minDegree)
      let B := Finset.univ.filter (fun v => G.degree v = 2)
      γ ≤ μ Finset.univ + μ (N B) + A.card) := by
  intro claim
  have h := claim V G linked (by decide)
  change cost ≤ cap Finset.univ + cap around +
    (Finset.univ.filter (fun v : V => G.degree v = G.minDegree)).card at h
  have a := OddFans392.global
  have b := local_zero
  have c := least
  have d := OddFans392.lower
  exact Nat.not_succ_le_self 10 (d.trans (h.trans (Nat.add_le_add (Nat.add_le_add a b) c)))
