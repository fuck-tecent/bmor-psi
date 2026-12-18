import Mathlib

/-!
# Refutation of Written on the Wall II — Conjecture 392f

Adapted from the public formal proof archived at
<https://doi.org/10.5281/zenodo.25135516>.
-/

namespace DoubleDom392

open SimpleGraph

/-! ### Explicit 31-vertex Counterexample `cexG` -/

/-- Local adjacency inside a 9-vertex block `C₉`:
`0 = z`, `1 = w₁`, `2 = w₂`, `3 = u₁`, `4 = u₂`, `5 = a₁`, `6 = a₂`, `7 = b₁`, `8 = b₂`. -/
def blockAdj (a b : ℕ) : Bool :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  (x == 0 && (y == 1 || y == 2)) ||
  (x == 1 && y == 3) ||
  (x == 2 && y == 4) ||
  (x == 3 && (y == 5 || y == 6)) ||
  (x == 4 && (y == 7 || y == 8)) ||
  ((x == 5 || x == 6) && (y == 7 || y == 8))

/-- Adjacency predicate for the 31-vertex counterexample `cexG`. -/
def cexAdjBool (u v : Fin 31) : Bool :=
  let (x, y) := if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val)
  (x == 0 && y == 2) ||
  (x == 1 && y == 3) ||
  ((x == 2 || x == 3) && (y == 4 || y == 13 || y == 22)) ||
  (4 ≤ x && y ≤ 12 && blockAdj (x - 4) (y - 4)) ||
  (13 ≤ x && y ≤ 21 && blockAdj (x - 13) (y - 13)) ||
  (22 ≤ x && y ≤ 30 && blockAdj (x - 22) (y - 22))

lemma cexAdjBool_symm : ∀ u v : Fin 31, cexAdjBool u v = cexAdjBool v u := by
  decide

lemma cexAdjBool_loopless : ∀ u : Fin 31, cexAdjBool u u = false := by
  decide

/-- The explicit 31-vertex simple graph refuting WOWII Conjecture 392f. -/
def cexG : SimpleGraph (Fin 31) where
  Adj u v := cexAdjBool u v = true
  symm := ⟨fun u v h => by rw [cexAdjBool_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [cexAdjBool_loopless] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel cexG.Adj := fun u v => inferInstanceAs (Decidable (cexAdjBool u v = true))

/-! ### Connectivity of `cexG` -/

private lemma reach_block (z w1 w2 u1 u2 a1 a2 b1 b2 : Fin 31)
    (h2z : cexG.Adj 2 z) (hzw1 : cexG.Adj z w1) (hzw2 : cexG.Adj z w2)
    (hw1u1 : cexG.Adj w1 u1) (hw2u2 : cexG.Adj w2 u2)
    (hu1a1 : cexG.Adj u1 a1) (hu1a2 : cexG.Adj u1 a2)
    (hu2b1 : cexG.Adj u2 b1) (hu2b2 : cexG.Adj u2 b2)
    (v : Fin 31) (hv : v ∈ ({z, w1, w2, u1, u2, a1, a2, b1, b2} : Finset (Fin 31))) :
    cexG.Reachable 2 v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2z.reachable
  · exact h2z.reachable.trans hzw1.reachable
  · exact h2z.reachable.trans hzw2.reachable
  · exact (h2z.reachable.trans hzw1.reachable).trans hw1u1.reachable
  · exact (h2z.reachable.trans hzw2.reachable).trans hw2u2.reachable
  · exact ((h2z.reachable.trans hzw1.reachable).trans hw1u1.reachable).trans hu1a1.reachable
  · exact ((h2z.reachable.trans hzw1.reachable).trans hw1u1.reachable).trans hu1a2.reachable
  · exact ((h2z.reachable.trans hzw2.reachable).trans hw2u2.reachable).trans hu2b1.reachable
  · exact ((h2z.reachable.trans hzw2.reachable).trans hw2u2.reachable).trans hu2b2.reachable

lemma cexG_connected : cexG.Connected := by
  refine Connected.mk ?_
  intro u v
  suffices hall : ∀ w : Fin 31, cexG.Reachable 2 w from (hall u).symm.trans (hall v)
  have hcov : ∀ w : Fin 31,
      w ∈ ({0, 1, 2, 3} : Finset (Fin 31)) ∨
      w ∈ ({4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 31)) ∨
      w ∈ ({13, 14, 15, 16, 17, 18, 19, 20, 21} : Finset (Fin 31)) ∨
      w ∈ ({22, 23, 24, 25, 26, 27, 28, 29, 30} : Finset (Fin 31)) := by
    decide
  intro w
  rcases hcov w with hbase | hb0 | hb1 | hb2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hbase
    rcases hbase with rfl | rfl | rfl | rfl
    · exact (show cexG.Adj 2 0 by decide).reachable
    · exact ((show cexG.Adj 2 4 by decide).reachable.trans
        (show cexG.Adj 4 3 by decide).reachable).trans (show cexG.Adj 3 1 by decide).reachable
    · exact Reachable.refl 2
    · exact (show cexG.Adj 2 4 by decide).reachable.trans (show cexG.Adj 4 3 by decide).reachable
  · exact reach_block 4 5 6 7 8 9 10 11 12
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) w hb0
  · exact reach_block 13 14 15 16 17 18 19 20 21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) w hb1
  · exact reach_block 22 23 24 25 26 27 28 29 30
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) w hb2

/-! ### Exact Evaluation of `minDegree`, `X`, and `μ(cexG[N(A₂)])` -/

lemma cexG_minDegree : cexG.minDegree = 1 := by
  apply le_antisymm
  · calc cexG.minDegree ≤ cexG.degree 0 := cexG.minDegree_le_degree 0
      _ = 1 := by decide
  · obtain ⟨v, hv⟩ := cexG.exists_minimal_degree_vertex
    rw [hv]
    have hge : ∀ w : Fin 31, 1 ≤ cexG.degree w := by decide
    exact hge v

def NAdef : Finset (Fin 31) :=
  Finset.univ.filter (fun w : Fin 31 =>
    ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = cexG.minDegree),
      cexG.Adj w u)

def NBdef : Finset (Fin 31) :=
  Finset.univ.filter (fun v : Fin 31 =>
    ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = 2),
      cexG.Adj v u)

lemma cexG_X_card :
    (Finset.univ.filter
      (fun v : Fin 31 => (NAdef.filter (cexG.Adj v)).card = 1)).card = 2 := by
  have hNA : NAdef =
      Finset.univ.filter (fun w : Fin 31 =>
        ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = 1),
          cexG.Adj w u) := by
    dsimp only [NAdef]
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cexG_minDegree]
  have hXeq :
      (Finset.univ.filter
        (fun v : Fin 31 => (NAdef.filter (cexG.Adj v)).card = 1)).card
      = (Finset.univ.filter
        (fun v : Fin 31 =>
          ((Finset.univ.filter (fun w : Fin 31 =>
            ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = 1),
              cexG.Adj w u)).filter (cexG.Adj v)).card = 1)).card := by
    congr 1
  rw [hXeq]
  decide

lemma cexG_NA2_indep :
    ∀ u ∈ NBdef, ∀ v ∈ NBdef, ¬ cexG.Adj u v := by
  dsimp only [NBdef]
  decide

lemma nat_sSup_le_of_forall {S : Set ℕ} {m : ℕ} (h : ∀ a ∈ S, a ≤ m) :
    sSup S ≤ m := by
  classical
  have hbdd : ∃ n, ∀ a ∈ S, a ≤ n := ⟨m, h⟩
  rw [Nat.sSup_def hbdd]
  exact Nat.find_min' hbdd h

lemma cexG_mu_NA2_le_zero :
    sSup {k : ℕ | ∃ M : cexG.Subgraph, M.IsMatching ∧
      M.verts ⊆ (NBdef : Set (Fin 31)) ∧
      M.edgeSet.ncard = k} ≤ 0 := by
  apply nat_sSup_le_of_forall
  rintro k ⟨M, hM, hsub, hk⟩
  rw [← hk]
  have hemp : M.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : M.Adj x y := he
      have hxN : x ∈ NBdef := hsub hadj.fst_mem
      have hyN : y ∈ NBdef := hsub hadj.snd_mem
      exact cexG_NA2_indep x hxN y hyN (M.adj_sub hadj)
  simp [hemp]

/-! ### Matching Upper Bound: `μ(cexG) ≤ 14` -/

private lemma matching_incident_card_le_one {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} {M : Subgraph H} (hM : M.IsMatching) [Fintype ↥M.edgeSet] (v : β) :
    (M.edgeSet.toFinset.filter (fun e => v ∈ e)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter, Set.mem_toFinset] at he₁ he₂
  obtain ⟨y₁, rfl⟩ := Sym2.mem_iff_exists.mp he₁.2
  obtain ⟨y₂, rfl⟩ := Sym2.mem_iff_exists.mp he₂.2
  rw [Subgraph.mem_edgeSet] at he₁ he₂
  rw [(hM he₁.1.fst_mem).unique he₁.1 he₂.1]

private lemma matching_subset_card_bound {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} {M : Subgraph H} (hM : M.IsMatching) [Fintype ↥M.edgeSet]
    (E : Finset (Sym2 β)) (hE : E ⊆ M.edgeSet.toFinset)
    (S : Finset β) (hS : ∀ e ∈ E, e.toFinset ⊆ S) :
    2 * E.card ≤ S.card := by
  have hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e.toFinset f.toFinset := by
    intro e he f hf hef
    have he' := Set.mem_toFinset.mp (hE he)
    have hf' := Set.mem_toFinset.mp (hE hf)
    rw [Finset.disjoint_left]
    intro x hxe hxf
    rw [Sym2.mem_toFinset] at hxe hxf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    rw [Subgraph.mem_edgeSet] at he' hf'
    exact hef (by rw [(hM he'.fst_mem).unique he' hf'])
  have hcard2 : ∀ e ∈ E, e.toFinset.card = 2 := by
    intro e he
    have he' := Set.mem_toFinset.mp (hE he)
    exact Sym2.card_toFinset_of_not_isDiag e (H.not_isDiag_of_mem_edgeSet (M.edgeSet_subset he'))
  calc 2 * E.card
      = ∑ e ∈ E, e.toFinset.card := by
        rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]; omega
    _ = (E.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr hS)

private lemma cexG_adj_partition : ∀ x y : Fin 31, cexG.Adj x y →
    (x = 2 ∨ y = 2 ∨ x = 3 ∨ y = 3) ∨
    (4 ≤ x.val ∧ x.val ≤ 12 ∧ 4 ≤ y.val ∧ y.val ≤ 12) ∨
    (13 ≤ x.val ∧ x.val ≤ 21 ∧ 13 ≤ y.val ∧ y.val ≤ 21) ∨
    (22 ≤ x.val ∧ x.val ≤ 30 ∧ 22 ≤ y.val ∧ y.val ≤ 30) := by
  decide

private lemma cexG_matching_edges_le (M : cexG.Subgraph) (hM : M.IsMatching)
    [Fintype ↥M.edgeSet] : M.edgeSet.toFinset.card ≤ 14 := by
  classical
  let E := M.edgeSet.toFinset
  change E.card ≤ 14
  let E2 := E.filter (fun e => (2 : Fin 31) ∈ e)
  let E3 := E.filter (fun e => (3 : Fin 31) ∈ e)
  let B0 : Finset (Fin 31) := Finset.univ.filter (fun v => 4 ≤ v.val ∧ v.val ≤ 12)
  let B1 : Finset (Fin 31) := Finset.univ.filter (fun v => 13 ≤ v.val ∧ v.val ≤ 21)
  let B2 : Finset (Fin 31) := Finset.univ.filter (fun v => 22 ≤ v.val ∧ v.val ≤ 30)
  let EB0 := E.filter (fun e => e.toFinset ⊆ B0)
  let EB1 := E.filter (fun e => e.toFinset ⊆ B1)
  let EB2 := E.filter (fun e => e.toFinset ⊆ B2)
  have hcov : E ⊆ E2 ∪ E3 ∪ EB0 ∪ EB1 ∪ EB2 := by
    intro e he
    have hadj_e : e ∈ cexG.edgeSet := M.edgeSet_subset (Set.mem_toFinset.mp he)
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : cexG.Adj x y := hadj_e
      rcases cexG_adj_partition x y hadj with (rfl | rfl | rfl | rfl) | h0 | h1 | h2
      · simp only [Finset.mem_union, E2, Finset.mem_filter]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨he, by simp⟩)))
      · simp only [Finset.mem_union, E2, Finset.mem_filter]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨he, by simp⟩)))
      · simp only [Finset.mem_union, E3, Finset.mem_filter]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨he, by simp⟩)))
      · simp only [Finset.mem_union, E3, Finset.mem_filter]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨he, by simp⟩)))
      · simp only [Finset.mem_union, EB0, Finset.mem_filter]
        refine Or.inl (Or.inl (Or.inr ⟨he, ?_⟩))
        intro v hv
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hv
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with rfl | rfl <;> omega
      · simp only [Finset.mem_union, EB1, Finset.mem_filter]
        refine Or.inl (Or.inr ⟨he, ?_⟩)
        intro v hv
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hv
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with rfl | rfl <;> omega
      · simp only [Finset.mem_union, EB2, Finset.mem_filter]
        refine Or.inr ⟨he, ?_⟩
        intro v hv
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hv
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with rfl | rfl <;> omega
  have hE2 : E2.card ≤ 1 := matching_incident_card_le_one hM 2
  have hE3 : E3.card ≤ 1 := matching_incident_card_le_one hM 3
  have hB0_card : B0.card = 9 := by decide
  have hB1_card : B1.card = 9 := by decide
  have hB2_card : B2.card = 9 := by decide
  have hEB0 : EB0.card ≤ 4 := by
    have := matching_subset_card_bound hM EB0 (Finset.filter_subset _ _) B0
      (fun e he => (Finset.mem_filter.mp he).2)
    omega
  have hEB1 : EB1.card ≤ 4 := by
    have := matching_subset_card_bound hM EB1 (Finset.filter_subset _ _) B1
      (fun e he => (Finset.mem_filter.mp he).2)
    omega
  have hEB2 : EB2.card ≤ 4 := by
    have := matching_subset_card_bound hM EB2 (Finset.filter_subset _ _) B2
      (fun e he => (Finset.mem_filter.mp he).2)
    omega
  calc E.card ≤ (E2 ∪ E3 ∪ EB0 ∪ EB1 ∪ EB2).card := Finset.card_le_card hcov
    _ ≤ (E2 ∪ E3 ∪ EB0 ∪ EB1).card + EB2.card := Finset.card_union_le _ _
    _ ≤ (E2 ∪ E3 ∪ EB0).card + EB1.card + EB2.card := by
      have := Finset.card_union_le (E2 ∪ E3 ∪ EB0) EB1; omega
    _ ≤ (E2 ∪ E3).card + EB0.card + EB1.card + EB2.card := by
      have := Finset.card_union_le (E2 ∪ E3) EB0; omega
    _ ≤ E2.card + E3.card + EB0.card + EB1.card + EB2.card := by
      have := Finset.card_union_le E2 E3; omega
    _ ≤ 14 := by omega

lemma cexG_mu_univ_le :
    sSup {k : ℕ | ∃ M : cexG.Subgraph, M.IsMatching ∧
      M.verts ⊆ (Finset.univ : Finset (Fin 31)) ∧ M.edgeSet.ncard = k} ≤ 14 := by
  classical
  apply nat_sSup_le_of_forall
  rintro k ⟨M, hM, -, hk⟩
  rw [← hk]
  rw [Set.ncard_eq_toFinset_card']
  exact cexG_matching_edges_le M hM

/-! ### 2-Domination Lower Bound: `17 ≤ γ₂(cexG)` -/

private lemma card_filter_adj_eq_inter {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph β) [DecidableRel G.Adj] (D : Finset β) (v : β) :
    D.filter (G.Adj v) = D ∩ Finset.univ.filter (G.Adj v) := by
  ext x; simp

/-- Pure arithmetic lemma for the 9 boolean indicators of a `C₉` block:
if the 8 non-hub vertices satisfy their 2-domination constraints, at least 5 of the 9 are `1`. -/
private lemma block_bool_ge_five (bz bw1 bw2 bu1 bu2 ba1 ba2 bb1 bb2 : ℕ)
    (hz : bz ≤ 1) (hw1 : bw1 ≤ 1) (hw2 : bw2 ≤ 1) (hu1 : bu1 ≤ 1) (hu2 : bu2 ≤ 1)
    (ha1 : ba1 ≤ 1) (ha2 : ba2 ≤ 1) (hb1 : bb1 ≤ 1) (hb2 : bb2 ≤ 1)
    (cw1 : bw1 = 1 ∨ 2 ≤ bz + bu1)
    (cw2 : bw2 = 1 ∨ 2 ≤ bz + bu2)
    (cu1 : bu1 = 1 ∨ 2 ≤ bw1 + ba1 + ba2)
    (cu2 : bu2 = 1 ∨ 2 ≤ bw2 + bb1 + bb2)
    (ca1 : ba1 = 1 ∨ 2 ≤ bu1 + bb1 + bb2)
    (ca2 : ba2 = 1 ∨ 2 ≤ bu1 + bb1 + bb2)
    (cb1 : bb1 = 1 ∨ 2 ≤ bu2 + ba1 + ba2)
    (cb2 : bb2 = 1 ∨ 2 ≤ bu2 + ba1 + ba2) :
    5 ≤ bz + bw1 + bw2 + bu1 + bu2 + ba1 + ba2 + bb1 + bb2 := by
  by_cases hzv : bz = 0
  · -- Case 1: z ∉ D forces w1 = 1 and w2 = 1; core K = {u1, u2, a1, a2, b1, b2} needs ≥ 3
    have h1 : bw1 = 1 := by rcases cw1 with h | h <;> omega
    have h2 : bw2 = 1 := by rcases cw2 with h | h <;> omega
    have hp1 : 1 ≤ bu1 + ba1 + ba2 := by rcases cu1 with h | h <;> omega
    have hp2 : 1 ≤ bu2 + bb1 + bb2 := by rcases cu2 with h | h <;> omega
    by_cases hsum : bu1 + ba1 + ba2 ≥ 2 ∨ bu2 + bb1 + bb2 ≥ 2
    · omega
    · have heq1 : bu1 + ba1 + ba2 = 1 := by omega
      have heq2 : bu2 + bb1 + bb2 = 1 := by omega
      -- If ba1 = 1 then ba2 = 0 and bu1 = 0, so ca2 forces bb1 + bb2 ≥ 2, contradiction!
      have ha10 : ba1 = 0 := by
        by_contra hne
        have : ba1 = 1 := by omega
        have : bu1 = 0 := by omega
        have : ba2 = 0 := by omega
        rcases ca2 with h | h <;> omega
      have ha20 : ba2 = 0 := by
        by_contra hne
        have : ba2 = 1 := by omega
        have : bu1 = 0 := by omega
        rcases ca1 with h | h <;> omega
      have hb10 : bb1 = 0 := by
        by_contra hne
        have : bb1 = 1 := by omega
        have : bu2 = 0 := by omega
        have : bb2 = 0 := by omega
        rcases cb2 with h | h <;> omega
      have hb20 : bb2 = 0 := by
        by_contra hne
        have : bb2 = 1 := by omega
        have : bu2 = 0 := by omega
        rcases cb1 with h | h <;> omega
      -- Now bu1 = 1, bu2 = 1, ba1 = ba2 = bb1 = bb2 = 0: violates ca1!
      rcases ca1 with h | h <;> omega
  · -- Case 2: z ∈ D (bz = 1)
    have hq1 : 1 ≤ bw1 + bu1 := by rcases cw1 with h | h <;> omega
    have hq2 : 1 ≤ bw2 + bu2 := by rcases cw2 with h | h <;> omega
    by_cases hr : 2 ≤ ba1 + ba2 + bb1 + bb2
    · omega
    · -- At most 1 among {a1, a2, b1, b2} is in D
      by_cases hbb : bb1 + bb2 = 0
      · -- At least one of ba1, ba2 is 0; it violates ca1 or ca2!
        by_cases hba1 : ba1 = 0
        · rcases ca1 with h | h <;> omega
        · have : ba2 = 0 := by omega
          rcases ca2 with h | h <;> omega
      · -- bb1 + bb2 = 1, so ba1 + ba2 = 0; at least one of bb1, bb2 is 0; violates cb1 or cb2!
        have : ba1 + ba2 = 0 := by omega
        by_cases hbb1 : bb1 = 0
        · rcases cb1 with h | h <;> omega
        · have : bb2 = 0 := by omega
          rcases cb2 with h | h <;> omega

/-- Core 9-vertex block lower bound: every 2-dominating set `D` of `cexG` contains
at least `5` vertices from each `C₉` block, regardless of domination at `z` from outside. -/
private lemma block_dom_ge_five (D : Finset (Fin 31))
    (hD : ∀ v : Fin 31, v ∉ D → 2 ≤ (D.filter (cexG.Adj v)).card)
    (z w1 w2 u1 u2 a1 a2 b1 b2 : Fin 31)
    (hnd : ([z, w1, w2, u1, u2, a1, a2, b1, b2] : List (Fin 31)).Nodup)
    (hw1 : Finset.univ.filter (cexG.Adj w1) = {z, u1})
    (hw2 : Finset.univ.filter (cexG.Adj w2) = {z, u2})
    (hu1 : Finset.univ.filter (cexG.Adj u1) = {w1, a1, a2})
    (hu2 : Finset.univ.filter (cexG.Adj u2) = {w2, b1, b2})
    (ha1 : Finset.univ.filter (cexG.Adj a1) = {u1, b1, b2})
    (ha2 : Finset.univ.filter (cexG.Adj a2) = {u1, b1, b2})
    (hb1 : Finset.univ.filter (cexG.Adj b1) = {u2, a1, a2})
    (hb2 : Finset.univ.filter (cexG.Adj b2) = {u2, a1, a2}) :
    5 ≤ (D ∩ {z, w1, w2, u1, u2, a1, a2, b1, b2}).card := by
  let f : Fin 31 → ℕ := fun x => if x ∈ D then 1 else 0
  have hf_le : ∀ x, f x ≤ 1 := fun x => by dsimp [f]; split_ifs <;> omega
  have hsum :
      (D ∩ {z, w1, w2, u1, u2, a1, a2, b1, b2}).card =
        f z + f w1 + f w2 + f u1 + f u2 + f a1 + f a2 + f b1 + f b2 := by
    let L : List (Fin 31) := [z, w1, w2, u1, u2, a1, a2, b1, b2]
    have hLset : L.toFinset = {z, w1, w2, u1, u2, a1, a2, b1, b2} := by simp [L]
    have hc : (D ∩ L.toFinset).card = (L.map f).sum := by
      rw [Finset.inter_comm]
      have : (L.toFinset ∩ D).card = ∑ x ∈ L.toFinset, f x := by
        simp [f]
      rw [this, List.sum_toFinset _ hnd]
    rw [← hLset, hc]
    simp [L]; omega
  have dom2 : ∀ v : Fin 31, ∀ S : Finset (Fin 31),
      Finset.univ.filter (cexG.Adj v) = S → v ∉ D → 2 ≤ (D ∩ S).card := by
    intro v S hS hv
    have := hD v hv
    rwa [card_filter_adj_eq_inter, hS] at this
  have le2 : ∀ x y : Fin 31, (D ∩ {x, y}).card ≤ f x + f y := by
    intro x y
    calc (D ∩ {x, y}).card
        = ((D ∩ {x}) ∪ (D ∩ {y})).card := by congr 1; ext t; simp [and_or_left]
      _ ≤ (D ∩ {x}).card + (D ∩ {y}).card := Finset.card_union_le _ _
      _ ≤ f x + f y := by
        dsimp [f]
        have hx : (D ∩ {x}).card ≤ if x ∈ D then 1 else 0 := by by_cases h : x ∈ D <;> simp [h]
        have hy : (D ∩ {y}).card ≤ if y ∈ D then 1 else 0 := by by_cases h : y ∈ D <;> simp [h]
        omega
  have le3 : ∀ x y t : Fin 31, (D ∩ {x, y, t}).card ≤ f x + f y + f t := by
    intro x y t
    calc (D ∩ {x, y, t}).card
        = ((D ∩ {x}) ∪ (D ∩ {y, t})).card := by congr 1; ext q; simp [and_or_left]
      _ ≤ (D ∩ {x}).card + (D ∩ {y, t}).card := Finset.card_union_le _ _
      _ ≤ f x + (f y + f t) := by
        have h2 := le2 y t
        have h1 : (D ∩ {x}).card ≤ f x := by dsimp [f]; by_cases h : x ∈ D <;> simp [h]
        omega
      _ = _ := by omega
  have mk2 : ∀ v x y : Fin 31, Finset.univ.filter (cexG.Adj v) = {x, y} →
      f v = 1 ∨ 2 ≤ f x + f y := by
    intro v x y hS
    by_cases hv : v ∈ D
    · exact Or.inl (by simp [f, hv])
    · exact Or.inr (le_trans (dom2 v _ hS hv) (le2 x y))
  have mk3 : ∀ v x y t : Fin 31, Finset.univ.filter (cexG.Adj v) = {x, y, t} →
      f v = 1 ∨ 2 ≤ f x + f y + f t := by
    intro v x y t hS
    by_cases hv : v ∈ D
    · exact Or.inl (by simp [f, hv])
    · exact Or.inr (le_trans (dom2 v _ hS hv) (le3 x y t))
  rw [hsum]
  exact block_bool_ge_five (f z) (f w1) (f w2) (f u1) (f u2) (f a1) (f a2) (f b1) (f b2)
    (hf_le z) (hf_le w1) (hf_le w2) (hf_le u1) (hf_le u2)
    (hf_le a1) (hf_le a2) (hf_le b1) (hf_le b2)
    (mk2 w1 z u1 hw1) (mk2 w2 z u2 hw2)
    (mk3 u1 w1 a1 a2 hu1) (mk3 u2 w2 b1 b2 hu2)
    (mk3 a1 u1 b1 b2 ha1) (mk3 a2 u1 b1 b2 ha2)
    (mk3 b1 u2 a1 a2 hb1) (mk3 b2 u2 a1 a2 hb2)

lemma cexG_gamma_ge :
    17 ≤ sInf {k : ℕ | ∃ D : Finset (Fin 31), D.card = k ∧
      ∀ v : Fin 31, v ∉ D → 2 ≤ (D.filter (cexG.Adj v)).card} := by
  apply le_csInf
  · exact ⟨Fintype.card (Fin 31), Finset.univ, Finset.card_univ, by simp⟩
  rintro k ⟨D, hDcard, hD⟩
  rw [← hDcard]
  have h0 : (0 : Fin 31) ∈ D := by
    by_contra h0
    have h2 := hD 0 h0
    have hle : (D.filter (cexG.Adj 0)).card ≤ (Finset.univ.filter (cexG.Adj 0)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hc : (Finset.univ.filter (cexG.Adj 0)).card = 1 := by decide
    omega
  have h1 : (1 : Fin 31) ∈ D := by
    by_contra h1
    have h2 := hD 1 h1
    have hle : (D.filter (cexG.Adj 1)).card ≤ (Finset.univ.filter (cexG.Adj 1)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hc : (Finset.univ.filter (cexG.Adj 1)).card = 1 := by decide
    omega
  let B0 : Finset (Fin 31) := {4, 5, 6, 7, 8, 9, 10, 11, 12}
  let B1 : Finset (Fin 31) := {13, 14, 15, 16, 17, 18, 19, 20, 21}
  let B2 : Finset (Fin 31) := {22, 23, 24, 25, 26, 27, 28, 29, 30}
  have hB0 : 5 ≤ (D ∩ B0).card :=
    block_dom_ge_five D hD 4 5 6 7 8 9 10 11 12
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hB1 : 5 ≤ (D ∩ B1).card :=
    block_dom_ge_five D hD 13 14 15 16 17 18 19 20 21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hB2 : 5 ≤ (D ∩ B2).card :=
    block_dom_ge_five D hD 22 23 24 25 26 27 28 29 30
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hL : 2 ≤ (D ∩ ({0, 1} : Finset (Fin 31))).card := by
    have : ({0, 1} : Finset (Fin 31)) ⊆ D ∩ {0, 1} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [h0, h1]
    calc 2 = ({0, 1} : Finset (Fin 31)).card := by decide
      _ ≤ (D ∩ {0, 1}).card := Finset.card_le_card this
  have hdisj01 : Disjoint ({0, 1} : Finset (Fin 31)) B0 := by decide
  have hdisj02 : Disjoint (({0, 1} : Finset (Fin 31)) ∪ B0) B1 := by decide
  have hdisj03 : Disjoint (({0, 1} : Finset (Fin 31)) ∪ B0 ∪ B1) B2 := by decide
  have hsub : (D ∩ {0, 1}) ∪ (D ∩ B0) ∪ (D ∩ B1) ∪ (D ∩ B2) ⊆ D := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with (((⟨hxD, _⟩ | ⟨hxD, _⟩) | ⟨hxD, _⟩) | ⟨hxD, _⟩) <;> exact hxD
  have hd1 : Disjoint (D ∩ {0, 1}) (D ∩ B0) :=
    hdisj01.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint ((D ∩ {0, 1}) ∪ (D ∩ B0)) (D ∩ B1) := by
    refine hdisj02.mono ?_ Finset.inter_subset_right
    intro x hx; simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hd3 : Disjoint ((D ∩ {0, 1}) ∪ (D ∩ B0) ∪ (D ∩ B1)) (D ∩ B2) := by
    refine hdisj03.mono ?_ Finset.inter_subset_right
    intro x hx; simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢
    rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htot := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1] at htot
  omega

end DoubleDom392

open DoubleDom392

theorem Conjectures.Cuts.Refute97c8886f0c243ff49df62c47 : ¬ (by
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
      γ ≤ μ Finset.univ + μ (N B) +
        (Finset.univ.filter (fun v => ((N A).filter (G.Adj v)).card = 1)).card) := by
  intro H
  have hle := H (Fin 31) cexG cexG_connected (by decide)
  dsimp only at hle
  letI dN : DecidablePred (fun v : Fin 31 =>
      ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = 2),
        cexG.Adj v u) :=
    fun _ => Finset.decidableExistsAndFinsetCoe
  letI dA : DecidablePred (fun w : Fin 31 =>
      ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = cexG.minDegree),
        cexG.Adj w u) :=
    fun _ => Finset.decidableExistsAndFinsetCoe
  have hNB_eq : (Finset.univ.filter (fun v : Fin 31 =>
      ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = 2),
        cexG.Adj v u)) = NBdef := by
    ext w
    simp [NBdef]
  have hNA_eq : (Finset.univ.filter (fun w : Fin 31 =>
      ∃ u ∈ Finset.univ.filter (fun x : Fin 31 => cexG.degree x = cexG.minDegree),
        cexG.Adj w u)) = NAdef := by
    ext w
    simp [NAdef]
  have hXeq :
      (Finset.univ.filter
        (fun v : Fin 31 =>
          ((Finset.univ.filter
            (fun w : Fin 31 =>
              ∃ u ∈ Finset.univ.filter
                (fun x : Fin 31 => cexG.degree x = cexG.minDegree),
                cexG.Adj w u)).filter (cexG.Adj v)).card = 1)).card
      = (Finset.univ.filter
        (fun v : Fin 31 => (NAdef.filter (cexG.Adj v)).card = 1)).card := by
    congr 1
  rw [hNB_eq, hXeq] at hle
  have hγ : 17 ≤ sInf {k : ℕ | ∃ D : Finset (Fin 31), D.card = k ∧
      ∀ v : Fin 31, v ∉ D → 2 ≤ (D.filter (cexG.Adj v)).card} :=
    cexG_gamma_ge
  have hμ1 : sSup {k : ℕ | ∃ M : cexG.Subgraph, M.IsMatching ∧
      M.verts ⊆ ((Finset.univ : Finset (Fin 31)) : Set (Fin 31)) ∧
      M.edgeSet.ncard = k} ≤ 14 := cexG_mu_univ_le
  have hμ2 : sSup {k : ℕ | ∃ M : cexG.Subgraph, M.IsMatching ∧
      M.verts ⊆ (NBdef : Set (Fin 31)) ∧
      M.edgeSet.ncard = k} ≤ 0 := cexG_mu_NA2_le_zero
  have hX : (Finset.univ.filter
      (fun v : Fin 31 => (NAdef.filter (cexG.Adj v)).card = 1)).card = 2 :=
    cexG_X_card
  omega
