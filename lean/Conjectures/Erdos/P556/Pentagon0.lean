import Mathlib
-- Adapted from @Oceanswave, Open Math Agents, dd4c89f5 (Apache-2.0).
-- Reorganized for 4.36, using a graph cover. Credits and license in P556.

namespace Erdos556C5
open SimpleGraph Finset
open scoped SimpleGraph

open SimpleGraph Finset
open scoped SimpleGraph

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma five_cycle_of_vertices {V : Type*} {G : SimpleGraph V}
    {v0 v1 v2 v3 v4 : V}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0) :
    cycleGraph 5 ⊑ G := by
  let f : Fin 5 → V := ![v0, v1, v2, v3, v4]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact False.elim ((show ¬ (cycleGraph 5).Adj _ _ from by decide) hij)
    | simpa [f, adj_comm] using e01
    | simpa [f, adj_comm] using e12
    | simpa [f, adj_comm] using e23
    | simpa [f, adj_comm] using e34
    | simpa [f, adj_comm] using e40
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

def degSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, (G.neighborFinset u ∩ S).card

def crossSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (G.neighborFinset u ∩ B).card

def edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  degSum G S / 2

def IsCliqueOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def IsIndepOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def P4FreeOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a1 ∈ S, ∀ a2 ∈ S, ∀ a3 ∈ S, ∀ a4 ∈ S,
    a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
    G.Adj a1 a2 → G.Adj a2 a3 → G.Adj a3 a4 → False

def CoversOn {V : Type*} (R B : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R.Adj u v ∨ B.Adj u v

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma degSum_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : degSum G ∅ = 0 := by
  simp [degSum]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma degSum_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {S : Finset V} (hx : x ∉ S) :
    degSum G (insert x S) = degSum G S + 2 * (G.neighborFinset x ∩ S).card := by
  unfold degSum
  rw [Finset.sum_insert hx]
  have hx_self : G.neighborFinset x ∩ insert x S = G.neighborFinset x ∩ S := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hxy, rfl | hyS⟩
      · exact False.elim (G.ne_of_adj hxy rfl)
      · exact ⟨hxy, hyS⟩
    · rintro ⟨hxy, hyS⟩
      exact ⟨hxy, Or.inr hyS⟩
  rw [hx_self]
  have hstep : ∀ u ∈ S,
      (G.neighborFinset u ∩ insert x S).card =
        (G.neighborFinset u ∩ S).card + (if G.Adj x u then 1 else 0) := by
    intro u hu
    by_cases hadj : G.Adj x u
    · rw [if_pos hadj]
      have hnot : x ∉ G.neighborFinset u ∩ S := fun h => hx (Finset.mem_inter.mp h).2
      have heq : G.neighborFinset u ∩ insert x S = insert x (G.neighborFinset u ∩ S) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨huy, rfl | hyS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huy, hyS⟩
        · rintro (rfl | ⟨huy, hyS⟩)
          · exact ⟨hadj.symm, Or.inl rfl⟩
          · exact ⟨huy, Or.inr hyS⟩
      rw [heq, Finset.card_insert_of_notMem hnot]
    · rw [if_neg hadj, add_zero]
      congr 1
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huy, rfl | hyS⟩
        · exact False.elim (hadj huy.symm)
        · exact ⟨huy, hyS⟩
      · rintro ⟨huy, hyS⟩
        exact ⟨huy, Or.inr hyS⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
  have hcnt : ∑ u ∈ S, (if G.Adj x u then 1 else 0) = (G.neighborFinset x ∩ S).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hcnt]
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma degSum_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 ∣ degSum G S := by
  induction S using Finset.induction_on with
  | empty => simp [degSum_empty]
  | @insert x S hx ih =>
    rw [degSum_insert G hx]
    rcases ih with ⟨k, hk⟩
    exact ⟨k + (G.neighborFinset x ∩ S).card, by omega⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_mul_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCount G S = degSum G S := by
  rcases degSum_even G S with ⟨k, hk⟩
  unfold edgeCount
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma edgeCount_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : edgeCount G ∅ = 0 := by
  have h := two_mul_edgeCount G ∅
  rw [degSum_empty] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma edgeCount_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} {S : Finset V} (hx : x ∉ S) :
    edgeCount G (insert x S) = edgeCount G S + (G.neighborFinset x ∩ S).card := by
  have h1 := two_mul_edgeCount G (insert x S)
  have h2 := two_mul_edgeCount G S
  have h3 := degSum_insert G hx
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma crossSum_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossSum G A B = crossSum G B A := by
  unfold crossSum
  have h1 : ∀ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    intro u _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ v ∈ B, (G.neighborFinset v ∩ A).card = ∑ u ∈ A, if G.Adj u v then 1 else 0 := by
    intro v _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma crossSum_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hAB : Disjoint A B) :
    crossSum G (A ∪ B) C = crossSum G A C + crossSum G B C := by
  unfold crossSum
  exact Finset.sum_union hAB

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma crossSum_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hBC : Disjoint B C) :
    crossSum G A (B ∪ C) = crossSum G A B + crossSum G A C := by
  rw [crossSum_comm, crossSum_union_left G hBC, crossSum_comm G B A, crossSum_comm G C A]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma inter_mono_right {V : Type*} [DecidableEq V] {A B C : Finset V} (h : B ⊆ C) :
    A ∩ B ⊆ A ∩ C :=
  fun _ hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, h (Finset.mem_inter.mp hx).2⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma inter_union_left_eq {V : Type*} [DecidableEq V] (A B C : Finset V) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  tauto

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma crossSum_mono_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hBC : B ⊆ C) :
    crossSum G A B ≤ crossSum G A C := by
  unfold crossSum
  exact Finset.sum_le_sum fun u _ =>
    Finset.card_le_card (inter_mono_right hBC)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma crossSum_mono_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hAB : A ⊆ B) :
    crossSum G A C ≤ crossSum G B C := by
  rw [crossSum_comm, crossSum_comm G B C]
  exact crossSum_mono_right G hAB

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma crossSum_le_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossSum G A B ≤ A.card * B.card := by
  unfold crossSum
  calc ∑ u ∈ A, (G.neighborFinset u ∩ B).card
      ≤ ∑ _u ∈ A, B.card :=
        Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma crossSum_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossSum G A B = 0 ↔ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  unfold crossSum
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h u hu v hv hadj
    have h0 := h u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
    exact h0 v (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj, hv⟩)
  · intro h u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hv' := Finset.mem_inter.mp hv
    exact h u hu v hv'.2 ((SimpleGraph.mem_neighborFinset G u v).mp hv'.1)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma edgeCount_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    edgeCount G (A ∪ B) = edgeCount G A + edgeCount G B + crossSum G A B := by
  have h1 := two_mul_edgeCount G (A ∪ B)
  have h2 := two_mul_edgeCount G A
  have h3 := two_mul_edgeCount G B
  have hdeg : degSum G (A ∪ B) = degSum G A + degSum G B + 2 * crossSum G A B := by
    unfold degSum
    rw [Finset.sum_union hAB]
    have hA : ∀ u ∈ A, (G.neighborFinset u ∩ (A ∪ B)).card =
        (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card := by
      intro u _
      rw [inter_union_left_eq]
      exact Finset.card_union_of_disjoint
        (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hB : ∀ u ∈ B, (G.neighborFinset u ∩ (A ∪ B)).card =
        (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card := by
      intro u _
      rw [inter_union_left_eq]
      exact Finset.card_union_of_disjoint
        (hAB.mono Finset.inter_subset_right Finset.inter_subset_right)
    rw [Finset.sum_congr rfl hA, Finset.sum_add_distrib,
        Finset.sum_congr rfl hB, Finset.sum_add_distrib]
    change degSum G A + crossSum G A B + (crossSum G B A + degSum G B) =
      degSum G A + degSum G B + 2 * crossSum G A B
    rw [crossSum_comm G B A]
    omega
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma edgeCount_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : A ⊆ B) :
    edgeCount G A ≤ edgeCount G B := by
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  have h := edgeCount_union G hdisj
  rw [hunion] at h
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma edgeCount_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCount G S = 0 ↔ IsIndepOn G S := by
  have h2 := two_mul_edgeCount G S
  unfold degSum IsIndepOn at *
  constructor
  · intro h0 u hu v hv hadj
    have hsum : ∑ x ∈ S, (G.neighborFinset x ∩ S).card = 0 := by omega
    have hu0 := (Finset.sum_eq_zero_iff.mp hsum) u hu
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hu0
    exact hu0 v (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v).mpr hadj, hv⟩)
  · intro hind
    have hsum : ∑ x ∈ S, (G.neighborFinset x ∩ S).card = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hv' := Finset.mem_inter.mp hv
      exact hind u hu v hv'.2 ((SimpleGraph.mem_neighborFinset G u v).mp hv'.1)
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_mul_edgeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCount G S ≤ S.card * (S.card - 1) := by
  rw [two_mul_edgeCount]
  unfold degSum
  calc ∑ u ∈ S, (G.neighborFinset u ∩ S).card
      ≤ ∑ u ∈ S, (S.erase u).card := by
        refine Finset.sum_le_sum fun u _ => Finset.card_le_card fun v hv => ?_
        have hv' := Finset.mem_inter.mp hv
        have huv := (SimpleGraph.mem_neighborFinset G u v).mp hv'.1
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hv'.2⟩
    _ = ∑ _u ∈ S, (S.card - 1) :=
        Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
    _ = S.card * (S.card - 1) := by simp

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma clique_of_two_mul_edgeCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (heq : 2 * edgeCount G S = S.card * (S.card - 1)) :
    IsCliqueOn G S := by
  rw [two_mul_edgeCount] at heq
  unfold degSum at heq
  intro u hu v hv huv
  by_contra hnadj
  have hle : ∀ x ∈ S, (G.neighborFinset x ∩ S).card ≤ S.card - 1 := by
    intro x hx
    have hsub : G.neighborFinset x ∩ S ⊆ S.erase x := by
      intro y hy
      have hy' := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G x y).mp hy'.1)).symm, hy'.2⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hx)
  have hlt : (G.neighborFinset u ∩ S).card < S.card - 1 := by
    have hsub : G.neighborFinset u ∩ S ⊆ (S.erase u).erase v := by
      intro y hy
      have hy' := Finset.mem_inter.mp hy
      have huy := (SimpleGraph.mem_neighborFinset G u y).mp hy'.1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj huy).symm, hy'.2⟩⟩
      rintro rfl
      exact hnadj huy
    have hv_mem : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hv_mem
    have h3 := Finset.card_erase_of_mem hu
    omega
  have hsum_lt : ∑ x ∈ S, (G.neighborFinset x ∩ S).card < ∑ _x ∈ S, (S.card - 1) :=
    Finset.sum_lt_sum hle ⟨u, hu, hlt⟩
  simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_mul_edgeCount_of_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcliq : IsCliqueOn G S) :
    2 * edgeCount G S = S.card * (S.card - 1) := by
  rw [two_mul_edgeCount]
  unfold degSum
  have h : ∀ u ∈ S, (G.neighborFinset u ∩ S).card = S.card - 1 := by
    intro u hu
    have heq : G.neighborFinset u ∩ S = S.erase u := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huv, hvS⟩; exact ⟨(G.ne_of_adj huv).symm, hvS⟩
      · rintro ⟨hvu, hvS⟩; exact ⟨hcliq u hu v hvS hvu.symm, hvS⟩
    rw [heq, Finset.card_erase_of_mem hu]
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma card_inter_ge_of_subset {V : Type*} [DecidableEq V]
    {A B T : Finset V} (hA : A ⊆ T) (hB : B ⊆ T) :
    A.card + B.card ≤ (A ∩ B).card + T.card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ T.card := Finset.card_le_card (Finset.union_subset hA hB)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma exists_mem_ne {V : Type*} [DecidableEq V] {S : Finset V} (hS : 2 ≤ S.card) (x : V) :
    ∃ y ∈ S, y ≠ x := by
  have hpos : 0 < (S.erase x).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := x)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma exists_third_mem {V : Type*} [DecidableEq V] {S : Finset V} (hS : 3 ≤ S.card)
    (x y : V) : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  have hpos : 0 < ((S.erase x).erase y).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase x) (a := y)
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  exact ⟨z, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma exists_two_mem_ne {V : Type*} [DecidableEq V] {S : Finset V} (hS : 3 ≤ S.card)
    (x : V) : ∃ y ∈ S, ∃ z ∈ S, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
  obtain ⟨y, hyS, hyx⟩ := exists_mem_ne (S := S) (by omega) x
  obtain ⟨z, hzS, hzx, hzy⟩ := exists_third_mem hS x y
  exact ⟨y, hyS, z, hzS, hyx, hzx, hzy.symm⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma no_k5_of_c5_free {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {S : Finset V} (hcard : 5 ≤ S.card) :
    ¬ IsCliqueOn G S := by
  intro hcliq
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hc1 : (T.erase v0).card = 4 := by have := Finset.card_erase_add_one hv0; omega
  obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase v0).card)
  have hc2 : ((T.erase v0).erase v1).card = 3 := by have := Finset.card_erase_add_one hv1; omega
  obtain ⟨v2, v3, v4, h23, h24, h34, heq⟩ := Finset.card_eq_three.mp hc2
  have hv1T : v1 ∈ T := Finset.mem_of_mem_erase hv1
  have h01 : v0 ≠ v1 := (Finset.ne_of_mem_erase hv1).symm
  have hmem : ∀ x ∈ ({v2, v3, v4} : Finset V), x ∈ T ∧ x ≠ v0 ∧ x ≠ v1 := by
    intro x hx
    rw [← heq] at hx
    exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
  obtain ⟨hv2T, h20, h21⟩ := hmem v2 (by simp)
  obtain ⟨hv3T, h30, h31⟩ := hmem v3 (by simp)
  obtain ⟨hv4T, h40, h41⟩ := hmem v4 (by simp)
  exact hfree (five_cycle_of_vertices
    h01 h20.symm h30.symm h40.symm h21.symm h31.symm h41.symm h23 h24 h34
    (hcliq v0 (hTS hv0) v1 (hTS hv1T) h01)
    (hcliq v1 (hTS hv1T) v2 (hTS hv2T) h21.symm)
    (hcliq v2 (hTS hv2T) v3 (hTS hv3T) h23)
    (hcliq v3 (hTS hv3T) v4 (hTS hv4T) h34)
    (hcliq v4 (hTS hv4T) v0 (hTS hv0) h40))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma exists_non_adj_of_five {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {S : Finset V} (hcard : 5 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v := by
  have hnot := no_k5_of_c5_free hfree hcard
  unfold IsCliqueOn at hnot
  push Not at hnot
  exact hnot

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k4_ext_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) {Q : Finset V} (hQcard : Q.card = 4) (hQ : IsCliqueOn G Q)
    {w : V} (hw : w ∉ Q) : (G.neighborFinset w ∩ Q).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u1, hu1, u2, hu2, h12⟩ := Finset.one_lt_card.mp hgt
  have hu1' := Finset.mem_inter.mp hu1
  have hu2' := Finset.mem_inter.mp hu2
  have hw1 : G.Adj w u1 := (SimpleGraph.mem_neighborFinset G w u1).mp hu1'.1
  have hw2 : G.Adj w u2 := (SimpleGraph.mem_neighborFinset G w u2).mp hu2'.1
  have hQ' : ((Q.erase u1).erase u2).card = 2 := by
    have h1 := Finset.card_erase_add_one hu1'.2
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.symm, hu2'.2⟩)
    omega
  obtain ⟨u3, u4, h34, heq⟩ := Finset.card_eq_two.mp hQ'
  have hm3 : u3 ∈ (Q.erase u1).erase u2 := by rw [heq]; simp
  have hm4 : u4 ∈ (Q.erase u1).erase u2 := by rw [heq]; simp
  have hu3Q : u3 ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm3)
  have hu4Q : u4 ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm4)
  have h31 : u3 ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm3)
  have h32 : u3 ≠ u2 := Finset.ne_of_mem_erase hm3
  have h41 : u4 ≠ u1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm4)
  have h42 : u4 ≠ u2 := Finset.ne_of_mem_erase hm4
  have hwu1 : w ≠ u1 := fun h => hw (h ▸ hu1'.2)
  have hwu2 : w ≠ u2 := fun h => hw (h ▸ hu2'.2)
  have hwu3 : w ≠ u3 := fun h => hw (h ▸ hu3Q)
  have hwu4 : w ≠ u4 := fun h => hw (h ▸ hu4Q)
  exact hfree (five_cycle_of_vertices
    hwu1 hwu3 hwu4 hwu2 h31.symm h41.symm h12 h34 h32 h42
    hw1 (hQ u1 hu1'.2 u3 hu3Q h31.symm) (hQ u3 hu3Q u4 hu4Q h34)
    (hQ u4 hu4Q u2 hu2'.2 h42) hw2.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k3_no_cross_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {T : Finset V} (hTcard : T.card = 3) (hT : IsCliqueOn G T)
    {w1 w2 : V} (hw1 : w1 ∉ T) (hw2 : w2 ∉ T) (he : G.Adj w1 w2)
    {u1 u2 : V} (hu1 : u1 ∈ T) (hu2 : u2 ∈ T) (he1 : G.Adj w1 u1) (he2 : G.Adj w2 u2) :
    u1 = u2 := by
  by_contra h12
  obtain ⟨u3, hu3, h31, h32⟩ := exists_third_mem (by omega : 3 ≤ T.card) u1 u2
  have hw12 : w1 ≠ w2 := G.ne_of_adj he
  have hw1u1 : w1 ≠ u1 := fun h => hw1 (h ▸ hu1)
  have hw1u2 : w1 ≠ u2 := fun h => hw1 (h ▸ hu2)
  have hw1u3 : w1 ≠ u3 := fun h => hw1 (h ▸ hu3)
  have hw2u1 : w2 ≠ u1 := fun h => hw2 (h ▸ hu1)
  have hw2u2 : w2 ≠ u2 := fun h => hw2 (h ▸ hu2)
  have hw2u3 : w2 ≠ u3 := fun h => hw2 (h ▸ hu3)
  exact hfree (five_cycle_of_vertices
    hw12 hw1u2 hw1u3 hw1u1 hw2u2 hw2u3 hw2u1 h32.symm (Ne.symm h12) h31
    he he2 (hT u2 hu2 u3 hu3 h32.symm) (hT u3 hu3 u1 hu1 h31) he1.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k4_no_cross_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hfree : ¬ cycleGraph 5 ⊑ G) {Q : Finset V} (hQcard : Q.card = 4) (hQ : IsCliqueOn G Q)
    {w1 w2 : V} (hw1 : w1 ∉ Q) (hw2 : w2 ∉ Q) (he : G.Adj w1 w2)
    {u1 u2 : V} (hu1 : u1 ∈ Q) (hu2 : u2 ∈ Q) (he1 : G.Adj w1 u1) (he2 : G.Adj w2 u2) :
    u1 = u2 := by
  by_contra h12
  obtain ⟨u3, hu3, h31, h32⟩ := exists_third_mem (by omega : 3 ≤ Q.card) u1 u2
  have hTcard : ({u1, u2, u3} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h32.symm]
  have hTsub : ({u1, u2, u3} : Finset V) ⊆ Q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact h12 (k3_no_cross_edge hfree hTcard
    (fun a ha b hb hab => hQ a (hTsub ha) b (hTsub hb) hab)
    (fun h => hw1 (hTsub h)) (fun h => hw2 (hTsub h)) he
    (by simp) (by simp) he1 he2)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma k4_disjoint_cross_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) {X Y : Finset V}
    (hXY : Disjoint X Y) (hXc : X.card = 4) (hYc : Y.card = 4)
    (hX : IsCliqueOn G X) (hY : IsCliqueOn G Y) :
    crossSum G X Y ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hex1 : ∃ x1 ∈ X, ∃ y1 ∈ Y, G.Adj x1 y1 := by
    by_contra hall
    push Not at hall
    have h0 := (crossSum_eq_zero_iff G X Y).mpr hall
    omega
  rcases hex1 with ⟨x1, hx1, y1, hy1, he1⟩
  have hx1Y : x1 ∉ Y := Finset.disjoint_left.mp hXY hx1
  have hy1X : y1 ∉ X := Finset.disjoint_right.mp hXY hy1
  have hx1_deg : (G.neighborFinset x1 ∩ Y).card ≤ 1 := k4_ext_le_one hfree hYc hY hx1Y
  have hrest : 0 < crossSum G (X.erase x1) Y := by
    unfold crossSum at hgt ⊢
    rw [← Finset.add_sum_erase _ _ hx1] at hgt
    omega
  have hex2 : ∃ x2 ∈ X.erase x1, ∃ y2 ∈ Y, G.Adj x2 y2 := by
    by_contra hall
    push Not at hall
    have h0 := (crossSum_eq_zero_iff G (X.erase x1) Y).mpr hall
    omega
  rcases hex2 with ⟨x2, hx2e, y2, hy2, he2⟩
  have hx2 : x2 ∈ X := Finset.mem_of_mem_erase hx2e
  have h12 : x1 ≠ x2 := (Finset.ne_of_mem_erase hx2e).symm
  have hx2Y : x2 ∉ Y := Finset.disjoint_left.mp hXY hx2
  have hy_eq : y1 = y2 := k4_no_cross_edge hfree hYc hY hx1Y hx2Y (hX x1 hx1 x2 hx2 h12) hy1 hy2 he1 he2
  subst y2
  have hdeg_y1 : 2 ≤ (G.neighborFinset y1 ∩ X).card := by
    have hsub : ({x1, x2} : Finset V) ⊆ G.neighborFinset y1 ∩ X := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y1 z).mpr he1.symm, hx1⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y1 z).mpr he2.symm, hx2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair h12] at this
    exact this
  have := k4_ext_le_one hfree hXc hX hy1X
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma p4_free_of_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 5 ⊑ G) (v : V) :
    P4FreeOn G (G.neighborFinset v) := by
  intro a1 h1 a2 h2 a3 h3 a4 h4 d12 d13 d14 d23 d24 d34 e12 e23 e34
  have hv1 := (SimpleGraph.mem_neighborFinset G v a1).mp h1
  have hv2 := (SimpleGraph.mem_neighborFinset G v a2).mp h2
  have hv3 := (SimpleGraph.mem_neighborFinset G v a3).mp h3
  have hv4 := (SimpleGraph.mem_neighborFinset G v a4).mp h4
  exact hfree (five_cycle_of_vertices
    (G.ne_of_adj hv1) (G.ne_of_adj hv2) (G.ne_of_adj hv3) (G.ne_of_adj hv4)
    d12 d13 d14 d23 d24 d34 hv1 e12 e23 e34 hv4.symm)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma p4_free_exists_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hP4 : P4FreeOn G S) (hne : S.Nonempty) :
    ∃ C ⊆ S, C.Nonempty ∧ (∀ c ∈ C, ∀ z ∈ S, G.Adj c z → z ∈ C) ∧
      ((C.card = 1 ∧ edgeCount G C = 0) ∨
       (C.card = 2 ∧ edgeCount G C = 1) ∨
       (C.card = 3 ∧ edgeCount G C = 3) ∨
       (∃ u ∈ C, 2 ≤ (C.erase u).card ∧
         (∀ w ∈ C.erase u, G.Adj u w) ∧ IsIndepOn G (C.erase u) ∧
         edgeCount G C = (C.erase u).card)) := by
  classical
  obtain ⟨u, huS, hmax⟩ := S.exists_max_image (fun x => (G.neighborFinset x ∩ S).card) hne
  let N := G.neighborFinset u ∩ S
  have hNS : N ⊆ S := Finset.inter_subset_right
  have huN : u ∉ N := by simp [N]
  by_cases hd0 : N.card = 0
  · refine ⟨{u}, Finset.singleton_subset_iff.mpr huS, Finset.singleton_nonempty u, ?_, Or.inl ⟨by simp, ?_⟩⟩
    · intro c hc z hzS hcz
      rw [Finset.mem_singleton] at hc; subst c
      have hzN : z ∈ N := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u z).mpr hcz, hzS⟩
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hd0
      exact False.elim (hd0 z hzN)
    · rw [edgeCount_eq_zero_iff]
      intro a ha b hb hadj
      rw [Finset.mem_singleton] at ha hb; subst a; subst b
      exact G.ne_of_adj hadj rfl
  · by_cases hd1 : N.card = 1
    · obtain ⟨w, hNw⟩ := Finset.card_eq_one.mp hd1
      have hwN : w ∈ N := by rw [hNw]; simp
      have hw1 := Finset.mem_inter.mp hwN
      have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw1.1
      have hwS : w ∈ S := hw1.2
      have hne_uw : u ≠ w := G.ne_of_adj huw
      have hw_deg_le : (G.neighborFinset w ∩ S).card ≤ 1 := by
        have := hmax w hwS; change _ ≤ N.card at this; omega
      have hw_nbr : G.neighborFinset w ∩ S = {u} := by
        symm
        apply Finset.eq_of_subset_of_card_le _ (by simp [hw_deg_le])
        intro z hz
        rw [Finset.mem_singleton] at hz; subst z
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).mpr huw.symm, huS⟩
      refine ⟨{u, w}, ?_, ⟨u, by simp⟩, ?_, Or.inr (Or.inl ⟨Finset.card_pair hne_uw, ?_⟩)⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro c hc z hzS hcz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        rcases hc with hcu | hcw
        · rw [hcu] at hcz
          have hzN : z ∈ N := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u z).mpr hcz, hzS⟩
          rw [hNw, Finset.mem_singleton] at hzN
          exact Or.inr hzN
        · rw [hcw] at hcz
          have hzw : z ∈ G.neighborFinset w ∩ S :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w z).mpr hcz, hzS⟩
          rw [hw_nbr, Finset.mem_singleton] at hzw
          exact Or.inl hzw
      · have h2 := two_mul_edgeCount_of_clique G (S := {u, w}) (by
          intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact False.elim (hab rfl)
          · exact huw
          · exact huw.symm
          · exact False.elim (hab rfl))
        rw [Finset.card_pair hne_uw] at h2
        omega
    · have hd2 : 2 ≤ N.card := by omega
      by_cases hedge : ∃ x ∈ N, ∃ y ∈ N, G.Adj x y
      · rcases hedge with ⟨x, hxN, y, hyN, hxy⟩
        have hx1 := Finset.mem_inter.mp hxN
        have hy1 := Finset.mem_inter.mp hyN
        have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx1.1
        have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp hy1.1
        have hxS : x ∈ S := hx1.2
        have hyS : y ∈ S := hy1.2
        have hux_ne : u ≠ x := G.ne_of_adj hux
        have huy_ne : u ≠ y := G.ne_of_adj huy
        have hxy_ne : x ≠ y := G.ne_of_adj hxy
        let C : Finset V := {u, x, y}
        have hCS : C ⊆ S := by
          intro a ha
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        have hCcard : C.card = 3 := by
          simp only [C]
          rw [Finset.card_insert_of_notMem (by simp [hux_ne, huy_ne]), Finset.card_pair hxy_ne]
        have hclosed : ∀ c ∈ C, ∀ z ∈ S, G.Adj c z → z ∈ C := by
          intro c hc z hzS hcz
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hzu, hzx, hzy⟩
          rcases hc with hcu | hcx | hcy
          · rw [hcu] at hcz
            exact hP4 z hzS u huS x hxS y hyS
              hzu hzx hzy hux_ne huy_ne hxy_ne hcz.symm hux hxy
          · rw [hcx] at hcz
            exact hP4 z hzS x hxS u huS y hyS
              hzx hzu hzy hux_ne.symm hxy_ne huy_ne hcz.symm hux.symm huy
          · rw [hcy] at hcz
            exact hP4 z hzS y hyS u huS x hxS
              hzy hzu hzx huy_ne.symm hxy_ne.symm hux_ne hcz.symm huy.symm hux
        have hcliq : IsCliqueOn G C := by
          intro a ha b hb hab
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            first | exact False.elim (hab rfl) | exact hux | exact hux.symm |
              exact huy | exact huy.symm | exact hxy | exact hxy.symm
        have heC : edgeCount G C = 3 := by
          have h2 := two_mul_edgeCount_of_clique G hcliq
          rw [hCcard] at h2
          omega
        exact ⟨C, hCS, ⟨u, by simp [C]⟩, hclosed, Or.inr (Or.inr (Or.inl ⟨hCcard, heC⟩))⟩
      · push Not at hedge
        let C := insert u N
        have hCS : C ⊆ S := Finset.insert_subset huS hNS
        have hCer : C.erase u = N := Finset.erase_insert huN
        have hclosed : ∀ c ∈ C, ∀ z ∈ S, G.Adj c z → z ∈ C := by
          intro c hc z hzS hcz
          simp only [C, Finset.mem_insert] at hc ⊢
          rcases hc with hcu | hcN
          · rw [hcu] at hcz
            exact Or.inr (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u z).mpr hcz, hzS⟩)
          · by_cases hzu : z = u
            · exact Or.inl hzu
            · have hc1 := Finset.mem_inter.mp hcN
              have huc : G.Adj u c := (SimpleGraph.mem_neighborFinset G u c).mp hc1.1
              have hcS : c ∈ S := hc1.2
              have hzc : z ≠ c := (G.ne_of_adj hcz).symm
              have hcu : c ≠ u := (G.ne_of_adj huc).symm
              have hz_not_N : z ∉ N := fun hzN => hedge c hcN z hzN hcz
              obtain ⟨w, hwN, hwc⟩ := exists_mem_ne hd2 c
              have hw1 := Finset.mem_inter.mp hwN
              have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw1.1
              have hwS : w ∈ S := hw1.2
              have hwu : w ≠ u := (G.ne_of_adj huw).symm
              have hwz : w ≠ z := fun h => hz_not_N (h ▸ hwN)
              exact False.elim (hP4 w hwS u huS c hcS z hzS
                hwu hwc hwz hcu.symm (Ne.symm hzu) hzc.symm huw.symm huc hcz)
        have hindN : IsIndepOn G N := fun a ha b hb => hedge a ha b hb
        have heC : edgeCount G C = N.card := by
          rw [edgeCount_insert G huN]
          have h0 : edgeCount G N = 0 := (edgeCount_eq_zero_iff G N).mpr hindN
          have hinter : G.neighborFinset u ∩ N = N := by
            ext x
            simp only [N, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            tauto
          rw [h0, hinter, zero_add]
        refine ⟨C, hCS, ⟨u, Finset.mem_insert_self u N⟩, hclosed, Or.inr (Or.inr (Or.inr ?_))⟩
        refine ⟨u, Finset.mem_insert_self u N, ?_, ?_, ?_, ?_⟩
        · rw [hCer]; exact hd2
        · intro w hw
          rw [hCer] at hw
          exact (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
        · rw [hCer]; exact hindN
        · rw [hCer]; exact heC

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma p4_free_profile {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (hP4 : P4FreeOn G S) :
    ∃ (a0 k2 t3 sl sc : ℕ) (S0 S2 S3 Ssl Ssc I0 I1 I2 : Finset V),
      S0 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧ Ssl ⊆ S ∧ Ssc ⊆ S ∧
      S0.card = a0 ∧ S2.card = 2 * k2 ∧ S3.card = 3 * t3 ∧ Ssl.card = sl ∧ Ssc.card = sc ∧
      a0 + 2 * k2 + 3 * t3 + sl + sc = S.card ∧
      2 * sc ≤ sl ∧ sl ≤ S.card * sc ∧
      edgeCount G S = k2 + 3 * t3 + sl ∧
      (∀ u ∈ S0, ∀ v ∈ S, ¬ G.Adj u v) ∧
      (∀ u ∈ S2, ∃ u' ∈ S2, u' ≠ u ∧ G.Adj u u' ∧ ∀ z ∈ S, G.Adj u z → z = u') ∧
      (∀ u ∈ S3, ∃ x ∈ S3, ∃ y ∈ S3, x ≠ u ∧ y ≠ u ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y) ∧
      (∀ u ∈ Ssc, 2 ≤ (G.neighborFinset u ∩ S).card) ∧
      (∀ u ∈ Ssl, ∃ c ∈ Ssc, G.Adj u c ∧ 2 ≤ (G.neighborFinset c ∩ S).card) ∧
      (∀ u ∈ S, u ∈ S0 ∨ u ∈ S2 ∨ u ∈ S3 ∨ u ∈ Ssl ∨ u ∈ Ssc) ∧
      I0 ⊆ S ∧ I0.card = a0 + k2 + t3 + sl ∧ edgeCount G I0 = 0 ∧
      I1 ⊆ S ∧ I1.card = a0 + k2 + t3 + sl + min 1 (k2 + t3) ∧ edgeCount G I1 ≤ 1 ∧
      I2 ⊆ S ∧ I2.card = a0 + k2 + t3 + sl + min 2 (k2 + t3) ∧ edgeCount G I2 ≤ 2 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hemp : S = ∅
    · subst hemp
      refine ⟨0, 0, 0, 0, 0, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅,
        by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, by simp, by simp,
        by simp at hn; omega, by omega, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty],
        by simp, by simp, by simp [edgeCount_empty]⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨C, hCS, hCne, hclosed, hCtype⟩ := p4_free_exists_component hP4 hne
      let R := S \ C
      have hRS : R ⊆ S := Finset.sdiff_subset
      have hCR : Disjoint C R := Finset.disjoint_sdiff
      have hCRu : C ∪ R = S := Finset.union_sdiff_of_subset hCS
      have hRcard : R.card < n := by
        have h1 : R.card = S.card - C.card := Finset.card_sdiff_of_subset hCS
        have h2 := Finset.card_pos.mpr hCne
        have h3 := Finset.card_le_card hCS
        omega
      have hnoCross : ∀ c ∈ C, ∀ r ∈ R, ¬ G.Adj c r := by
        intro c hc r hr hcr
        exact (Finset.mem_sdiff.mp hr).2 (hclosed c hc r (hRS hr) hcr)
      have hcross0 : crossSum G C R = 0 := (crossSum_eq_zero_iff G C R).mpr hnoCross
      have hedge_split : edgeCount G S = edgeCount G C + edgeCount G R := by
        rw [← hCRu, edgeCount_union G hCR, hcross0, add_zero]
      have hP4R : P4FreeOn G R := fun a1 h1 a2 h2 a3 h3 a4 h4 =>
        hP4 a1 (hRS h1) a2 (hRS h2) a3 (hRS h3) a4 (hRS h4)
      obtain ⟨a0, k2, t3, sl, sc, R0, R2, R3, Rsl, Rsc, J0, J1, J2,
        hR0, hR2, hR3, hRsl, hRsc,
        hc0, hc2, hc3, hcsl, hcsc, hRsum, hsl_lo, hsl_hi, heR,
        hp0, hp2, hp3, hpsc, hpsl, hRpart,
        hJ0S, hJ0c, hJ0e, hJ1S, hJ1c, hJ1e, hJ2S, hJ2c, hJ2e⟩ := ih R.card hRcard R hP4R rfl
      have hCcard_add : C.card + R.card = S.card := by
        rw [← hCRu, Finset.card_union_of_disjoint hCR]
      have hR_le_S : R.card ≤ S.card := by omega
      have hR_le_n : R.card ≤ n := by omega
      have hR_closed : ∀ r ∈ R, ∀ z ∈ S, G.Adj r z → z ∈ R := by
        intro r hr z hzS hrz
        refine Finset.mem_sdiff.mpr ⟨hzS, fun hzC => hnoCross z hzC r hr hrz.symm⟩
      rcases hCtype with ⟨hC1, hCe0⟩ | ⟨hC2, hCe1⟩ | ⟨hC3, hCe3⟩ | ⟨u, huC, hs_ge2, hu_adj, hindL, hCeL⟩
      ·
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hC1
        have huR : u ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self u)
        have huS : u ∈ S := hCS (Finset.mem_singleton_self u)
        have huJ0 : u ∉ J0 := fun h => huR (hJ0S h)
        have huJ1 : u ∉ J1 := fun h => huR (hJ1S h)
        have huJ2 : u ∉ J2 := fun h => huR (hJ2S h)
        have huR0 : u ∉ R0 := fun h => huR (hR0 h)
        have hu_no_S : ∀ z ∈ S, ¬ G.Adj u z := by
          intro z hzS huz
          have hzC := hclosed u (Finset.mem_singleton_self u) z hzS huz
          rw [Finset.mem_singleton] at hzC; subst z
          exact G.ne_of_adj huz rfl
        have hnbr_empty : ∀ T : Finset V, T ⊆ S → (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTS
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hu_no_S z (hTS hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        refine ⟨a0 + 1, k2, t3, sl, sc, insert u R0, R2, R3, Rsl, Rsc,
          insert u J0, insert u J1, insert u J2,
          Finset.insert_subset huS (hR0.trans hRS), hR2.trans hRS, hR3.trans hRS,
          hRsl.trans hRS, hRsc.trans hRS,
          by rw [Finset.card_insert_of_notMem huR0, hc0], hc2, hc3, hcsl, hcsc,
          by simp at hCcard_add; omega, hsl_lo,
          hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n),
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.insert_subset huS (hJ0S.trans hRS),
          by rw [Finset.card_insert_of_notMem huJ0, hJ0c]; omega,
          by rw [edgeCount_insert G huJ0, hJ0e, hnbr_empty J0 (hJ0S.trans hRS)],
          Finset.insert_subset huS (hJ1S.trans hRS),
          by rw [Finset.card_insert_of_notMem huJ1, hJ1c]; omega,
          by rw [edgeCount_insert G huJ1, hnbr_empty J1 (hJ1S.trans hRS)]; omega,
          Finset.insert_subset huS (hJ2S.trans hRS),
          by rw [Finset.card_insert_of_notMem huJ2, hJ2c]; omega,
          by rw [edgeCount_insert G huJ2, hnbr_empty J2 (hJ2S.trans hRS)]; omega⟩
        · intro x hx z hzS hxz
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hxR0
          · exact hu_no_S z hzS hxz
          · exact hp0 x hxR0 z (hR_closed x (hR0 hxR0) z hzS hxz) hxz
        · intro x hx
          obtain ⟨x', hx', hne', hadj', huniq⟩ := hp2 x hx
          exact ⟨x', hx', hne', hadj', fun z hzS hxz => huniq z (hR_closed x (hR2 hx) z hzS hxz) hxz⟩
        · exact hp3
        · intro x hx
          have hsub : G.neighborFinset x ∩ R ⊆ G.neighborFinset x ∩ S :=
            inter_mono_right hRS
          exact (hpsc x hx).trans (Finset.card_le_card hsub)
        · intro x hx
          obtain ⟨c, hcsc', hxc, hdegc⟩ := hpsl x hx
          exact ⟨c, hcsc', hxc, hdegc.trans
            (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro x hxS
          rw [← hCRu, Finset.mem_union, Finset.mem_singleton] at hxS
          rcases hxS with hxu | hxR
          · rw [hxu]; exact Or.inl (Finset.mem_insert_self u R0)
          · rcases hRpart x hxR with h | h | h | h | h
            · exact Or.inl (Finset.mem_insert_of_mem h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      ·
        obtain ⟨u, w, huw_ne, rfl⟩ := Finset.card_eq_two.mp hC2
        have hcliqC : IsCliqueOn G {u, w} :=
          clique_of_two_mul_edgeCount_eq G (by rw [Finset.card_pair huw_ne, hCe1])
        have huw : G.Adj u w := hcliqC u (by simp) w (by simp) huw_ne
        have huS : u ∈ S := hCS (by simp)
        have hwS : w ∈ S := hCS (by simp)
        have hdisj_sub : ∀ T : Finset V, T ⊆ R → Disjoint ({u, w} : Finset V) T :=
          fun T hTR => hCR.mono_right hTR
        have hu_no_R : ∀ T : Finset V, T ⊆ R → (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTR
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hTR hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hw_no_R : ∀ T : Finset V, T ⊆ R → (G.neighborFinset w ∩ T).card = 0 := by
          intro T hTR
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hnoCross w (by simp) z (hTR hz'.2) ((SimpleGraph.mem_neighborFinset G w z).mp hz'.1)
        have hdisj_R2 : Disjoint ({u, w} : Finset V) R2 := hdisj_sub R2 hR2
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0S) (by simp)
        have hu_not_J1 : u ∉ J1 := Finset.disjoint_left.mp (hdisj_sub J1 hJ1S) (by simp)
        have hw_not_J0 : w ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0S) (by simp)
        have hw_not_J1 : w ∉ J1 := Finset.disjoint_left.mp (hdisj_sub J1 hJ1S) (by simp)
        have hu_not_J2 : u ∉ J2 := Finset.disjoint_left.mp (hdisj_sub J2 hJ2S) (by simp)
        have hI1_card : ({u, w} ∪ J0).card = a0 + (k2 + 1) + t3 + sl + min 1 (k2 + 1 + t3) := by
          rw [Finset.card_union_of_disjoint (hdisj_sub J0 hJ0S), Finset.card_pair huw_ne, hJ0c]
          omega
        have hI1_edge : edgeCount G ({u, w} ∪ J0) ≤ 1 := by
          rw [edgeCount_union G (hdisj_sub J0 hJ0S), hCe1, hJ0e]
          have hc0' : crossSum G {u, w} J0 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ0S hb)
          omega
        have hI2_card : ({u, w} ∪ J1).card = a0 + (k2 + 1) + t3 + sl + min 2 (k2 + 1 + t3) := by
          rw [Finset.card_union_of_disjoint (hdisj_sub J1 hJ1S), Finset.card_pair huw_ne, hJ1c]
          omega
        have hI2_edge : edgeCount G ({u, w} ∪ J1) ≤ 2 := by
          rw [edgeCount_union G (hdisj_sub J1 hJ1S), hCe1]
          have hc0' : crossSum G {u, w} J1 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb => hnoCross a ha b (hJ1S hb)
          omega
        refine ⟨a0, k2 + 1, t3, sl, sc, R0, {u, w} ∪ R2, R3, Rsl, Rsc,
          insert u J0, {u, w} ∪ J0, {u, w} ∪ J1,
          hR0.trans hRS, Finset.union_subset hCS (hR2.trans hRS), hR3.trans hRS,
          hRsl.trans hRS, hRsc.trans hRS,
          hc0, by rw [Finset.card_union_of_disjoint hdisj_R2, Finset.card_pair huw_ne, hc2]; omega,
          hc3, hcsl, hcsc,
          by rw [Finset.card_pair huw_ne] at hCcard_add; omega, hsl_lo,
          hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n),
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.insert_subset huS (hJ0S.trans hRS),
          by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; omega,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_no_R J0 hJ0S],
          Finset.union_subset hCS (hJ0S.trans hRS), hI1_card, hI1_edge,
          Finset.union_subset hCS (hJ1S.trans hRS), hI2_card, hI2_edge⟩
        · intro x hx z hzS hxz
          exact hp0 x hx z (hR_closed x (hR0 hx) z hzS hxz) hxz
        · intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hxC | hxR2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
            rcases hxC with hxu | hxw
            · rw [hxu]
              refine ⟨w, Finset.mem_union_left R2 (by simp), huw_ne.symm, huw, fun z hzS huz => ?_⟩
              have hzC := hclosed u (by simp) z hzS huz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
              rcases hzC with rfl | rfl
              · exact False.elim (G.ne_of_adj huz rfl)
              · rfl
            · rw [hxw]
              refine ⟨u, Finset.mem_union_left R2 (by simp), huw_ne, huw.symm, fun z hzS hwz => ?_⟩
              have hzC := hclosed w (by simp) z hzS hwz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
              rcases hzC with rfl | rfl
              · rfl
              · exact False.elim (G.ne_of_adj hwz rfl)
          · obtain ⟨x', hx', hne', hadj', huniq⟩ := hp2 x hxR2
            exact ⟨x', Finset.mem_union_right _ hx', hne', hadj',
              fun z hzS hxz => huniq z (hR_closed x (hR2 hxR2) z hzS hxz) hxz⟩
        · exact hp3
        · intro x hx
          exact (hpsc x hx).trans (Finset.card_le_card (inter_mono_right hRS))
        · intro x hx
          obtain ⟨c, hcsc', hxc, hdegc⟩ := hpsl x hx
          exact ⟨c, hcsc', hxc, hdegc.trans
            (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro x hxS
          rw [← hCRu, Finset.mem_union] at hxS
          rcases hxS with hxC | hxR
          · exact Or.inr (Or.inl (Finset.mem_union_left R2 hxC))
          · rcases hRpart x hxR with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      ·
        obtain ⟨u, x, y, hux_ne, huy_ne, hxy_ne, rfl⟩ := Finset.card_eq_three.mp hC3
        have hCcard3 : ({u, x, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hux_ne, huy_ne]), Finset.card_pair hxy_ne]
        have hcliqC : IsCliqueOn G {u, x, y} :=
          clique_of_two_mul_edgeCount_eq G (by rw [hCcard3, hCe3])
        have hux : G.Adj u x := hcliqC u (by simp) x (by simp) hux_ne
        have huy : G.Adj u y := hcliqC u (by simp) y (by simp) huy_ne
        have hxy : G.Adj x y := hcliqC x (by simp) y (by simp) hxy_ne
        have huS : u ∈ S := hCS (by simp)
        have hxS : x ∈ S := hCS (by simp)
        have hdisj_sub : ∀ T : Finset V, T ⊆ R → Disjoint ({u, x, y} : Finset V) T :=
          fun T hTR => hCR.mono_right hTR
        have hdisj_ux : ∀ T : Finset V, T ⊆ R → Disjoint ({u, x} : Finset V) T := by
          intro T hTR
          exact (hdisj_sub T hTR).mono_left (by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            rcases ha with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl))
        have hux_sub : ({u, x} : Finset V) ⊆ S := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        have he_ux : edgeCount G {u, x} = 1 := by
          have h2 := two_mul_edgeCount_of_clique G (S := {u, x}) (by
            intro a ha b hb hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact False.elim (hab rfl)
            · exact hux
            · exact hux.symm
            · exact False.elim (hab rfl))
          rw [Finset.card_pair hux_ne] at h2
          omega
        have hu_no_R : ∀ T : Finset V, T ⊆ R → (G.neighborFinset u ∩ T).card = 0 := by
          intro T hTR
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hz' := Finset.mem_inter.mp hz
          exact hnoCross u (by simp) z (hTR hz'.2) ((SimpleGraph.mem_neighborFinset G u z).mp hz'.1)
        have hu_not_J0 : u ∉ J0 := Finset.disjoint_left.mp (hdisj_sub J0 hJ0S) (by simp)
        have hdisj_R3 : Disjoint ({u, x, y} : Finset V) R3 := hdisj_sub R3 hR3
        have hI1_card : ({u, x} ∪ J0).card = a0 + k2 + (t3 + 1) + sl + min 1 (k2 + (t3 + 1)) := by
          rw [Finset.card_union_of_disjoint (hdisj_ux J0 hJ0S), Finset.card_pair hux_ne, hJ0c]
          omega
        have hI1_edge : edgeCount G ({u, x} ∪ J0) ≤ 1 := by
          rw [edgeCount_union G (hdisj_ux J0 hJ0S), he_ux, hJ0e]
          have hc0' : crossSum G {u, x} J0 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb =>
              hnoCross a (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                rcases ha with rfl | rfl <;> simp) b (hJ0S hb)
          omega
        have hI2_card : ({u, x} ∪ J1).card = a0 + k2 + (t3 + 1) + sl + min 2 (k2 + (t3 + 1)) := by
          rw [Finset.card_union_of_disjoint (hdisj_ux J1 hJ1S), Finset.card_pair hux_ne, hJ1c]
          omega
        have hI2_edge : edgeCount G ({u, x} ∪ J1) ≤ 2 := by
          rw [edgeCount_union G (hdisj_ux J1 hJ1S), he_ux]
          have hc0' : crossSum G {u, x} J1 = 0 :=
            (crossSum_eq_zero_iff G _ _).mpr fun a ha b hb =>
              hnoCross a (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                rcases ha with rfl | rfl <;> simp) b (hJ1S hb)
          omega
        refine ⟨a0, k2, t3 + 1, sl, sc, R0, R2, {u, x, y} ∪ R3, Rsl, Rsc,
          insert u J0, {u, x} ∪ J0, {u, x} ∪ J1,
          hR0.trans hRS, hR2.trans hRS, Finset.union_subset hCS (hR3.trans hRS),
          hRsl.trans hRS, hRsc.trans hRS,
          hc0, hc2, by rw [Finset.card_union_of_disjoint hdisj_R3, hCcard3, hc3]; omega,
          hcsl, hcsc,
          by rw [hCcard3] at hCcard_add; omega, hsl_lo,
          hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n),
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.insert_subset huS (hJ0S.trans hRS),
          by rw [Finset.card_insert_of_notMem hu_not_J0, hJ0c]; omega,
          by rw [edgeCount_insert G hu_not_J0, hJ0e, hu_no_R J0 hJ0S],
          Finset.union_subset hux_sub (hJ0S.trans hRS), hI1_card, hI1_edge,
          Finset.union_subset hux_sub (hJ1S.trans hRS), hI2_card, hI2_edge⟩
        · intro a ha z hzS haz
          exact hp0 a ha z (hR_closed a (hR0 ha) z hzS haz) haz
        · intro a ha
          obtain ⟨a', ha', hne', hadj', huniq⟩ := hp2 a ha
          exact ⟨a', ha', hne', hadj', fun z hzS haz => huniq z (hR_closed a (hR2 ha) z hzS haz) haz⟩
        · intro a ha
          rw [Finset.mem_union] at ha
          rcases ha with haC | haR3
          · simp only [Finset.mem_insert, Finset.mem_singleton] at haC
            rcases haC with hau | hax | hay
            · rw [hau]
              exact ⟨x, Finset.mem_union_left R3 (by simp), y, Finset.mem_union_left R3 (by simp),
                hux_ne.symm, huy_ne.symm, hxy_ne, hux, huy, hxy⟩
            · rw [hax]
              exact ⟨u, Finset.mem_union_left R3 (by simp), y, Finset.mem_union_left R3 (by simp),
                hux_ne, hxy_ne.symm, huy_ne, hux.symm, hxy, huy⟩
            · rw [hay]
              exact ⟨u, Finset.mem_union_left R3 (by simp), x, Finset.mem_union_left R3 (by simp),
                huy_ne, hxy_ne, hux_ne, huy.symm, hxy.symm, hux⟩
          · obtain ⟨a1, ha1, a2, ha2, h1, h2, h3, e1, e2, e3⟩ := hp3 a haR3
            exact ⟨a1, Finset.mem_union_right _ ha1, a2, Finset.mem_union_right _ ha2,
              h1, h2, h3, e1, e2, e3⟩
        · intro a ha
          exact (hpsc a ha).trans (Finset.card_le_card (inter_mono_right hRS))
        · intro a ha
          obtain ⟨c, hcsc', hac, hdegc⟩ := hpsl a ha
          exact ⟨c, hcsc', hac, hdegc.trans
            (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro a haS
          rw [← hCRu, Finset.mem_union] at haS
          rcases haS with haC | haR
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left R3 haC)))
          · rcases hRpart a haR with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      ·
        let L := C.erase u
        change 2 ≤ L.card at hs_ge2
        change edgeCount G C = L.card at hCeL
        have hLS : L ⊆ S := (Finset.erase_subset u C).trans hCS
        have huS : u ∈ S := hCS huC
        have hCeq : insert u L = C := Finset.insert_erase huC
        have huL : u ∉ L := Finset.notMem_erase u C
        have hCcard_L : C.card = L.card + 1 := by
          rw [← hCeq, Finset.card_insert_of_notMem huL]
        have hdisj_L : ∀ T : Finset V, T ⊆ R → Disjoint L T :=
          fun T hTR => (hCR.mono_left (Finset.erase_subset u C)).mono_right hTR
        have hu_not_Rsc : u ∉ Rsc := fun h => (Finset.disjoint_left.mp hCR huC) (hRsc h)
        have heL0 : edgeCount G L = 0 := (edgeCount_eq_zero_iff G L).mpr hindL
        have hL_cross0 : ∀ T : Finset V, T ⊆ R → crossSum G L T = 0 := by
          intro T hTR
          exact (crossSum_eq_zero_iff G L T).mpr fun a ha b hb =>
            hnoCross a (Finset.mem_of_mem_erase ha) b (hTR hb)
        have hdeg_u_S : 2 ≤ (G.neighborFinset u ∩ S).card := by
          have hsub : L ⊆ G.neighborFinset u ∩ S := by
            intro w hw
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u w).mpr (hu_adj w hw), hLS hw⟩
          exact hs_ge2.trans (Finset.card_le_card hsub)
        refine ⟨a0, k2, t3, sl + L.card, sc + 1, R0, R2, R3, L ∪ Rsl, insert u Rsc,
          L ∪ J0, L ∪ J1, L ∪ J2,
          hR0.trans hRS, hR2.trans hRS, hR3.trans hRS,
          Finset.union_subset hLS (hRsl.trans hRS), Finset.insert_subset huS (hRsc.trans hRS),
          hc0, hc2, hc3,
          by rw [Finset.card_union_of_disjoint (hdisj_L Rsl hRsl), hcsl]; omega,
          by rw [Finset.card_insert_of_notMem hu_not_Rsc, hcsc],
          by omega, by omega,
          by
            have hL_le : L.card ≤ n := by omega
            have h1 : sl ≤ n * sc := hsl_hi.trans (Nat.mul_le_mul_right sc hR_le_n)
            have h2 : n * (sc + 1) = n * sc + n := Nat.mul_succ n sc
            omega,
          by omega,
          ?_, ?_, ?_, ?_, ?_, ?_,
          Finset.union_subset hLS (hJ0S.trans hRS),
          by rw [Finset.card_union_of_disjoint (hdisj_L J0 hJ0S), hJ0c]; omega,
          by rw [edgeCount_union G (hdisj_L J0 hJ0S), heL0, hJ0e, hL_cross0 J0 hJ0S],
          Finset.union_subset hLS (hJ1S.trans hRS),
          by rw [Finset.card_union_of_disjoint (hdisj_L J1 hJ1S), hJ1c]; omega,
          by rw [edgeCount_union G (hdisj_L J1 hJ1S), heL0, hL_cross0 J1 hJ1S]; omega,
          Finset.union_subset hLS (hJ2S.trans hRS),
          by rw [Finset.card_union_of_disjoint (hdisj_L J2 hJ2S), hJ2c]; omega,
          by rw [edgeCount_union G (hdisj_L J2 hJ2S), heL0, hL_cross0 J2 hJ2S]; omega⟩
        · intro a ha z hzS haz
          exact hp0 a ha z (hR_closed a (hR0 ha) z hzS haz) haz
        · intro a ha
          obtain ⟨a', ha', hne', hadj', huniq⟩ := hp2 a ha
          exact ⟨a', ha', hne', hadj', fun z hzS haz => huniq z (hR_closed a (hR2 ha) z hzS haz) haz⟩
        · exact hp3
        · intro a ha
          simp only [Finset.mem_insert] at ha
          rcases ha with rfl | haRsc
          · exact hdeg_u_S
          · exact (hpsc a haRsc).trans (Finset.card_le_card (inter_mono_right hRS))
        · intro a ha
          rw [Finset.mem_union] at ha
          rcases ha with haL | haRsl
          · exact ⟨u, Finset.mem_insert_self u Rsc, (hu_adj a haL).symm, hdeg_u_S⟩
          · obtain ⟨c, hcsc', hac, hdegc⟩ := hpsl a haRsl
            exact ⟨c, Finset.mem_insert_of_mem hcsc', hac,
              hdegc.trans (Finset.card_le_card (inter_mono_right hRS))⟩
        · intro a haS
          rw [← hCRu, Finset.mem_union] at haS
          rcases haS with haC | haR
          · by_cases hau : a = u
            · subst a; exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_self u Rsc))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left Rsl (Finset.mem_erase.mpr ⟨hau, haC⟩)))))
          · rcases hRpart a haR with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right L h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem h))))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ramsey_p4_c5_7 {V : Type*} [Fintype V] [DecidableEq V]
    {G1 G2 : SimpleGraph V} [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    {S : Finset V} (hScard : S.card = 7) (hcov : CoversOn G1 G2 S) (hP4 : P4FreeOn G2 S) :
    cycleGraph 5 ⊑ G1 := by
  classical
  by_contra hno1
  have hind_le4 : ∀ I ⊆ S, IsIndepOn G2 I → I.card ≤ 4 := by
    intro I hIS hI
    by_contra hgt
    push Not at hgt
    refine no_k5_of_c5_free hno1 (by omega : 5 ≤ I.card) ?_
    intro u hu v hv huv
    rcases hcov u (hIS hu) v (hIS hv) huv with h1 | h2
    · exact h1
    · exact False.elim (hI u hu v hv h2)
  have hthree : ∀ A B C : Finset V, A ⊆ S → B ⊆ S → C ⊆ S →
      Disjoint A B → Disjoint A C → Disjoint B C →
      2 ≤ A.card → 2 ≤ B.card → 1 ≤ C.card →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G2.Adj a b) →
      (∀ a ∈ A, ∀ c ∈ C, ¬ G2.Adj a c) →
      (∀ b ∈ B, ∀ c ∈ C, ¬ G2.Adj b c) → False := by
    intro A B C hAS hBS hCS hAB hAC hBC hAc hBc hCc hnoAB hnoAC hnoBC
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hAB hx (h ▸ hy)
    have hneAC : ∀ x ∈ A, ∀ y ∈ C, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hAC hx (h ▸ hy)
    have hneBC : ∀ x ∈ B, ∀ y ∈ C, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hBC hx (h ▸ hy)
    have gAB : ∀ x ∈ A, ∀ y ∈ B, G1.Adj x y := fun x hx y hy =>
      (hcov x (hAS hx) y (hBS hy) (hne x hx y hy)).resolve_right (hnoAB x hx y hy)
    have gAC : ∀ x ∈ A, ∀ y ∈ C, G1.Adj x y := fun x hx y hy =>
      (hcov x (hAS hx) y (hCS hy) (hneAC x hx y hy)).resolve_right (hnoAC x hx y hy)
    have gBC : ∀ x ∈ B, ∀ y ∈ C, G1.Adj x y := fun x hx y hy =>
      (hcov x (hBS hx) y (hCS hy) (hneBC x hx y hy)).resolve_right (hnoBC x hx y hy)
    exact hno1 (five_cycle_of_vertices
      (hne a1 ha1 b1 hb1) ha12 (hne a1 ha1 b2 hb2) (hneAC a1 ha1 c hc)
      (hne a2 ha2 b1 hb1).symm hb12 (hneBC b1 hb1 c hc)
      (hne a2 ha2 b2 hb2) (hneAC a2 ha2 c hc) (hneBC b2 hb2 c hc)
      (gAB a1 ha1 b1 hb1) (gAB a2 ha2 b1 hb1).symm (gAB a2 ha2 b2 hb2)
      (gBC b2 hb2 c hc) (gAC a1 ha1 c hc).symm)
  have hstar_c5 : ∀ L A : Finset V, L ⊆ S → A ⊆ S → Disjoint L A →
      3 ≤ L.card → 2 ≤ A.card → IsIndepOn G2 L →
      (∀ l ∈ L, ∀ a ∈ A, ¬ G2.Adj l a) → False := by
    intro L A hLS hAS hLA hLc hAc hLind hnoLA
    obtain ⟨l1, hl1, l2, hl2, l3, hl3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < L.card)
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hne : ∀ l ∈ L, ∀ a ∈ A, l ≠ a := fun l hl a ha h => Finset.disjoint_left.mp hLA hl (h ▸ ha)
    have gLA : ∀ l ∈ L, ∀ a ∈ A, G1.Adj l a := fun l hl a ha =>
      (hcov l (hLS hl) a (hAS ha) (hne l hl a ha)).resolve_right (hnoLA l hl a ha)
    have gL : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G1.Adj x y := fun x hx y hy hxy =>
      (hcov x (hLS hx) y (hLS hy) hxy).resolve_right (hLind x hx y hy)
    exact hno1 (five_cycle_of_vertices
      (hne l1 hl1 a1 ha1).symm ha12 (hne l2 hl2 a1 ha1).symm (hne l3 hl3 a1 ha1).symm
      (hne l1 hl1 a2 ha2) h12 h13
      (hne l2 hl2 a2 ha2).symm (hne l3 hl3 a2 ha2).symm h23
      (gLA l1 hl1 a1 ha1).symm (gLA l1 hl1 a2 ha2) (gLA l2 hl2 a2 ha2).symm
      (gL l2 hl2 l3 hl3 h23) (gLA l3 hl3 a1 ha1))
  by_cases hstar4 : ∃ u ∈ S, 3 ≤ (G2.neighborFinset u ∩ S).card
  · rcases hstar4 with ⟨u, huS, hdeg3⟩
    let L := G2.neighborFinset u ∩ S
    have hLS : L ⊆ S := Finset.inter_subset_right
    have huL : u ∉ L := by simp [L]
    have hLind : IsIndepOn G2 L := by
      intro x hx y hy hxy
      obtain ⟨z, hzL, hzx, hzy⟩ := exists_third_mem hdeg3 x y
      have hux := (SimpleGraph.mem_neighborFinset G2 u x).mp (Finset.mem_inter.mp hx).1
      have huy := (SimpleGraph.mem_neighborFinset G2 u y).mp (Finset.mem_inter.mp hy).1
      have huz := (SimpleGraph.mem_neighborFinset G2 u z).mp (Finset.mem_inter.mp hzL).1
      exact hP4 z (hLS hzL) u huS x (hLS hx) y (hLS hy)
        (G2.ne_of_adj huz).symm hzx hzy (G2.ne_of_adj hux) (G2.ne_of_adj huy) (G2.ne_of_adj hxy)
        huz.symm hux hxy
    have hL_le4 : L.card ≤ 4 := hind_le4 L hLS hLind
    let A := S \ insert u L
    have hAS : A ⊆ S := Finset.sdiff_subset
    have hsub : insert u L ⊆ S := Finset.insert_subset huS hLS
    have hAcard : 2 ≤ A.card := by
      have h1 : A.card = S.card - (insert u L).card := Finset.card_sdiff_of_subset hsub
      have h2 := Finset.card_insert_of_notMem huL
      omega
    have hnoLA : ∀ l ∈ L, ∀ a ∈ A, ¬ G2.Adj l a := by
      intro l hl a ha hla
      have haS := hAS ha
      have ha_not : a ∉ insert u L := (Finset.mem_sdiff.mp ha).2
      have hau : a ≠ u := fun h => ha_not (h ▸ Finset.mem_insert_self u L)
      have haL : a ∉ L := fun h => ha_not (Finset.mem_insert_of_mem h)
      have hLge3 : 3 ≤ L.card := hdeg3
      obtain ⟨l', hl'L, hl'l⟩ := exists_mem_ne (by omega : 2 ≤ L.card) l
      have hul := (SimpleGraph.mem_neighborFinset G2 u l).mp (Finset.mem_inter.mp hl).1
      have hul' := (SimpleGraph.mem_neighborFinset G2 u l').mp (Finset.mem_inter.mp hl'L).1
      have hl'a : l' ≠ a := fun h => haL (h ▸ hl'L)
      exact hP4 l' (hLS hl'L) u huS l (hLS hl) a haS
        (G2.ne_of_adj hul').symm hl'l hl'a (G2.ne_of_adj hul) hau.symm (G2.ne_of_adj hla)
        hul'.symm hul hla
    exact hstar_c5 L A hLS hAS
      (Finset.disjoint_sdiff.mono_left (Finset.subset_insert u L)) hdeg3 hAcard hLind hnoLA
  ·
    push Not at hstar4
    have hex_comp : ∀ T ⊆ S, (∃ x ∈ T, ∃ y ∈ T, G2.Adj x y) →
        ∃ A ⊆ T, 2 ≤ A.card ∧ A.card ≤ 3 ∧ (∀ a ∈ A, ∀ z ∈ T, G2.Adj a z → z ∈ A) := by
      intro T hTS ⟨x, hxT, y, hyT, hxy⟩
      have hP4T : P4FreeOn G2 T := fun a1 h1 a2 h2 a3 h3 a4 h4 =>
        hP4 a1 (hTS h1) a2 (hTS h2) a3 (hTS h3) a4 (hTS h4)
      obtain ⟨u, huT, hmax⟩ := T.exists_max_image (fun v => (G2.neighborFinset v ∩ T).card) ⟨x, hxT⟩
      have hdu_pos : 1 ≤ (G2.neighborFinset u ∩ T).card := by
        have h1 : 1 ≤ (G2.neighborFinset x ∩ T).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 x y).mpr hxy, hyT⟩⟩
        have h2 := hmax x hxT
        omega
      have hdu_le2 : (G2.neighborFinset u ∩ T).card ≤ 2 := by
        have h1 := hstar4 u (hTS huT)
        have h2 : (G2.neighborFinset u ∩ T).card ≤ (G2.neighborFinset u ∩ S).card :=
          Finset.card_le_card (inter_mono_right hTS)
        omega
      let N := G2.neighborFinset u ∩ T
      have hN_pos : 1 ≤ N.card := hdu_pos
      have hN_le2 : N.card ≤ 2 := hdu_le2
      have hNT : N ⊆ T := Finset.inter_subset_right
      have huN : u ∉ N := by simp [N]
      let A := insert u N
      have hAT : A ⊆ T := Finset.insert_subset huT hNT
      have hAcard : A.card = N.card + 1 := Finset.card_insert_of_notMem huN
      refine ⟨A, hAT, by omega, by omega, ?_⟩
      intro c hc z hzT hcz
      simp only [A, Finset.mem_insert] at hc ⊢
      rcases hc with hcu | hcN
      · rw [hcu] at hcz
        exact Or.inr (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 u z).mpr hcz, hzT⟩)
      · by_cases hzu : z = u
        · exact Or.inl hzu
        · by_cases hzN : z ∈ N
          · exact Or.inr hzN
          ·
            have huc : G2.Adj u c := (SimpleGraph.mem_neighborFinset G2 u c).mp (Finset.mem_inter.mp hcN).1
            have hcT : c ∈ T := (Finset.mem_inter.mp hcN).2
            by_cases hd1 : N.card = 1
            ·
              have hdc_le1 : (G2.neighborFinset c ∩ T).card ≤ 1 := by
                have := hmax c hcT; change _ ≤ N.card at this; omega
              have hsub : ({u, z} : Finset V) ⊆ G2.neighborFinset c ∩ T := by
                intro a ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with hau | haz
                · rw [hau]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 c u).mpr huc.symm, huT⟩
                · rw [haz]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G2 c z).mpr hcz, hzT⟩
              have := Finset.card_le_card hsub
              rw [Finset.card_pair (Ne.symm hzu)] at this
              omega
            ·
              obtain ⟨w, hwN, hwc⟩ := exists_mem_ne (by omega : 2 ≤ N.card) c
              have huw : G2.Adj u w := (SimpleGraph.mem_neighborFinset G2 u w).mp (Finset.mem_inter.mp hwN).1
              have hwT : w ∈ T := (Finset.mem_inter.mp hwN).2
              have hwz : w ≠ z := fun h => hzN (h ▸ hwN)
              exact False.elim (hP4T w hwT u huT c hcT z hzT
                (G2.ne_of_adj huw).symm hwc hwz (G2.ne_of_adj huc) (Ne.symm hzu) (G2.ne_of_adj hcz)
                huw.symm huc hcz)
    have hex1 : ∃ x ∈ S, ∃ y ∈ S, G2.Adj x y := by
      by_contra hno
      push Not at hno
      have := hind_le4 S Finset.Subset.rfl hno
      omega
    obtain ⟨A1, hA1S, hA1_lo, hA1_hi, hA1_cl⟩ := hex_comp S Finset.Subset.rfl hex1
    let R1 := S \ A1
    have hR1S : R1 ⊆ S := Finset.sdiff_subset
    have hR1c : R1.card = 7 - A1.card := by rw [Finset.card_sdiff_of_subset hA1S, hScard]
    have hnoA1R1 : ∀ a ∈ A1, ∀ r ∈ R1, ¬ G2.Adj a r := by
      intro a ha r hr har
      exact (Finset.mem_sdiff.mp hr).2 (hA1_cl a ha r (hR1S hr) har)
    have hex2 : ∃ x ∈ R1, ∃ y ∈ R1, G2.Adj x y := by
      by_contra hno
      push Not at hno
      obtain ⟨a0', ha0'⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
      have ha0R1 : a0' ∉ R1 := fun h => (Finset.mem_sdiff.mp h).2 ha0'
      have hind5 : IsIndepOn G2 (insert a0' R1) := by
        intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with hx0 | hxR <;> rcases hy with hy0 | hyR
        · rw [hx0, hy0] at hxy; exact G2.ne_of_adj hxy rfl
        · rw [hx0] at hxy; exact hnoA1R1 a0' ha0' y hyR hxy
        · rw [hy0] at hxy; exact hnoA1R1 a0' ha0' x hxR hxy.symm
        · exact hno x hxR y hyR hxy
      have hcard5 := hind_le4 (insert a0' R1) (Finset.insert_subset (hA1S ha0') hR1S) hind5
      rw [Finset.card_insert_of_notMem ha0R1] at hcard5
      omega
    obtain ⟨A2, hA2R1, hA2_lo, hA2_hi, hA2_cl⟩ := hex_comp R1 hR1S hex2
    let R2 := R1 \ A2
    have hR2R1 : R2 ⊆ R1 := Finset.sdiff_subset
    have hR2c : 1 ≤ R2.card := by
      have : R2.card = R1.card - A2.card := Finset.card_sdiff_of_subset hA2R1
      omega
    exact hthree A1 A2 R2 hA1S (hA2R1.trans hR1S) (hR2R1.trans hR1S)
      (Finset.disjoint_sdiff.mono_right hA2R1)
      (Finset.disjoint_sdiff.mono_right hR2R1)
      Finset.disjoint_sdiff
      hA1_lo hA2_lo hR2c
      (fun a ha b hb => hnoA1R1 a ha b (hA2R1 hb))
      (fun a ha c hc => hnoA1R1 a ha c (hR2R1 hc))
      (fun b hb c hc hbc => (Finset.mem_sdiff.mp hc).2 (hA2_cl b hb c (hR2R1 hc) hbc))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma ramsey_k3_k3_6 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    {S : Finset V} (hSc : 6 ≤ S.card) (hcov : CoversOn R B S) :
    ∃ T ⊆ S, T.card = 3 ∧ (IsCliqueOn R T ∨ IsCliqueOn B T) := by
  classical
  obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S' := S.erase v
  have hS'c : 5 ≤ S'.card := by have : S'.card + 1 = S.card := Finset.card_erase_add_one hvS; omega
  let NR := S'.filter (fun u => R.Adj v u)
  let NB := S'.filter (fun u => ¬ R.Adj v u)
  have hpart : NR.card + NB.card = S'.card :=
    Finset.card_filter_add_card_filter_not (s := S') (fun u => R.Adj v u)
  have hS'S : S' ⊆ S := Finset.erase_subset v S
  have hcases : 3 ≤ NR.card ∨ 3 ≤ NB.card := by omega
  rcases hcases with hR3 | hB3
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < NR.card)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    have haS : a ∈ S := hS'S ha'.1
    have hbS : b ∈ S := hS'S hb'.1
    have hcS : c ∈ S := hS'S hc'.1
    have hva : v ≠ a := (Finset.ne_of_mem_erase ha'.1).symm
    have hvb : v ≠ b := (Finset.ne_of_mem_erase hb'.1).symm
    have hvc : v ≠ c := (Finset.ne_of_mem_erase hc'.1).symm
    by_cases eab : R.Adj a b
    · refine ⟨{v, a, b}, ?_, ?_, Or.inl ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hva, hvb]), Finset.card_pair hab]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact False.elim (hxy rfl) | exact ha'.2 | exact ha'.2.symm |
            exact hb'.2 | exact hb'.2.symm | exact eab | exact eab.symm
    · by_cases eac : R.Adj a c
      · refine ⟨{v, a, c}, ?_, ?_, Or.inl ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hva, hvc]), Finset.card_pair hac]
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact False.elim (hxy rfl) | exact ha'.2 | exact ha'.2.symm |
              exact hc'.2 | exact hc'.2.symm | exact eac | exact eac.symm
      · by_cases ebc : R.Adj b c
        · refine ⟨{v, b, c}, ?_, ?_, Or.inl ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hvb, hvc]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact hb'.2 | exact hb'.2.symm |
                exact hc'.2 | exact hc'.2.symm | exact ebc | exact ebc.symm
        · have bab := (hcov a haS b hbS hab).resolve_left eab
          have bac := (hcov a haS c hcS hac).resolve_left eac
          have bbc := (hcov b hbS c hcS hbc).resolve_left ebc
          refine ⟨{a, b, c}, ?_, ?_, Or.inr ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact bab | exact bab.symm |
                exact bac | exact bac.symm | exact bbc | exact bbc.symm
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < NB.card)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    have haS : a ∈ S := hS'S ha'.1
    have hbS : b ∈ S := hS'S hb'.1
    have hcS : c ∈ S := hS'S hc'.1
    have hva : v ≠ a := (Finset.ne_of_mem_erase ha'.1).symm
    have hvb : v ≠ b := (Finset.ne_of_mem_erase hb'.1).symm
    have hvc : v ≠ c := (Finset.ne_of_mem_erase hc'.1).symm
    have bva : B.Adj v a := (hcov v hvS a haS hva).resolve_left ha'.2
    have bvb : B.Adj v b := (hcov v hvS b hbS hvb).resolve_left hb'.2
    have bvc : B.Adj v c := (hcov v hvS c hcS hvc).resolve_left hc'.2
    by_cases eab : B.Adj a b
    · refine ⟨{v, a, b}, ?_, ?_, Or.inr ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hva, hvb]), Finset.card_pair hab]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact False.elim (hxy rfl) | exact bva | exact bva.symm |
            exact bvb | exact bvb.symm | exact eab | exact eab.symm
    · by_cases eac : B.Adj a c
      · refine ⟨{v, a, c}, ?_, ?_, Or.inr ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [hva, hvc]), Finset.card_pair hac]
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact False.elim (hxy rfl) | exact bva | exact bva.symm |
              exact bvc | exact bvc.symm | exact eac | exact eac.symm
      · by_cases ebc : B.Adj b c
        · refine ⟨{v, b, c}, ?_, ?_, Or.inr ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hvb, hvc]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact bvb | exact bvb.symm |
                exact bvc | exact bvc.symm | exact ebc | exact ebc.symm
        · have rab := (hcov a haS b hbS hab).resolve_right eab
          have rac := (hcov a haS c hcS hac).resolve_right eac
          have rbc := (hcov b hbS c hcS hbc).resolve_right ebc
          refine ⟨{a, b, c}, ?_, ?_, Or.inl ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
              first | exact False.elim (hxy rfl) | exact rab | exact rab.symm |
                exact rac | exact rac.symm | exact rbc | exact rbc.symm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_color_k7_k4_of_k3 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S T : Finset V} (hSc : S.card = 7) (hcov : CoversOn R B S)
    (hTS : T ⊆ S) (hTc : T.card = 3) (hT : IsCliqueOn R T) :
    ∃ Q ⊆ S, Q.card = 4 ∧ (IsCliqueOn R Q ∨ IsCliqueOn B Q) := by
  classical
  by_contra hnoK4
  have hnoR4 : ∀ Q ⊆ S, Q.card = 4 → ¬ IsCliqueOn R Q := fun Q hQS hQc hQ =>
    hnoK4 ⟨Q, hQS, hQc, Or.inl hQ⟩
  have hnoB4 : ∀ Q ⊆ S, Q.card = 4 → ¬ IsCliqueOn B Q := fun Q hQS hQc hQ =>
    hnoK4 ⟨Q, hQS, hQc, Or.inr hQ⟩
  let W := S \ T
  have hWS : W ⊆ S := Finset.sdiff_subset
  have hWc : W.card = 4 := by rw [Finset.card_sdiff_of_subset hTS, hSc, hTc]
  have hWT_disj : ∀ w ∈ W, w ∉ T := fun w hw => (Finset.mem_sdiff.mp hw).2
  have hdegR_le2 : ∀ w ∈ W, (R.neighborFinset w ∩ T).card ≤ 2 := by
    intro w hw
    by_contra hgt
    push Not at hgt
    have heq : R.neighborFinset w ∩ T = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hQsub : insert w T ⊆ S := Finset.insert_subset (hWS hw) hTS
    have hQcard : (insert w T).card = 4 := by
      rw [Finset.card_insert_of_notMem (hWT_disj w hw), hTc]
    refine hnoR4 (insert w T) hQsub hQcard ?_
    intro u hu v hv huv
    simp only [Finset.mem_insert] at hu hv
    rcases hu with huw | huT <;> rcases hv with hvw | hvT
    · exact False.elim (huv (huw.trans hvw.symm))
    · rw [huw]; have : v ∈ R.neighborFinset w ∩ T := by rw [heq]; exact hvT
      exact (SimpleGraph.mem_neighborFinset R w v).mp (Finset.mem_inter.mp this).1
    · rw [hvw]; have : u ∈ R.neighborFinset w ∩ T := by rw [heq]; exact huT
      exact ((SimpleGraph.mem_neighborFinset R w u).mp (Finset.mem_inter.mp this).1).symm
    · exact hT u huT v hvT huv
  have hdegB_ge : ∀ w ∈ W, 3 - (R.neighborFinset w ∩ T).card ≤ (B.neighborFinset w ∩ T).card := by
    intro w hw
    have hsub : T \ (R.neighborFinset w ∩ T) ⊆ B.neighborFinset w ∩ T := by
      intro t ht
      have ht' := Finset.mem_sdiff.mp ht
      have hwt : w ≠ t := fun h => hWT_disj w hw (h ▸ ht'.1)
      have hnotR : ¬ R.Adj w t := fun hadj =>
        ht'.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R w t).mpr hadj, ht'.1⟩)
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset B w t).mpr ((hcov w (hWS hw) t (hTS ht'.1) hwt).resolve_left hnotR), ht'.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hTc] at h1
    exact h1
  let W2 := W.filter (fun w => (R.neighborFinset w ∩ T).card = 2)
  let W1 := W.filter (fun w => (R.neighborFinset w ∩ T).card = 1)
  let W0 := W.filter (fun w => (R.neighborFinset w ∩ T).card = 0)
  have hW2W : W2 ⊆ W := Finset.filter_subset _ W
  have hW1W : W1 ⊆ W := Finset.filter_subset _ W
  have hW0W : W0 ⊆ W := Finset.filter_subset _ W
  have hWpart : W2 ∪ (W1 ∪ W0) = W := by
    ext w
    simp only [W2, W1, W0, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      have hle := hdegR_le2 w hw
      rcases (show (R.neighborFinset w ∩ T).card = 2 ∨ (R.neighborFinset w ∩ T).card = 1 ∨
          (R.neighborFinset w ∩ T).card = 0 by omega) with h | h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr (Or.inl ⟨hw, h⟩)
      · exact Or.inr (Or.inr ⟨hw, h⟩)
  have hdisj21 : Disjoint W2 W1 := by
    rw [Finset.disjoint_left]; intro w h2 h1
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
  have hdisj20 : Disjoint W2 W0 := by
    rw [Finset.disjoint_left]; intro w h2 h0
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h0).2; omega
  have hdisj10 : Disjoint W1 W0 := by
    rw [Finset.disjoint_left]; intro w h1 h0
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
  have hWsum : W2.card + W1.card + W0.card = 4 := by
    have h1 : (W2 ∪ (W1 ∪ W0)).card = W2.card + (W1 ∪ W0).card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj21, hdisj20⟩)
    have h2 : (W1 ∪ W0).card = W1.card + W0.card := Finset.card_union_of_disjoint hdisj10
    rw [hWpart, hWc] at h1
    omega
  have hW0_allB : ∀ x ∈ W0, ∀ t ∈ T, B.Adj x t := by
    intro x hx t ht
    have hxW : x ∈ W := hW0W hx
    have h0 : (R.neighborFinset x ∩ T).card = 0 := (Finset.mem_filter.mp hx).2
    have hxt : x ≠ t := fun h => hWT_disj x hxW (h ▸ ht)
    have hnotR : ¬ R.Adj x t := by
      intro hadj
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
      exact h0 t (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R x t).mpr hadj, ht⟩)
    exact (hcov x (hWS hxW) t (hTS ht) hxt).resolve_left hnotR
  have hRule1 : ∀ u ∈ W2, ∀ v ∈ W2 ∪ W1, u ≠ v → B.Adj u v := by
    intro u hu v hv huv
    have huW : u ∈ W := hW2W hu
    have hvW : v ∈ W := by
      rw [Finset.mem_union] at hv; rcases hv with h | h; exact hW2W h; exact hW1W h
    have hdu : (R.neighborFinset u ∩ T).card = 2 := (Finset.mem_filter.mp hu).2
    have hdv : 1 ≤ (R.neighborFinset v ∩ T).card := by
      rw [Finset.mem_union] at hv
      rcases hv with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    refine (hcov u (hWS huW) v (hWS hvW) huv).resolve_left ?_
    intro hRuv
    obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset v ∩ T).card)
    obtain ⟨t1, ht1, h12⟩ := exists_mem_ne (by omega : 2 ≤ (R.neighborFinset u ∩ T).card) t2
    have ht1' := Finset.mem_inter.mp ht1
    have ht2' := Finset.mem_inter.mp ht2
    exact h12 (k3_no_cross_edge hRfree hTc hT (hWT_disj u huW) (hWT_disj v hvW) hRuv
      ht1'.2 ht2'.2 ((SimpleGraph.mem_neighborFinset R u t1).mp ht1'.1)
      ((SimpleGraph.mem_neighborFinset R v t2).mp ht2'.1))
  have hRule2 : ∀ x ∈ W0, ∀ u ∈ W2, ∀ v ∈ W2, u ≠ v → ¬ (R.Adj x u ∧ R.Adj x v) := by
    intro x hx u hu v hv huv ⟨hxu, hxv⟩
    have hxW := hW0W hx
    have huW := hW2W hu
    have hvW := hW2W hv
    have hdu : (R.neighborFinset u ∩ T).card = 2 := (Finset.mem_filter.mp hu).2
    have hdv : (R.neighborFinset v ∩ T).card = 2 := (Finset.mem_filter.mp hv).2
    have hinter := card_inter_ge_of_subset (A := R.neighborFinset u ∩ T) (B := R.neighborFinset v ∩ T)
      Finset.inter_subset_right Finset.inter_subset_right
    obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < ((R.neighborFinset u ∩ T) ∩ (R.neighborFinset v ∩ T)).card)
    have ha1_u := (Finset.mem_inter.mp ha1).1
    have ha1_v := (Finset.mem_inter.mp ha1).2
    obtain ⟨a2, ha2, ha21⟩ := exists_mem_ne (by omega : 2 ≤ (R.neighborFinset v ∩ T).card) a1
    have ha1T : a1 ∈ T := (Finset.mem_inter.mp ha1_u).2
    have ha2T : a2 ∈ T := (Finset.mem_inter.mp ha2).2
    have hua1 : R.Adj u a1 := (SimpleGraph.mem_neighborFinset R u a1).mp (Finset.mem_inter.mp ha1_u).1
    have hva2 : R.Adj v a2 := (SimpleGraph.mem_neighborFinset R v a2).mp (Finset.mem_inter.mp ha2).1
    have hux : u ≠ x := (R.ne_of_adj hxu).symm
    have hvx : v ≠ x := (R.ne_of_adj hxv).symm
    exact hRfree (five_cycle_of_vertices
      hux huv (fun h => hWT_disj u huW (h ▸ ha2T)) (fun h => hWT_disj u huW (h ▸ ha1T))
      hvx.symm (fun h => hWT_disj x hxW (h ▸ ha2T)) (fun h => hWT_disj x hxW (h ▸ ha1T))
      (fun h => hWT_disj v hvW (h ▸ ha2T)) (fun h => hWT_disj v hvW (h ▸ ha1T)) ha21
      hxu.symm hxv hva2 (hT a2 ha2T a1 ha1T ha21) hua1.symm)
  have hRule3 : ∀ x ∈ W0, ∀ z ∈ W, ∀ w ∈ W0 ∪ W1, z ≠ x → w ≠ x → z ≠ w → ¬ B.Adj z w := by
    intro x hx z hzW w hw hzx hwx hzw hBzw
    have hxW := hW0W hx
    have hwW : w ∈ W := by
      rw [Finset.mem_union] at hw; rcases hw with h | h; exact hW0W h; exact hW1W h
    have hdzB : 1 ≤ (B.neighborFinset z ∩ T).card := by
      have := hdegB_ge z hzW; have := hdegR_le2 z hzW; omega
    have hdwB : 2 ≤ (B.neighborFinset w ∩ T).card := by
      have h1 := hdegB_ge w hwW
      rw [Finset.mem_union] at hw
      rcases hw with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset z ∩ T).card)
    obtain ⟨t2, ht2, h21⟩ := exists_mem_ne hdwB t1
    have ht1T : t1 ∈ T := (Finset.mem_inter.mp ht1).2
    have ht2T : t2 ∈ T := (Finset.mem_inter.mp ht2).2
    have hzt1 : B.Adj z t1 := (SimpleGraph.mem_neighborFinset B z t1).mp (Finset.mem_inter.mp ht1).1
    have hwt2 : B.Adj w t2 := (SimpleGraph.mem_neighborFinset B w t2).mp (Finset.mem_inter.mp ht2).1
    exact hBfree (five_cycle_of_vertices
      hzw (fun h => hWT_disj z hzW (h ▸ ht2T)) hzx (fun h => hWT_disj z hzW (h ▸ ht1T))
      (fun h => hWT_disj w hwW (h ▸ ht2T)) hwx (fun h => hWT_disj w hwW (h ▸ ht1T))
      (fun (h : t2 = x) => hWT_disj x hxW (h ▸ ht2T)) h21 (fun h => hWT_disj x hxW (h ▸ ht1T))
      hBzw hwt2 (hW0_allB x hx t2 ht2T).symm (hW0_allB x hx t1 ht1T) hzt1.symm)
  have hRule4 : 3 ≤ (W0 ∪ W1).card → ∀ x ∈ W0, ∀ w ∈ W0 ∪ W1, x ≠ w → ¬ B.Adj x w := by
    intro h3 x hx w hw hxw hBxw
    have hxW := hW0W hx
    have hwW : w ∈ W := by
      rw [Finset.mem_union] at hw; rcases hw with h | h; exact hW0W h; exact hW1W h
    obtain ⟨z, hz, hzx, hzw⟩ := exists_third_mem h3 x w
    have hzW : z ∈ W := by
      rw [Finset.mem_union] at hz; rcases hz with h | h; exact hW0W h; exact hW1W h
    have hdwB : 2 ≤ (B.neighborFinset w ∩ T).card := by
      have h1 := hdegB_ge w hwW
      rw [Finset.mem_union] at hw
      rcases hw with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hdzB : 2 ≤ (B.neighborFinset z ∩ T).card := by
      have h1 := hdegB_ge z hzW
      rw [Finset.mem_union] at hz
      rcases hz with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hinter := card_inter_ge_of_subset (A := B.neighborFinset w ∩ T) (B := B.neighborFinset z ∩ T)
      Finset.inter_subset_right Finset.inter_subset_right
    obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset w ∩ T) ∩ (B.neighborFinset z ∩ T)).card)
    obtain ⟨t2, ht2, h21⟩ := exists_mem_ne hdzB t1
    have ht1_w := (Finset.mem_inter.mp ht1).1
    have ht1_z := (Finset.mem_inter.mp ht1).2
    have ht1T : t1 ∈ T := (Finset.mem_inter.mp ht1_w).2
    have ht2T : t2 ∈ T := (Finset.mem_inter.mp ht2).2
    have hwt1 : B.Adj w t1 := (SimpleGraph.mem_neighborFinset B w t1).mp (Finset.mem_inter.mp ht1_w).1
    have hzt1 : B.Adj z t1 := (SimpleGraph.mem_neighborFinset B z t1).mp (Finset.mem_inter.mp ht1_z).1
    have hzt2 : B.Adj z t2 := (SimpleGraph.mem_neighborFinset B z t2).mp (Finset.mem_inter.mp ht2).1
    exact hBfree (five_cycle_of_vertices
      hxw (fun h => hWT_disj x hxW (h ▸ ht1T)) hzx.symm (fun h => hWT_disj x hxW (h ▸ ht2T))
      (fun h => hWT_disj w hwW (h ▸ ht1T)) hzw.symm (fun h => hWT_disj w hwW (h ▸ ht2T))
      (fun (h : t1 = z) => hWT_disj z hzW (h ▸ ht1T)) h21.symm (fun h => hWT_disj z hzW (h ▸ ht2T))
      hBxw hwt1 hzt1.symm hzt2 (hW0_allB x hx t2 ht2T).symm)
  have hW2_le3 : W2.card ≤ 3 := by
    by_contra hgt
    push Not at hgt
    refine hnoB4 W2 (hW2W.trans hWS) (by omega) ?_
    intro u hu v hv huv
    exact hRule1 u hu v (Finset.mem_union_left W1 hv) huv
  interval_cases hW2c : W2.card
  ·
    have hW01c : (W0 ∪ W1).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    by_cases hW0ne : W0.Nonempty
    ·
      obtain ⟨x, hx0⟩ := hW0ne
      refine hnoR4 W hWS hWc ?_
      intro u hu v hv huv
      have hu01 : u ∈ W0 ∪ W1 := by
        rw [← hWpart, Finset.mem_union] at hu
        rcases hu with h2 | h10
        · exfalso; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hW2c; exact hW2c u h2
        · rwa [Finset.union_comm]
      have hv01 : v ∈ W0 ∪ W1 := by
        rw [← hWpart, Finset.mem_union] at hv
        rcases hv with h2 | h10
        · exfalso; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hW2c; exact hW2c v h2
        · rwa [Finset.union_comm]
      refine (hcov u (hWS hu) v (hWS hv) huv).resolve_right ?_
      by_cases hux : u = x
      · subst u; exact hRule4 (by omega) x hx0 v hv01 huv
      · by_cases hvx : v = x
        · subst v; intro hB; exact hRule4 (by omega) x hx0 u hu01 huv.symm hB.symm
        · exact hRule3 x hx0 u hu v hv01 hux hvx huv
    ·
      rw [Finset.not_nonempty_iff_eq_empty] at hW0ne
      have hW1c : W1.card = 4 := by rw [hW0ne] at hWsum; simp at hWsum; omega
      have hW_eq_W1 : W = W1 := (Finset.eq_of_subset_of_card_le hW1W (by omega)).symm
      let F := fun t => W.filter (fun w => R.Adj w t)
      have hF_cover : ∀ w ∈ W, ∃ t ∈ T, w ∈ F t := by
        intro w hw
        have hw1 : w ∈ W1 := hW_eq_W1 ▸ hw
        have hd1 : (R.neighborFinset w ∩ T).card = 1 := (Finset.mem_filter.mp hw1).2
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset w ∩ T).card)
        have ht' := Finset.mem_inter.mp ht
        exact ⟨t, ht'.2, Finset.mem_filter.mpr ⟨hw, (SimpleGraph.mem_neighborFinset R w t).mp ht'.1⟩⟩
      have hF_uniq : ∀ w ∈ W, ∀ t1 ∈ T, ∀ t2 ∈ T, w ∈ F t1 → w ∈ F t2 → t1 = t2 := by
        intro w hw t1 ht1 t2 ht2 h1 h2
        have hw1 : w ∈ W1 := hW_eq_W1 ▸ hw
        have hd1 : (R.neighborFinset w ∩ T).card = 1 := (Finset.mem_filter.mp hw1).2
        have hm1 : t1 ∈ R.neighborFinset w ∩ T :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R w t1).mpr (Finset.mem_filter.mp h1).2, ht1⟩
        have hm2 : t2 ∈ R.neighborFinset w ∩ T :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset R w t2).mpr (Finset.mem_filter.mp h2).2, ht2⟩
        exact Finset.card_le_one.mp (by omega : (R.neighborFinset w ∩ T).card ≤ 1) t1 hm1 t2 hm2
      have hF_B_other : ∀ t ∈ T, ∀ w ∈ F t, ∀ t' ∈ T, t' ≠ t → B.Adj w t' := by
        intro t ht w hw t' ht' hne
        have hwW := (Finset.mem_filter.mp hw).1
        have hnotR : ¬ R.Adj w t' := fun hR =>
          hne (hF_uniq w hwW t' ht' t ht (Finset.mem_filter.mpr ⟨hwW, hR⟩) hw)
        exact (hcov w (hWS hwW) t' (hTS ht') (fun h => hWT_disj w hwW (h ▸ ht'))).resolve_left hnotR
      have hdiff_B : ∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≠ t2 → ∀ u ∈ F t1, ∀ v ∈ F t2, B.Adj u v := by
        intro t1 ht1 t2 ht2 h12 u hu v hv
        have huW := (Finset.mem_filter.mp hu).1
        have hvW := (Finset.mem_filter.mp hv).1
        have huv : u ≠ v := fun h => h12 (hF_uniq u huW t1 ht1 t2 ht2 hu (h ▸ hv))
        refine (hcov u (hWS huW) v (hWS hvW) huv).resolve_left ?_
        intro hRuv
        exact h12 (k3_no_cross_edge hRfree hTc hT (hWT_disj u huW) (hWT_disj v hvW) hRuv
          ht1 ht2 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
      have hF_le2 : ∀ t ∈ T, (F t).card ≤ 2 := by
        intro t ht
        by_contra hgt
        push Not at hgt
        have hnoB : ∀ u ∈ F t, ∀ v ∈ F t, ¬ B.Adj u v := by
          intro u hu v hv hBuv
          have huv := B.ne_of_adj hBuv
          obtain ⟨x, hx, hxu, hxv⟩ := exists_third_mem (by omega : 3 ≤ (F t).card) u v
          obtain ⟨b, hbT, c, hcT, hbt, hct, hbc⟩ := exists_two_mem_ne (by omega : 3 ≤ T.card) t
          have huW := (Finset.mem_filter.mp hu).1
          have hvW := (Finset.mem_filter.mp hv).1
          have hxW := (Finset.mem_filter.mp hx).1
          exact hBfree (five_cycle_of_vertices
            huv (fun h => hWT_disj u huW (h ▸ hbT)) hxu.symm (fun h => hWT_disj u huW (h ▸ hcT))
            (fun h => hWT_disj v hvW (h ▸ hbT)) hxv.symm (fun h => hWT_disj v hvW (h ▸ hcT))
            (fun (h : b = x) => hWT_disj x hxW (h ▸ hbT)) hbc (fun h => hWT_disj x hxW (h ▸ hcT))
            hBuv (hF_B_other t ht v hv b hbT hbt) (hF_B_other t ht x hx b hbT hbt).symm
            (hF_B_other t ht x hx c hcT hct) (hF_B_other t ht u hu c hcT hct).symm)
        obtain ⟨U, hUF, hUc⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (F t).card)
        have htU : t ∉ U := fun h => hWT_disj t (Finset.mem_filter.mp (hUF h)).1 ht
        refine hnoR4 (insert t U) (Finset.insert_subset (hTS ht) (fun x hx => hWS (Finset.mem_filter.mp (hUF hx)).1))
          (by rw [Finset.card_insert_of_notMem htU, hUc]) ?_
        intro u hu v hv huv
        simp only [Finset.mem_insert] at hu hv
        rcases hu with rfl | huU <;> rcases hv with rfl | hvU
        · exact False.elim (huv rfl)
        · exact (Finset.mem_filter.mp (hUF hvU)).2.symm
        · exact (Finset.mem_filter.mp (hUF huU)).2
        · exact (hcov u (hWS (Finset.mem_filter.mp (hUF huU)).1) v
            (hWS (Finset.mem_filter.mp (hUF hvU)).1) huv).resolve_right (hnoB u (hUF huU) v (hUF hvU))
      obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hTc
      have haT : a ∈ T := by rw [hTeq]; simp
      have hbT : b ∈ T := by rw [hTeq]; simp
      have hcT : c ∈ T := by rw [hTeq]; simp
      have hFsum : (F a).card + (F b).card + (F c).card = 4 := by
        have hunion : F a ∪ (F b ∪ F c) = W := by
          ext w
          simp only [Finset.mem_union]
          constructor
          · rintro (h | h | h) <;> exact (Finset.mem_filter.mp h).1
          · intro hw
            obtain ⟨t, htT, hwt⟩ := hF_cover w hw
            rw [hTeq] at htT
            simp only [Finset.mem_insert, Finset.mem_singleton] at htT
            rcases htT with rfl | rfl | rfl
            · exact Or.inl hwt
            · exact Or.inr (Or.inl hwt)
            · exact Or.inr (Or.inr hwt)
        have hd_ab : Disjoint (F a) (F b) := by
          rw [Finset.disjoint_left]; intro w ha' hb'
          exact hab (hF_uniq w (Finset.mem_filter.mp ha').1 a haT b hbT ha' hb')
        have hd_ac : Disjoint (F a) (F c) := by
          rw [Finset.disjoint_left]; intro w ha' hc'
          exact hac (hF_uniq w (Finset.mem_filter.mp ha').1 a haT c hcT ha' hc')
        have hd_bc : Disjoint (F b) (F c) := by
          rw [Finset.disjoint_left]; intro w hb' hc'
          exact hbc (hF_uniq w (Finset.mem_filter.mp hb').1 b hbT c hcT hb' hc')
        have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_ab, hd_ac⟩)
        have h2 := Finset.card_union_of_disjoint hd_bc
        rw [hunion, hWc] at h1
        omega
      have hsolve : ∀ t1 t2 t3 : V, t1 ∈ T → t2 ∈ T → t3 ∈ T →
          t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
          (F t1).card = 2 → (F t2).card + (F t3).card = 2 → False := by
        intro t1 t2 t3 h1 h2 h3 h12 h13 h23 hc1 hsum23
        obtain ⟨u1, u2, hu12, hF1eq⟩ := Finset.card_eq_two.mp hc1
        have hu1 : u1 ∈ F t1 := by rw [hF1eq]; simp
        have hu2 : u2 ∈ F t1 := by rw [hF1eq]; simp
        have hu1W := (Finset.mem_filter.mp hu1).1
        have hu2W := (Finset.mem_filter.mp hu2).1
        by_cases hc2 : (F t2).card = 2
        · obtain ⟨v1, v2, hv12, hF2eq⟩ := Finset.card_eq_two.mp hc2
          have hv1 : v1 ∈ F t2 := by rw [hF2eq]; simp
          have hv2 : v2 ∈ F t2 := by rw [hF2eq]; simp
          have hv1W := (Finset.mem_filter.mp hv1).1
          have hv2W := (Finset.mem_filter.mp hv2).1
          have hne_uv : ∀ u ∈ F t1, ∀ v ∈ F t2, u ≠ v := fun u hu v hv h =>
            h12 (hF_uniq u (Finset.mem_filter.mp hu).1 t1 h1 t2 h2 hu (h ▸ hv))
          exact hBfree (five_cycle_of_vertices
            (hne_uv u1 hu1 v1 hv1) hu12 (hne_uv u1 hu1 v2 hv2) (fun h => hWT_disj u1 hu1W (h ▸ h3))
            (hne_uv u2 hu2 v1 hv1).symm hv12 (fun h => hWT_disj v1 hv1W (h ▸ h3))
            (hne_uv u2 hu2 v2 hv2) (fun h => hWT_disj u2 hu2W (h ▸ h3)) (fun h => hWT_disj v2 hv2W (h ▸ h3))
            (hdiff_B t1 h1 t2 h2 h12 u1 hu1 v1 hv1)
            (hdiff_B t1 h1 t2 h2 h12 u2 hu2 v1 hv1).symm
            (hdiff_B t1 h1 t2 h2 h12 u2 hu2 v2 hv2)
            (hF_B_other t2 h2 v2 hv2 t3 h3 h23.symm)
            (hF_B_other t1 h1 u1 hu1 t3 h3 h13.symm).symm)
        · by_cases hc3 : (F t3).card = 2
          · obtain ⟨v1, v2, hv12, hF3eq⟩ := Finset.card_eq_two.mp hc3
            have hv1 : v1 ∈ F t3 := by rw [hF3eq]; simp
            have hv2 : v2 ∈ F t3 := by rw [hF3eq]; simp
            have hv1W := (Finset.mem_filter.mp hv1).1
            have hv2W := (Finset.mem_filter.mp hv2).1
            have hne_uv : ∀ u ∈ F t1, ∀ v ∈ F t3, u ≠ v := fun u hu v hv h =>
              h13 (hF_uniq u (Finset.mem_filter.mp hu).1 t1 h1 t3 h3 hu (h ▸ hv))
            exact hBfree (five_cycle_of_vertices
              (hne_uv u1 hu1 v1 hv1) hu12 (hne_uv u1 hu1 v2 hv2) (fun h => hWT_disj u1 hu1W (h ▸ h2))
              (hne_uv u2 hu2 v1 hv1).symm hv12 (fun h => hWT_disj v1 hv1W (h ▸ h2))
              (hne_uv u2 hu2 v2 hv2) (fun h => hWT_disj u2 hu2W (h ▸ h2)) (fun h => hWT_disj v2 hv2W (h ▸ h2))
              (hdiff_B t1 h1 t3 h3 h13 u1 hu1 v1 hv1)
              (hdiff_B t1 h1 t3 h3 h13 u2 hu2 v1 hv1).symm
              (hdiff_B t1 h1 t3 h3 h13 u2 hu2 v2 hv2)
              (hF_B_other t3 h3 v2 hv2 t2 h2 h23)
              (hF_B_other t1 h1 u1 hu1 t2 h2 h12.symm).symm)
          ·
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (F t2).card)
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (F t3).card)
            have hvW := (Finset.mem_filter.mp hv).1
            have hwW := (Finset.mem_filter.mp hw).1
            have hu1v : u1 ≠ v := fun h => h12 (hF_uniq u1 hu1W t1 h1 t2 h2 hu1 (h ▸ hv))
            have hu2v : u2 ≠ v := fun h => h12 (hF_uniq u2 hu2W t1 h1 t2 h2 hu2 (h ▸ hv))
            have hu1w : u1 ≠ w := fun h => h13 (hF_uniq u1 hu1W t1 h1 t3 h3 hu1 (h ▸ hw))
            have hu2w : u2 ≠ w := fun h => h13 (hF_uniq u2 hu2W t1 h1 t3 h3 hu2 (h ▸ hw))
            have hvw : v ≠ w := fun h => h23 (hF_uniq v hvW t2 h2 t3 h3 hv (h ▸ hw))
            exact hBfree (five_cycle_of_vertices
              hu1v hu12 hu1w (fun h => hWT_disj u1 hu1W (h ▸ h2))
              hu2v.symm hvw (fun h => hWT_disj v hvW (h ▸ h2))
              hu2w (fun h => hWT_disj u2 hu2W (h ▸ h2)) (fun h => hWT_disj w hwW (h ▸ h2))
              (hdiff_B t1 h1 t2 h2 h12 u1 hu1 v hv)
              (hdiff_B t1 h1 t2 h2 h12 u2 hu2 v hv).symm
              (hdiff_B t1 h1 t3 h3 h13 u2 hu2 w hw)
              (hF_B_other t3 h3 w hw t2 h2 h23)
              (hF_B_other t1 h1 u1 hu1 t2 h2 h12.symm).symm)
      have ha_le := hF_le2 a haT
      have hb_le := hF_le2 b hbT
      have hc_le := hF_le2 c hcT
      by_cases hfa : (F a).card = 2
      · exact hsolve a b c haT hbT hcT hab hac hbc hfa (by omega)
      · by_cases hfb : (F b).card = 2
        · exact hsolve b a c hbT haT hcT hab.symm hbc hac hfb (by omega)
        · exact hsolve c a b hcT haT hbT hac.symm hbc.symm hab (by omega) (by omega)
  ·
    obtain ⟨u, hW2eq⟩ := Finset.card_eq_one.mp hW2c
    have hu2 : u ∈ W2 := by rw [hW2eq]; simp
    have huW : u ∈ W := hW2W hu2
    have hW01c : (W0 ∪ W1).card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    by_cases hW0ne : W0.Nonempty
    · obtain ⟨x, hx0⟩ := hW0ne
      by_cases hW1ne : W1.Nonempty
      · obtain ⟨y, hy1⟩ := hW1ne
        have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hy1)
        have hux : u ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx0)
        have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hdisj10 hy1 (h ▸ hx0)
        exact hRule3 x hx0 u huW y (Finset.mem_union_right W0 hy1) hux hyx huy
          (hRule1 u hu2 y (Finset.mem_union_right W2 hy1) huy)
      ·
        rw [Finset.not_nonempty_iff_eq_empty] at hW1ne
        have hW0c : W0.card = 3 := by rw [hW1ne] at hWsum; simp at hWsum; omega
        refine hnoR4 W hWS hWc ?_
        intro a ha b hb hab
        refine (hcov a (hWS ha) b (hWS hb) hab).resolve_right ?_
        have hmemW : ∀ z ∈ W, z = u ∨ z ∈ W0 := by
          intro z hz
          rw [← hWpart, hW2eq, hW1ne] at hz
          simpa using hz
        rcases hmemW a ha with hau | ha0 <;> rcases hmemW b hb with hbu | hb0
        · exact False.elim (hab (hau.trans hbu.symm))
        · rw [hau] at hab ⊢
          obtain ⟨x', hx'0, hx'b⟩ := exists_mem_ne (by omega : 2 ≤ W0.card) b
          have hux' : u ≠ x' := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx'0)
          exact hRule3 x' hx'0 u huW b (Finset.mem_union_left W1 hb0) hux' hx'b.symm hab
        · rw [hbu] at hab ⊢
          obtain ⟨x', hx'0, hx'a⟩ := exists_mem_ne (by omega : 2 ≤ W0.card) a
          have hux' : u ≠ x' := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx'0)
          intro hB
          exact hRule3 x' hx'0 u huW a (Finset.mem_union_left W1 ha0) hux' hx'a.symm hab.symm hB.symm
        · exact hRule4 (by omega) a ha0 b (Finset.mem_union_left W1 hb0) hab
    ·
      rw [Finset.not_nonempty_iff_eq_empty] at hW0ne
      have hW1c : W1.card = 3 := by rw [hW0ne] at hWsum; simp at hWsum; omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hW1eq⟩ := Finset.card_eq_three.mp hW1c
      have hx1 : x ∈ W1 := by rw [hW1eq]; simp
      have hy1 : y ∈ W1 := by rw [hW1eq]; simp
      have hz1 : z ∈ W1 := by rw [hW1eq]; simp
      have hux : u ≠ x := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hx1)
      have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hy1)
      have huz : u ≠ z := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hz1)
      have hBux : B.Adj u x := hRule1 u hu2 x (Finset.mem_union_right W2 hx1) hux
      have hBuy : B.Adj u y := hRule1 u hu2 y (Finset.mem_union_right W2 hy1) huy
      have hBuz : B.Adj u z := hRule1 u hu2 z (Finset.mem_union_right W2 hz1) huz
      have hnoB_W1 : ∀ a ∈ W1, ∀ b ∈ W1, ¬ B.Adj a b := by
        intro a ha b hb hBab
        have hab := B.ne_of_adj hBab
        obtain ⟨c, hc, hca, hcb⟩ := exists_third_mem (by omega : 3 ≤ W1.card) a b
        have haW := hW1W ha; have hbW := hW1W hb; have hcW := hW1W hc
        have hdb : 2 ≤ (B.neighborFinset b ∩ T).card := by
          have := hdegB_ge b hbW; have := (Finset.mem_filter.mp hb).2; omega
        have hdc : 2 ≤ (B.neighborFinset c ∩ T).card := by
          have := hdegB_ge c hcW; have := (Finset.mem_filter.mp hc).2; omega
        have hinter := card_inter_ge_of_subset (A := B.neighborFinset b ∩ T) (B := B.neighborFinset c ∩ T)
          Finset.inter_subset_right Finset.inter_subset_right
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset b ∩ T) ∩ (B.neighborFinset c ∩ T)).card)
        have ht_b := (Finset.mem_inter.mp ht).1
        have ht_c := (Finset.mem_inter.mp ht).2
        have htT : t ∈ T := (Finset.mem_inter.mp ht_b).2
        have hbt : B.Adj b t := (SimpleGraph.mem_neighborFinset B b t).mp (Finset.mem_inter.mp ht_b).1
        have hct : B.Adj c t := (SimpleGraph.mem_neighborFinset B c t).mp (Finset.mem_inter.mp ht_c).1
        have hua : u ≠ a := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ ha)
        have hub : u ≠ b := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hb)
        have huc : u ≠ c := fun h => Finset.disjoint_left.mp hdisj21 hu2 (h ▸ hc)
        exact hBfree (five_cycle_of_vertices
          huc (fun h => hWT_disj u huW (h ▸ htT)) hub hua
          (fun h => hWT_disj c hcW (h ▸ htT)) hcb hca
          (fun (h : t = b) => hWT_disj b hbW (h ▸ htT)) (fun (h : t = a) => hWT_disj a haW (h ▸ htT)) hab.symm
          (hRule1 u hu2 c (Finset.mem_union_right W2 hc) huc) hct hbt.symm hBab.symm
          (hRule1 u hu2 a (Finset.mem_union_right W2 ha) hua).symm)
      have hW1_Rcliq : IsCliqueOn R W1 := fun a ha b hb hab =>
        (hcov a (hWS (hW1W ha)) b (hWS (hW1W hb)) hab).resolve_right (hnoB_W1 a ha b hb)
      have hdx1 : (R.neighborFinset x ∩ T).card = 1 := (Finset.mem_filter.mp hx1).2
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset x ∩ T).card)
      have ha0T : a0 ∈ T := (Finset.mem_inter.mp ha0).2
      have hxa0 : R.Adj x a0 := (SimpleGraph.mem_neighborFinset R x a0).mp (Finset.mem_inter.mp ha0).1
      have hall_a0 : ∀ w ∈ W1, R.Adj w a0 := by
        intro w hw
        by_cases hwx : w = x
        · subst w; exact hxa0
        · have hdw1 : (R.neighborFinset w ∩ T).card = 1 := (Finset.mem_filter.mp hw).2
          obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by omega : 0 < (R.neighborFinset w ∩ T).card)
          have ha1T : a1 ∈ T := (Finset.mem_inter.mp ha1).2
          have hwa1 : R.Adj w a1 := (SimpleGraph.mem_neighborFinset R w a1).mp (Finset.mem_inter.mp ha1).1
          have heq := k3_no_cross_edge hRfree hTc hT (hWT_disj w (hW1W hw)) (hWT_disj x (hW1W hx1))
            (hW1_Rcliq w hw x hx1 hwx) ha1T ha0T hwa1 hxa0
          rwa [← heq]
      have ha0_not_W1 : a0 ∉ W1 := fun h => hWT_disj a0 (hW1W h) ha0T
      refine hnoR4 (insert a0 W1) (Finset.insert_subset (hTS ha0T) (hW1W.trans hWS))
        (by rw [Finset.card_insert_of_notMem ha0_not_W1, hW1c]) ?_
      intro a ha b hb hab
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha1 <;> rcases hb with rfl | hb1
      · exact False.elim (hab rfl)
      · exact (hall_a0 b hb1).symm
      · exact hall_a0 a ha1
      · exact hW1_Rcliq a ha1 b hb1 hab
  ·
    obtain ⟨u, v, huv, hW2eq⟩ := Finset.card_eq_two.mp hW2c
    have hu2 : u ∈ W2 := by rw [hW2eq]; simp
    have hv2 : v ∈ W2 := by rw [hW2eq]; simp
    have huW := hW2W hu2; have hvW := hW2W hv2
    have hBuv : B.Adj u v := hRule1 u hu2 v (Finset.mem_union_left W1 hv2) huv
    have hW01c : (W0 ∪ W1).card = 2 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    obtain ⟨x, y, hxy, hW01eq⟩ := Finset.card_eq_two.mp hW01c
    have hx01 : x ∈ W0 ∪ W1 := by rw [hW01eq]; simp
    have hy01 : y ∈ W0 ∪ W1 := by rw [hW01eq]; simp
    have hxW : x ∈ W := by rw [Finset.mem_union] at hx01; rcases hx01 with h | h; exact hW0W h; exact hW1W h
    have hyW : y ∈ W := by rw [Finset.mem_union] at hy01; rcases hy01 with h | h; exact hW0W h; exact hW1W h
    have hux : u ≠ x := fun h => by
      rw [Finset.mem_union] at hx01; rcases hx01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hu2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hu2 (h ▸ h1)
    have huy : u ≠ y := fun h => by
      rw [Finset.mem_union] at hy01; rcases hy01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hu2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hu2 (h ▸ h1)
    have hvx : v ≠ x := fun h => by
      rw [Finset.mem_union] at hx01; rcases hx01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hv2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hv2 (h ▸ h1)
    have hvy : v ≠ y := fun h => by
      rw [Finset.mem_union] at hy01; rcases hy01 with h0 | h1
      · exact Finset.disjoint_left.mp hdisj20 hv2 (h ▸ h0)
      · exact Finset.disjoint_left.mp hdisj21 hv2 (h ▸ h1)
    by_cases hboth1 : x ∈ W1 ∧ y ∈ W1
    · rcases hboth1 with ⟨hx1, hy1⟩
      have hdxB : 2 ≤ (B.neighborFinset x ∩ T).card := by
        have := hdegB_ge x hxW; have := (Finset.mem_filter.mp hx1).2; omega
      have hdyB : 2 ≤ (B.neighborFinset y ∩ T).card := by
        have := hdegB_ge y hyW; have := (Finset.mem_filter.mp hy1).2; omega
      have hinter := card_inter_ge_of_subset (A := B.neighborFinset x ∩ T) (B := B.neighborFinset y ∩ T)
        Finset.inter_subset_right Finset.inter_subset_right
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset x ∩ T) ∩ (B.neighborFinset y ∩ T)).card)
      have ht_x := (Finset.mem_inter.mp ht).1
      have ht_y := (Finset.mem_inter.mp ht).2
      have htT : t ∈ T := (Finset.mem_inter.mp ht_x).2
      have hxt : B.Adj x t := (SimpleGraph.mem_neighborFinset B x t).mp (Finset.mem_inter.mp ht_x).1
      have hyt : B.Adj y t := (SimpleGraph.mem_neighborFinset B y t).mp (Finset.mem_inter.mp ht_y).1
      exact hBfree (five_cycle_of_vertices
        huv huy (fun h => hWT_disj u huW (h ▸ htT)) hux
        hvy (fun h => hWT_disj v hvW (h ▸ htT)) hvx
        (fun h => hWT_disj y hyW (h ▸ htT)) hxy.symm (fun (h : t = x) => hWT_disj x hxW (h ▸ htT))
        hBuv (hRule1 v hv2 y (Finset.mem_union_right W2 hy1) hvy) hyt hxt.symm
        (hRule1 u hu2 x (Finset.mem_union_right W2 hx1) hux).symm)
    ·
      have hone0 : ∀ a b : V, a ∈ W0 → b ∈ W0 ∪ W1 → a ≠ b →
          u ≠ a → u ≠ b → v ≠ a → v ≠ b → False := by
        intro a b ha0 hb01 hab hua hub hva hvb
        have haW := hW0W ha0
        have hbW : b ∈ W := by rw [Finset.mem_union] at hb01; rcases hb01 with h | h; exact hW0W h; exact hW1W h
        have haB : B.Adj a u ∨ B.Adj a v := by
          by_contra hno
          push Not at hno
          have hRu := (hcov a (hWS haW) u (hWS huW) hua.symm).resolve_right hno.1
          have hRv := (hcov a (hWS haW) v (hWS hvW) hva.symm).resolve_right hno.2
          exact hRule2 a ha0 u hu2 v hv2 huv ⟨hRu, hRv⟩
        have hstep : ∀ p q : V, p ∈ W2 → q ∈ W2 → p ≠ q → B.Adj p q →
            p ≠ a → p ≠ b → q ≠ a → q ≠ b → B.Adj a p → False := by
          intro p q hp2 hq2 hpq hBpq hpa hpb hqa hqb hBap
          have hpW := hW2W hp2; have hqW := hW2W hq2
          rw [Finset.mem_union] at hb01
          rcases hb01 with hb0 | hb1
          ·
            have hbB : B.Adj b q ∨ B.Adj b p := by
              by_contra hno
              push Not at hno
              have hRq := (hcov b (hWS hbW) q (hWS hqW) hqb.symm).resolve_right hno.1
              have hRp := (hcov b (hWS hbW) p (hWS hpW) hpb.symm).resolve_right hno.2
              exact hRule2 b hb0 p hp2 q hq2 hpq ⟨hRp, hRq⟩
            rcases hbB with hBbq | hBbp
            ·
              obtain ⟨t, htT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
              exact hBfree (five_cycle_of_vertices
                hpa.symm hqa.symm hab (fun h => hWT_disj a haW (h ▸ htT))
                hpq hpb (fun h => hWT_disj p hpW (h ▸ htT))
                hqb (fun h => hWT_disj q hqW (h ▸ htT)) (fun h => hWT_disj b hbW (h ▸ htT))
                hBap hBpq hBbq.symm (hW0_allB b hb0 t htT) (hW0_allB a ha0 t htT).symm)
            ·
              have hdpB : 1 ≤ (B.neighborFinset p ∩ T).card := by
                have := hdegB_ge p hpW; have := (Finset.mem_filter.mp hp2).2; omega
              obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset p ∩ T).card)
              have ht1T : t1 ∈ T := (Finset.mem_inter.mp ht1).2
              have hpt1 : B.Adj p t1 := (SimpleGraph.mem_neighborFinset B p t1).mp (Finset.mem_inter.mp ht1).1
              obtain ⟨t2, ht2T, ht21⟩ := exists_mem_ne (by omega : 2 ≤ T.card) t1
              exact hBfree (five_cycle_of_vertices
                (fun (h : p = t1) => hWT_disj p hpW (h ▸ ht1T)) hpa (fun (h : p = t2) => hWT_disj p hpW (h ▸ ht2T)) hpb
                (fun (h : t1 = a) => hWT_disj a haW (h ▸ ht1T)) ht21.symm (fun (h : t1 = b) => hWT_disj b hbW (h ▸ ht1T))
                (fun (h : a = t2) => hWT_disj a haW (h ▸ ht2T)) hab (fun (h : t2 = b) => hWT_disj b hbW (h ▸ ht2T))
                hpt1 (hW0_allB a ha0 t1 ht1T).symm (hW0_allB a ha0 t2 ht2T)
                (hW0_allB b hb0 t2 ht2T).symm hBbp)
          ·
            have hdbB : 1 ≤ (B.neighborFinset b ∩ T).card := by
              have := hdegB_ge b hbW; have := (Finset.mem_filter.mp hb1).2; omega
            obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset b ∩ T).card)
            have htT : t ∈ T := (Finset.mem_inter.mp ht).2
            have hbt : B.Adj b t := (SimpleGraph.mem_neighborFinset B b t).mp (Finset.mem_inter.mp ht).1
            exact hBfree (five_cycle_of_vertices
              hpa.symm hqa.symm hab (fun h => hWT_disj a haW (h ▸ htT))
              hpq hpb (fun h => hWT_disj p hpW (h ▸ htT))
              hqb (fun h => hWT_disj q hqW (h ▸ htT)) (fun h => hWT_disj b hbW (h ▸ htT))
              hBap hBpq (hRule1 q hq2 b (Finset.mem_union_right W2 hb1) hqb) hbt (hW0_allB a ha0 t htT).symm)
        rcases haB with hBau | hBav
        · exact hstep u v hu2 hv2 huv hBuv hua hub hva hvb hBau
        · exact hstep v u hv2 hu2 huv.symm hBuv.symm hva hvb hua hub hBav
      rw [Finset.mem_union] at hx01 hy01
      rcases hx01 with hx0 | hx1
      · exact hone0 x y hx0 (by rw [hW01eq]; simp) hxy hux huy hvx hvy
      · rcases hy01 with hy0 | hy1
        · exact hone0 y x hy0 (by rw [hW01eq]; simp) hxy.symm huy hux hvy hvx
        · exact hboth1 ⟨hx1, hy1⟩
  ·
    obtain ⟨u, v, w, huv, huw, hvw, hW2eq⟩ := Finset.card_eq_three.mp hW2c
    have hu2 : u ∈ W2 := by rw [hW2eq]; simp
    have hv2 : v ∈ W2 := by rw [hW2eq]; simp
    have hw2 : w ∈ W2 := by rw [hW2eq]; simp
    have huW := hW2W hu2; have hvW := hW2W hv2; have hwW := hW2W hw2
    have hW01c : (W0 ∪ W1).card = 1 := by
      rw [Finset.card_union_of_disjoint hdisj10.symm]; omega
    obtain ⟨x, hW01eq⟩ := Finset.card_eq_one.mp hW01c
    have hx01 : x ∈ W0 ∪ W1 := by rw [hW01eq]; simp
    rw [Finset.mem_union] at hx01
    rcases hx01 with hx0 | hx1
    ·
      have hxW := hW0W hx0
      have hux : u ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hu2 (h ▸ hx0)
      have hvx : v ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hv2 (h ▸ hx0)
      have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hdisj20 hw2 (h ▸ hx0)
      have hstep : ∀ p q r : V, p ∈ W2 → q ∈ W2 → r ∈ W2 →
          p ≠ q → p ≠ r → q ≠ r → p ≠ x → q ≠ x → r ≠ x → B.Adj x p → False := by
        intro p q r hp2 hq2 hr2 hpq hpr hqr hpx hqx hrx hBxp
        have hpW := hW2W hp2; have hqW := hW2W hq2; have hrW := hW2W hr2
        have hdrB : 1 ≤ (B.neighborFinset r ∩ T).card := by
          have := hdegB_ge r hrW; have := (Finset.mem_filter.mp hr2).2; omega
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset r ∩ T).card)
        have htT : t ∈ T := (Finset.mem_inter.mp ht).2
        have hrt : B.Adj r t := (SimpleGraph.mem_neighborFinset B r t).mp (Finset.mem_inter.mp ht).1
        exact hBfree (five_cycle_of_vertices
          hpx.symm hqx.symm hrx.symm (fun h => hWT_disj x hxW (h ▸ htT))
          hpq hpr (fun h => hWT_disj p hpW (h ▸ htT))
          hqr (fun h => hWT_disj q hqW (h ▸ htT)) (fun h => hWT_disj r hrW (h ▸ htT))
          hBxp (hRule1 p hp2 q (Finset.mem_union_left W1 hq2) hpq)
          (hRule1 q hq2 r (Finset.mem_union_left W1 hr2) hqr) hrt (hW0_allB x hx0 t htT).symm)
      by_cases hBxu : B.Adj x u
      · exact hstep u v w hu2 hv2 hw2 huv huw hvw hux hvx hwx hBxu
      · by_cases hBxv : B.Adj x v
        · exact hstep v u w hv2 hu2 hw2 huv.symm hvw huw hvx hux hwx hBxv
        · have hRxu := (hcov x (hWS hxW) u (hWS huW) hux.symm).resolve_right hBxu
          have hRxv := (hcov x (hWS hxW) v (hWS hvW) hvx.symm).resolve_right hBxv
          exact hRule2 x hx0 u hu2 v hv2 huv ⟨hRxu, hRxv⟩
    ·
      refine hnoB4 W hWS hWc ?_
      intro a ha b hb hab
      have hmem : ∀ z ∈ W, z ∈ W2 ∨ z = x := by
        intro z hz
        rw [← hWpart, Finset.union_comm W1 W0, hW01eq] at hz
        simpa [or_comm] using hz
      rcases hmem a ha with ha2 | hax <;> rcases hmem b hb with hb2 | hbx
      · exact hRule1 a ha2 b (Finset.mem_union_left W1 hb2) hab
      · rw [hbx] at hab ⊢; exact hRule1 a ha2 x (Finset.mem_union_right W2 hx1) hab
      · rw [hax] at hab ⊢; exact (hRule1 b hb2 x (Finset.mem_union_right W2 hx1) hab.symm).symm
      · exact False.elim (hab (hax.trans hbx.symm))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
lemma two_color_k7_has_k4 {V : Type*} [Fintype V] [DecidableEq V]
    {R B : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel B.Adj]
    (hRfree : ¬ cycleGraph 5 ⊑ R) (hBfree : ¬ cycleGraph 5 ⊑ B)
    {S : Finset V} (hSc : S.card = 7) (hcov : CoversOn R B S) :
    ∃ Q ⊆ S, Q.card = 4 ∧ (IsCliqueOn R Q ∨ IsCliqueOn B Q) := by
  obtain ⟨T, hTS, hTc, hT⟩ := ramsey_k3_k3_6 (by omega : 6 ≤ S.card) hcov
  rcases hT with hTR | hTB
  · exact two_color_k7_k4_of_k3 hRfree hBfree hSc hcov hTS hTc hTR
  · have hcov' : CoversOn B R S := fun u hu v hv huv => (hcov u hu v hv huv).symm
    obtain ⟨Q, hQS, hQc, hQ⟩ := two_color_k7_k4_of_k3 hBfree hRfree hSc hcov' hTS hTc hTB
    exact ⟨Q, hQS, hQc, hQ.symm⟩

end Erdos556C5
