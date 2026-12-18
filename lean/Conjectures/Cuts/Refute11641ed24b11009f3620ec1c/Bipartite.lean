import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Graph
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/- 从零重写的二部子图上界。六点局部约束与公开反例的人类数学论证一致。 -/

namespace Independent180
open Finset

theorem same_in_row (c : PartialColor (Fin 81)) (s : Fin 81) (b : Fin 2) :
    sameNeighbors witnessGraph c s b ⊆ row s := by
  intro v hv
  exact (mem_sameNeighbors witnessGraph c s v b).mp hv |>.1

theorem clique_few (c : PartialColor (Fin 81)) (hc : Good witnessGraph c)
    (s : Fin 81)
    (clique : ∀ u ∈ row s, ∀ v ∈ row s, u ≠ v → witnessGraph.Adj u v)
    (b : Fin 2) : (sameNeighbors witnessGraph c s b).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro u hu v hv
  by_contra hne
  obtain ⟨_, hub⟩ := (mem_sameNeighbors witnessGraph c s u b).mp hu
  obtain ⟨_, hvb⟩ := (mem_sameNeighbors witnessGraph c s v b).mp hv
  exact hc u v b (clique u (same_in_row c s b hu) v (same_in_row c s b hv) hne) hub hvb

theorem small_row_few (c : PartialColor (Fin 81)) (s : Fin 81)
    (small : (row s).card ≤ 2) : ∃ b, (sameNeighbors witnessGraph c s b).card ≤ 1 := by
  classical
  have dis : Disjoint (sameNeighbors witnessGraph c s 0) (sameNeighbors witnessGraph c s 1) := by
    apply disjoint_left.mpr
    intro v h0 h1
    have h := ((mem_sameNeighbors witnessGraph c s v 0).mp h0).2.symm.trans
      ((mem_sameNeighbors witnessGraph c s v 1).mp h1).2
    cases h
  have sub : sameNeighbors witnessGraph c s 0 ∪ sameNeighbors witnessGraph c s 1 ⊆ row s :=
    union_subset (same_in_row c s 0) (same_in_row c s 1)
  have bound := (card_le_card sub).trans small
  rw [card_union_of_disjoint dis] at bound
  by_cases h : (sameNeighbors witnessGraph c s 0).card ≤ 1
  · exact ⟨0, h⟩
  · exact ⟨1, by omega⟩

theorem S_few (c : PartialColor (Fin 81)) (hc : Good witnessGraph c) :
    ∀ s ∈ S, ∃ b, (sameNeighbors witnessGraph c s b).card ≤ 1 := by
  intro s hs
  by_cases hz : s = 2
  · subst s
    exact ⟨0, clique_few c hc 2 z_clique 0⟩
  by_cases hy : s = 5
  · subst s
    exact ⟨0, clique_few c hc 5 y_clique 0⟩
  exact small_row_few c s (S_small_rows s hs hz hy)

def agree (a b : Option (Fin 2)) : Prop := a = none ∨ b = none ∨ a = b
def differ (a b : Option (Fin 2)) : Prop := a = none ∨ b = none ∨ a ≠ b

instance (a b : Option (Fin 2)) : Decidable (agree a b) := inferInstanceAs (Decidable (a = none ∨ b = none ∨ a = b))
instance (a b : Option (Fin 2)) : Decidable (differ a b) := inferInstanceAs (Decidable (a = none ∨ b = none ∨ a ≠ b))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem six_bound : ∀ c : PartialColor (Fin 6),
    agree (c 0) (c 1) → agree (c 0) (c 3) →
    agree (c 1) (c 4) → agree (c 1) (c 5) →
    agree (c 2) (c 4) → agree (c 2) (c 5) →
    differ (c 2) (c 3) → differ (c 4) (c 5) →
    (selected c).card ≤ 4 := by decide

theorem two_ne_same : ∀ a b k : Fin 2, a ≠ k → b ≠ k → a = b := by decide

theorem port_agree (c : PartialColor (Fin 81)) (hc : Good witnessGraph c)
    (s a b : Fin 81) (hs : s ∈ selected c)
    (hsa : witnessGraph.Adj s a) (hsb : witnessGraph.Adj s b) :
    agree (c a) (c b) := by
  classical
  cases ha : c a with
  | none => exact Or.inl rfl
  | some ca =>
    cases hb : c b with
    | none => exact Or.inr (Or.inl rfl)
    | some cb =>
      cases hcs : c s with
      | none => exact ((mem_selected c s).mp hs hcs).elim
      | some cs =>
        have na : ca ≠ cs := fun h => hc s a cs hsa hcs (ha.trans (congrArg some h))
        have nb : cb ≠ cs := fun h => hc s b cs hsb hcs (hb.trans (congrArg some h))
        exact Or.inr (Or.inr (congrArg some (two_ne_same ca cb cs na nb)))

theorem edge_differ (c : PartialColor (Fin 81)) (hc : Good witnessGraph c)
    (a b : Fin 81) (hab : witnessGraph.Adj a b) : differ (c a) (c b) := by
  cases ha : c a with
  | none => exact Or.inl rfl
  | some ca =>
    cases hb : c b with
    | none => exact Or.inr (Or.inl rfl)
    | some cb =>
      refine Or.inr (Or.inr ?_)
      intro he
      have eq : ca = cb := Option.some.inj he
      exact hc a b ca hab ha (hb.trans (congrArg some eq.symm))

theorem selected_clique (c : PartialColor (Fin 81)) (hc : Good witnessGraph c)
    (s : Fin 81) (hs : s ∈ selected c)
    (clique : ∀ u ∈ row s, ∀ v ∈ row s, u ≠ v → witnessGraph.Adj u v) :
    (selected c ∩ row s).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hus, hur⟩ := mem_inter.mp hu
  obtain ⟨hvs, hvr⟩ := mem_inter.mp hv
  by_contra ne
  cases hcs : c s with
  | none => exact (mem_selected c s).mp hs hcs
  | some cs =>
    cases hcu : c u with
    | none => exact (mem_selected c u).mp hus hcu
    | some cu =>
      cases hcv : c v with
      | none => exact (mem_selected c v).mp hvs hcv
      | some cv =>
        have nu : cu ≠ cs := fun h => hc s u cs hur hcs (hcu.trans (congrArg some h))
        have nv : cv ≠ cs := fun h => hc s v cs hvr hcs (hcv.trans (congrArg some h))
        have eq := two_ne_same cu cv cs nu nv
        exact hc u v cu (clique u hur v hvr ne) hcu (hcv.trans (congrArg some eq.symm))

theorem cell_bound (c : PartialColor (Fin 81)) (hc : Good witnessGraph c)
    (hs : S ⊆ selected c) (g : Fin 4) : (selected c ∩ cellSet g).card ≤ 4 := by
  classical
  let d : PartialColor (Fin 6) := c ∘ cell g
  have ha (i : Fin 6) : agree (c (cell g (pair i).1)) (c (cell g (pair i).2)) :=
    port_agree c hc (cellPort g i) _ _ (hs (cell_port_S g i))
      (cell_port_edges g i).1 (cell_port_edges g i).2
  have bound : (selected d).card ≤ 4 :=
    six_bound d (ha 0) (ha 1) (ha 2) (ha 3) (ha 4) (ha 5)
      (edge_differ c hc _ _ (cell_direct g).1) (edge_differ c hc _ _ (cell_direct g).2)
  have image : (selected d).image (cell g) = selected c ∩ cellSet g := by
    ext v
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨(mem_selected c _).mpr ((mem_selected d i).mp hi),
        mem_image_of_mem _ (mem_univ _)⟩
    · intro h
      obtain ⟨hcv, hvg⟩ := mem_inter.mp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp hvg
      exact mem_image.mpr ⟨i, (mem_selected d i).mpr ((mem_selected c _).mp hcv), rfl⟩
  rw [← image, card_image_of_injective _ (cell_injective g)]
  exact bound

def blockBudget (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 45
  | 1 | 2 => 1
  | 3 => 5
  | _ => 4

theorem budget_sum : (∑ i : Fin 8, blockBudget i) = 68 := by decide

theorem selected_bound (d : PartialColor (Fin 81)) (hd : Good witnessGraph d) :
    (selected d).card ≤ 68 := by
  classical
  obtain ⟨c, hc, hs, maximum⟩ := normalized witnessGraph S S_independent S_few
  have bound (i : Fin 8) : (selected c ∩ block i).card ≤ blockBudget i := by
    fin_cases i
    · change (selected c ∩ S).card ≤ 45
      rw [← card_S]
      exact card_le_card inter_subset_right
    · change (selected c ∩ C0).card ≤ 1
      simpa only [row_z] using selected_clique c hc 2 (hs (by decide)) z_clique
    · change (selected c ∩ C1).card ≤ 1
      simpa only [row_y] using selected_clique c hc 5 (hs (by decide)) y_clique
    · change (selected c ∩ T).card ≤ 5
      rw [← card_T]
      exact card_le_card inter_subset_right
    · exact cell_bound c hc hs 0
    · exact cell_bound c hc hs 1
    · exact cell_bound c hc hs 2
    · exact cell_bound c hc hs 3
  have cover : selected c = univ.biUnion (fun i => selected c ∩ block i) := by
    rw [← inter_biUnion, cover_blocks, inter_univ]
  have total : (selected c).card ≤ 68 := by
    rw [cover]
    apply card_biUnion_le.trans
    calc
      (∑ i : Fin 8, (selected c ∩ block i).card) ≤ ∑ i : Fin 8, blockBudget i :=
        sum_le_sum (fun i _ => bound i)
      _ = 68 := budget_sum
  exact (maximum d hd).trans total

theorem colorable_induce_bound (X : Finset (Fin 81))
    (hX : (witnessGraph.induce (X : Set (Fin 81))).Colorable 2) : X.card ≤ 68 := by
  classical
  obtain ⟨C⟩ := hX
  let d : PartialColor (Fin 81) := fun v => if hv : v ∈ X then some (C ⟨v, hv⟩) else none
  have hd : Good witnessGraph d := by
    intro u v k huv hu hv
    by_cases huX : u ∈ X
    · by_cases hvX : v ∈ X
      · have hCu : C ⟨u, huX⟩ = k := by simpa [d, huX] using hu
        have hCv : C ⟨v, hvX⟩ = k := by simpa [d, hvX] using hv
        have edge : (witnessGraph.induce (X : Set (Fin 81))).Adj ⟨u, huX⟩ ⟨v, hvX⟩ := huv
        exact C.valid edge (hCu.trans hCv.symm)
      · simp [d, hvX] at hv
    · simp [d, huX] at hu
  have eq : selected d = X := by
    ext v
    by_cases hv : v ∈ X <;> simp [d, hv]
  have bound := selected_bound d hd
  rwa [eq] at bound

theorem bipartite_upper :
    sSup {m : ℕ | ∃ X : Finset (Fin 81), X.card = m ∧
      (witnessGraph.induce (X : Set (Fin 81))).Colorable 2} ≤ 68 := by
  apply csSup_le'
  rintro m ⟨X, rfl, hX⟩
  exact colorable_induce_bound X hX

end Independent180
