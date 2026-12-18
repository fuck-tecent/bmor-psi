import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Finset SimpleGraph

namespace WotwLq2d

def adjBool (x y : Fin 11) : Bool :=
  (x == 0 && y == 10) || (x == 10 && y == 0) ||
  (x == 1 && y == 9) || (x == 9 && y == 1) ||
  (x == 2 && y == 5) || (x == 5 && y == 2) ||
  (x == 2 && y == 7) || (x == 7 && y == 2) ||
  (x == 2 && y == 8) || (x == 8 && y == 2) ||
  (x == 3 && y == 6) || (x == 6 && y == 3) ||
  (x == 3 && y == 9) || (x == 9 && y == 3) ||
  (x == 3 && y == 10) || (x == 10 && y == 3) ||
  (x == 4 && y == 7) || (x == 7 && y == 4) ||
  (x == 4 && y == 8) || (x == 8 && y == 4) ||
  (x == 4 && y == 9) || (x == 9 && y == 4) ||
  (x == 4 && y == 10) || (x == 10 && y == 4) ||
  (x == 5 && y == 6) || (x == 6 && y == 5) ||
  (x == 5 && y == 8) || (x == 8 && y == 5) ||
  (x == 5 && y == 10) || (x == 10 && y == 5) ||
  (x == 6 && y == 7) || (x == 7 && y == 6) ||
  (x == 6 && y == 8) || (x == 8 && y == 6) ||
  (x == 6 && y == 10) || (x == 10 && y == 6) ||
  (x == 7 && y == 9) || (x == 9 && y == 7) ||
  (x == 7 && y == 10) || (x == 10 && y == 7) ||
  (x == 8 && y == 9) || (x == 9 && y == 8) ||
  (x == 8 && y == 10) || (x == 10 && y == 8) ||
  (x == 9 && y == 10) || (x == 10 && y == 9)

def G : SimpleGraph (Fin 11) where
  Adj x y := adjBool x y = true
  symm := ⟨fun x y h => by revert x y h; decide⟩
  loopless := ⟨fun x h => by revert x h; decide⟩

instance : DecidableRel G.Adj := fun x y => by
  change Decidable (adjBool x y = true)
  infer_instance

lemma conn : G.Connected := by
  have paths : ∀ x : Fin 11, x = 10 ∨ G.Adj x 10 ∨ ∃ y, G.Adj x y ∧ G.Adj y 10 := by decide
  have reach (x : Fin 11) : G.Reachable x 10 := by
    rcases paths x with rfl | h | ⟨y, h, k⟩
    · exact Reachable.rfl
    · exact h.reachable
    · exact h.reachable.trans k.reachable
  exact (connected_iff G).mpr ⟨fun x y => (reach x).trans (reach y).symm, inferInstance⟩

def degVal : Fin 11 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 3
  | 4 => 4
  | 5 => 4
  | 6 => 5
  | 7 => 5
  | 8 => 6
  | 9 => 6
  | 10 => 8

lemma degree_eq (v : Fin 11) [DecidableRel G.Adj] :
    G.degree v = degVal v := by
  have hsub : G.degree v = (Finset.univ.filter (fun w => adjBool v w = true)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
  rw [hsub]
  fin_cases v <;> decide

lemma two_dom_ge_six (D : Finset (Fin 11)) [DecidableRel G.Adj]
    (hD : ∀ v : Fin 11, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card) :
    6 ≤ D.card := by
  have hD' : ∀ v : Fin 11, v ∉ D → 2 ≤ (D.filter (fun w => adjBool v w = true)).card := by
    intro v hv
    have heq : D.filter (G.Adj v) = D.filter (fun w => adjBool v w = true) := by
      ext w
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [← heq]
    exact hD v hv
  by_contra hlt
  have hDle : D.card ≤ 5 := by omega
  have nbr_le (v : Fin 11) :
      (D.filter (fun w => adjBool v w = true)).card ≤
        (Finset.univ.filter (fun w => adjBool v w = true)).card := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
  have h0D : (0 : Fin 11) ∈ D := by
    by_contra h0
    have h1 := hD' 0 h0
    have h2 : (D.filter (fun w => adjBool 0 w = true)).card ≤ 1 := (nbr_le 0).trans (by decide)
    omega
  have h1D : (1 : Fin 11) ∈ D := by
    by_contra h1
    have h2 := hD' 1 h1
    have h3 : (D.filter (fun w => adjBool 1 w = true)).card ≤ 1 := (nbr_le 1).trans (by decide)
    omega
  let S : Finset (Fin 11) := (D.erase 0).erase 1
  have h0S : (0 : Fin 11) ∉ S := fun h => by
    simp only [S] at h
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have h1S : (1 : Fin 11) ∉ S := Finset.notMem_erase 1 _
  have hD_eq : D = insert 0 (insert 1 S) := by
    ext x
    simp only [Finset.mem_insert, S, Finset.mem_erase]
    by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;> simp [hx0, hx1, h0D, h1D]
  have hS_le : S.card ≤ 3 := by
    have hcard := hDle
    rw [hD_eq, Finset.card_insert_of_notMem (by simp [h0S]), Finset.card_insert_of_notMem h1S] at hcard
    omega
  have two_in (v : Fin 11) (hv : v ∉ S) (hv0 : v ≠ 0) (hv1 : v ≠ 1)
      (hno0 : adjBool v 0 = false) (hno1 : adjBool v 1 = false)
      (A : Finset (Fin 11)) (hA : ∀ w : Fin 11, adjBool v w = true → w ∈ A) :
      2 ≤ (S ∩ A).card := by
    have hvD : v ∉ D := by
      rw [hD_eq]
      simp [hv, hv0, hv1]
    have hsub : D.filter (fun w => adjBool v w = true) ⊆ S ∩ A := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hw0 : w ≠ 0 := by rintro rfl; simp [hno0] at hw
      have hw1 : w ≠ 1 := by rintro rfl; simp [hno1] at hw
      have hwS : w ∈ S := by simp [S, hw.1, hw0, hw1]
      exact Finset.mem_inter.mpr ⟨hwS, hA w hw.2⟩
    exact (hD' v hvD).trans (Finset.card_le_card hsub)
  have h2_cov : (2 : Fin 11) ∉ S → 2 ≤ (S ∩ ({5, 7, 8} : Finset (Fin 11))).card := fun h2 =>
    two_in 2 h2 (by decide) (by decide) (by decide) (by decide) {5, 7, 8} (by decide)
  have h3_cov : (3 : Fin 11) ∉ S → 2 ≤ (S ∩ ({6, 9, 10} : Finset (Fin 11))).card := fun h3 =>
    two_in 3 h3 (by decide) (by decide) (by decide) (by decide) {6, 9, 10} (by decide)
  have h4_cov : (4 : Fin 11) ∉ S → 2 ≤ (S ∩ ({7, 8, 9, 10} : Finset (Fin 11))).card := fun h4 =>
    two_in 4 h4 (by decide) (by decide) (by decide) (by decide) {7, 8, 9, 10} (by decide)
  have close_triple (a b c : Fin 11) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hbad : ∃ v : Fin 11, v ∉ ({0, 1, a, b, c} : Finset (Fin 11)) ∧
        (({0, 1, a, b, c} : Finset (Fin 11)).filter (fun w => adjBool v w = true)).card < 2) :
      False := by
    have hsub3 : ({a, b, c} : Finset (Fin 11)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, c} : Finset (Fin 11)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hSeq : S = {a, b, c} := (Finset.eq_of_subset_of_card_le hsub3 (hc3.symm ▸ hS_le)).symm
    have hDeq : D = {0, 1, a, b, c} := by rw [hD_eq, hSeq]
    rcases hbad with ⟨v, hv, hlt2⟩
    rw [← hDeq] at hv hlt2
    have h2 := hD' v hv
    omega
  have two_of_three (T : Finset (Fin 11)) (x y z : Fin 11)
      (hT : T ⊆ {x, y, z}) (hc : 2 ≤ T.card) :
      (x ∈ T ∧ y ∈ T) ∨ (x ∈ T ∧ z ∈ T) ∨ (y ∈ T ∧ z ∈ T) := by
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> by_cases hz : z ∈ T
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (Or.inl ⟨hx, hz⟩)
    · have hsub : T ⊆ {x} := fun w hw => by
        have := hT hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp [hy, hz] at hw ⊢
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton x).le
      omega
    · exact Or.inr (Or.inr ⟨hy, hz⟩)
    · have hsub : T ⊆ {y} := fun w hw => by
        have := hT hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp [hx, hz] at hw ⊢
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton y).le
      omega
    · have hsub : T ⊆ {z} := fun w hw => by
        have := hT hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp [hx, hy] at hw ⊢
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton z).le
      omega
    · have hsub : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
        have := hT hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> contradiction
      simp [hsub] at hc
  by_cases h2 : (2 : Fin 11) ∈ S <;> by_cases h3 : (3 : Fin 11) ∈ S
  · by_cases h4 : (4 : Fin 11) ∈ S
    · exact close_triple 2 3 4 (by decide) (by decide) (by decide) h2 h3 h4
        ⟨5, by decide, by decide⟩
    · have hge := h4_cov h4
      have hdisj0 : Disjoint ({2, 3} : Finset (Fin 11)) ({7, 8, 9, 10} : Finset (Fin 11)) := by decide
      have hdisj1 : Disjoint ({2, 3} : Finset (Fin 11)) (S ∩ {7, 8, 9, 10}) :=
        hdisj0.mono_right Finset.inter_subset_right
      have hsub : {2, 3} ∪ (S ∩ {7, 8, 9, 10}) ⊆ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl <;> assumption
        · exact (Finset.mem_inter.mp hx2).1
      have hc := (Finset.card_le_card hsub).trans hS_le
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_pair (by decide)] at hc
      omega
  · have hge := h3_cov h3
    rcases two_of_three (S ∩ {6, 9, 10}) 6 9 10 Finset.inter_subset_right hge with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact close_triple 2 6 9 (by decide) (by decide) (by decide) h2
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 ⟨4, by decide, by decide⟩
    · exact close_triple 2 6 10 (by decide) (by decide) (by decide) h2
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 ⟨4, by decide, by decide⟩
    · exact close_triple 2 9 10 (by decide) (by decide) (by decide) h2
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 ⟨6, by decide, by decide⟩
  · have hge := h2_cov h2
    rcases two_of_three (S ∩ {5, 7, 8}) 5 7 8 Finset.inter_subset_right hge with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact close_triple 3 5 7 (by decide) (by decide) (by decide) h3
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 ⟨4, by decide, by decide⟩
    · exact close_triple 3 5 8 (by decide) (by decide) (by decide) h3
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 ⟨4, by decide, by decide⟩
    · exact close_triple 3 7 8 (by decide) (by decide) (by decide) h3
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 ⟨5, by decide, by decide⟩
  · have h2g := h2_cov h2
    have h3g := h3_cov h3
    have hdisj0 : Disjoint ({5, 7, 8} : Finset (Fin 11)) ({6, 9, 10} : Finset (Fin 11)) := by decide
    have hdisj : Disjoint (S ∩ {5, 7, 8}) (S ∩ {6, 9, 10}) :=
      hdisj0.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsub : (S ∩ {5, 7, 8}) ∪ (S ∩ {6, 9, 10}) ⊆ S :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hc := (Finset.card_le_card hsub).trans hS_le
    rw [Finset.card_union_of_disjoint hdisj] at hc
    omega

end WotwLq2d

theorem Conjectures.Cuts.Refute1bf4ca3b54bdb5f131756c47 : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card V → 
      let γ := sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧
        ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card}
      let d := (Finset.univ.val.map (fun v : V => G.degree v)).sort (· ≤ ·)
      let m := Finset.univ.sup (fun v : V =>
        (Finset.univ.filter (fun w => G.degree w = G.degree v)).card)
      let a := (Finset.univ.filter (fun v : V => G.degree v ≤ 2)).card
      let i := max 1 (Fintype.card V / 4)
      γ + 1 ≤ m * (d.getD (i-1) 0 + a)) := by
  intro H
  have hinst := H (Fin 11) WotwLq2d.G WotwLq2d.conn (by decide)
  dsimp only at hinst
  have hdeg : ∀ v : Fin 11, WotwLq2d.G.degree v = WotwLq2d.degVal v := fun v =>
    WotwLq2d.degree_eq v
  have hγ : 6 ≤ sInf {k : ℕ | ∃ D : Finset (Fin 11), D.card = k ∧
      ∀ v : Fin 11, v ∉ D → 2 ≤ (D.filter (WotwLq2d.G.Adj v)).card} := by
    apply le_csInf
    · refine ⟨11, Finset.univ, by decide, fun v hv => (hv (Finset.mem_univ v)).elim⟩
    · rintro k ⟨D, rfl, hD⟩
      exact WotwLq2d.two_dom_ge_six D hD
  have hm : Finset.univ.sup (fun v : Fin 11 =>
      (Finset.univ.filter (fun w => WotwLq2d.G.degree w = WotwLq2d.G.degree v)).card) = 2 := by
    have heq : Finset.univ.sup (fun v : Fin 11 =>
        (Finset.univ.filter (fun w => WotwLq2d.G.degree w = WotwLq2d.G.degree v)).card) =
        Finset.univ.sup (fun v : Fin 11 =>
        (Finset.univ.filter (fun w => WotwLq2d.degVal w = WotwLq2d.degVal v)).card) := by
      congr 1; funext v; congr 1; ext w
      simp [hdeg]
    rw [heq]
    decide
  have ha : (Finset.univ.filter (fun v : Fin 11 => WotwLq2d.G.degree v ≤ 2)).card = 2 := by
    have heq : Finset.univ.filter (fun v : Fin 11 => WotwLq2d.G.degree v ≤ 2) =
        Finset.univ.filter (fun v : Fin 11 => WotwLq2d.degVal v ≤ 2) := by
      ext v; simp [hdeg]
    rw [heq]
    decide
  have hd : ((Finset.univ.val.map (fun v : Fin 11 => WotwLq2d.G.degree v)).sort (· ≤ ·)) =
      [1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8] := by
    have hmap : (Finset.univ.val.map (fun v : Fin 11 => WotwLq2d.G.degree v)) =
        (Finset.univ.val.map (fun v : Fin 11 => WotwLq2d.degVal v)) := by
      congr 1; funext v; exact hdeg v
    have hval : (Finset.univ : Finset (Fin 11)).val.map WotwLq2d.degVal =
        ([1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8] : List ℕ) := by
      decide
    rw [hmap, hval, Multiset.coe_sort]
    exact List.mergeSort_eq_self (r := (· ≤ ·)) (by decide)
  have hi : max 1 (Fintype.card (Fin 11) / 4) - 1 = 1 := by decide
  rw [hm, ha, hd, hi] at hinst
  change _ ≤ _ at hinst
  simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hinst
  omega
