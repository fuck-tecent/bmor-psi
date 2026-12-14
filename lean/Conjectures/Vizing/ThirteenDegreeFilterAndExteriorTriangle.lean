import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

namespace ThirteenDegAux

open Finset
open scoped Classical

private def dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) : Prop :=
  ∃ u ∈ X, u = z ∨ K.Adj u z

private def minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) : Prop :=
  IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n

private def critical {A : Type} [Fintype A] (K : SimpleGraph A) (n : ℕ) : Prop :=
  ∀ u v : A, u ≠ v → ¬ K.Adj u v → minD (K ⊔ SimpleGraph.edge u v) Finset.univ (n - 1)

private def link {A : Type} (G : SimpleGraph A) (x y : A) : Prop :=
  ∃ w, (x = w ∨ G.Adj x w) ∧ (y = w ∨ G.Adj y w)

private def small {A : Type} (G : SimpleGraph A) : Prop :=
  ∀ x y z : A, link G x y ∨ link G y z ∨ link G x z

private noncomputable def cN {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V :=
  Finset.univ.filter (fun u => u = x ∨ G.Adj x u)

private lemma mem_cN_of_see {V : Type} [Fintype V] (G : SimpleGraph V) {u w : V}
    (h : u = w ∨ G.Adj u w) : u ∈ cN G w :=
  mem_filter.mpr ⟨mem_univ _, h.imp id SimpleGraph.Adj.symm⟩

private lemma card_cN {V : Type} [Fintype V] (G : SimpleGraph V) (x : V) :
    (cN G x).card = (Finset.univ.filter (G.Adj x)).card + 1 := by
  have heq : cN G x = insert x (Finset.univ.filter (G.Adj x)) := by
    ext u
    simp only [cN, mem_filter, mem_univ, true_and, mem_insert]
  have hx : x ∉ Finset.univ.filter (G.Adj x) := by
    simp only [mem_filter, mem_univ, true_and]
    exact G.loopless.irrefl x
  rw [heq, card_insert_of_notMem hx]

private lemma card_ext {V : Type} [Fintype V] (G : SimpleGraph V) (x : V)
    (hV : Fintype.card V = 13) :
    (Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u).card +
      (Finset.univ.filter (G.Adj x)).card + 1 = 13 := by
  have hdisj : Disjoint (cN G x) (Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [cN, mem_filter, mem_univ, true_and] at hu1 hu2
    rcases hu1 with rfl | hadj
    · exact hu2.1 rfl
    · exact hu2.2 hadj
  have hunion : cN G x ∪ (Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u) = Finset.univ := by
    ext u
    simp only [cN, mem_union, mem_filter, mem_univ, true_and, iff_true]
    tauto
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, hV, card_cN] at h1
  omega

private lemma link_symm {V : Type} (G : SimpleGraph V) {x y : V} (h : link G x y) :
    link G y x := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, h2, h1⟩

private lemma link_refl {V : Type} (G : SimpleGraph V) (x : V) : link G x x :=
  ⟨x, Or.inl rfl, Or.inl rfl⟩

private lemma mem_cN_symm {V : Type} [Fintype V] (G : SimpleGraph V) (x u : V) :
    u ∈ cN G x ↔ x ∈ cN G u := by
  simp only [cN, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm

private lemma link_iff_inter {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) :
    link G x y ↔ (cN G x ∩ cN G y).Nonempty := by
  simp only [link, Finset.Nonempty, mem_inter, cN, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, h1, h2⟩
    refine ⟨w, ?_, ?_⟩
    · rcases h1 with rfl | h; exact Or.inl rfl; exact Or.inr h
    · rcases h2 with rfl | h; exact Or.inl rfl; exact Or.inr h
  · rintro ⟨w, h1, h2⟩
    refine ⟨w, ?_, ?_⟩
    · rcases h1 with rfl | h; exact Or.inl rfl; exact Or.inr h
    · rcases h2 with rfl | h; exact Or.inl rfl; exact Or.inr h

private lemma edge_adj_iff {V : Type} (u v a b : V) :
    (SimpleGraph.edge u v).Adj a b ↔ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ a ≠ b := by
  simp [SimpleGraph.edge_adj]

private lemma not_dom_size_le_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : minD G Finset.univ 4) (X : Finset V) (hX : X.card ≤ 3) :
    ∃ z : V, ¬ dom G X z := by
  by_contra hall
  push Not at hall
  have h4 : 4 ≤ X.card := hG.2 ⟨X, rfl, fun z _ => hall z⟩
  omega

-- Part 1: ∃ x, 4 ≤ deg x
private lemma exists_deg_ge_four {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 13) (hG : minD G Finset.univ 4) (hcrit : critical G 4)
    (hsmall : small G) :
    ∃ x : V, 4 ≤ (Finset.univ.filter (G.Adj x)).card := by
  by_contra hall
  push Not at hall
  have hle3 : ∀ x : V, (Finset.univ.filter (G.Adj x)).card ≤ 3 := fun x => by
    have := hall x; omega
  have hneV : (Finset.univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hV]; omega
  obtain ⟨u, _⟩ := hneV
  have hext_pos : 0 < (Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w).card := by
    have := card_ext G u hV; have := hle3 u; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hext_pos
  have hv' := (mem_filter.mp hv).2
  obtain ⟨S, hScard, hSdom⟩ := (hcrit u v hv'.1.symm hv'.2).1
  have hS3 : S.card = 3 := hScard
  obtain ⟨z, hzNot⟩ := not_dom_size_le_three G hG S (by omega)
  have hcov_rest : ∀ y : V, y ≠ z → dom G S y := by
    intro y hyz
    obtain ⟨a, haS, hay⟩ := hSdom y (mem_univ _)
    rcases hay with rfl | hadj
    · exact ⟨a, haS, Or.inl rfl⟩
    · rcases hadj with hGadj | hedge
      · exact ⟨a, haS, Or.inr hGadj⟩
      · rw [edge_adj_iff] at hedge
        -- Also z must be covered via edge u v
        obtain ⟨b, hbS, hbz⟩ := hSdom z (mem_univ _)
        have hbz_e : (SimpleGraph.edge u v).Adj b z := by
          rcases hbz with rfl | hb2
          · exact (hzNot ⟨b, hbS, Or.inl rfl⟩).elim
          · rcases hb2 with hG2 | he2
            · exact (hzNot ⟨b, hbS, Or.inr hG2⟩).elim
            · exact he2
        rw [edge_adj_iff] at hbz_e
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hbz_e.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hyz rfl).elim
          · exact ⟨b, hbS, Or.inl rfl⟩
        · rcases hbz_e.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨b, hbS, Or.inl rfl⟩
          · exact (hyz rfl).elim
  have hsub : Finset.univ.erase z ⊆ S.biUnion (cN G) := by
    intro y hy
    obtain ⟨a, haS, hay⟩ := hcov_rest y (mem_erase.mp hy).1
    refine mem_biUnion.mpr ⟨a, haS, ?_⟩
    simp only [cN, mem_filter, mem_univ, true_and]
    rcases hay with rfl | h; exact Or.inl rfl; exact Or.inr h
  have hcard_erase : (Finset.univ.erase z).card = 12 := by
    rw [card_erase_of_mem (mem_univ z), card_univ, hV]
  have hsum_le : ∑ a ∈ S, (cN G a).card ≤ 12 := by
    calc ∑ a ∈ S, (cN G a).card
        ≤ ∑ _a ∈ S, 4 := Finset.sum_le_sum fun a _ => by rw [card_cN]; have := hle3 a; omega
      _ = S.card * 4 := by simp
      _ = 12 := by rw [hS3]
  have hbi_ge : 12 ≤ (S.biUnion (cN G)).card := hcard_erase ▸ Finset.card_le_card hsub
  have hbi_eq : (S.biUnion (cN G)).card = ∑ a ∈ S, (cN G a).card := by
    have hle := Finset.card_biUnion_le (s := S) (t := cN G)
    omega
  -- Extract 3 distinct elements from S
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS3
  -- Pairwise disjoint closed neighborhoods!
  have hdisj_pair : ∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ ({a, b, c} : Finset V),
      x ≠ y → Disjoint (cN G x) (cN G y) := by
    intro x hx y hy hxy
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨w, hwx, hwy⟩ := hnd
    have hlt_bi : (({a, b, c} : Finset V).biUnion (cN G)).card <
        ∑ t ∈ ({a, b, c} : Finset V), (cN G t).card := by
      have h1 : (cN G x ∪ cN G y).card < (cN G x).card + (cN G y).card := by
        have hpos : 0 < (cN G x ∩ cN G y).card :=
          Finset.card_pos.mpr ⟨w, mem_inter.mpr ⟨hwx, hwy⟩⟩
        have := Finset.card_union_add_card_inter (cN G x) (cN G y)
        omega
      let S' := ({a, b, c} : Finset V) \ {x, y}
      have hU : ({a, b, c} : Finset V) = {x, y} ∪ S' := by
        ext t
        simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton]
        by_cases ht : t = x ∨ t = y
        · rcases ht with rfl | rfl
          · simpa [mem_insert, mem_singleton] using hx
          · simpa [mem_insert, mem_singleton] using hy
        · simp [ht]
      have hdisjS : Disjoint ({x, y} : Finset V) S' := disjoint_sdiff
      have hsum_sp : ∑ t ∈ ({a, b, c} : Finset V), (cN G t).card =
          (cN G x).card + (cN G y).card + ∑ t ∈ S', (cN G t).card := by
        rw [hU, Finset.sum_union hdisjS, Finset.sum_pair hxy]
      have hbi_sp : (({a, b, c} : Finset V).biUnion (cN G)).card ≤
          (cN G x ∪ cN G y).card + (S'.biUnion (cN G)).card := by
        rw [hU, Finset.union_biUnion, Finset.biUnion_insert, Finset.singleton_biUnion]
        exact Finset.card_union_le _ _
      have hS'_le := Finset.card_biUnion_le (s := S') (t := cN G)
      omega
    omega
  have h1 : ¬ link G a b := by
    rw [link_iff_inter, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
    exact hdisj_pair a (by simp) b (by simp) hab
  have h2 : ¬ link G b c := by
    rw [link_iff_inter, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
    exact hdisj_pair b (by simp) c (by simp) hbc
  have h3 : ¬ link G a c := by
    rw [link_iff_inter, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
    exact hdisj_pair a (by simp) c (by simp) hac
  rcases hsmall a b c with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

-- Helper: if ext x can be covered by at most 2 vertices, contradiction with minD 4!
private lemma ext_not_covered_by_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : minD G Finset.univ 4) (x w1 w2 : V)
    (hcov : ∀ u ∈ Finset.univ.filter (fun u => u ≠ x ∧ ¬ G.Adj x u),
      u ∈ cN G w1 ∨ u ∈ cN G w2) : False := by
  have hall : ∀ z ∈ (Finset.univ : Finset V), dom G ({x, w1, w2} : Finset V) z := by
    intro z _
    by_cases hzx : z = x ∨ G.Adj x z
    · exact ⟨x, by simp, hzx.imp Eq.symm id⟩
    · push Not at hzx
      have hz_ext : z ∈ Finset.univ.filter (fun u => u ≠ x ∧ ¬ G.Adj x u) :=
        mem_filter.mpr ⟨mem_univ _, hzx.1, hzx.2⟩
      rcases hcov z hz_ext with h1 | h2
      · simp only [cN, mem_filter, mem_univ, true_and] at h1
        exact ⟨w1, by simp, h1.imp Eq.symm id⟩
      · simp only [cN, mem_filter, mem_univ, true_and] at h2
        exact ⟨w2, by simp, h2.imp Eq.symm id⟩
  have h4 : 4 ≤ ({x, w1, w2} : Finset V).card := hG.2 ⟨{x, w1, w2}, rfl, hall⟩
  have hle : ({x, w1, w2} : Finset V).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  omega

-- Part 2: ∀ x, deg x ≤ 8
private lemma deg_le_eight {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 13) (hG : minD G Finset.univ 4) (hsmall : small G) (x : V) :
    (Finset.univ.filter (G.Adj x)).card ≤ 8 := by
  by_contra hgt
  push Not at hgt
  set E := Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u
  have hE_le : E.card ≤ 3 := by
    have hce := card_ext G x hV
    change E.card + (Finset.univ.filter (G.Adj x)).card + 1 = 13 at hce
    omega
  by_cases h2 : E.card ≤ 2
  · have hcov : ∀ z ∈ (Finset.univ : Finset V), dom G (insert x E) z := by
      intro z _
      by_cases hzx : z = x ∨ G.Adj x z
      · exact ⟨x, mem_insert_self _ _, hzx.imp Eq.symm id⟩
      · push Not at hzx
        exact ⟨z, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hzx.1, hzx.2⟩), Or.inl rfl⟩
    have h4 : 4 ≤ (insert x E).card := hG.2 ⟨insert x E, rfl, hcov⟩
    have hle := card_insert_le x E
    omega
  · have hE3 : E.card = 3 := by omega
    obtain ⟨a, b, c, _, _, _, hEeq⟩ := Finset.card_eq_three.mp hE3
    rcases hsmall a b c with ⟨w, ha, hb⟩ | ⟨w, hb, hc⟩ | ⟨w, ha, hc⟩
    · refine ext_not_covered_by_two G hG x w c fun u hu => ?_
      change u ∈ E at hu; rw [hEeq] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (mem_cN_of_see G ha)
      · exact Or.inl (mem_cN_of_see G hb)
      · exact Or.inr (mem_cN_of_see G (Or.inl rfl))
    · refine ext_not_covered_by_two G hG x w a fun u hu => ?_
      change u ∈ E at hu; rw [hEeq] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr (mem_cN_of_see G (Or.inl rfl))
      · exact Or.inl (mem_cN_of_see G hb)
      · exact Or.inl (mem_cN_of_see G hc)
    · refine ext_not_covered_by_two G hG x w b fun u hu => ?_
      change u ∈ E at hu; rw [hEeq] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (mem_cN_of_see G ha)
      · exact Or.inr (mem_cN_of_see G (Or.inl rfl))
      · exact Or.inl (mem_cN_of_see G hc)

-- Part 3: (∀ x y, link G x y) → ∀ x, deg x ≤ 6
private lemma deg_le_six_of_all_link {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 13) (hG : minD G Finset.univ 4) (hlink : ∀ x y, link G x y) (x : V) :
    (Finset.univ.filter (G.Adj x)).card ≤ 6 := by
  have hsmall : small G := fun a b _ => Or.inl (hlink a b)
  have hle8 := deg_le_eight G hV hG hsmall x
  by_contra hgt
  push Not at hgt
  set E := Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u
  have hE_eq : E.card = 4 ∨ E.card = 5 := by
    have hce := card_ext G x hV
    change E.card + (Finset.univ.filter (G.Adj x)).card + 1 = 13 at hce
    omega
  rcases hE_eq with hE4 | hE5
  · obtain ⟨a, haE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    have hE1 : (E.erase a).card = 3 := by rw [card_erase_of_mem haE, hE4]
    obtain ⟨b, c, d, _, _, _, hbcdeq⟩ := Finset.card_eq_three.mp hE1
    obtain ⟨w1, ha1, hb1⟩ := hlink a b
    obtain ⟨w2, hc2, hd2⟩ := hlink c d
    refine ext_not_covered_by_two G hG x w1 w2 fun u hu => ?_
    change u ∈ E at hu
    by_cases hua : u = a
    · subst hua; exact Or.inl (mem_cN_of_see G ha1)
    · have hu' : u ∈ E.erase a := mem_erase.mpr ⟨hua, hu⟩
      rw [hbcdeq] at hu'
      simp only [mem_insert, mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl
      · exact Or.inl (mem_cN_of_see G hb1)
      · exact Or.inr (mem_cN_of_see G hc2)
      · exact Or.inr (mem_cN_of_see G hd2)
  · have hcap : ∀ w : V, (cN G w ∩ E).card ≤ 2 := by
      intro w
      by_contra h3
      push Not at h3
      have hrem_le : (E \ cN G w).card ≤ 2 := by
        have := Finset.card_sdiff_add_card_inter E (cN G w)
        rw [Finset.inter_comm] at this
        omega
      by_cases hrem0 : (E \ cN G w).Nonempty
      · obtain ⟨u1, hu1⟩ := hrem0
        have hrem1 : ((E \ cN G w).erase u1).card ≤ 1 := by
          rw [card_erase_of_mem hu1]; omega
        by_cases hrem2 : ((E \ cN G w).erase u1).Nonempty
        · obtain ⟨u2, hu2⟩ := hrem2
          obtain ⟨z, hz1, hz2⟩ := hlink u1 u2
          refine ext_not_covered_by_two G hG x w z fun u hu => ?_
          change u ∈ E at hu
          by_cases huw : u ∈ cN G w
          · exact Or.inl huw
          · have hudiff : u ∈ E \ cN G w := mem_sdiff.mpr ⟨hu, huw⟩
            by_cases huu1 : u = u1
            · subst huu1; exact Or.inr (mem_cN_of_see G hz1)
            · have hue : u ∈ (E \ cN G w).erase u1 := mem_erase.mpr ⟨huu1, hudiff⟩
              have hcard1 : ((E \ cN G w).erase u1).card = 1 := by
                have := Finset.card_pos.mpr ⟨u2, hu2⟩; omega
              obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
              have h1 : u = t := by rw [ht] at hue; exact mem_singleton.mp hue
              have h2 : u2 = t := by rw [ht] at hu2; exact mem_singleton.mp hu2
              rw [h1, ← h2]
              exact Or.inr (mem_cN_of_see G hz2)
        · refine ext_not_covered_by_two G hG x w u1 fun u hu => ?_
          change u ∈ E at hu
          by_cases huw : u ∈ cN G w
          · exact Or.inl huw
          · have hudiff : u ∈ E \ cN G w := mem_sdiff.mpr ⟨hu, huw⟩
            by_cases huu1 : u = u1
            · subst huu1; exact Or.inr (mem_cN_of_see G (Or.inl rfl))
            · exact (hrem2 ⟨u, mem_erase.mpr ⟨huu1, hudiff⟩⟩).elim
      · refine ext_not_covered_by_two G hG x w x fun u hu => ?_
        change u ∈ E at hu
        by_cases huw : u ∈ cN G w
        · exact Or.inl huw
        · exact (hrem0 ⟨u, mem_sdiff.mpr ⟨hu, huw⟩⟩).elim
    have hcN_ge5 : ∀ u ∈ E, 5 ≤ (cN G u).card := by
      intro u huE
      let R := E \ cN G u
      have hlink_ex : ∀ v ∈ R, ∃ w ∈ cN G u \ E, v ∈ cN G w := by
        intro v hvR
        have hvE : v ∈ E := (mem_sdiff.mp hvR).1
        have hv_not : v ∉ cN G u := (mem_sdiff.mp hvR).2
        obtain ⟨w, hwu, hwv⟩ := hlink u v
        have hwu'' : u ∈ cN G w := mem_cN_of_see G hwu
        have hwu' : w ∈ cN G u := (mem_cN_symm G u w).mpr hwu''
        have hwv' : v ∈ cN G w := mem_cN_of_see G hwv
        have hw_not_E : w ∉ E := by
          intro hwE
          have huv_ne : u ≠ v := fun h => hv_not (h ▸ mem_cN_of_see G (Or.inl rfl))
          have hwu_ne : w ≠ u := fun h => hv_not (h ▸ hwv')
          have hwv_ne : w ≠ v := fun h => hv_not (h ▸ hwu')
          have hsub3 : ({u, v, w} : Finset V) ⊆ cN G w ∩ E := by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact mem_inter.mpr ⟨hwu'', huE⟩
            · exact mem_inter.mpr ⟨hwv', hvE⟩
            · exact mem_inter.mpr ⟨mem_cN_of_see G (Or.inl rfl), hwE⟩
          have hcard3 : ({u, v, w} : Finset V).card = 3 := by
            rw [card_insert_of_notMem (by simp [huv_ne, hwu_ne.symm]),
              card_insert_of_notMem (by simp [hwv_ne.symm]), card_singleton]
          have := (Finset.card_le_card hsub3).trans (hcap w)
          omega
        exact ⟨w, mem_sdiff.mpr ⟨hwu', hw_not_E⟩, hwv'⟩
      let pick : V → V := fun v =>
        if h : v ∈ R then (hlink_ex v h).choose else u
      have hpick_mem : ∀ v ∈ R, pick v ∈ cN G u \ E := by
        intro v hv; dsimp only [pick]; split_ifs; exact (hlink_ex v hv).choose_spec.1
      have hpick_inj : Set.InjOn pick (R : Set V) := by
        intro v1 hv1 v2 hv2 heq
        by_contra hne
        have hv1' : v1 ∈ R := hv1
        have hv2' : v2 ∈ R := hv2
        set w := pick v1
        have hw_mem : w ∈ cN G u \ E := hpick_mem v1 hv1'
        have hw_u : u ∈ cN G w := (mem_cN_symm G u w).mp (mem_sdiff.mp hw_mem).1
        have hw_v1 : v1 ∈ cN G w := by
          dsimp only [w, pick]; split_ifs; exact (hlink_ex v1 hv1').choose_spec.2
        have hw_v2 : v2 ∈ cN G w := by
          have : w = pick v2 := heq
          rw [this]; dsimp only [pick]; split_ifs; exact (hlink_ex v2 hv2').choose_spec.2
        have huv1 : u ≠ v1 := fun h => (mem_sdiff.mp hv1').2 (h ▸ mem_cN_of_see G (Or.inl rfl))
        have huv2 : u ≠ v2 := fun h => (mem_sdiff.mp hv2').2 (h ▸ mem_cN_of_see G (Or.inl rfl))
        have hsub3 : ({u, v1, v2} : Finset V) ⊆ cN G w ∩ E := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨hw_u, huE⟩
          · exact mem_inter.mpr ⟨hw_v1, (mem_sdiff.mp hv1').1⟩
          · exact mem_inter.mpr ⟨hw_v2, (mem_sdiff.mp hv2').1⟩
        have hcard3 : ({u, v1, v2} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [huv1, huv2]),
            card_insert_of_notMem (by simp [hne]), card_singleton]
        have := (Finset.card_le_card hsub3).trans (hcap w)
        omega
      have hR_le : R.card ≤ (cN G u \ E).card := by
        calc R.card = (R.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
          _ ≤ (cN G u \ E).card := Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
      have h1 : R.card + (cN G u ∩ E).card = E.card := by
        simpa [R, Finset.inter_comm] using Finset.card_sdiff_add_card_inter E (cN G u)
      have h2 := Finset.card_sdiff_add_card_inter (cN G u) E
      omega
    have hsub_erase : ∀ u ∈ E, cN G u ⊆ Finset.univ.erase x := by
      intro u huE w hwu
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      have hux := (mem_filter.mp huE).2
      simp only [cN, mem_filter, mem_univ, true_and] at hwu
      rcases hwu with h1 | h2
      · exact hux.1 h1.symm
      · exact hux.2 h2.symm
    have hsum_eq :
        ∑ u ∈ E, (cN G u).card = ∑ w ∈ Finset.univ.erase x, (cN G w ∩ E).card := by
      have hL : ∑ u ∈ E, (cN G u).card =
          ∑ u ∈ E, ∑ w ∈ Finset.univ.erase x, if w ∈ cN G u then 1 else 0 := by
        refine Finset.sum_congr rfl fun u huE => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hsub_erase u huE), Finset.sum_const, smul_eq_mul, mul_one]
      have hR : ∑ w ∈ Finset.univ.erase x, (cN G w ∩ E).card =
          ∑ w ∈ Finset.univ.erase x, ∑ u ∈ E, if w ∈ cN G u then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext u
        simp only [mem_inter, mem_filter, mem_cN_symm G u w, and_comm]
      rw [hL, hR, Finset.sum_comm]
    have hlower : 25 ≤ ∑ u ∈ E, (cN G u).card := by
      calc 25 = ∑ _u ∈ E, 5 := by simp [hE5]
        _ ≤ ∑ u ∈ E, (cN G u).card := Finset.sum_le_sum hcN_ge5
    have hupper : ∑ w ∈ Finset.univ.erase x, (cN G w ∩ E).card ≤ 24 := by
      have her : (Finset.univ.erase x).card = 12 := by
        rw [card_erase_of_mem (mem_univ x), card_univ, hV]
      calc ∑ w ∈ Finset.univ.erase x, (cN G w ∩ E).card
          ≤ ∑ _w ∈ Finset.univ.erase x, 2 := Finset.sum_le_sum fun w _ => hcap w
        _ = 24 := by simp [her]
    omega

-- Part 4: deg x = 8 → (ext x).card = 4 ∧ triangle + isolated vertex
private lemma exterior_triangle_of_deg_eight {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 13) (hG : minD G Finset.univ 4) (hsmall : small G) (x : V)
    (hdeg : (Finset.univ.filter (G.Adj x)).card = 8) :
    let E := Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u
    E.card = 4 ∧ ∃ a ∈ E,
      (∀ b ∈ E, b ≠ a → ¬ link G a b) ∧
      ∀ b ∈ E, ∀ c ∈ E, b ≠ a → c ≠ a → link G b c := by
  set E := Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u
  have hE4 : E.card = 4 := by
    have hce := card_ext G x hV
    change E.card + (Finset.univ.filter (G.Adj x)).card + 1 = 13 at hce
    omega
  refine ⟨hE4, ?_⟩
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  have hE3 : (E.erase v0).card = 3 := by rw [card_erase_of_mem hv0, hE4]
  obtain ⟨v1, v2, v3, h12, h13, h23, hE3eq⟩ := Finset.card_eq_three.mp hE3
  have hv0_not : v0 ∉ ({v1, v2, v3} : Finset V) := by
    rw [← hE3eq]; exact Finset.notMem_erase v0 E
  have h01 : v0 ≠ v1 := fun h => hv0_not (by simp [h])
  have h02 : v0 ≠ v2 := fun h => hv0_not (by simp [h])
  have h03 : v0 ≠ v3 := fun h => hv0_not (by simp [h])
  have hEeq : E = {v0, v1, v2, v3} := by
    ext u
    by_cases hu0 : u = v0
    · subst hu0; simp [hv0]
    · have h1 : u ∈ E ↔ u ∈ E.erase v0 := by simp [hu0]
      rw [h1, hE3eq]
      simp [hu0]
  have hno_match : ∀ a b c d : V, E = {a, b, c, d} → link G a b → link G c d → False := by
    intro a b c d heq ⟨w1, ha1, hb1⟩ ⟨w2, hc2, hd2⟩
    refine ext_not_covered_by_two G hG x w1 w2 fun u hu => ?_
    change u ∈ E at hu
    rw [heq] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl (mem_cN_of_see G ha1)
    · exact Or.inl (mem_cN_of_see G hb1)
    · exact Or.inr (mem_cN_of_see G hc2)
    · exact Or.inr (mem_cN_of_see G hd2)
  -- Helper: given a non-linked pair (p, q) and other two (r, s), one of p, q is isolated and the other 3 form a triangle!
  have hsolve : ∀ p q r s : V, E = {p, q, r, s} →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → ¬ link G p q →
      ∃ a ∈ E, (∀ b ∈ E, b ≠ a → ¬ link G a b) ∧
        ∀ b ∈ E, ∀ c ∈ E, b ≠ a → c ≠ a → link G b c := by
    intro p q r s heq hpq hpr hps hqr hqs hrs hnpq
    have hpr_qr : link G p r ∨ link G q r := by
      rcases hsmall p q r with h | h | h
      · exact (hnpq h).elim
      · exact Or.inr h
      · exact Or.inl h
    have hps_qs : link G p s ∨ link G q s := by
      rcases hsmall p q s with h | h | h
      · exact (hnpq h).elim
      · exact Or.inr h
      · exact Or.inl h
    have heq_pr_qs : E = {p, r, q, s} := by rw [heq]; ext u; simp only [mem_insert, mem_singleton]; tauto
    have heq_qr_ps : E = {q, r, p, s} := by rw [heq]; ext u; simp only [mem_insert, mem_singleton]; tauto
    rcases hpr_qr with hprL | hqrL
    · have hnqs : ¬ link G q s := fun hqsL => hno_match p r q s heq_pr_qs hprL hqsL
      have hpsL : link G p s := hps_qs.resolve_right hnqs
      have hnqr : ¬ link G q r := fun hqrL => hno_match q r p s heq_qr_ps hqrL hpsL
      have hrsL : link G r s := by
        rcases hsmall q r s with h | h | h
        · exact (hnqr h).elim
        · exact h
        · exact (hnqs h).elim
      refine ⟨q, by rw [heq]; simp, ?_, ?_⟩
      · intro b hb hbq
        rw [heq] at hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact fun h => hnpq (link_symm G h)
        · exact (hbq rfl).elim
        · exact hnqr
        · exact hnqs
      · intro b hb c hc hbq hcq
        rw [heq] at hb hc; simp only [mem_insert, mem_singleton] at hb hc
        rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl
        all_goals first
          | exact (hbq rfl).elim
          | exact (hcq rfl).elim
          | exact link_refl G _
          | exact hprL
          | exact link_symm G hprL
          | exact hpsL
          | exact link_symm G hpsL
          | exact hrsL
          | exact link_symm G hrsL
    · have hnps : ¬ link G p s := fun hpsL => hno_match q r p s heq_qr_ps hqrL hpsL
      have hqsL : link G q s := hps_qs.resolve_left hnps
      have hnpr : ¬ link G p r := fun hprL => hno_match p r q s heq_pr_qs hprL hqsL
      have hrsL : link G r s := by
        rcases hsmall p r s with h | h | h
        · exact (hnpr h).elim
        · exact h
        · exact (hnps h).elim
      refine ⟨p, by rw [heq]; simp, ?_, ?_⟩
      · intro b hb hbp
        rw [heq] at hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact (hbp rfl).elim
        · exact hnpq
        · exact hnpr
        · exact hnps
      · intro b hb c hc hbp hcp
        rw [heq] at hb hc; simp only [mem_insert, mem_singleton] at hb hc
        rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl
        all_goals first
          | exact (hbp rfl).elim
          | exact (hcp rfl).elim
          | exact link_refl G _
          | exact hqrL
          | exact link_symm G hqrL
          | exact hqsL
          | exact link_symm G hqsL
          | exact hrsL
          | exact link_symm G hrsL
  by_cases hL01 : link G v0 v1
  · have hn23 : ¬ link G v2 v3 := fun hL23 => hno_match v0 v1 v2 v3 hEeq hL01 hL23
    have heq23 : E = {v2, v3, v0, v1} := by rw [hEeq]; ext u; simp only [mem_insert, mem_singleton]; tauto
    exact hsolve v2 v3 v0 v1 heq23 h23 h02.symm h12.symm h03.symm h13.symm h01 hn23
  · exact hsolve v0 v1 v2 v3 hEeq h01 h02 h03 h12 h13 h23 hL01

theorem main (V : Type) [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 13) (hG : minD G Finset.univ 4) (hcrit : critical G 4)
    (hsmall : small G) :
    let deg (x : V) := (Finset.univ.filter (G.Adj x)).card
    let ext (x : V) := Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u
    (∃ x, 4 ≤ deg x) ∧ (∀ x, deg x ≤ 8) ∧
    ((∀ x y, link G x y) → ∀ x, deg x ≤ 6) ∧
    (∀ x, deg x = 8 → (ext x).card = 4 ∧ ∃ a ∈ ext x,
      (∀ b ∈ ext x, b ≠ a → ¬ link G a b) ∧
      ∀ b ∈ ext x, ∀ c ∈ ext x, b ≠ a → c ≠ a → link G b c) :=
  ⟨exists_deg_ge_four G hV hG hcrit hsmall,
   deg_le_eight G hV hG hsmall,
   deg_le_six_of_all_link G hV hG,
   exterior_triangle_of_deg_eight G hV hG hsmall⟩

end ThirteenDegAux

theorem Conjectures.Vizing.ThirteenDegreeFilterAndExteriorTriangle : (by
  classical
  exact
    let dom {A : Type} (K : SimpleGraph A) (X : Finset A) (z : A) :=
      ∃ u ∈ X, u = z ∨ K.Adj u z
    let minD {A : Type} (K : SimpleGraph A) (T : Finset A) (n : ℕ) :=
      IsLeast {l : ℕ | ∃ X : Finset A, X.card = l ∧ ∀ z ∈ T, dom K X z} n
    let critical {A : Type} [Fintype A] (K : SimpleGraph A) (n : ℕ) :=
      ∀ u v : A, u ≠ v → ¬ K.Adj u v → minD (K ⊔ SimpleGraph.edge u v) Finset.univ (n-1)
    let link {A : Type} (G : SimpleGraph A) (x y : A) :=
      ∃ w, (x = w ∨ G.Adj x w) ∧ (y = w ∨ G.Adj y w)
    let small {A : Type} (G : SimpleGraph A) :=
      ∀ x y z : A, link G x y ∨ link G y z ∨ link G x z
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let deg (x : V) := (Finset.univ.filter (G.Adj x)).card
    let ext (x : V) := Finset.univ.filter fun u => u ≠ x ∧ ¬ G.Adj x u
    Fintype.card V = 13 → minD G Finset.univ 4 → critical G 4 → small G →
      (∃ x, 4 ≤ deg x) ∧ (∀ x, deg x ≤ 8) ∧
      ((∀ x y, link G x y) → ∀ x, deg x ≤ 6) ∧
      (∀ x, deg x = 8 → (ext x).card = 4 ∧ ∃ a ∈ ext x,
        (∀ b ∈ ext x, b ≠ a → ¬ link G a b) ∧
        ∀ b ∈ ext x, ∀ c ∈ ext x, b ≠ a → c ≠ a → link G b c)) := by
  classical
  exact ThirteenDegAux.main
