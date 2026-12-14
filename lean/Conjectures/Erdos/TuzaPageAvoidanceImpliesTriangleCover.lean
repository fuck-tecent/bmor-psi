import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.LinkAnchors

namespace Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCoverAux

open Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.LinkAnchors

section Main

variable {V : Type} [Fintype V] [DecidableEq V]

private def tri (D : Finset (Finset V)) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)

private def packs (D P : Finset (Finset V)) : Prop :=
  P ⊆ tri D ∧ (∀ t ∈ P, ∀ w ∈ P, t ≠ w → (t ∩ w).card ≤ 1)

private def covers (D C : Finset (Finset V)) : Prop :=
  C ⊆ D ∧ (∀ t ∈ tri D, ∃ e ∈ C, e ⊆ t)

private lemma tri_mono {D₁ D₂ : Finset (Finset V)} (h : D₁ ⊆ D₂) : tri D₁ ⊆ tri D₂ := by
  intro t ht
  have h1 := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨h1.1, Finset.Subset.trans h1.2 h⟩

omit [Fintype V] in
private lemma card_inter_le_one_of_disj_edges {t u : Finset V}
    (h : Disjoint (t.powersetCard 2) (u.powersetCard 2)) : (t ∩ u).card ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (t ∩ u).card)
  have ht : ({x, y} : Finset V) ∈ t.powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact (Finset.mem_inter.mp hx).1; exact (Finset.mem_inter.mp hy).1]
  have hu : ({x, y} : Finset V) ∈ u.powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact (Finset.mem_inter.mp hx).2; exact (Finset.mem_inter.mp hy).2]
  exact Finset.disjoint_left.mp h ht hu

-- Existence of maximum packing and minimum cover for any D
private lemma exists_max_pack (D : Finset (Finset V)) :
    ∃ O : Finset (Finset V), packs D O ∧ ∀ P, packs D P → P.card ≤ O.card := by
  classical
  let allP : Finset (Finset (Finset V)) := (tri D).powerset.filter (fun P => packs D P)
  have hne : allP.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
    Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
  obtain ⟨O, hOin, hOmax⟩ := Finset.exists_max_image allP Finset.card hne
  refine ⟨O, (Finset.mem_filter.mp hOin).2, fun P hP => hOmax P ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1, hP⟩

private lemma exists_min_cover (D : Finset (Finset V)) :
    ∃ B : Finset (Finset V), covers D B ∧ ∀ C, covers D C → B.card ≤ C.card := by
  classical
  let allC : Finset (Finset (Finset V)) := D.powerset.filter (fun C => covers D C)
  have hne : allC.Nonempty := by
    refine ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self D, Finset.Subset.refl D, ?_⟩⟩
    intro t ht
    have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
    have hpos : 0 < (t.powersetCard 2).card := by rw [Finset.card_powersetCard, ht3]; decide
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e, (Finset.mem_filter.mp ht).2 he, (Finset.mem_powersetCard.mp he).1⟩
  obtain ⟨B, hBin, hBmin⟩ := Finset.exists_min_image allC Finset.card hne
  refine ⟨B, (Finset.mem_filter.mp hBin).2, fun C hC => hBmin C ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC.1, hC⟩

private abbrev PageAvoidHyp : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W]
    (E : Finset (Finset W)) (u a x b v : W)
    (O B : Finset (Finset W)),
    let tri := fun D : Finset (Finset W) =>
      ((Finset.univ : Finset W).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let deg := fun e : Finset W => ((tri E).filter (fun t => e ⊆ t)).card
    let R := E \ ({u, x, v} : Finset W).powersetCard 2
    let sides := ({{u, a}, {a, x}, {x, b}, {b, v}} : Finset (Finset W))
    let packs := fun P : Finset (Finset W) =>
      P ⊆ tri R ∧ (∀ t ∈ P, ∀ w ∈ P, t ≠ w → (t ∩ w).card ≤ 1)
    let covers := fun C : Finset (Finset W) =>
      C ⊆ R ∧ (∀ t ∈ tri R, ∃ e ∈ C, e ⊆ t)
    (∀ e ∈ E, e.card = 2 ∧ 2 ≤ deg e) →
    (∀ y ∈ E.biUnion (fun e => e), 5 ≤ (E.filter (fun e => y ∈ e ∧ 3 ≤ deg e)).card) →
    ({u, a, x, b, v} : Finset W).card = 5 →
    ({u, x, v} : Finset W) ∈ tri E → sides ⊆ R →
    packs O → (∀ P, packs P → P.card ≤ O.card) →
    covers B → (∀ C, covers C → B.card ≤ C.card) →
    B.card = 2 * O.card →
    ∃ P : Finset (Finset W), packs P ∧ P.card = O.card ∧
      ∀ t ∈ P, ∀ e ∈ sides, ¬ e ⊆ t

-- Main strong induction on E.card proving τ(E) ≤ 2 ν(E) from PageAvoidHyp
private lemma tuza_from_hyp (hhyp : PageAvoidHyp) (E : Finset (Finset V))
    (hE2 : ∀ e ∈ E, e.card = 2) :
    ∃ (P B : Finset (Finset V)), packs E P ∧ covers E B ∧ B.card ≤ 2 * P.card := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases htri0 : tri E = ∅
    · refine ⟨∅, ∅, ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
        ⟨Finset.empty_subset _, fun t ht => by rw [htri0] at ht; exact False.elim (Finset.notMem_empty _ ht)⟩, by simp⟩
    · -- Case 1: some edge e ∈ E lies in 0 triangles
      by_cases hex0 : ∃ e ∈ E, ((tri E).filter (fun t => e ⊆ t)).card = 0
      · obtain ⟨e, heE, he0⟩ := hex0
        let E' := E.erase e
        have hlt : E'.card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem heE
        have htri_eq : tri E' = tri E := by
          ext t; constructor
          · exact fun ht => tri_mono (Finset.erase_subset e E) ht
          · intro ht
            have h1 := Finset.mem_filter.mp ht
            refine Finset.mem_filter.mpr ⟨h1.1, fun f hf => Finset.mem_erase.mpr ⟨?_, h1.2 hf⟩⟩
            intro hfe; subst hfe
            have hpos : 0 < ((tri E).filter (fun u => f ⊆ u)).card :=
              Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, (Finset.mem_powersetCard.mp hf).1⟩⟩
            omega
        obtain ⟨P, B, hP, hB, hcard⟩ := ih E'.card hlt E' (fun f hf => hE2 f (Finset.erase_subset e E hf)) rfl
        dsimp only [packs, covers] at hP hB
        rw [htri_eq] at hP hB
        exact ⟨P, B, hP, ⟨Finset.Subset.trans hB.1 (Finset.erase_subset e E), hB.2⟩, hcard⟩
      · -- Case 2: some edge e ∈ E lies in 1 triangle t0
        by_cases hex1 : ∃ e ∈ E, ((tri E).filter (fun t => e ⊆ t)).card = 1
        · obtain ⟨e, heE, he1⟩ := hex1
          obtain ⟨t0, ht0_eq⟩ := Finset.card_eq_one.mp he1
          have ht0_in : t0 ∈ (tri E).filter (fun t => e ⊆ t) := by rw [ht0_eq]; simp
          have ht0_tri : t0 ∈ tri E := (Finset.mem_filter.mp ht0_in).1
          have het0 : e ⊆ t0 := (Finset.mem_filter.mp ht0_in).2
          have he_in_t0 : e ∈ t0.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨het0, hE2 e heE⟩
          let E' := E \ t0.powersetCard 2
          have ht0_edges_sub : t0.powersetCard 2 ⊆ E := (Finset.mem_filter.mp ht0_tri).2
          have hlt : E'.card < n := by
            have hpos : 0 < (t0.powersetCard 2).card := Finset.card_pos.mpr ⟨e, he_in_t0⟩
            have hle := Finset.card_le_card ht0_edges_sub
            dsimp only [E']; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ht0_edges_sub]; omega
          obtain ⟨P', B', hP', hB', hcard'⟩ := ih E'.card hlt E' (fun f hf => hE2 f (Finset.sdiff_subset hf)) rfl
          have ht0_not_P' : t0 ∉ P' := fun hm =>
            (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP'.1 hm)).2 he_in_t0)).2 he_in_t0
          let P := insert t0 P'
          let Badd := (t0.powersetCard 2).erase e
          let B := B' ∪ Badd
          have hBadd_card : Badd.card = 2 := by
            have ht3 : t0.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht0_tri).1).2
            have h3 : (t0.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, ht3]; decide
            dsimp only [Badd]; rw [Finset.card_erase_of_mem he_in_t0, h3]
          refine ⟨P, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
          · intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact ht0_tri
            · exact tri_mono Finset.sdiff_subset (hP'.1 ht')
          · intro t ht u hu htu
            rcases Finset.mem_insert.mp ht with rfl | ht' <;> rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact False.elim (htu rfl)
            · apply card_inter_le_one_of_disj_edges
              rw [Finset.disjoint_left]; intro f hf1 hf2
              exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP'.1 hu')).2 hf2)).2 hf1
            · apply card_inter_le_one_of_disj_edges
              rw [Finset.disjoint_left]; intro f hf1 hf2
              exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP'.1 ht')).2 hf1)).2 hf2
            · exact hP'.2 t ht' u hu' htu
          · exact Finset.union_subset (Finset.Subset.trans hB'.1 Finset.sdiff_subset)
              (Finset.Subset.trans (Finset.erase_subset e _) ht0_edges_sub)
          · intro t ht
            by_cases ht' : t ∈ tri E'
            · obtain ⟨f, hfB', hft⟩ := hB'.2 t ht'
              exact ⟨f, Finset.mem_union_left _ hfB', hft⟩
            · have hnot_sub : ¬ t.powersetCard 2 ⊆ E' := fun h => ht' (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h⟩)
              rw [Finset.not_subset] at hnot_sub
              obtain ⟨f, hft, hfnot⟩ := hnot_sub
              have hfE : f ∈ E := (Finset.mem_filter.mp ht).2 hft
              have hft0 : f ∈ t0.powersetCard 2 := by by_contra hnot; exact hfnot (Finset.mem_sdiff.mpr ⟨hfE, hnot⟩)
              by_cases hfe : f = e
              · subst hfe
                have htt0 : t = t0 := by
                  have hm : t ∈ (tri E).filter (fun u => f ⊆ u) := Finset.mem_filter.mpr ⟨ht, (Finset.mem_powersetCard.mp hft).1⟩
                  rw [ht0_eq] at hm; exact Finset.mem_singleton.mp hm
                subst htt0
                obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < Badd.card)
                exact ⟨g, Finset.mem_union_right _ hg, (Finset.mem_powersetCard.mp (Finset.erase_subset f _ hg)).1⟩
              · exact ⟨f, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hfe, hft0⟩), (Finset.mem_powersetCard.mp hft).1⟩
          · have hPcard : P.card = P'.card + 1 := Finset.card_insert_of_notMem ht0_not_P'
            have hBcard : B.card ≤ B'.card + 2 := by
              calc B.card ≤ B'.card + Badd.card := Finset.card_union_le _ _
                _ = B'.card + 2 := by rw [hBadd_card]
            omega
        · -- Every edge lies in ≥ 2 triangles
          push Not at hex0 hex1
          have hedge_ge2 : ∀ e ∈ E, 2 ≤ ((tri E).filter (fun t => e ⊆ t)).card := fun e he => by
            have := hex0 e he; have := hex1 e he; omega
          -- Case 3: Some vertex v ∈ supp E has ≤ 4 incident edges of tri-degree ≥ 3 -> LinkAnchors reduction!
          by_cases hlow_v : ∃ v ∈ supp E,
              (E.filter (fun e => v ∈ e ∧ 3 ≤ ((tri E).filter (fun t => e ⊆ t)).card)).card ≤ 4
          · obtain ⟨v, hvS, hv4⟩ := hlow_v
            let Lv : Finset (Finset V) := E.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v, x} : Finset V) ∈ E)
            have hLv_sub : Lv ⊆ E := Finset.filter_subset _ _
            have hLv_2 : ∀ e ∈ Lv, e.card = 2 := fun e he => hE2 e (hLv_sub he)
            have herase_in_Lv : ∀ t ∈ tri E, v ∈ t → t.erase v ∈ Lv := by
              intro t ht hvt
              have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
              have htE : t.powersetCard 2 ⊆ E := (Finset.mem_filter.mp ht).2
              have her2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, ht3]
              refine Finset.mem_filter.mpr ⟨htE (Finset.mem_powersetCard.mpr ⟨Finset.erase_subset v t, her2⟩), Finset.notMem_erase v t, ?_⟩
              intro x hx
              have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
              have hxt : x ∈ t := (Finset.mem_erase.mp hx).2
              refine htE (Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxv.symm⟩)
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
            have hinsert_in_tri : ∀ e ∈ Lv, insert v e ∈ tri E := by
              intro e he
              have heE := (Finset.mem_filter.mp he).1
              have hvnot := (Finset.mem_filter.mp he).2.1
              have hspokes := (Finset.mem_filter.mp he).2.2
              have he2 : e.card = 2 := hLv_2 e he
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hvnot, he2]⟩, ?_⟩
              intro f hf
              have hf_sub := (Finset.mem_powersetCard.mp hf).1
              have hf2 := (Finset.mem_powersetCard.mp hf).2
              by_cases hvf : v ∈ f
              · have her1 : (f.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvf, hf2]
                obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her1
                have hxf : x ∈ f.erase v := by rw [hx_eq]; simp
                have hxe : x ∈ e := by
                  rcases Finset.mem_insert.mp (hf_sub (Finset.mem_erase.mp hxf).2) with h1 | h2
                  · exact False.elim ((Finset.mem_erase.mp hxf).1 h1)
                  · exact h2
                have hf_pair : f = {v, x} := by have := (Finset.insert_erase hvf).symm; rw [hx_eq] at this; exact this
                rw [hf_pair]; exact hspokes x hxe
              · have hf_sub_e : f ⊆ e := fun z hz => by
                  rcases Finset.mem_insert.mp (hf_sub hz) with rfl | h2
                  · exact False.elim (hvf hz)
                  · exact h2
                have hfe : f = e := Finset.eq_of_subset_of_card_le hf_sub_e (by omega)
                rw [hfe]; exact heE
            have hLv_ne : Lv.Nonempty := by
              rcases Finset.mem_biUnion.mp hvS with ⟨e0, he0E, hve0⟩
              obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by have := hedge_ge2 e0 he0E; omega : 0 < ((tri E).filter (fun t => e0 ⊆ t)).card)
              exact ⟨t0.erase v, herase_in_Lv t0 (Finset.mem_filter.mp ht0).1 ((Finset.mem_filter.mp ht0).2 hve0)⟩
            have hdegLv_eq : ∀ x ∈ supp Lv, deg Lv x = ((tri E).filter (fun t => ({v, x} : Finset V) ⊆ t)).card := by
              intro x hx
              have hbi : (tri E).filter (fun t => ({v, x} : Finset V) ⊆ t) =
                  (Lv.filter (fun e => x ∈ e)).image (fun e => insert v e) := by
                ext t; simp only [Finset.mem_filter, Finset.mem_image]
                constructor
                · rintro ⟨ht, hvxt⟩
                  have hvt : v ∈ t := hvxt (by simp)
                  have hxt : x ∈ t := hvxt (by simp)
                  have hxv : x ≠ v := by
                    rcases Finset.mem_biUnion.mp hx with ⟨e0, he0Lv, hxe0⟩
                    exact fun h => (Finset.mem_filter.mp he0Lv).2.1 (h ▸ hxe0)
                  exact ⟨t.erase v, ⟨herase_in_Lv t ht hvt, Finset.mem_erase.mpr ⟨hxv, hxt⟩⟩, Finset.insert_erase hvt⟩
                · rintro ⟨e, ⟨heLv, hxe⟩, rfl⟩
                  refine ⟨hinsert_in_tri e heLv, ?_⟩
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [hxe]
              rw [hbi, Finset.card_image_of_injOn]
              · rfl
              · intro e₁ he1 e₂ he2 heq; dsimp only at heq
                have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).1).2.1
                have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).1).2.1
                have := congrArg (fun s => s.erase v) heq
                rwa [Finset.erase_insert hv1, Finset.erase_insert hv2] at this
            have hLv_deg2 : ∀ x ∈ supp Lv, 2 ≤ deg Lv x := by
              intro x hx
              rcases Finset.mem_biUnion.mp hx with ⟨e0, he0Lv, hxe0⟩
              rw [hdegLv_eq x hx]; exact hedge_ge2 {v, x} ((Finset.mem_filter.mp he0Lv).2.2 x hxe0)
            have hLv_H4 : (high Lv).card ≤ 4 := by
              have hsub_H : (high Lv).image (fun x => ({v, x} : Finset V)) ⊆
                  E.filter (fun e => v ∈ e ∧ 3 ≤ ((tri E).filter (fun t => e ⊆ t)).card) := by
                intro e he; rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
                have hxLv := (Finset.mem_filter.mp hx).1
                have hx3 := (Finset.mem_filter.mp hx).2
                rcases Finset.mem_biUnion.mp hxLv with ⟨e0, he0Lv, hxe0⟩
                have hvxE : ({v, x} : Finset V) ∈ E := (Finset.mem_filter.mp he0Lv).2.2 x hxe0
                rw [hdegLv_eq x hxLv] at hx3
                exact Finset.mem_filter.mpr ⟨hvxE, by simp, hx3⟩
              have hinj_vx : Set.InjOn (fun x => ({v, x} : Finset V)) (high Lv : Set V) := by
                intro x₁ hx1 x₂ hx2 heq; dsimp only at heq
                have hx1v : x₁ ≠ v := by
                  rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hx1).1 with ⟨e0, he0Lv, hxe0⟩
                  exact fun h => (Finset.mem_filter.mp he0Lv).2.1 (h ▸ hxe0)
                have : x₁ ∈ ({v, x₂} : Finset V) := by rw [← heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> [exact False.elim (hx1v rfl); rfl]
              calc (high Lv).card = ((high Lv).image (fun x => ({v, x} : Finset V))).card := (Finset.card_image_of_injOn hinj_vx).symm
                _ ≤ (E.filter (fun e => v ∈ e ∧ 3 ≤ ((tri E).filter (fun t => e ⊆ t)).card)).card := Finset.card_le_card hsub_H
                _ ≤ 4 := hv4
            obtain ⟨M, C, hMne, hMsub, hCsub, hCcard, hMpw, hCcov⟩ :=
              four_high_link_anchors Lv hLv_ne hLv_2 hLv_deg2 hLv_H4
            let fan : Finset (Finset V) := M.image (fun e => insert v e)
            let delE : Finset (Finset V) := fan.biUnion (fun t => t.powersetCard 2)
            let E' : Finset (Finset V) := E \ delE
            have hfan_tri : fan ⊆ tri E := by
              intro t ht; rcases Finset.mem_image.mp ht with ⟨e, heM, rfl⟩; exact hinsert_in_tri e (hMsub heM)
            have hfan_card : fan.card = M.card := by
              dsimp only [fan]; rw [Finset.card_image_of_injOn]
              intro e₁ he1 e₂ he2 heq; dsimp only at heq
              have hv1 := (Finset.mem_filter.mp (hMsub he1)).2.1
              have hv2 := (Finset.mem_filter.mp (hMsub he2)).2.1
              have := congrArg (fun s => s.erase v) heq
              rwa [Finset.erase_insert hv1, Finset.erase_insert hv2] at this
            have hfan_pw : ∀ t ∈ fan, ∀ u ∈ fan, t ≠ u → (t ∩ u).card ≤ 1 := by
              intro t ht u hu htu
              rcases Finset.mem_image.mp ht with ⟨e₁, he1, rfl⟩
              rcases Finset.mem_image.mp hu with ⟨e₂, he2, rfl⟩
              have hd := hMpw e₁ he1 e₂ he2 (fun h => htu (by rw [h]))
              have hinter : insert v e₁ ∩ insert v e₂ = {v} := by
                ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hz1 | h1, hz2 | h2⟩
                  · exact hz1
                  · exact hz1
                  · exact hz2
                  · exact False.elim (Finset.disjoint_left.mp hd h1 h2)
                · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
              rw [hinter, Finset.card_singleton]
            have hdel_sub : delE ⊆ E := by
              intro e he; rcases Finset.mem_biUnion.mp he with ⟨t, ht, het⟩
              exact (Finset.mem_filter.mp (hfan_tri ht)).2 het
            have hE'_lt : E'.card < n := by
              obtain ⟨e0, he0M⟩ := hMne
              have he0_del : e0 ∈ delE := Finset.mem_biUnion.mpr ⟨insert v e0, Finset.mem_image_of_mem _ he0M,
                Finset.mem_powersetCard.mpr ⟨Finset.subset_insert v e0, hLv_2 e0 (hMsub he0M)⟩⟩
              have hpos : 0 < delE.card := Finset.card_pos.mpr ⟨e0, he0_del⟩
              have hle := Finset.card_le_card hdel_sub
              dsimp only [E']; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hdel_sub]; omega
            obtain ⟨P', B', hP', hB', hcard'⟩ := ih E'.card hE'_lt E' (fun f hf => hE2 f (Finset.sdiff_subset hf)) rfl
            have hP'_disj_fan : Disjoint P' fan := by
              rw [Finset.disjoint_left]; intro t htP' htfan
              rcases Finset.mem_image.mp htfan with ⟨e, heM, rfl⟩
              have he_in : e ∈ (insert v e).powersetCard 2 :=
                Finset.mem_powersetCard.mpr ⟨Finset.subset_insert v e, hLv_2 e (hMsub heM)⟩
              exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP'.1 htP')).2 he_in)).2
                (Finset.mem_biUnion.mpr ⟨insert v e, htfan, he_in⟩)
            let P := P' ∪ fan
            let Bspokes : Finset (Finset V) := C.image (fun c => ({v, c} : Finset V))
            let B := B' ∪ M ∪ Bspokes
            have hBspokes_sub : Bspokes ⊆ E := by
              intro e he; rcases Finset.mem_image.mp he with ⟨c, hcC, rfl⟩
              rcases Finset.mem_biUnion.mp (hCsub hcC) with ⟨f, hfLv, hcf⟩
              exact (Finset.mem_filter.mp hfLv).2.2 c hcf
            refine ⟨P, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
            · exact Finset.union_subset (Finset.Subset.trans hP'.1 (tri_mono Finset.sdiff_subset)) hfan_tri
            · intro t ht u hu htu
              rcases Finset.mem_union.mp ht with ht1 | ht2 <;> rcases Finset.mem_union.mp hu with hu1 | hu2
              · exact hP'.2 t ht1 u hu1 htu
              · apply card_inter_le_one_of_disj_edges
                rw [Finset.disjoint_left]; intro f hf1 hf2
                exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP'.1 ht1)).2 hf1)).2 (Finset.mem_biUnion.mpr ⟨u, hu2, hf2⟩)
              · apply card_inter_le_one_of_disj_edges
                rw [Finset.disjoint_left]; intro f hf1 hf2
                exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP'.1 hu1)).2 hf2)).2 (Finset.mem_biUnion.mpr ⟨t, ht2, hf1⟩)
              · exact hfan_pw t ht2 u hu2 htu
            · exact Finset.union_subset (Finset.union_subset (Finset.Subset.trans hB'.1 Finset.sdiff_subset)
                (Finset.Subset.trans hMsub hLv_sub)) hBspokes_sub
            · intro t ht
              by_cases ht' : t ∈ tri E'
              · obtain ⟨f, hfB', hft⟩ := hB'.2 t ht'
                exact ⟨f, Finset.mem_union_left _ (Finset.mem_union_left _ hfB'), hft⟩
              · have hnot_sub : ¬ t.powersetCard 2 ⊆ E' := fun h => ht' (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h⟩)
                rw [Finset.not_subset] at hnot_sub
                obtain ⟨f, hft, hfnot⟩ := hnot_sub
                have hfE : f ∈ E := (Finset.mem_filter.mp ht).2 hft
                have hf_del : f ∈ delE := by by_contra hnot; exact hfnot (Finset.mem_sdiff.mpr ⟨hfE, hnot⟩)
                rcases Finset.mem_biUnion.mp hf_del with ⟨t0, ht0_fan, hft0⟩
                rcases Finset.mem_image.mp ht0_fan with ⟨e0, he0M, rfl⟩
                have hf_sub_t0 := (Finset.mem_powersetCard.mp hft0).1
                have hf2 := (Finset.mem_powersetCard.mp hft0).2
                by_cases hvf : v ∈ f
                · have hvt : v ∈ t := (Finset.mem_powersetCard.mp hft).1 hvf
                  have her_Lv : t.erase v ∈ Lv := herase_in_Lv t ht hvt
                  have her1 : (f.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvf, hf2]
                  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her1
                  have hxf : x ∈ f.erase v := by rw [hx_eq]; simp
                  have hxv : x ≠ v := (Finset.mem_erase.mp hxf).1
                  have hxe0 : x ∈ e0 := by
                    rcases Finset.mem_insert.mp (hf_sub_t0 (Finset.mem_erase.mp hxf).2) with h1 | h2
                    · exact False.elim (hxv h1)
                    · exact h2
                  have hx_ter : x ∈ t.erase v := Finset.mem_erase.mpr ⟨hxv, (Finset.mem_powersetCard.mp hft).1 (Finset.mem_erase.mp hxf).2⟩
                  by_cases hterM : t.erase v ∈ M
                  · exact ⟨t.erase v, Finset.mem_union_left _ (Finset.mem_union_right _ hterM), Finset.erase_subset v t⟩
                  · obtain ⟨c, hc⟩ := hCcov (t.erase v) (Finset.mem_sdiff.mpr ⟨her_Lv, hterM⟩)
                      ⟨x, Finset.mem_inter.mpr ⟨hx_ter, Finset.mem_biUnion.mpr ⟨e0, he0M, hxe0⟩⟩⟩
                    have hct : c ∈ t := Finset.erase_subset v t (Finset.mem_inter.mp hc).1
                    have hcC : c ∈ C := (Finset.mem_inter.mp hc).2
                    refine ⟨{v, c}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hcC), ?_⟩
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
                · have hf_sub_e0 : f ⊆ e0 := fun z hz => by
                    rcases Finset.mem_insert.mp (hf_sub_t0 hz) with rfl | h2
                    · exact False.elim (hvf hz)
                    · exact h2
                  have hfe0 : f = e0 := Finset.eq_of_subset_of_card_le hf_sub_e0 (by rw [hf2, hLv_2 e0 (hMsub he0M)])
                  exact ⟨e0, Finset.mem_union_left _ (Finset.mem_union_right _ he0M), hfe0 ▸ (Finset.mem_powersetCard.mp hft).1⟩
            · have hPcard : P.card = P'.card + M.card := by
                dsimp only [P]; rw [Finset.card_union_of_disjoint hP'_disj_fan, hfan_card]
              have hBcard : B.card ≤ B'.card + M.card + C.card := by
                calc B.card ≤ (B' ∪ M).card + Bspokes.card := Finset.card_union_le _ _
                  _ ≤ B'.card + M.card + Bspokes.card := by linarith [Finset.card_union_le B' M]
                  _ ≤ B'.card + M.card + C.card := by linarith [Finset.card_image_le (f := fun c => ({v, c} : Finset V)) (s := C)]
              omega
          · -- Case 4: Every edge has deg ≥ 2, every y ∈ supp E has ≥ 5 high edges! Apply PageAvoidHyp!
            push Not at hlow_v
            have hy5 : ∀ y ∈ E.biUnion (fun e => e),
                5 ≤ (E.filter (fun e => y ∈ e ∧ 3 ≤ ((tri E).filter (fun t => e ⊆ t)).card)).card :=
              fun y hy => by have := hlow_v y hy; omega
            obtain ⟨Q, hQ_tri⟩ := Finset.nonempty_iff_ne_empty.mpr htri0
            have hQ3 : Q.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ_tri).1).2
            have hQ2_sub : Q.powersetCard 2 ⊆ E := (Finset.mem_filter.mp hQ_tri).2
            let R : Finset (Finset V) := E \ Q.powersetCard 2
            have hR_lt : R.card < n := by
              have hQ2_card : (Q.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, hQ3]; decide
              have hle := Finset.card_le_card hQ2_sub
              dsimp only [R]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ2_sub, hQ2_card]; omega
            obtain ⟨P0, B0, hP0, hB0, hcard0⟩ := ih R.card hR_lt R (fun f hf => hE2 f (Finset.sdiff_subset hf)) rfl
            obtain ⟨O, hO_pack, hO_max⟩ := exists_max_pack R
            obtain ⟨B, hB_cov, hB_min⟩ := exists_min_cover R
            have hB_le_2O : B.card ≤ 2 * O.card := by
              have h1 := hB_min B0 hB0
              have h2 := hO_max P0 hP0
              omega
            have hQ_not_O : Q ∉ O := by
              intro hm
              have hpos : 0 < (Q.powersetCard 2).card := by rw [Finset.card_powersetCard, hQ3]; decide
              obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
              exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hO_pack.1 hm)).2 he)).2 he
            have hpack_insQ : packs E (insert Q O) := by
              refine ⟨?_, ?_⟩
              · intro t ht; rcases Finset.mem_insert.mp ht with rfl | htO
                · exact hQ_tri
                · exact tri_mono Finset.sdiff_subset (hO_pack.1 htO)
              · intro t ht w hw htw
                rcases Finset.mem_insert.mp ht with rfl | htO <;> rcases Finset.mem_insert.mp hw with rfl | hwO
                · exact False.elim (htw rfl)
                · apply card_inter_le_one_of_disj_edges
                  rw [Finset.disjoint_left]; intro f hf1 hf2
                  exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hO_pack.1 hwO)).2 hf2)).2 hf1
                · apply card_inter_le_one_of_disj_edges
                  rw [Finset.disjoint_left]; intro f hf1 hf2
                  exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hO_pack.1 htO)).2 hf1)).2 hf2
                · exact hO_pack.2 t htO w hwO htw
            have htri_class : ∀ t ∈ tri E, t ∈ tri R ∨ t = Q ∨ (t ∩ Q).card = 2 := by
              intro t ht
              have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
              have htE : t.powersetCard 2 ⊆ E := (Finset.mem_filter.mp ht).2
              have hle3 : (t ∩ Q).card ≤ 3 := by rw [← ht3]; exact Finset.card_le_card Finset.inter_subset_left
              have hcases : (t ∩ Q).card ≤ 1 ∨ (t ∩ Q).card = 2 ∨ (t ∩ Q).card = 3 := by omega
              rcases hcases with h1 | h2 | h3
              · left
                refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, ?_⟩
                intro e he; refine Finset.mem_sdiff.mpr ⟨htE he, ?_⟩
                intro heQ
                have hsub : e ⊆ t ∩ Q := Finset.subset_inter (Finset.mem_powersetCard.mp he).1 (Finset.mem_powersetCard.mp heQ).1
                have hle := Finset.card_le_card hsub; rw [(Finset.mem_powersetCard.mp he).2] at hle; omega
              · exact Or.inr (Or.inr h2)
              · right; left
                have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega : t.card ≤ (t ∩ Q).card)
                have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega : Q.card ≤ (t ∩ Q).card)
                exact h1.symm.trans h2
            -- If B.card + 1 ≤ 2 * O.card, adding Q and Q.powersetCard 2 wins immediately!
            by_cases hslack : B.card + 1 ≤ 2 * O.card
            · refine ⟨insert Q O, B ∪ Q.powersetCard 2, hpack_insQ, ⟨Finset.union_subset (Finset.Subset.trans hB_cov.1 Finset.sdiff_subset) hQ2_sub, ?_⟩, ?_⟩
              · intro t ht; rcases htri_class t ht with htR | htQ | ht2
                · obtain ⟨e, heB, het⟩ := hB_cov.2 t htR; exact ⟨e, Finset.mem_union_left _ heB, het⟩
                · rw [htQ]
                  obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [Finset.card_powersetCard, hQ3]; decide : 0 < (Q.powersetCard 2).card)
                  exact ⟨e, Finset.mem_union_right _ he, (Finset.mem_powersetCard.mp he).1⟩
                · exact ⟨t ∩ Q, Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ht2⟩), Finset.inter_subset_left⟩
              · have hQ2c : (Q.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, hQ3]; decide
                have hP1c : (insert Q O).card = O.card + 1 := Finset.card_insert_of_notMem hQ_not_O
                have hB1c : (B ∪ Q.powersetCard 2).card ≤ B.card + 3 := by
                  calc _ ≤ B.card + (Q.powersetCard 2).card := Finset.card_union_le _ _
                    _ = B.card + 3 := by rw [hQ2c]
                omega
            · have hB_eq_2O : B.card = 2 * O.card := by omega
              let pages : Finset (Finset V) := (tri E).filter (fun t => (t ∩ Q).card = 2)
              have hpage_apex : ∀ t ∈ pages, ∃ y : V, y ∉ Q ∧ t \ Q = {y} ∧ t = insert y (t ∩ Q) ∧
                  t ∩ Q ∈ Q.powersetCard 2 ∧ ∀ q ∈ t ∩ Q, ({q, y} : Finset V) ∈ R := by
                intro t ht
                have htE := (Finset.mem_filter.mp ht).1
                have ht2 := (Finset.mem_filter.mp ht).2
                have ht3 : t.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp htE).1).2
                have hsdiff_card : (t \ Q).card = 1 := by rw [Finset.card_sdiff, Finset.inter_comm, ht2, ht3]
                obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff_card
                have hy_m : y ∈ t \ Q := by rw [hy_eq]; simp
                have hyt : y ∈ t := (Finset.mem_sdiff.mp hy_m).1
                have hyQ : y ∉ Q := (Finset.mem_sdiff.mp hy_m).2
                have ht_ins : t = insert y (t ∩ Q) := by
                  ext z; simp only [Finset.mem_insert, Finset.mem_inter]
                  constructor
                  · intro hzt
                    by_cases hzQ : z ∈ Q
                    · exact Or.inr ⟨hzt, hzQ⟩
                    · have : z ∈ t \ Q := Finset.mem_sdiff.mpr ⟨hzt, hzQ⟩
                      rw [hy_eq] at this; exact Or.inl (Finset.mem_singleton.mp this)
                  · rintro (rfl | ⟨hzt, _⟩) <;> assumption
                refine ⟨y, hyQ, hy_eq, ht_ins, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ht2⟩, ?_⟩
                intro q hq
                have hqt : q ∈ t := (Finset.mem_inter.mp hq).1
                have hqQ : q ∈ Q := (Finset.mem_inter.mp hq).2
                have hqy : q ≠ y := fun h => hyQ (h ▸ hqQ)
                have hpair_t : ({q, y} : Finset V) ∈ t.powersetCard 2 := by
                  refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hqy⟩
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
                refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp htE).2 hpair_t, ?_⟩
                intro hQ2; exact hyQ ((Finset.mem_powersetCard.mp hQ2).1 (by simp))
              -- Subcase 4a: Two pages with distinct bases and distinct apices -> apply hhyp!
              by_cases htwo : ∃ t₁ ∈ pages, ∃ t₂ ∈ pages, t₁ ∩ Q ≠ t₂ ∩ Q ∧ t₁ \ Q ≠ t₂ \ Q
              · obtain ⟨t₁, ht₁, t₂, ht₂, hb_ne, ha_ne⟩ := htwo
                obtain ⟨a, haQ, ha_eq, ht1_ins, hb1, hs1⟩ := hpage_apex t₁ ht₁
                obtain ⟨b, hbQ, hb_eq, ht2_ins, hb2, hs2⟩ := hpage_apex t₂ ht₂
                have hab : a ≠ b := fun h => ha_ne (by rw [ha_eq, hb_eq, h])
                -- (t₁ ∩ Q) and (t₂ ∩ Q) are distinct 2-subsets of 3-set Q -> their intersection is a singleton {x}
                have hinter1 : ((t₁ ∩ Q) ∩ (t₂ ∩ Q)).card = 1 := by
                  have hunion_le : ((t₁ ∩ Q) ∪ (t₂ ∩ Q)).card ≤ 3 := by
                    rw [← hQ3]; exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
                  have hlt : 2 < ((t₁ ∩ Q) ∪ (t₂ ∩ Q)).card := by
                    by_contra hle
                    have c1 : (t₁ ∩ Q).card = 2 := (Finset.mem_filter.mp ht₁).2
                    have c2 : (t₂ ∩ Q).card = 2 := (Finset.mem_filter.mp ht₂).2
                    have h1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := t₁ ∩ Q) (s₂ := t₂ ∩ Q)) (by omega)
                    have h2 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := t₁ ∩ Q) (s₂ := t₂ ∩ Q)) (by omega)
                    exact hb_ne (h1.trans h2.symm)
                  have hcu := Finset.card_union_add_card_inter (t₁ ∩ Q) (t₂ ∩ Q)
                  have c1 := (Finset.mem_filter.mp ht₁).2
                  have c2 := (Finset.mem_filter.mp ht₂).2
                  omega
                obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hinter1
                have hx_in : x ∈ (t₁ ∩ Q) ∩ (t₂ ∩ Q) := by rw [hx_eq]; simp
                have hx1 : x ∈ t₁ ∩ Q := (Finset.mem_inter.mp hx_in).1
                have hx2 : x ∈ t₂ ∩ Q := (Finset.mem_inter.mp hx_in).2
                have hxQ : x ∈ Q := (Finset.mem_inter.mp hx1).2
                obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx1, (Finset.mem_filter.mp ht₁).2] : ((t₁ ∩ Q).erase x).card = 1)
                obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx2, (Finset.mem_filter.mp ht₂).2] : ((t₂ ∩ Q).erase x).card = 1)
                have hu_er : u ∈ (t₁ ∩ Q).erase x := by rw [hu_eq]; simp
                have hv_er : v ∈ (t₂ ∩ Q).erase x := by rw [hv_eq]; simp
                have hux : u ≠ x := (Finset.mem_erase.mp hu_er).1
                have hvx : v ≠ x := (Finset.mem_erase.mp hv_er).1
                have hu1 : u ∈ t₁ ∩ Q := (Finset.mem_erase.mp hu_er).2
                have hv2 : v ∈ t₂ ∩ Q := (Finset.mem_erase.mp hv_er).2
                have huQ : u ∈ Q := (Finset.mem_inter.mp hu1).2
                have hvQ : v ∈ Q := (Finset.mem_inter.mp hv2).2
                have hb1_eq : t₁ ∩ Q = {u, x} := by have := (Finset.insert_erase hx1).symm; rw [hu_eq] at this; rw [this, Finset.pair_comm]
                have hb2_eq : t₂ ∩ Q = {x, v} := by have := (Finset.insert_erase hx2).symm; rw [hv_eq] at this; exact this
                have huv : u ≠ v := fun h => by
                  subst h
                  have : u ∈ (t₁ ∩ Q) ∩ (t₂ ∩ Q) := Finset.mem_inter.mpr ⟨hu1, hv2⟩
                  rw [hx_eq] at this; exact hux (Finset.mem_singleton.mp this)
                have hQ_eq : Q = {u, x, v} := by
                  have hsub : ({u, x, v} : Finset V) ⊆ Q := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
                  have hc3 : ({u, x, v} : Finset V).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [hux, huv]), Finset.card_pair hvx.symm]
                  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                have h5 : ({u, a, x, b, v} : Finset V).card = 5 := by
                  have hua : u ≠ a := fun h => haQ (h ▸ huQ)
                  have hub : u ≠ b := fun h => hbQ (h ▸ huQ)
                  have hax : a ≠ x := fun h => haQ (h.symm ▸ hxQ)
                  have hav : a ≠ v := fun h => haQ (h.symm ▸ hvQ)
                  have hxb : x ≠ b := fun h => hbQ (h ▸ hxQ)
                  have hbv : b ≠ v := fun h => hbQ (h.symm ▸ hvQ)
                  rw [Finset.card_insert_of_notMem (by simp [hua, hux, hub, huv]),
                      Finset.card_insert_of_notMem (by simp [hax, hab, hav]),
                      Finset.card_insert_of_notMem (by simp [hxb, hvx.symm]),
                      Finset.card_pair hbv]
                let sides : Finset (Finset V) := {{u, a}, {a, x}, {x, b}, {b, v}}
                have hsides_sub : sides ⊆ R := by
                  intro e he; simp only [sides, Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl | rfl | rfl
                  · exact hs1 u hu1
                  · rw [Finset.pair_comm]; exact hs1 x hx1
                  · exact hs2 x hx2
                  · rw [Finset.pair_comm]; exact hs2 v hv2
                -- Invoke hhyp!
                have hR_eq : R = E \ ({u, x, v} : Finset V).powersetCard 2 := by rw [← hQ_eq]
                obtain ⟨P, hP_pack, hP_card, hP_avoid⟩ := hhyp E u a x b v O B
                  (fun e he => ⟨hE2 e he, hedge_ge2 e he⟩) hy5 h5 (hQ_eq ▸ hQ_tri)
                  (hR_eq ▸ hsides_sub) (hR_eq ▸ hO_pack) (fun P' hP' => hO_max P' (hR_eq.symm ▸ hP'))
                  (hR_eq ▸ hB_cov) (fun C' hC' => hB_min C' (hR_eq.symm ▸ hC')) hB_eq_2O
                rw [← hR_eq] at hP_pack
                -- Add t₁ and t₂ to P!
                have ht1_tri : t₁ ∈ tri E := (Finset.mem_filter.mp ht₁).1
                have ht2_tri : t₂ ∈ tri E := (Finset.mem_filter.mp ht₂).1
                have ht12_ne : t₁ ≠ t₂ := fun h => hb_ne (by rw [h])
                have ht1_not_P : t₁ ∉ P := fun hm =>
                  (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP_pack.1 hm)).2
                    (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, (Finset.mem_filter.mp ht₁).2⟩))).2 hb1
                have ht2_not_P : t₂ ∉ P := fun hm =>
                  (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hP_pack.1 hm)).2
                    (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, (Finset.mem_filter.mp ht₂).2⟩))).2 hb2
                have ht12_inter : (t₁ ∩ t₂).card ≤ 1 := by
                  have hsub : t₁ ∩ t₂ ⊆ (t₁ ∩ Q) ∩ (t₂ ∩ Q) := by
                    intro z hz
                    have hz1 : z ∈ t₁ := (Finset.mem_inter.mp hz).1
                    have hz2 : z ∈ t₂ := (Finset.mem_inter.mp hz).2
                    rw [ht1_ins] at hz1; rw [ht2_ins] at hz2
                    rcases Finset.mem_insert.mp hz1 with rfl | h1
                    · rcases Finset.mem_insert.mp hz2 with h12 | h2
                      · exact False.elim (hab h12)
                      · exact False.elim (haQ (Finset.mem_inter.mp h2).2)
                    · rcases Finset.mem_insert.mp hz2 with rfl | h2
                      · exact False.elim (hbQ (Finset.mem_inter.mp h1).2)
                      · exact Finset.mem_inter.mpr ⟨h1, h2⟩
                  calc (t₁ ∩ t₂).card ≤ ((t₁ ∩ Q) ∩ (t₂ ∩ Q)).card := Finset.card_le_card hsub
                    _ = 1 := hinter1
                have hP_disj_ti : ∀ t ∈ P, (t ∩ t₁).card ≤ 1 ∧ (t ∩ t₂).card ≤ 1 := by
                  intro t htP
                  have htR : t.powersetCard 2 ⊆ R := (Finset.mem_filter.mp (hP_pack.1 htP)).2
                  constructor
                  · apply card_inter_le_one_of_disj_edges
                    rw [Finset.disjoint_left]; intro e het het1
                    have he_sub := (Finset.mem_powersetCard.mp het1).1
                    have he_card := (Finset.mem_powersetCard.mp het1).2
                    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he_card
                    have hp : p ∈ t₁ := he_sub (by simp)
                    have hq : q ∈ t₁ := he_sub (by simp)
                    rw [ht1_ins, hb1_eq] at hp hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                    rcases hp with hpa | hpu | hpx <;> rcases hq with hqa | hqu | hqx
                    · exact hpq (hpa.trans hqa.symm)
                    · rw [hpa, hqu] at het; exact hP_avoid t htP {u, a} (by simp) (by rw [Finset.pair_comm]; exact (Finset.mem_powersetCard.mp het).1)
                    · rw [hpa, hqx] at het; exact hP_avoid t htP {a, x} (by simp) (Finset.mem_powersetCard.mp het).1
                    · rw [hpu, hqa] at het; exact hP_avoid t htP {u, a} (by simp) (Finset.mem_powersetCard.mp het).1
                    · exact hpq (hpu.trans hqu.symm)
                    · rw [hpu, hqx] at het; exact (Finset.mem_sdiff.mp (htR het)).2 (by rw [← hb1_eq]; exact hb1)
                    · rw [hpx, hqa] at het; exact hP_avoid t htP {a, x} (by simp) (by rw [Finset.pair_comm]; exact (Finset.mem_powersetCard.mp het).1)
                    · rw [hpx, hqu] at het; exact (Finset.mem_sdiff.mp (htR het)).2 (by rw [Finset.pair_comm, ← hb1_eq]; exact hb1)
                    · exact hpq (hpx.trans hqx.symm)
                  · apply card_inter_le_one_of_disj_edges
                    rw [Finset.disjoint_left]; intro e het het2
                    have he_sub := (Finset.mem_powersetCard.mp het2).1
                    have he_card := (Finset.mem_powersetCard.mp het2).2
                    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he_card
                    have hp : p ∈ t₂ := he_sub (by simp)
                    have hq : q ∈ t₂ := he_sub (by simp)
                    rw [ht2_ins, hb2_eq] at hp hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                    rcases hp with hpb | hpx | hpv <;> rcases hq with hqb | hqx | hqv
                    · exact hpq (hpb.trans hqb.symm)
                    · rw [hpb, hqx] at het; exact hP_avoid t htP {x, b} (by simp) (by rw [Finset.pair_comm]; exact (Finset.mem_powersetCard.mp het).1)
                    · rw [hpb, hqv] at het; exact hP_avoid t htP {b, v} (by simp) (Finset.mem_powersetCard.mp het).1
                    · rw [hpx, hqb] at het; exact hP_avoid t htP {x, b} (by simp) (Finset.mem_powersetCard.mp het).1
                    · exact hpq (hpx.trans hqx.symm)
                    · rw [hpx, hqv] at het; exact (Finset.mem_sdiff.mp (htR het)).2 (by rw [← hb2_eq]; exact hb2)
                    · rw [hpv, hqb] at het; exact hP_avoid t htP {b, v} (by simp) (by rw [Finset.pair_comm]; exact (Finset.mem_powersetCard.mp het).1)
                    · rw [hpv, hqx] at het; exact (Finset.mem_sdiff.mp (htR het)).2 (by rw [Finset.pair_comm, ← hb2_eq]; exact hb2)
                    · exact hpq (hpv.trans hqv.symm)
                let P1 := insert t₁ (insert t₂ P)
                let B1 := B ∪ Q.powersetCard 2
                refine ⟨P1, B1, ⟨?_, ?_⟩, ⟨Finset.union_subset (Finset.Subset.trans hB_cov.1 Finset.sdiff_subset) hQ2_sub, ?_⟩, ?_⟩
                · intro t ht; simp only [P1, Finset.mem_insert] at ht
                  rcases ht with rfl | rfl | htP
                  · exact ht1_tri
                  · exact ht2_tri
                  · exact tri_mono Finset.sdiff_subset (hP_pack.1 htP)
                · intro t ht w hw htw
                  simp only [P1, Finset.mem_insert] at ht hw
                  rcases ht with rfl | rfl | htP <;> rcases hw with rfl | rfl | hwP
                  · exact False.elim (htw rfl)
                  · exact ht12_inter
                  · rw [Finset.inter_comm]; exact (hP_disj_ti w hwP).1
                  · rw [Finset.inter_comm]; exact ht12_inter
                  · exact False.elim (htw rfl)
                  · rw [Finset.inter_comm]; exact (hP_disj_ti w hwP).2
                  · exact (hP_disj_ti t htP).1
                  · exact (hP_disj_ti t htP).2
                  · exact hP_pack.2 t htP w hwP htw
                · intro t ht; rcases htri_class t ht with htR | htQ | ht2
                  · obtain ⟨e, heB, het⟩ := hB_cov.2 t htR; exact ⟨e, Finset.mem_union_left _ heB, het⟩
                  · rw [htQ]
                    obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [Finset.card_powersetCard, hQ3]; decide : 0 < (Q.powersetCard 2).card)
                    exact ⟨e, Finset.mem_union_right _ he, (Finset.mem_powersetCard.mp he).1⟩
                  · exact ⟨t ∩ Q, Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ht2⟩), Finset.inter_subset_left⟩
                · have hnot1 : t₁ ∉ insert t₂ P := by simp only [Finset.mem_insert]; rintro (h | h) <;> [exact ht12_ne h; exact ht1_not_P h]
                  have hP1c : P1.card = O.card + 2 := by
                    dsimp only [P1]; rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem ht2_not_P, hP_card]
                  have hQ2c : (Q.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, hQ3]; decide
                  have hB1c : B1.card ≤ B.card + 3 := by
                    calc B1.card ≤ B.card + (Q.powersetCard 2).card := Finset.card_union_le _ _
                      _ = B.card + 3 := by rw [hQ2c]
                  omega
              · -- Subcase 4b: Either all pages share ≤ 1 base, OR all pages share 1 apex!
                by_cases hone_base : ∃ e0 ∈ Q.powersetCard 2, ∀ t ∈ pages, t ∩ Q = e0
                · obtain ⟨e0, he0Q, hall_e0⟩ := hone_base
                  refine ⟨insert Q O, insert e0 B, hpack_insQ, ⟨?_, ?_⟩, ?_⟩
                  · intro e he; rcases Finset.mem_insert.mp he with rfl | heB
                    · exact hQ2_sub he0Q
                    · exact Finset.sdiff_subset (hB_cov.1 heB)
                  · intro t ht; rcases htri_class t ht with htR | rfl | ht2
                    · obtain ⟨e, heB, het⟩ := hB_cov.2 t htR; exact ⟨e, Finset.mem_insert_of_mem heB, het⟩
                    · exact ⟨e0, Finset.mem_insert_self e0 B, (Finset.mem_powersetCard.mp he0Q).1⟩
                    · have heq := hall_e0 t (Finset.mem_filter.mpr ⟨ht, ht2⟩)
                      exact ⟨e0, Finset.mem_insert_self e0 B, by rw [← heq]; exact Finset.inter_subset_left⟩
                  · have hP1c : (insert Q O).card = O.card + 1 := Finset.card_insert_of_notMem hQ_not_O
                    have hB1c : (insert e0 B).card ≤ B.card + 1 := Finset.card_insert_le e0 B
                    omega
                · -- At least 2 distinct bases -> all pages share a unique apex a ∉ Q!
                  have htwo_b : ∃ t₁ ∈ pages, ∃ t₂ ∈ pages, t₁ ∩ Q ≠ t₂ ∩ Q := by
                    by_contra hall_s; push Not at hall_s
                    by_cases hne : pages.Nonempty
                    · obtain ⟨t₁, ht₁⟩ := hne
                      exact hone_base ⟨t₁ ∩ Q, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (Finset.mem_filter.mp ht₁).2⟩,
                        fun t ht => (hall_s t₁ ht₁ t ht).symm⟩
                    · obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by rw [Finset.card_powersetCard, hQ3]; decide : 0 < (Q.powersetCard 2).card)
                      have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
                      exact hone_base ⟨e0, he0, fun t ht => by rw [hemp] at ht; exact False.elim (Finset.notMem_empty _ ht)⟩
                  obtain ⟨t₁, ht₁, t₂, ht₂, hb12⟩ := htwo_b
                  obtain ⟨a, haQ, ha1_eq, _, hb1, hs1⟩ := hpage_apex t₁ ht₁
                  obtain ⟨a₂, _, ha2_eq, _, hb2, hs2⟩ := hpage_apex t₂ ht₂
                  have ha12 : t₁ \ Q = t₂ \ Q := by by_contra hne; exact htwo ⟨t₁, ht₁, t₂, ht₂, hb12, hne⟩
                  have haa2 : a₂ = a := Finset.singleton_injective (ha2_eq.symm.trans (ha12.symm.trans ha1_eq))
                  have ha2_eq' : t₂ \ Q = {a} := by rw [← haa2]; exact ha2_eq
                  have hs2' : ∀ q ∈ t₂ ∩ Q, ({q, a} : Finset V) ∈ R := by rw [← haa2]; exact hs2
                  have hall_apex : ∀ t ∈ pages, t = insert a (t ∩ Q) := by
                    intro t ht
                    obtain ⟨y, _, hy_eq, ht_ins, _, _⟩ := hpage_apex t ht
                    have hya : y = a := by
                      by_cases h1 : t ∩ Q = t₁ ∩ Q
                      · have h2 : t ∩ Q ≠ t₂ ∩ Q := by rw [h1]; exact hb12
                        have hs : t \ Q = t₂ \ Q := by by_contra hne; exact htwo ⟨t, ht, t₂, ht₂, h2, hne⟩
                        exact Finset.singleton_injective (hy_eq.symm.trans (hs.trans ha2_eq'))
                      · have hs : t \ Q = t₁ \ Q := by by_contra hne; exact htwo ⟨t, ht, t₁, ht₁, h1, hne⟩
                        exact Finset.singleton_injective (hy_eq.symm.trans (hs.trans ha1_eq))
                    rw [← hya]; exact ht_ins
                  -- Union of two distinct 2-subsets of Q is Q, so every q ∈ Q has {q, a} ∈ R ⊆ E!
                  have hunion_Q : (t₁ ∩ Q) ∪ (t₂ ∩ Q) = Q := by
                    have hsub : (t₁ ∩ Q) ∪ (t₂ ∩ Q) ⊆ Q := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
                    have hlt : 2 < ((t₁ ∩ Q) ∪ (t₂ ∩ Q)).card := by
                      by_contra hle
                      have c1 : (t₁ ∩ Q).card = 2 := (Finset.mem_filter.mp ht₁).2
                      have c2 : (t₂ ∩ Q).card = 2 := (Finset.mem_filter.mp ht₂).2
                      have h1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := t₁ ∩ Q) (s₂ := t₂ ∩ Q)) (by omega)
                      have h2 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := t₁ ∩ Q) (s₂ := t₂ ∩ Q)) (by omega)
                      exact hb12 (h1.trans h2.symm)
                    exact Finset.eq_of_subset_of_card_le hsub (by omega)
                  have hall_spokes : ∀ q ∈ Q, ({q, a} : Finset V) ∈ E := by
                    intro q hq; rw [← hunion_Q] at hq
                    rcases Finset.mem_union.mp hq with h1 | h2
                    · exact Finset.sdiff_subset (hs1 q h1)
                    · exact Finset.sdiff_subset (hs2' q h2)
                  obtain ⟨u, x, v, hux, huv, hxv, hQ_eq⟩ := Finset.card_eq_three.mp hQ3
                  have huQ : u ∈ Q := by rw [hQ_eq]; simp
                  have hxQ : x ∈ Q := by rw [hQ_eq]; simp
                  have hvQ : v ∈ Q := by rw [hQ_eq]; simp
                  -- Cover Q and all pages on Q with apex a using 2 opposite edges: {u, x} and {v, a}!
                  have hux_E : ({u, x} : Finset V) ∈ E := hQ2_sub (Finset.mem_powersetCard.mpr
                    ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, Finset.card_pair hux⟩)
                  have hva_E : ({v, a} : Finset V) ∈ E := hall_spokes v hvQ
                  let B1 := insert {u, x} (insert {v, a} B)
                  refine ⟨insert Q O, B1, hpack_insQ, ⟨?_, ?_⟩, ?_⟩
                  · intro e he; simp only [B1, Finset.mem_insert] at he
                    rcases he with rfl | rfl | heB <;> [exact hux_E; exact hva_E; exact Finset.sdiff_subset (hB_cov.1 heB)]
                  · intro t ht; rcases htri_class t ht with htR | rfl | ht2
                    · obtain ⟨e, heB, het⟩ := hB_cov.2 t htR
                      exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heB), het⟩
                    · exact ⟨{u, x}, Finset.mem_insert_self _ _, by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩
                    · have ht_ins := hall_apex t (Finset.mem_filter.mpr ⟨ht, ht2⟩)
                      by_cases hv_in : v ∈ t ∩ Q
                      · refine ⟨{v, a}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
                        rw [ht_ins]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl <;> [exact Finset.mem_insert_of_mem hv_in; exact Finset.mem_insert_self _ _]
                      · have hsub_ux : t ∩ Q ⊆ {u, x} := by
                          intro z hz
                          have hzQ : z ∈ Q := (Finset.mem_inter.mp hz).2
                          rw [hQ_eq] at hzQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
                          rcases hzQ with rfl | rfl | rfl
                          · exact Or.inl rfl
                          · exact Or.inr rfl
                          · exact False.elim (hv_in hz)
                        have heq_ux : t ∩ Q = {u, x} := Finset.eq_of_subset_of_card_le hsub_ux (by rw [Finset.card_pair hux, ht2])
                        exact ⟨{u, x}, Finset.mem_insert_self _ _, by rw [← heq_ux]; exact Finset.inter_subset_left⟩
                  · have hP1c : (insert Q O).card = O.card + 1 := Finset.card_insert_of_notMem hQ_not_O
                    have hB1c : B1.card ≤ B.card + 2 := by
                      dsimp only [B1]; linarith [Finset.card_insert_le ({u, x} : Finset V) (insert {v, a} B), Finset.card_insert_le ({v, a} : Finset V) B]
                    omega

end Main

end Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCoverAux

theorem Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover : (by
  classical
  exact
    (∀ {V : Type} [Fintype V] [DecidableEq V]
       (E : Finset (Finset V)) (u a x b v : V)
       (O B : Finset (Finset V)),
       let tri := fun D : Finset (Finset V) =>
         ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
       let deg := fun e : Finset V => ((tri E).filter (fun t => e ⊆ t)).card
       let R := E \ ({u, x, v} : Finset V).powersetCard 2
       let sides := ({{u, a}, {a, x}, {x, b}, {b, v}} : Finset (Finset V))
       let packs := fun P : Finset (Finset V) =>
         P ⊆ tri R ∧ (∀ t ∈ P, ∀ w ∈ P, t ≠ w → (t ∩ w).card ≤ 1)
       let covers := fun C : Finset (Finset V) =>
         C ⊆ R ∧ (∀ t ∈ tri R, ∃ e ∈ C, e ⊆ t)
       (∀ e ∈ E, e.card = 2 ∧ 2 ≤ deg e) →
       (∀ y ∈ E.biUnion (fun e => e), 5 ≤ (E.filter (fun e => y ∈ e ∧ 3 ≤ deg e)).card) →
       ({u, a, x, b, v} : Finset V).card = 5 →
       ({u, x, v} : Finset V) ∈ tri E → sides ⊆ R →
       packs O → (∀ P, packs P → P.card ≤ O.card) →
       covers B → (∀ C, covers C → B.card ≤ C.card) →
       B.card = 2 * O.card →
       ∃ P : Finset (Finset V), packs P ∧ P.card = O.card ∧
         ∀ t ∈ P, ∀ e ∈ sides, ¬ e ⊆ t) →
    (letI := Classical.propDecidable;
     ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
     let triangle := fun t : Finset (Fin n) => t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b;
     (∀ F : Finset (Finset (Fin n)), (∀ t ∈ F, triangle t) → (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) → F.card ≤ k) →
     ∃ D : Finset (Finset (Fin n)), D.card ≤ 2*k ∧ (∀ e ∈ D, e.card = 2 ∧ ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b) ∧ ∀ t : Finset (Fin n), triangle t → ∃ e ∈ D, e ⊆ t)) := by
  classical
  intro hhyp n k G
  dsimp only
  intro hmax_k
  let E : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b)
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have htri_iff : ∀ t : Finset (Fin n),
      t ∈ Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCoverAux.tri E ↔
      (t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b) := by
    intro t
    dsimp only [Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCoverAux.tri]
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨ht3, hsub⟩
      refine ⟨ht3, fun a ha b hb hab => ?_⟩
      have he : ({a, b} : Finset (Fin n)) ∈ E := hsub (Finset.mem_powersetCard.mpr
        ⟨by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, Finset.card_pair hab⟩)
      exact (Finset.mem_filter.mp he).2 a (by simp) b (by simp) hab
    · rintro ⟨ht3, hadj⟩
      refine ⟨ht3, fun e he => ?_⟩
      have he_sub := (Finset.mem_powersetCard.mp he).1
      have he2 := (Finset.mem_powersetCard.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he2⟩,
        fun a ha b hb hab => hadj a (he_sub ha) b (he_sub hb) hab⟩
  obtain ⟨P, B, hP, hB, hcard⟩ :=
    Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCoverAux.tuza_from_hyp hhyp E hE2
  have hPk : P.card ≤ k :=
    hmax_k P (fun t ht => (htri_iff t).mp (hP.1 ht)) (fun t ht u hu htu => by convert hP.2 t ht u hu htu)
  refine ⟨B, by omega, fun e he => ?_, fun t ht => hB.2 t ((htri_iff t).mpr ht)⟩
  have heE : e ∈ E := hB.1 he
  exact ⟨hE2 e heE, (Finset.mem_filter.mp heE).2⟩
