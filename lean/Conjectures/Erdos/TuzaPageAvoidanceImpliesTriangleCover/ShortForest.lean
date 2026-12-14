import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

namespace Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.ShortForestHelpers

open Finset

private def supp {V : Type} [DecidableEq V] (F : Finset (Finset V)) : Finset V :=
  F.biUnion (fun e => e)

private def deg {V : Type} [DecidableEq V] (F : Finset (Finset V)) (x : V) : ℕ :=
  (F.filter (fun e => x ∈ e)).card

private def isGraph {V : Type} [DecidableEq V] (F : Finset (Finset V)) : Prop :=
  ∀ e ∈ F, e.card = 2

private def isForest {V : Type} [DecidableEq V] (F : Finset (Finset V)) : Prop :=
  ∀ D : Finset (Finset V), D ⊆ F → D.Nonempty → ∃ x ∈ supp D, deg D x = 1

private def isMatching {V : Type} [DecidableEq V] (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

private lemma mem_supp_iff {V : Type} [DecidableEq V] {F : Finset (Finset V)} {x : V} :
    x ∈ supp F ↔ ∃ e ∈ F, x ∈ e := by simp [supp]

private lemma deg_pos_iff {V : Type} [DecidableEq V] {F : Finset (Finset V)} {x : V} :
    0 < deg F x ↔ x ∈ supp F := by simp [deg, supp, Finset.card_pos, Finset.Nonempty]

private lemma deg_eq_zero_iff {V : Type} [DecidableEq V] {F : Finset (Finset V)} {x : V} :
    deg F x = 0 ↔ x ∉ supp F := by
  rw [← not_iff_not]; push Not; simpa [Nat.pos_iff_ne_zero] using (@deg_pos_iff V _ F x)

private lemma supp_mono {V : Type} [DecidableEq V] {F G : Finset (Finset V)} (h : F ⊆ G) :
    supp F ⊆ supp G := fun _ hx => by
  rcases mem_supp_iff.mp hx with ⟨e, he, hxe⟩; exact mem_supp_iff.mpr ⟨e, h he, hxe⟩

private lemma pair_other {V : Type} [DecidableEq V] {e : Finset V} {x : V}
    (hc : e.card = 2) (hx : x ∈ e) : ∃ y : V, y ≠ x ∧ e = {x, y} := by
  rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, rfl⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, Finset.pair_comm a x⟩

private lemma pair_ne_of_not_mem {V : Type} [DecidableEq V] {a b : V} {e : Finset V}
    (h : a ∉ e) : ({a, b} : Finset V) ≠ e := fun heq => h (heq ▸ by simp)

private lemma disjoint_pair_pair {V : Type} [DecidableEq V] {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint ({a, b} : Finset V) {c, d} := by
  rw [Finset.disjoint_left]; intro z hz1 hz2
  simp only [mem_insert, mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
  · exact hac h
  · exact had h
  · exact hbc h
  · exact hbd h

private lemma deg_ge_two_of_mem {V : Type} [DecidableEq V] {D : Finset (Finset V)}
    (e1 e2 : Finset V) {x : V} (h1 : e1 ∈ D) (h2 : e2 ∈ D) (hne : e1 ≠ e2)
    (hx1 : x ∈ e1) (hx2 : x ∈ e2) : 2 ≤ deg D x := by
  have hs : ({e1, e2} : Finset (Finset V)) ⊆ D.filter (fun g => x ∈ g) := by
    intro g hg; simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact mem_filter.mpr ⟨h1, hx1⟩
    · exact mem_filter.mpr ⟨h2, hx2⟩
  have hc := Finset.card_le_card hs
  rwa [Finset.card_pair hne] at hc

private lemma ne_of_disjoint_nonempty {V : Type} [DecidableEq V] {e1 e2 : Finset V}
    (hd : Disjoint e1 e2) (hne : e1.Nonempty) : e1 ≠ e2 := by
  intro h; subst h; rcases hne with ⟨z, hz⟩; exact Finset.disjoint_left.mp hd hz hz

private lemma isMatching_pair {V : Type} [DecidableEq V] {e1 e2 : Finset V}
    (hd : Disjoint e1 e2) : isMatching ({e1, e2} : Finset (Finset V)) := by
  intro a ha b hb hne; simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · exact hd
  · exact hd.symm
  · exact absurd rfl hne

private lemma isMatching_triple {V : Type} [DecidableEq V] {e1 e2 e3 : Finset V}
    (d12 : Disjoint e1 e2) (d13 : Disjoint e1 e3) (d23 : Disjoint e2 e3) :
    isMatching ({e1, e2, e3} : Finset (Finset V)) := by
  intro a ha b hb hne; simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact d12
  · exact d13
  · exact d12.symm
  · exact absurd rfl hne
  · exact d23
  · exact d13.symm
  · exact d23.symm
  · exact absurd rfl hne

private lemma isMatching_union {V : Type} [DecidableEq V] {A B : Finset (Finset V)}
    (hA : isMatching A) (hB : isMatching B) (hAB : ∀ a ∈ A, ∀ b ∈ B, Disjoint a b) :
    isMatching (A ∪ B) := by
  intro a ha b hb hne; rw [mem_union] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hA a ha b hb hne
  · exact hAB a ha b hb
  · exact (hAB b hb a ha).symm
  · exact hB a ha b hb hne

private lemma isMatching_insert {V : Type} [DecidableEq V] {e : Finset V} {A : Finset (Finset V)}
    (hA : isMatching A) (he : ∀ a ∈ A, Disjoint e a) : isMatching (insert e A) := by
  intro a ha b hb hne; rw [mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hne
  · exact he b hb
  · exact (he a ha).symm
  · exact hA a ha b hb hne

private lemma disjoint_of_forall_disjoint {V : Type} [DecidableEq V] {A B : Finset (Finset V)}
    (hne : ∀ a ∈ A, a.Nonempty) (hAB : ∀ a ∈ A, ∀ b ∈ B, Disjoint a b) : Disjoint A B := by
  rw [Finset.disjoint_left]; intro a haA haB
  rcases hne a haA with ⟨z, hz⟩
  exact Finset.disjoint_left.mp (hAB a haA a haB) hz hz

private lemma deg_eq_one_exists_unique {V : Type} [DecidableEq V] {F : Finset (Finset V)} {x : V}
    (hd : deg F x = 1) : ∃ e ∈ F, x ∈ e ∧ ∀ f ∈ F, x ∈ f → f = e := by
  rcases Finset.card_eq_one.mp hd with ⟨e, he⟩
  have hem : e ∈ F.filter (fun f => x ∈ f) := by rw [he]; exact mem_singleton_self e
  rw [mem_filter] at hem
  refine ⟨e, hem.1, hem.2, fun f hf hxf => ?_⟩
  have hfm : f ∈ F.filter (fun g => x ∈ g) := mem_filter.mpr ⟨hf, hxf⟩
  rwa [he, mem_singleton] at hfm

private lemma deg_eq_two_exists {V : Type} [DecidableEq V] {F : Finset (Finset V)} {x : V}
    (hg : isGraph F) (hd : deg F x = 2) :
    ∃ y z : V, y ≠ z ∧ y ≠ x ∧ z ≠ x ∧
      ({x, y} : Finset V) ∈ F ∧ ({x, z} : Finset V) ∈ F ∧
      ∀ e ∈ F, x ∈ e → e = {x, y} ∨ e = {x, z} := by
  rcases Finset.card_eq_two.mp hd with ⟨e1, e2, h12, hfilt⟩
  have h1m : e1 ∈ F.filter (fun e => x ∈ e) := by rw [hfilt]; exact mem_insert_self e1 {e2}
  have h2m : e2 ∈ F.filter (fun e => x ∈ e) := by rw [hfilt]; exact mem_insert_of_mem (mem_singleton_self e2)
  have h1 := mem_filter.mp h1m
  have h2 := mem_filter.mp h2m
  rcases pair_other (hg e1 h1.1) h1.2 with ⟨y, hyx, rfl⟩
  rcases pair_other (hg e2 h2.1) h2.2 with ⟨z, hzx, rfl⟩
  refine ⟨y, z, fun h => h12 (by rw [h]), hyx, hzx, h1.1, h2.1, fun e he hxe => ?_⟩
  have : e ∈ F.filter (fun g => x ∈ g) := mem_filter.mpr ⟨he, hxe⟩
  rwa [hfilt, mem_insert, mem_singleton] at this

private lemma deg_erase_of_not_mem {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    {e : Finset V} {x : V} (hx : x ∉ e) : deg (F.erase e) x = deg F x := by
  unfold deg; congr 1; ext f; simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hfe => hx (hfe ▸ h.2), h.1⟩, h.2⟩⟩

private lemma deg_filter_add_not {V : Type} [DecidableEq V] (F : Finset (Finset V))
    (p : Finset V → Prop) [DecidablePred p] (x : V) :
    deg (F.filter p) x + deg (F.filter (fun e => ¬ p e)) x = deg F x := by
  unfold deg
  rw [← Finset.card_union_of_disjoint
        (Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Finset.disjoint_filter_filter_not F F p)),
      ← Finset.filter_union, Finset.filter_union_filter_not_eq]

private lemma deg_le_card_erase {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    {S : Finset V} {x : V} (hg : isGraph F) (hS : supp F ⊆ S) :
    deg F x ≤ (S.erase x).card := by
  unfold deg
  have hsub : F.filter (fun e => x ∈ e) ⊆ (S.erase x).image (fun y => ({x, y} : Finset V)) := by
    intro e he; rw [mem_filter] at he
    rcases pair_other (hg e he.1) he.2 with ⟨y, hyx, rfl⟩
    exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyx, hS (mem_supp_iff.mpr ⟨{x, y}, he.1, by simp⟩)⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma deg_eq_card_erase_mem {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    {S : Finset V} {x : V} (hg : isGraph F) (hS : supp F ⊆ S)
    (hcard : (S.erase x).card ≤ deg F x) :
    ∀ y ∈ S, y ≠ x → ({x, y} : Finset V) ∈ F := by
  have hsub : F.filter (fun e => x ∈ e) ⊆ (S.erase x).image (fun y => ({x, y} : Finset V)) := by
    intro e he; rw [mem_filter] at he
    rcases pair_other (hg e he.1) he.2 with ⟨y, hyx, rfl⟩
    exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyx, hS (mem_supp_iff.mpr ⟨{x, y}, he.1, by simp⟩)⟩, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans hcard)
  intro y hy hyx
  have hmem : ({x, y} : Finset V) ∈ F.filter (fun e => x ∈ e) := by
    rw [heq, mem_image]; exact ⟨y, mem_erase.mpr ⟨hyx, hy⟩, rfl⟩
  exact (mem_filter.mp hmem).1

private lemma exists_neighbor_ne {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    {S : Finset V} {x y : V} (hg : isGraph F) (hS : supp F ⊆ S) (hd : 2 ≤ deg F x) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ ({x, z} : Finset V) ∈ F := by
  rcases Finset.one_lt_card.mp (by unfold deg at hd; omega : 1 < (F.filter (fun e => x ∈ e)).card)
    with ⟨e1, he1, e2, he2, hne⟩
  rw [mem_filter] at he1 he2
  rcases pair_other (hg e1 he1.1) he1.2 with ⟨z1, hz1x, rfl⟩
  rcases pair_other (hg e2 he2.1) he2.2 with ⟨z2, hz2x, rfl⟩
  by_cases hz1y : z1 = y
  · exact ⟨z2, hS (mem_supp_iff.mpr ⟨{x, z2}, he2.1, by simp⟩), hz2x,
      fun h => hne (by rw [hz1y, h]), he2.1⟩
  · exact ⟨z1, hS (mem_supp_iff.mpr ⟨{x, z1}, he1.1, by simp⟩), hz1x, hz1y, he1.1⟩

private lemma exists_neighbor {V : Type} [DecidableEq V] {F : Finset (Finset V)}
    {S : Finset V} {x : V} (hg : isGraph F) (hS : supp F ⊆ S) (hd : 1 ≤ deg F x) :
    ∃ z ∈ S, z ≠ x ∧ ({x, z} : Finset V) ∈ F := by
  rcases Finset.card_pos.mp (by unfold deg at hd; omega : 0 < (F.filter (fun e => x ∈ e)).card)
    with ⟨e, he⟩
  rw [mem_filter] at he
  rcases pair_other (hg e he.1) he.2 with ⟨z, hzx, rfl⟩
  exact ⟨z, hS (mem_supp_iff.mpr ⟨{x, z}, he.1, by simp⟩), hzx, he.1⟩

private lemma forest_subset {V : Type} [DecidableEq V] {F G : Finset (Finset V)}
    (hF : isForest F) (hG : G ⊆ F) : isForest G :=
  fun D hD hne => hF D (hD.trans hG) hne

private lemma no_all_deg_ge_two {V : Type} [DecidableEq V] {J D : Finset (Finset V)}
    (hJ : isForest J) (hDJ : D ⊆ J) (hne : D.Nonempty)
    (hdeg : ∀ x ∈ supp D, 2 ≤ deg D x) : False := by
  rcases hJ D hDJ hne with ⟨x, hx, hdx⟩
  have := hdeg x hx; omega

private lemma forest_two_leaves {V : Type} [DecidableEq V] :
    ∀ n : ℕ, ∀ T : Finset (Finset V), T.card = n → isGraph T → isForest T → T.Nonempty →
      ∃ x y : V, x ≠ y ∧ x ∈ supp T ∧ y ∈ supp T ∧ deg T x = 1 ∧ deg T y = 1
  | 0, T, hcard, _, _, hne => absurd (Finset.card_eq_zero.mp hcard) hne.ne_empty
  | 1, T, hcard, hg, _, _ => by
      rcases Finset.card_eq_one.mp hcard with ⟨e, rfl⟩
      rcases Finset.card_eq_two.mp (hg e (by simp)) with ⟨a, b, hab, rfl⟩
      refine ⟨a, b, hab, mem_supp_iff.mpr ⟨{a, b}, by simp, by simp⟩,
        mem_supp_iff.mpr ⟨{a, b}, by simp, by simp⟩, ?_, ?_⟩
      · unfold deg; rw [Finset.filter_singleton]; simp
      · unfold deg; rw [Finset.filter_singleton]; simp
  | n + 2, T, hcard, hg, hf, hne => by
      rcases hf T Subset.rfl hne with ⟨x, hx, hdx⟩
      rcases deg_eq_one_exists_unique hdx with ⟨e, heT, hxe, hunique⟩
      rcases pair_other (hg e heT) hxe with ⟨p, hpx, rfl⟩
      set T' := T.erase ({x, p} : Finset V)
      have hcard' : T'.card = n + 1 := by rw [card_erase_of_mem heT, hcard]; omega
      rcases forest_two_leaves (n + 1) T' hcard'
        (fun f hf' => hg f (mem_of_mem_erase hf')) (forest_subset hf (erase_subset _ _))
        (Finset.card_pos.mp (by omega)) with ⟨u, v, huv, hu', hv', hdu', hdv'⟩
      have hxnot : x ∉ supp T' := fun hxs => by
        rcases mem_supp_iff.mp hxs with ⟨f, hf', hxf⟩
        rw [mem_erase] at hf'; exact hf'.1 (hunique f hf'.2 hxf)
      by_cases hup : u = p
      · have hvp : v ≠ p := fun h => huv (hup.trans h.symm)
        have hvx : v ≠ x := fun h => hxnot (h ▸ hv')
        refine ⟨x, v, hvx.symm, hx, supp_mono (erase_subset _ _) hv', hdx, ?_⟩
        rw [← deg_erase_of_not_mem (by simp [hvx, hvp] : v ∉ ({x, p} : Finset V))]; exact hdv'
      · have hux : u ≠ x := fun h => hxnot (h ▸ hu')
        refine ⟨x, u, hux.symm, hx, supp_mono (erase_subset _ _) hu', hdx, ?_⟩
        rw [← deg_erase_of_not_mem (by simp [hux, hup] : u ∉ ({x, p} : Finset V))]; exact hdu'

private lemma forest_card_lt_supp {V : Type} [DecidableEq V] :
    ∀ n : ℕ, ∀ T : Finset (Finset V), T.card = n → isGraph T → isForest T → T.Nonempty →
      T.card + 1 ≤ (supp T).card
  | 0, T, hcard, _, _, hne => absurd (Finset.card_eq_zero.mp hcard) hne.ne_empty
  | 1, T, hcard, hg, _, _ => by
      rcases Finset.card_eq_one.mp hcard with ⟨e, rfl⟩
      rcases Finset.card_eq_two.mp (hg e (by simp)) with ⟨a, b, hab, rfl⟩
      have := Finset.card_le_card (fun x hx => mem_supp_iff.mpr ⟨{a, b}, by simp, hx⟩ : ({a, b} : Finset V) ⊆ supp {{a, b}})
      rw [Finset.card_pair hab] at this; simp only [card_singleton]; omega
  | n + 2, T, hcard, hg, hf, hne => by
      rcases hf T Subset.rfl hne with ⟨x, hx, hdx⟩
      rcases deg_eq_one_exists_unique hdx with ⟨e, heT, hxe, hunique⟩
      set T' := T.erase e
      have hcard' : T'.card = n + 1 := by rw [card_erase_of_mem heT, hcard]; omega
      have ih := forest_card_lt_supp (n + 1) T' hcard'
        (fun f hf' => hg f (mem_of_mem_erase hf')) (forest_subset hf (erase_subset _ _))
        (Finset.card_pos.mp (by omega))
      have hsub : supp T' ⊆ (supp T).erase x := fun y hy =>
        mem_erase.mpr ⟨fun hyx => by
          rcases mem_supp_iff.mp (hyx ▸ hy) with ⟨f, hf', hxf⟩
          rw [mem_erase] at hf'; exact hf'.1 (hunique f hf'.2 hxf), supp_mono (erase_subset _ _) hy⟩
      have hle := Finset.card_le_card hsub
      rw [card_erase_of_mem hx] at hle
      have hpos : 1 ≤ (supp T).card := Finset.card_pos.mpr ⟨x, hx⟩
      omega

private lemma forest_orient {V : Type} [DecidableEq V] :
    ∀ n : ℕ, ∀ T : Finset (Finset V), T.card = n → isGraph T → isForest T →
      ∀ r : V, ∃ f : Finset V → V,
        (∀ e ∈ T, f e ∈ e) ∧
        (∀ e1 ∈ T, ∀ e2 ∈ T, e1 ≠ e2 → f e1 ≠ f e2) ∧
        (∀ e ∈ T, f e ≠ r)
  | 0, T, hcard, _, _, r => by
      rw [Finset.card_eq_zero.mp hcard]; exact ⟨fun _ => r, by simp, by simp, by simp⟩
  | n + 1, T, hcard, hg, hf, r => by
      rcases forest_two_leaves (n + 1) T hcard hg hf (Finset.card_pos.mp (by omega)) with
        ⟨x, y, hxy, hx, hy, hdx, hdy⟩
      have hex : ∃ u ∈ supp T, u ≠ r ∧ deg T u = 1 := by
        by_cases hxr : x = r
        · exact ⟨y, hy, fun hyr => hxy (hxr.trans hyr.symm), hdy⟩
        · exact ⟨x, hx, hxr, hdx⟩
      rcases hex with ⟨u, _, hur, hdu⟩
      rcases deg_eq_one_exists_unique hdu with ⟨e, heT, hue, hunique⟩
      set T' := T.erase e
      have hcard' : T'.card = n := by rw [card_erase_of_mem heT, hcard]; omega
      rcases forest_orient n T' hcard'
        (fun f hf' => hg f (mem_of_mem_erase hf')) (forest_subset hf (erase_subset _ _)) r
        with ⟨f', hf'mem, hf'inj, hf'r⟩
      have hunot : u ∉ supp T' := fun hus => by
        rcases mem_supp_iff.mp hus with ⟨g, hg', hug⟩
        rw [mem_erase] at hg'; exact hg'.1 (hunique g hg'.2 hug)
      refine ⟨Function.update f' e u, ?_, ?_, ?_⟩
      · intro g hgT; by_cases hge : g = e
        · subst hge; simpa using hue
        · rw [Function.update_of_ne hge]; exact hf'mem g (mem_erase.mpr ⟨hge, hgT⟩)
      · intro e1 he1 e2 he2 hne12
        by_cases h1 : e1 = e
        · subst h1; rw [Function.update_self, Function.update_of_ne hne12.symm]
          intro heq; exact hunot (heq ▸ mem_supp_iff.mpr ⟨e2, mem_erase.mpr ⟨hne12.symm, he2⟩,
            hf'mem e2 (mem_erase.mpr ⟨hne12.symm, he2⟩)⟩)
        · by_cases h2 : e2 = e
          · subst h2; rw [Function.update_of_ne h1, Function.update_self]
            intro heq; exact hunot (heq ▸ mem_supp_iff.mpr ⟨e1, mem_erase.mpr ⟨h1, he1⟩,
              hf'mem e1 (mem_erase.mpr ⟨h1, he1⟩)⟩)
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hf'inj e1 (mem_erase.mpr ⟨h1, he1⟩) e2 (mem_erase.mpr ⟨h2, he2⟩) hne12
      · intro g hgT; by_cases hge : g = e
        · subst hge; simpa using hur
        · rw [Function.update_of_ne hge]; exact hf'r g (mem_erase.mpr ⟨hge, hgT⟩)

private lemma k4_matching_of_min_deg_two {V : Type} [DecidableEq V]
    {F : Finset (Finset V)} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hg : isGraph F) (hsub : supp F ⊆ {a, b, c, d})
    (hda : 2 ≤ deg F a) (hdb : 2 ≤ deg F b) (hdc : 2 ≤ deg F c) (hdd : 2 ≤ deg F d) :
    ∃ e1 e2 : Finset V, e1 ∈ F ∧ e2 ∈ F ∧ Disjoint e1 e2 := by
  by_cases habF : ({a, b} : Finset V) ∈ F
  · by_cases hcdF : ({c, d} : Finset V) ∈ F
    · exact ⟨{a, b}, {c, d}, habF, hcdF, disjoint_pair_pair hac had hbc hbd⟩
    · have hcaF : ({c, a} : Finset V) ∈ F := by
        have hs : F.filter (fun e => c ∈ e) ⊆ ({a, b} : Finset V).image (fun y => ({c, y} : Finset V)) := by
          intro e he; rw [mem_filter] at he
          rcases pair_other (hg e he.1) he.2 with ⟨y, hyc, rfl⟩
          have hyS : y ∈ ({a, b, c, d} : Finset V) :=
            hsub (mem_supp_iff.mpr ⟨{c, y}, he.1, mem_insert_of_mem (mem_singleton_self y)⟩)
          have hyd : y ≠ d := fun h => hcdF (h ▸ he.1)
          simp only [mem_insert, mem_singleton] at hyS
          exact mem_image.mpr ⟨y, by rcases hyS with rfl | rfl | rfl | rfl <;> simp_all, rfl⟩
        have heq := Finset.eq_of_subset_of_card_le hs
          (Finset.card_image_le.trans (by rw [Finset.card_pair hab]; exact hdc))
        have hm : ({c, a} : Finset V) ∈ F.filter (fun e => c ∈ e) := by
          rw [heq]; exact mem_image.mpr ⟨a, by simp, rfl⟩
        exact (mem_filter.mp hm).1
      rcases exists_neighbor_ne hg hsub hdd (y := a) with ⟨z, hzS, hzd, hza, hdzF⟩
      have hzc : z ≠ c := fun h => hcdF (by rw [Finset.pair_comm]; exact h ▸ hdzF)
      have hzb : z = b := by simp only [mem_insert, mem_singleton] at hzS; rcases hzS with rfl | rfl | rfl | rfl <;> simp_all
      rw [hzb] at hdzF
      exact ⟨{c, a}, {d, b}, hcaF, hdzF, disjoint_pair_pair hcd hbc.symm had hab⟩
  · have hsub_a : F.filter (fun e => a ∈ e) ⊆ ({c, d} : Finset V).image (fun y => ({a, y} : Finset V)) := by
      intro e he; rw [mem_filter] at he
      rcases pair_other (hg e he.1) he.2 with ⟨y, hya, rfl⟩
      have hyS : y ∈ ({a, b, c, d} : Finset V) :=
        hsub (mem_supp_iff.mpr ⟨{a, y}, he.1, mem_insert_of_mem (mem_singleton_self y)⟩)
      have hyb : y ≠ b := fun h => habF (h ▸ he.1)
      simp only [mem_insert, mem_singleton] at hyS
      exact mem_image.mpr ⟨y, by rcases hyS with rfl | rfl | rfl | rfl <;> simp_all, rfl⟩
    have heqa := Finset.eq_of_subset_of_card_le hsub_a
      (Finset.card_image_le.trans (by rw [Finset.card_pair hcd]; exact hda))
    have hacF : ({a, c} : Finset V) ∈ F :=
      (mem_filter.mp (by rw [heqa]; exact mem_image.mpr ⟨c, by simp, rfl⟩ : ({a, c} : Finset V) ∈ F.filter (fun e => a ∈ e))).1
    have hadF : ({a, d} : Finset V) ∈ F :=
      (mem_filter.mp (by rw [heqa]; exact mem_image.mpr ⟨d, by simp, rfl⟩ : ({a, d} : Finset V) ∈ F.filter (fun e => a ∈ e))).1
    rcases exists_neighbor hg hsub (by omega : 1 ≤ deg F b) with ⟨z, hzS, hzb, hbzF⟩
    have hza : z ≠ a := fun h => habF (by rw [Finset.pair_comm]; exact h ▸ hbzF)
    simp only [mem_insert, mem_singleton] at hzS
    rcases hzS with hz | hz | hz | hz
    · exact absurd hz hza
    · exact absurd hz hzb
    · rw [hz] at hbzF; exact ⟨{a, d}, {b, c}, hadF, hbzF, disjoint_pair_pair hab hac hbd.symm hcd.symm⟩
    · rw [hz] at hbzF; exact ⟨{a, c}, {b, d}, hacF, hbzF, disjoint_pair_pair hab had hbc.symm hcd⟩

private lemma pair_eq_cases {V : Type} [DecidableEq V] {u1 v1 u2 v2 : V}
    (huv2 : u2 ≠ v2) (h : ({u1, v1} : Finset V) = {u2, v2}) :
    (u2 = u1 ∧ v2 = v1) ∨ (u2 = v1 ∧ v2 = u1) := by
  have h1 : u2 ∈ ({u1, v1} : Finset V) := by rw [h]; simp
  have h2 : v2 ∈ ({u1, v1} : Finset V) := by rw [h]; simp
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2.symm huv2
  · exact Or.inl ⟨rfl, h2⟩
  · exact Or.inr ⟨rfl, h2⟩
  · exact absurd h2.symm huv2

private structure SF {V : Type} [DecidableEq V] where
  E : Finset (Finset V)
  hEne : E.Nonempty
  hEg : isGraph E
  hEmin : ∀ x ∈ supp E, 2 ≤ deg E x
  hHcard : ((supp E).filter (fun x => 3 ≤ deg E x)).card ≤ 4
  hJf : isForest (E.filter (fun e => ¬ e ⊆ (supp E).filter (fun x => 3 ≤ deg E x)))
  hLLdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
    Disjoint e ((supp E).filter (fun x => 3 ≤ deg E x)) →
    Disjoint f ((supp E).filter (fun x => 3 ≤ deg E x)) → Disjoint e f

namespace SF

variable {V : Type} [DecidableEq V] (G : SF (V := V))

private def H : Finset V := (supp G.E).filter (fun x => 3 ≤ deg G.E x)
private def L : Finset V := supp G.E \ G.H
private def E_HH : Finset (Finset V) := G.E.filter (fun e => e ⊆ G.H)
private def J : Finset (Finset V) := G.E.filter (fun e => ¬ e ⊆ G.H)
private def E_LL : Finset (Finset V) := G.E.filter (fun e => Disjoint e G.H)
private def L_1 : Finset V := G.L.filter (fun w => w ∉ supp G.E_LL)
private def pair1 (w : V) : Finset V := G.H.filter (fun x => ({x, w} : Finset V) ∈ G.E)
private def pair2 (e : Finset V) : Finset V := G.H.filter (fun x => ∃ w ∈ e, ({x, w} : Finset V) ∈ G.E)
private def F_1 : Finset (Finset V) := G.L_1.image G.pair1
private def F_2 : Finset (Finset V) := G.E_LL.image G.pair2
private def F_J : Finset (Finset V) := G.F_1 ∪ G.F_2

private lemma H_sub : G.H ⊆ supp G.E := filter_subset _ _
private lemma E_HH_sub : G.E_HH ⊆ G.E := filter_subset _ _
private lemma J_sub : G.J ⊆ G.E := filter_subset _ _
private lemma L1_sub : G.L_1 ⊆ G.L := filter_subset _ _
private lemma E_HH_g : isGraph G.E_HH := fun e he => G.hEg e (G.E_HH_sub he)
private lemma J_g : isGraph G.J := fun e he => G.hEg e (G.J_sub he)
private lemma J_f : isForest G.J := G.hJf

private lemma E_LL_sub_J : G.E_LL ⊆ G.J := fun e he => by
  rw [E_LL, mem_filter] at he; rw [J, mem_filter]
  refine ⟨he.1, fun hsub => ?_⟩
  rcases Finset.card_eq_two.mp (G.hEg e he.1) with ⟨a, b, _, rfl⟩
  have ha1 : a ∈ ({a, b} : Finset V) := by simp
  exact Finset.disjoint_left.mp he.2 ha1 (hsub ha1)

private lemma E_HH_supp : supp G.E_HH ⊆ G.H := fun _ hx => by
  rcases mem_supp_iff.mp hx with ⟨e, he, hxe⟩; exact (mem_filter.mp he).2 hxe

private lemma deg_split (x : V) : deg G.E_HH x + deg G.J x = deg G.E x :=
  deg_filter_add_not G.E (fun e => e ⊆ G.H) x

private lemma L_deg2 {w : V} (hw : w ∈ G.L) : deg G.E w = 2 := by
  rw [L, mem_sdiff] at hw; have := G.hEmin w hw.1
  have : ¬ 3 ≤ deg G.E w := fun h3 => hw.2 (mem_filter.mpr ⟨hw.1, h3⟩); omega

private lemma L_degJ {w : V} (hw : w ∈ G.L) : deg G.J w = 2 := by
  have h1 := G.deg_split w
  have h2 : deg G.E_HH w = 0 := deg_eq_zero_iff.mpr (fun hm => (mem_sdiff.mp hw).2 (G.E_HH_supp hm))
  have h3 := G.L_deg2 hw; omega

private lemma H_ge3 : 3 ≤ G.H.card := by
  by_contra hlt; push Not at hlt
  by_cases hJne : G.J.Nonempty
  · refine no_all_deg_ge_two G.J_f Subset.rfl hJne (fun x hx => ?_)
    by_cases hxH : x ∈ G.H
    · have h3 : 3 ≤ deg G.E x := (mem_filter.mp hxH).2
      have hHH := deg_le_card_erase G.E_HH_g G.E_HH_supp (x := x)
      rw [card_erase_of_mem hxH] at hHH; have := G.deg_split x; omega
    · rw [G.L_degJ (mem_sdiff.mpr ⟨supp_mono G.J_sub hx, hxH⟩)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hJne
    rcases G.hEne with ⟨e0, he0⟩
    rcases Finset.card_eq_two.mp (G.hEg e0 he0) with ⟨x, y, _, rfl⟩
    have hxE : x ∈ supp G.E := mem_supp_iff.mpr ⟨{x, y}, he0, by simp⟩
    have hJx : deg G.J x = 0 := by simp [deg, hJne]
    have hsp := G.deg_split x
    have hxH : x ∈ G.H := G.E_HH_supp (deg_pos_iff.mp (by have := G.hEmin x hxE; omega))
    have hHH := deg_le_card_erase G.E_HH_g G.E_HH_supp (x := x)
    rw [card_erase_of_mem hxH] at hHH; have h3 := (mem_filter.mp hxH).2; omega

private lemma E_LL_uniq {e1 e2 : Finset V} {w : V}
    (h1 : e1 ∈ G.E_LL) (h2 : e2 ∈ G.E_LL) (hw1 : w ∈ e1) (hw2 : w ∈ e2) : e1 = e2 := by
  by_contra hne
  exact Finset.disjoint_left.mp
    (G.hLLdisj e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 hne
      (mem_filter.mp h1).2 (mem_filter.mp h2).2) hw1 hw2

private lemma E_LL_match : isMatching G.E_LL :=
  fun e he f hf hne => G.hLLdisj e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hne
    (mem_filter.mp he).2 (mem_filter.mp hf).2

private lemma E_LL_ne {e : Finset V} (he : e ∈ G.E_LL) : e.Nonempty :=
  Finset.card_pos.mp (by rw [G.hEg e (G.J_sub (G.E_LL_sub_J he))]; omega)

private lemma L1_nb {w : V} (hw : w ∈ G.L_1) :
    ∃ u v : V, u ≠ v ∧ u ∈ G.H ∧ v ∈ G.H ∧
      ({u, w} : Finset V) ∈ G.E ∧ ({v, w} : Finset V) ∈ G.E ∧
      ∀ e ∈ G.E, w ∈ e → e = {u, w} ∨ e = {v, w} := by
  have hwL := G.L1_sub hw
  have hwnot := (mem_filter.mp hw).2
  rcases deg_eq_two_exists G.hEg (G.L_deg2 hwL) with ⟨u, v, huv, _, _, heu, hev, hall⟩
  have hmemH : ∀ z, ({w, z} : Finset V) ∈ G.E → z ∈ G.H := fun z hez => by
    by_contra hzH
    have hd : Disjoint ({w, z} : Finset V) G.H := by
      rw [Finset.disjoint_left]; intro q hq hqH
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact (mem_sdiff.mp hwL).2 hqH
      · exact hzH hqH
    exact hwnot (mem_supp_iff.mpr ⟨{w, z}, mem_filter.mpr ⟨hez, hd⟩, by simp⟩)
  refine ⟨u, v, huv, hmemH u heu, hmemH v hev, by rwa [Finset.pair_comm], by rwa [Finset.pair_comm],
    fun e he hwe => ?_⟩
  rcases hall e he hwe with rfl | rfl
  · exact Or.inl (Finset.pair_comm w u)
  · exact Or.inr (Finset.pair_comm w v)

private lemma ELL_nb {e : Finset V} (he : e ∈ G.E_LL) :
    ∃ w1 w2 u v : V, w1 ≠ w2 ∧ u ≠ v ∧ w1 ∈ G.L ∧ w2 ∈ G.L ∧ u ∈ G.H ∧ v ∈ G.H ∧
      e = {w1, w2} ∧ ({u, w1} : Finset V) ∈ G.E ∧ ({v, w2} : Finset V) ∈ G.E ∧
      (∀ f ∈ G.E, w1 ∈ f → f = {w1, w2} ∨ f = {u, w1}) ∧
      (∀ f ∈ G.E, w2 ∈ f → f = {w1, w2} ∨ f = {v, w2}) := by
  have heE := (mem_filter.mp he).1; have heD := (mem_filter.mp he).2
  rcases Finset.card_eq_two.mp (G.hEg e heE) with ⟨w1, w2, h12, rfl⟩
  have hw1m : w1 ∈ ({w1, w2} : Finset V) := by simp
  have hw2m : w2 ∈ ({w1, w2} : Finset V) := by simp
  have hw1L : w1 ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨{w1, w2}, heE, hw1m⟩,
    fun h => Finset.disjoint_left.mp heD hw1m h⟩
  have hw2L : w2 ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨{w1, w2}, heE, hw2m⟩,
    fun h => Finset.disjoint_left.mp heD hw2m h⟩
  have hex_end : ∀ w w' : V, w ∈ G.L → ({w, w'} : Finset V) = {w1, w2} →
      ∃ u ∈ G.H, ({u, w} : Finset V) ∈ G.E ∧ ∀ f ∈ G.E, w ∈ f → f = {w1, w2} ∨ f = {u, w} := by
    intro w w' hwL heqww
    rcases deg_eq_two_exists G.hEg (G.L_deg2 hwL) with ⟨a, b, hab, haw, hbw, hea, heb, hall⟩
    have hm := hall {w1, w2} heE (by rw [← heqww]; simp)
    have hoth : ∃ u, ({u, w} : Finset V) ∈ G.E ∧ ({u, w} : Finset V) ≠ {w1, w2} ∧
        ∀ f ∈ G.E, w ∈ f → f = {w1, w2} ∨ f = {u, w} := by
      rcases hm with h | h
      · refine ⟨b, by rwa [Finset.pair_comm], fun hEq => ?_, fun f hf hwf => ?_⟩
        · have : b ∈ ({w, a} : Finset V) := by rw [← h, ← hEq]; simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> tauto
        · rcases hall f hf hwf with rfl | rfl
          · exact Or.inl h.symm
          · exact Or.inr (Finset.pair_comm w b)
      · refine ⟨a, by rwa [Finset.pair_comm], fun hEq => ?_, fun f hf hwf => ?_⟩
        · have : a ∈ ({w, b} : Finset V) := by rw [← h, ← hEq]; simp
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> tauto
        · rcases hall f hf hwf with rfl | rfl
          · exact Or.inr (Finset.pair_comm w a)
          · exact Or.inl h.symm
    rcases hoth with ⟨u, heu, hne12, hallu⟩
    have huH : u ∈ G.H := by
      by_contra huH
      have hd : Disjoint ({u, w} : Finset V) G.H := by
        rw [Finset.disjoint_left]; intro z hz hzH
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact huH hzH
        · exact (mem_sdiff.mp hwL).2 hzH
      have hwm1 : w ∈ ({u, w} : Finset V) := by simp
      have hwm2 : w ∈ ({w1, w2} : Finset V) := by rw [← heqww]; simp
      exact Finset.disjoint_left.mp (G.hLLdisj {u, w} heu {w1, w2} heE hne12 hd heD) hwm1 hwm2
    exact ⟨u, huH, heu, hallu⟩
  rcases hex_end w1 w2 hw1L rfl with ⟨u, huH, heu, hallu⟩
  rcases hex_end w2 w1 hw2L (Finset.pair_comm w2 w1) with ⟨v, hvH, hev, hallv⟩
  have huv : u ≠ v := by
    intro h; subst h
    set D : Finset (Finset V) := {{w1, w2}, {u, w1}, {u, w2}}
    have hDJ : D ⊆ G.J := fun f hf => by
      simp only [D, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact G.E_LL_sub_J he
      · exact mem_filter.mpr ⟨heu, fun hs => (mem_sdiff.mp hw1L).2 (hs (by simp))⟩
      · exact mem_filter.mpr ⟨hev, fun hs => (mem_sdiff.mp hw2L).2 (hs (by simp))⟩
    have hu1 : u ∉ ({w1, w2} : Finset V) := fun hm => by
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (mem_sdiff.mp hw1L).2 huH
      · exact (mem_sdiff.mp hw2L).2 huH
    have hw1not : w1 ∉ ({u, w2} : Finset V) := fun hm => by
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (mem_sdiff.mp hw1L).2 huH
      · exact h12 rfl
    have hne1 : ({w1, w2} : Finset V) ≠ {u, w1} := (pair_ne_of_not_mem (b := w1) hu1).symm
    have hne2 : ({w1, w2} : Finset V) ≠ {u, w2} := (pair_ne_of_not_mem (b := w2) hu1).symm
    have hne3 : ({u, w1} : Finset V) ≠ {u, w2} := by
      rw [Finset.pair_comm u w1]; exact pair_ne_of_not_mem (b := u) hw1not
    refine no_all_deg_ge_two G.J_f hDJ ⟨{w1, w2}, by simp [D]⟩ (fun x hx => ?_)
    rcases mem_supp_iff.mp hx with ⟨f, hf, hxf⟩
    simp only [D, mem_insert, mem_singleton] at hf
    have hxc : x = w1 ∨ x = w2 ∨ x = u := by
      rcases hf with rfl | rfl | rfl <;> (simp only [mem_insert, mem_singleton] at hxf; tauto)
    rcases hxc with hx | hx | hx
    · rw [hx]; exact deg_ge_two_of_mem {w1, w2} {u, w1} (by simp [D]) (by simp [D]) hne1 (by simp) (by simp)
    · rw [hx]; exact deg_ge_two_of_mem {w1, w2} {u, w2} (by simp [D]) (by simp [D]) hne2 (by simp) (by simp)
    · rw [hx]; exact deg_ge_two_of_mem {u, w1} {u, w2} (by simp [D]) (by simp [D]) hne3 (by simp) (by simp)
  exact ⟨w1, w2, u, v, h12, huv, hw1L, hw2L, huH, hvH, rfl, heu, hev, hallu, hallv⟩

private lemma pair1_eq {w u v : V} (huH : u ∈ G.H) (hvH : v ∈ G.H)
    (heu : ({u, w} : Finset V) ∈ G.E) (hev : ({v, w} : Finset V) ∈ G.E)
    (hall : ∀ e ∈ G.E, w ∈ e → e = {u, w} ∨ e = {v, w}) : G.pair1 w = {u, v} := by
  ext x; simp only [pair1, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, hxe⟩
    have hxw : x ≠ w := fun h => by have hc := G.hEg {x, w} hxe; rw [h] at hc; simp at hc
    rcases hall {x, w} hxe (by simp) with h | h
    · have : x ∈ ({u, w} : Finset V) := by rw [← h]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> tauto
    · have : x ∈ ({v, w} : Finset V) := by rw [← h]; simp
      simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> tauto
  · rintro (rfl | rfl)
    · exact ⟨huH, heu⟩
    · exact ⟨hvH, hev⟩

private lemma pair2_eq {e : Finset V} {w1 w2 u v : V}
    (hw1L : w1 ∈ G.L) (hw2L : w2 ∈ G.L) (huH : u ∈ G.H) (hvH : v ∈ G.H)
    (heq : e = {w1, w2}) (heu : ({u, w1} : Finset V) ∈ G.E) (hev : ({v, w2} : Finset V) ∈ G.E)
    (hall1 : ∀ f ∈ G.E, w1 ∈ f → f = {w1, w2} ∨ f = {u, w1})
    (hall2 : ∀ f ∈ G.E, w2 ∈ f → f = {w1, w2} ∨ f = {v, w2}) : G.pair2 e = {u, v} := by
  subst heq; ext x; simp only [pair2, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hxH, ⟨w, hw, hxw⟩⟩
    rcases hw with hw | hw
    · rw [hw] at hxw
      rcases hall1 {x, w1} hxw (by simp) with h | h
      · have : x ∈ ({w1, w2} : Finset V) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hxH (mem_sdiff.mp hw1L).2
        · exact absurd hxH (mem_sdiff.mp hw2L).2
      · have : x ∈ ({u, w1} : Finset V) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact absurd hxH (mem_sdiff.mp hw1L).2
    · rw [hw] at hxw
      rcases hall2 {x, w2} hxw (by simp) with h | h
      · have : x ∈ ({w1, w2} : Finset V) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hxH (mem_sdiff.mp hw1L).2
        · exact absurd hxH (mem_sdiff.mp hw2L).2
      · have : x ∈ ({v, w2} : Finset V) := by rw [← h]; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inr rfl
        · exact absurd hxH (mem_sdiff.mp hw2L).2
  · rintro (rfl | rfl)
    · exact ⟨huH, w1, Or.inl rfl, heu⟩
    · exact ⟨hvH, w2, Or.inr rfl, hev⟩

private lemma FJ_g : isGraph G.F_J := fun p hp => by
  rw [F_J, mem_union] at hp; rcases hp with hp1 | hp2
  · rcases mem_image.mp hp1 with ⟨w, hw, rfl⟩
    rcases G.L1_nb hw with ⟨u, v, huv, huH, hvH, heu, hev, hall⟩
    rw [G.pair1_eq huH hvH heu hev hall]; exact Finset.card_pair huv
  · rcases mem_image.mp hp2 with ⟨e, he, rfl⟩
    rcases G.ELL_nb he with ⟨w1, w2, u, v, _, huv, hw1L, hw2L, huH, hvH, heq, heu, hev, h1, h2⟩
    rw [G.pair2_eq hw1L hw2L huH hvH heq heu hev h1 h2]; exact Finset.card_pair huv

private lemma F1_g : isGraph G.F_1 := fun p hp => G.FJ_g p (mem_union_left _ hp)

private lemma FJ_supp : supp G.F_J ⊆ G.H := fun _ hx => by
  rcases mem_supp_iff.mp hx with ⟨p, hp, hxp⟩
  rw [F_J, mem_union] at hp; rcases hp with hp1 | hp2
  · rcases mem_image.mp hp1 with ⟨w, _, rfl⟩; exact (mem_filter.mp hxp).1
  · rcases mem_image.mp hp2 with ⟨e, _, rfl⟩; exact (mem_filter.mp hxp).1

private lemma ne_sameH {x w1 w2 : V} (hx : x ∈ G.H) (hw1 : w1 ∉ G.H) (hne : w1 ≠ w2) :
    ({x, w1} : Finset V) ≠ {x, w2} := by
  rw [Finset.pair_comm x w1]
  exact pair_ne_of_not_mem (fun hm => by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> tauto)

private lemma ne_LL_HL {x w1 w2 w : V} (hx : x ∈ G.H) (hw1 : w1 ∉ G.H) (hw2 : w2 ∉ G.H) :
    ({w1, w2} : Finset V) ≠ {x, w} :=
  (pair_ne_of_not_mem (fun hm => by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl <;> tauto)).symm

private lemma pair1_inj {w1 w2 : V} (hw1 : w1 ∈ G.L_1) (hw2 : w2 ∈ G.L_1)
    (heq : G.pair1 w1 = G.pair1 w2) : w1 = w2 := by
  by_contra h12
  rcases G.L1_nb hw1 with ⟨u, v, huv, huH, hvH, heu1, hev1, hall1⟩
  have hp1 := G.pair1_eq huH hvH heu1 hev1 hall1
  have hp2 : G.pair1 w2 = {u, v} := heq.symm.trans hp1
  have heu2 : ({u, w2} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hp2]; simp : u ∈ G.pair1 w2)).2
  have hev2 : ({v, w2} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hp2]; simp : v ∈ G.pair1 w2)).2
  have hw1H := (mem_sdiff.mp (G.L1_sub hw1)).2
  have hw2H := (mem_sdiff.mp (G.L1_sub hw2)).2
  set D : Finset (Finset V) := {{u, w1}, {v, w1}, {u, w2}, {v, w2}}
  have hDJ : D ⊆ G.J := fun f hf => by
    simp only [D, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨heu1, fun hs => hw1H (hs (by simp))⟩
    · exact mem_filter.mpr ⟨hev1, fun hs => hw1H (hs (by simp))⟩
    · exact mem_filter.mpr ⟨heu2, fun hs => hw2H (hs (by simp))⟩
    · exact mem_filter.mpr ⟨hev2, fun hs => hw2H (hs (by simp))⟩
  have hne_uv1 : ({u, w1} : Finset V) ≠ {v, w1} :=
    pair_ne_of_not_mem (fun hm => by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv rfl; exact hw1H huH)
  have hne_uv2 : ({u, w2} : Finset V) ≠ {v, w2} :=
    pair_ne_of_not_mem (fun hm => by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv rfl; exact hw2H huH)
  refine no_all_deg_ge_two G.J_f hDJ ⟨{u, w1}, by simp [D]⟩ (fun x hx => ?_)
  rcases mem_supp_iff.mp hx with ⟨f, hf, hxf⟩
  simp only [D, mem_insert, mem_singleton] at hf
  have hxc : x = u ∨ x = v ∨ x = w1 ∨ x = w2 := by
    rcases hf with rfl | rfl | rfl | rfl <;>
      (simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp)
  rcases hxc with hx | hx | hx | hx
  · rw [hx]; exact deg_ge_two_of_mem {u, w1} {u, w2} (by simp [D]) (by simp [D]) (G.ne_sameH huH hw1H h12) (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {v, w1} {v, w2} (by simp [D]) (by simp [D]) (G.ne_sameH hvH hw1H h12) (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {u, w1} {v, w1} (by simp [D]) (by simp [D]) hne_uv1 (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {u, w2} {v, w2} (by simp [D]) (by simp [D]) hne_uv2 (by simp) (by simp)

private lemma pair2_inj {e1 e2 : Finset V} (he1 : e1 ∈ G.E_LL) (he2 : e2 ∈ G.E_LL)
    (heq : G.pair2 e1 = G.pair2 e2) : e1 = e2 := by
  by_contra h12
  have hdisj := G.hLLdisj e1 (mem_filter.mp he1).1 e2 (mem_filter.mp he2).1 h12
    (mem_filter.mp he1).2 (mem_filter.mp he2).2
  rcases G.ELL_nb he1 with ⟨a1, b1, u1, v1, _, _, ha1L, hb1L, hu1H, hv1H, he1eq, heu1, hev1, h1a, h1b⟩
  rcases G.ELL_nb he2 with ⟨a2, b2, u2, v2, _, huv2, ha2L, hb2L, hu2H, hv2H, he2eq, heu2, hev2, h2a, h2b⟩
  have hcases := pair_eq_cases huv2
    ((G.pair2_eq ha1L hb1L hu1H hv1H he1eq heu1 hev1 h1a h1b).symm.trans
      (heq.trans (G.pair2_eq ha2L hb2L hu2H hv2H he2eq heu2 hev2 h2a h2b)))
  have ha1H := (mem_sdiff.mp ha1L).2; have hb1H := (mem_sdiff.mp hb1L).2
  have ha2H := (mem_sdiff.mp ha2L).2; have hb2H := (mem_sdiff.mp hb2L).2
  have ha1m : a1 ∈ e1 := by rw [he1eq]; simp
  have hb1m : b1 ∈ e1 := by rw [he1eq]; simp
  have ha12 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp hdisj ha1m (by rw [he2eq, h]; simp)
  have ha1b2 : a1 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj ha1m (by rw [he2eq, h]; simp)
  have hb1a2 : b1 ≠ a2 := fun h => Finset.disjoint_left.mp hdisj hb1m (by rw [he2eq, h]; simp)
  have hb1b2 : b1 ≠ b2 := fun h => Finset.disjoint_left.mp hdisj hb1m (by rw [he2eq, h]; simp)
  set D : Finset (Finset V) := {{a1, b1}, {u1, a1}, {v1, b1}, {a2, b2}, {u2, a2}, {v2, b2}}
  have hDJ : D ⊆ G.J := fun f hf => by
    simp only [D, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← he1eq]; exact G.E_LL_sub_J he1
    · exact mem_filter.mpr ⟨heu1, fun hs => ha1H (hs (by simp))⟩
    · exact mem_filter.mpr ⟨hev1, fun hs => hb1H (hs (by simp))⟩
    · rw [← he2eq]; exact G.E_LL_sub_J he2
    · exact mem_filter.mpr ⟨heu2, fun hs => ha2H (hs (by simp))⟩
    · exact mem_filter.mpr ⟨hev2, fun hs => hb2H (hs (by simp))⟩
  refine no_all_deg_ge_two G.J_f hDJ ⟨{a1, b1}, by simp [D]⟩ (fun x hx => ?_)
  rcases mem_supp_iff.mp hx with ⟨f, hf, hxf⟩
  simp only [D, mem_insert, mem_singleton] at hf
  have hxc : x = a1 ∨ x = b1 ∨ x = a2 ∨ x = b2 ∨ x = u1 ∨ x = v1 := by
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl
      · rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl
      · rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      · simp
  rcases hxc with hx | hx | hx | hx | hx | hx
  · rw [hx]; exact deg_ge_two_of_mem {a1, b1} {u1, a1} (by simp [D]) (by simp [D]) (G.ne_LL_HL hu1H ha1H hb1H) (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {a1, b1} {v1, b1} (by simp [D]) (by simp [D]) (G.ne_LL_HL hv1H ha1H hb1H) (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {a2, b2} {u2, a2} (by simp [D]) (by simp [D]) (G.ne_LL_HL hu2H ha2H hb2H) (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {a2, b2} {v2, b2} (by simp [D]) (by simp [D]) (G.ne_LL_HL hv2H ha2H hb2H) (by simp) (by simp)
  · rw [hx]; rcases hcases with ⟨hu2eq, _⟩ | ⟨_, hv2eq⟩
    · exact deg_ge_two_of_mem {u1, a1} {u1, a2} (by simp [D]) (by rw [← hu2eq]; simp [D]) (G.ne_sameH hu1H ha1H ha12) (by simp) (by simp)
    · exact deg_ge_two_of_mem {u1, a1} {u1, b2} (by simp [D]) (by rw [← hv2eq]; simp [D]) (G.ne_sameH hu1H ha1H ha1b2) (by simp) (by simp)
  · rw [hx]; rcases hcases with ⟨_, hv2eq⟩ | ⟨hu2eq, _⟩
    · exact deg_ge_two_of_mem {v1, b1} {v1, b2} (by simp [D]) (by rw [← hv2eq]; simp [D]) (G.ne_sameH hv1H hb1H hb1b2) (by simp) (by simp)
    · exact deg_ge_two_of_mem {v1, b1} {v1, a2} (by simp [D]) (by rw [← hu2eq]; simp [D]) (G.ne_sameH hv1H hb1H hb1a2) (by simp) (by simp)

private lemma F12_disj : Disjoint G.F_1 G.F_2 := by
  rw [Finset.disjoint_left]; intro p hp1 hp2
  rcases mem_image.mp hp1 with ⟨w, hw, rfl⟩
  rcases mem_image.mp hp2 with ⟨e, he, heq⟩
  rcases G.L1_nb hw with ⟨u1, v1, huv1, hu1H, hv1H, heu1, hev1, hall1⟩
  rcases G.ELL_nb he with ⟨a, b, u2, v2, _, huv2, haL, hbL, hu2H, hv2H, heeq, heu2, hev2, halla, hallb⟩
  have hcases := pair_eq_cases huv2
    ((G.pair1_eq hu1H hv1H heu1 hev1 hall1).symm.trans
      (heq.symm.trans (G.pair2_eq haL hbL hu2H hv2H heeq heu2 hev2 halla hallb)))
  have hwH := (mem_sdiff.mp (G.L1_sub hw)).2
  have haH := (mem_sdiff.mp haL).2; have hbH := (mem_sdiff.mp hbL).2
  have hwa : w ≠ a := fun h => (mem_filter.mp hw).2 (mem_supp_iff.mpr ⟨e, he, by rw [heeq, h]; simp⟩)
  have hwb : w ≠ b := fun h => (mem_filter.mp hw).2 (mem_supp_iff.mpr ⟨e, he, by rw [heeq, h]; simp⟩)
  set D : Finset (Finset V) := {{u1, w}, {v1, w}, {a, b}, {u2, a}, {v2, b}}
  have hDJ : D ⊆ G.J := fun f hf => by
    simp only [D, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨heu1, fun hs => hwH (hs (by simp))⟩
    · exact mem_filter.mpr ⟨hev1, fun hs => hwH (hs (by simp))⟩
    · rw [← heeq]; exact G.E_LL_sub_J he
    · exact mem_filter.mpr ⟨heu2, fun hs => haH (hs (by simp))⟩
    · exact mem_filter.mpr ⟨hev2, fun hs => hbH (hs (by simp))⟩
  have hne_uw_vw : ({u1, w} : Finset V) ≠ {v1, w} :=
    pair_ne_of_not_mem (fun hm => by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact huv1 rfl; exact hwH hu1H)
  refine no_all_deg_ge_two G.J_f hDJ ⟨{u1, w}, by simp [D]⟩ (fun x hx => ?_)
  rcases mem_supp_iff.mp hx with ⟨f, hf, hxf⟩
  simp only [D, mem_insert, mem_singleton] at hf
  have hxc : x = w ∨ x = a ∨ x = b ∨ x = u1 ∨ x = v1 := by
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl <;> simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl
      · rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · simp
    · simp only [mem_insert, mem_singleton] at hxf; rcases hxf with rfl | rfl
      · rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      · simp
  rcases hxc with hx | hx | hx | hx | hx
  · rw [hx]; exact deg_ge_two_of_mem {u1, w} {v1, w} (by simp [D]) (by simp [D]) hne_uw_vw (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {a, b} {u2, a} (by simp [D]) (by simp [D]) (G.ne_LL_HL hu2H haH hbH) (by simp) (by simp)
  · rw [hx]; exact deg_ge_two_of_mem {a, b} {v2, b} (by simp [D]) (by simp [D]) (G.ne_LL_HL hv2H haH hbH) (by simp) (by simp)
  · rw [hx]; rcases hcases with ⟨hu2eq, _⟩ | ⟨_, hv2eq⟩
    · exact deg_ge_two_of_mem {u1, w} {u1, a} (by simp [D]) (by rw [← hu2eq]; simp [D]) (G.ne_sameH hu1H hwH hwa) (by simp) (by simp)
    · exact deg_ge_two_of_mem {u1, w} {u1, b} (by simp [D]) (by rw [← hv2eq]; simp [D]) (G.ne_sameH hu1H hwH hwb) (by simp) (by simp)
  · rw [hx]; rcases hcases with ⟨_, hv2eq⟩ | ⟨hu2eq, _⟩
    · exact deg_ge_two_of_mem {v1, w} {v1, b} (by simp [D]) (by rw [← hv2eq]; simp [D]) (G.ne_sameH hv1H hwH hwb) (by simp) (by simp)
    · exact deg_ge_two_of_mem {v1, w} {v1, a} (by simp [D]) (by rw [← hu2eq]; simp [D]) (G.ne_sameH hv1H hwH hwa) (by simp) (by simp)

private def lift (S : Finset (Finset V)) : Finset (Finset V) :=
  G.J.filter (fun f =>
    (∃ w ∈ G.L_1, w ∈ f ∧ G.pair1 w ∈ S) ∨
    (∃ e ∈ G.E_LL, (f = e ∨ ∃ w ∈ e, w ∈ f) ∧ G.pair2 e ∈ S))

private lemma lift_sub_J (S : Finset (Finset V)) : G.lift S ⊆ G.J := filter_subset _ _

private lemma lift_nonempty {S : Finset (Finset V)} (hSFJ : S ⊆ G.F_J) (hSne : S.Nonempty) :
    (G.lift S).Nonempty := by
  rcases hSne with ⟨p, hpS⟩
  have hpFJ := hSFJ hpS; rw [F_J, mem_union] at hpFJ
  rcases hpFJ with hp1 | hp2
  · rcases mem_image.mp hp1 with ⟨w, hw, rfl⟩
    rcases G.L1_nb hw with ⟨u, _, _, _, _, heu, _, _⟩
    exact ⟨{u, w}, mem_filter.mpr ⟨mem_filter.mpr ⟨heu, fun hs => (mem_sdiff.mp (G.L1_sub hw)).2 (hs (by simp))⟩,
      Or.inl ⟨w, hw, by simp, hpS⟩⟩⟩
  · rcases mem_image.mp hp2 with ⟨e, he, rfl⟩
    exact ⟨e, mem_filter.mpr ⟨G.E_LL_sub_J he, Or.inr ⟨e, he, Or.inl rfl, hpS⟩⟩⟩

private lemma lift_deg_L {S : Finset (Finset V)} {w : V} (hwL : w ∈ G.L) (hwD : w ∈ supp (G.lift S)) :
    deg (G.lift S) w = 2 := by
  rcases mem_supp_iff.mp hwD with ⟨f0, hf0D, hwf0⟩
  have hf0m := mem_filter.mp hf0D
  have hall_in_D : ∀ f ∈ G.E, w ∈ f → f ∈ G.lift S := by
    intro f hfE hwf
    have hfJ : f ∈ G.J := mem_filter.mpr ⟨hfE, fun hs => (mem_sdiff.mp hwL).2 (hs hwf)⟩
    by_cases hw1 : w ∈ G.L_1
    · have hp1S : G.pair1 w ∈ S := by
        rcases hf0m.2 with ⟨w', hw', hw'f0, hpS⟩ | ⟨e, he, hor, _⟩
        · have hww' : w = w' := by
            by_contra hne
            rcases G.L1_nb hw1 with ⟨u, v, _, huH, hvH, _, _, hall⟩
            rcases hall f0 (G.J_sub hf0m.1) hwf0 with h | h
            · rw [h, mem_insert, mem_singleton] at hw'f0
              rcases hw'f0 with rfl | rfl
              · exact (mem_sdiff.mp (G.L1_sub hw')).2 huH
              · exact hne rfl
            · rw [h, mem_insert, mem_singleton] at hw'f0
              rcases hw'f0 with rfl | rfl
              · exact (mem_sdiff.mp (G.L1_sub hw')).2 hvH
              · exact hne rfl
          subst hww'; exact hpS
        · exfalso
          have ⟨w', hw'e, hw'f0⟩ : ∃ w' ∈ e, w' ∈ f0 := by
            rcases hor with rfl | h
            · exact ⟨w, hwf0, hwf0⟩
            · exact h
          have hww' : w ≠ w' := fun h => (mem_filter.mp hw1).2 (mem_supp_iff.mpr ⟨e, he, h ▸ hw'e⟩)
          rcases G.L1_nb hw1 with ⟨u, v, _, huH, hvH, _, _, hall⟩
          rcases hall f0 (G.J_sub hf0m.1) hwf0 with h | h
          · rw [h, mem_insert, mem_singleton] at hw'f0
            rcases hw'f0 with rfl | rfl
            · exact Finset.disjoint_left.mp (mem_filter.mp he).2 hw'e huH
            · exact hww' rfl
          · rw [h, mem_insert, mem_singleton] at hw'f0
            rcases hw'f0 with rfl | rfl
            · exact Finset.disjoint_left.mp (mem_filter.mp he).2 hw'e hvH
            · exact hww' rfl
      exact mem_filter.mpr ⟨hfJ, Or.inl ⟨w, hw1, hwf, hp1S⟩⟩
    · have hwELL : w ∈ supp G.E_LL := by by_contra h; exact hw1 (mem_filter.mpr ⟨hwL, h⟩)
      rcases mem_supp_iff.mp hwELL with ⟨e, heELL, hwe⟩
      have hp2S : G.pair2 e ∈ S := by
        rcases hf0m.2 with ⟨w', hw', hw'f0, _⟩ | ⟨e', he', hor, hpS⟩
        · exfalso
          have hww' : w ≠ w' := fun h => (mem_filter.mp hw').2 (mem_supp_iff.mpr ⟨e, heELL, h ▸ hwe⟩)
          rcases G.L1_nb hw' with ⟨u, v, _, huH, hvH, _, _, hall⟩
          rcases hall f0 (G.J_sub hf0m.1) hw'f0 with h | h
          · rw [h, mem_insert, mem_singleton] at hwf0
            rcases hwf0 with rfl | rfl
            · exact (mem_sdiff.mp hwL).2 huH
            · exact hww' rfl
          · rw [h, mem_insert, mem_singleton] at hwf0
            rcases hwf0 with rfl | rfl
            · exact (mem_sdiff.mp hwL).2 hvH
            · exact hww' rfl
        · have hee' : e = e' := by
            have ⟨w', hw'e', hw'f0⟩ : ∃ w' ∈ e', w' ∈ f0 := by
              rcases hor with rfl | h
              · exact ⟨w, hwf0, hwf0⟩
              · exact h
            by_cases hww' : w = w'
            · exact G.E_LL_uniq heELL he' hwe (hww' ▸ hw'e')
            · have hf0eq : f0 = {w, w'} := by
                rcases pair_other (G.hEg f0 (G.J_sub hf0m.1)) hwf0 with ⟨z, _, rf0⟩
                rw [rf0, mem_insert, mem_singleton] at hw'f0
                rcases hw'f0 with rfl | rfl
                · exact absurd rfl hww'
                · exact rf0
              have hf0ELL : f0 ∈ G.E_LL := mem_filter.mpr ⟨G.J_sub hf0m.1, by
                rw [hf0eq, Finset.disjoint_left]; intro q hq hqH
                simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact (mem_sdiff.mp hwL).2 hqH
                · exact Finset.disjoint_left.mp (mem_filter.mp he').2 hw'e' hqH⟩
              exact (G.E_LL_uniq hf0ELL heELL hwf0 hwe).symm.trans (G.E_LL_uniq hf0ELL he' hw'f0 hw'e')
          subst hee'; exact hpS
      exact mem_filter.mpr ⟨hfJ, Or.inr ⟨e, heELL, Or.inr ⟨w, hwe, hwf⟩, hp2S⟩⟩
  have heq : (G.lift S).filter (fun f => w ∈ f) = G.E.filter (fun f => w ∈ f) := by
    ext f; simp only [mem_filter]
    exact ⟨fun h => ⟨G.J_sub (G.lift_sub_J S h.1), h.2⟩, fun h => ⟨hall_in_D f h.1 h.2, h.2⟩⟩
  unfold deg; rw [heq]; exact G.L_deg2 hwL

private lemma lift_deg_H {S : Finset (Finset V)} (hSFJ : S ⊆ G.F_J) {x : V} (hxH : x ∈ G.H) :
    deg (G.lift S) x = deg S x := by
  let g : Finset V → Finset V := fun f =>
    if h : ∃ w ∈ G.L_1, w ∈ f then G.pair1 (Classical.choose h)
    else if h2 : ∃ e ∈ G.E_LL, ∃ w ∈ e, w ∈ f then G.pair2 (Classical.choose h2)
    else ∅
  have huniq_w : ∀ w : V, ∀ w' ∈ G.L, w' ∈ ({x, w} : Finset V) → w' = w := fun w w' hw' hm => by
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact absurd hxH (mem_sdiff.mp hw').2
    · rfl
  have hg_eval : ∀ w ∈ G.L, ({x, w} : Finset V) ∈ G.E →
      (w ∈ G.L_1 → g {x, w} = G.pair1 w) ∧
      (∀ e ∈ G.E_LL, w ∈ e → g {x, w} = G.pair2 e) := by
    intro w hwL _
    constructor
    · intro hw1
      have hex : ∃ w' ∈ G.L_1, w' ∈ ({x, w} : Finset V) := ⟨w, hw1, by simp⟩
      have hc := huniq_w w _ (G.L1_sub (Classical.choose_spec hex).1) (Classical.choose_spec hex).2
      dsimp only [g]
      split_ifs
      rw [hc]
    · intro e he hwe
      have hno1 : ¬ ∃ w' ∈ G.L_1, w' ∈ ({x, w} : Finset V) := by
        rintro ⟨w', hw', hm⟩; rw [huniq_w w w' (G.L1_sub hw') hm] at hw'
        exact (mem_filter.mp hw').2 (mem_supp_iff.mpr ⟨e, he, hwe⟩)
      have hex2 : ∃ e' ∈ G.E_LL, ∃ w' ∈ e', w' ∈ ({x, w} : Finset V) := ⟨e, he, w, hwe, by simp⟩
      have hc : Classical.choose hex2 = e := by
        rcases Classical.choose_spec hex2 with ⟨he', w', hw'e', hm⟩
        have hw'L : w' ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨_, (mem_filter.mp he').1, hw'e'⟩,
          fun h => Finset.disjoint_left.mp (mem_filter.mp he').2 hw'e' h⟩
        rw [huniq_w w w' hw'L hm] at hw'e'
        exact G.E_LL_uniq he' he hw'e' hwe
      dsimp only [g]
      split_ifs
      rw [hc]
  have hspec : ∀ f ∈ (G.lift S).filter (fun f => x ∈ f), g f ∈ S.filter (fun p => x ∈ p) := by
    intro f hf; rw [mem_filter] at hf
    have hfJ := G.lift_sub_J S hf.1; have hfE := G.J_sub hfJ
    rcases pair_other (G.hEg f hfE) hf.2 with ⟨w, _, rfl⟩
    have hwL : w ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨{x, w}, hfE, by simp⟩, fun hwH =>
      (mem_filter.mp hfJ).2 (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)⟩
    by_cases hw1 : w ∈ G.L_1
    · rw [(hg_eval w hwL hfE).1 hw1, mem_filter]
      refine ⟨?_, mem_filter.mpr ⟨hxH, hfE⟩⟩
      rcases (mem_filter.mp hf.1).2 with ⟨w', hw', hm, hpS⟩ | ⟨e, he, hor, _⟩
      · rwa [huniq_w w w' (G.L1_sub hw') hm] at hpS
      · exfalso; rcases hor with rfl | ⟨w', hw'e, hm⟩
        · exact Finset.disjoint_left.mp (mem_filter.mp he).2 (by simp : x ∈ ({x, w} : Finset V)) hxH
        · have hw'L : w' ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨e, (mem_filter.mp he).1, hw'e⟩,
            fun h => Finset.disjoint_left.mp (mem_filter.mp he).2 hw'e h⟩
          rw [huniq_w w w' hw'L hm] at hw'e
          exact (mem_filter.mp hw1).2 (mem_supp_iff.mpr ⟨e, he, hw'e⟩)
    · have hwELL : w ∈ supp G.E_LL := by by_contra h; exact hw1 (mem_filter.mpr ⟨hwL, h⟩)
      rcases mem_supp_iff.mp hwELL with ⟨e, he, hwe⟩
      rw [(hg_eval w hwL hfE).2 e he hwe, mem_filter]
      refine ⟨?_, mem_filter.mpr ⟨hxH, w, hwe, hfE⟩⟩
      rcases (mem_filter.mp hf.1).2 with ⟨w', hw', hm, _⟩ | ⟨e', he', hor, hpS⟩
      · rw [huniq_w w w' (G.L1_sub hw') hm] at hw'; exact absurd hw' hw1
      · rcases hor with rfl | ⟨w', hw'e', hm⟩
        · exact absurd hxH (Finset.disjoint_left.mp (mem_filter.mp he').2 (by simp : x ∈ ({x, w} : Finset V)))
        · have hw'L : w' ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨e', (mem_filter.mp he').1, hw'e'⟩,
            fun h => Finset.disjoint_left.mp (mem_filter.mp he').2 hw'e' h⟩
          rw [huniq_w w w' hw'L hm] at hw'e'
          rwa [G.E_LL_uniq he' he hw'e' hwe] at hpS
  have hinj : ∀ f1 ∈ (G.lift S).filter (fun f => x ∈ f), ∀ f2 ∈ (G.lift S).filter (fun f => x ∈ f),
      g f1 = g f2 → f1 = f2 := by
    intro f1 hf1 f2 hf2 heq; rw [mem_filter] at hf1 hf2
    have hf1E := G.J_sub (G.lift_sub_J S hf1.1); have hf2E := G.J_sub (G.lift_sub_J S hf2.1)
    rcases pair_other (G.hEg f1 hf1E) hf1.2 with ⟨w1, _, rfl⟩
    rcases pair_other (G.hEg f2 hf2E) hf2.2 with ⟨w2, _, rfl⟩
    have hw1L : w1 ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨{x, w1}, hf1E, by simp⟩, fun hwH =>
      (mem_filter.mp (G.lift_sub_J S hf1.1)).2 (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)⟩
    have hw2L : w2 ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨{x, w2}, hf2E, by simp⟩, fun hwH =>
      (mem_filter.mp (G.lift_sub_J S hf2.1)).2 (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)⟩
    by_cases h1 : w1 ∈ G.L_1 <;> by_cases h2 : w2 ∈ G.L_1
    · rw [(hg_eval w1 hw1L hf1E).1 h1, (hg_eval w2 hw2L hf2E).1 h2] at heq
      rw [G.pair1_inj h1 h2 heq]
    · exfalso
      have ⟨e2, he2, hw2e2⟩ := mem_supp_iff.mp (by by_contra h; exact h2 (mem_filter.mpr ⟨hw2L, h⟩) : w2 ∈ supp G.E_LL)
      rw [(hg_eval w1 hw1L hf1E).1 h1, (hg_eval w2 hw2L hf2E).2 e2 he2 hw2e2] at heq
      exact Finset.disjoint_left.mp G.F12_disj (mem_image.mpr ⟨w1, h1, rfl⟩) (heq ▸ mem_image.mpr ⟨e2, he2, rfl⟩)
    · exfalso
      have ⟨e1, he1, hw1e1⟩ := mem_supp_iff.mp (by by_contra h; exact h1 (mem_filter.mpr ⟨hw1L, h⟩) : w1 ∈ supp G.E_LL)
      rw [(hg_eval w1 hw1L hf1E).2 e1 he1 hw1e1, (hg_eval w2 hw2L hf2E).1 h2] at heq
      exact Finset.disjoint_left.mp G.F12_disj (mem_image.mpr ⟨w2, h2, rfl⟩) (heq.symm ▸ mem_image.mpr ⟨e1, he1, rfl⟩)
    · have ⟨e1, he1, hw1e1⟩ := mem_supp_iff.mp (by by_contra h; exact h1 (mem_filter.mpr ⟨hw1L, h⟩) : w1 ∈ supp G.E_LL)
      have ⟨e2, he2, hw2e2⟩ := mem_supp_iff.mp (by by_contra h; exact h2 (mem_filter.mpr ⟨hw2L, h⟩) : w2 ∈ supp G.E_LL)
      rw [(hg_eval w1 hw1L hf1E).2 e1 he1 hw1e1, (hg_eval w2 hw2L hf2E).2 e2 he2 hw2e2] at heq
      have he12 := G.pair2_inj he1 he2 heq; subst he12
      rcases G.ELL_nb he1 with ⟨a, b, u, v, _, huv, haL, hbL, _, _, he1eq, _, _, halla, hallb⟩
      subst he1eq; simp only [mem_insert, mem_singleton] at hw1e1 hw2e2
      have hget : ∀ w u' : V, w ∈ G.L → ({x, w} : Finset V) ∈ G.E →
          (∀ f ∈ G.E, w ∈ f → f = {a, b} ∨ f = {u', w}) → x = u' := fun w u' hwL hxw hall => by
        rcases hall {x, w} hxw (by simp) with h | h
        · have : x ∈ ({a, b} : Finset V) := by rw [← h]; simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hxH (mem_sdiff.mp haL).2
          · exact absurd hxH (mem_sdiff.mp hbL).2
        · have : x ∈ ({u', w} : Finset V) := by rw [← h]; simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · rfl
          · exact absurd hxH (mem_sdiff.mp hwL).2
      rcases hw1e1 with rfl | rfl <;> rcases hw2e2 with rfl | rfl
      · rfl
      · exact absurd ((hget w1 u haL hf1E halla).symm.trans (hget w2 v hbL hf2E hallb)) huv
      · exact absurd ((hget w2 u haL hf2E halla).symm.trans (hget w1 v hbL hf1E hallb)) huv
      · rfl
  have hsurj : ∀ p ∈ S.filter (fun p => x ∈ p), ∃ f ∈ (G.lift S).filter (fun f => x ∈ f), g f = p := by
    intro p hp; rw [mem_filter] at hp
    have hpFJ := hSFJ hp.1; rw [F_J, mem_union] at hpFJ
    rcases hpFJ with hp1 | hp2
    · rcases mem_image.mp hp1 with ⟨w, hw, rfl⟩
      have hxwE : ({x, w} : Finset V) ∈ G.E := (mem_filter.mp hp.2).2
      have hxwD : ({x, w} : Finset V) ∈ G.lift S := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hxwE, fun hs => (mem_sdiff.mp (G.L1_sub hw)).2 (hs (by simp))⟩,
         Or.inl ⟨w, hw, by simp, hp.1⟩⟩
      exact ⟨{x, w}, mem_filter.mpr ⟨hxwD, by simp⟩, (hg_eval w (G.L1_sub hw) hxwE).1 hw⟩
    · rcases mem_image.mp hp2 with ⟨e, he, rfl⟩
      rcases (mem_filter.mp hp.2).2 with ⟨w, hwe, hxwE⟩
      have hwL : w ∈ G.L := mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨e, (mem_filter.mp he).1, hwe⟩,
        fun h => Finset.disjoint_left.mp (mem_filter.mp he).2 hwe h⟩
      have hxwD : ({x, w} : Finset V) ∈ G.lift S := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hxwE, fun hs => (mem_sdiff.mp hwL).2 (hs (by simp))⟩,
         Or.inr ⟨e, he, Or.inr ⟨w, hwe, by simp⟩, hp.1⟩⟩
      exact ⟨{x, w}, mem_filter.mpr ⟨hxwD, by simp⟩, (hg_eval w hwL hxwE).2 e he hwe⟩
  unfold deg; exact Finset.card_bij (fun f _ => g f) hspec hinj (fun p hp => by rcases hsurj p hp with ⟨f, hf, hgf⟩; exact ⟨f, hf, hgf⟩)

private lemma FJ_f : isForest G.F_J := fun S hSFJ hSne => by
  rcases G.J_f (G.lift S) (G.lift_sub_J S) (G.lift_nonempty hSFJ hSne) with ⟨x, hxD, hdx⟩
  have hxH : x ∈ G.H := by
    by_contra hxH
    have := G.lift_deg_L (mem_sdiff.mpr ⟨supp_mono ((G.lift_sub_J S).trans G.J_sub) hxD, hxH⟩) hxD
    omega
  rw [G.lift_deg_H hSFJ hxH] at hdx
  exact ⟨x, deg_pos_iff.mp (by omega), hdx⟩

private lemma F1_f : isForest G.F_1 := forest_subset G.FJ_f subset_union_left

private lemma deg_FJ {x : V} (hxH : x ∈ G.H) : deg G.F_J x = deg G.J x := by
  have hD_eq_J : G.lift G.F_J = G.J := by
    ext f; unfold lift; simp only [mem_filter, and_iff_left_iff_imp]; intro hfJ
    have hexw : ∃ w ∈ G.L, w ∈ f := by
      by_contra h; push Not at h
      exact (mem_filter.mp hfJ).2 (fun z hz => by
        by_contra hzH; exact h z (mem_sdiff.mpr ⟨mem_supp_iff.mpr ⟨f, G.J_sub hfJ, hz⟩, hzH⟩) hz)
    rcases hexw with ⟨w, hwL, hwf⟩
    by_cases hw1 : w ∈ G.L_1
    · exact Or.inl ⟨w, hw1, hwf, mem_union_left _ (mem_image.mpr ⟨w, hw1, rfl⟩)⟩
    · rcases mem_supp_iff.mp (by by_contra h; exact hw1 (mem_filter.mpr ⟨hwL, h⟩) : w ∈ supp G.E_LL) with ⟨e, he, hwe⟩
      exact Or.inr ⟨e, he, Or.inr ⟨w, hwe, hwf⟩, mem_union_right _ (mem_image.mpr ⟨e, he, rfl⟩)⟩
  have h1 := G.lift_deg_H Subset.rfl hxH
  rw [hD_eq_J] at h1; exact h1.symm

private lemma deg_HH_FJ {x : V} (hxH : x ∈ G.H) : 3 ≤ deg G.E_HH x + deg G.F_J x := by
  rw [G.deg_FJ hxH, G.deg_split x]; exact (mem_filter.mp hxH).2

private lemma F1_card : G.F_1.card = G.L_1.card :=
  Finset.card_image_of_injOn (fun _ hw1 _ hw2 h => G.pair1_inj hw1 hw2 h)

private lemma F2_card : G.F_2.card = G.E_LL.card :=
  Finset.card_image_of_injOn (fun _ he1 _ he2 h => G.pair2_inj he1 he2 h)

private lemma FJ_card_sum : G.F_J.card = G.F_1.card + G.F_2.card :=
  Finset.card_union_of_disjoint G.F12_disj

private lemma FJ_card_le : G.F_J.card + 1 ≤ G.H.card := by
  by_cases hne : G.F_J.Nonempty
  · exact (forest_card_lt_supp G.F_J.card G.F_J rfl G.FJ_g G.FJ_f hne).trans (Finset.card_le_card G.FJ_supp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; have := G.H_ge3; omega

private lemma build_M1 (f : Finset V → V)
    (hfmem : ∀ p ∈ G.F_1, f p ∈ p) (hfinj : ∀ p1 ∈ G.F_1, ∀ p2 ∈ G.F_1, p1 ≠ p2 → f p1 ≠ f p2) :
    ∃ M1 : Finset (Finset V),
      M1 ⊆ G.E ∧ M1.card = G.F_1.card ∧ isMatching M1 ∧
      (∀ w ∈ G.L_1, ({f (G.pair1 w), w} : Finset V) ∈ M1) ∧
      (∀ e ∈ M1, ∀ f' ∈ G.E_LL, Disjoint e f') ∧
      (∀ x ∈ G.H, x ∈ supp M1 ↔ ∃ p ∈ G.F_1, f p = x) := by
  set M1 : Finset (Finset V) := G.L_1.image (fun w => ({f (G.pair1 w), w} : Finset V))
  have hM1_sub : M1 ⊆ G.E := fun e he => by
    rcases mem_image.mp he with ⟨w, hw, rfl⟩
    exact (mem_filter.mp (hfmem _ (mem_image.mpr ⟨w, hw, rfl⟩))).2
  have hM1_inj : Set.InjOn (fun w => ({f (G.pair1 w), w} : Finset V)) (G.L_1 : Set V) := by
    intro w1 hw1 w2 hw2 heq
    dsimp only at heq
    have hf2H : f (G.pair1 w2) ∈ G.H := (mem_filter.mp (hfmem _ (mem_image.mpr ⟨w2, hw2, rfl⟩))).1
    have : w1 ∈ ({f (G.pair1 w2), w2} : Finset V) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd hf2H (mem_sdiff.mp (G.L1_sub hw1)).2
    · rfl
  have hM1_match : isMatching M1 := fun e1 he1 e2 he2 hne => by
    rcases mem_image.mp he1 with ⟨w1, hw1, rfl⟩
    rcases mem_image.mp he2 with ⟨w2, hw2, rfl⟩
    have hw12 : w1 ≠ w2 := fun h => hne (by rw [h])
    have hf12 := hfinj _ (mem_image.mpr ⟨w1, hw1, rfl⟩) _ (mem_image.mpr ⟨w2, hw2, rfl⟩)
      (fun h => hw12 (G.pair1_inj hw1 hw2 h))
    have hf1H := (mem_filter.mp (hfmem _ (mem_image.mpr ⟨w1, hw1, rfl⟩))).1
    have hf2H := (mem_filter.mp (hfmem _ (mem_image.mpr ⟨w2, hw2, rfl⟩))).1
    have hw1H := (mem_sdiff.mp (G.L1_sub hw1)).2
    have hw2H := (mem_sdiff.mp (G.L1_sub hw2)).2
    exact disjoint_pair_pair hf12 (fun h => hw2H (by rw [← h]; exact hf1H))
      (fun h => hw1H (by rw [h]; exact hf2H)) hw12
  have hM1_ELL : ∀ e ∈ M1, ∀ f' ∈ G.E_LL, Disjoint e f' := fun e he f' hf' => by
    rcases mem_image.mp he with ⟨w, hw, rfl⟩
    have hfH := (mem_filter.mp (hfmem _ (mem_image.mpr ⟨w, hw, rfl⟩))).1
    rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1
    rcases hz1 with rfl | rfl
    · exact Finset.disjoint_left.mp (mem_filter.mp hf').2 hz2 hfH
    · exact (mem_filter.mp hw).2 (mem_supp_iff.mpr ⟨f', hf', hz2⟩)
  have hM1_suppH : ∀ x ∈ G.H, x ∈ supp M1 ↔ ∃ p ∈ G.F_1, f p = x := fun x hxH => by
    constructor
    · intro hx; rcases mem_supp_iff.mp hx with ⟨e, he, hxe⟩
      rcases mem_image.mp he with ⟨w, hw, rfl⟩; simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact ⟨G.pair1 w, mem_image.mpr ⟨w, hw, rfl⟩, rfl⟩
      · exact absurd hxH (mem_sdiff.mp (G.L1_sub hw)).2
    · rintro ⟨p, hp, rfl⟩; rcases mem_image.mp hp with ⟨w, hw, rfl⟩
      exact mem_supp_iff.mpr ⟨{f (G.pair1 w), w}, mem_image.mpr ⟨w, hw, rfl⟩, by simp⟩
  exact ⟨M1, hM1_sub, by rw [Finset.card_image_of_injOn hM1_inj, G.F1_card], hM1_match,
    fun w hw => mem_image.mpr ⟨w, hw, rfl⟩, hM1_ELL, hM1_suppH⟩

private lemma cover_H {M : Finset (Finset V)} (hELLM : G.E_LL ⊆ M) :
    ∀ e ∈ G.E \ M, (e ∩ G.H).Nonempty := by
  intro e he; rw [mem_sdiff] at he
  have hnotD : ¬ Disjoint e G.H := fun hd => he.2 (hELLM (mem_filter.mpr ⟨he.1, hd⟩))
  rcases Finset.not_disjoint_iff.mp hnotD with ⟨x, hxe, hxH⟩
  exact ⟨x, mem_inter.mpr ⟨hxe, hxH⟩⟩

private lemma cover_H_erase {M : Finset (Finset V)} {u : V}
    (hELLM : G.E_LL ⊆ M) (huM : ∀ e ∈ G.J, u ∈ e → e ∈ M) :
    ∀ e ∈ G.E \ M, (e ∩ G.H.erase u).Nonempty := by
  intro e he; rw [mem_sdiff] at he
  by_cases heH : e ⊆ G.H
  · rcases Finset.card_eq_two.mp (G.hEg e he.1) with ⟨a, b, hab, rfl⟩
    by_cases hau : a = u
    · exact ⟨b, mem_inter.mpr ⟨by simp, mem_erase.mpr ⟨fun hbu => hab (hau.trans hbu.symm), heH (by simp)⟩⟩⟩
    · exact ⟨a, mem_inter.mpr ⟨by simp, mem_erase.mpr ⟨hau, heH (by simp)⟩⟩⟩
  · have heJ : e ∈ G.J := mem_filter.mpr ⟨he.1, heH⟩
    have hnotD : ¬ Disjoint e G.H := fun hd => he.2 (hELLM (mem_filter.mpr ⟨he.1, hd⟩))
    rcases Finset.not_disjoint_iff.mp hnotD with ⟨x, hxe, hxH⟩
    exact ⟨x, mem_inter.mpr ⟨hxe, mem_erase.mpr ⟨fun h => he.2 (huM e heJ (h ▸ hxe)), hxH⟩⟩⟩

private lemma J_leaf_eq {u w : V} (huH : u ∈ G.H) (hdu : deg G.F_J u = 1)
    (hw : w ∈ G.L_1) (huwE : ({u, w} : Finset V) ∈ G.E) :
    ∀ e ∈ G.J, u ∈ e → e = {u, w} := by
  intro e heJ hue
  have hdegJu : deg G.J u = 1 := by rw [← G.deg_FJ huH]; exact hdu
  rcases deg_eq_one_exists_unique hdegJu with ⟨e0, _, _, hunique⟩
  have huwJ : ({u, w} : Finset V) ∈ G.J :=
    mem_filter.mpr ⟨huwE, fun hs => (mem_sdiff.mp (G.L1_sub hw)).2 (hs (by simp))⟩
  exact (hunique e heJ hue).trans (hunique {u, w} huwJ (by simp)).symm

private lemma isol_adj (hH4 : G.H.card = 4) {d : V} (hdH : d ∈ G.H) (hd0 : deg G.F_J d = 0) :
    ∀ x ∈ G.H, x ≠ d → ({d, x} : Finset V) ∈ G.E_HH := fun x hxH hxd =>
  deg_eq_card_erase_mem G.E_HH_g G.E_HH_supp
    (by rw [card_erase_of_mem hdH, hH4]; have := G.deg_HH_FJ hdH; omega) x hxH hxd

private lemma split4 (hH4 : G.H.card = 4) {a b : V} (haH : a ∈ G.H) (hbH : b ∈ G.H) (hab : a ≠ b) :
    ∃ c d : V, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ∈ G.H ∧ d ∈ G.H ∧ G.H = {a, b, c, d} := by
  have hcd_card : ((G.H.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbH⟩), card_erase_of_mem haH, hH4]
  rcases Finset.card_eq_two.mp hcd_card with ⟨c, d, hcd, hcd_eq⟩
  have hc' : c ∈ (G.H.erase a).erase b := by rw [hcd_eq]; simp
  have hd' : d ∈ (G.H.erase a).erase b := by rw [hcd_eq]; simp
  refine ⟨c, d, hcd, (mem_erase.mp (mem_erase.mp hc').2).1, (mem_erase.mp hc').1,
    (mem_erase.mp (mem_erase.mp hd').2).1, (mem_erase.mp hd').1,
    (mem_erase.mp (mem_erase.mp hc').2).2, (mem_erase.mp (mem_erase.mp hd').2).2, ?_⟩
  ext x; constructor
  · intro hx; by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxb : x = b
      · subst hxb; simp
      · have : x ∈ (G.H.erase a).erase b := mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hcd_eq] at this; simp only [mem_insert, mem_singleton] at this ⊢; tauto
  · intro hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact haH
    · exact hbH
    · exact (mem_erase.mp (mem_erase.mp hc').2).2
    · exact (mem_erase.mp (mem_erase.mp hd').2).2

private lemma cover_pair_H {a b c d : V} {M : Finset (Finset V)}
    (hHeq : G.H = {a, b, c, d}) (hcdM : ({c, d} : Finset V) ∈ M) (hELLM : G.E_LL ⊆ M)
    (hc0 : deg G.F_J c = 0) (hd0 : deg G.F_J d = 0) :
    ∀ e ∈ G.E \ M, (e ∩ ({a, b} : Finset V)).Nonempty := by
  intro e he; rw [mem_sdiff] at he
  by_cases heH : e ⊆ G.H
  · rcases Finset.card_eq_two.mp (G.hEg e he.1) with ⟨x, y, hxy, rfl⟩
    have hxH : x ∈ ({a, b, c, d} : Finset V) := hHeq ▸ heH (by simp)
    have hyH : y ∈ ({a, b, c, d} : Finset V) := hHeq ▸ heH (by simp)
    simp only [mem_insert, mem_singleton] at hxH hyH
    rcases hxH with hx | hx | hx | hx
    · exact ⟨x, mem_inter.mpr ⟨by simp, by rw [hx]; simp⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨by simp, by rw [hx]; simp⟩⟩
    · rcases hyH with hy | hy | hy | hy
      · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
      · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
      · exact absurd (hx.trans hy.symm) hxy
      · exact absurd (by rw [hx, hy]; exact hcdM) he.2
    · rcases hyH with hy | hy | hy | hy
      · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
      · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
      · exact absurd (by rw [hx, hy, Finset.pair_comm]; exact hcdM) he.2
      · exact absurd (hx.trans hy.symm) hxy
  · have heJ : e ∈ G.J := mem_filter.mpr ⟨he.1, heH⟩
    have hnotD : ¬ Disjoint e G.H := fun hd => he.2 (hELLM (mem_filter.mpr ⟨he.1, hd⟩))
    rcases Finset.not_disjoint_iff.mp hnotD with ⟨x, hxe, hxH⟩
    have hxH' : x ∈ ({a, b, c, d} : Finset V) := hHeq ▸ hxH
    simp only [mem_insert, mem_singleton] at hxH'
    rcases hxH' with hx | hx | hx | hx
    · exact ⟨x, mem_inter.mpr ⟨hxe, by rw [hx]; simp⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨hxe, by rw [hx]; simp⟩⟩
    · exfalso; have hpos : 0 < deg G.J x := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heJ, hxe⟩⟩
      have hcJ : deg G.J x = 0 := by rw [← G.deg_FJ hxH, hx]; exact hc0
      omega
    · exfalso; have hpos : 0 < deg G.J x := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heJ, hxe⟩⟩
      have hdJ : deg G.J x = 0 := by rw [← G.deg_FJ hxH, hx]; exact hd0
      omega

private lemma solve_tree (htree : G.F_J.card + 1 = G.H.card) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ G.E ∧ C ⊆ supp G.E ∧ C.card ≤ M.card ∧
      isMatching M ∧ (∀ e ∈ G.E \ M, (e ∩ C).Nonempty) := by
  have hH3 := G.H_ge3
  have hFJsum := G.FJ_card_sum; have hF2c := G.F2_card
  have hFJne : G.F_J.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hL1leaf : ∃ u ∈ supp G.F_J, deg G.F_J u = 1 ∧ ∃ p ∈ G.F_1, u ∈ p
  · rcases hL1leaf with ⟨u, huS, hdu, p, hp1, hup⟩
    have huH := G.FJ_supp huS
    rcases pair_other (G.F1_g p hp1) hup with ⟨v, _, rfl⟩
    rcases forest_orient G.F_1.card G.F_1 rfl G.F1_g G.F1_f v with ⟨f, hfmem, hfinj, hfv⟩
    have hfu : f {u, v} = u := by
      have hm := hfmem {u, v} hp1; simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact h
      · exact absurd h (hfv {u, v} hp1)
    rcases G.build_M1 f hfmem hfinj with ⟨M1, hM1E, hM1card, hM1m, hM1in, hM1ELL, _⟩
    have hdisjM := disjoint_of_forall_disjoint (fun a ha => G.E_LL_ne ha) (fun a ha b hb => (hM1ELL b hb a ha).symm)
    set M := G.E_LL ∪ M1
    refine ⟨M, G.H.erase u, Finset.card_pos.mp (by rw [card_union_of_disjoint hdisjM, hM1card, ← hF2c]; omega),
      union_subset (G.E_LL_sub_J.trans G.J_sub) hM1E, (erase_subset _ _).trans G.H_sub,
      by rw [card_erase_of_mem huH, card_union_of_disjoint hdisjM, hM1card, ← hF2c]; omega,
      isMatching_union G.E_LL_match hM1m (fun a ha b hb => (hM1ELL b hb a ha).symm),
      G.cover_H_erase subset_union_left (fun e heJ hue => ?_)⟩
    rcases mem_image.mp hp1 with ⟨w, hw, hpw⟩
    have huwE : ({u, w} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw]; simp : u ∈ G.pair1 w)).2
    rw [G.J_leaf_eq huH hdu hw huwE e heJ hue, show ({u, w} : Finset V) = {f (G.pair1 w), w} by rw [hpw, hfu]]
    exact mem_union_right _ (hM1in w hw)
  · rcases G.FJ_f G.F_J Subset.rfl hFJne with ⟨u, huS, hdu⟩
    have huH := G.FJ_supp huS
    have huNotF1 : u ∉ supp G.F_1 := fun hu1 => by
      rcases mem_supp_iff.mp hu1 with ⟨p, hp1, hup⟩; exact hL1leaf ⟨u, huS, hdu, p, hp1, hup⟩
    have hdegHHu : 1 ≤ deg G.E_HH u := by have := G.deg_HH_FJ huH; omega
    rcases exists_neighbor G.E_HH_g G.E_HH_supp hdegHHu with ⟨z, hzH, _, huzHH⟩
    rcases forest_orient G.F_1.card G.F_1 rfl G.F1_g G.F1_f z with ⟨f, hfmem, hfinj, hfz⟩
    rcases G.build_M1 f hfmem hfinj with ⟨M1, hM1E, hM1card, hM1m, _, hM1ELL, hM1suppH⟩
    have hdisjM := disjoint_of_forall_disjoint (fun a ha => G.E_LL_ne ha) (fun a ha b hb => (hM1ELL b hb a ha).symm)
    have huz_disj : ∀ e ∈ G.E_LL ∪ M1, Disjoint ({u, z} : Finset V) e := fun e he => by
      rw [mem_union] at he; rw [Finset.disjoint_left]; intro q hq hqe
      simp only [mem_insert, mem_singleton] at hq
      rcases he with he | he
      · rcases hq with hq | hq
        · exact Finset.disjoint_left.mp (mem_filter.mp he).2 hqe (by rw [hq]; exact huH)
        · exact Finset.disjoint_left.mp (mem_filter.mp he).2 hqe (by rw [hq]; exact hzH)
      · rcases hq with hq | hq
        · rw [hq] at hqe
          rcases (hM1suppH u huH).mp (mem_supp_iff.mpr ⟨e, he, hqe⟩) with ⟨p, hp1, hfp⟩
          exact huNotF1 (mem_supp_iff.mpr ⟨p, hp1, hfp ▸ hfmem p hp1⟩)
        · rw [hq] at hqe
          rcases (hM1suppH z hzH).mp (mem_supp_iff.mpr ⟨e, he, hqe⟩) with ⟨p, hp1, hfp⟩
          exact hfz p hp1 hfp
    have huz_not : ({u, z} : Finset V) ∉ G.E_LL ∪ M1 := fun hm =>
      Finset.disjoint_left.mp (huz_disj _ hm) (by simp : u ∈ ({u, z} : Finset V)) (by simp)
    set M := insert ({u, z} : Finset V) (G.E_LL ∪ M1)
    exact ⟨M, G.H, ⟨{u, z}, by simp [M]⟩,
      insert_subset (G.E_HH_sub huzHH) (union_subset (G.E_LL_sub_J.trans G.J_sub) hM1E), G.H_sub,
      by rw [card_insert_of_notMem huz_not, card_union_of_disjoint hdisjM, hM1card, ← hF2c]; omega,
      isMatching_insert (isMatching_union G.E_LL_match hM1m (fun a ha b hb => (hM1ELL b hb a ha).symm)) huz_disj,
      G.cover_H (subset_union_left.trans (subset_insert _ _))⟩

private lemma solve_B12 (hH4 : G.H.card = 4) (hFJ : G.F_J.card = 0 ∨ G.F_J.card = 1) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ G.E ∧ C ⊆ supp G.E ∧ C.card ≤ M.card ∧
      isMatching M ∧ (∀ e ∈ G.E \ M, (e ∩ C).Nonempty) := by
  have hFJsum := G.FJ_card_sum; have hF2c := G.F2_card
  rcases hFJ with hFJ0 | hFJ1
  · have hFJemp : G.F_J = ∅ := Finset.card_eq_zero.mp hFJ0
    have hELLemp : G.E_LL = ∅ := Finset.card_eq_zero.mp (by omega)
    rcases Finset.card_pos.mp (by omega : 0 < G.H.card) with ⟨a, haH⟩
    rcases Finset.card_pos.mp (by rw [card_erase_of_mem haH, hH4]; omega : 0 < (G.H.erase a).card) with ⟨b, hb'⟩
    have hbH := (mem_erase.mp hb').2; have hba := (mem_erase.mp hb').1
    rcases G.split4 hH4 haH hbH hba.symm with ⟨c, d, hcd, hca, hcb, hda, hdb, hcH, hdH, hHeq⟩
    have habE := G.E_HH_sub (G.isol_adj hH4 haH (by simp [deg, hFJemp]) b hbH hba)
    have hcdE := G.E_HH_sub (G.isol_adj hH4 hcH (by simp [deg, hFJemp]) d hdH hcd.symm)
    have hdisj := disjoint_pair_pair hca.symm hda.symm hcb.symm hdb.symm
    set M : Finset (Finset V) := {{a, b}, {c, d}}
    exact ⟨M, {a, b}, ⟨{a, b}, by simp [M]⟩,
      fun e he => by simp only [M, mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption,
      fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact G.H_sub (by assumption),
      by rw [Finset.card_pair hba.symm, Finset.card_pair (ne_of_disjoint_nonempty hdisj ⟨a, by simp⟩)],
      isMatching_pair hdisj,
      G.cover_pair_H hHeq (by simp [M]) (by rw [hELLemp]; exact empty_subset _)
        (by simp [deg, hFJemp]) (by simp [deg, hFJemp])⟩
  · rcases Finset.card_eq_one.mp hFJ1 with ⟨p, hpEq⟩
    have hpFJ : p ∈ G.F_J := by rw [hpEq]; simp
    rcases Finset.card_eq_two.mp (G.FJ_g p hpFJ) with ⟨a, b, hab, rfl⟩
    have haH : a ∈ G.H := G.FJ_supp (mem_supp_iff.mpr ⟨{a, b}, hpFJ, by simp⟩)
    have hbH : b ∈ G.H := G.FJ_supp (mem_supp_iff.mpr ⟨{a, b}, hpFJ, by simp⟩)
    rcases G.split4 hH4 haH hbH hab with ⟨c, d, hcd, hca, hcb, hda, hdb, hcH, hdH, hHeq⟩
    have hc0 : deg G.F_J c = 0 := deg_eq_zero_iff.mpr (fun hm => by
      rcases mem_supp_iff.mp hm with ⟨q, hq, hcq⟩; rw [hpEq, mem_singleton] at hq; subst hq
      simp only [mem_insert, mem_singleton] at hcq; rcases hcq with rfl | rfl <;> tauto)
    have hd0 : deg G.F_J d = 0 := deg_eq_zero_iff.mpr (fun hm => by
      rcases mem_supp_iff.mp hm with ⟨q, hq, hdq⟩; rw [hpEq, mem_singleton] at hq; subst hq
      simp only [mem_insert, mem_singleton] at hdq; rcases hdq with rfl | rfl <;> tauto)
    have hcdE := G.E_HH_sub (G.isol_adj hH4 hcH hc0 d hdH hcd.symm)
    rw [F_J, mem_union] at hpFJ
    rcases hpFJ with hp1 | hp2
    · rcases mem_image.mp hp1 with ⟨w, hw, hpw⟩
      have hawE : ({a, w} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw]; simp : a ∈ G.pair1 w)).2
      have hwH := (mem_sdiff.mp (G.L1_sub hw)).2
      have hELLemp : G.E_LL = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_pos.mpr ⟨{a, b}, hp1⟩; omega)
      have hdisj : Disjoint ({c, d} : Finset V) {a, w} :=
        disjoint_pair_pair hca (fun h => hwH (by rw [← h]; exact hcH))
          hda (fun h => hwH (by rw [← h]; exact hdH))
      set M : Finset (Finset V) := {{c, d}, {a, w}}
      exact ⟨M, {a, b}, ⟨{c, d}, by simp [M]⟩,
        fun e he => by simp only [M, mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption,
        fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact G.H_sub (by assumption),
        by rw [Finset.card_pair hab, Finset.card_pair (ne_of_disjoint_nonempty hdisj ⟨c, by simp⟩)],
        isMatching_pair hdisj,
        G.cover_pair_H hHeq (by simp [M]) (by rw [hELLemp]; exact empty_subset _) hc0 hd0⟩
    · rcases mem_image.mp hp2 with ⟨e0, he0, _⟩
      have hELL_eq : G.E_LL = {e0} := by
        rcases Finset.card_eq_one.mp (by have := Finset.card_pos.mpr ⟨{a, b}, hp2⟩; omega : G.E_LL.card = 1) with ⟨e', he'⟩
        have : e0 = e' := by rw [he', mem_singleton] at he0; exact he0
        subst this; exact he'
      have hdisj : Disjoint ({c, d} : Finset V) e0 := by
        rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact Finset.disjoint_left.mp (mem_filter.mp he0).2 hz2 hcH
        · exact Finset.disjoint_left.mp (mem_filter.mp he0).2 hz2 hdH
      set M : Finset (Finset V) := {{c, d}, e0}
      exact ⟨M, {a, b}, ⟨{c, d}, by simp [M]⟩,
        fun e he => by simp only [M, mem_insert, mem_singleton] at he
                       rcases he with rfl | rfl
                       · exact hcdE
                       · exact (mem_filter.mp he0).1,
        fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact G.H_sub (by assumption),
        by rw [Finset.card_pair hab, Finset.card_pair (ne_of_disjoint_nonempty hdisj ⟨c, by simp⟩)],
        isMatching_pair hdisj,
        G.cover_pair_H hHeq (by simp [M]) (by rw [hELL_eq]; simp [M]) hc0 hd0⟩

private lemma solve_B3_isol (hH4 : G.H.card = 4) (hFJ2 : G.F_J.card = 2)
    {d : V} (hdH : d ∈ G.H) (hdNot : d ∉ supp G.F_J) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ G.E ∧ C ⊆ supp G.E ∧ C.card ≤ M.card ∧
      isMatching M ∧ (∀ e ∈ G.E \ M, (e ∩ C).Nonempty) := by
  have hFJsum := G.FJ_card_sum; have hF2c := G.F2_card
  have hd0 : deg G.F_J d = 0 := deg_eq_zero_iff.mpr hdNot
  by_cases hF1ne : G.F_1.Nonempty
  · rcases hF1ne with ⟨p, hp1⟩
    rcases Finset.card_eq_two.mp (G.F1_g p hp1) with ⟨x1, x2, h12, rfl⟩
    have hpFJ : ({x1, x2} : Finset V) ∈ G.F_J := mem_union_left _ hp1
    rcases Finset.card_eq_two.mp hFJ2 with ⟨q1, q2, hq12, hqeq⟩
    have hother : ∃ q ∈ G.F_J, q ≠ {x1, x2} ∧ G.F_J = {{x1, x2}, q} := by
      have hm : ({x1, x2} : Finset V) = q1 ∨ ({x1, x2} : Finset V) = q2 := by
        rw [hqeq, mem_insert, mem_singleton] at hpFJ; exact hpFJ
      rcases hm with h | h
      · exact ⟨q2, by rw [hqeq]; simp, fun he => hq12 (h.symm.trans he.symm), by rw [hqeq, h]⟩
      · exact ⟨q1, by rw [hqeq]; simp, fun he => hq12 (he.trans h), by rw [hqeq, h, Finset.pair_comm]⟩
    rcases hother with ⟨q, hqFJ, hqp, hFJeq⟩
    have hex_leaf : ∃ a b : V, ({a, b} : Finset V) = {x1, x2} ∧ deg G.F_J a = 1 := by
      by_cases h1q : x1 ∈ q
      · have h2q : x2 ∉ q := fun h2q => hqp
          (Finset.eq_of_subset_of_card_le (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            (by rw [G.FJ_g q hqFJ, Finset.card_pair h12])).symm
        refine ⟨x2, x1, Finset.pair_comm x2 x1, ?_⟩
        have hfilt : G.F_J.filter (fun e => x2 ∈ e) = {{x1, x2}} := by
          ext e; simp only [hFJeq, mem_filter, mem_insert, mem_singleton]
          exact ⟨fun h => by rcases h.1 with rfl | rfl; rfl; exact absurd h.2 h2q, fun h => ⟨Or.inl h, h ▸ by simp⟩⟩
        unfold deg; rw [hfilt, card_singleton]
      · refine ⟨x1, x2, rfl, ?_⟩
        have hfilt : G.F_J.filter (fun e => x1 ∈ e) = {{x1, x2}} := by
          ext e; simp only [hFJeq, mem_filter, mem_insert, mem_singleton]
          exact ⟨fun h => by rcases h.1 with rfl | rfl; rfl; exact absurd h.2 h1q, fun h => ⟨Or.inl h, h ▸ by simp⟩⟩
        unfold deg; rw [hfilt, card_singleton]
    rcases hex_leaf with ⟨a, b, habEq, hda1⟩
    have hab1 : ({a, b} : Finset V) ∈ G.F_1 := habEq.symm ▸ hp1
    have haH : a ∈ G.H := G.FJ_supp (mem_supp_iff.mpr ⟨{a, b}, mem_union_left _ hab1, by simp⟩)
    have hbH : b ∈ G.H := G.FJ_supp (mem_supp_iff.mpr ⟨{a, b}, mem_union_left _ hab1, by simp⟩)
    have hbd : b ≠ d := fun h => hdNot (by rw [← h]; exact mem_supp_iff.mpr ⟨{a, b}, mem_union_left _ hab1, by simp⟩)
    have hdbE := G.E_HH_sub (G.isol_adj hH4 hdH hd0 b hbH hbd)
    rcases forest_orient G.F_1.card G.F_1 rfl G.F1_g G.F1_f b with ⟨f, hfmem, hfinj, hfb⟩
    have hfa : f {a, b} = a := by
      have hm := hfmem {a, b} hab1; simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h
      · exact h
      · exact absurd h (hfb {a, b} hab1)
    rcases G.build_M1 f hfmem hfinj with ⟨M1, hM1E, hM1card, hM1m, hM1in, hM1ELL, hM1suppH⟩
    have hdisjM := disjoint_of_forall_disjoint (fun a ha => G.E_LL_ne ha) (fun a ha b hb => (hM1ELL b hb a ha).symm)
    have hdb_disj : ∀ e ∈ G.E_LL ∪ M1, Disjoint ({d, b} : Finset V) e := fun e he => by
      rw [mem_union] at he; rw [Finset.disjoint_left]; intro z hz hze
      simp only [mem_insert, mem_singleton] at hz
      rcases he with he | he
      · rcases hz with hz | hz
        · exact Finset.disjoint_left.mp (mem_filter.mp he).2 hze (by rw [hz]; exact hdH)
        · exact Finset.disjoint_left.mp (mem_filter.mp he).2 hze (by rw [hz]; exact hbH)
      · rcases hz with hz | hz
        · rw [hz] at hze
          rcases (hM1suppH d hdH).mp (mem_supp_iff.mpr ⟨e, he, hze⟩) with ⟨r, hr1, hfr⟩
          exact hdNot (mem_supp_iff.mpr ⟨r, mem_union_left _ hr1, hfr ▸ hfmem r hr1⟩)
        · rw [hz] at hze
          rcases (hM1suppH b hbH).mp (mem_supp_iff.mpr ⟨e, he, hze⟩) with ⟨r, hr1, hfr⟩
          exact hfb r hr1 hfr
    have hdb_not : ({d, b} : Finset V) ∉ G.E_LL ∪ M1 := fun hm =>
      Finset.disjoint_left.mp (hdb_disj _ hm) (by simp : d ∈ ({d, b} : Finset V)) (by simp)
    set M := insert ({d, b} : Finset V) (G.E_LL ∪ M1)
    refine ⟨M, G.H.erase a, ⟨{d, b}, by simp [M]⟩,
      insert_subset hdbE (union_subset (G.E_LL_sub_J.trans G.J_sub) hM1E), (erase_subset _ _).trans G.H_sub,
      by rw [card_erase_of_mem haH, hH4, card_insert_of_notMem hdb_not,
             card_union_of_disjoint hdisjM, hM1card, ← hF2c]; omega,
      isMatching_insert (isMatching_union G.E_LL_match hM1m (fun a ha b hb => (hM1ELL b hb a ha).symm)) hdb_disj,
      G.cover_H_erase (subset_union_left.trans (subset_insert _ _)) (fun e heJ hae => ?_)⟩
    rcases mem_image.mp hab1 with ⟨w, hw, hpw⟩
    have hawE : ({a, w} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw]; simp : a ∈ G.pair1 w)).2
    rw [G.J_leaf_eq haH hda1 hw hawE e heJ hae, show ({a, w} : Finset V) = {f (G.pair1 w), w} by rw [hpw, hfa]]
    exact mem_insert_of_mem (mem_union_right _ (hM1in w hw))
  · rw [Finset.not_nonempty_iff_eq_empty] at hF1ne
    have hF10 : G.F_1.card = 0 := by rw [hF1ne, card_empty]
    have hELL2 : G.E_LL.card = 2 := by omega
    rcases G.FJ_f G.F_J Subset.rfl (Finset.card_pos.mp (by omega)) with ⟨a, haS, hda1⟩
    have haH := G.FJ_supp haS
    have had : a ≠ d := fun h => hdNot (h ▸ haS)
    have hdegHHa : 2 ≤ deg G.E_HH a := by have := G.deg_HH_FJ haH; omega
    rcases exists_neighbor_ne G.E_HH_g G.E_HH_supp hdegHHa (y := d) with ⟨x, hxH, hxa, hxd, haxHH⟩
    have hrem : (((G.H.erase d).erase a).erase x).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxa, mem_erase.mpr ⟨hxd, hxH⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨had, haH⟩), card_erase_of_mem hdH, hH4]
    rcases Finset.card_eq_one.mp hrem with ⟨y, hyEq⟩
    have hy' : y ∈ ((G.H.erase d).erase a).erase x := by rw [hyEq]; simp
    have hyx := (mem_erase.mp hy').1
    have hya := (mem_erase.mp (mem_erase.mp hy').2).1
    have hyd := (mem_erase.mp (mem_erase.mp (mem_erase.mp hy').2).2).1
    have hyH := (mem_erase.mp (mem_erase.mp (mem_erase.mp hy').2).2).2
    have hdyHH := G.isol_adj hH4 hdH hd0 y hyH hyd
    have hdisj_ax_dy := disjoint_pair_pair had hya.symm hxd hyx.symm
    have hHH_ELL : ∀ e ∈ ({({a, x} : Finset V), {d, y}} : Finset (Finset V)), ∀ f ∈ G.E_LL, Disjoint e f := by
      intro e he f hf; simp only [mem_insert, mem_singleton] at he
      rw [Finset.disjoint_left]; intro z hz hzf
      rcases he with rfl | rfl <;> (simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl)
      · exact Finset.disjoint_left.mp (mem_filter.mp hf).2 hzf haH
      · exact Finset.disjoint_left.mp (mem_filter.mp hf).2 hzf hxH
      · exact Finset.disjoint_left.mp (mem_filter.mp hf).2 hzf hdH
      · exact Finset.disjoint_left.mp (mem_filter.mp hf).2 hzf hyH
    have hdisjM := disjoint_of_forall_disjoint (fun a ha => G.E_LL_ne ha) (fun a ha b hb => (hHH_ELL b hb a ha).symm)
    set M := G.E_LL ∪ {{a, x}, {d, y}}
    exact ⟨M, G.H, ⟨{a, x}, by simp [M]⟩,
      union_subset (G.E_LL_sub_J.trans G.J_sub) (fun e he => by
        simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl
        · exact G.E_HH_sub haxHH
        · exact G.E_HH_sub hdyHH),
      G.H_sub,
      by rw [card_union_of_disjoint hdisjM, Finset.card_pair (ne_of_disjoint_nonempty hdisj_ax_dy ⟨a, by simp⟩), hELL2, hH4],
      isMatching_union G.E_LL_match (isMatching_pair hdisj_ax_dy) (fun a ha b hb => (hHH_ELL b hb a ha).symm),
      G.cover_H subset_union_left⟩

private lemma solve_B3_match (hH4 : G.H.card = 4) (hFJ2 : G.F_J.card = 2)
    (hsupp : supp G.F_J = G.H) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ G.E ∧ C ⊆ supp G.E ∧ C.card ≤ M.card ∧
      isMatching M ∧ (∀ e ∈ G.E \ M, (e ∩ C).Nonempty) := by
  have hFJsum := G.FJ_card_sum; have hF2c := G.F2_card
  rcases Finset.card_eq_two.mp hFJ2 with ⟨p1, p2, hp12, hFJeq⟩
  have hp1FJ : p1 ∈ G.F_J := by rw [hFJeq]; simp
  have hp2FJ : p2 ∈ G.F_J := by rw [hFJeq]; simp
  rcases Finset.card_eq_two.mp (G.FJ_g p1 hp1FJ) with ⟨a, b, hab, rfl⟩
  rcases Finset.card_eq_two.mp (G.FJ_g p2 hp2FJ) with ⟨c, d, hcd, rfl⟩
  have hU_eq : ({a, b} ∪ {c, d} : Finset V) = {a, b, c, d} := by
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hH_eq : G.H = {a, b, c, d} := by
    rw [← hsupp, hFJeq]; unfold supp
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, hU_eq]
  have hdisj_ab_cd : Disjoint ({a, b} : Finset V) {c, d} := by
    have hsum := Finset.card_union_add_card_inter ({a, b} : Finset V) {c, d}
    rw [Finset.card_pair hab, Finset.card_pair hcd, hU_eq, ← hH_eq, hH4] at hsum
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have haab : a ∈ ({a, b} : Finset V) := by simp
  have hbab : b ∈ ({a, b} : Finset V) := by simp
  have hac : a ≠ c := fun h => Finset.disjoint_left.mp hdisj_ab_cd haab (by rw [h]; simp)
  have had : a ≠ d := fun h => Finset.disjoint_left.mp hdisj_ab_cd haab (by rw [h]; simp)
  have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj_ab_cd hbab (by rw [h]; simp)
  have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hdisj_ab_cd hbab (by rw [h]; simp)
  have haH : a ∈ G.H := by rw [hH_eq]; simp
  have hbH : b ∈ G.H := by rw [hH_eq]; simp
  have hcH : c ∈ G.H := by rw [hH_eq]; simp
  have hdH : d ∈ G.H := by rw [hH_eq]; simp
  have hdegFJ_all : ∀ x ∈ G.H, deg G.F_J x = 1 := fun x hx => by
    rw [hH_eq] at hx; simp only [mem_insert, mem_singleton] at hx
    have hfilt_eq : ∀ y : V, ∀ p q : Finset V, G.F_J = {p, q} → y ∈ p → y ∉ q → deg G.F_J y = 1 :=
      fun y p q hEq hyp hyq => by
        have : G.F_J.filter (fun e => y ∈ e) = {p} := by
          ext e; simp only [hEq, mem_filter, mem_insert, mem_singleton]
          exact ⟨fun h => by rcases h.1 with rfl | rfl; rfl; exact absurd h.2 hyq, fun h => ⟨Or.inl h, h ▸ hyp⟩⟩
        unfold deg; rw [this, card_singleton]
    rcases hx with hx | hx | hx | hx
    · rw [hx]; exact hfilt_eq a {a, b} {c, d} hFJeq (by simp) (by simp [hac, had])
    · rw [hx]; exact hfilt_eq b {a, b} {c, d} hFJeq (by simp) (by simp [hbc, hbd])
    · rw [hx]; exact hfilt_eq c {c, d} {a, b} (hFJeq.trans (Finset.pair_comm _ _)) (by simp) (by simp [hac.symm, hbc.symm])
    · rw [hx]; exact hfilt_eq d {c, d} {a, b} (hFJeq.trans (Finset.pair_comm _ _)) (by simp) (by simp [had.symm, hbd.symm])
  have hdegHH_ge2 : ∀ x ∈ G.H, 2 ≤ deg G.E_HH x := fun x hx => by
    have := G.deg_HH_FJ hx; have := hdegFJ_all x hx; omega
  have hmixed : ∀ u v s t : V, u ≠ v → u ∈ G.H → v ∈ G.H →
      ({u, v} : Finset V) ∈ G.F_1 → ({s, t} : Finset V) ∈ G.F_2 →
      ∃ M C, M.Nonempty ∧ M ⊆ G.E ∧ C ⊆ supp G.E ∧ C.card ≤ M.card ∧
        isMatching M ∧ (∀ e ∈ G.E \ M, (e ∩ C).Nonempty) := by
    intro u v s t huv huH hvH huv1 hst2
    rcases mem_image.mp huv1 with ⟨w, hw, hpw⟩
    rcases mem_image.mp hst2 with ⟨e2, he2, _⟩
    have hwH := (mem_sdiff.mp (G.L1_sub hw)).2
    have huwE : ({u, w} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw]; simp : u ∈ G.pair1 w)).2
    have hELL_eq : G.E_LL = {e2} := by
      rcases Finset.card_eq_one.mp
        (by have := Finset.card_pos.mpr ⟨{u, v}, huv1⟩; have := Finset.card_pos.mpr ⟨{s, t}, hst2⟩; omega : G.E_LL.card = 1)
        with ⟨e', he'⟩
      have : e2 = e' := by rw [he', mem_singleton] at he2; exact he2
      subst this; exact he'
    rcases exists_neighbor_ne G.E_HH_g G.E_HH_supp (hdegHH_ge2 v hvH) (y := u) with ⟨z, hzH, _, hzu, hvzHH⟩
    have hd1 : Disjoint ({u, w} : Finset V) {v, z} :=
      disjoint_pair_pair huv hzu.symm (fun h => hwH (by rw [h]; exact hvH)) (fun h => hwH (by rw [h]; exact hzH))
    have hd2 : Disjoint ({u, w} : Finset V) e2 := by
      rw [Finset.disjoint_left]; intro q hq1 hq2; simp only [mem_insert, mem_singleton] at hq1
      rcases hq1 with rfl | rfl
      · exact Finset.disjoint_left.mp (mem_filter.mp he2).2 hq2 huH
      · exact (mem_filter.mp hw).2 (mem_supp_iff.mpr ⟨e2, he2, hq2⟩)
    have hd3 : Disjoint ({v, z} : Finset V) e2 := by
      rw [Finset.disjoint_left]; intro q hq1 hq2; simp only [mem_insert, mem_singleton] at hq1
      rcases hq1 with rfl | rfl
      · exact Finset.disjoint_left.mp (mem_filter.mp he2).2 hq2 hvH
      · exact Finset.disjoint_left.mp (mem_filter.mp he2).2 hq2 hzH
    set M : Finset (Finset V) := {{u, w}, {v, z}, e2}
    exact ⟨M, G.H.erase u, ⟨{u, w}, by simp [M]⟩,
      fun e he => by simp only [M, mem_insert, mem_singleton] at he
                     rcases he with rfl | rfl | rfl
                     · exact huwE
                     · exact G.E_HH_sub hvzHH
                     · exact (mem_filter.mp he2).1,
      (erase_subset _ _).trans G.H_sub,
      by rw [card_erase_of_mem huH, hH4,
             card_insert_of_notMem (by simp [ne_of_disjoint_nonempty hd1 ⟨u, by simp⟩, ne_of_disjoint_nonempty hd2 ⟨u, by simp⟩]),
             Finset.card_pair (ne_of_disjoint_nonempty hd3 ⟨v, by simp⟩)],
      isMatching_triple hd1 hd2 hd3,
      G.cover_H_erase (by rw [hELL_eq]; simp [M]) (fun e heJ hue => by
        rw [G.J_leaf_eq huH (hdegFJ_all u huH) hw huwE e heJ hue]; simp [M])⟩
  rw [F_J, mem_union] at hp1FJ hp2FJ
  rcases hp1FJ with hab1 | hab2 <;> rcases hp2FJ with hcd1 | hcd2
  · rcases mem_image.mp hab1 with ⟨w1, hw1, hpw1⟩
    rcases mem_image.mp hcd1 with ⟨w2, hw2, hpw2⟩
    have hw12 : w1 ≠ w2 := fun h => hp12 (hpw1.symm.trans (by rw [h]; exact hpw2))
    have hw1H := (mem_sdiff.mp (G.L1_sub hw1)).2; have hw2H := (mem_sdiff.mp (G.L1_sub hw2)).2
    have hELLemp : G.E_LL = ∅ := Finset.card_eq_zero.mp (by
      have h1 : ({({a, b} : Finset V), {c, d}} : Finset (Finset V)) ⊆ G.F_1 :=
        fun q hq => by simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card h1; rw [Finset.card_pair hp12] at h2; omega)
    have haw1 : ({a, w1} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw1]; simp : a ∈ G.pair1 w1)).2
    have hbw1 : ({b, w1} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw1]; simp : b ∈ G.pair1 w1)).2
    have hcw2 : ({c, w2} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw2]; simp : c ∈ G.pair1 w2)).2
    have hdw2 : ({d, w2} : Finset V) ∈ G.E := (mem_filter.mp (by rw [hpw2]; simp : d ∈ G.pair1 w2)).2
    by_cases hbdE : ({b, d} : Finset V) ∈ G.E
    · have hd1 : Disjoint ({a, w1} : Finset V) {c, w2} :=
        disjoint_pair_pair hac (fun h => hw2H (by rw [← h]; exact haH))
          (fun h => hw1H (by rw [h]; exact hcH)) hw12
      have hd2 : Disjoint ({a, w1} : Finset V) {b, d} :=
        disjoint_pair_pair hab had (fun h => hw1H (by rw [h]; exact hbH))
          (fun h => hw1H (by rw [h]; exact hdH))
      have hd3 : Disjoint ({c, w2} : Finset V) {b, d} :=
        disjoint_pair_pair hbc.symm hcd (fun h => hw2H (by rw [h]; exact hbH))
          (fun h => hw2H (by rw [h]; exact hdH))
      set M : Finset (Finset V) := {{a, w1}, {c, w2}, {b, d}}
      exact ⟨M, G.H.erase a, ⟨{a, w1}, by simp [M]⟩,
        fun e he => by simp only [M, mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption,
        (erase_subset _ _).trans G.H_sub,
        by rw [card_erase_of_mem haH, hH4,
               card_insert_of_notMem (by simp [ne_of_disjoint_nonempty hd1 ⟨a, by simp⟩, ne_of_disjoint_nonempty hd2 ⟨a, by simp⟩]),
               Finset.card_pair (ne_of_disjoint_nonempty hd3 ⟨c, by simp⟩)],
        isMatching_triple hd1 hd2 hd3,
        G.cover_H_erase (by rw [hELLemp]; exact empty_subset _) (fun e heJ hae => by
          rw [G.J_leaf_eq haH (hdegFJ_all a haH) hw1 haw1 e heJ hae]; simp [M])⟩
    · have hd1 : Disjoint ({b, w1} : Finset V) {d, w2} :=
        disjoint_pair_pair hbd (fun h => hw2H (by rw [← h]; exact hbH))
          (fun h => hw1H (by rw [h]; exact hdH)) hw12
      set M : Finset (Finset V) := {{b, w1}, {d, w2}}
      refine ⟨M, {a, c}, ⟨{b, w1}, by simp [M]⟩,
        fun e he => by simp only [M, mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption,
        fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact G.H_sub (by assumption),
        by rw [Finset.card_pair hac, Finset.card_pair (ne_of_disjoint_nonempty hd1 ⟨b, by simp⟩)],
        isMatching_pair hd1, fun e he => ?_⟩
      rw [mem_sdiff] at he
      by_cases heH : e ⊆ G.H
      · rcases Finset.card_eq_two.mp (G.hEg e he.1) with ⟨x, y, hxy, rfl⟩
        have hxH : x ∈ ({a, b, c, d} : Finset V) := hH_eq ▸ heH (by simp)
        have hyH : y ∈ ({a, b, c, d} : Finset V) := hH_eq ▸ heH (by simp)
        simp only [mem_insert, mem_singleton] at hxH hyH
        rcases hxH with hx | hx | hx | hx
        · exact ⟨x, mem_inter.mpr ⟨by simp, by rw [hx]; simp⟩⟩
        · rcases hyH with hy | hy | hy | hy
          · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
          · exact absurd (hx.trans hy.symm) hxy
          · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
          · exact absurd (by rw [← hx, ← hy]; exact he.1) hbdE
        · exact ⟨x, mem_inter.mpr ⟨by simp, by rw [hx]; simp⟩⟩
        · rcases hyH with hy | hy | hy | hy
          · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
          · exact absurd (by rw [← hx, ← hy, Finset.pair_comm]; exact he.1) hbdE
          · exact ⟨y, mem_inter.mpr ⟨by simp, by rw [hy]; simp⟩⟩
          · exact absurd (hx.trans hy.symm) hxy
      · have heJ : e ∈ G.J := mem_filter.mpr ⟨he.1, heH⟩
        have hnotD : ¬ Disjoint e G.H := fun hd => by
          have : e ∈ G.E_LL := mem_filter.mpr ⟨he.1, hd⟩; rw [hELLemp] at this; simp at this
        rcases Finset.not_disjoint_iff.mp hnotD with ⟨x, hxe, hxH⟩
        have hxH' : x ∈ ({a, b, c, d} : Finset V) := hH_eq ▸ hxH
        simp only [mem_insert, mem_singleton] at hxH'
        rcases hxH' with hx | hx | hx | hx
        · exact ⟨x, mem_inter.mpr ⟨hxe, by rw [hx]; simp⟩⟩
        · exfalso; apply he.2; rw [G.J_leaf_eq hbH (hdegFJ_all b hbH) hw1 hbw1 e heJ (hx ▸ hxe)]; simp [M]
        · exact ⟨x, mem_inter.mpr ⟨hxe, by rw [hx]; simp⟩⟩
        · exfalso; apply he.2; rw [G.J_leaf_eq hdH (hdegFJ_all d hdH) hw2 hdw2 e heJ (hx ▸ hxe)]; simp [M]
  · exact hmixed a b c d hab haH hbH hab1 hcd2
  · exact hmixed c d a b hcd hcH hdH hcd1 hab2
  · have hELL2 : G.E_LL.card = 2 := by
      have h1 : ({({a, b} : Finset V), {c, d}} : Finset (Finset V)) ⊆ G.F_2 :=
        fun q hq => by simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card h1; rw [Finset.card_pair hp12] at h2; omega
    rcases k4_matching_of_min_deg_two hab hac had hbc hbd hcd G.E_HH_g (hH_eq ▸ G.E_HH_supp)
      (hdegHH_ge2 a haH) (hdegHH_ge2 b hbH) (hdegHH_ge2 c hcH) (hdegHH_ge2 d hdH) with
      ⟨m1, m2, hm1, hm2, hm12d⟩
    have hHH_ELL : ∀ e ∈ ({m1, m2} : Finset (Finset V)), ∀ f ∈ G.E_LL, Disjoint e f := by
      intro e he f hf
      have heHH : e ∈ G.E_HH := by simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption
      rw [Finset.disjoint_left]; intro z hze hzf
      exact Finset.disjoint_left.mp (mem_filter.mp hf).2 hzf ((mem_filter.mp heHH).2 hze)
    have hdisjM := disjoint_of_forall_disjoint (fun a ha => G.E_LL_ne ha) (fun a ha b hb => (hHH_ELL b hb a ha).symm)
    set M := G.E_LL ∪ {m1, m2}
    exact ⟨M, G.H, ⟨m1, by simp [M]⟩,
      union_subset (G.E_LL_sub_J.trans G.J_sub) (fun e he => by
        simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> exact G.E_HH_sub (by assumption)),
      G.H_sub,
      by rw [card_union_of_disjoint hdisjM,
             Finset.card_pair (ne_of_disjoint_nonempty hm12d (Finset.card_pos.mp (by rw [G.E_HH_g m1 hm1]; omega))),
             hELL2, hH4],
      isMatching_union G.E_LL_match (isMatching_pair hm12d) (fun a ha b hb => (hHH_ELL b hb a ha).symm),
      G.cover_H subset_union_left⟩

private lemma solve :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ G.E ∧ C ⊆ supp G.E ∧ C.card ≤ M.card ∧
      isMatching M ∧ (∀ e ∈ G.E \ M, (e ∩ C).Nonempty) := by
  have hle := G.FJ_card_le; have hH4le : G.H.card ≤ 4 := G.hHcard; have hH3 := G.H_ge3
  by_cases htree : G.F_J.card + 1 = G.H.card
  · exact G.solve_tree htree
  · have hH4 : G.H.card = 4 := by
      by_contra hne4
      have hH3eq : G.H.card = 3 := by omega
      have hHsubFJ : G.H ⊆ supp G.F_J := fun x hxH => by
        have hHH := deg_le_card_erase G.E_HH_g G.E_HH_supp (x := x)
        rw [card_erase_of_mem hxH, hH3eq] at hHH
        have := G.deg_HH_FJ hxH
        exact deg_pos_iff.mp (by omega)
      have hsupp3 : 3 ≤ (supp G.F_J).card := hH3eq ▸ Finset.card_le_card hHsubFJ
      have h01' : G.F_J.card = 0 ∨ G.F_J.card = 1 := by omega
      rcases h01' with h0 | h1
      · have hemp : G.F_J = ∅ := Finset.card_eq_zero.mp h0
        simp [supp, hemp] at hsupp3
      · rcases Finset.card_eq_one.mp h1 with ⟨p, hpEq⟩
        have hp2 : p.card = 2 := G.FJ_g p (by rw [hpEq]; simp)
        have hsEq : supp G.F_J = p := by rw [hpEq]; simp [supp]
        rw [hsEq, hp2] at hsupp3
        omega
    by_cases h01 : G.F_J.card = 0 ∨ G.F_J.card = 1
    · exact G.solve_B12 hH4 h01
    · have hFJ2 : G.F_J.card = 2 := by omega
      by_cases hisol : ∃ d ∈ G.H, d ∉ supp G.F_J
      · rcases hisol with ⟨d, hdH, hdNot⟩
        exact G.solve_B3_isol hH4 hFJ2 hdH hdNot
      · push Not at hisol
        exact G.solve_B3_match hH4 hFJ2 (Finset.Subset.antisymm G.FJ_supp hisol)

end SF

end Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.ShortForestHelpers

theorem Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.ShortForest.short_forest_matching_cover : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
    let supp := fun F : Finset (Finset V) => F.biUnion (fun e => e)
    let deg := fun (F : Finset (Finset V)) (x : V) => (F.filter (fun e => x ∈ e)).card
    let high := fun F : Finset (Finset V) => (supp F).filter (fun x => 3 ≤ deg F x)
    let core := fun F : Finset (Finset V) =>
      F.Nonempty ∧ (∀ e ∈ F, e.card = 2) ∧ (∀ x ∈ supp F, 2 ≤ deg F x) ∧
      (∀ D : Finset (Finset V), D ⊆ F → D.Nonempty →
        (∀ e ∈ D, ¬ e ⊆ high F) → ∃ x ∈ supp D, deg D x = 1)
    core E → (high E).card ≤ 4 →
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint e (high E) → Disjoint f (high E) → Disjoint e f) →
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty)) := by
  classical
  intro V _ _ E
  dsimp only
  rintro ⟨hEne, hEg, hEmin, hJf⟩ hHcard hLLdisj
  have hJf' : Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.ShortForestHelpers.isForest
      (E.filter (fun e => ¬ e ⊆ (E.biUnion (fun e => e)).filter
        (fun x => 3 ≤ (E.filter (fun e => x ∈ e)).card))) :=
    fun D hD hne => hJf D (hD.trans (Finset.filter_subset _ _)) hne (fun e he => (Finset.mem_filter.mp (hD he)).2)
  exact (Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.ShortForestHelpers.SF.mk
    E hEne hEg hEmin hHcard hJf' hLLdisj).solve
