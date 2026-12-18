import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Source: Left to Solve (https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green76.green_76.variants.weak_net.lean)
-- Credit: @yizhizhangxiu; Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Statement: Copyright The Formal Conjectures Authors (Ben Green, 100 Open Problems, Problem 76).
-- Adapted to the frozen statement on goldbach.tech and Mathlib 4.36.0.

/-
Copyright (c) 2026 yizhizhangxiu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


-- Problem: Ben Green's Open Problem 76 — weak net
-- Upstream: FormalConjectures/GreensOpenProblems/76.lean
-- Credit: @yizhizhangxiu

/-
# Linear weak nets for closed axis-parallel rectangles in the plane

We prove the integer bound `#N * k ≤ 80 * #A` for all positive thresholds `k`.
The points of `N` may be arbitrary points of the plane. Coordinates may coincide.
The final step divides this bound by `k` in the reals.

To follow the proof backwards, start with `G76.portions_to_weak_net`.
Section 5 reduces the problem to the geometric estimate `G76.PortionEstimate`
using finite multicovers. Sections 6–9 prove this estimate without hypotheses
in `G76.portion_estimate`. The extraction of a packing from multiscale data
is in Section 4.

The multiscale geometric argument is adapted from Shira Zerbib,
*A linear bound for piercing axis-parallel rectangles*,
https://hexagonmath.org/2612.01301v1 (11 December 2026).
The finite certificates and sampling argument adapt ideas from Wei Rao,
Taehyun Eom and Minki Kim, *Piercing boxes and products of trees*,
https://arxiv.org/abs/2610.16703. We use finite sums, integer multiplicities
and a discrete time grid. All the geometric estimates are proved below.
-/

def Green76.HitsRichRectangles (k : ℕ) (A N : Finset (ℝ × ℝ)) : Prop :=
  ∀ x y : ℝ × ℝ, k ≤ (A.filter (fun p => p ∈ Set.Icc x y)).card → ∃ t ∈ N, t ∈ Set.Icc x y

open Green76 (HitsRichRectangles)

/- ## 1. Closed bounding boxes and finite certificates -/

/- Finite closed rectangles and certificates by four distinct input points. -/
open scoped Finset
namespace G76

abbrev Pt := ℝ × ℝ
abbrev Rect := Pt × Pt

/-- Coordinatewise minima and maxima. The empty case will never be used. -/
noncomputable def bbox (S : Finset Pt) : Rect :=
  if h : S.Nonempty then (S.inf' h id, S.sup' h id) else (0, 0)

theorem mem_bbox {S : Finset Pt} {p : Pt} (hp : p ∈ S) :
    p ∈ Set.Icc (bbox S).1 (bbox S).2 := by
  have hn : S.Nonempty := ⟨p, hp⟩
  simp only [bbox, dif_pos hn]
  exact ⟨Finset.inf'_le id hp, Finset.le_sup' id hp⟩

theorem bbox_minimal {S : Finset Pt} {a b : Pt}
    (hn : S.Nonempty) (h : ∀ p ∈ S, p ∈ Set.Icc a b) :
    Set.Icc (bbox S).1 (bbox S).2 ⊆ Set.Icc a b := by
  simp only [bbox, dif_pos hn]
  apply Set.Icc_subset_Icc
  · exact Finset.le_inf' hn id (fun p hp => (h p hp).1)
  · exact Finset.sup'_le hn id (fun p hp => (h p hp).2)

noncomputable def boxes (k : ℕ) (A : Finset Pt) : Finset Rect :=
  (A.powersetCard k).image bbox

theorem boxes_rich {k : ℕ} {A : Finset Pt} {R : Rect} (hR : R ∈ boxes k A) :
    k ≤ #{p ∈ A | p ∈ Set.Icc R.1 R.2} := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hSA, hSk⟩ := Finset.mem_powersetCard.mp hS
  calc
    k = #S := hSk.symm
    _ ≤ _ := Finset.card_le_card (by
      intro p hp
      exact Finset.mem_filter.mpr ⟨hSA hp, mem_bbox hp⟩)

theorem hits_iff_boxes {k : ℕ} (hk : 0 < k) (A N : Finset Pt) :
    HitsRichRectangles k A N ↔
      ∀ R ∈ boxes k A, ∃ p ∈ N, p ∈ Set.Icc R.1 R.2 := by
  constructor
  · exact fun h R hR => h R.1 R.2 (boxes_rich hR)
  · intro h a b hr
    obtain ⟨S, hs, hcard⟩ := Finset.exists_subset_card_eq hr
    have hsub (p : Pt) (hp : p ∈ S) := Finset.mem_filter.mp (hs hp)
    have hS : S ∈ A.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨fun ⦃p⦄ hp => (hsub p hp).1, hcard⟩
    have hn : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hk)
    obtain ⟨p, hpN, hp⟩ := h (bbox S) (Finset.mem_image_of_mem bbox hS)
    exact ⟨p, hpN, bbox_minimal hn (fun x hx => (hsub x hx).2) hp⟩

/- ## Encoding partitions into groups whose closed bounding boxes are disjoint

The three-symbol scheme follows the grouping lemma in Rao, Eom and Kim,
*Piercing boxes and products of trees*, arXiv:2610.16703, Lemma 2.5.
Here each continuation code refers only to the first point of its group.
A minimal horizontal coordinate of disagreement suffices, even in case of ties.
-/

namespace Encoding

abbrev Blocks := Finset (Finset Pt)
noncomputable abbrev region (S : Finset Pt) := Set.Icc (bbox S).1 (bbox S).2

structure Valid (U : Finset Pt) (P : Blocks) : Prop where
  cover : P.biUnion id = U
  size : ∀ S ∈ P, S.card = 4
  sep : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint (region S) (region T)

variable {U : Finset Pt} {P Q : Blocks} {S T : Finset Pt} {x y : Pt}

/-- The block at the given point. The empty value off the support is immaterial. -/
noncomputable def group (P : Blocks) (x : Pt) : Finset Pt :=
  if h : ∃ S ∈ P, x ∈ S then h.choose else ∅

theorem Valid.atPoint (h : Valid U P) (hx : x ∈ U) :
    group P x ∈ P ∧ x ∈ group P x := by
  have he : ∃ S ∈ P, x ∈ S := Finset.mem_biUnion.mp (h.cover.symm ▸ hx)
  rw [group, dif_pos he]
  exact he.choose_spec

theorem Valid.inU (h : Valid U P) (hS : S ∈ P) (hx : x ∈ S) : x ∈ U := by
  rw [← h.cover]
  exact Finset.mem_biUnion.mpr ⟨S, hS, hx⟩

theorem Valid.eqGroup (h : Valid U P) (hS : S ∈ P) (hx : x ∈ S) : group P x = S := by
  obtain ⟨h1,h2⟩ := h.atPoint (h.inU hS hx)
  by_contra hn
  exact Set.disjoint_left.mp (h.sep _ h1 _ hS hn) (mem_bbox h2) (mem_bbox hx)

/-- The chosen point of least first coordinate in a block. -/
noncomputable def leftmost (S : Finset Pt) : Pt :=
  if h : S.Nonempty then (S.exists_min_image Prod.fst h).choose else (0, 0)

noncomputable def start (P : Blocks) (x : Pt) : Pt := leftmost (group P x)

theorem Valid.startSpec (h : Valid U P) (hx : x ∈ U) :
    start P x ∈ group P x ∧ (start P x).1 ≤ x.1 := by
  have hm := (h.atPoint hx).2
  have hn : (group P x).Nonempty := ⟨x, hm⟩
  rw [start, leftmost, dif_pos hn]
  have ht := ((group P x).exists_min_image Prod.fst hn).choose_spec
  exact ⟨ht.1, ht.2 x hm⟩

theorem Valid.startU (h : Valid U P) (hx : x ∈ U) : start P x ∈ U :=
  h.inU (h.atPoint hx).1 (h.startSpec hx).1

theorem Valid.idem (h : Valid U P) (hx : x ∈ U) : start P (start P x) = start P x :=
  congrArg leftmost (h.eqGroup (h.atPoint hx).1 (h.startSpec hx).1)

theorem Valid.same (h : Valid U P) (hx : x ∈ U) (hy : y ∈ U) :
    start P x = start P y ↔ y ∈ group P x := by
  constructor
  · intro he
    have hxg := h.eqGroup (h.atPoint hx).1 (h.startSpec hx).1
    have hyg := h.eqGroup (h.atPoint hy).1 (h.startSpec hy).1
    rw [he, hyg] at hxg
    exact hxg ▸ (h.atPoint hy).2
  · intro hm
    exact congrArg leftmost (h.eqGroup (h.atPoint hx).1 hm).symm

theorem Valid.subset (h : Valid U P) (k : Valid U Q)
    (hs : ∀ p ∈ U, start P p = start Q p) : P ⊆ Q := by
  intro B hb
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < B.card by rw [h.size B hb]; decide)
  have hpu := h.inU hb hp
  have hsub : B ⊆ group Q p := by
    intro z hz
    have hzu := h.inU hb hz
    apply (k.same hpu hzu).mp
    rw [← hs p hpu, ← hs z hzu, h.same hpu hzu, h.eqGroup hb hp]
    exact hz
  have he := Finset.eq_of_subset_of_card_le hsub
    (show (group Q p).card ≤ B.card by rw [h.size B hb, k.size _ (k.atPoint hpu).1])
  exact he.symm ▸ (k.atPoint hpu).1

noncomputable def letter (P : Blocks) (x : Pt) : Fin 3 :=
  if start P x = x then 0 else if (start P x).2 ≤ x.2 then 1 else 2

theorem letter_zero : letter P x = 0 ↔ start P x = x := by
  unfold letter
  split_ifs <;> simp_all

theorem start_other (h : Valid U P) (hx : x ∈ U)
    (hc : ∀ z ∈ U, letter P z = letter Q z) : start Q (start P x) = start P x := by
  apply letter_zero.mp
  rw [← hc _ (h.startU hx)]
  exact letter_zero.mpr (h.idem hx)

def Between (a b c : ℝ) : Prop := a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a

/-- The candidate starting heights are on the same side of x. -/
theorem on_same_side (hd : start P x ≠ start Q x) (hc : letter P x = letter Q x) :
    Between (start Q x).2 (start P x).2 x.2 ∨ Between (start P x).2 (start Q x).2 x.2 := by
  by_cases hp : start P x = x
  · exact (hd (hp.trans (letter_zero.mp (hc ▸ (letter_zero.mpr hp))).symm)).elim
  by_cases hq : start Q x = x
  · exact (hd ((letter_zero.mp (hc.symm ▸ (letter_zero.mpr hq))).trans hq.symm)).elim
  simp only [letter, if_neg hp, if_neg hq] at hc
  by_cases hy : (start P x).2 ≤ x.2
  · have hz : (start Q x).2 ≤ x.2 := by
      by_contra hn
      simp [hy, hn] at hc
    rcases le_total (start P x).2 (start Q x).2 with h|h
    · exact Or.inr (Or.inl ⟨h, hz⟩)
    · exact Or.inl (Or.inl ⟨h, hy⟩)
  · have hz : ¬ (start Q x).2 ≤ x.2 := by
      intro hn
      simp [hy, hn] at hc
    rcases le_total (start P x).2 (start Q x).2 with h|h
    · exact Or.inl (Or.inr ⟨(lt_of_not_ge hy).le, h⟩)
    · exact Or.inr (Or.inr ⟨(lt_of_not_ge hz).le, h⟩)

/-- The x- and y-projections of a closed box can be used independently. -/
theorem inRegion {a b c d : Pt} {u v : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hu : a.1 ≤ u) (hu' : u ≤ b.1) (hv : c.2 ≤ v) (hv' : v ≤ d.2) :
    (u,v) ∈ region S :=
  ⟨⟨(mem_bbox ha).1.1.trans hu, (mem_bbox hc).1.2.trans hv⟩,
   ⟨hu'.trans (mem_bbox hb).2.1, hv'.trans (mem_bbox hd).2.2⟩⟩

/-- At the earliest disagreement, the other partition must still have a block
running from the same start to at least this x-coordinate. -/
theorem impossible (h : Valid U P) (k : Valid U Q) (hx : x ∈ U)
    (hc : ∀ z ∈ U, letter P z = letter Q z)
    (hd : start P x ≠ start Q x)
    (hmin : ∀ z ∈ U, start P z ≠ start Q z → x.1 ≤ z.1)
    (hb : Between (start Q x).2 (start P x).2 x.2) : False := by
  let a := start P x
  have ha : a ∈ U := h.startU hx
  have hae : start Q a = a := start_other h hx hc
  have hne : group Q a ≠ group Q x := by
    intro he
    exact hd (hae.symm.trans (congrArg leftmost he))
  have hxa : x ∉ group Q a := by
    intro hxa
    exact hne (k.eqGroup (k.atPoint ha).1 hxa).symm
  have hdiff : ¬ group Q a ⊆ group P x := by
    intro hsub
    have he := Finset.eq_of_subset_of_card_le hsub
      (show (group P x).card ≤ (group Q a).card by
        rw [h.size _ (h.atPoint hx).1, k.size _ (k.atPoint ha).1])
    exact hxa (he.symm ▸ (h.atPoint hx).2)
  obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp hdiff
  have hqu := k.inU (k.atPoint ha).1 hq
  have hqx : x.1 ≤ q.1 := by
    apply hmin q hqu
    intro he
    exact hq' ((h.same hx hqu).mp
      ((hae.symm.trans ((k.same ha hqu).mpr hq)).trans he.symm))
  have hb1 : (x.1, a.2) ∈ region (group Q a) :=
    inRegion (k.atPoint ha).2 hq (k.atPoint ha).2 (k.atPoint ha).2
      (h.startSpec hx).2 hqx le_rfl le_rfl
  have hb2 : (x.1, a.2) ∈ region (group Q x) := by
    obtain ⟨hs,_⟩ := k.startSpec hx
    have hp := (k.atPoint hx).2
    rcases hb with ⟨l,r⟩ | ⟨l,r⟩
    · exact inRegion hp hp hs hp le_rfl le_rfl l r
    · exact inRegion hp hp hp hs le_rfl le_rfl l r
  exact Set.disjoint_left.mp (k.sep _ (k.atPoint ha).1 _ (k.atPoint hx).1 hne) hb1 hb2

theorem decode (h : Valid U P) (k : Valid U Q)
    (hc : ∀ z ∈ U, letter P z = letter Q z) : P = Q := by
  have hs : ∀ z ∈ U, start P z = start Q z := by
    by_contra! hn
    let diff := U.filter fun z => start P z ≠ start Q z
    have hd : diff.Nonempty := by
      obtain ⟨z,hz,hnz⟩ := hn
      exact ⟨z,Finset.mem_filter.mpr ⟨hz,hnz⟩⟩
    obtain ⟨p,hp,hmin⟩ := diff.exists_min_image Prod.fst hd
    obtain ⟨hpu,hne⟩ := Finset.mem_filter.mp hp
    rcases on_same_side hne (hc p hpu) with h1|h2
    · exact impossible h k hpu hc hne
        (fun z hz hz' => hmin z (Finset.mem_filter.mpr ⟨hz,hz'⟩)) h1
    · exact impossible k h hpu (fun z hz => (hc z hz).symm) hne.symm
        (fun z hz hz' => hmin z (Finset.mem_filter.mpr ⟨hz,hz'.symm⟩)) h2
  exact Finset.Subset.antisymm (h.subset k hs) (k.subset h fun z hz => (hs z hz).symm)

end Encoding

/-- At most three symbols per support point are needed for groups of four. -/
theorem card_partitions_le (U : Finset Pt) (M : Finset (Finset (Finset Pt)))
    (hU : ∀ P ∈ M, P.biUnion id = U)
    (h4 : ∀ P ∈ M, ∀ S ∈ P, S.card = 4)
    (hdis : ∀ P ∈ M, ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
      Disjoint (Set.Icc (bbox S).1 (bbox S).2) (Set.Icc (bbox T).1 (bbox T).2)) :
    M.card ≤ 3^U.card := by
  classical
  let f : Encoding.Blocks → (↥U → Fin 3) := fun P x => Encoding.letter P x.val
  have hinj : Set.InjOn f (M : Set Encoding.Blocks) := by
    intro P hP Q hQ he
    exact Encoding.decode (U := U) ⟨hU P hP, h4 P hP, hdis P hP⟩
      ⟨hU Q hQ, h4 Q hQ, hdis Q hQ⟩ (fun z hz => congrFun he ⟨z,hz⟩)
  have hle := Finset.card_le_card_of_injOn (s := M)
    (t := Finset.univ) f (fun x _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun] using hle

end G76

open scoped Finset
namespace G76

def Separated (G : Finset Rect) : Prop :=
  ∀ R ∈ G, ∀ T ∈ G, R ≠ T → Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)

/-- All ordered samples of length m. Repetitions are allowed. -/
noncomputable def draws (m : ℕ) (A : Finset Pt) : Finset (Fin m → Pt) :=
  Fintype.piFinset (fun _ : Fin m => A)

theorem card_draws (m : ℕ) (A : Finset Pt) : (draws m A).card = A.card^m :=
  Fintype.card_piFinset_const A m

end G76

/- Multiplicity of four-point witnesses for a rich rectangle. -/
namespace G76

/-- Split off t least elements with respect to any coordinate score. Ties
are allowed, because only weak comparisons with the remainder are needed. -/
private theorem cut_least (f : Pt → ℝ) (t : ℕ) (A : Finset Pt) (h : t ≤ A.card) :
    ∃ L B : Finset Pt, L ⊆ A ∧ B ⊆ A ∧ Disjoint L B ∧ L.card = t ∧ B.card+t = A.card ∧
      ∀ p ∈ L, ∀ q ∈ B, f p ≤ f q := by
  induction t generalizing A with
  | zero => exact ⟨∅, A, Finset.empty_subset _, Finset.Subset.refl _, by simp, rfl,
                    by simp, by simp⟩
  | succ t ih =>
    obtain ⟨p, hp, hmin⟩ := A.exists_min_image f (Finset.card_pos.mp (by omega))
    have hc := Finset.card_erase_add_one hp
    obtain ⟨L,B,hL,hB,hdis,hcard,hrem,hle⟩ := ih (A.erase p) (by omega)
    have hx : p ∉ L := fun hx => (Finset.mem_erase.mp (hL hx)).1 rfl
    have he := Finset.erase_subset p A
    refine ⟨insert p L,B,Finset.insert_subset hp (hL.trans he),hB.trans he,?_,
      by rw [Finset.card_insert_of_notMem hx,hcard],by omega,?_⟩
    · apply Finset.disjoint_left.mpr
      intro y hy hz
      rcases Finset.mem_insert.mp hy with rfl | hyl
      · exact (Finset.mem_erase.mp (hB hz)).1 rfl
      · exact Finset.disjoint_left.mp hdis hyl hz
    · intro y hy z hz
      rcases Finset.mem_insert.mp hy with rfl | hyl
      · exact hmin z (he (hB hz))
      · exact hle y hyl z hz

/-- The newly inserted element can be recovered by its membership in L. -/
private theorem split_insert {L B S T : Finset Pt} {p q : Pt} (hd : Disjoint L B)
    (hp : p ∈ L) (hq : q ∈ L) (hs : S ⊆ B) (ht : T ⊆ B)
    (he : insert p S = insert q T) : p = q ∧ S = T := by
  have hpq : p = q := by
    have h : p ∈ insert q T := he ▸ Finset.mem_insert_self p S
    exact (Finset.mem_insert.mp h).resolve_right
      (fun hpt => Finset.disjoint_left.mp hd hp (ht hpt))
  subst q
  have hep := congrArg (fun I : Finset Pt => I.erase p) he
  have hnS : p ∉ S := fun h => Finset.disjoint_left.mp hd hp (hs h)
  have hnT : p ∉ T := fun h => Finset.disjoint_left.mp hd hp (ht h)
  exact ⟨rfl, by simpa only [Finset.erase_insert hnS,Finset.erase_insert hnT] using hep⟩

/-- Choose one representative from each of four disjoint extreme groups.
The remaining core is in every chosen box, even for degenerate rectangles. -/
theorem many_four (A : Finset Pt) (R : Rect) (k t : ℕ) (ht : 0 < t) (hb : 4*t ≤ k)
    (hr : k ≤ (A.filter (fun p => p ∈ Set.Icc R.1 R.2)).card) :
    ∃ M : Finset (Finset Pt), t^4 ≤ M.card ∧ ∀ S ∈ M, S ⊆ A ∧ S.card = 4 ∧
      (∀ p ∈ S, p ∈ Set.Icc R.1 R.2) ∧
      k-4*t ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card := by
  let W := A.filter (fun p => p ∈ Set.Icc R.1 R.2)
  have hW : k ≤ W.card := hr
  obtain ⟨L,B,hL,hB,hLB,cL,cB,leL⟩ :=
    cut_least Prod.fst t W (by have := ht.ne'; omega)
  obtain ⟨H,C,hH,hC,hHC,cH,cC,leH⟩ :=
    cut_least (fun p => -p.1) t B (by omega)
  obtain ⟨D,E,hD,hE,hDE,cD,cE,leD⟩ :=
    cut_least Prod.snd t C (by omega)
  obtain ⟨U,F,hU,hF,_,cU,cF,leU⟩ :=
    cut_least (fun p => -p.2) t E (by omega)
  have subU {u : Pt} (hu : u ∈ U) : ({u} : Finset Pt) ⊆ E :=
    Finset.singleton_subset_iff.mpr (hU hu)
  have subD {d u : Pt} (hd : d ∈ D) (hu : u ∈ U) : ({d,u} : Finset Pt) ⊆ C :=
    Finset.insert_subset (hD hd) ((subU hu).trans hE)
  have subH {r d u : Pt} (hr : r ∈ H) (hd : d ∈ D) (hu : u ∈ U) :
      ({r,d,u} : Finset Pt) ⊆ B :=
    Finset.insert_subset (hH hr) ((subD hd hu).trans hC)
  let Q := L ×ˢ (H ×ˢ (D ×ˢ U))
  let g : Pt × Pt × Pt × Pt → Finset Pt := fun (l,r,d,u) => {l,r,d,u}
  have inj : Set.InjOn g (Q : Set (Pt × Pt × Pt × Pt)) := by
    rintro ⟨l,r,d,u⟩ hp ⟨l',r',d',u'⟩ hq he
    simp only [Finset.mem_coe, Q, Finset.mem_product] at hp hq
    obtain ⟨hl,hr,hd,hu⟩ := hp
    obtain ⟨hl',hr',hd',hu'⟩ := hq
    obtain ⟨rfl,he1⟩ := split_insert hLB hl hl' (subH hr hd hu) (subH hr' hd' hu') he
    obtain ⟨rfl,he2⟩ := split_insert hHC hr hr' (subD hd hu) (subD hd' hu') he1
    obtain ⟨rfl,he3⟩ := split_insert hDE hd hd' (subU hu) (subU hu') he2
    have : u = u' := Finset.singleton_inj.mp he3
    subst u'
    rfl
  refine ⟨Q.image g, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr inj]
    simp only [Q,Finset.card_product,cL,cH,cD,cU]
    simp [pow_succ, Nat.mul_assoc]
  intro S hs
  obtain ⟨⟨l,r,d,u⟩, hp, rfl⟩ := Finset.mem_image.mp hs
  simp only [Q, Finset.mem_product] at hp
  obtain ⟨hl,hr,hd,hu⟩ := hp
  change ({l,r,d,u} : Finset Pt) ⊆ A ∧ _
  have subW : ({l,r,d,u} : Finset Pt) ⊆ W :=
    Finset.insert_subset (hL hl) ((subH hr hd hu).trans hB)
  refine ⟨subW.trans (Finset.filter_subset _ _),?_,
    fun _ hz => (Finset.mem_filter.mp (subW hz)).2,?_⟩
  · have hnL : l ∉ ({r,d,u} : Finset Pt) :=
      fun h => Finset.disjoint_left.mp hLB hl (subH hr hd hu h)
    have hnH : r ∉ ({d,u} : Finset Pt) :=
      fun h => Finset.disjoint_left.mp hHC hr (subD hd hu h)
    have hnD : d ∉ ({u} : Finset Pt) :=
      fun h => Finset.disjoint_left.mp hDE hd (subU hu h)
    change ({l,r,d,u} : Finset Pt).card = 4
    rw [Finset.card_insert_of_notMem hnL,Finset.card_insert_of_notMem hnH,
        Finset.card_insert_of_notMem hnD,Finset.card_singleton]
  · have hcore : k - 4*t ≤ F.card := by omega
    refine hcore.trans (Finset.card_le_card ?_)
    intro p hp
    have pe := hF hp
    have pc := hE pe
    have pb := hC pc
    have hlp := leL l hl p pb
    have hpr : p.1 ≤ r.1 := neg_le_neg_iff.mp (leH r hr p pc)
    have hdp := leD d hd p pe
    have hpu : p.2 ≤ u.2 := neg_le_neg_iff.mp (leU u hu p hp)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hB pb)).1,
      Encoding.inRegion (S := {l,r,d,u}) (a := l) (b := r) (c := d) (d := u)
        (by simp) (by simp) (by simp) (by simp) hlp hpr hdp hpu⟩

end G76

namespace G76

/-- Taking one of many four-point certificates per rectangle creates a product
of possibilities. Passing from the indexed choices to an unordered family
loses no multiplicity, since each nonempty block determines its rectangle. -/
theorem many_groups (A : Finset Pt) (G : Finset Rect) (b t : ℕ) (hd : Separated G)
    (hm : ∀ R ∈ G, ∃ M : Finset (Finset Pt), t^4 ≤ M.card ∧
      ∀ S ∈ M, S ⊆ A ∧ S.card = 4 ∧ (∀ p ∈ S, p ∈ Set.Icc R.1 R.2) ∧
        b ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card) :
    ∃ L : Finset (Finset (Finset Pt)), (t^4)^G.card ≤ L.card ∧
      ∀ P ∈ L, P.card = G.card ∧
        (∀ S ∈ P, S ⊆ A ∧ S.card = 4 ∧ (∃ R ∈ G, ∀ p ∈ S, p ∈ Set.Icc R.1 R.2) ∧
          b ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card) ∧
        ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
          Disjoint (Set.Icc (bbox S).1 (bbox S).2) (Set.Icc (bbox T).1 (bbox T).2) := by
  classical
  have exactSize (R : ↥G) : ∃ M : Finset (Finset Pt), M.card = t^4 ∧
      ∀ S ∈ M, S ⊆ A ∧ S.card = 4 ∧ (∀ p ∈ S, p ∈ Set.Icc R.val.1 R.val.2) ∧
        b ≤ (A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)).card := by
    obtain ⟨M, hc, hav⟩ := hm R.val R.property
    obtain ⟨M', hsub, hc'⟩ := Finset.exists_subset_card_eq hc
    exact ⟨M', hc', fun S hS => hav S (hsub hS)⟩
  choose M hsize hav using exactSize
  let F : Finset (↥G → Finset Pt) := Fintype.piFinset M
  let groups : (↥G → Finset Pt) → Finset (Finset Pt) := fun f => Finset.univ.image f
  have hF : F.card = (t^4)^G.card := by
    rw [show F = Fintype.piFinset M from rfl, Fintype.card_piFinset]
    simp [hsize]
  have hbelongs (f : ↥G → Finset Pt) (hf : f ∈ F) (R : ↥G) : f R ∈ M R :=
    Fintype.mem_piFinset.mp hf R
  have hne (f : ↥G → Finset Pt) (hf : f ∈ F) (R : ↥G) : (f R).Nonempty := by
    apply Finset.card_pos.mp
    rw [(hav _ _ (hbelongs f hf R)).2.1]
    decide
  have unique (f : ↥G → Finset Pt) (hf : f ∈ F) (g : ↥G → Finset Pt) (hg : g ∈ F)
      (R T : ↥G) (he : f R = g T) : R = T := by
    apply Subtype.ext
    by_contra hne'
    obtain ⟨p, hp⟩ := hne f hf R
    have hp' : p ∈ g T := he ▸ hp
    exact Set.disjoint_left.mp (hd R.val R.property T.val T.property hne')
      ((hav _ _ (hbelongs f hf R)).2.2.1 p hp)
      ((hav _ _ (hbelongs g hg T)).2.2.1 p hp')
  have hinj : Set.InjOn groups (F : Set (↥G → Finset Pt)) := by
    intro f hf g hg he
    funext R
    have hR : f R ∈ groups g := he ▸ Finset.mem_image_of_mem f (Finset.mem_univ R)
    obtain ⟨T, _, hT⟩ := Finset.mem_image.mp hR
    have hRT := unique f hf g hg R T hT.symm
    exact hT.symm.trans (congrArg g hRT.symm)
  refine ⟨F.image groups, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr hinj, hF]
  · intro P hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_, ?_, ?_⟩
    · have hfi : Set.InjOn f (↑(Finset.univ : Finset ↥G) : Set ↥G) :=
        fun R _ T _ he => unique f hf f hf R T he
      unfold groups
      rw [Finset.card_image_iff.mpr hfi]
      simp
    · intro S hS
      obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨ha, hc, hr, hb⟩ := hav _ _ (hbelongs f hf R)
      exact ⟨ha, hc, ⟨R.val, R.property, hr⟩, hb⟩
    · intro S hS T hT hst
      obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hT
      have hn : R.val ≠ Q.val := fun he => hst (congrArg f (Subtype.ext he))
      have hr := bbox_minimal (hne f hf R) (hav _ _ (hbelongs f hf R)).2.2.1
      have hq := bbox_minimal (hne f hf Q) (hav _ _ (hbelongs f hf Q)).2.2.1
      exact Disjoint.mono hr hq (hd R.val R.property Q.val Q.property hn)

end G76

open scoped Finset
namespace G76

/-- A certificate consists of s unordered four-element sets. The boxes,
not just the sets, must be disjoint and each box contains b inputs. -/
def Qualified (A : Finset Pt) (b s : ℕ) (P : Finset (Finset Pt)) : Prop :=
  P.card = s ∧
  (∀ S ∈ P, S ⊆ A ∧ S.card = 4 ∧ b ≤ (A.filter (fun p =>
    p ∈ Set.Icc (bbox S).1 (bbox S).2)).card) ∧
  ∀ S ∈ P, ∀ T ∈ P, S ≠ T →
    Disjoint (Set.Icc (bbox S).1 (bbox S).2) (Set.Icc (bbox T).1 (bbox T).2)

noncomputable def certificates (A : Finset Pt) (b s : ℕ) := by
  classical
  exact (A.powersetCard 4).powerset.filter (Qualified A b s)

theorem mem_cert {A : Finset Pt} {b s : ℕ} {P : Finset (Finset Pt)} :
    P ∈ certificates A b s ↔ Qualified A b s P := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  refine Finset.mem_powerset.mpr ?_
  intro S hS
  exact Finset.mem_powersetCard.mpr ⟨(h.2.1 S hS).1, (h.2.1 S hS).2.1⟩

theorem count_cert (A : Finset Pt) (b s : ℕ) :
    (certificates A b s).card ≤ A.card.choose (4*s) * 3^(4*s) := by
  classical
  let M := certificates A b s
  have support (P : Finset (Finset Pt)) (hP : P ∈ M) :
      P.biUnion id ∈ A.powersetCard (4*s) := by
    obtain ⟨hsize, four, sep⟩ := mem_cert.mp hP
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨S, hS, h⟩ := Finset.mem_biUnion.mp hp
      exact (four S hS).1 h
    · have pd : (P : Set (Finset Pt)).PairwiseDisjoint id := by
        intro S hS T hT hne
        apply Finset.disjoint_left.mpr
        intro p hp hq
        exact Set.disjoint_left.mp (sep S hS T hT hne) (mem_bbox hp) (mem_bbox hq)
      rw [Finset.card_biUnion pd]
      calc
        _ = ∑ _S ∈ P, (4 : ℕ) := Finset.sum_congr rfl (fun S hS => (four S hS).2.1)
        _ = 4*s := by simp [hsize, Nat.mul_comm]
  have bound : M.card ≤ 3^(4*s) * (A.powersetCard (4*s)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun P : Finset (Finset Pt) => P.biUnion id) support _ ?_
    intro U hU
    rw [← (Finset.mem_powersetCard.mp hU).2]
    let L := M.filter (fun P => P.biUnion id = U)
    have hL (P : Finset (Finset Pt)) (hp : P ∈ L) : Qualified A b s P :=
      mem_cert.mp (Finset.mem_filter.mp hp).1
    exact card_partitions_le U L (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun P hp S hS => ((hL P hp).2.1 S hS).2.1) (fun P hp => (hL P hp).2.2)
  rw [Finset.card_powersetCard, Nat.mul_comm] at bound
  exact bound

def Escapes {m : ℕ} (u : Fin m → Pt) (P : Finset (Finset Pt)) : Prop :=
  ∀ S ∈ P, ∀ i, u i ∉ Set.Icc (bbox S).1 (bbox S).2

open scoped Classical in
theorem avoid_cert (m : ℕ) {A : Finset Pt} {P : Finset (Finset Pt)}
    {b s : ℕ} (h : Qualified A b s P) :
    ((draws m A).bipartiteBelow Escapes P).card ≤ (A.card-b*s)^m := by
  let Y := fun S : Finset Pt => A.filter (fun p => p ∈ Set.Icc (bbox S).1 (bbox S).2)
  have ha : P.biUnion Y ⊆ A := by
    intro p hp
    obtain ⟨S, _, hs⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hs).1
  have hd : (P : Set (Finset Pt)).PairwiseDisjoint Y := by
    intro S hS T hT hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (h.2.2 S hS T hT hne)
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hb : b*s ≤ (P.biUnion Y).card := by
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _S ∈ P, b := by simp [h.1, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun S hS => (h.2.1 S hS).2.2)
  have hsub : (draws m A).bipartiteBelow Escapes P ⊆ draws m (A \ P.biUnion Y) := by
    intro u hu
    obtain ⟨hua, he⟩ := Finset.mem_filter.mp hu
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hua i, ?_⟩
    intro hi
    obtain ⟨S, hS, h'⟩ := Finset.mem_biUnion.mp hi
    exact he S hS i (Finset.mem_filter.mp h').2
  apply (Finset.card_le_card hsub).trans
  rw [card_draws, Finset.card_sdiff_of_subset ha]
  exact Nat.pow_le_pow_left (Nat.sub_le_sub_left hb _) _

theorem few_certificates {k s t m : ℕ} (A : Finset Pt)
    (hlt : A.card.choose (4*s) * 3^(4*s) * (A.card - (k-4*t)*s)^m <
      A.card^m * (t^4)^s) :
    ∃ u ∈ draws m A, ∀ L : Finset (Finset (Finset Pt)), (t^4)^s ≤ L.card →
      (∀ P ∈ L, Qualified A (k-4*t) s P) → ¬ ∀ P ∈ L, Escapes u P := by
  classical
  let M := certificates A (k-4*t) s
  by_contra! hn
  have lower (u : Fin m → Pt) (hu : u ∈ draws m A) :
      (t^4)^s ≤ (M.bipartiteAbove Escapes u).card := by
    obtain ⟨L,hL,hp,he⟩ := hn u hu
    exact hL.trans (Finset.card_le_card (fun P hP =>
      Finset.mem_filter.mpr ⟨mem_cert.mpr (hp P hP), he P hP⟩))
  have upper (P : Finset (Finset Pt)) (hP : P ∈ M) :
      ((draws m A).bipartiteBelow Escapes P).card ≤ (A.card-(k-4*t)*s)^m :=
    avoid_cert m (mem_cert.mp hP)
  have double := Finset.card_mul_le_card_mul Escapes lower upper
  rw [card_draws] at double
  exact (not_lt_of_ge (double.trans (Nat.mul_le_mul_right _ (count_cert A _ _)))) hlt

end G76

namespace G76

/- Integer-weighted inputs can be represented by distinct unweighted points.
For a closed x-interval [l,u], the transformed endpoints are its strict lower
initial mass and its weak upper initial mass minus one. Equal x-coordinates may
reuse the same integer slots because their y-coordinates are distinct. -/

namespace Slots

variable (P : Finset Pt) (w : Pt → ℕ)

noncomputable def before (x : ℝ) := ∑ p ∈ P.filter (fun p => p.1 < x), w p
noncomputable def through (x : ℝ) := ∑ p ∈ P.filter (fun p => p.1 ≤ x), w p

theorem before_mono {x y : ℝ} (h : x ≤ y) : before P w x ≤ before P w y := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hP,hx.trans_le h⟩

theorem through_mono {x y : ℝ} (h : x ≤ y) : through P w x ≤ through P w y := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hP,hx.trans h⟩

theorem gap {x y : ℝ} (h : x < y) : through P w x ≤ before P w y := by
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hP,hx.trans_lt h⟩

theorem space {p : Pt} (hp : p ∈ P) : before P w p.1 + w p ≤ through P w p.1 := by
  let T := P.filter (fun q => q.1 < p.1)
  have hn : p ∉ T := by simp [T]
  have sub : insert p T ⊆ P.filter (fun q => q.1 ≤ p.1) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hm
    · exact Finset.mem_filter.mpr ⟨hp,le_rfl⟩
    · obtain ⟨hP,hx⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hP,hx.le⟩
  have h := Finset.sum_le_sum_of_subset (f := w) sub
  rw [Finset.sum_insert hn, Nat.add_comm] at h
  exact h

theorem ordered {l u x : ℝ} (hl : (before P w l : ℝ) ≤ x)
    (hu : x ≤ (through P w u : ℝ) - 1) : l ≤ u := by
  by_contra h
  have hgap : (through P w u : ℝ) ≤ (before P w l : ℝ) :=
    Nat.cast_le.mpr (gap P w (lt_of_not_ge h))
  exact (lt_irrefl x) ((hu.trans_lt (sub_lt_self _ zero_lt_one)).trans_le (hgap.trans hl))

noncomputable def block (p : Pt) : Finset Pt :=
  (Finset.range (w p)).image (fun i => (↑(before P w p.1 + i), p.2))

noncomputable def expand (R : Rect) : Rect :=
  ((↑(before P w R.1.1), R.1.2), ((through P w R.2.1 : ℝ) - 1, R.2.2))

theorem block_size (p : Pt) : (block P w p).card = w p := by
  unfold block
  have hi : Function.Injective (fun i : ℕ => ((↑(before P w p.1 + i) : ℝ), p.2)) := by
    intro i j h
    exact Nat.add_left_cancel (Nat.cast_injective (congrArg Prod.fst h))
  rw [Finset.card_image_of_injective _ hi, Finset.card_range]

theorem position {p a : Pt} (hp : p ∈ P) (ha : a ∈ block P w p) :
    (before P w p.1 : ℝ) ≤ a.1 ∧ a.1 ≤ (through P w p.1 : ℝ) - 1 ∧ a.2 = p.2 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have hi' := Finset.mem_range.mp hi
  have hh : before P w p.1 + i + 1 ≤ through P w p.1 :=
    le_trans (by omega) (space P w hp)
  refine ⟨Nat.cast_le.mpr (Nat.le_add_right _ _), ?_, rfl⟩
  apply le_sub_iff_add_le.mpr
  change (↑(before P w p.1 + i) : ℝ) + 1 ≤ ↑(through P w p.1)
  exact_mod_cast hh

theorem block_disjoint {p q : Pt} (hp : p ∈ P) (hq : q ∈ P) (hn : p ≠ q) :
    Disjoint (block P w p) (block P w q) := by
  refine Finset.disjoint_left.mpr ?_
  intro a hap haq
  obtain ⟨lp,up,yp⟩ := position P w hp hap
  obtain ⟨lq,uq,yq⟩ := position P w hq haq
  exact hn (Prod.ext (le_antisymm (ordered P w lp uq) (ordered P w lq up)) (yp.symm.trans yq))

theorem union_card {T : Finset Pt} (ht : T ⊆ P) :
    (T.biUnion (block P w)).card = ∑ p ∈ T, w p := by
  have pd : (T : Set Pt).PairwiseDisjoint (block P w) :=
    fun _ hp _ hq hn => block_disjoint P w (ht hp) (ht hq) hn
  rw [Finset.card_biUnion pd]
  exact Finset.sum_congr rfl fun p _ => block_size P w p

theorem block_iff {p a : Pt} (hp : p ∈ P) (ha : a ∈ block P w p) (R : Rect) :
    a ∈ Set.Icc (expand P w R).1 (expand P w R).2 ↔ p ∈ Set.Icc R.1 R.2 := by
  obtain ⟨lp,up,yp⟩ := position P w hp ha
  constructor
  · intro h
    exact ⟨⟨ordered P w h.1.1 up,yp ▸ h.1.2⟩, ⟨ordered P w lp h.2.1,yp ▸ h.2.2⟩⟩
  · intro h
    have h1 : (before P w R.1.1 : ℝ) ≤ a.1 :=
      le_trans (Nat.cast_le.mpr (before_mono P w h.1.1)) lp
    have h2 : a.1 ≤ (through P w R.2.1 : ℝ) - 1 :=
      up.trans (sub_le_sub (Nat.cast_le.mpr (through_mono P w h.2.1)) le_rfl)
    exact ⟨⟨h1,yp.symm ▸ h.1.2⟩, ⟨h2,yp.symm ▸ h.2.2⟩⟩

theorem expand_disjoint {R T : Rect} (hd : Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)) :
    Disjoint (Set.Icc (expand P w R).1 (expand P w R).2)
      (Set.Icc (expand P w T).1 (expand P w T).2) := by
  refine Set.disjoint_left.mpr ?_
  intro a hr ht
  have hR : (max R.1.1 T.1.1,a.2) ∈ Set.Icc R.1 R.2 := by
    exact ⟨⟨le_max_left _ _,hr.1.2⟩,
      ⟨max_le (ordered P w hr.1.1 hr.2.1) (ordered P w ht.1.1 hr.2.1),hr.2.2⟩⟩
  apply Set.disjoint_left.mp hd hR
  exact ⟨⟨le_max_right _ _,ht.1.2⟩,
      ⟨max_le (ordered P w hr.1.1 ht.2.1) (ordered P w ht.1.1 ht.2.1),ht.2.2⟩⟩

end Slots

open Slots in
theorem lift_weights (P : Finset Pt) (w : Pt → ℕ) :
    ∃ (A : Finset Pt) (f : Rect → Rect) (g : Pt → Pt), A.card = ∑ p ∈ P, w p ∧
      (∀ R : Rect, (∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p) ≤
        (A.filter (fun p => p ∈ Set.Icc (f R).1 (f R).2)).card) ∧
      (∀ R : Rect, ∀ a ∈ A, a ∈ Set.Icc (f R).1 (f R).2 → g a ∈ Set.Icc R.1 R.2) ∧
      (∀ R T : Rect, Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) →
        Disjoint (Set.Icc (f R).1 (f R).2) (Set.Icc (f T).1 (f T).2)) := by
  classical
  let A := P.biUnion (block P w)
  have hh : ∀ a ∈ A, ∃ p ∈ P, a ∈ block P w p := fun _ ha => Finset.mem_biUnion.mp ha
  choose! g hg ha using hh
  refine ⟨A,expand P w,g,union_card P w (Finset.Subset.refl _),?_,?_,?_⟩
  · intro R
    rw [← union_card P w (Finset.filter_subset _ _)]
    apply Finset.card_le_card
    intro a h
    obtain ⟨p,hp,hap⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hpP,hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hpP,hap⟩,
      (block_iff P w hpP hap R).mpr hpr⟩
  · exact fun R a h => (block_iff P w (hg a h) (ha a h) R).mp
  · exact fun _ _ => expand_disjoint P w

end G76

/- ## 2. Integer weights and general position -/

namespace G76
/-- Expand an integer weight into separate labelled copies. -/
noncomputable def taggedBoxes (F : Finset Rect) (v : Rect → ℕ) : Finset (Rect × ℕ) :=
  F.biUnion fun R => (Finset.range (v R)).image fun j => (R,j)

private theorem tagged_mem {F : Finset Rect} {v : Rect → ℕ} {R : Rect} {j : ℕ} :
    (R,j) ∈ taggedBoxes F v ↔ R ∈ F ∧ j < v R := by
  simp [taggedBoxes]

private theorem tagged_card (F : Finset Rect) (v : Rect → ℕ) :
    (taggedBoxes F v).card = ∑ R ∈ F, v R := by
  have hpd : (↑F : Set Rect).PairwiseDisjoint
      (fun R => (Finset.range (v R)).image fun j => (R,j)) := by
    intro R _ T _ hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hj
    exact hne (congrArg Prod.fst he.symm)
  rw [taggedBoxes, Finset.card_biUnion hpd]
  apply Finset.sum_congr rfl
  intro R _
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun j : ℕ => (R,j))
    from fun _ _ he => congrArg Prod.snd he), Finset.card_range]

private theorem tagged_depth (F : Finset Rect) (v : Rect → ℕ) (p : Pt) :
    ((taggedBoxes F v).filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card =
      ∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R := by
  rw [← tagged_card]
  congr 1
  ext ⟨R,j⟩
  simp only [Finset.mem_filter, tagged_mem]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- Only finitely many membership patterns can be realized by points. -/
private theorem max_pattern (F : Finset Rect) (v : Rect → ℕ) :
    ∃ p : Pt, ∀ z : Pt,
      (∑ R ∈ F.filter (fun R => z ∈ Set.Icc R.1 R.2), v R) ≤
      (∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R) := by
  classical
  let pattern (p : Pt) := F.filter (fun R => p ∈ Set.Icc R.1 R.2)
  let candidates := F.powerset.filter (fun T => ∃ p : Pt, T = pattern p)
  have ok (p : Pt) : pattern p ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),p,rfl⟩
  obtain ⟨T,hT,hmax⟩ := candidates.exists_max_image (fun G => ∑ R ∈ G, v R)
    (show candidates.Nonempty from ⟨_,ok (0,0)⟩)
  obtain ⟨p,rfl⟩ := (Finset.mem_filter.mp hT).2
  exact ⟨p,fun z => hmax _ (ok z)⟩

theorem depth_weighted_local {K : ℕ} (F : Finset Rect)
    (hp : ∀ (E : Finset (Rect × ℕ)) (D : ℕ), (∀ i ∈ E, i.1 ∈ F) →
      (∀ i ∈ E, i.1.1 ≤ i.1.2) →
      (∀ p : Pt, (E.filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card ≤ D) →
      ∃ I ⊆ E, (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc j.1.1 j.1.2)) ∧ E.card ≤ K * I.card * D)
    (ho : ∀ R ∈ F, R.1 ≤ R.2) (d : ℕ)
    (hd : ∀ G ⊆ F, Separated G → G.card ≤ d) (v : Rect → ℕ) :
    ∃ p : Pt, (∑ R ∈ F, v R) ≤ (K*d) *
      (∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R) := by
  obtain ⟨p,hpmax⟩ := max_pattern F v
  let E := taggedBoxes F v
  let D := ∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R
  have hf (i : Rect × ℕ) (hi : i ∈ E) : i.1 ∈ F := (tagged_mem.mp hi).1
  have he (i : Rect × ℕ) (hi : i ∈ E) : i.1.1 ≤ i.1.2 := ho _ (hf i hi)
  have hD (z : Pt) : (E.filter (fun i => z ∈ Set.Icc i.1.1 i.1.2)).card ≤ D :=
    (tagged_depth F v z).trans_le (hpmax z)
  obtain ⟨I,hI,hsep,hcard⟩ := hp E D hf he hD
  have hinj : Set.InjOn Prod.fst (↑I : Set (Rect × ℕ)) := by
    intro i hi j hj hij
    by_contra hne
    have h1 : i.1.1 ∈ Set.Icc i.1.1 i.1.2 := ⟨le_rfl,he _ (hI hi)⟩
    have h2 : i.1.1 ∈ Set.Icc j.1.1 j.1.2 := by
      rw [show i.1 = j.1 from hij]
      exact ⟨le_rfl,he _ (hI hj)⟩
    exact Set.disjoint_left.mp (hsep _ hi _ hj hne) h1 h2
  have hsub : I.image Prod.fst ⊆ F := by
    intro R hR
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hR
    exact hf _ (hI hi)
  have hs : Separated (I.image Prod.fst) := by
    intro R hR T hT hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hT
    exact hsep _ hi _ hj (fun hij => hne (congrArg Prod.fst hij))
  have hId : I.card ≤ d := by
    rw [← Finset.card_image_iff.mpr hinj]
    exact hd _ hsub hs
  refine ⟨p, ?_⟩
  rw [← tagged_card]
  exact hcard.trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left K hId))

end G76

/- Convert a weighted depth inequality to a finite multicover.
All multiplicities and potentials are natural numbers. -/
namespace G76

def DepthAt (F : Finset Rect) (r : ℕ) : Prop :=
  ∀ v : Rect → ℕ, ∃ p : Pt, (∑ R ∈ F, v R) ≤
    r * (∑ R ∈ F.filter (fun R => p ∈ Set.Icc R.1 R.2), v R)

/-- Add one occurrence of p and count it against a predicate. -/
private theorem sum_increment (P : Finset Pt) (w : Pt → ℕ) (p : Pt)
    (B : Pt → Prop) [DecidablePred B] :
    (∑ x ∈ (insert p P).filter B,
      ((if x ∈ P then w x else 0) + (if p = x then 1 else 0))) =
    (∑ x ∈ P.filter B, w x) + if B p then 1 else 0 := by
  have hh : ((insert p P).filter B).filter (fun x => x ∈ P) = P.filter B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨Or.inr h.1,h.2⟩,h.1⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hh, Finset.sum_ite_eq]
  simp

/-- If at least a 1/r share of the old potential is hit, then doubling the
unhit weights grows the potential by at most (2r-1)/r. -/
private theorem potential_next (m r n V H W : ℕ) (h : V ≤ r * H)
    (he : W + H = V + V)
    (hv : V * (2*r)^m ≤ n * (2*r-1)^m * 2^m) :
    W * (2*r)^(m+1) ≤ n * (2*r-1)^(m+1) * 2^(m+1) := by
  have aux := congrArg (fun z => r * z) he
  change r * (W + H) = r * (V + V) at aux
  rw [Nat.mul_add, Nat.mul_add] at aux
  have step : W * (2*r) ≤ V * (2*r-1) * 2 := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm W 2 r, Nat.mul_left_comm V 2 r,
        Nat.mul_comm W r, Nat.mul_comm V r]
    omega
  calc
    _ = W * (2*r) * (2*r)^m := by rw [pow_succ]; ac_rfl
    _ ≤ V * (2*r-1) * 2 * (2*r)^m := Nat.mul_le_mul_right _ step
    _ = V * (2*r)^m * (2*r-1) * 2 := by ac_rfl
    _ ≤ n * (2*r-1)^m * 2^m * (2*r-1) * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)
    _ = _ := by rw [pow_succ, pow_succ]; ac_rfl

/-- After m steps, the weight of R is 2 to the number of misses of R.
We state this invariant multiplicatively to avoid truncated subtraction. -/
private theorem weighted_steps (F : Finset Rect) (r : ℕ) (h : DepthAt F r) (m : ℕ) :
    ∃ (P : Finset Pt) (w : Pt → ℕ) (v : Rect → ℕ),
      (∑ p ∈ P, w p) = m ∧
      (∀ R ∈ F, v R * 2^(∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p) = 2^m) ∧
      (∑ R ∈ F, v R) * (2*r)^m ≤ F.card * (2*r-1)^m * 2^m := by
  induction m with
  | zero =>
    refine ⟨∅, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩ <;> simp
  | succ m ih =>
    obtain ⟨P,w,v,hP,hi,hv⟩ := ih
    obtain ⟨p,hp⟩ := h v
    let w' := fun x : Pt => (if x ∈ P then w x else 0) + (if p = x then 1 else 0)
    let v' := fun R : Rect => if p ∈ Set.Icc R.1 R.2 then v R else 2 * v R
    refine ⟨insert p P,w',v',?_,?_,?_⟩
    · simpa [hP, w'] using sum_increment P w p (fun _ => True)
    · intro R hR
      dsimp only [w',v']
      rw [sum_increment]
      by_cases hin : p ∈ Set.Icc R.1 R.2
      · rw [if_pos hin, if_pos hin, pow_succ, ← Nat.mul_assoc, hi R hR, pow_succ]
      · rw [if_neg hin, if_neg hin, Nat.add_zero, Nat.mul_assoc, hi R hR, pow_succ, Nat.mul_comm]
    · refine potential_next _ _ _ _ _ _ hp ?_ hv
      rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro R _
      dsimp only [v']
      split <;> simp [two_mul]

end G76

open scoped Finset
namespace G76

/-- Every member gets at least q copies of input points, repeated points allowed. -/
def Multicover (F : Finset Rect) (P : Finset Pt) (w : Pt → ℕ) (q : ℕ) : Prop :=
  ∀ R ∈ F, q ≤ ∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p

def AtMost (F : Finset Rect) (d : ℕ) : Prop := ∀ G ⊆ F, Separated G → G.card ≤ d

def Hits (F : Finset Rect) (N : Finset Pt) : Prop :=
  ∀ R ∈ F, ∃ p ∈ N, p ∈ Set.Icc R.1 R.2

noncomputable def remains (F : Finset Rect) (N : Finset Pt) : Finset Rect :=
  F.filter (fun R => ∀ p ∈ N, p ∉ Set.Icc R.1 R.2)

theorem hits_union {F : Finset Rect} {S T : Finset Pt} (hh : Hits (remains F S) T) :
    Hits F (S ∪ T) := by
  intro R hR
  by_cases hm : ∀ p ∈ S, p ∉ Set.Icc R.1 R.2
  · obtain ⟨p,hp,hq⟩ := hh R (Finset.mem_filter.mpr ⟨hR,hm⟩)
    exact ⟨p,Finset.mem_union.mpr (.inr hp),hq⟩
  · push Not at hm
    obtain ⟨p,hp,hq⟩ := hm
    exact ⟨p,Finset.mem_union.mpr (.inl hp),hq⟩

/-- The geometric input to the iteration. -/
def DepthControl (K : ℕ) : Prop :=
  ∀ (F : Finset Rect), (∀ R ∈ F, R.1 ≤ R.2) →
    ∀ d : ℕ, AtMost F d → DepthAt F (K*d)

end G76

/- General-position reduction for finite indexed families of closed rectangles.
Replace each endpoint by its rank, putting starts before ends if coordinates
coincide. This preserves every weak comparison of a start with an end. -/
namespace G76

/-- Along a fixed axis every interval has positive length, no two starts
coincide, no two ends coincide, and no start coincides with an end. -/
def AxisRegular (F : Finset Rect) (x : Pt → ℝ) : Prop :=
  (∀ R ∈ F, x R.1 < x R.2) ∧
  (∀ R ∈ F, ∀ T ∈ F, x R.1 = x T.1 → R = T) ∧
  (∀ R ∈ F, ∀ T ∈ F, x R.2 = x T.2 → R = T) ∧
  (∀ R ∈ F, ∀ T ∈ F, x R.1 ≠ x T.2)

/-- Comparable input rectangles must be copies of one another. -/
def AntiOrig (E : Finset (Rect × ℕ)) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, i.1.1 ≤ j.1.1 → j.1.2 ≤ i.1.2 → i.1 = j.1

namespace EndRank
abbrev Idx := Rect × ℕ
abbrev Key := ℝ ×ₗ (ℕ ×ₗ ℕ)
variable {E : Finset Idx} {i j : Idx} {T : Finset Key} {a b : Key}

noncomputable def rank (T : Finset Key) (a : Key) : ℝ :=
  ((T.filter (fun b => b < a)).card : ℝ)

theorem rank_lt (ha : a ∈ T) (hab : a < b) : rank T a < rank T b := by
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨ht, hl.trans hab⟩
  · intro h
    exact (lt_irrefl a) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ha,hab⟩))).2

theorem rank_inj (ha : a ∈ T) (hb : b ∈ T) (h : rank T a = rank T b) : a = b := by
  rcases lt_trichotomy a b with hl|he|hg
  · exact ((rank_lt ha hl).ne h).elim
  · exact he
  · exact ((rank_lt hb hg).ne h.symm).elim

noncomputable def label (E : Finset Idx) (i : Idx) : ℕ :=
  if h : i ∈ E then (Fintype.equivFin ↥E ⟨i,h⟩).val else 0

theorem label_inj (hi : i ∈ E) (hj : j ∈ E) (h : label E i = label E j) : i = j := by
  simp only [label, dif_pos hi, dif_pos hj] at h
  exact congrArg Subtype.val ((Fintype.equivFin ↥E).injective (Fin.ext h))

noncomputable def lo (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : Key :=
  toLex (x i.1.1, toLex (0, label E i))
noncomputable def hi (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : Key :=
  toLex (x i.1.2, toLex (1, label E i))

noncomputable def keys (E : Finset Idx) (x : Pt → ℝ) :=
  E.image (lo E x) ∪ E.image (hi E x)

noncomputable def lower (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : ℝ :=
  rank (keys E x) (lo E x i)
noncomputable def upper (E : Finset Idx) (x : Pt → ℝ) (i : Idx) : ℝ :=
  rank (keys E x) (hi E x i)

variable (x : Pt → ℝ)

theorem in_lo (h : i ∈ E) : lo E x i ∈ keys E x :=
  Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ h))

theorem in_hi (h : i ∈ E) : hi E x i ∈ keys E x :=
  Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ h))

theorem lower_inj (ha : i ∈ E) (hb : j ∈ E)
    (h : lower E x i = lower E x j) : i = j := by
  have he := rank_inj (in_lo x ha) (in_lo x hb) h
  exact label_inj ha hb (congrArg (fun z : Key => (ofLex (ofLex z).2).2) he)

theorem upper_inj (ha : i ∈ E) (hb : j ∈ E)
    (h : upper E x i = upper E x j) : i = j := by
  have he := rank_inj (in_hi x ha) (in_hi x hb) h
  exact label_inj ha hb (congrArg (fun z : Key => (ofLex (ofLex z).2).2) he)

theorem lower_ne_upper (ha : i ∈ E) (hb : j ∈ E) :
    lower E x i ≠ upper E x j := by
  intro h
  have he := rank_inj (in_lo x ha) (in_hi x hb) h
  exact Nat.zero_ne_one (congrArg (fun z : Key => (ofLex (ofLex z).2).1) he)

theorem preserve (ha : i ∈ E) (h : x i.1.1 ≤ x j.1.2) : lower E x i < upper E x j := by
  apply rank_lt (in_lo x ha)
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases lt_or_eq_of_le h with hl|he
  · exact Or.inl hl
  · exact Or.inr ⟨he, Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.zero_lt_one))⟩

theorem reflect (hb : j ∈ E) (h : lower E x i ≤ upper E x j) : x i.1.1 ≤ x j.1.2 := by
  by_contra! hn
  have he : hi E x j < lo E x i := Prod.Lex.toLex_lt_toLex.mpr (.inl hn)
  exact (not_lt_of_ge h) (rank_lt (in_hi x hb) he)

noncomputable def box (E : Finset Idx) (i : Idx) : Rect :=
  ((lower E Prod.fst i, lower E Prod.snd i), (upper E Prod.fst i, upper E Prod.snd i))

theorem box_inj : Set.InjOn (box E) (↑E : Set Idx) := by
  intro i ha j hb h
  exact lower_inj Prod.fst ha hb (congrArg (fun R : Rect => R.1.1) h)

theorem regular (h : ∀ i ∈ E, i.1.1 ≤ i.1.2)
    (le : ∀ a b : Pt, a ≤ b → x a ≤ x b)
    (l : ∀ i, x (box E i).1 = lower E x i)
    (u : ∀ i, x (box E i).2 = upper E x i) :
    AxisRegular (E.image (box E)) x := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R hR
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    rw [l,u]
    exact preserve x ha (le _ _ (h i ha))
  · intro R hR T hT he
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
    rw [l,l] at he
    exact congrArg _ (lower_inj x ha hb he)
  · intro R hR T hT he
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
    rw [u,u] at he
    exact congrArg _ (upper_inj x ha hb he)
  · intro R hR T hT
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
    rw [l,u]
    exact lower_ne_upper x ha hb

theorem preserves_le (ha : i ∈ E) (h : i.1.1 ≤ j.1.2) : (box E i).1 ≤ (box E j).2 :=
  ⟨(preserve Prod.fst ha h.1).le, (preserve Prod.snd ha h.2).le⟩

theorem reflects_le (hb : j ∈ E) (h : (box E i).1 ≤ (box E j).2) : i.1.1 ≤ j.1.2 :=
  ⟨reflect Prod.fst hb h.1, reflect Prod.snd hb h.2⟩

/-- Rectangles covering a given transformed point had a common point before
refinement. Take the coordinatewise largest lower endpoints. -/
theorem pull_depth (D : ℕ)
    (hd : ∀ p : Pt, (E.filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card ≤ D)
    (p : Pt) :
    ((E.image (box E)).filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D := by
  let U := E.filter (fun i => p ∈ Set.Icc (box E i).1 (box E i).2)
  have sub : (E.image (box E)).filter (fun R => p ∈ Set.Icc R.1 R.2) ⊆
      U.image (box E) := by
    intro R hr
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hp⟩)
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  by_cases hu : U.Nonempty
  · obtain ⟨a,ha,hx⟩ := U.exists_max_image (fun i => i.1.1.1) hu
    obtain ⟨b,hb,hy⟩ := U.exists_max_image (fun i => i.1.1.2) hu
    have pair (i : Idx) (hi : i ∈ U) (j : Idx) (hj : j ∈ U) : i.1.1 ≤ j.1.2 :=
      reflects_le (Finset.mem_filter.mp hj).1
        ((Finset.mem_filter.mp hi).2.1.trans (Finset.mem_filter.mp hj).2.2)
    refine le_trans (Finset.card_le_card ?_) (hd (a.1.1.1,b.1.1.2))
    intro i h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      ⟨hx i h,hy i h⟩, ⟨(pair a ha i h).1,(pair b hb i h).2⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hu]
    exact Nat.zero_le _

/-- Any disjoint subfamily of refined boxes lifts to equally many labelled
originals. This uses the other direction of endpoint preservation. -/
theorem pull_packing {K D : ℕ}
    (ho : ∀ i ∈ E, i.1.1 ≤ i.1.2)
    (h : ∃ G ⊆ E.image (box E), Separated G ∧ (E.image (box E)).card ≤ K * G.card * D) :
    ∃ I ⊆ E, (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (Set.Icc i.1.1 i.1.2) (Set.Icc j.1.1 j.1.2)) ∧ E.card ≤ K * I.card * D := by
  obtain ⟨G,hg,hsep,hc⟩ := h
  let I := E.filter fun i => box E i ∈ G
  have hI : I ⊆ E := Finset.filter_subset _ _
  have hback : G ⊆ I.image (box E) := by
    intro R hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hg hr)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hr⟩)
  have gle := (Finset.card_le_card hback).trans Finset.card_image_le
  rw [Finset.card_image_iff.mpr box_inj] at hc
  refine ⟨I,hI,?_,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gle))⟩
  intro i hi j hj hne
  have hdiff : box E i ≠ box E j :=
    fun he => hne (box_inj (hI hi) (hI hj) he)
  have hdis := hsep _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2 hdiff
  apply Set.disjoint_left.mpr
  intro p hp hq
  refine Set.disjoint_left.mp hdis (show (box E i).1 ⊔ (box E j).1 ∈
    Set.Icc (box E i).1 (box E i).2 from ?_) ?_
  · exact ⟨le_sup_left, sup_le (preserves_le (hI hi) (ho _ (hI hi)))
      (preserves_le (hI hj) (hq.1.trans hp.2))⟩
  · exact ⟨le_sup_right, sup_le (preserves_le (hI hi) (hp.1.trans hq.2))
      (preserves_le (hI hj) (ho _ (hI hj)))⟩

theorem pos_depth {D : ℕ} (hE : E.Nonempty)
    (ho : ∀ i ∈ E, i.1.1 ≤ i.1.2)
    (hd : ∀ p : Pt, (E.filter (fun i => p ∈ Set.Icc i.1.1 i.1.2)).card ≤ D) :
    1 ≤ D := by
  obtain ⟨i,hi⟩ := hE
  exact le_trans (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,le_rfl,ho i hi⟩⟩)
    (hd i.1.1)

theorem rank_le_reflect (hb : b ∈ T) (h : rank T a ≤ rank T b) : a ≤ b := by
  by_contra! hn
  exact (not_lt_of_ge h) (rank_lt hb hn)

theorem lower_order (hb : j ∈ E) (h : lower E x i ≤ lower E x j) :
    x i.1.1 ≤ x j.1.1 ∧ (x i.1.1 = x j.1.1 → label E i ≤ label E j) := by
  have he : lo E x i ≤ lo E x j := rank_le_reflect (in_lo x hb) h
  simp only [lo, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and,
    false_or] at he
  rcases he with hl|⟨eq,hle⟩
  · exact ⟨hl.le, fun heq => (hl.ne heq).elim⟩
  · exact ⟨eq.le,fun _ => hle⟩

theorem upper_order (hb : j ∈ E) (h : upper E x i ≤ upper E x j) :
    x i.1.2 ≤ x j.1.2 ∧ (x i.1.2 = x j.1.2 → label E i ≤ label E j) := by
  have he : hi E x i ≤ hi E x j := rank_le_reflect (in_hi x hb) h
  simp only [hi, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and,
    false_or] at he
  rcases he with hl|⟨eq,hle⟩
  · exact ⟨hl.le, fun heq => (hl.ne heq).elim⟩
  · exact ⟨eq.le,fun _ => hle⟩

/-- If the originals are equal, their starts and ends are both ordered by
the same copy label. Containment forces equality of those labels. -/
theorem anti_image (h : AntiOrig E) :
    ∀ R ∈ E.image (box E), ∀ T ∈ E.image (box E), R.1 ≤ T.1 → T.2 ≤ R.2 → R = T := by
  intro R hR T hT hl hu
  obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨j,hb,rfl⟩ := Finset.mem_image.mp hT
  have lx := lower_order Prod.fst hb (i := i) hl.1
  have ly := lower_order Prod.snd hb (i := i) hl.2
  have ux := upper_order Prod.fst ha (i := j) hu.1
  have uy := upper_order Prod.snd ha (i := j) hu.2
  have eq := h i ha j hb ⟨lx.1,ly.1⟩ ⟨ux.1,uy.1⟩
  exact congrArg _ (label_inj ha hb (le_antisymm (lx.2 (by rw [eq])) (ux.2 (by rw [eq]))))

end EndRank

end G76

namespace G76

def AntiBoxes (F : Finset Rect) : Prop :=
  ∀ R ∈ F, ∀ T ∈ F, R.1 ≤ T.1 → T.2 ≤ R.2 → R = T

/-- Every member admits a minimal member inside it. This also covers empty
families, since the selection is required to work only on the family. -/
theorem minimal_selector (F : Finset Rect) :
    ∃ f : Rect → Rect, (∀ R ∈ F, f R ∈ F ∧ R.1 ≤ (f R).1 ∧ (f R).2 ≤ R.2) ∧
      AntiBoxes (F.image f) := by
  classical
  let inside (R : Rect) := F.filter fun T => R.1 ≤ T.1 ∧ T.2 ≤ R.2
  have refl (R : Rect) (hR : R ∈ F) : R ∈ inside R :=
    Finset.mem_filter.mpr ⟨hR,le_rfl,le_rfl⟩
  have sub {R T : Rect} (hl : R.1 ≤ T.1) (hu : T.2 ≤ R.2) : inside T ⊆ inside R := by
    intro S hs
    obtain ⟨hF,h1,h2⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hF,hl.trans h1,h2.trans hu⟩
  have pick (R : Rect) (hR : R ∈ F) : ∃ T ∈ inside R, ∀ S ∈ inside R,
      (inside T).card ≤ (inside S).card :=
    (inside R).exists_min_image (fun T => (inside T).card) ⟨R,refl R hR⟩
  choose! f hf hmin using pick
  have prop (R : Rect) (hR : R ∈ F) : f R ∈ F ∧ R.1 ≤ (f R).1 ∧ (f R).2 ≤ R.2 :=
    Finset.mem_filter.mp (hf R hR)
  refine ⟨f,prop,?_⟩
  intro S hs T ht hl hu
  obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hr,ha,hb⟩ := prop R hR
  have hUR : f U ∈ inside R :=
    sub (ha.trans hl) (hu.trans hb) (refl _ (prop U hU).1)
  have he : inside (f U) = inside (f R) :=
    Finset.eq_of_subset_of_card_le (sub hl hu) (hmin R hR _ hUR)
  have hrev : f R ∈ inside (f U) := he.symm ▸ refl _ hr
  obtain ⟨-,hl',hu'⟩ := Finset.mem_filter.mp hrev
  exact Prod.ext (le_antisymm hl hl') (le_antisymm hu' hu)

/-- Push the weights to chosen minimal members. The total weight stays
constant and the mass above any given point can only decrease. -/
theorem reduce_control {K : ℕ}
    (h : ∀ (F : Finset Rect), (∀ R ∈ F, R.1 ≤ R.2) → AntiBoxes F →
      ∀ d : ℕ, AtMost F d → DepthAt F (K*d)) : DepthControl K := by
  classical
  intro F ho d hd v
  obtain ⟨f,hf,ha⟩ := minimal_selector F
  have hsub : F.image f ⊆ F := by
    intro S hs
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hs
    exact (hf R hR).1
  let w (T : Rect) := ∑ R ∈ F.filter (fun R => f R = T), v R
  have hmd : AtMost (F.image f) d :=
    fun G hg => hd G (hg.trans hsub)
  obtain ⟨p,hp⟩ := h (F.image f) (fun _ hR => ho _ (hsub hR)) ha d hmd w
  have total : (∑ T ∈ F.image f, w T) = ∑ R ∈ F, v R :=
    Finset.sum_fiberwise_of_maps_to (g := f) (fun _ hr => Finset.mem_image_of_mem f hr) v
  rw [total] at hp
  refine ⟨p,hp.trans (Nat.mul_le_mul_left _ ?_)⟩
  unfold w
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_le_sum_of_subset
  intro R hR
  obtain ⟨hr,hfr⟩ := Finset.mem_filter.mp hR
  obtain ⟨-,hpl,hpu⟩ := Finset.mem_filter.mp hfr
  obtain ⟨-,hl,hu⟩ := hf R hr
  exact Finset.mem_filter.mpr ⟨hr,hl.trans hpl,hpu.trans hu⟩

end G76

namespace G76

/-- The geometric packing property in the form of Proposition 4 of Zerbib v1.
The family is finite, has positive side lengths and distinct endpoints on
both axes, and no rectangle contains any other. -/
def CorePacking (K : ℕ) : Prop :=
  ∀ (F : Finset Rect) (D : ℕ), 1 ≤ D →
    AxisRegular F Prod.fst → AxisRegular F Prod.snd → AntiBoxes F →
    (∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) →
    ∃ G ⊆ F, Separated G ∧ F.card ≤ K * G.card * D

open EndRank in
theorem control_of_core {K : ℕ} (h : CorePacking K) : DepthControl K := by
  apply reduce_control
  intro F ho ha d hd v
  refine depth_weighted_local (K := K) F ?_ ho d hd v
  intro E D hf hE hD
  have hanti : AntiOrig E := fun i hi j hj => ha _ (hf i hi) _ (hf j hj)
  by_cases he : E.Nonempty
  · exact pull_packing hE (h _ D (pos_depth he hE hD)
      (regular Prod.fst hE (fun _ _ hh => hh.1) (fun _ => rfl) (fun _ => rfl))
      (regular Prod.snd hE (fun _ _ hh => hh.2) (fun _ => rfl) (fun _ => rfl))
      (anti_image hanti) (pull_depth D hD))
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅,Finset.empty_subset _,by simp,Nat.zero_le _⟩

end G76

/- ## 3. A direct bound for small depth -/

namespace G76

/- A directed covering of all intersections with outdegree at most b yields
a coloring with 2b+1 colors. Taking a heaviest class works for arbitrary
nonnegative integer weights. Loops and opposite arcs are harmless. -/

theorem sparse_coloring (F : Finset Rect) (ar : Rect → Rect → Prop) [DecidableRel ar]
    (b : ℕ) (hdeg : ∀ R ∈ F, (F.filter (ar R)).card ≤ b)
    (hor : ∀ R ∈ F, ∀ T ∈ F, R ≠ T →
      ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) → ar R T ∨ ar T R) :
    ∃ c : Rect → ℕ, (∀ R ∈ F, c R < 2*b+1) ∧
      ∀ R ∈ F, ∀ T ∈ F, R ≠ T → c R = c T →
        Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · have htot : (∑ R ∈ F, (F.filter (fun T => ar T R)).card) ≤ ∑ _R ∈ F, b := by
        calc
          _ = ∑ R ∈ F, (F.filter (ar R)).card :=
            (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
              (s := F) (t := F) ar).symm
          _ ≤ _ := Finset.sum_le_sum hdeg
      obtain ⟨R, hR, hin⟩ := Finset.exists_le_of_sum_le hn htot
      have hlt : F.erase R ⊂ F := Finset.erase_ssubset hR
      have hsub : F.erase R ⊆ F := Finset.erase_subset _ _
      have hdeg' : ∀ S ∈ F.erase R, ((F.erase R).filter (ar S)).card ≤ b := by
        intro S hS
        apply le_trans _ (hdeg S (hsub hS))
        exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      obtain ⟨c,hc,hsep⟩ := ih (F.erase R) hlt hdeg'
        (fun S hS T hT => hor S (hsub hS) T (hsub hT))
      let N := F.filter (ar R) ∪ F.filter (fun T => ar T R)
      have hsize : (N.image c).card < (Finset.range (2*b+1)).card := by
        rw [Finset.card_range]
        refine lt_of_le_of_lt (Finset.card_image_le.trans (Finset.card_union_le _ _)) ?_
        have hh := Nat.add_le_add (hdeg R hR) hin
        omega
      obtain ⟨j, hj, hjfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
      let c' := fun S : Rect => if S = R then j else c S
      have hlocal (S : Rect) (hS : S ∈ F) (hne : S ≠ R) (he : c' S = c' R) :
          Disjoint (Set.Icc R.1 R.2) (Set.Icc S.1 S.2) := by
        by_contra hd
        have hs : S ∈ N := by
          rcases hor R hR S hS hne.symm hd with h|h
          · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hS,h⟩))
          · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hS,h⟩))
        have hcs : c S = j := by simpa [c',hne] using he
        exact hjfree (Finset.mem_image.mpr ⟨S,hs,hcs⟩)
      refine ⟨c', ?_, ?_⟩
      · intro S hS
        by_cases he : S = R
        · simpa [c',he] using Finset.mem_range.mp hj
        · simpa [c',he] using hc S (Finset.mem_erase.mpr ⟨he,hS⟩)
      · intro S hS T hT hne he
        by_cases hs : S = R
        · subst S
          exact hlocal T hT hne.symm he.symm
        by_cases ht : T = R
        · subst T
          exact (hlocal S hS hne he).symm
        exact hsep S (Finset.mem_erase.mpr ⟨hs,hS⟩) T (Finset.mem_erase.mpr ⟨ht,hT⟩)
          hne (by simpa [c',hs,ht] using he)
    · exact ⟨fun _ => 0,fun R hR => (hn ⟨R,hR⟩).elim,fun R hR => (hn ⟨R,hR⟩).elim⟩

theorem sparse_packing_weighted (F : Finset Rect)
    (ar : Rect → Rect → Prop) [DecidableRel ar] (b : ℕ)
    (hdeg : ∀ R ∈ F, (F.filter (ar R)).card ≤ b)
    (hor : ∀ R ∈ F, ∀ T ∈ F, R ≠ T →
      ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) → ar R T ∨ ar T R)
    (w : Rect → ℕ) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R) ≤ (2*b+1)*(∑ R ∈ G, w R) := by
  obtain ⟨c,hc,hsep⟩ := sparse_coloring F ar b hdeg hor
  let colors := Finset.range (2*b+1)
  let total := fun i => ∑ R ∈ F.filter (fun R => c R = i), w R
  obtain ⟨i, -, hmax⟩ := colors.exists_max_image total
    (show colors.Nonempty from ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  refine ⟨F.filter (fun R => c R = i), Finset.filter_subset _ _, ?_, ?_⟩
  · intro R hR T hT hne
    obtain ⟨hr,hri⟩ := Finset.mem_filter.mp hR
    obtain ⟨ht,hti⟩ := Finset.mem_filter.mp hT
    exact hsep R hr T ht hne (hri.trans hti.symm)
  · have hmap (R : Rect) (hR : R ∈ F) : c R ∈ colors :=
      Finset.mem_range.mpr (hc R hR)
    calc
      _ = ∑ j ∈ colors, total j := (Finset.sum_fiberwise_of_maps_to hmap w).symm
      _ ≤ ∑ _j ∈ colors, total i := Finset.sum_le_sum hmax
      _ = (2*b+1)*total i := by simp [colors]

theorem sparse_packing (F : Finset Rect) (ar : Rect → Rect → Prop) [DecidableRel ar]
    (b : ℕ) (hdeg : ∀ R ∈ F, (F.filter (ar R)).card ≤ b)
    (hor : ∀ R ∈ F, ∀ T ∈ F, R ≠ T →
      ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) → ar R T ∨ ar T R) :
    ∃ G ⊆ F, Separated G ∧ F.card ≤ (2*b+1)*G.card := by
  obtain ⟨G,hg,hs,hc⟩ := sparse_packing_weighted F ar b hdeg hor (fun _ => 1)
  exact ⟨G,hg,hs,by simpa using hc⟩

end G76

/- A depth-D family can be split into D classes with only corner incidences.
Within a class, an intersection contains a corner of at least one member. -/

namespace G76

noncomputable def corners (R : Rect) : Finset Pt :=
  {R.1, R.2, (R.1.1,R.2.2), (R.2.1,R.1.2)}

lemma corners_le (R : Rect) : (corners R).card ≤ 4 := by
  unfold corners
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (Finset.card_singleton _).le

namespace Layers

/-- The rectangles strictly spanning R in the vertical direction at x. -/
noncomputable def above (F : Finset Rect) (R : Rect) (x : ℝ) : Finset Rect :=
  F.filter fun T => T.1.1 ≤ x ∧ x ≤ T.2.1 ∧ T.1.2 < R.1.2 ∧ R.2.2 < T.2.2

/-- Only finitely many subsets of F can be attained, despite the continuum
of x-values in the horizontal projection of R. -/
theorem maximum (F : Finset Rect) (R : Rect) (h : R.1.1 ≤ R.2.1) :
    ∃ x : ℝ, (R.1.1 ≤ x ∧ x ≤ R.2.1) ∧
      ∀ y : ℝ, R.1.1 ≤ y → y ≤ R.2.1 → (above F R y).card ≤ (above F R x).card := by
  classical
  let C := F.powerset.filter fun G =>
    ∃ x : ℝ, (R.1.1 ≤ x ∧ x ≤ R.2.1) ∧ G = above F R x
  have hc (x : ℝ) (a : R.1.1 ≤ x) (b : x ≤ R.2.1) : above F R x ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),x,⟨a,b⟩,rfl⟩
  obtain ⟨G,hG,hmax⟩ := C.exists_max_image Finset.card
    (show C.Nonempty from ⟨_,hc R.1.1 le_rfl h⟩)
  obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hG).2
  exact ⟨x,hx,fun y ha hb => hmax _ (hc y ha hb)⟩

/-- The count at x is strictly less than the depth because R itself is
missing from the counted family. -/
theorem below_depth {F : Finset Rect} {D : ℕ}
    (hD : ∀ p : Pt, (F.filter (fun S => p ∈ Set.Icc S.1 S.2)).card ≤ D)
    {R : Rect} (hR : R ∈ F) (hy : R.1.2 ≤ R.2.2) {x : ℝ}
    (hx : R.1.1 ≤ x ∧ x ≤ R.2.1) : (above F R x).card < D := by
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hD (x,R.1.2))
  constructor
  · intro T ht
    obtain ⟨hT,hl,hu,hb,ha⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hT,⟨hl,hb.le⟩,⟨hu,hy.trans ha.le⟩⟩
  · intro sub
    have hh : R ∈ above F R x :=
      sub (Finset.mem_filter.mpr ⟨hR,⟨hx.1,le_rfl⟩,⟨hx.2,hy⟩⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp hh).2.2.2.1

/-- If T starts to the left of R and they intersect without a corner
incidence, then R spans T vertically and is narrower. -/
theorem crossing {R T : Rect} {z : Pt}
    (hz : z ∈ Set.Icc R.1 R.2) (ht : z ∈ Set.Icc T.1 T.2)
    (hstart : T.1.1 ≤ R.1.1)
    (hr : ¬ ∃ p ∈ corners R, p ∈ Set.Icc T.1 T.2)
    (hq : ¬ ∃ p ∈ corners T, p ∈ Set.Icc R.1 R.2) :
    R.2.1 ≤ T.2.1 ∧ R.1.2 < T.1.2 ∧ T.2.2 < R.2.2 := by
  have hx := hz.1.1.trans ht.2.1
  have hb : R.1.2 < T.1.2 := by
    by_contra! h
    exact hr ⟨R.1, by simp [corners], ⟨hstart,h⟩, ⟨hx,hz.1.2.trans ht.2.2⟩⟩
  have hu : T.2.2 < R.2.2 := by
    by_contra! h
    exact hr ⟨(R.1.1,R.2.2), by simp [corners],
      ⟨hstart,ht.1.2.trans hz.2.2⟩, ⟨hx,h⟩⟩
  refine ⟨?_,hb,hu⟩
  by_contra! h
  exact hq ⟨T.2, by simp [corners], ⟨hx,hz.1.2.trans ht.2.2⟩, ⟨h.le,hu.le⟩⟩

/-- At a vertical crossing every rectangle counted for R is counted for T,
with at least the additional rectangle R. -/
theorem increase {F : Finset Rect} (x : Rect → ℝ)
    (hX : ∀ R ∈ F, R.1.1 ≤ x R ∧ x R ≤ R.2.1)
    (hM : ∀ R ∈ F, ∀ y : ℝ, R.1.1 ≤ y → y ≤ R.2.1 →
      (above F R y).card ≤ (above F R (x R)).card)
    {R T : Rect} (hR : R ∈ F) (hT : T ∈ F)
    (hl : T.1.1 ≤ R.1.1) (hu : R.2.1 ≤ T.2.1)
    (hb : R.1.2 < T.1.2) (ha : T.2.2 < R.2.2) :
    (above F R (x R)).card < (above F T (x T)).card := by
  obtain ⟨a,b⟩ := hX _ hR
  refine lt_of_lt_of_le (Finset.card_lt_card ?_)
    (hM _ hT (x R) (hl.trans a) (b.trans hu))
  constructor
  · intro S hs
    obtain ⟨hf,hs1,hs2,hs3,hs4⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hf,hs1,hs2,hs3.trans hb,ha.trans hs4⟩
  · intro sub
    have hh : R ∈ above F R (x R) := sub (Finset.mem_filter.mpr ⟨hR,a,b,hb,ha⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp hh).2.2.2.1

end Layers

open Layers in
lemma layer_colors {F : Finset Rect} {D : ℕ} (hx : AxisRegular F Prod.fst)
    (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ c : Rect → ℕ, (∀ R ∈ F, c R < D) ∧
      ∀ R ∈ F, ∀ T ∈ F, c R = c T →
        ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) →
        (∃ p ∈ corners R, p ∈ Set.Icc T.1 T.2) ∨
        (∃ p ∈ corners T, p ∈ Set.Icc R.1 R.2) := by
  classical
  choose! x hX hM using fun R (hR : R ∈ F) => Layers.maximum F R (hx.1 R hR).le
  refine ⟨fun R => (above F R (x R)).card, ?_, ?_⟩
  · exact fun R hR => below_depth hD hR (hy.1 _ hR).le (hX _ hR)
  · intro R hR T hT he hn
    obtain ⟨z,hz,ht⟩ := Set.not_disjoint_iff.mp hn
    by_contra h
    obtain ⟨hr,hq⟩ := not_or.mp h
    rcases le_total T.1.1 R.1.1 with hl|hl
    · obtain ⟨hu,hb,ha⟩ := crossing hz ht hl hr hq
      exact (increase x hX hM hR hT hl hu hb ha).ne he
    · obtain ⟨hu,hb,ha⟩ := crossing ht hz hl hq hr
      exact (increase x hX hM hT hR hl hu hb ha).ne he.symm

end G76

namespace G76

/- A corner-free intersection is a crossing, so within a single layer all
intersections have a directed witness among the four corners of one member.
The depth bound controls the number of witnesses used by every rectangle. -/

def cornerArc (R T : Rect) : Prop := ∃ p ∈ corners R, p ∈ Set.Icc T.1 T.2

open scoped Classical in
theorem corner_degree {F : Finset Rect} {D : ℕ}
    (hD : ∀ p : Pt, (F.filter (fun T => p ∈ Set.Icc T.1 T.2)).card ≤ D)
    (R : Rect) : (F.filter (cornerArc R)).card ≤ 4 * D := by
  let atPt := fun p : Pt => F.filter (fun T => p ∈ Set.Icc T.1 T.2)
  have sub : F.filter (cornerArc R) ⊆ (corners R).biUnion atPt := by
    intro T hT
    obtain ⟨hF,p,hp,hmem⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hF,hmem⟩⟩
  exact (Finset.card_le_card sub).trans
    ((Finset.card_biUnion_le_card_mul _ _ D (fun p _ => hD p)).trans
      (Nat.mul_le_mul_right D (corners_le R)))

theorem quadratic_weighted {F : Finset Rect} {D : ℕ} (hx : AxisRegular F Prod.fst)
    (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D)
    (w : Rect → ℕ) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R) ≤ (8*D+1) * (∑ R ∈ G, w R) * D := by
  classical
  obtain ⟨c,hc,hsep⟩ := layer_colors hx hy hD
  by_cases hn : F.Nonempty
  · obtain ⟨R,hR⟩ := hn
    let total := fun j : ℕ => ∑ T ∈ F.filter (fun T => c T = j), w T
    have hmap (T : Rect) (ht : T ∈ F) : c T ∈ Finset.range D :=
      Finset.mem_range.mpr (hc T ht)
    obtain ⟨i,_,hmax⟩ := (Finset.range D).exists_max_image total
      ⟨c R,hmap R hR⟩
    let B := F.filter (fun T => c T = i)
    have hb : B ⊆ F := Finset.filter_subset _ _
    have ht : (∑ T ∈ F, w T) ≤ total i * D := by
      calc
        _ = ∑ j ∈ Finset.range D, total j := (Finset.sum_fiberwise_of_maps_to hmap w).symm
        _ ≤ ∑ _j ∈ Finset.range D, total i := Finset.sum_le_sum hmax
        _ = _ := by simp [Nat.mul_comm]
    have hbd (p : Pt) : (B.filter (fun T => p ∈ Set.Icc T.1 T.2)).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hb)).trans (hD p)
    have hor : ∀ S ∈ B, ∀ T ∈ B, S ≠ T →
        ¬Disjoint (Set.Icc S.1 S.2) (Set.Icc T.1 T.2) → cornerArc S T ∨ cornerArc T S := by
      intro S hs T hq _
      exact hsep S (hb hs) T (hb hq)
        ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hq).2.symm)
    obtain ⟨G,hg,hs,hcost⟩ := sparse_packing_weighted B cornerArc (4*D)
      (fun T _ => corner_degree hbd T) hor w
    rw [← Nat.mul_assoc 2 4 D] at hcost
    exact ⟨G,hg.trans hb,hs,ht.trans (Nat.mul_le_mul_right _ hcost)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,Finset.empty_subset _,by simp [Separated],by simp⟩

theorem quadratic_core {F : Finset Rect} {D : ℕ} (hx : AxisRegular F Prod.fst)
    (hy : AxisRegular F Prod.snd)
    (hD : ∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) :
    ∃ G ⊆ F, Separated G ∧ F.card ≤ (8*D+1) * G.card * D := by
  obtain ⟨G,hg,hs,hc⟩ := quadratic_weighted hx hy hD (fun _ => 1)
  exact ⟨G,hg,hs,by simpa using hc⟩

end G76

/- ## 4. Extraction of a disjoint family by summing energies -/

/- A deterministic extraction of a packing from the ordered-pair energy.
Self-intersections are included, so every rectangle must be nonempty. -/
namespace G76
open scoped Classical

namespace GreedyEnergy

private def adj (R T : Rect) : Prop :=
  ¬ Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)

private noncomputable def deg (w : Rect → ℝ) (F : Finset Rect) (R : Rect) : ℝ :=
  ∑ T ∈ F.filter (adj R), w T

private noncomputable def E (w : Rect → ℝ) (F : Finset Rect) : ℝ :=
  ∑ R ∈ F, w R * deg w F R

/-- The Cauchy step with one additional block of mass m. -/
private theorem extend_square (m s e : ℝ) (k : ℕ) (he : 0 ≤ e)
    (hs : s^2 ≤ (k : ℝ)*e) :
    (m+s)^2 ≤ ((k : ℝ)+1)*(m^2+e) := by
  have hc : 2*m*s ≤ (k : ℝ)*m^2 + e := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) k) with h | h
    · rw [← h, zero_mul] at hs ⊢
      have hz : s = 0 := by nlinarith [sq_nonneg s]
      simpa [hz] using he
    · apply le_of_mul_le_mul_left _ h
      nlinarith [sq_nonneg ((k : ℝ)*m-s)]
  linarith only [hc, hs]

private theorem energy_nonneg {w : Rect → ℝ} {F : Finset Rect}
    (hw : ∀ R ∈ F, 0 ≤ w R) : 0 ≤ E w F :=
  Finset.sum_nonneg (fun R hR => mul_nonneg (hw R hR)
    (Finset.sum_nonneg (fun T hT => hw T (Finset.mem_filter.mp hT).1)))

/-- Choose a rectangle of minimum closed neighborhood mass m. Removing its
neighborhood drops the ordered-pair energy by at least m squared, because
each removed row has neighborhood mass at least m. -/
private theorem greedy (w : Rect → ℝ) (F : Finset Rect)
    (ho : ∀ R ∈ F, R.1 ≤ R.2) (hw : ∀ R ∈ F, 0 ≤ w R) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R)^2 ≤ (G.card : ℝ) * E w F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hne : F.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Finset.empty_subset _, by simp [Separated], by simp⟩
    obtain ⟨R,hR,hmin⟩ := F.exists_min_image (deg w F) hne
    let L := F.filter (adj R)
    let H := F.filter (fun T => ¬ adj R T)
    have hsub : H ⊆ F := Finset.filter_subset _ _
    have hsep (T : Rect) (ht : T ∈ H) :
        Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) :=
      not_not.mp (Finset.mem_filter.mp ht).2
    have hrh : R ∉ H := by
      intro hr
      have hp : R.1 ∈ Set.Icc R.1 R.2 := ⟨le_rfl,ho R hR⟩
      exact Set.disjoint_left.mp (hsep R hr) hp hp
    have hlt : H ⊂ F :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hrh (he.symm ▸ hR)⟩
    have hwh : ∀ T ∈ H, 0 ≤ w T := fun T ht => hw T (hsub ht)
    obtain ⟨G, hg, hs, hb⟩ := ih H hlt (fun T ht => ho T (hsub ht)) hwh
    have hrg : R ∉ G := fun h => hrh (hg h)
    refine ⟨insert R G, Finset.insert_subset hR (hg.trans hsub), ?_, ?_⟩
    · intro S hS T hT hdiff
      rcases Finset.mem_insert.mp hS with rfl|hsg
      · rcases Finset.mem_insert.mp hT with rfl|htg
        · exact (hdiff rfl).elim
        · exact hsep T (hg htg)
      · rcases Finset.mem_insert.mp hT with rfl|htg
        · exact (hsep S (hg hsg)).symm
        · exact hs S hsg T htg hdiff
    · have drop : (deg w F R)^2 + E w H ≤ E w F := by
        have hL : (deg w F R)^2 ≤ ∑ T ∈ L, w T * deg w F T := by
          rw [pow_two]
          calc
            _ = ∑ T ∈ L, w T * deg w F R := Finset.sum_mul _ _ _
            _ ≤ _ := Finset.sum_le_sum fun T ht =>
              mul_le_mul_of_nonneg_left (hmin T (Finset.mem_filter.mp ht).1)
                (hw T (Finset.mem_filter.mp ht).1)
        have hH : E w H ≤ ∑ T ∈ H, w T * deg w F T := by
          apply Finset.sum_le_sum
          intro T ht
          apply mul_le_mul_of_nonneg_left _ (hwh T ht)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
          exact fun U hu _ => hw U (Finset.mem_filter.mp hu).1
        exact (add_le_add hL hH).trans_eq
          (Finset.sum_filter_add_sum_filter_not F (adj R) (fun T => w T * deg w F T))
      rw [Finset.card_insert_of_notMem hrg, Nat.cast_add, Nat.cast_one,
        ← Finset.sum_filter_add_sum_filter_not F (adj R) w]
      exact (extend_square (deg w F R) _ _ G.card (energy_nonneg hwh) hb).trans
        (mul_le_mul_of_nonneg_left drop (by positivity))

private theorem expand_energy (F : Finset Rect) (w : Rect → ℝ) :
    E w F = ∑ R ∈ F, ∑ T ∈ F,
      (if ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) then w R * w T else 0) := by
  apply Finset.sum_congr rfl
  intro R _
  unfold deg
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) <;> simp [adj, h]

end GreedyEnergy

/-- Weighted independence inequality for nonempty closed rectangles.
The energy sums over *ordered* pairs, including the diagonal. -/
theorem energy_square (F : Finset Rect) (w : Rect → ℝ)
    (ho : ∀ R ∈ F, R.1 ≤ R.2) (hw : ∀ R ∈ F, 0 ≤ w R) :
    ∃ G ⊆ F, Separated G ∧ (∑ R ∈ F, w R)^2 ≤ (G.card : ℝ) *
      (∑ R ∈ F, ∑ T ∈ F,
        (if ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) then w R * w T else 0)) := by
  rw [← GreedyEnergy.expand_energy]
  exact GreedyEnergy.greedy w F ho hw

end G76

/- Replace the final probabilistic extraction by a finite sum over
the two signs, three residues and 10D integer times per sign. -/
namespace G76
open scoped Classical

noncomputable def orderedEnergy (F : Finset Rect) (w : Rect → ℝ) : ℝ :=
  ∑ R ∈ F, ∑ T ∈ F,
    (if ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) then w R * w T else 0)

/-- Each rectangle has total mass 5 over the grid. Ordered pairs including
the diagonal have total energy at most (2 * 504 + 1) * 5 per rectangle
on average. Existence of these profiles is a geometric hypothesis. -/
def GridBound (F : Finset Rect) (D : ℕ) : Prop :=
  ∃ w : Fin (60*D) → Rect → ℝ,
    (∀ i, ∀ R ∈ F, 0 ≤ w i R) ∧
    (∀ R ∈ F, ∑ i, w i R = 5) ∧
    (∑ i, orderedEnergy F (w i)) ≤ 5045 * F.card

theorem grid_packing {F : Finset Rect} {D : ℕ} (ho : ∀ R ∈ F, R.1 ≤ R.2)
    (hp : GridBound F D) : ∃ G ⊆ F, Separated G ∧ F.card ≤ 12108 * G.card * D := by
  obtain ⟨w,hw,hm,hb⟩ := hp
  let Gs := F.powerset.filter Separated
  have hne : Gs.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Separated]⟩⟩
  obtain ⟨G,hG,hmax⟩ := Gs.exists_max_image Finset.card hne
  obtain ⟨hg,hd⟩ := Finset.mem_filter.mp hG
  refine ⟨G,Finset.mem_powerset.mp hg,hd,?_⟩
  by_cases he : F.card = 0
  · rw [he]; exact Nat.zero_le _
  let s (i : Fin (60*D)) := ∑ R ∈ F, w i R
  have total : ∑ i, s i = 5 * (F.card : ℝ) := by
    unfold s
    rw [Finset.sum_comm, Finset.sum_congr (s₂ := F) rfl hm]
    simp [mul_comm]
  have hi (i : Fin (60*D)) : (s i)^2 ≤ (G.card : ℝ) * orderedEnergy F (w i) := by
    obtain ⟨T,ht,hs,hh⟩ := energy_square F (w i) ho (hw i)
    have hc : (T.card : ℝ) ≤ G.card := Nat.cast_le.mpr
      (hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,hs⟩))
    have hnn : 0 ≤ orderedEnergy F (w i) := by
      apply Finset.sum_nonneg
      intro R hR
      apply Finset.sum_nonneg
      intro T hT
      split
      · exact mul_nonneg (hw i R hR) (hw i T hT)
      · exact le_rfl
    exact hh.trans (mul_le_mul_of_nonneg_right hc hnn)
  have hsq : (∑ i, (s i)^2) ≤ (G.card : ℝ) * (5045 * F.card) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg G.card))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hi i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) s
  simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, total] at hcs
  have h := hcs.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hfp : (0:ℝ) < F.card := by exact_mod_cast (Nat.pos_of_ne_zero he)
  have result : (F.card:ℝ) ≤ 12108 * G.card * D := by
    apply le_of_mul_le_mul_right _ hfp
    push_cast at h
    linarith
  exact_mod_cast result

/-- A sufficient geometric estimate for the improved constant. -/
def GridEstimate : Prop :=
  ∀ (F : Finset Rect) (D : ℕ), 1514 ≤ D →
    AxisRegular F Prod.fst → AxisRegular F Prod.snd → AntiBoxes F →
    (∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) → GridBound F D

end G76

/- Expanding the ordered energy into pairs of mass contributions.
This identity includes the diagonal and does not need sign assumptions. -/
namespace G76
open scoped Classical

noncomputable def fiberMass {ι : Type} (P : Finset ι) (r : ι → Rect)
    (x : ι → ℝ) (R : Rect) : ℝ :=
  ∑ i ∈ P.filter (fun i => r i = R), x i

theorem expand_ordered {ι : Type} (F : Finset Rect) (P : Finset ι) (r : ι → Rect)
    (x : ι → ℝ) (hr : ∀ i ∈ P, r i ∈ F) :
    orderedEnergy F (fiberMass P r x) =
      ∑ i ∈ P, ∑ j ∈ P,
        (if ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r j).1 (r j).2)
          then x i * x j else 0) := by
  unfold orderedEnergy
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to hr]
  apply Finset.sum_congr rfl
  intro R _
  let e (i j : ι) : ℝ :=
    if ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r j).1 (r j).2)
    then x i * x j else 0
  have h (i : ι) : ∑ j ∈ P, e i j =
      ∑ T ∈ F, ∑ j ∈ P.filter (fun j => r j = T), e i j :=
    (Finset.sum_fiberwise_of_maps_to hr (e i)).symm
  change _ = ∑ i ∈ P.filter (fun i => r i = R), ∑ j ∈ P, e i j
  conv_rhs =>
    arg 2
    ext i
    rw [h i]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hi : ¬Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)
  · rw [if_pos hi, fiberMass, fiberMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hh
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hk
    unfold e
    rw [(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hk).2, if_pos hi]
  · rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro i hh
    apply Finset.sum_eq_zero
    intro j hk
    unfold e
    rw [(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hk).2, if_neg hi]

end G76

/- Total mass and pairwise overlap of uniform loads on a finite time grid. -/
namespace G76
open scoped Classical

noncomputable def slotLoad {ι : Type} (_P : Finset ι) {D : ℕ}
    (W : ι → ℕ) (a : ι → ℝ) (slot : ι → Finset (Fin (60 * D)))
    (t : Fin (60 * D)) (i : ι) : ℝ :=
  if t ∈ slot i then a i / W i else 0

variable {ι : Type} (P : Finset ι) {D : ℕ} (W : ι → ℕ) (a : ι → ℝ)
  (slot : ι → Finset (Fin (60 * D)))

theorem slot_mass (hw : ∀ i ∈ P, 0 < W i)
    (hs : ∀ i ∈ P, (slot i).card = 5 * W i) :
    ∀ i ∈ P, (∑ t, slotLoad P W a slot t i) = 5 * a i := by
  intro i hi
  have hn : (W i : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hw i hi)
  have hset : (Finset.univ.filter (fun t => t ∈ slot i)) = slot i := by
    ext t
    simp
  unfold slotLoad
  rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, hs i hi]
  push_cast
  field_simp

theorem slot_pair (hw : ∀ i ∈ P, 0 < W i) (ha : ∀ i ∈ P, 0 ≤ a i)
    (hs : ∀ i ∈ P, (slot i).card = 5 * W i) :
    ∀ i ∈ P, ∀ j ∈ P, (∑ t, slotLoad P W a slot t i * slotLoad P W a slot t j) ≤
      if ¬Disjoint (slot i) (slot j) then 5 * (a i * a j / (max (W i) (W j) : ℕ)) else 0 := by
  intro i hi j hj
  have point (k : ι) (hk : k ∈ P) (t : Fin (60 * D)) :
      0 ≤ slotLoad P W a slot t k ∧ slotLoad P W a slot t k ≤ a k / W k := by
    have nn := div_nonneg (ha k hk) (Nat.cast_nonneg (W k) : (0 : ℝ) ≤ W k)
    unfold slotLoad
    split <;> simp [nn]
  have bound (k : ι) (hk : k ∈ P) (l : ι) (hl : l ∈ P) :
      (∑ t, slotLoad P W a slot t k * slotLoad P W a slot t l) ≤
        5 * (a k * a l / W k) := by
    calc
      _ ≤ ∑ t, (a k / W k) * slotLoad P W a slot t l :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (point k hk t).2 (point l hl t).1
      _ = (a k / W k) * (5 * a l) := by
        rw [← Finset.mul_sum, slot_mass P W a slot hw hs l hl]
      _ = _ := by ring
  by_cases hd : Disjoint (slot i) (slot j)
  · rw [if_neg (not_not.mpr hd)]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro t _
    by_cases hti : t ∈ slot i
    · have htj : t ∉ slot j := fun h => Finset.disjoint_left.mp hd hti h
      simp [slotLoad, htj]
    · simp [slotLoad, hti]
  · rw [if_pos hd]
    rcases le_total (W i) (W j) with h | h
    · rw [max_eq_right h]
      simpa only [mul_comm] using bound j hj i hi
    · rw [max_eq_left h]
      exact bound i hi j hj

end G76

namespace G76

namespace Window

/-- The two orientations have three blocks each. -/
def block (e : Bool) (j : ℕ) : ℕ := (if e then 0 else 3) + j

def offset (D : ℕ) (e : Bool) (j l W : ℕ) : ℕ :=
  block e j * (10*D) + (if e then 8*l else 8*(D-l)) + 2*W

lemma within {D : ℕ} (e : Bool) (j : ℕ) {l W : ℕ} (hl : l < D) (hw : 4*W ≤ D) :
    block e j * (10*D) ≤ offset D e j l W ∧
    offset D e j l W + 5*W ≤ (block e j + 1) * (10*D) := by
  unfold offset
  rw [Nat.add_mul, one_mul]
  split <;> omega

lemma fits {D : ℕ} (e : Bool) {j l W : ℕ} (hj : j < 3) (hl : l < D) (hw : 4*W ≤ D) :
    offset D e j l W + 5*W ≤ 60*D := by
  have h : block e j + 1 ≤ 6 := by unfold block; split <;> omega
  calc
    _ ≤ (block e j + 1) * (10*D) := (within e j hl hw).2
    _ ≤ 6 * (10*D) := Nat.mul_le_mul_right _ h
    _ = _ := by omega

end Window
open Window

/-- The half-open interval of five times the width, in a block of length 10D. -/
noncomputable def windows (D : ℕ) (e : Bool) (j l W : ℕ) : Finset (Fin (60*D)) :=
  Finset.univ.filter (fun i => offset D e j l W ≤ i.val ∧ i.val < offset D e j l W + 5*W)

theorem window_size {D : ℕ} (e : Bool) {j l W : ℕ} (hj : j < 3) (hl : l < D)
    (hw : 4*W ≤ D) : (windows D e j l W).card = 5*W := by
  let a := offset D e j l W
  have fit : a + 5*W ≤ 60*D := fits e hj hl hw
  let g (x : ℕ) (hx : x ∈ Finset.range (5*W)) : Fin (60*D) :=
    ⟨a+x, by have := Finset.mem_range.mp hx; omega⟩
  rw [← Finset.card_range (5*W)]
  symm
  refine Finset.card_bij g ?_ ?_ ?_
  · intro x hx
    have := Finset.mem_range.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change a ≤ a+x ∧ a+x < a+5*W
    omega
  · intro x hx y hy he
    exact Nat.add_left_cancel (show a+x=a+y from congrArg Fin.val he)
  · intro i hi
    have ha : a ≤ i.val ∧ i.val < a+5*W := (Finset.mem_filter.mp hi).2
    refine ⟨i.val - a, Finset.mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    change a + (i.val - a) = i.val
    omega

theorem window_meet {D : ℕ} {e f : Bool} {j k l m W w : ℕ} (hj : j < 3) (hk : k < 3)
    (hl : l < D) (hm : m < D) (hW : 4*W ≤ D) (hw : 4*w ≤ D)
    (hi : ¬Disjoint (windows D e j l W) (windows D f k m w)) :
    e = f ∧ j = k ∧ ((W = w → l < m+W ∧ m < l+W) ∧
      (8*w ≤ W → if e then 64*l+9*W ≤ 64*m ∧ 8*m < 8*l+7*W
                       else 64*m+9*W ≤ 64*l ∧ 8*l < 8*m+7*W)) := by
  obtain ⟨i, h₁, h₂⟩ := Finset.not_disjoint_iff.mp hi
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp h₁).2
  obtain ⟨c,d⟩ := (Finset.mem_filter.mp h₂).2
  have eq : block e j = block f k := by
    obtain ⟨u,v⟩ := within e j hl hW
    obtain ⟨y,z⟩ := within f k hm hw
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have := Nat.mul_le_mul_right (10*D) (show block e j + 1 ≤ block f k from h)
      omega
    · have := Nat.mul_le_mul_right (10*D) (show block f k + 1 ≤ block e j from h)
      omega
  have he : e=f ∧ j=k := by
    cases e <;> cases f <;> norm_num [block] at eq ⊢ <;> omega
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨rfl, rfl, ?_⟩
  cases e <;> simp only [offset, Bool.false_eq_true, if_false, if_true] at a b c d ⊢ <;>
    constructor <;> intro h <;> constructor <;> omega

end G76

namespace G76
open scoped Classical

/-- The two signs use opposite orientations on the time axis. -/
def inBand (e : Bool) (l m W : ℕ) : Prop :=
  if e then 64*l+9*W ≤ 64*m ∧ 8*m < 8*l+7*W
  else 64*m+9*W ≤ 64*l ∧ 8*l < 8*m+7*W

/-- Conditions forced by overlapping time slots, sorted by the larger width.
The equal-scale case imposes the label window in both directions. -/
def compatible {ι : Type} (e : ι → Bool) (j l W : ι → ℕ) (i k : ι) : Prop :=
  e i = e k ∧ j i = j k ∧
    ((W i = W k ∧ l i < l k + W i ∧ l k < l i + W i) ∨
     (8 * W k ≤ W i ∧ inBand (e i) (l i) (l k) (W i)) ∨
     (8 * W i ≤ W k ∧ inBand (e k) (l k) (l i) (W k)))

noncomputable def pairCharge {ι : Type} (r : ι → Rect) (W : ι → ℕ)
    (a : ι → ℝ) (ok : ι → ι → Prop) (i k : ι) : ℝ :=
  if ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r k).1 (r k).2) ∧ ok i k
  then a i * a k / (max (W i) (W k) : ℕ) else 0

/-- A combinatorial hypothesis without random events, integration or a
packing conclusion. Each rectangle distributes unit mass over portions.
For each pair the product is charged only when its geometry and labels permit it. -/
def PortionEstimate : Prop :=
  ∀ (F : Finset Rect) (D : ℕ), 1514 ≤ D →
    AxisRegular F Prod.fst → AxisRegular F Prod.snd → AntiBoxes F →
    (∀ p : Pt, (F.filter (fun R => p ∈ Set.Icc R.1 R.2)).card ≤ D) →
    ∃ (P : Finset ℕ) (r : ℕ → Rect) (W : ℕ → ℕ) (a : ℕ → ℝ)
      (e : ℕ → Bool) (j l : ℕ → ℕ),
      (∀ i ∈ P, r i ∈ F) ∧ (∀ i ∈ P, 0 < W i) ∧
      (∀ i ∈ P, 4 * W i ≤ D) ∧ (∀ i ∈ P, 0 ≤ a i) ∧
      (∀ i ∈ P, j i < 3) ∧ (∀ i ∈ P, l i < D) ∧
      (∀ R ∈ F, fiberMass P r a R = 1) ∧
      (∀ i ∈ P, ∀ k ∈ P, j i = j k → W i = W k ∨ 8*W k ≤ W i ∨ 8*W i ≤ W k) ∧
      (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a (compatible e j l W) i k) ≤ 1009 * F.card

theorem profile_from_slots {ι : Type} (F : Finset Rect) (P : Finset ι) {D : ℕ}
    (r : ι → Rect) (W : ι → ℕ) (a : ι → ℝ) (ok : ι → ι → Prop)
    (slot : ι → Finset (Fin (60 * D)))
    (hr : ∀ i ∈ P, r i ∈ F) (hw : ∀ i ∈ P, 0 < W i) (ha : ∀ i ∈ P, 0 ≤ a i)
    (hm : ∀ R ∈ F, fiberMass P r a R = 1)
    (hs : ∀ i ∈ P, (slot i).card = 5 * W i)
    (hok : ∀ i ∈ P, ∀ k ∈ P, ¬Disjoint (slot i) (slot k) → ok i k)
    (hc : (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a ok i k) ≤ 1009 * F.card) :
    GridBound F D := by
  let x := slotLoad P W a slot
  refine ⟨fun t => fiberMass P r (x t),?_,?_,?_⟩
  · intro t R _
    apply Finset.sum_nonneg
    intro i hi
    have hn := ha i (Finset.mem_filter.mp hi).1
    unfold x slotLoad
    split
    · exact div_nonneg hn (Nat.cast_nonneg _)
    · exact le_rfl
  · intro R hR
    unfold fiberMass
    rw [Finset.sum_comm]
    calc
      _ = ∑ i ∈ P.filter (fun i => r i = R), 5 * a i :=
        Finset.sum_congr rfl (fun i hi => slot_mass P W a slot hw hs i (Finset.mem_filter.mp hi).1)
      _ = 5 * fiberMass P r a R := (Finset.mul_sum ..).symm
      _ = 5 := by rw [hm R hR,mul_one]
  · have hu : 5 * (∑ i ∈ P, ∑ k ∈ P, pairCharge r W a ok i k) ≤
        5045 * (F.card:ℝ) := by linarith
    apply le_trans _ hu
    simp only [expand_ordered F P r _ hr]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    by_cases h : ¬Disjoint (Set.Icc (r i).1 (r i).2) (Set.Icc (r k).1 (r k).2)
    · simp only [pairCharge, h, not_false_eq_true, true_and, ite_true]
      refine (slot_pair P W a slot hw ha hs i hi k hk).trans ?_
      by_cases ho : ok i k
      · rw [if_pos ho]
        split
        · exact le_rfl
        · have hi' := ha i hi
          have hk' := ha k hk
          positivity
      · rw [if_neg ho, if_neg (fun hz => ho (hok i hi k hk hz)), mul_zero]
    · simp [h,pairCharge]

end G76

/- ## 5. Sampling, integer multicovers and rounding -/

/- Deterministic counting estimate after retaining many four-point certificates. -/
namespace G76

namespace FineNum

private theorem exp1675_lower : (18225000 : ℝ) ≤ Real.exp (67/4) := by
  have he : (2718:ℝ)/1000 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hh : (18225000 : ℝ)^4 < Real.exp (67/4)^4 := by
    calc
      _ < ((2718:ℝ)/1000)^67 := by norm_num
      _ ≤ (Real.exp 1)^67 := pow_le_pow_left₀ (by norm_num) he _
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  by_contra! hl
  exact hh.not_ge (pow_le_pow_left₀ (Real.exp_pos _).le hl.le _)

private theorem amplified_codes {n j t : ℕ}
    (h : 3 * (n:ℝ) ≤ j * (Real.exp (67/4) * t)) :
    (n.choose j : ℝ) * 3^j ≤ Real.exp ((j:ℝ) * (71/4)) * (t:ℝ)^j := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  calc
    (n.choose j : ℝ) * 3^j ≤ ((n:ℝ)^j / j.factorial) * 3^j :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j n) (by positivity)
    _ = (3 * (n:ℝ))^j / j.factorial := by rw [mul_pow]; ring
    _ ≤ ((j:ℝ) * (Real.exp (67/4) * t))^j / j.factorial := by gcongr
    _ = ((j:ℝ)^j / j.factorial) * ((Real.exp (67/4))^j * (t:ℝ)^j) := by
      rw [mul_pow, mul_pow]; ring
    _ ≤ Real.exp j * ((Real.exp (67/4))^j * (t:ℝ)^j) :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ hj _) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      ring

private theorem amplified_miss {n b : ℕ} (m : ℕ) (hn : 0 < n) (hb : b ≤ n) :
    ((n-b:ℕ):ℝ)^m ≤ Real.exp ((m:ℝ) * -((b:ℝ)/n)) * (n:ℝ)^m := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_nat_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  calc
    ((n-b:ℕ):ℝ) = (1 - (b:ℝ) / n) * n := by
      rw [Nat.cast_sub hb, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    _ ≤ Real.exp (-((b:ℝ) / n)) * n :=
      mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) hp.le

private theorem quotient_gap (a b q : ℕ) (hb : 0 < b) (hq : q = a/b) :
    a < b * (q+1) := by
  rw [hq, Nat.mul_add, Nat.mul_one]
  have := Nat.mod_add_div a b
  have := Nat.mod_lt a hb
  omega

theorem amplified_lt (n k s t m : ℕ) (hk : 10000 ≤ k) (hn : k ≤ n)
    (hs : s = n/(300000*k)+1) (ht : t = k/80) (hm : m = 75*n/k + 1)
    (hcap : (k-4*t)*s ≤ n) :
    n.choose (4*s) * 3^(4*s) * (n - (k-4*t)*s)^m < n^m * (t^4)^s := by
  have hk' : 0 < k := by omega
  have hn' : 0 < n := by omega
  have hpos : (0:ℝ) < n := by exact_mod_cast hn'
  have hsp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by rw [hs]; exact Nat.succ_pos _)
  have htp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hcode : 3 * (n:ℝ) ≤ ((4*s:ℕ):ℝ) * (Real.exp (67/4) * t) := by
    have hu : n < 300000*k*s := by
      rw [hs]
      exact quotient_gap _ _ _ (by positivity) rfl
    have hu' : (n:ℝ) < 300000*k*s := by exact_mod_cast hu
    have h81 : (k:ℝ) ≤ 81 * t := by exact_mod_cast (show k ≤ 81*t by omega)
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right exp1675_lower htp.le) (by positivity))
    linarith [mul_le_mul_of_nonneg_right h81 hsp.le]
  have hratio : 71 * (n:ℝ) < (m:ℝ) * ((k-4*t:ℕ):ℝ) := by
    have hq : 75 * n < k * m := by
      rw [hm]
      exact quotient_gap _ _ _ hk' rfl
    have ht' : 19*k ≤ 20*(k-4*t) := by omega
    have hmul := Nat.mul_le_mul_left m ht'
    rw [show m * (19*k) = 19*(k*m) by ring,
      show m * (20*(k-4*t)) = 20*(m*(k-4*t)) by ring] at hmul
    exact_mod_cast (show 71*n < m*(k-4*t) by omega)
  have hneg : ((4*s:ℕ):ℝ) * (71/4) + (m:ℝ) * -((((k-4*t)*s:ℕ):ℝ)/n) < 0 := by
    push_cast
    field_simp
    linarith [mul_lt_mul_of_pos_right hratio hsp]
  have hlt : (n.choose (4*s):ℝ) * 3^(4*s) * ((n - (k-4*t)*s:ℕ):ℝ)^m <
      (n:ℝ)^m * ((t:ℝ)^4)^s := by
    calc
      _ ≤ (Real.exp (((4*s:ℕ):ℝ) * (71/4)) * (t:ℝ)^(4*s)) *
          (Real.exp ((m:ℝ) * -((((k-4*t)*s:ℕ):ℝ)/n)) * (n:ℝ)^m) :=
        mul_le_mul (amplified_codes hcode) (amplified_miss m hn' hcap)
          (by positivity) (by positivity)
      _ = Real.exp (((4*s:ℕ):ℝ) * (71/4) + (m:ℝ) * -((((k-4*t)*s:ℕ):ℝ)/n)) *
          ((n:ℝ)^m * ((t:ℝ)^4)^s) := by rw [Real.exp_add, pow_mul]; ring
      _ < _ := mul_lt_of_lt_one_left (by positivity) (Real.exp_lt_one_iff.mpr hneg)
  exact_mod_cast hlt

end FineNum

theorem fine_amplified (n k s t m : ℕ) (hk : 10000 ≤ k) (hn : k ≤ n)
    (hs : s = n/(300000*k)+1) (ht : t = k/80) (hm : m = 75*n/k + 1) :
    n.choose (4*s) * 3^(4*s) * (n - (k-4*t)*s)^m < n^m * (t^4)^s := by
  by_cases hcap : (k-4*t)*s ≤ n
  · exact FineNum.amplified_lt n k s t m hk hn hs ht hm hcap
  have hp : 0 < n := by omega
  have ht' : 0 < t := by omega
  have hm' : 0 < m := by rw [hm]; exact Nat.succ_pos _
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hcap), zero_pow hm'.ne', Nat.mul_zero]
  positivity

end G76

open scoped Finset
namespace G76

/-- Integer multicovers of sufficiently high multiplicity can be pierced
with the stated factor. This proposition is an explicit input below. -/
def FineCover : Prop :=
  ∀ {F : Finset Rect} {P : Finset Pt} {w : Pt → ℕ} {q : ℕ},
    10000 ≤ q → Multicover F P w q →
      ∃ N : Finset Pt, N.card * q ≤ 80 * (∑ p ∈ P, w p) ∧ Hits F N

/-- Replicating each point 10000 times works even for small positive k. -/
theorem fine_net (h : FineCover) (k : ℕ) (hk : 0 < k) (A : Finset Pt) :
    ∃ N : Finset Pt, N.card * k ≤ 80 * A.card ∧ HitsRichRectangles k A N := by
  have hq : 10000 ≤ 10000 * k := by omega
  have hc : Multicover (boxes k A) A (fun _ => 10000) (10000 * k) := by
    intro R hr
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm 10000 k]
    exact Nat.mul_le_mul_right _ (boxes_rich hr)
  obtain ⟨N,hN,hits⟩ := h hq hc
  refine ⟨N, ?_, (hits_iff_boxes hk A N).mpr hits⟩
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm 10000 k, ← Nat.mul_assoc,
    ← Nat.mul_assoc] at hN
  exact Nat.le_of_mul_le_mul_right hN (by decide)

end G76

open scoped Finset
namespace G76

/-- One finite sample controls all disjoint families simultaneously, without
an initial finite list of candidate rectangles or any general position assumption. -/
theorem fine_uniform_sample (A : Finset Pt) (k : ℕ) (hk : 10000 ≤ k) (hn : k ≤ A.card) :
    ∃ S ⊆ A, S.card ≤ 75 * A.card / k + 1 ∧
      ∀ G : Finset Rect, Separated G →
      (∀ R ∈ G, k ≤ (A.filter (fun p => p ∈ Set.Icc R.1 R.2)).card) →
      (∀ R ∈ G, ∀ p ∈ S, p ∉ Set.Icc R.1 R.2) → G.card ≤ A.card / (300000*k) := by
  classical
  let t := k / 80
  let s := A.card / (300000*k) + 1
  let m := 75 * A.card / k + 1
  obtain ⟨u, hu, good⟩ := few_certificates A
    (fine_amplified A.card k s t m hk hn rfl rfl rfl)
  let S := Finset.univ.image u
  have hsub : S ⊆ A := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact Fintype.mem_piFinset.mp hu i
  have hcount : S.card ≤ m := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := u))
  refine ⟨S, hsub, hcount, ?_⟩
  intro G hsep hr hmiss
  by_contra! hbig
  obtain ⟨H, hh, hs⟩ := Finset.exists_subset_card_eq (show s ≤ G.card from hbig)
  have hd : Separated H := fun R hR T hT => hsep R (hh hR) T (hh hT)
  have ht : 0 < t := by unfold t; omega
  have hb : 4*t ≤ k := by unfold t; omega
  obtain ⟨L, hl, hL⟩ := many_groups A H (k-4*t) t hd
    (fun R hR => many_four A R k t ht hb (hr R (hh hR)))
  rw [hs] at hl
  apply good L hl
  · intro P hp
    obtain ⟨he, hf, hg⟩ := hL P hp
    exact ⟨he.trans hs, fun B hB => by
      obtain ⟨hb1,hb2,_,hb4⟩ := hf B hB
      exact ⟨hb1,hb2,hb4⟩, hg⟩
  · intro P hp B hB i hi
    obtain ⟨-,hc,⟨R,hR,hcR⟩,-⟩ := (hL P hp).2.1 B hB
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    exact hmiss R (hh hR) (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))
      (bbox_minimal hne hcR hi)

/-- Pull the sample back across a rectangle map that preserves disjointness
and decodes lifted input points. -/
theorem fine_decoded_sample (F : Finset Rect) (A : Finset Pt) (k : ℕ)
    (f : Rect → Rect) (g : Pt → Pt) (hk : 10000 ≤ k) (hn : k ≤ A.card)
    (hr : ∀ R ∈ F, k ≤ (A.filter (fun p => p ∈ Set.Icc (f R).1 (f R).2)).card)
    (hg : ∀ R : Rect, ∀ p ∈ A, p ∈ Set.Icc (f R).1 (f R).2 → p ∈ g ⁻¹' Set.Icc R.1 R.2)
    (hf : ∀ R T : Rect, Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2) →
      Disjoint (Set.Icc (f R).1 (f R).2) (Set.Icc (f T).1 (f T).2)) :
    ∃ N : Finset Pt, N.card ≤ 75 * A.card / k + 1 ∧
    ∀ G ⊆ F, Separated G → (∀ R ∈ G, ∀ p ∈ N, p ∉ Set.Icc R.1 R.2) →
      G.card ≤ A.card / (300000*k) := by
  obtain ⟨S, hS, hc, hh⟩ := fine_uniform_sample A k hk hn
  refine ⟨S.image g, Finset.card_image_le.trans hc, ?_⟩
  intro G hsub hd hmiss
  have hi : Set.InjOn f (↑G : Set Rect) := by
    intro R hR T hT he
    by_contra hne
    have hdis := hf R T (hd R hR T hT hne)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp ((show 0 < k by omega).trans_le (hr R (hsub hR)))
    have hmem := (Finset.mem_filter.mp hp).2
    rw [← he] at hdis
    exact Set.disjoint_left.mp hdis hmem hmem
  rw [← Finset.card_image_iff.mpr hi]
  apply hh (G.image f)
  · intro R hR T hT hne
    obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    exact hf _ _ (hd R' hR' T' hT' fun h => hne (congrArg f h))
  · intro R hR
    obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hR
    exact hr R' (hsub hR')
  · intro R hR p hp hpr
    obtain ⟨R',hR',rfl⟩ := Finset.mem_image.mp hR
    exact hmiss R' hR' (g p) (Finset.mem_image_of_mem g hp) (hg R' p (hS hp) hpr)

/-- The sampling result for arbitrary integer multiplicities. -/
theorem fine_thin_multicover {F : Finset Rect} {P : Finset Pt} {w : Pt → ℕ} {q : ℕ}
    (hn : F.Nonempty) (h : Multicover F P w q) (hq : 10000 ≤ q) :
    ∃ S : Finset Pt, S.card ≤ 75 * (∑ p ∈ P, w p) / q + 1 ∧
      AtMost (remains F S) ((∑ p ∈ P, w p) / (300000*q)) := by
  obtain ⟨A,f,g,ha,hr,hg,hf⟩ := lift_weights P w
  have hrich (R : Rect) (hR : R ∈ F) :
      q ≤ (A.filter (fun p => p ∈ Set.Icc (f R).1 (f R).2)).card :=
    (h R hR).trans (hr R)
  obtain ⟨R,hR⟩ := hn
  have hn' := (hrich R hR).trans (Finset.card_filter_le _ _)
  obtain ⟨S,hs,hsmall⟩ := fine_decoded_sample F A q f g hq hn' hrich hg hf
  rw [← ha]
  refine ⟨S,hs,?_⟩
  intro G hG hd
  exact hsmall G (hG.trans (Finset.filter_subset _ _)) hd
    (fun _ hh => (Finset.mem_filter.mp (hG hh)).2)

theorem fine_budget (n q : ℕ) (hn : q ≤ n) :
    (75*n/q + 1 + 1452960 * (n/(300000*q))) * q ≤ 80*n := by
  have hr := Nat.div_mul_le_self n (300000*q)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 300000, Nat.mul_assoc] at hr
  have hc := Nat.div_mul_le_self (75*n) q
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 1452960]
  by_cases h : n/(300000*q) = 0
  · rw [h,Nat.zero_mul]; omega
  have := Nat.mul_le_mul_right q (Nat.pos_of_ne_zero h)
  rw [Nat.one_mul] at this
  omega

end G76

namespace G76
namespace FineMW

/-- Twenty-four r steps suppress the worst-case growth by a factor 2^17.
Working in complete blocks avoids the use of logarithms. -/
private theorem decay_block (r : ℕ) (hr : 0 < r) :
    2^17 * (2*r-1)^(24*r) ≤ (2*r)^(24*r) := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hex : (2 : ℝ)^17 ≤ Real.exp 12 := by
    have hl : (27:ℝ)/10 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    calc
      _ ≤ ((27:ℝ)/10)^12 := by norm_num
      _ ≤ (Real.exp 1)^12 := pow_le_pow_left₀ (by norm_num) hl _
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hold : ((2*r-1:ℕ) : ℝ) ≤ Real.exp (-(1/(2*(r:ℝ)))) * (2*r) := by
    calc
      _ = (1-1/(2*(r:ℝ))) * (2*r) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2*r), sub_mul, one_mul,
          div_mul_cancel₀ _ (by positivity)]
        push_cast
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) (by positivity)
  have hneg : Real.exp 12 * Real.exp (-(1/(2*(r:ℝ))))^(24*r) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hz : (12 : ℝ) + ((24*r : ℕ) : ℝ) * -(1 / (2*(r:ℝ))) = 0 := by
      push_cast
      field_simp
      ring
    rw [hz, Real.exp_zero]
  have hle : (2:ℝ)^17 * (((2*r-1:ℕ):ℝ)^(24*r)) ≤ (2*(r:ℝ))^(24*r) := by
    calc
      _ ≤ Real.exp 12 * (Real.exp (-(1/(2*(r:ℝ)))) * (2*r))^(24*r) :=
        mul_le_mul hex (pow_le_pow_left₀ (by positivity) hold _) (by positivity)
          (Real.exp_pos _).le
      _ = _ := by rw [mul_pow, ← mul_assoc, hneg, one_mul]
  exact_mod_cast hle

private theorem fine_lower (r u m n h v V : ℕ) (hr : 0 < r) (hn : n ≤ u)
    (hm : m = 24*r*u) (hv : v ≤ V) (he : v * 2^h = 2^m)
    (hb : V * (2*r)^m ≤ n * (2*r-1)^m * 2^m) : 16*u ≤ h := by
  have hg := Nat.pow_le_pow_left (decay_block r hr) u
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← hm] at hg
  have hu : n ≤ 2^u := hn.trans (show u < 2^u from Nat.lt_two_pow_self).le
  have hpos : 0 < (2*r-1)^m := Nat.pow_pos (by omega)
  have hvp : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    rw [hz, Nat.zero_mul] at he
    exact (Nat.pow_pos (by decide : 0 < 2) (n := m)).ne' he.symm
  have hh : v * 2^(17*u) * (2*r-1)^m ≤ v * 2^(u+h) * (2*r-1)^m := by
    calc
      _ = v * (2^(17*u) * (2*r-1)^m) := Nat.mul_assoc _ _ _
      _ ≤ V * (2*r)^m := Nat.mul_le_mul hv hg
      _ ≤ n * (2*r-1)^m * 2^m := hb
      _ ≤ 2^u * (2*r-1)^m * 2^m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
      _ = _ := by rw [← he, pow_add]; ring
  have hpow := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hh hpos) hvp
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

end FineMW

/-- A weighted depth bound yields a q-fold cover of cost at most 3rq/2
for some q ≥ 10000. There is no choice of an optimal fractional solution. -/
theorem fine_fractional (F : Finset Rect) (r : ℕ) (hr : 0 < r) (h : DepthAt F r) :
    ∃ (P : Finset Pt) (w : Pt → ℕ) (q : ℕ), 10000 ≤ q ∧
      2 * (∑ p ∈ P, w p) ≤ 3*r*q ∧
      ∀ R ∈ F, q ≤ ∑ p ∈ P.filter (fun p => p ∈ Set.Icc R.1 R.2), w p := by
  let u := F.card + 10000
  obtain ⟨P,w,v,hP,hi,hv⟩ := weighted_steps F r h (24*r*u)
  refine ⟨P,w,16*u,by unfold u; omega,?_,?_⟩
  · rw [hP]
    exact le_of_eq (by ring)
  intro R hR
  exact FineMW.fine_lower r u (24*r*u) F.card _ (v R) (∑ T ∈ F, v T) hr
    (by unfold u; omega) rfl (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hR)
    (hi R hR) hv

end G76

open scoped Finset
namespace G76

private theorem fine_atleast {F : Finset Rect} {P : Finset Pt}
    {w : Pt → ℕ} {q : ℕ} (hn : F.Nonempty) (h : Multicover F P w q) :
    q ≤ ∑ p ∈ P, w p := by
  obtain ⟨R,hR⟩ := hn
  exact (h R hR).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

private theorem fine_cost {n q : ℕ} {S T : Finset Pt} (hn : q ≤ n)
    (hs : S.card ≤ 75*n/q+1) (ht : T.card ≤ 1452960 * (n/(300000*q))) :
    (S ∪ T).card * q ≤ 80*n :=
  (Nat.mul_le_mul_right _ ((Finset.card_union_le S T).trans (Nat.add_le_add hs ht))).trans
    (fine_budget n q hn)

theorem fine_pierce (h : DepthControl 12108) (d : ℕ)
    (F : Finset Rect) (ho : ∀ R ∈ F, R.1 ≤ R.2) (hd : AtMost F d) :
    ∃ N : Finset Pt, N.card ≤ 1452960*d ∧ Hits F N := by
  induction d using Nat.strong_induction_on generalizing F with
  | ind d ih =>
    by_cases hn : F.Nonempty
    · obtain ⟨R,hR⟩ := hn
      have hd' : 0 < d := by
        have he : Separated {R} := by simp [Separated]
        have hx := hd {R} (Finset.singleton_subset_iff.mpr hR) he
        rw [Finset.card_singleton] at hx
        exact hx
      have hr : 0 < 12108*d := Nat.mul_pos (by decide) hd'
      obtain ⟨P,w,q,hq,hb,hw⟩ := fine_fractional F _ hr (h F ho d hd)
      have hn' : F.Nonempty := ⟨R,hR⟩
      obtain ⟨S,hs,hsmall⟩ := fine_thin_multicover hn' hw hq
      let n := ∑ p ∈ P, w p
      have hq' : 0 < q := by omega
      have hlt : n/(300000*q) < d := by
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 300000*q)).mpr
        have hpos := Nat.mul_pos hd' hq'
        change 2*n ≤ 3*(12108*d)*q at hb
        rw [Nat.mul_assoc 3, Nat.mul_assoc 12108] at hb
        rw [Nat.mul_left_comm]
        omega
      obtain ⟨T,ht,hh⟩ := ih _ hlt (remains F S)
        (fun R hr => ho R (Finset.mem_filter.mp hr).1) hsmall
      refine ⟨S ∪ T,?_,hits_union hh⟩
      apply Nat.le_of_mul_le_mul_right _ hq'
      have hc := fine_cost (fine_atleast hn' hw) hs ht
      rw [Nat.mul_assoc 3, Nat.mul_assoc 12108] at hb
      rw [Nat.mul_assoc]
      omega
    · exact ⟨∅,Nat.zero_le _,fun R hR => (hn ⟨R,hR⟩).elim⟩

theorem fine_cover_of_control (h : DepthControl 12108) : FineCover := by
  intro F P w q hq hw
  by_cases hn : F.Nonempty
  · have ho (R : Rect) (hR : R ∈ F) : R.1 ≤ R.2 := by
      by_contra hno
      have he : P.filter (fun p => p ∈ Set.Icc R.1 R.2) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun he => hno (he.2.1.trans he.2.2)
      have hm := hw R hR
      rw [he, Finset.sum_empty] at hm
      omega
    obtain ⟨S,hs,hsmall⟩ := fine_thin_multicover hn hw hq
    obtain ⟨T,ht,hh⟩ := fine_pierce h _ (remains F S)
      (fun R hr => ho R (Finset.mem_filter.mp hr).1) hsmall
    exact ⟨S ∪ T,fine_cost (fine_atleast hn hw) hs ht,hits_union hh⟩
  · exact ⟨∅, by simp, fun R hr => (hn ⟨R,hr⟩).elim⟩

theorem grid_to_core (h : GridEstimate) : CorePacking 12108 := by
  intro F D _ hx hy ha hD
  by_cases hd : 1514 ≤ D
  · exact grid_packing (fun R hr => ⟨(hx.1 R hr).le,(hy.1 R hr).le⟩) (h F D hd hx hy ha hD)
  obtain ⟨G,hg,hs,hc⟩ := quadratic_core hx hy hD
  exact ⟨G,hg,hs,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))⟩

theorem core_to_80 (h : CorePacking 12108) (k : ℕ) (hk : 0 < k)
    (A : Finset (ℝ × ℝ)) :
    ∃ N : Finset (ℝ × ℝ), #N * k ≤ 80 * #A ∧ HitsRichRectangles k A N :=
  fine_net (fine_cover_of_control (control_of_core h)) k hk A

end G76

open scoped Finset
namespace G76

theorem portions_to_grid (h : PortionEstimate) : GridEstimate := by
  intro F D hd hx hy hn hD
  obtain ⟨P,r,W,a,e,j,l,hr,hw,hfit,ha,hj,hl,hm,hgap,hc⟩ := h F D hd hx hy hn hD
  let s := fun i => windows D (e i) (j i) (l i) (W i)
  apply profile_from_slots F P r W a (compatible e j l W) s hr hw ha hm
    (fun i hi => window_size _ (hj i hi) (hl i hi) (hfit i hi)) _ hc
  intro i hi k hk hov
  obtain ⟨h₁,h₂,he,hs⟩ := window_meet (hj i hi) (hj k hk) (hl i hi) (hl k hk)
    (hfit i hi) (hfit k hk) hov
  refine ⟨h₁,h₂,?_⟩
  rcases hgap i hi k hk h₂ with h | h | h
  · exact .inl ⟨h,he h⟩
  · exact .inr (.inl ⟨h,hs h⟩)
  · have hrev : ¬Disjoint (s k) (s i) := fun hz => hov hz.symm
    have hb := window_meet (hj k hk) (hj i hi) (hl k hk) (hl i hi)
      (hfit k hk) (hfit i hi) hrev
    exact .inr (.inr ⟨h,hb.2.2.2 h⟩)

theorem portions_to_80 (h : PortionEstimate) (k : ℕ) (hk : 0 < k)
    (A : Finset (ℝ × ℝ)) :
    ∃ N : Finset (ℝ × ℝ), #N * k ≤ 80 * #A ∧ HitsRichRectangles k A N :=
  core_to_80 (grid_to_core (portions_to_grid h)) k hk A

theorem portions_to_weak_net (h : PortionEstimate) :
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
      ∃ A', (#A' : ℝ) ≤ C * #A / k ∧ HitsRichRectangles k A A' := by
  refine ⟨80, ?_⟩
  intro k hk A
  obtain ⟨N,hN,hh⟩ := portions_to_80 h k hk A
  refine ⟨N,(le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr ?_,hh⟩
  exact_mod_cast hN

end G76
