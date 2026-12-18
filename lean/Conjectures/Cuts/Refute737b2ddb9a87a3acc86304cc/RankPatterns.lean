import Conjectures.Cuts.Refute737b2ddb9a87a3acc86304cc.RankBase
 
-- SPDX-License-Identifier: Apache-2.0
-- Portions adapted from Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2,
-- Copyright 2026 The Formal Conjectures Authors (Goldbach-Proofs).
-- The countably many representatives work simultaneously at all lower ranks.
open Set Topology Filter
noncomputable section
namespace R343
universe u
variable {I : Type u} {e : Cb I → I} {A : Set (Cb I)}

variable {n : ℕ} {T : Set (Fin n → Cb I)} {L : Set (Cb I)}

def Limited (e : Cb I → I) (A L : Set (Cb I)) : Prop :=
  ∀ (m : ℕ) (P : Set (Fin m → Cb I)), (∀ t ∈ P, ∀ i, t i ∈ A) → Wide e P →
    ∃ B ⊆ P, B.Countable ∧ ∀ x ∈ L, ∃ t ∈ B, avoid e t x

-- One countable transversal kills nonwide cells. In a wide cell
-- choose a countable family capturing every lower-rank vector.
theorem representatives (ht : ∀ t ∈ T, ∀ i, t i ∈ A) (hL : Limited e A L)
    (s : Set I) (hs : s.Finite) :
    ∃ H : Set I, H.Countable ∧ ∃ B ⊆ T, B.Countable ∧
      ∀ t ∈ T, (∀ i, e (t i) ∉ H) → ∀ u ∈ L, ∃ t' ∈ B, avoid e t' u ∧
      (∀ i, e (t' i) ∉ s) ∧ ∀ i, ∀ j ∈ s, t' i j = t i j := by
  classical
  have := hs.to_subtype
  let pat := fun (t : Fin n → Cb I) (i : Fin n) (j : s) => t i j.val
  let cell := fun p => {t ∈ T | pat t = p ∧ ∀ i, e (t i) ∉ s}
  have aux (p : Fin n → s → Bool) :
      ∃ H : Set I, H.Countable ∧ ∃ B ⊆ cell p, B.Countable ∧
      ∀ t ∈ T, pat t = p → (∀ i, e (t i) ∉ H) → ∀ u ∈ L, ∃ t' ∈ B, avoid e t' u := by
    by_cases hw : Wide e (cell p)
    · obtain ⟨B,hB,hc,hcov⟩ := hL _ (cell p) (fun t h => ht t h.1) hw
      exact ⟨s,hs.countable,B,hB,hc,fun _ _ _ _ => hcov⟩
    · unfold Wide at hw
      push Not at hw
      obtain ⟨H,hH,hmeet⟩ := hw
      refine ⟨s ∪ H,hs.countable.union hH,∅,empty_subset _,countable_empty,?_⟩
      intro t h hp ha
      obtain ⟨i,hi⟩ := hmeet t ⟨h,hp,fun i hm => ha i (Or.inl hm)⟩
      exact (ha i (Or.inr hi)).elim
  choose H hH B hB hc hcov using aux
  refine ⟨⋃ p, H p, countable_iUnion hH, ⋃ p, B p, ?_, countable_iUnion hc, ?_⟩
  · intro t ht'
    obtain ⟨p,hp⟩ := mem_iUnion.mp ht'
    exact (hB p hp).1
  intro t h ha u hu
  obtain ⟨t',ht',hav⟩ := hcov (pat t) t h rfl
    (fun i hi => ha i (mem_iUnion.mpr ⟨pat t,hi⟩)) u hu
  have hc' := hB (pat t) ht'
  refine ⟨t',mem_iUnion.mpr ⟨pat t,ht'⟩,hav,hc'.2.2,fun i j hj => ?_⟩
  exact congrFun (congrFun hc'.2.1 i) ⟨j,hj⟩

theorem patterns (ht : ∀ t ∈ T, ∀ i, t i ∈ A)
    (hc : ∀ x ∈ A, (onSet x).Countable) (hl : Lower A)
    (hw : Wide e T) (hL : Limited e A L) :
    ∃ B ⊆ T, B.Countable ∧ ∃ z : Fin n → Cb I, (∀ i, z i ∈ A) ∧
      ∀ s : Finset I, ∀ u ∈ L, ∃ t ∈ B, avoid e t u ∧
        ∀ i, e (t i) ∉ s ∧ agree s (z i) (t i) := by
  classical
  choose! H hH R hr hrc hrp using representatives ht hL
  let W := fun s => H s ∪ ⋃ t ∈ R s, ⋃ i, insert (e (t i)) (onSet (t i))
  have hcW : ∀ s, s.Finite → (W s).Countable := by
    intro s hs
    refine (hH s hs).union ((hrc s hs).biUnion fun t htr => countable_iUnion fun i => ?_)
    exact (hc _ (ht t (hr s hs htr) i)).insert _
  obtain ⟨C,hC,hcl⟩ := closeCountable W hcW
  let U := {s : Set I | s.Finite ∧ s ⊆ C}
  let B := ⋃ s ∈ U, R s
  have hb : B ⊆ T := iUnion₂_subset fun s hs => hr s hs.1
  have hbc : B.Countable := (countable_ofPred_finite_subset hC).biUnion fun s hs => hrc s hs.1
  obtain ⟨x,hx,havoid⟩ := hw C hC
  let z := fun (i : Fin n) (j : I) => if j ∈ C then x i j else false
  refine ⟨B,hb,hbc,z,fun i => hl _ (ht x hx i) ?_, ?_⟩
  · intro j hj
    change (if j ∈ C then x i j else false) = true at hj
    split at hj
    · exact hj
    · contradiction
  intro s u hu
  let a := (s : Set I) ∩ C
  have ha : a.Finite := s.finite_toSet.inter_of_left _
  have hi : W a ⊆ C := hcl a ha inter_subset_right
  obtain ⟨t, htr, hau, hav, he⟩ :=
    hrp a ha x hx (fun i hm => havoid i (hi (Or.inl hm))) u hu
  refine ⟨t, mem_iUnion₂.mpr ⟨a, ⟨ha,inter_subset_right⟩,htr⟩,hau,fun i => ?_⟩
  have hs : insert (e (t i)) (onSet (t i)) ⊆ C := by
    intro j hj
    exact hi (Or.inr (mem_iUnion₂.mpr ⟨t,htr,mem_iUnion.mpr ⟨i,hj⟩⟩))
  refine ⟨fun hm => hav i ⟨hm,hs (mem_insert _ _)⟩,fun j hj => ?_⟩
  by_cases hjc : j ∈ C
  · simpa [z,hjc] using he i j ⟨hj,hjc⟩
  · have hn : t i j ≠ true := fun h => hjc (hs (mem_insert_of_mem _ h))
    simpa [z,hjc] using Bool.eq_false_iff.mpr hn

end R343
end

