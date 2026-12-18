import Conjectures.MathEncyclopedia.SumnerTournament.Part018

section
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

omit [Fintype W] [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sink_single (sink : ∀ x ∈ S, ¬D top x) :
    reach D S top ⊆ ({top} : Finset W) := by
  intro x hx
  exact reach_induction (P := fun y => y ∈ ({top} : Finset W)) (mem_singleton_self _)
    (fun i j _ hj d hi => by rw [mem_singleton] at hi;subst i;exact (sink j (reach_subset hj) d).elim) hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quota_bound (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    reachQuota D S top ≤ S.card - 2 - 2*(missed D S top).card := by
  let O := reach D S top
  let I := reach (flip D) S top
  let L := outLeaves D O
  let H := outLeaves (flip D) I
  have l : L ⊆ O := outLeaves_subset
  have h : H ⊆ I := outLeaves_subset
  have sub : O ∪ I ⊆ S := union_subset reach_subset reach_subset
  have diff := card_sdiff_of_subset sub
  have cd : (missed D S top).card = S.card - (O ∪ I).card := by
    unfold missed
    convert diff using 1
    congr!
  change L.card+H.card-(missed D S top).card-2 ≤ _
  by_cases d : Disjoint L H
  · have le := card_le_card (union_subset_union l h)
    rw [card_union_of_disjoint d] at le
    have size := card_le_card sub
    omega
  obtain ⟨x,xl,xh⟩ := Finset.not_disjoint_iff.mp d
  have e := mem_inter.mpr ⟨l xl,h xh⟩
  rw [reaches_meet tree cut ori base,mem_singleton] at e
  subst x
  have a := (outLeaves_reach (l xl)).mp xl
  have b := (outLeaves_reach (h xh)).mp xh
  have ll := card_le_card (l.trans (sink_single (fun y hy z => a ⟨y,hy,z⟩)))
  have hh := card_le_card (h.trans (sink_single (fun y hy z => b ⟨y,hy,z⟩)))
  rw [card_singleton] at ll hh
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reach_lemma (tree : T.IsTree) (ori : Arcs T D) (ih : Smaller n D R)
    (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) ∧
    reachQuota D S top ≤ S.card - 2 - 2*(missed D S top).card := by
  obtain ⟨_,cut⟩ := exists_branches tree
  exact ⟨marked_root_quota tree ori ih base half,quota_bound tree ori cut base⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem marked_sink (tree : T.IsTree) (ori : Arcs T D) (ih : Smaller n D R)
    (base : top ∈ S) (half : 2*S.card ≤ n) (sink : ∀ x ∈ S, ¬D top x) :
    Quota n D R S {top} (reachQuota D S top) ∧
      reachQuota D S top ≤ min (S.card-2) (negativeLeaves D S top).card := by
  obtain ⟨_,cut⟩ := exists_branches tree
  obtain ⟨q,b⟩ := reach_lemma tree ori ih base half
  refine ⟨q,le_min (by omega) ?_⟩
  have h := count_inward tree ori cut base (Subset.refl S) (Or.inr rfl) (t:=top)
    (fun _ _ _ _ hy _ => hy) (empty_subset _) (by simp)
  rw [card_empty,if_pos rfl] at h
  have l := card_le_card (outLeaves_subset.trans (sink_single sink) :
    outLeaves D (reach D S top) ⊆ _)
  rw [card_singleton] at l
  unfold reachQuota
  omega
end SumnerCut
end
