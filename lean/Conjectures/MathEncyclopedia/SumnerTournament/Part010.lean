import Conjectures.MathEncyclopedia.SumnerTournament.Part009

section
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S : Finset W} {top : W} {U A : Finset V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Cap (n : ℕ) (D : W → W → Prop) (R : V → V → Prop)
    (B : W → W → Finset W) (S : Finset W) (top : W) (e : ℕ) : Prop :=
  ∀ y ∈ reach D S top, ∀ x ∈ S, x ∉ reach D S top → D x y →
    Quota n D R (S ∩ B y x) {x} e

omit [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem elementaryCap (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (v : W) :
    Cap n D R B S v (S.card - (reach D S v).card - 2) := by
  intro y hy x hx nx xy
  have h := reach_away cut ori xy hy nx
  have dis : Disjoint (reach D S v) (S ∩ B y x) := h.mono_right inter_subset_right
  have le := (card_union_of_disjoint dis).symm.le.trans
    (card_le_card (union_subset reach_subset inter_subset_left))
  have root : ({x} : Finset W) ⊆ S ∩ B y x :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,(cut (ori.edge xy).symm).inside⟩)
  intro U A tour sub big many
  exact ih.elementary (by omega) root U A tour sub big (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def ready (R : V → V → Prop) [DecidableRel R] (U A : Finset V) (b e : ℕ) :=
  A.filter fun z => b+e ≤ (wins (flip R) U z).card+1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem plantReach [DecidableRel R] (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (base : top ∈ S)
    (tour : Tournament R U) (sub : A ⊆ U) (big : n + S.card ≤ U.card+2)
    {e : ℕ} (cap : Cap n D R B S top e)
    (many : (reach D S top).card + (outLeaves D (reach D S top)).card ≤
      (ready R U A S.card e).card + 1)
    (pos : (ready R U A S.card e).Nonempty) :
    Roots D R S {top} U A := by
  have inc : ready R U A S.card e ⊆ A := filter_subset _ _
  have dir : ∀ ⦃u v⦄, D u v → T.Adj u v ∧ ¬D v u := fun _ _ a => ⟨ori.edge a,ori.no a⟩
  obtain ⟨g,cg,good⟩ := Outward.dross_havet tree dir (reach_outward base)
    (tour.restrict (inc.trans sub)) pos many
  obtain ⟨f,hf,fu,eq⟩ := restore ori cut ih small tour big cg (good.trans (inc.trans sub))
    reach_subset (fun _ h _ j => reach_step h j) (by
      intro y hy x hx nx xy
      exact ⟨reach_away cut ori xy hy nx,e,cap y hy x hx nx xy,
        (mem_filter.mp (good (mem_image_of_mem _ hy))).2⟩)
  refine ⟨f,hf,fu,?_⟩
  rw [image_singleton,eq top (reach_root base)]
  exact singleton_subset_iff.mpr (inc (good (mem_image_of_mem _ (reach_root base))))

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem terminal_pos (ori : Arcs T D) (tree : T.IsTree) (cut : Branches T B)
    (base : top ∈ S) : 0 < (outLeaves D (reach D S top)).card := by
  classical
  by_contra! empty
  have next (x) (hx : x ∈ reach D S top) : ∃ y ∈ reach D S top, D x y := by
    by_contra e
    exact (not_lt_of_ge empty) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
  obtain ⟨u,hu,tu⟩ := next top (reach_root base)
  have smaller : ∀ k : ℕ, ∀ x y, x ∈ reach D S top → y ∈ reach D S top → D x y →
      (B x y).card ≤ k → False := by
    intro k
    induction k with
    | zero =>
      intro x y _ _ xy le
      have h := card_pos.mpr (show (B x y).Nonempty from ⟨_,(cut (ori.edge xy)).inside⟩)
      omega
    | succ k ih =>
      intro x y _ hy xy le
      obtain ⟨z,hz,yz⟩ := next y hy
      have ne : z ≠ x := by rintro rfl;exact ori.no xy yz
      have lt := card_lt_card (child_smaller tree cut (ori.edge xy) (ori.edge yz) ne)
      exact ih y z hy hz yz (by omega)
  exact smaller _ top u (reach_root base) hu tu le_rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quota_of_caps (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (base : top ∈ S)
    {e f : ℕ} (plus : Cap n D R B S top e) (minus : Cap n (flip D) (flip R) B S top f)
    (budget : S.card+e+f ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  let L := ready R U A S.card e
  let H := ready (flip R) U A S.card f
  have cover : A ⊆ L ∪ H := by
    intro z hz
    have sum := tour.degrees (sub hz)
    apply mem_union.mpr
    by_cases h : S.card+e ≤ (wins (flip R) U z).card+1
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · have aux : S.card+f ≤ (wins R U z).card+1 := by omega
      exact Or.inr (mem_filter.mpr ⟨hz,aux⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have out := terminal_pos ori tree cut base
  have inn := terminal_pos ori.reverse tree cut base
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨top,reach_root base⟩)
  have ip := card_pos.mpr (show (reach (flip D) S top).Nonempty from ⟨top,reach_root base⟩)
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have un := card_le_card (show reach D S top ∪ reach (flip D) S top ⊆ S from union_subset reach_subset reach_subset)
  have diff := card_sdiff_of_subset (show reach D S top ∪ reach (flip D) S top ⊆ S from
    union_subset reach_subset reach_subset)
  unfold reachQuota missed at many
  have cd : (missed D S top).card = S.card - (reach D S top ∪ reach (flip D) S top).card := by
    unfold missed
    convert diff using 1
    congr!
  unfold missed at cd
  by_cases a : (reach D S top).card + (outLeaves D (reach D S top)).card ≤ L.card+1
  · exact plantReach tree ori cut ih small base tour sub big plus a
      (show L.Nonempty from card_pos.mp (by omega))
  have b : (reach (flip D) S top).card + (outLeaves (flip D) (reach (flip D) S top)).card
      ≤ H.card+1 := by omega
  obtain ⟨g,hg,u,m⟩ := plantReach tree ori.reverse cut ih.reverse small base tour.reverse sub
    big minus b (show H.Nonempty from card_pos.mp (by omega))
  exact ⟨g,hg.reverse,u,m⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quota_of_missed (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (count : 2*S.card+(missed D S top).card ≤ n+5) :
    Quota n D R S {top} (reachQuota D S top) := by
  have pos := card_pos.mpr (show S.Nonempty from ⟨top,base⟩)
  have small : S.card < n := by omega
  apply quota_of_caps tree ori cut ih small base
    (elementaryCap ori cut ih small top) (elementaryCap ori.reverse cut ih.reverse small top)
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have un := card_le_card (show reach D S top ∪ reach (flip D) S top ⊆ S from union_subset reach_subset reach_subset)
  have diff := card_sdiff_of_subset (show reach D S top ∪ reach (flip D) S top ⊆ S from
    union_subset reach_subset reach_subset)
  unfold missed at count
  have cd : (missed D S top).card = S.card - (reach D S top ∪ reach (flip D) S top).card := by
    unfold missed
    convert diff using 1
    congr!
  unfold missed at cd
  omega

end SumnerCut
end
