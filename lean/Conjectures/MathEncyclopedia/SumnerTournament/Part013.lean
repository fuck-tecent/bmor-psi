import Conjectures.MathEncyclopedia.SumnerTournament.Part012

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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def spanR (D : W → W → Prop) (S : Finset W) (v : W) :=
  reach D S v ∪ reach (flip D) S v
omit [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem span_sub : spanR D S top ⊆ S := union_subset reach_subset reach_subset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem span_bound (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    reachQuota D S top ≤ (spanR D S top).card := by
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have a := card_le_card (show outLeaves D (reach D S top) ⊆ reach D S top from outLeaves_subset)
  have b := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  unfold spanR reachQuota
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Gate (D : W → W → Prop) (S : Finset W) (v y u : W) : Prop where
  parent : y ∈ reach (flip D) S v
  mem : u ∈ S
  outside : u ∉ reach (flip D) S v
  edge : D y u

variable {y u z w : W}
omit [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Gate.avoid (g : Gate D S top y u) (ori : Arcs T D) (cut : Branches T B) :
    Disjoint (reach (flip D) S top) (B y u) :=
  reach_away cut ori.reverse g.edge g.parent g.outside

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Gate.enter (g : Gate D S top y u) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S)
    (zo : z ∈ reach D S top) (zx : z ∈ B y u) :
    y = top ∧ z ∈ reach D (S ∩ B y u) u := by
  have start := disjoint_left.mp (g.avoid ori cut) (reach_root base)
  have c := cut (ori.edge g.edge)
  revert zx
  apply reach_induction (P := fun t => t ∈ B y u → y = top ∧ t ∈ reach D (S ∩ B y u) u)
    (fun h => (start h).elim) _ zo
  intro a b ha hb d ih bx
  have bx' := mem_inter.mpr ⟨reach_subset hb,bx⟩
  by_cases ax : a ∈ B y u
  · exact ⟨(ih ax).1,reach_step (ih ax).2 bx' d⟩
  obtain ⟨rfl,rfl⟩ := c.cross bx ax (ori.edge d).symm
  have t := mem_inter.mpr ⟨ha,g.parent⟩
  rw [reaches_meet tree cut ori base,mem_singleton] at t
  exact ⟨t,reach_root bx'⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Gate.nested (g : Gate D S top y u) (h : Gate (flip D) S top z w)
    (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B) (base : top ∈ S)
    {t : W} (tx : t ∈ spanR D (S ∩ B y u) u) (ty : t ∈ B z w)
    (zx : z ∈ B y u) : y=top ∧ z=u := by
  obtain ⟨eq,zo⟩ := g.enter tree ori cut base h.parent zx
  have c := cut (ori.edge g.edge)
  have ux := mem_inter.mpr ⟨g.mem,c.inside⟩
  have uo : u ∈ reach D S top := reach_step (eq.symm ▸ reach_root base) g.mem g.edge
  have away : Disjoint (reach D S top) (B z w) := h.avoid ori.reverse cut
  rcases mem_union.mp tx with a|a
  · have to' : t ∈ reach D S top := reach_induction (P := fun l => l ∈ reach D S top)
      uo (fun _ _ _ hl d p => reach_step p (mem_inter.mp (reach_subset hl)).1 d) a
    exact (disjoint_left.mp away to' ty).elim
  have zi : z ∈ reach (flip D) (S ∩ B y u) u := by
    by_contra bad
    apply disjoint_left.mp (show Disjoint (reach (flip D) (S ∩ B y u) u) (B z w) from ?_) a ty
    apply Finset.disjoint_left.mpr
    intro l hl
    apply reach_induction (P := fun k => k ∉ B z w) (disjoint_left.mp away uo) _ hl
    intro i j hi _ d ih jl
    have e := ((cut (ori.edge h.edge).symm).cross jl ih (ori.edge d)).2
    exact bad (e ▸ hi)
  have m := mem_inter.mpr ⟨zo,zi⟩
  rw [reaches_meet tree cut ori ux,mem_singleton] at m
  exact ⟨eq,m⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fork_at_root (g : Gate D S top y u) (h : Gate (flip D) S top z w)
    (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B) (base : top ∈ S)
    (large : S.card < reachQuota D (S ∩ B y u) u + reachQuota (flip D) (S ∩ B z w) w) :
    (y=top ∧ z=u) ∨ (z=top ∧ y=w) := by
  have c := cut (ori.edge g.edge)
  have d := cut (ori.edge h.edge).symm
  have a := span_bound tree ori cut (mem_inter.mpr ⟨g.mem,c.inside⟩)
  have b := span_bound tree ori.reverse cut (mem_inter.mpr ⟨h.mem,d.inside⟩)
  obtain ⟨t,tx,ty⟩ : ∃ t ∈ spanR D (S ∩ B y u) u, t ∈ spanR (flip D) (S ∩ B z w) w := by
    by_contra! dis
    have le := card_le_card (union_subset
      (show spanR D (S ∩ B y u) u ⊆ S from span_sub.trans inter_subset_left)
      (show spanR (flip D) (S ∩ B z w) w ⊆ S from span_sub.trans inter_subset_left))
    rw [card_union_of_disjoint (disjoint_left.mpr dis)] at le
    omega
  have x := (mem_inter.mp (span_sub tx)).2
  have l := (mem_inter.mp (span_sub ty)).2
  by_cases zx : z ∈ B y u
  · exact Or.inl (g.nested h tree ori cut base tx l zx)
  by_cases yl : y ∈ B z w
  · exact Or.inr (h.nested g tree ori.reverse cut base ty x yl)
  have no : ¬ (t ∈ B y u ∧ t ∈ B z w) := by
    apply propagate tree (P:=fun k => ¬(k ∈ B y u ∧ k ∈ B z w))
      (a:=y) (fun m => c.outside m.1) _ t
    intro i j ne adj m
    by_cases ix : i ∈ B y u
    · have il : i ∉ B z w := fun e => ne ⟨ix,e⟩
      exact zx ((d.cross m.2 il adj.symm).2 ▸ ix)
    obtain ⟨ju,iy⟩ := c.cross m.1 ix adj.symm
    have il : i ∉ B z w := iy.symm ▸ yl
    obtain ⟨jw,iz⟩ := d.cross m.2 il adj.symm
    have yw : y=z := iy.symm.trans iz
    have uw : u=w := ju.symm.trans jw
    apply ori.no g.edge;rw [yw,uw];exact h.edge
  exact (no ⟨x,l⟩).elim
end SumnerCut
end
