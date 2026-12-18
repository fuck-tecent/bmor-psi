import Conjectures.MathEncyclopedia.SumnerTournament.Part005

section
open Finset
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Arcs (T : SimpleGraph W) (D : W → W → Prop) : Prop where
  edge : ∀ ⦃x y⦄, D x y → T.Adj x y
  dir : ∀ ⦃x y⦄, T.Adj x y → (D x y ↔ ¬D y x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def group (B : W → W → Finset W) (o : W) (C : Finset W) := C.biUnion (B o)

variable {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop}
  {o x : W} {C F : Finset W} {n p : ℕ}

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Arcs.reverse (ori : Arcs T D) : Arcs T (flip D) :=
  ⟨fun _ _ e => (ori.edge e).symm,fun _ _ e => ori.dir e.symm⟩

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Arcs.no (ori : Arcs T D) {x y : W} (e : D x y) : ¬D y x :=
  (ori.dir (ori.edge e)).mp e

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Arcs.irr (ori : Arcs T D) (x : W) : ¬D x x :=
  fun e => ori.no e e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mem_group {y : W} : y ∈ group B o C ↔ ∃ x ∈ C, y ∈ B o x := mem_biUnion

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_single : group B o {x} = B o x := by simp [group]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_insert : group B o (insert x C) = B o x ∪ group B o C := by simp [group]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_union : group B o (C ∪ F) = group B o C ∪ group B o F := by
  ext z
  simp only [mem_group,mem_union]
  grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_zero : group B o ∅ = ∅ := by simp [group]

variable (tree : T.IsTree) (cut : Branches T B)
    (adj : ∀ x ∈ C, T.Adj o x)
include cut adj

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_away : o ∉ group B o C := by
  intro h
  obtain ⟨x,hx,hy⟩ := mem_group.mp h
  exact (cut (adj x hx)).outside hy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_roots : C ⊆ group B o C :=
  fun x hx => mem_group.mpr ⟨x,hx,(cut (adj x hx)).inside⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_cross {u v : W} (hu : u ∈ group B o C) (hv : v ∉ group B o C) (e : T.Adj u v) :
    u ∈ C ∧ v = o := by
  obtain ⟨x,hx,h⟩ := mem_group.mp hu
  have out : v ∉ B o x := fun a => hv (mem_group.mpr ⟨x,hx,a⟩)
  obtain ⟨rfl,rfl⟩ := (cut (adj x hx)).cross h out e
  exact ⟨hx,rfl⟩

include tree

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_disjoint (adj' : ∀ x ∈ F, T.Adj o x) (ne : Disjoint C F) :
    Disjoint (group B o C) (group B o F) := by
  rw [disjoint_left]
  intro z zs zt
  obtain ⟨x,hx,h⟩ := mem_group.mp zs
  obtain ⟨y,hy,g⟩ := mem_group.mp zt
  have diff : x ≠ y := by rintro rfl; exact disjoint_left.mp ne hx hy
  exact disjoint_left.mp (separate tree cut (adj x hx) (adj' y hy) diff) h g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_unlinked (ori : Arcs T D) (adj' : ∀ x ∈ F, T.Adj o x) (ne : Disjoint C F) :
    Unlinked D (group B o C) (group B o F) := by
  intro u v hu hv
  have out := disjoint_left.mp (group_disjoint tree cut adj adj' ne).symm hv
  have no : ¬T.Adj u v := fun e =>
    group_away cut adj' ((group_cross cut adj hu out e).2 ▸ hv)
  exact ⟨fun e => no (ori.edge e),fun e => no (ori.edge e).symm⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_quota [Nonempty V] (ori : Arcs T D)
    (each : ∀ x ∈ C, Quota n D R (B o x) {x} p) :
    Quota n D R (group B o C) C p := by
  induction C using Finset.induction_on with
  | empty =>
    intro U A _ _ _ _
    rw [group_zero]
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨fun _ => v,⟨by simp,by simp⟩,by simp,by simp⟩
  | @insert x C ne ih =>
    have hx : T.Adj o x := adj x (mem_insert_self _ _)
    have one : ∀ y ∈ ({x} : Finset W), T.Adj o y := by simpa using hx
    have more : ∀ y ∈ C, T.Adj o y := fun y h => adj y (mem_insert_of_mem h)
    have sep : Disjoint ({x} : Finset W) C := by simpa
    have a := group_disjoint tree cut one more sep
    have b := group_unlinked tree cut one ori more sep
    rw [group_single] at a b
    have q := (each x (mem_insert_self _ _)).append
      (ih more (fun y h => each y (mem_insert_of_mem h)))
      (singleton_subset_iff.mpr (cut hx).inside) (group_roots cut more) a b
    rw [max_eq_right (Nat.sub_le _ _),singleton_union] at q
    rwa [group_insert]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem group_basic [Nonempty V] (ori : Arcs T D) (small : Smaller n D R)
    (lt : ∀ x ∈ C, (B o x).card < n) (cap : ∀ x ∈ C, (B o x).card ≤ p+2) :
    Quota n D R (group B o C) C p := by
  apply group_quota tree cut adj ori
  intro x hx U A tour sub size wide
  have := cap x hx
  exact small.elementary (lt x hx) (singleton_subset_iff.mpr (cut (adj x hx)).inside)
    U A tour sub size (by omega)

end SumnerCut
end
