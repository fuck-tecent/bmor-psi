import Conjectures.MathEncyclopedia.SumnerTournament.Part024

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def low (R : V → V → Prop) [DecidableRel R] (U : Finset V) (k : ℕ) :=
  U.filter fun x => k ≤ (wins (flip R) U x).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Trim (D : W → W → Prop) (X J : Finset W) : Prop :=
  J ⊆ X ∧ ∀ x ∈ J, (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
    ∀ y, D x y → y ∈ X \ J

variable (h : Bad T B D R U N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem jumpOn {L : Finset V} (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qa : A < (side (flip D) B o).card)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ls : L ⊆ low R U ((side (flip D) B o).card+A))
    (eligible : 2*(side D B o).card ≤ L.card + 2*J.card)
    (trim : Trim D (B o u) J)
    (high : J.Nonempty → ∀ v ∈ L,
       N ≤ (wins (flip R) U v).card) :
    N + J.card + 2 ≤ (B o u).card + A + P := by
  let Z := B o u \ J
  let K := (kids D o).erase u
  let Y := group B o K
  let C := insert o Z
  let F := C ∪ Y
  have sub : K ⊆ kids D o := erase_subset _ _
  have left := sizes h o
  have split := sizeBranch h e
  change (side D B o).card = (B o u).card + Y.card at split
  have uz : u ∈ Z := mem_sdiff.mpr ⟨(h.cut (h.ori.edge e)).inside,
    fun m => (trim.2 u m).1 ⟨o,e⟩⟩
  have zo : Z ⊆ side D B o := sdiff_subset.trans (subset_branch (kid.mpr e))
  have yo : Y ⊆ side D B o := by rw [(splitBranch h e).1];exact subset_union_right
  have co : o ∈ C := mem_insert_self _ _
  have uc : u ∈ C := mem_insert_of_mem uz
  have cf : C ⊆ F := subset_union_left
  have ci : Disjoint C (side (flip D) B o) := Finset.disjoint_left.mpr (by
    intro x m i
    rcases mem_insert.mp m with rfl|m
    · exact out h.rev _ i
    exact disjoint_left.mp (apart h _) (zo m) i)
  have cy : Disjoint C Y := Finset.disjoint_left.mpr (by
    intro x m i
    rcases mem_insert.mp m with rfl|m
    · exact out h _ (yo i)
    exact disjoint_left.mp (splitBranch h e).2 (mem_sdiff.mp m).1 i)
  have fi : Disjoint F (side (flip D) B o) :=
    Finset.disjoint_union_left.mpr ⟨ci,(apart h _).mono_left yo⟩
  have oz : o ∉ Z := fun m => out h _ (zo m)
  have zc : Z.card = (B o u).card-J.card := card_sdiff_of_subset trim.1
  have cc : C.card = Z.card+1 := card_insert_of_notMem oz
  have fc : F.card = C.card+Y.card := card_union_of_disjoint cy
  have zp := card_pos.mpr (show Z.Nonempty from ⟨u,uz⟩)
  have lu : L ⊆ U := ls.trans (filter_subset _ _)
  have jle := card_le_card trim.1
  obtain ⟨g,cg,gl⟩ := h.ih F L (by omega) (h.tour.restrict lu) (by omega)
    (fun _ => card_pos.mp (by omega))
  have gu := gl.trans lu
  have gc := cg.restrict cf
  have vo := gl (mem_image_of_mem _ (cf co))
  have vu := lu vo
  have gap' := gap h vu qi qo (mem_filter.mp (ls vo)).2
  have total := h.tour.degrees vu
  rw [h.host] at total
  have coverJ : ∀ x ∉ F ∪ side (flip D) B o, x ∈ J := by
    intro x nx
    by_contra nj
    have m : x ∈ insert o (side D B o ∪ side (flip D) B o) := by rw [whole h o];exact mem_univ _
    apply nx
    rcases mem_insert.mp m with eq|s
    · exact mem_union_left _ (cf (eq.symm ▸ co))
    rcases mem_union.mp s with r|i
    · rw [(splitBranch h e).1] at r
      rcases mem_union.mp r with t|t
      · exact mem_union_left _ (cf (mem_insert_of_mem (mem_sdiff.mpr ⟨t,nj⟩)))
      exact mem_union_left _ (mem_union_right _ t)
    exact mem_union_right _ i
  have leaf (x) (m : x ∈ J) : (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
      ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (g y)).card := by
    obtain ⟨a,b,c⟩ := trim.2 x m
    refine ⟨a,b,fun y d => ?_⟩
    have yc : y ∈ C := mem_insert_of_mem (c y d)
    exact ⟨yc,high ⟨x,m⟩ _ (gl (mem_image_of_mem _ (cf yc)))⟩
  let M := wins (flip R) U (g o)
  have full : (M \ F.image g).card < (side (flip D) B o).card + A := by
    by_contra! big
    have q0 := tailQ h (o:=o) (empty_subset _)
    apply block h (cf co) cg gu (empty_subset _) fi (by rw [group_zero];simp) qi q0 _ big
    · rw [group_zero,card_empty];omega
    intro x nx
    obtain ⟨a,b,c⟩ := leaf x (coverJ x (fun m => nx (mem_union_left _ m)))
    exact ⟨a,b,fun y d => ⟨cf (c y d).1,(c y d).2⟩⟩
  have le := le_card_sdiff (Y.image g) (M \ C.image g)
  rw [(cg.restrict (show Y ⊆ F from subset_union_right)).size,sdiff_sdiff_left] at le
  have eq : C.image g ⊔ Y.image g = F.image g := by unfold F;rw [image_union]
  rw [eq] at le
  have count := (parts h ((image_mono _ cf).trans gu) (mem_image_of_mem g co)).1
  rw [gc.size,h.host] at count
  change (M \ C.image g).card + _ = _ at count
  have qy := basic h sub (P:=(B o u).card) (fun x hx => by have := mx x (sub hx);omega)
  have small : (M \ C.image g).card < (side (flip D) B o).card + A := by
    by_contra! big
    apply block h co gc ((image_mono _ cf).trans gu) sub ci cy qi qy _ big
    · change Y.card+_ ≤ _
      omega
    intro x nx
    apply leaf x
    apply coverJ x
    unfold F
    rwa [union_right_comm]
  have ne : u ≠ o := (h.ori.edge e).ne.symm
  have nov : g o ∉ M := fun t => h.tour.irrefl vu (mem_filter.mp t).2
  have nu : g u ∉ M := fun t =>
    (h.tour.arc vu (gu (mem_image_of_mem g (cf uc))) (fun l => ne (cg.inj (cf uc) (cf co) l.symm))).mp
      (gc.arcs co uc e) (mem_filter.mp t).2
  have red : M \ (Z.erase u).image g ⊆ M \ C.image g := by
    intro z m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    refine mem_sdiff.mpr ⟨i,?_⟩
    intro t
    obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    rcases mem_insert.mp hx with rfl|r
    · exact nov i
    exact j (mem_image_of_mem _ (mem_erase.mpr ⟨by rintro rfl;exact nu i,r⟩))
  have reserve := (le_card_sdiff ((Z.erase u).image g) M).trans (card_le_card red)
  have zsub : Z.erase u ⊆ C := (erase_subset _ _).trans (subset_insert _ _)
  rw [(gc.restrict zsub).size,card_erase_of_mem uz] at reserve
  change (wins R U (g o)).card + M.card + 1 = _ at total
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem jump (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qa : A < (side (flip D) B o).card)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (eligible : 2*(side D B o).card ≤ (low R U ((side (flip D) B o).card+A)).card)
    (trim : Trim D (B o u) J)
    (high : J.Nonempty → ∀ v ∈ low R U ((side (flip D) B o).card+A),
       N ≤ (wins (flip R) U v).card) :
    N + J.card + 2 ≤ (B o u).card + A + P := by
  exact jumpOn h e mx qi qa qo (Subset.refl _) (eligible.trans (Nat.le_add_right _ _)) trim high
end SumnerCut.Mixed
end
