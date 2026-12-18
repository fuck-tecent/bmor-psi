import Conjectures.MathEncyclopedia.SumnerTournament.Part077

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset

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
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem goodPredOut {x : V} (xh : x ∈ H) (top : (wins R H x).card = N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p) (e d : ℕ) :
    ∃ G ⊆ wins R H x, N+p ≤ G.card+2*max (2*p+e) d+1 ∧
      ∀ y ∈ G, d ≤ (wins R H y).card ∧ e ≤ (wins (flip R) (wins (flip R) H x) y).card := by
  let L := wins (flip R) H x
  let A := wins R H x
  let G := A.filter fun y => d ≤ (wins R H y).card ∧ e ≤ (wins (flip R) L y).card
  let Z := A \ G
  have sub : G ⊆ A := filter_subset _ _
  have za : Z ⊆ A := sdiff_subset
  have ah : A ⊆ H := filter_subset _ _
  have lh : L ⊆ H := filter_subset _ _
  have dis : Disjoint A L := by
    apply Finset.disjoint_left.mpr
    intro y i j
    have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp i).2
    exact (h.tour.arc xh (ah i) ne).mp (mem_filter.mp i).2 (mem_filter.mp j).2
  have sz : A.card+L.card+1=2*N := (h.tour.degrees xh).trans h.host
  change A.card=N+p at top
  have bound (y) (i : y ∈ Z) : ((wins R Z y).card : ℤ) ≤ ((max (2*p+e) d:ℕ):ℤ) := by
    have yj := za i
    have yh := ah yj
    by_cases gd : d ≤ (wins R H y).card
    swap
    · have l := card_le_card (show wins R Z y ⊆ wins R H y from fun _ j =>
        mem_filter.mpr ⟨ah (za (mem_filter.mp j).1),(mem_filter.mp j).2⟩)
      omega
    have bad : (wins (flip R) L y).card < e :=
      lt_of_not_ge fun m => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨yj,gd,m⟩)
    have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z hz
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis yj hz
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz, (h.tour.arc (lh hz) yh ne.symm).mpr b⟩)
    have l := (card_le_card cover).trans (card_union_le _ _)
    have d := win_disjoint_add (R:=R) (za.trans ah) lh (dis.mono_left za) y
    have m := mx y yh
    omega
  have ar : arcs R Z Z ≤ ∑ _ ∈ Z, ((max (2*p+e) d:ℕ):ℤ) := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at ar
  have int := (h.tour.restrict (za.trans ah)).internal
  have sm : Z.card ≤ 2*max (2*p+e) d+1 := by
    by_contra! n
    have a : 0 < (Z.card:ℤ) := by omega
    have b : 0 < (Z.card:ℤ)-1-2*((max (2*p+e) d:ℕ):ℤ) := by omega
    nlinarith only [mul_pos a b,ar,int]
  have c : Z.card = A.card-G.card := card_sdiff_of_subset sub
  exact ⟨G,sub,by omega,fun _ i => (mem_filter.mp i).2⟩

end SumnerCut.Mixed
end
