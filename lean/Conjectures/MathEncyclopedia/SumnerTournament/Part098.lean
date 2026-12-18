import Conjectures.MathEncyclopedia.SumnerTournament.Part097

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

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical


open Finset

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
theorem largeIn {x : V} (hx : x ∈ H) {M S r t f : ℕ} (n : N=M+S)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S) (small : f < t) (half : 2*f < M) :
    let A := wins R H x
    let L := wins (flip R) H x
    let G := A.filter (fun y => 2*f ≤ (wins R H y).card ∧ t ≤ (wins (flip R) L y).card)
    M-2*r ≤ G.card ∨ ∃ y ∈ A, 2*f ≤ (wins R H y).card ∧ S-2*r ≤ (wins (flip R) L y).card := by
  intro A L G
  by_contra! bad
  obtain ⟨few,short⟩ := bad
  let Z := A.filter (fun y => (wins R H y).card < 2*f)
  have za : Z ⊆ A := filter_subset _ _
  have au : A ⊆ H := filter_subset _ _
  have lu : L ⊆ H := filter_subset _ _
  have ga : G ⊆ A := filter_subset _ _
  have zn : Z.card ≤ 4*r+2 := (card_le_card (filter_subset_filter _ au)).trans
    (lowCount h mx (d:=2*f) (by omega))
  have lc : L.card+r+1=N := (sites h hx r top mx).2.2.1
  have ca : (A.card:ℤ)=M+(S:ℤ)+r := by unfold A;omega
  let d : ℤ := (S:ℤ)-2*r-t
  let j : ℤ := max 0 ((t:ℤ)-2*r)
  have each (y) (i : y ∈ A) :
      ((wins R A y).card:ℤ) ≤ 2*(r:ℤ)+t+(if y ∈ G then d else 0)+(if y ∈ Z then j else 0) := by
    by_cases l : (wins R H y).card < 2*f
    · have zy : y ∈ Z := mem_filter.mpr ⟨i,l⟩
      have m := card_le_card (filter_subset_filter (R y) au)
      change (wins R A y).card ≤ (wins R H y).card at m
      rw [if_pos zy]
      unfold j d
      split <;> omega
    have hy := au i
    have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z hz
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp (h.tour.split_wins hx).1 i hz
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,(h.tour.arc (lu hz) hy ne.symm).mpr b⟩)
    have sm := (card_le_card cover).trans (card_union_le _ _)
    have deg := win_disjoint_add (R:=R) au lu (h.tour.split_wins hx).1 y
    have m := mx y hy
    have no : y ∉ Z := fun i => l (mem_filter.mp i).2
    rw [if_neg no]
    by_cases g : y ∈ G
    · rw [if_pos g]
      have c : (wins (flip R) L y).card < S-2*r := short y i (by omega)
      unfold d;omega
    rw [if_neg g]
    have c : (wins (flip R) L y).card < t := lt_of_not_ge
      (fun k => g (mem_filter.mpr ⟨i,le_of_not_gt l,k⟩))
    omega
  have ar := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset ga,sum_on_subset za,ca] at ar
  change arcs R A A ≤ _ at ar
  have gm := mul_le_mul_of_nonneg_right (show (G.card:ℤ) ≤ (M:ℤ)-2*r by omega)
    (show 0 ≤ d by unfold d;omega)
  have zz := mul_le_mul_of_nonneg_right (show (Z.card:ℤ) ≤ 4*(r:ℤ)+2 by omega)
    (show 0 ≤ j by unfold j;omega)
  have inn := (h.tour.restrict au).internal
  rw [ca] at inn
  have gap := innerGap M S r t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold d at gm ar
  unfold j at zz ar
  linarith only [ar,gm,zz,inn,gap]
end SumnerCut.Mixed
end
