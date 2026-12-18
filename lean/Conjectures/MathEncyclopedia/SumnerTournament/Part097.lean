import Conjectures.MathEncyclopedia.SumnerTournament.Part096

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
namespace SumnerCut
variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R] {U : Finset V}

set_option maxHeartbeats 4000000 in
theorem Tournament.largeOut (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {M S r e : ℕ} (size : U.card = 2*(M+S))
    (top : (wins R U x).card = M+S+r)
    (mx : ∀ y ∈ U, (wins R U y).card ≤ M+S+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*e+3*r+3 ≤ S) :
    let G := good R U x M e
    let L := wins (flip R) U x
    let P := L.filter (fun y => M ≤ (wins R U y).card)
    M-2*r ≤ G.card ∨ ∃ y ∈ G, S-2*r ≤ (wins R P y).card := by
  classical
  intro G L P
  by_contra! bad
  obtain ⟨few,short⟩ := bad
  let A := wins R U x
  let F := L \ P
  let z : ℤ := M+ (S:ℤ)+r
  let u : ℤ := (S:ℤ)-2*r
  let m : ℤ := (M:ℤ)-2*r
  have ga : G ⊆ A := filter_subset _ _
  have au : A ⊆ U := filter_subset _ _
  have lu : L ⊆ U := filter_subset _ _
  have fl : F ⊆ L := sdiff_subset
  have ca : (A.card:ℤ) = z := by unfold A z;omega
  have cl : (L.card:ℤ) = M+(S:ℤ)-1-r := by have := tour.degrees hx;unfold L;omega
  have each (y) (j : y ∈ L) :
      (M:ℤ)+S-1-r+(if y ∈ F then (S:ℤ) else 0) ≤
      ((wins (flip R) A y).card:ℤ)+((wins (flip R) L y).card:ℤ) := by
    have d := tour.degrees (lu j)
    have dy := mx y (lu j)
    rw [show ((wins (flip R) A y).card:ℤ)+((wins (flip R) L y).card:ℤ) = _ from
      ((tour.split_wins hx).2 y j).symm]
    split
    · rename_i i
      have h : (wins R U y).card < M :=
        lt_of_not_ge (fun h => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨j,h⟩))
      omega
    omega
  have tot := sum_le_sum each
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset fl,sum_add_distrib] at tot
  change (L.card:ℤ)*(M+(S:ℤ)-1-r)+(F.card:ℤ)*S ≤ arcs (flip R) L A + arcs (flip R) L L at tot
  have inn := (tour.restrict lu).internal
  rw [arcs_flip,arcs_flip,cl] at tot
  rw [cl] at inn
  let allow := fun y => (e:ℤ) + if y ∈ G then u+F.card-e else 0
  have bound (y) (i : y ∈ A) (more : allow y < ((wins R L y).card:ℤ)) :
      ((wins R U y).card:ℤ) ≤ allow y + ((M:ℤ)-e)-1 := by
    by_cases g : y ∈ G
    · have sub : wins R L y ⊆ wins R P y ∪ F := by
        intro w j
        by_cases yes : w ∈ P
        · exact mem_union_left _ (mem_filter.mpr ⟨yes,(mem_filter.mp j).2⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp j).1,yes⟩)
      have c := (card_le_card sub).trans (card_union_le _ _)
      have d := short y g
      simp only [allow,if_pos g,u] at more
      omega
    simp only [allow,if_neg g] at more ⊢
    have ng : ¬ ((M:ℤ)-1 ≤ ((wins R U y).card:ℤ) ∧ (e:ℤ) ≤ ((wins R L y).card:ℤ)) :=
      fun h => g (mem_filter.mpr ⟨i,h⟩)
    omega
  have high := tour.allowance au lu (tour.split_wins hx).1 allow ((M:ℤ)-e) bound
  have su : ∑ y ∈ A, allow y = z*e + (G.card:ℤ)*(u+F.card-e) := by
    unfold allow
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset ga,ca]
  rw [su] at high
  have mm : (G.card:ℤ) ≤ m := by unfold m;omega
  have g1 := mul_le_mul_of_nonneg_right mm (show 0 ≤ u-e by unfold u;omega)
  have g2 := mul_le_mul_of_nonneg_right (show (G.card:ℤ) ≤ S by omega) (show (0:ℤ) ≤ F.card by omega)
  have gap := outerGap M S r e (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold m u at g1
  unfold z u at high
  linarith only [high,tot,inn,gap,g1,g2]
end SumnerCut
end
