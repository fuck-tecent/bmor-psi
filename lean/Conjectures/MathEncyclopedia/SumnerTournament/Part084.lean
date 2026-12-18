import Conjectures.MathEncyclopedia.SumnerTournament.Part083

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [Fintype W] [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem freeSite [DecidableRel R] (t : Tournament R U) (sub : A ⊆ U)
    (many : 2*p+1 ≤ U.card+2*A.card) (pos : 0 < A.card)
    (mx : ∀ y ∈ U, (wins R U y).card ≤ p) (cap : U.card ≤ 2*p+1) :
    ∃ y ∈ A, U.card ≤ (wins R U y).card+p+1+(U.card-2*A.card) ∧
      U.card ≤ (wins (flip R) U y).card+p+1 := by
  by_contra! bad
  have each (y) (j : y ∈ U) : ((wins R U y).card : ℤ) ≤
      (p:ℤ) - (if y ∈ A then (2*(p:ℤ)+2-U.card+(↑(U.card-2*A.card):ℤ)) else 0) := by
    have d := mx y j
    split
    · rename_i i
      have e := t.degrees j
      by_cases ok : U.card ≤ (wins R U y).card+p+1+(U.card-2*A.card)
      · have := bad y i ok
        omega
      omega
    omega
  have l := sum_le_sum each
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub] at l
  change arcs R U U ≤ (U.card:ℤ)*p - (A.card:ℤ)*(2*(p:ℤ)+2-U.card+(↑(U.card-2*A.card):ℤ)) at l
  have z : 0 < (A.card:ℤ) := by omega
  by_cases more : U.card ≤ 2*A.card
  · have prod := mul_nonneg (show 0 ≤ 2*(A.card:ℤ)-U.card by omega)
      (show 0 ≤ 2*(p:ℤ)+1-U.card by omega)
    rw [Nat.sub_eq_zero_of_le more, Nat.cast_zero] at l
    linarith only [t.internal,l,prod,z]
  have prod := mul_nonneg (show 0 ≤ (U.card:ℤ)-2*A.card by omega)
    (show 0 ≤ 2*(A.card:ℤ)-(2*(p:ℤ)+1-U.card) by omega)
  rw [show (↑(U.card-2*A.card):ℤ)=(U.card:ℤ)-2*A.card by omega] at l
  linarith only [t.internal,l,prod,z]

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem followPay (a : D o u) (t : Tournament R U)
    {L : Finset V} (lu : L ⊆ U) {y : V} (yu : y ∈ U) (no : y ∉ L)
    (size : (B o u).card-1+2*e ≤ L.card)
    (co : e ≤ (side D B u).card) (ci : e ≤ (group B u (ins D o u)).card)
    (do' : 2*(side D B u).card ≤ (wins R U y).card)
    (di : 2*(group B u (ins D o u)).card ≤ (wins (flip R) U y).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
      e ≤ ((B o u).image f ∩ L).card := by
  by_cases enough : (side D B u).card+e ≤ (wins R L y).card
  · exact directPay h a t yu lu do' di co enough
  have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
    intro z j
    have ne : y ≠ z := by rintro rfl;exact no j
    by_cases b : R y z
    · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨j,(t.arc (lu j) yu ne.symm).mpr b⟩)
  have l := (card_le_card cover).trans (card_union_le _ _)
  have d := dims h a
  have eq : B o u = insert u (group B u (ins D o u) ∪ group B u (kids D u)) := by
    rw [branch_split h a,union_comm];rfl
  obtain ⟨g,cg,gu,gy,pay⟩ := directSide h.rev (C:=ins D o u) (erase_subset _ _)
    (E:=kids D u) Subset.rfl eq t.reverse yu lu di do' ci (by omega)
  exact ⟨g,cg.reverse,gu,gy,pay⟩
end SumnerCut.Mixed
end
