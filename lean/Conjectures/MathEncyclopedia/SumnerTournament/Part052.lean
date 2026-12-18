import Conjectures.MathEncyclopedia.SumnerTournament.Part051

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
set_option maxHeartbeats 4000000 in
theorem softQuota (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (minor : 2*(group B o (rest D o v u)).card < (B o u).card) :
    Quota (N+1) D R (B v o) {o} (max (reachQuota D (B v o) o) (group B o (rest D o v u)).card) := by
  classical
  intro U A t sub big many
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ m at lo
  change m ≤ k at major
  change 2*s < m at minor
  change (B v o).card+max (reachQuota D (B v o) o) s ≤ A.card at many
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have half : 2*(B o u).card ≤ N+1 := by change 2*m ≤ _;omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  have us := sx (h.cut (h.ori.edge a)).inside
  have uo := reach_step (reach_root os) us a
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,le,cap,_,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  by_cases high : ∃ x ∈ A, m+s+q ≤ (wins R U x).card
  · obtain ⟨x,xa,d⟩ := high
    exact sourceQ h src av t big qo (sub xa) xa (by omega)
  push Not at high
  obtain ⟨g,cg,ga,_⟩ := plantSource h src os a us (t.restrict sub) (by omega)
  have ua := ga (mem_image_of_mem _ uo)
  have oa := ga (mem_image_of_mem _ (reach_root os))
  have excessBound (x) (i : x ∈ A) : (B v o).card+s ≤ (wins (flip R) U x).card+1 ∧
      (B v o).card+(B o u).card ≤ (wins (flip R) U x).card+1+reachQuota D (B o u) u := by
    have d := high x i
    have deg := t.degrees (sub i)
    change _ ∧ (B v o).card+m ≤ _+P
    omega
  have deg := fun z hz => excessBound (g z) (ga (mem_image_of_mem _ hz))
  have direct' := direct (A:=A) h src a os sx (s:=s) sc half small t big le cg (ga.trans sub) deg
  have d := t.degrees (sub ua)
  by_cases ok : (B v o).card+e ≤ (wins (flip R) U (g u)).card+1
  · exact direct' ok oa
  let M := U.card-2*(m+s)
  have lb : k ≤ M := by unfold M;omega
  have ex : M < q+e := by
    have z := high (g u) ua
    unfold M;omega
  let i := (group B u (ins D o u)).card
  let b := (side D B u).card
  have sz : m=b+i+1 := dims h a
  change e ≤ i-2 at cap
  have ch : P+e ≤ b+2*(neg D (B v o) o).card+2 := charge (p:=P) rfl (by omega) (by omega)
  have hh : U.card = 2*(m+s)+M := by unfold M;omega
  have score := high (g u) ua
  by_cases plenty : i+e+s+1 ≤ (wins (flip R) U (g u)).card
  · exact swapRegion h a os sx (s:=s) sc small t big qi cg (ga.trans sub) (fun z j => (deg z j).1)
      plenty (by change 2*b+s ≤ _;omega) oa
  have count : m ≤ 2*(neg D (B v o) o).card+1 := by omega
  exact placeNeg h.ori t sub os (fun x j => by have := (excessBound x j).1;omega)
    h.ih small (by omega) (by omega) (by omega)
end SumnerCut.Mixed
end
