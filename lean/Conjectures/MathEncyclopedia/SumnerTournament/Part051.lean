import Conjectures.MathEncyclopedia.SumnerTournament.Part050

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 4000000 in
theorem sinkQuotaBoth (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z)
    (lo2 : 3 ≤ (B o u).card)
    (lo : 3 ≤ (B o v).card)
    (minor : 2*(group B o (rest D o v u)).card < (B o v).card)
    (minor' : 2*(group B o (rest D o v u)).card < (B o u).card)
    (half : 2*(B o u).card ≤ N+1) (half' : 2*(B o v).card ≤ N+1)
    (choice : ((B o v).card ≤ (B o u).card ∧ p=(group B o (rest D o v u)).card+1) ∨
      ((B o u).card ≤ (B o v).card ∧ p=0)) :
    Quota (N+1) D R (B v o) {o} p := by
  classical
  intro U' A' t' sub' big' many'
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ k at lo
  change 3 ≤ m at lo2
  change (k ≤ m ∧ p=s+1) ∨ (m ≤ k ∧ p=0) at choice
  change 2*s < m at minor'
  change 2*k ≤ _ at half'
  change 2*s < k at minor
  change 2*m ≤ _ at half
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,_,cap,le,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have pos : k ≤ m → 0 < P := by
    intro major
    apply quotaPos h src a half
    intro w j
    by_cases c : w=v
    · subst w;change k ≤ m+2;omega
    have l := mem_erase.mp j
    have r : w ∈ rest D o v u := mem_erase.mpr ⟨l.1,mem_erase.mpr ⟨c,l.2⟩⟩
    have b : (B o w).card ≤ s := card_le_card (subset_branch r)
    change _ ≤ m+2;omega
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  have side0 : side D B u = ∅ := sinkSide sink
  have z := dims h a
  rw [side0,card_empty] at z charge
  let i := (group B u (ins D o u)).card
  change m=0+i+1 at z
  change e ≤ i-2 at cap
  let J := (neg D (B v o) o).card
  let L := J+(negativeLeaves (flip D) (B v o) o).card
  have pl : P ≤ J := sinkLeaves h a sink sx
  change e ≤ L at le
  obtain ⟨A,aa,cs⟩ := exists_subset_card_eq many'
  obtain ⟨U,sub,uu,hh⟩ := exists_subsuperset_card_eq (aa.trans sub') (n:=2*(m+s)+k)
    (by omega) (by omega)
  have t := t'.restrict uu
  have big : N+1+(B v o).card ≤ U.card+2 := by omega
  suffices sol : Roots D R (B v o) {o} U A by
    obtain ⟨g,cg,gu,ga⟩ := sol
    exact ⟨g,cg,gu.trans uu,ga.trans aa⟩
  have alt := SumnerSinkBoth.sink_cut A U (wins R U) m k s (↑m+↑s) N U.card P q e J L p
    (by omega) (by omega) (by omega) (by omega) (by
      rcases choice with ⟨h,_⟩|h
      · have := pos h;omega
      omega) rfl (by omega) (by omega)
    (by omega) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro he hp; have l := charge (p:=P) rfl (by omega) (by omega);change P+e ≤ 0+2*J+2 at l;omega)
    (by unfold L;omega) (by omega) (fun _ _ => filter_subset _ _)
    (winsArc t sub) (fun _ j l => t.irrefl (sub j) (mem_filter.mp l).2)
  rcases alt with ⟨x,xa,dx⟩|⟨_,pred⟩|⟨x,xa,y,ya,xy,dx,dy⟩|⟨G,gs,len,pred⟩|
    ⟨G,gs,len,positive,degs⟩|⟨x,xa,y,ya,xy,_,δ,dl,du,dx,common,pred⟩
  · exact sourceQ h src av t big qo (sub xa) xa (by omega)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi sub Subset.rfl (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub ya)
    omega
  · have d := t.degrees (sub ya)
    have cg : CopyOn D R (insert u ∅) (fun _ => y) := by
      constructor
      · simp
      · intro i j r l d
        simp only [mem_insert,notMem_empty,or_false] at r l
        subst i;subst j;exact (h.ori.irr u d).elim
    exact fan h src av a ne t big qi rfl rfl xa (sub xa) (empty_subset _) cg (by simpa using xy)
      (by rw [card_empty];change 2*s+0+1 ≤ _;omega) (Nat.zero_le _) (Or.inl rfl)
      (Or.inl ⟨side0.symm,by rw [card_empty];change i+e+s+0+1 ≤ (wins (flip R) U y).card;omega⟩)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi (gs.trans sub) gs (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub (gs ya))
    omega
  · obtain ⟨g,cg,gu,gg⟩ := bothLeaves h av positive t (gs.trans sub) small (by omega)
      (by change 2*(B v o).card ≤ G.card+2*L+2;omega) (by
        intro y ya
        have l := degs y ya
        have d := t.degrees (sub (gs ya))
        change (B v o).card ≤ _+J+1 ∧ _
        omega)
    exact ⟨g,cg,gu,gg.trans gs⟩
  have d := t.degrees (sub ya)
  have ly := card_le_card (show wins R U x ∩ wins R U y ⊆ wins R U y from inter_subset_right)
  exact simpleFan h src av a ne t big qi (s:=s) rfl xa (sub xa) xy (by omega)
    (δ:=δ.toNat) (by omega) (Or.inr (by omega)) (by rw [side0,card_empty];omega)
    (by change i+e+s+1 ≤ _;omega)
end SumnerCut.Mixed
end
