import Conjectures.MathEncyclopedia.SumnerTournament.Part066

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableRel R] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkBound (src : ∀ z, ¬D z o) (a : D o u) (os : o ∈ S)
    (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (sink : ∀ y, ¬D u y) : reachQuota D S o ≤ s := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have i := sink_single (D:=flip D) (S:=S) (top:=o) (fun z _ => src z)
  have g : Gate D S o o u := ⟨reach_root os,us,
    fun z => (h.ori.edge a).ne (mem_singleton.mp (i z)).symm,a⟩
  have k := card_le_card ((outLeaves_subset (D:=flip D)).trans i)
  rw [card_singleton] at k
  have sub : insert o (B o u) ⊆ S := insert_subset os sx
  have count := card_sdiff_of_subset sub
  rw [card_insert_of_notMem c.outside] at count
  have sl : outLeaves D (reach D S o) ⊆ insert u (S \ insert o (B o u)) := by
    intro z m
    have zh := outLeaves_subset m
    by_cases zx : z ∈ B o u
    · have r := (g.enter h.tree h.ori h.cut os zh zx).2
      exact mem_insert.mpr (Or.inl (mem_singleton.mp (sink_single (D:=D)
        (fun y _ => sink y) r)))
    have zo : z ≠ o := by
      rintro rfl
      exact (outLeaves_reach zh).mp m ⟨u,us,a⟩
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨reach_subset zh,fun i => (mem_insert.mp i).elim zo zx⟩)
  have cap := (card_le_card sl).trans (card_insert_le _ _)
  unfold reachQuota
  omega

set_option maxHeartbeats 4000000 in
theorem mixedSourceWide (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (minor : 2*(group B o (rest D o v u)).card ≤ (B o v).card)
    (mid : (group B o (rest D o v u)).card ≤ (B o u).card)
    (vm : ∃ y, D v y) : False := by
  have comp := wideQuota h src av a ne lo major (by omega) mid
  let s := (group B o (rest D o v u)).card
  let b := (B o u).card
  let M := (B o v).card
  let Q := reachQuota D (B v o) o
  let J := (negativeLeaves (flip D) (B o u) u).card
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  have n : N=M+b+s := one_drop h src av a ne
  have dim : b=F+I+1 := dims h a
  change 3 ≤ b at lo
  change b ≤ M at major
  change 2*M ≤ _ at half
  change 2*s ≤ M at minor
  change s ≤ b at mid
  change Quota _ _ _ _ _ (max Q s) at comp
  have ok : s ≤ Q := by
    by_contra! lt
    rw [max_eq_right lt.le] at comp
    have ll := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at ll
    change M + _ = _ at ll
    apply mixedCap h av half vm _ comp (by omega)
    intro x hx
    by_cases d : N ≤ (wins R H x).card
    · have l : (wins R H x).card+2 < N+max (b-s) s := sourceScore h src av a ne major half hx d
      change _ ≤ N+M
      omega
    change _ ≤ N+M
    omega
  rw [max_eq_left ok] at comp
  obtain ⟨qlo,qhi⟩ := sourceNeighbour h src av half vm comp
  change M ≤ Q at qlo
  have co : (B v o).card=b+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change M + _ = _ at l
    omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have mix : ∃ y, D u y := by
    by_contra! sink
    have d : Q ≤ s := sinkBound h src a (h.cut (h.ori.edge av).symm).inside sx co sink
    omega
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  obtain ⟨j0,qi,_,le⟩ := listOrder h av ne.symm half (by rw [eqr];change s ≤ M;omega)
  rw [eqr] at le
  have l0 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  change j0 ≤ max (_-s) (s-2) at le
  change _ ≤ M-2 at l0
  have j : Q+1 ≤ J+s ∧ Q+1 ≤ F+s :=
    abundant h src a (h.cut (h.ori.edge av).symm).inside sx (s:=s) co mix (by change 0 < Q;omega)
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card = N+r := by unfold r;omega
  have upper : (wins R H x).card+2 < N+max (b-s) s := sourceScore h src av a ne major half xh sc
  let p := M-s-2
  let t := p-r
  have pp : p+s+2=M := by unfold p;omega
  have tt : t+r=p := by unfold t;omega
  have sh := h.host
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have direct : ∀ y ∈ wins R H x, 2*(b:ℤ) ≤ ((wins R H y).card:ℤ) →
      ((wins R (wins (flip R) H x) y).card:ℤ) < (b:ℤ)+t := by
    intro y hy wide
    by_contra! enough
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have deg := h.tour.degrees yh
    have d := du y yh
    have ne' : y ≠ x := by rintro rfl;exact h.tour.irrefl xh xy
    have sub : wins (flip R) H x ⊆ H.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_,(mem_filter.mp hz).1⟩
      rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hz).2
    have inc (D : V → V → Prop) [DecidableRel D] :
        (wins D H y).card ≤ (wins D (H.erase x) y).card+1 := by
      have l : (wins D H y).erase x ⊆ wins D (H.erase x) y := by
        intro z hz
        obtain ⟨n,j⟩ := mem_erase.mp hz
        obtain ⟨i,r⟩ := mem_filter.mp j
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,i⟩,r⟩
      have k := card_le_card l
      rw [card_erase_eq_ite] at k
      split at k <;> omega
    have f := inc R
    have g := inc (flip R)
    obtain ⟨l,cl,lu,ly,pay⟩ := directPay h a (h.tour.restrict (erase_subset x H))
      (mem_erase.mpr ⟨ne',yh⟩) sub (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
      (e:=t) (by change t ≤ F;omega) (by change F+t ≤ _;omega)
    exact paidFinish h src a qi xh cl lu (by rw [ly];exact xy)
      (by omega)
  let G := good R H x b t
  have num : (G.card:ℤ) ≤ 2*((b:ℤ)-((M:ℤ)-s))-3 := by
    by_contra! many
    obtain ⟨l,cl,lu,ly,pay⟩ := goodPay h a (by change b < _;omega) xh (e:=t)
      (by change t ≤ J;omega) (by change 2*(b-J) ≤ G.card;omega)
    exact paidFinish h src a qi xh cl lu ly (by omega)
  have eq : high R H N = low (flip R) H N := by
    ext y
    change y ∈ H.filter (fun y => (N:ℤ) ≤ ((wins R H y).card:ℤ)) ↔
      y ∈ H.filter (fun y => N ≤ (wins R H y).card)
    simp
  change (low (flip R) H N).card+Q+6 ≤ 2*(B v o).card at qhi
  rw [←eq] at qhi
  have count := h.tour.counts xh (N:=N) (u:=r) (b:=b) (by omega) (by omega) (by omega)
    (by intro y i;have := du y i;omega) (le_refl _) (le_refl _) (by omega) direct num
  have tc : (t:ℤ)=(p:ℤ)-r := by omega
  rw [tc] at count
  exact SumnerEnd.last N b ((N:ℤ)-2*b) ((M:ℤ)-s) p r (high R H N).card _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) count.1 (by simpa only [mul_sub] using count.2)
end SumnerCut.Mixed
end
