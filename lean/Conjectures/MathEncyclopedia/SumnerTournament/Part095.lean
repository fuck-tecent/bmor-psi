import Conjectures.MathEncyclopedia.SumnerTournament.Part094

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
theorem deepPay (edge : T.Adj o u)
    (sub : E ⊆ kids (flip D) u) (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (inside : group B u E ⊆ B o u) (sm : (B o u).card < N+1)
    {L : Finset V} (t : Tournament R U) (lu : L ⊆ U)
    {y : V} (yu : y ∈ U) (deg : (B o u).card ≤ (wins R U y).card+1)
    (back : 2*(group B u E).card ≤ (wins (flip R) U y).card)
    (room : e+(group B u E).card+1 ≤ (B o u).card)
    (many : 2*e ≤ A.card)
    (wide : 2*((B o u).card - reachQuota D (B o u) u - 1) ≤ A.card)
    (ay : A ⊆ wins R L y)
    (hi : ∀ z ∈ A, (B o u).card ≤ (wins R U z).card+1) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
      e ≤ ((B o u).image f ∩ L).card := by
  obtain ⟨J,tr,arc,sep,un,par,bc⟩ := pruneSide h edge sub incl inside
  let I := group B u E
  let d := min J.card ((B o u).card-(I.card+1+e))
  obtain ⟨K,kj,ks⟩ := exists_subset_card_eq (show d ≤ J.card from min_le_left _ _)
  have kt : Trim (flip D) (B o u) K := by
    refine ⟨kj.trans tr.1,?_⟩
    intro z j
    obtain ⟨a,b,c⟩ := tr.2 z (kj j)
    exact ⟨a,b,fun w e => sdiff_subset_sdiff Subset.rfl kj (c w e)⟩
  let Z := B o u \ K
  let C := Z \ I
  have iz : I ⊆ Z := fun _ j => mem_sdiff.mpr ⟨inside j,fun m => disjoint_left.mp sep (kj m) j⟩
  have ci : Disjoint C I := sdiff_disjoint
  have cz : C ⊆ Z := sdiff_subset
  have eq : C ∪ I = Z := sdiff_union_of_subset iz
  have uc : u ∈ C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(h.cut edge).inside,fun i => un (kj i)⟩,
    fun j => out h.rev u (monoG sub j)⟩
  let F := C.erase u
  have fc : F ⊆ C := erase_subset _ _
  have num : e ≤ F.card ∧ 2*F.card ≤ A.card := by
    have cnt : F.card = (B o u).card - K.card - I.card - 1 := by
      unfold F
      rw [card_erase_of_mem uc, show C.card=Z.card-I.card from card_sdiff_of_subset iz,
        show Z.card = (B o u).card - K.card from card_sdiff_of_subset kt.1]
    change reachQuota D (B o u) u ≤ J.card+I.card at bc
    change e+I.card+1 ≤ _ at room
    unfold d at ks
    omega
  have al : A ⊆ L := ay.trans (filter_subset _ _)
  have au := al.trans lu
  have ft : F.card < N+1 := (card_le_card ((fc.trans cz).trans sdiff_subset)).trans_lt sm
  obtain ⟨g,cg,ga⟩ := h.ih.twice ft (t.restrict au) num.2
  have one : CopyOn D R {u} (fun _ => y) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (h.ori.irr u d).elim
  have du : Disjoint ({u} : Finset W) F := by simp [F]
  have fr : Disjoint (({u} : Finset W).image (fun _ => y)) (F.image g) := by
    rw [image_singleton,disjoint_singleton_left]
    exact fun m => t.irrefl yu (mem_filter.mp (ay (ga m))).2
  obtain ⟨f,cf,fy,fg⟩ := one.glue cg du fr (by
    intro i hi j hj
    rw [mem_singleton] at hi
    subst i
    exact ⟨fun _ => (mem_filter.mp (ay (ga (mem_image_of_mem _ hj)))).2,fun d =>
      (mem_sdiff.mp (fc hj)).2 (subset_branch (incl j (mem_sdiff.mp (cz (fc hj))).1 d)
        (h.cut (h.ori.edge d).symm).inside) |>.elim⟩)
  have fu : f u = y := fy u (mem_singleton_self _)
  have ue : {u} ∪ F = C := by rw [singleton_union];exact insert_erase uc
  rw [ue] at cf
  have fe : C.image f = insert y (F.image g) := by
    conv_lhs => rw [←ue,image_union,image_singleton,fu,image_congr fg,singleton_union]
  have fin : C.image f ⊆ U := by rw [fe];exact insert_subset yu (ga.trans au)
  have dis : Disjoint (wins (flip R) U (f u)) (C.image f) := by
    rw [fu,fe,disjoint_insert_right]
    refine ⟨fun j => t.irrefl yu (mem_filter.mp j).2,?_⟩
    have s : F.image g ⊆ wins R U y := fun _ i =>
      mem_filter.mpr ⟨au (ga i),(mem_filter.mp (ay (ga i))).2⟩
    exact (t.split_wins yu).1.symm.mono_right s
  have lt : I.card < N+1 := (card_le_card inside).trans_lt sm
  rw [←fu] at back
  obtain ⟨l,cl,ll,lf,_,_⟩ := addFree h.rev sub cf.reverse fin ci t.reverse Subset.rfl dis
    lt back Subset.rfl (Nat.zero_le _) (by change I.card+0 ≤ _;change 2*I.card ≤ _ at back;omega)
  change CopyOn _ _ (C ∪ I) l at cl
  change (C ∪ I).image l ⊆ U at ll
  rw [eq] at cl ll
  obtain ⟨m,cm,mu,ml⟩ := fixedRestore h.ori t kt (fun z i => arc z (kj i)) l cl.reverse ll (by
    intro z j w d
    have wc : w ∈ C := mem_sdiff.mpr ⟨(kt.2 z j).2.2 w d,par z (kj j) w d⟩
    rw [lf w wc]
    by_cases q : w=u
    · rw [q,fu];exact deg
    have wf : w ∈ F := mem_erase.mpr ⟨q,wc⟩
    rw [fg w wf];exact hi _ (ga (mem_image_of_mem _ wf)))
  refine ⟨m,cm,mu,(ml _ (cz uc)).trans ((lf _ uc).trans fu),?_⟩
  have eqm : F.image m = F.image g := image_congr fun w i =>
    (ml w (cz (fc i))).trans ((lf w (fc i)).trans (fg w i))
  have subf : F.image g ⊆ (B o u).image m := by
    rw [←eqm];exact image_mono _ ((fc.trans cz).trans sdiff_subset)
  exact num.1.trans (cg.size.ge.trans (card_le_card (subset_inter subf (ga.trans al))))
end SumnerCut.Mixed
end
