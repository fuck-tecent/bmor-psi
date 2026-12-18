import Conjectures.MathEncyclopedia.SumnerTournament.Part045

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fillNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (big : S.card ≤ U.card)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (cs : C ⊆ S) (ec : E ⊆ C) (removed : S \ C ⊆ neg D S o)
    (parents : ∀ x ∈ S \ C, ∀ y ∈ S, D x y → y ∈ E)
    (start' : Roots D R C E U A) : Roots D R S E U A := by
  obtain ⟨g,cg,gu,ga⟩ := start'
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ E.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,gu,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr cs,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx := removed (mem_sdiff.mpr ⟨xs,fun m => xf (cf m)⟩)
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc := parents x (mem_sdiff.mpr ⟨xs,fun m => xf (cf m)⟩) y (fs yf) xy
      have hy := fa (mem_image_of_mem f yc)
      have h := deg _ hy
      have size := (hf.restrict (erase_subset y F)).size
      rw [card_erase_of_mem yf] at size
      have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
      obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image f).card < (wins (flip R) U (f y)).card by omega)
      refine ⟨v,(mem_filter.mp hv).1,?_,fun w hw xw => uniq y (fs yf) w (fs hw) xy xw ▸ (mem_filter.mp hv).2⟩
      intro m
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      by_cases a : w=y
      · subst w;exact tour.irrefl (sub hy) (mem_filter.mp hv).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
    · obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image f).card < U.card by rw [hf.size];omega)
      exact ⟨v,hv,ne,fun y a b => (e ⟨y,a,b⟩).elim⟩
  obtain ⟨v,hv,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr x d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using xf) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun h => (src ⟨z,fs hz,h⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_⟩
    · rw [image_union,image_congr lf,image_congr lv,image_singleton]
      exact union_subset fu (singleton_subset_iff.mpr hv)
    · rwa [image_congr (fun z hz => lf z (cf (ec hz)))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega
variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem separateLeaves (av : D o v) {x y : W} (i : x ∈ neg D (B v o) o)
    (j : y ∈ negativeLeaves (flip D) (B v o) o) (d : D x y) : False := by
  have c := h.cut (h.ori.edge av).symm
  obtain ⟨xs,xn,na,uniq⟩ := mem_filter.mp i
  obtain ⟨ys,yn,nb,uniq'⟩ := mem_filter.mp (mem_filter.mp j).1
  have p : ∀ z, z ≠ x ∧ z ≠ y := by
    apply propagate h.tree (a:=o) (P:=fun z => z ≠ x ∧ z ≠ y) ⟨xn.symm,yn.symm⟩
    intro a b prev e
    constructor
    · rintro rfl
      have m : a ∈ B v o := by by_contra no;exact xn (c.cross xs no e.symm).1
      exact prev.2 (uniq _ m _ ys ((h.ori.dir e.symm).mpr (fun l => na ⟨_,m,l⟩)) d)
    rintro rfl
    have m : a ∈ B v o := by by_contra no;exact yn (c.cross ys no e.symm).1
    exact prev.1 (uniq' _ m _ xs ((h.ori.reverse.dir e.symm).mpr (fun l => nb ⟨_,m,l⟩)) d)
  exact (p x).1 rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bothLeaves [DecidableRel R] (av : D o v) (pos : 0 < A.card) (t : Tournament R U) (sub : A ⊆ U)
    (small : (B v o).card < N+1) (big : (B v o).card ≤ U.card)
    (en : 2*(B v o).card ≤ A.card+2*((neg D (B v o) o).card+
      (negativeLeaves (flip D) (B v o) o).card)+2)
    (deg : ∀ z ∈ A, (B v o).card ≤ (wins R U z).card+(neg D (B v o) o).card+1 ∧
        (B v o).card ≤ (wins (flip R) U z).card+1) :
    Roots D R (B v o) {o} U A := by
  let S := B v o
  let J := neg D S o
  let P := negativeLeaves (flip D) S o
  let C := S \ J
  let E := C \ P
  have js : J ⊆ S := filter_subset _ _
  have ps : P ⊆ C := by
    intro x hx
    obtain ⟨m,y,i,d⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun l => (mem_filter.mp l).2.2.1 ⟨y,i,d⟩⟩
  have oc : o ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge av).symm).inside,
    fun m => (mem_filter.mp m).2.1 rfl⟩
  have oe : o ∈ E := mem_sdiff.mpr ⟨oc,fun m => (mem_filter.mp (mem_filter.mp m).1).2.1 rfl⟩
  have c : C.card = S.card-J.card := card_sdiff_of_subset js
  have r : E.card = C.card-P.card := card_sdiff_of_subset ps
  have j := card_le_card js
  have p := card_le_card ps
  change S.card < _ at small
  change S.card ≤ _ at big
  change 2*S.card ≤ A.card+2*(J.card+P.card)+2 at en
  obtain ⟨g,cg,ga⟩ := h.ih E A (by omega) (t.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  have first : Roots (flip D) (flip R) C E U A := by
    apply fillNeg (o:=o) h.ori.reverse t.reverse sub (by omega) _ sdiff_subset (Subset.refl _) _ _
      ⟨g,cg.reverse,ga.trans sub,ga⟩
    · intro z hz
      have a : S.card ≤ (wins R U z).card+J.card+1 := (deg z hz).1
      change C.card ≤ (wins R U z).card+1
      omega
    · intro x m
      obtain ⟨xc,ne⟩ := mem_sdiff.mp m
      have xp : x ∈ P := by by_contra no;exact ne (mem_sdiff.mpr ⟨xc,no⟩)
      obtain ⟨_,n,src,l⟩ := mem_filter.mp (mem_filter.mp xp).1
      exact mem_filter.mpr ⟨xc,n,fun ⟨y,i,d⟩ => src ⟨y,(mem_sdiff.mp i).1,d⟩,
        fun a i b j => l a (mem_sdiff.mp i).1 b (mem_sdiff.mp j).1⟩
    intro x m y i d
    exact mem_sdiff.mpr ⟨i,fun l => (mem_filter.mp (mem_filter.mp l).1).2.2.1
      ⟨x,(mem_sdiff.mp (mem_sdiff.mp m).1).1,d⟩⟩
  obtain ⟨l,cl,lu,la⟩ := first
  have rj : S \ C ⊆ J := fun _ m => by
    by_contra x
    exact (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,x⟩)
  have par : ∀ x ∈ S \ C, ∀ y ∈ S, D x y → y ∈ E := by
    intro x m y i d
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨i,fun j => (mem_filter.mp j).2.2.1 ⟨x,(mem_sdiff.mp m).1,d⟩⟩,
      fun j => separateLeaves h av (rj m) j d⟩
  obtain ⟨b,cb,bu,ba⟩ := fillNeg h.ori t sub big (fun z m => (deg z m).2)
    (show C ⊆ S from sdiff_subset) (show E ⊆ C from sdiff_subset) rj par ⟨l,cl.reverse,lu,la⟩
  exact ⟨b,cb,bu,(image_mono _ (singleton_subset_iff.mpr oe)).trans ba⟩
end SumnerCut.Mixed
end
