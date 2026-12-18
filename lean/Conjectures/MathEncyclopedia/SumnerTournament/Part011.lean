import Conjectures.MathEncyclopedia.SumnerTournament.Part010

section
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def neg (D : W → W → Prop) (S : Finset W) (v : W) :=
  S.filter fun x => x ≠ v ∧ (¬∃ y ∈ S, D y x) ∧
    ∀ a ∈ S, ∀ b ∈ S, D x a → D x b → a = b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem placeNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (base : top ∈ S)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (ih : Smaller n D R) (small : S.card < n)
    (en : 2*S.card ≤ A.card + 2*(neg D S top).card + 2)
    (pos : 0 < A.card) (big : S.card ≤ U.card) :
    Roots D R S {top} U A := by
  classical
  let C := S \ neg D S top
  have tc : top ∈ C := mem_sdiff.mpr ⟨base,fun m => (mem_filter.mp m).2.1 rfl⟩
  have count : C.card = S.card - (neg D S top).card := card_sdiff_of_subset (filter_subset _ _)
  obtain ⟨g,cg,ga⟩ := ih C A (by omega) (tour.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ C.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,ga.trans sub,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,(image_mono f (singleton_subset_iff.mpr tc)).trans fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx : x ∈ neg D S top := by by_contra h;exact xf (cf (mem_sdiff.mpr ⟨xs,h⟩))
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc : y ∈ C := mem_sdiff.mpr ⟨fs yf,fun h => (mem_filter.mp h).2.2.1 ⟨x,xs,xy⟩⟩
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
    · rwa [image_congr (fun z hz => lf z (cf hz))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quota_of_neg (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (en : S.card + (reach (flip D) S top).card +
       (outLeaves (flip D) (reach (flip D) S top)).card ≤
       2*(neg D S top).card + 4 + reachQuota D S top) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  let I := reach (flip D) S top
  let e := S.card-I.card-2
  let H := ready (flip R) U A S.card e
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ip : 0 < I.card := card_pos.mpr ⟨_,reach_root base⟩
  have lp : 0 < (outLeaves (flip D) I).card := terminal_pos ori.reverse tree cut base
  have small : S.card < n := by omega
  by_cases a : I.card + (outLeaves (flip D) I).card ≤ H.card+1
  · obtain ⟨g,hg,u,m⟩ := plantReach tree ori.reverse cut ih.reverse small base tour.reverse sub
      big (elementaryCap ori.reverse cut ih.reverse small top) a
      (show H.Nonempty from card_pos.mp (by omega))
    exact ⟨g,hg.reverse,u,m⟩
  have hs : H ⊆ A := filter_subset _ _
  have co := card_sdiff_of_subset hs
  have good : ∀ z ∈ A \ H, S.card ≤ (wins (flip R) U z).card+1 := by
    intro z hz
    obtain ⟨za,nh⟩ := mem_sdiff.mp hz
    have l : ¬ S.card+e ≤ (wins R U z).card+1 := fun p => nh (mem_filter.mpr ⟨za,p⟩)
    have sum := tour.degrees (sub za)
    unfold e at l
    omega
  change S.card + I.card + (outLeaves (flip D) I).card ≤ _ at en
  have np : 0 < (A \ H).card := by
    by_contra! no
    have le := card_le_card (show I ⊆ S from reach_subset)
    have ll := card_le_card (show outLeaves (flip D) I ⊆ I from outLeaves_subset)
    have ha : A ⊆ H := by
      intro z hz
      by_contra nh
      exact (not_lt_of_ge no) (card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,nh⟩⟩)
    have cap : Cap n (flip D) (flip R) B S top e := elementaryCap ori.reverse cut ih.reverse small top
    have leNeg : (neg D S top).card ≤ S.card :=
      card_le_card (filter_subset _ _)
    have low : S.card ≤ I.card + (outLeaves (flip D) I).card - 2 := by omega
    have lob := card_le_card (show outLeaves D (reach D S top) ⊆ reach D S top from outLeaves_subset)
    have pob := terminal_pos ori tree cut base
    have eq := card_union_add_card_inter (reach D S top) I
    rw [reaches_meet tree cut ori base,card_singleton] at eq
    have diff := card_sdiff_of_subset (show reach D S top ∪ I ⊆ S from union_subset reach_subset reach_subset)
    have cd : (missed D S top).card = S.card - (reach D S top ∪ I).card := by
      unfold missed
      convert diff using 1
      congr!
    unfold reachQuota at many
    dsimp [I] at *
    omega
  obtain ⟨g,hg,u,m⟩ := placeNeg ori tour (sdiff_subset.trans sub) base good ih small
    (by omega) np (by omega)
  exact ⟨g,hg,u,m.trans sdiff_subset⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quota_of_source (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (src : ∀ y ∈ S, ¬ D y top)
    (en : S.card ≤ 2*(neg D S top).card + 2) :
    Quota n D R S {top} (reachQuota D S top) := by
  have h : reach (flip D) S top ⊆ ({top} : Finset W) := by
    intro x hx
    exact reach_induction (P := fun x => x ∈ ({top} : Finset W)) (mem_singleton_self _)
      (fun y z _ hz d hy => by rw [mem_singleton] at hy;subst y;exact (src z (reach_subset hz) d).elim) hx
  have a := card_le_card h
  rw [card_singleton] at a
  have l := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  exact quota_of_neg tree ori cut ih base half (by omega)
end SumnerCut
end
