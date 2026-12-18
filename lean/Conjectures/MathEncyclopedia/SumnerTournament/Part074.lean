import Conjectures.MathEncyclopedia.SumnerTournament.Part073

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [Fintype W] in
set_option maxHeartbeats 4000000 in
theorem saveFrom [DecidableRel R] (ori : Arcs T D)
    {J : Finset W} {L : Finset V}
    (t : Tournament R U) (sub : A ⊆ U) (lu : L ⊆ U)
    (tr : Trim (flip D) S J) (arc : ∀ z ∈ J, ∃ y ∈ S, D y z)
    (deg : ∀ z ∈ A, S.card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card)
    (g : W → V) (cg : CopyOn D R (S \ J) g) (gu : (S \ J).image g ⊆ U)
    (ca : C ⊆ S \ J) (ga : C.image g ⊆ A)
    (parents : ∀ z ∈ J, ∀ y, D y z → y ∈ C)
    (pre : p ≤ ((S \ J).image g ∩ L).card) (en : e ≤ J.card+p) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ C.image f ⊆ A ∧
      e ≤ (S.image f ∩ L).card := by
  let Z := S \ J
  let ok := fun F : Finset W => Z ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧
    C.image f ⊆ A ∧ min e (F.card-Z.card+p) ≤ (F.image f ∩ L).card
  have start : ok Z := ⟨Subset.rfl,g,cg,gu,ga,by rw [Nat.sub_self,zero_add];exact (min_le_right _ _).trans pre⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa,count⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    have size : Z.card = S.card-J.card := card_sdiff_of_subset tr.1
    have le := card_le_card tr.1
    exact ⟨f,hf,fu,fa,by omega⟩
  obtain ⟨z,zs,zf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have m : z ∈ J := by by_contra no;exact zf (cf (mem_sdiff.mpr ⟨zs,no⟩))
  obtain ⟨no,uniq,par⟩ := tr.2 z m
  obtain ⟨y,_,yz⟩ := arc z m
  have yc := par y yz
  have yf := cf yc
  have hy := fa (mem_image_of_mem _ (parents z m y yz))
  obtain ⟨d1,d2⟩ := deg _ hy
  obtain ⟨v,hv,ne,rv,vl⟩ : ∃ v ∈ U, v ∉ F.image f ∧ R (f y) v ∧
      ((F.image f ∩ L).card < e → v ∈ L) := by
    by_cases low : (F.image f ∩ L).card < e
    · obtain ⟨v,i,n⟩ := exists_mem_notMem_of_card_lt_card (low.trans_le d2)
      obtain ⟨j,d⟩ := mem_filter.mp i
      exact ⟨v,lu j,fun k => n (mem_inter.mpr ⟨k,j⟩),d,fun _ => j⟩
    have size := (hf.restrict (erase_subset y F)).size
    rw [card_erase_of_mem yf] at size
    have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
    obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ((F.erase y).image f).card < (wins R U (f y)).card by omega)
    refine ⟨v,(mem_filter.mp hv).1,?_,(mem_filter.mp hv).2,fun h => (low h).elim⟩
    intro j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp j
    by_cases a : w=y
    · subst w;exact t.irrefl (sub hy) (mem_filter.mp hv).2
    exact n (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
  have one : CopyOn D R {z} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr z d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using zf) (by simpa using ne) (by
    intro x hx w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => by rw [uniq x y d yz];exact rv,fun h => (no ⟨x,h⟩).elim⟩)
  have ext : (F ∪ {z}).image l = insert v (F.image f) := by
    rw [image_union,image_congr lf,image_congr lv,image_singleton,union_comm,singleton_union]
  have inc : F.image f ∩ L ⊆ insert v (F.image f) ∩ L :=
    inter_subset_inter (subset_insert _ _) Subset.rfl
  have good : ok (F ∪ {z}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_,?_⟩
    · rw [ext];exact insert_subset hv fu
    · rwa [image_congr (fun z hz => lf z (cf (ca hz)))]
    rw [ext,card_union_of_disjoint (by simpa using zf),card_singleton]
    by_cases k : (F.image f ∩ L).card < e
    · have le := card_le_card (insert_subset (mem_inter.mpr ⟨mem_insert_self _ _,vl k⟩) inc)
      rw [card_insert_of_notMem (fun i => ne (mem_inter.mp i).1)] at le
      omega
    exact le_trans (by omega) (card_le_card inc)
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr zs)),good⟩)
  rw [card_union_of_disjoint (by simpa using zf),card_singleton] at h
  omega
end SumnerCut.Mixed
end
