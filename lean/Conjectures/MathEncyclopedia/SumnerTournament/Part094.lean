import Conjectures.MathEncyclopedia.SumnerTournament.Part093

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

omit [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fixedRestore [DecidableRel R] (ori : Arcs T D)
    {J : Finset W} (t : Tournament R U)
    (tr : Trim (flip D) S J) (arc : ∀ z ∈ J, ∃ y ∈ S, D y z)
    (g : W → V) (cg : CopyOn D R (S \ J) g) (gu : (S \ J).image g ⊆ U)
    (deg : ∀ z ∈ J, ∀ y, D y z → S.card ≤ (wins R U (g y)).card+1) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ ∀ z ∈ S \ J, f z=g z := by
  let Z := S \ J
  let ok := fun F : Finset W => Z ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ ∀ z ∈ Z, f z=g z
  have start : ok Z := ⟨Subset.rfl,g,cg,gu,fun _ _ => rfl⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,fa⟩
  obtain ⟨z,zs,zf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have m : z ∈ J := by by_contra no;exact zf (cf (mem_sdiff.mpr ⟨zs,no⟩))
  obtain ⟨no,uniq,par⟩ := tr.2 z m
  obtain ⟨y,_,yz⟩ := arc z m
  have yc := par y yz
  have yf := cf yc
  have d1 := deg z m y yz
  rw [← fa y yc] at d1
  have size := (hf.restrict (erase_subset y F)).size
  rw [card_erase_of_mem yf] at size
  have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
  obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ((F.erase y).image f).card < (wins R U (f y)).card by omega)
  have hvu := (mem_filter.mp hv).1
  have rv := (mem_filter.mp hv).2
  have ne : v ∉ F.image f := by
    intro j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp j
    by_cases a : w=y
    · subst w;exact t.irrefl (fu (mem_image_of_mem _ yf)) (mem_filter.mp hv).2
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
  have good : ok (F ∪ {z}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,fun w j => (lf w (cf j)).trans (fa w j)⟩
    rw [ext];exact insert_subset hvu fu
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr zs)),good⟩)
  rw [card_union_of_disjoint (by simpa using zf),card_singleton] at h
  omega
end SumnerCut.Mixed
end
