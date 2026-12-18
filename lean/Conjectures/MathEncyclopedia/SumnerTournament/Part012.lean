import Conjectures.MathEncyclopedia.SumnerTournament.Part011

section
open Finset SimpleGraph
open scoped Classical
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
omit [Fintype W] [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missed_sub : missed D S top ⊆ S := sdiff_subset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem short_side (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (range : 3*S.card ≤ n+8)
    (o : (reach D S top).card ≤ 2) (i : (reach (flip D) S top).card = 1) :
    Quota n D R S {top} (reachQuota D S top) := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  classical
  have small : S.card < n := by omega
  have ri : reach (flip D) S top = {top} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton,i])).symm
  have src : ∀ y ∈ S, ¬D y top := by
    intro y hy d
    have h : y ∈ reach (flip D) S top := reach_step (reach_root base) hy d
    rw [ri,mem_singleton] at h
    subst y;exact ori.irr _ d
  by_cases en : S.card ≤ 2*(neg D S top).card+2
  · exact quota_of_source tree ori cut ih base half src en
  by_cases tiny : S.card ≤ 7
  · by_cases a : (reach D S top).card = 1
    · have plus : Cap n D R B S top 0 := by
        intro y hy x hx _ xy
        have e : reach D S top = {top} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton,a])).symm
        rw [e,mem_singleton] at hy
        subst y;exact (src x hx xy).elim
      exact quota_of_caps tree ori cut ih small base plus
        (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
    have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
    exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top)
      (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
  have minus : Cap n (flip D) (flip R) B S top (S.card-4) := by
    intro y hy x hx nx xy
    rw [ri,mem_singleton] at hy
    subst y
    change D top x at xy
    have xt := (ori.edge xy).ne.symm
    let X := S ∩ B top x
    have c := cut (ori.edge xy)
    have xx : x ∈ X := mem_inter.mpr ⟨hx,c.inside⟩
    have sub : X ⊆ S.erase top := fun z hz => mem_erase.mpr
      ⟨by rintro rfl;exact c.outside (mem_inter.mp hz).2,(mem_inter.mp hz).1⟩
    have sz := card_le_card sub
    rw [card_erase_of_mem base] at sz
    have m := card_le_card (show missed D X x ⊆ X from missed_sub)
    have q := quota_of_missed tree ori cut ih xx (by omega) (by omega)
    have ro : reach D S top = insert x {top} := by
      refine (eq_of_subset_of_card_le (insert_subset (reach_step (reach_root base) hx xy)
        (singleton_subset_iff.mpr (reach_root base))) ?_).symm
      simpa [xt] using o
    have sx : ∀ z ∈ X, ¬D x z := by
      intro z hz xz
      have l := reach_step (reach_step (reach_root base) hx xy) (mem_inter.mp hz).1 xz
      rw [ro,mem_insert,mem_singleton] at l
      rcases l with rfl|rfl
      · exact ori.irr _ xz
      · exact ori.no xy xz
    have ou : reach D X x ⊆ ({x} : Finset W) := by
      intro z hz
      exact reach_induction (P := fun z => z ∈ ({x} : Finset W)) (mem_singleton_self _)
        (fun u v _ hv d hu => by rw [mem_singleton] at hu;subst u;exact (sx v (reach_subset hv) d).elim) hz
    have ol := card_le_card (outLeaves_subset.trans ou : outLeaves D (reach D X x) ⊆ _)
    rw [card_singleton] at ol
    let L := outLeaves (flip D) (reach (flip D) X x)
    have ls : L ⊆ X := outLeaves_subset.trans reach_subset
    have bound : L.card ≤ S.card - 3 := by
      by_contra large
      have xl : x ∉ L := by
        intro l
        have a := (outLeaves_reach (D := flip D) (reach_root xx)).mp l
        have b : reach (flip D) X x ⊆ ({x} : Finset W) := by
          intro z hz
          exact reach_induction (P := fun z => z ∈ ({x} : Finset W)) (mem_singleton_self _)
            (fun u v _ hv d hu => by rw [mem_singleton] at hu;subst u;exact (a ⟨v,reach_subset hv,d⟩).elim) hz
        have le := card_le_card (show L ⊆ {x} from outLeaves_subset.trans b)
        rw [card_singleton] at le
        omega
      have eq : L = X.erase x := eq_of_subset_of_card_le
        (fun z hz => mem_erase.mpr ⟨by rintro rfl;exact xl hz,ls hz⟩)
        (by rw [card_erase_of_mem xx];omega)
      have le : L ⊆ neg D S top := by
        intro z hz
        have zX := ls hz
        have ne : z ≠ x := by rintro rfl;exact xl hz
        have nb (w) (hw : w ∈ S) (d : T.Adj z w) : w ∈ X := by
          refine mem_inter.mpr ⟨hw,?_⟩
          by_contra out
          exact ne (c.cross (mem_inter.mp zX).2 out d).1
        have single (w) (hw : w ∈ S) (d : D z w) : w=x := by
          by_contra neq
          have wl : w ∈ L := eq.symm ▸ mem_erase.mpr ⟨neq,nb w hw (ori.edge d)⟩
          exact (outLeaves_reach (D := flip D) (outLeaves_subset wl)).mp wl ⟨z,zX,d⟩
        exact mem_filter.mpr ⟨(mem_inter.mp zX).1,(mem_erase.mp (sub zX)).1,
          fun ⟨w,hw,d⟩ => (outLeaves_reach (D := flip D) (outLeaves_subset hz)).mp hz
            ⟨w,nb w hw (ori.edge d).symm,d⟩,
          fun a ha b hb da db => (single a ha da).trans (single b hb db).symm⟩
      have l := card_le_card le
      omega
    have val : reachQuota D X x ≤ S.card - 4 := by
      unfold reachQuota
      unfold L at bound
      omega
    intro U A tour sub big many
    exact q.reverse U A tour sub big (by change X.card + _ ≤ _ at many;omega)
  by_cases a : (reach D S top).card < 2
  · have plus : Cap n D R B S top 0 := by
      intro y hy x hx _ xy
      have e : reach D S top = {top} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton];omega)).symm
      rw [e,mem_singleton] at hy
      subst y;exact (src x hx xy).elim
    exact quota_of_caps tree ori cut ih small base plus minus (by omega)
  exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top) minus (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem quota_range (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (range : 3*S.card ≤ n+8) :
    Quota n D R S {top} (reachQuota D S top) := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have ip := card_pos.mpr (show (reach (flip D) S top).Nonempty from ⟨_,reach_root base⟩)
  by_cases a : 4 ≤ (reach D S top).card + (reach (flip D) S top).card
  · have small : S.card < n := by omega
    exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top)
      (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
  by_cases b : (reach (flip D) S top).card = 1
  · exact short_side tree ori cut ih base half range (by omega) b
  have h := short_side tree ori.reverse cut ih.reverse base half range (by omega)
    (show (reach D S top).card = 1 by omega)
  rw [reachQuota_reverse] at h
  exact h.reverse
end SumnerCut
end
