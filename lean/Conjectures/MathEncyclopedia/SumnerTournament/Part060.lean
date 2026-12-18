import Conjectures.MathEncyclopedia.SumnerTournament.Part059

section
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
omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem goodPred {x : V} (xh : x ∈ H) (top : (wins R H x).card = N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p) (e : ℕ) :
    ∃ G ⊆ wins R H x, N ≤ G.card+3*p+2*e+1 ∧
      ∀ y ∈ G, e ≤ (wins (flip R) (wins (flip R) H x) y).card := by
  let L := wins (flip R) H x
  let A := wins R H x
  let G := A.filter fun y => e ≤ (wins (flip R) L y).card
  let Z := A \ G
  have sub : G ⊆ A := filter_subset _ _
  have za : Z ⊆ A := sdiff_subset
  have ah : A ⊆ H := filter_subset _ _
  have lh : L ⊆ H := filter_subset _ _
  have dis : Disjoint A L := by
    apply Finset.disjoint_left.mpr
    intro y i j
    have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp i).2
    exact (h.tour.arc xh (ah i) ne).mp (mem_filter.mp i).2 (mem_filter.mp j).2
  have sz : A.card+L.card+1=2*N := (h.tour.degrees xh).trans h.host
  change A.card=N+p at top
  have bound (y) (i : y ∈ Z) : ((wins R Z y).card : ℤ) ≤ 2*(p:ℤ)+e := by
    have yj := za i
    have yh := ah yj
    have bad : (wins (flip R) L y).card < e :=
      lt_of_not_ge fun m => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨yj,m⟩)
    have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z hz
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis yj hz
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz, (h.tour.arc (lh hz) yh ne.symm).mpr b⟩)
    have l := (card_le_card cover).trans (card_union_le _ _)
    have d := win_disjoint_add (R:=R) (za.trans ah) lh (dis.mono_left za) y
    have m := mx y yh
    omega
  have ar : arcs R Z Z ≤ ∑ _ ∈ Z, (2*(p:ℤ)+e) := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at ar
  have int := (h.tour.restrict (za.trans ah)).internal
  have sm : Z.card ≤ 4*p+2*e+1 := by
    by_contra! n
    have a : 0 < (Z.card:ℤ) := by omega
    have b : 0 < (Z.card:ℤ)-1-2*(2*(p:ℤ)+e) := by omega
    nlinarith only [mul_pos a b,ar,int]
  have c : Z.card = A.card-G.card := card_sdiff_of_subset sub
  exact ⟨G,sub,by omega,fun _ i => (mem_filter.mp i).2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negPay (a : D o u) (small : (B o u).card < N+1)
    {x : V} (xh : x ∈ H) (top : (wins R H x).card = N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p)
    (wide : (B o u).card+p+1 ≤ N)
    (cost : e ≤ (negativeLeaves D (B o u) u).card)
    (many : 2*((B o u).card-(negativeLeaves D (B o u) u).card)+3*p+2*e+1 ≤ N) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      e ≤ ((B o u).image f ∩ wins (flip R) H x).card := by
  let J := negativeLeaves D (B o u) u
  let C := B o u \ J
  obtain ⟨G,gx,gc,good⟩ := goodPred h xh top mx e
  have wu : wins R H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have lu : wins (flip R) H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have tr : Trim D (B o u) J := by
    have sub : J ⊆ B o u := (filter_subset _ _).trans (filter_subset _ _)
    have c := h.cut (h.ori.edge a)
    refine ⟨sub,?_⟩
    intro z hz
    obtain ⟨zs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hz).1
    have near (y) (e : T.Adj z y) : y ∈ B o u := by
      by_contra out
      exact ne (c.cross zs out e).1
    refine ⟨fun ⟨x,d⟩ => no ⟨x,near _ (h.ori.edge d).symm,d⟩,
      fun x y dx dy => uniq x (near _ (h.ori.edge dx)) y (near _ (h.ori.edge dy)) dx dy,?_⟩
    intro y d
    exact mem_sdiff.mpr ⟨near _ (h.ori.edge d),fun m =>
      (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨z,zs,d⟩⟩
  have cc : C.card = (B o u).card-J.card := card_sdiff_of_subset tr.1
  have fit := h.ih.twice (show C.card < N+1 by omega) (h.tour.restrict (gx.trans (filter_subset _ _)))
    (by rw [cc];unfold J;omega)
  have deg : ∀ z ∈ G, (B o u).card ≤ (wins (flip R) (H.erase x) z).card+1 ∧
      e ≤ (wins (flip R) (wins (flip R) H x) z).card := by
    intro z hz
    have zh := (mem_filter.mp (gx hz)).1
    have k := h.tour.degrees zh
    have m := mx z zh
    have cut : (wins (flip R) H z).erase x ⊆ wins (flip R) (H.erase x) z := by
      intro y i
      obtain ⟨n,j⟩ := mem_erase.mp i
      obtain ⟨l,d⟩ := mem_filter.mp j
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,l⟩,d⟩
    have size := card_le_card cut
    rw [card_erase_eq_ite] at size
    rw [h.host] at k
    exact ⟨by split at size <;> omega,good z hz⟩
  obtain ⟨f,cf,fu,fa,pay⟩ := saveLeaves h.ori.reverse (h.tour.restrict (erase_subset x H)).reverse (gx.trans wu)
    lu tr (fun _ i => (mem_filter.mp i).2) deg (by obtain ⟨g,c,l⟩ := fit;exact ⟨g,c.reverse,l⟩) cost
  have uc : u ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge a)).inside,
    fun j => (mem_filter.mp (mem_filter.mp j).1).2.1 rfl⟩
  exact ⟨f,cf.reverse,fu,(mem_filter.mp (gx (fa (mem_image_of_mem _ uc)))).2,pay⟩
end SumnerCut.Mixed
end
