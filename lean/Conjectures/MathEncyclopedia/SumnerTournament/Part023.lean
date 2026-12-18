import Conjectures.MathEncyclopedia.SumnerTournament.Part022

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

omit [Fintype W] [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair (ih : Smaller (N+1) D R)
    {L H : Finset V} {F : Finset W} (tour : Tournament R U)
    (lu : L ⊆ U) (hu : H ⊆ U) (dis : Disjoint L H)
    (q : Quota (N+1) D R I E A) (r : Quota (N+1) D R O F P)
    (ei : E ⊆ I) (fo : F ⊆ O)
    (left : I.card+A ≤ L.card) (right : O.card+P ≤ H.card)
    (sz : I.card+O.card ≤ N) (space : N+I.card+O.card ≤ U.card+1)
    (plenty : 2*I.card ≤ L.card ∨ 2*O.card ≤ H.card) :
    ∃ g k, CopyOn D R I g ∧ CopyOn D R O k ∧ I.image g ⊆ U ∧ O.image k ⊆ U ∧
      E.image g ⊆ L ∧ F.image k ⊆ H ∧ Disjoint (I.image g) (O.image k) := by
  rcases plenty with a|a
  · obtain ⟨g,cg,gl⟩ := ih.twice (show I.card < N+1 by omega) (tour.restrict lu) a
    have le := le_card_sdiff (I.image g) U
    rw [cg.size] at le
    have hl : H ⊆ U \ I.image g := fun _ m =>
      mem_sdiff.mpr ⟨hu m,fun j => disjoint_left.mp dis (gl j) m⟩
    obtain ⟨k,ck,ku,kh⟩ := r _ _ (tour.restrict sdiff_subset) hl (by omega) right
    exact ⟨g,k,cg,ck,gl.trans lu,ku.trans sdiff_subset,(image_mono _ ei).trans gl,kh,
      Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (ku j)).2 i⟩
  · obtain ⟨k,ck,kh⟩ := ih.twice (show O.card < N+1 by omega) (tour.restrict hu) a
    have le := le_card_sdiff (O.image k) U
    rw [ck.size] at le
    have ll : L ⊆ U \ O.image k := fun _ m =>
      mem_sdiff.mpr ⟨lu m,fun j => disjoint_left.mp dis m (kh j)⟩
    obtain ⟨g,cg,gu,gl⟩ := q _ _ (tour.restrict sdiff_subset) ll (by omega) left
    exact ⟨g,k,cg,ck,gu.trans sdiff_subset,kh.trans hu,gl,(image_mono _ fo).trans kh,
      Finset.disjoint_left.mpr fun _ i => (mem_sdiff.mp (gu i)).2⟩

variable (h : Bad T B D R U N)
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem graft [DecidableRel R] (sub : E ⊆ kids D o) (direct : CopyOn D R C f)
    (sep : Disjoint C (group B o E)) {g : W → V} (other : CopyOn D R (group B o E) g)
    (free : Disjoint (C.image f) ((group B o E).image g))
    (ok : E.image g ⊆ wins R U (f o)) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (∀ z ∈ C, l z=f z) ∧
      ∀ z ∈ group B o E, l z=g z := by
  apply direct.glue other sep free
  intro z hz x hx
  have c := fun (d : T.Adj x z) => group_cross h.cut (fun y m => adj h y (sub m))
    hx (disjoint_left.mp sep hz) d
  constructor
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d).symm
    exact (mem_filter.mp (ok (mem_image_of_mem g m))).2
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d)
    exact h.ori.no (kid.mp (sub m)) d |>.elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_leaf [DecidableRel R] (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (leaf : ∀ x ∉ C, (¬∃ z, D z x) ∧
      (∀ a b, D x a → D x b → a=b) ∧
      ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (f y)).card) : False := by
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ g, CopyOn D R F g ∧ F.image g ⊆ U ∧ ∀ z ∈ C, g z=f z
  obtain ⟨F,m,maxi⟩ := exists_max_image (univ.filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_univ _,Subset.rfl,f,cf,fu,fun _ _ => rfl⟩⟩
  obtain ⟨sub,g,cg,gu,eq⟩ := (mem_filter.mp m).2
  by_cases full : F=univ
  · subst F; exact h.miss ⟨g,cg,gu⟩
  obtain ⟨x,_,nx⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F,full⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F,full⟩)
  rw [card_univ,h.order] at sz
  obtain ⟨no,uniq,deg⟩ := leaf x (fun i => nx (sub i))
  have choice : ∃ b ∈ U, b ∉ F.image g ∧ ∀ y ∈ F, D x y → R b (g y) := by
    by_cases ex : ∃ y, D x y
    · obtain ⟨y,d⟩ := ex
      obtain ⟨yc,le⟩ := deg y d
      rw [←eq y yc] at le
      have size := (cg.restrict (erase_subset y F)).size
      rw [card_erase_of_mem (sub yc)] at size
      have pos := h.positive
      obtain ⟨b,hb,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image g).card < (wins (flip R) U (g y)).card by omega)
      refine ⟨b,(mem_filter.mp hb).1,?_,fun z _ e => uniq y z d e ▸ (mem_filter.mp hb).2⟩
      intro t
      obtain ⟨z,hz,rfl⟩ := mem_image.mp t
      by_cases a : z=y
      · subst z; exact h.tour.irrefl (gu (mem_image_of_mem _ hz)) (mem_filter.mp hb).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hz⟩))
    obtain ⟨b,hb,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image g).card < U.card by
      rw [cg.size,h.host];have := h.positive;omega)
    exact ⟨b,hb,ne,fun y _ d => (ex ⟨y,d⟩).elim⟩
  obtain ⟨b,hb,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => b) := by
    constructor
    · simp
    · intro i j a c d
      simp only [mem_singleton] at a c
      subst i;subst j;exact (h.ori.irr x d).elim
  obtain ⟨l,cl,lf,lb⟩ := cg.glue one (by simpa using nx) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => (no ⟨z,d⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨sub.trans subset_union_left,l,cl,?_,fun z hz => (lf z (sub hz)).trans (eq z hz)⟩
    rw [image_union,image_congr lf,image_congr lb,image_singleton]
    exact union_subset gu (singleton_subset_iff.mpr hb)
  have bound := maxi _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  rw [card_union_of_disjoint (by simpa using nx),card_singleton] at bound
  omega
end SumnerCut.Mixed
end
