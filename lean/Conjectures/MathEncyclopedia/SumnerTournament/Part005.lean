import Conjectures.MathEncyclopedia.SumnerTournament.Part004

section
open Finset
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Fits (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) (U : Finset V) : Prop :=
  ∃ f, CopyOn D R S f ∧ S.image f ⊆ U

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Roots (D : W → W → Prop) (R : V → V → Prop)
    (S C : Finset W) (U A : Finset V) : Prop :=
  ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ C.image f ⊆ A

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Smaller (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) : Prop :=
  ∀ (S : Finset W) (U : Finset V), S.card < n → Tournament R U →
    2*S.card-2 ≤ U.card → (S.card = 1 → U.Nonempty) → Fits D R S U

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Quota (n : ℕ) (D : W → W → Prop) (R : V → V → Prop)
    (S C : Finset W) (p : ℕ) : Prop :=
  ∀ (U A : Finset V), Tournament R U → A ⊆ U →
    n+S.card ≤ U.card+2 → S.card+p ≤ A.card → Roots D R S C U A

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Unlinked (D : W → W → Prop) (S P : Finset W) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ P → ¬D x y ∧ ¬D y x

variable {D : W → W → Prop} {R : V → V → Prop} {S P C L : Finset W}
    {U A : Finset V} {f g : W → V} {n p q : ℕ}

omit [DecidableEq W] [DecidableEq V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem CopyOn.congr (a : CopyOn D R S f) (eq : ∀ x ∈ S, g x = f x) :
    CopyOn D R S g := by
  refine ⟨?_,?_⟩
  · intro x i y j e
    exact a.inj i j (by rw [←eq x i,←eq y j]; exact e)
  · intro x y i j e
    rw [eq x i,eq y j]
    exact a.arcs i j e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem CopyOn.glue (a : CopyOn D R S f) (b : CopyOn D R P g)
    (sep : Disjoint S P) (free : Disjoint (S.image f) (P.image g))
    (across : ∀ x ∈ S, ∀ y ∈ P, (D x y → R (f x) (g y)) ∧
        (D y x → R (g y) (f x))) :
    ∃ l, CopyOn D R (S ∪ P) l ∧ (∀ x ∈ S, l x = f x) ∧ (∀ x ∈ P, l x = g x) := by
  let l : W → V := fun x => if x ∈ S then f x else g x
  have e (x) (i : x ∈ S) : l x = f x := if_pos i
  have d (x) (i : x ∈ P) : l x = g x := if_neg (disjoint_left.mp sep.symm i)
  have ab (x) (i : x ∈ S) (y) (j : y ∈ P) : f x ≠ g y := by
    intro h
    exact disjoint_left.mp free (mem_image_of_mem f i) (h.symm ▸ mem_image_of_mem g j)
  refine ⟨l,⟨?_,?_⟩,e,d⟩
  · intro x i y j h
    rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
    · exact a.inj i j ((e x i).symm.trans (h.trans (e y j)))
    · exact (ab x i y j ((e x i).symm.trans (h.trans (d y j)))).elim
    · exact (ab y j x i ((e y j).symm.trans (h.symm.trans (d x i)))).elim
    · exact b.inj i j ((d x i).symm.trans (h.trans (d y j)))
  · intro x y i j h
    rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
    · rw [e x i,e y j]; exact a.arcs i j h
    · rw [e x i,d y j]; exact (across x i y j).1 h
    · rw [d x i,e y j]; exact (across y j x i).2 h
    · rw [d x i,d y j]; exact b.arcs i j h

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Smaller.reverse (ih : Smaller n D R) : Smaller n (flip D) (flip R) := by
  intro S U lt tour bound one
  obtain ⟨f,a,b⟩ := ih S U lt tour.reverse bound one
  exact ⟨f,a.reverse,b⟩

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Smaller.twice (ih : Smaller n D R) (lt : S.card < n) (tour : Tournament R U)
    (wide : 2*S.card ≤ U.card) : Fits D R S U := by
  exact ih S U lt tour (by omega) (fun _ => card_pos.mp (by omega))

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Smaller.elementary (ih : Smaller n D R) (lt : S.card < n) (root : C ⊆ S) :
    Quota n D R S C (S.card-2) := by
  intro U A tour sub _ wide
  obtain ⟨f,a,b⟩ := ih S A lt (tour.restrict sub) (by omega) (fun _ => card_pos.mp (by omega))
  exact ⟨f,a,b.trans sub,(image_mono f root).trans b⟩

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Quota.reverse (h : Quota n D R S C p) : Quota n (flip D) (flip R) S C p := by
  intro U A tour sub u t
  obtain ⟨f,a,b,c⟩ := h U A tour.reverse sub u t
  exact ⟨f,a.reverse,b,c⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Quota.append (a : Quota n D R S C p) (b : Quota n D R P L q)
    (root : C ⊆ S) (last : L ⊆ P) (sep : Disjoint S P) (none : Unlinked D S P) :
    Quota n D R (S ∪ P) (C ∪ L) (max (p-P.card) q) := by
  intro U A tour sub wide enough
  rw [card_union_of_disjoint sep] at wide enough
  obtain ⟨f,hf,fs,fc⟩ := a U A tour sub (by omega) (by omega)
  have us := le_card_sdiff (S.image f) U
  have ms := le_card_sdiff (S.image f) A
  have sz := hf.size
  have inc : A \ S.image f ⊆ U \ S.image f := sdiff_subset_sdiff sub (Subset.refl _)
  obtain ⟨g,hg,gs,gc⟩ := b (U \ S.image f) (A \ S.image f)
    (tour.restrict sdiff_subset) inc (by omega) (by omega)
  have free : Disjoint (S.image f) (P.image g) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp (gs y)).2 x
  obtain ⟨l,h,e,d⟩ := hf.glue hg sep free (fun _ i _ j =>
    ⟨fun k => ((none i j).1 k).elim,fun k => ((none i j).2 k).elim⟩)
  refine ⟨l,h,?_,?_⟩
  · rw [image_union,image_congr e,image_congr d]
    exact union_subset fs (gs.trans sdiff_subset)
  · rw [image_union,image_congr (fun x i => e x (root i)),image_congr (fun x i => d x (last i))]
    exact union_subset fc (gc.trans sdiff_subset)

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Smaller.force (ih : Smaller n D R) (lt : S.card < n) (tour : Tournament R U)
    (wide : 2*S.card ≤ U.card) (sub : A ⊆ U) (low : p ≤ S.card)
    (many : S.card+p ≤ A.card) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ p ≤ (S.image f ∩ A).card := by
  obtain ⟨Y,hy,sz⟩ := exists_subset_card_eq many
  obtain ⟨Z,zy,zu,zz⟩ := exists_subsuperset_card_eq (hy.trans sub)
    (n:=2*S.card) (by omega) wide
  obtain ⟨f,a,b⟩ := ih.twice lt (tour.restrict zu) zz.ge
  have sum := card_union_add_card_inter (S.image f) A
  have le := card_le_card (show S.image f ∪ A ⊆ Z ∪ A from union_subset_union b (Subset.refl _))
  have bd := card_union_add_card_inter Z A
  have atLeast := card_le_card (show Y ⊆ Z ∩ A from subset_inter zy hy)
  rw [a.size] at sum
  exact ⟨f,a,b.trans zu,by omega⟩

end SumnerCut
end
