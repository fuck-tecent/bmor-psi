import Mathlib
import Conjectures.TuranHypergraphs.TetrahedronOrderSixUniqueness
import Conjectures.TuranHypergraphs.TetrahedronOrderNineAndDensity
import Conjectures.TuranHypergraphs.DeCaenCliqueLowerBound

namespace TuranTriples
open Finset
variable {V : Type} [DecidableEq V]

-- Types specify the numbers of points from the three consecutive parts.
private def kind (A B C : Finset V) (i j k : ℕ) : Finset (Finset V) :=
  ((A.powersetCard i) ×ˢ ((B.powersetCard j) ×ˢ C.powersetCard k)).image
    (fun s => s.1 ∪ s.2.1 ∪ s.2.2)

private theorem splitCount {A B C : Finset V} (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C)
    (i j k : ℕ) :
    (kind A B C i j k).card = A.card.choose i * (B.card.choose j * C.card.choose k) ∧
    ∀ e ∈ kind A B C i j k,
      (e ∩ A).card = i ∧ (e ∩ B).card = j ∧ (e ∩ C).card = k ∧ e.card = i+j+k := by
  let D := (A.powersetCard i) ×ˢ ((B.powersetCard j) ×ˢ C.powersetCard k)
  let glue := fun s : Finset V × Finset V × Finset V => s.1 ∪ s.2.1 ∪ s.2.2
  have recover (s) (hs : s ∈ D) : (glue s ∩ A,glue s ∩ B,glue s ∩ C) = s ∧
      (glue s).card = i+j+k := by
    rcases s with ⟨a,b,c⟩
    simp only [D,mem_product,mem_powersetCard] at hs
    obtain ⟨⟨ha,ea⟩,⟨hb,eb⟩,hc,ec⟩ := hs
    constructor
    · simp only [Prod.mk.injEq,glue]
      rw [disjoint_left] at ab ac bc
      simp only [subset_iff] at ha hb hc
      refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [mem_union,mem_inter] <;> grind
    · unfold glue
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac.mono ha hc,bc.mono hb hc⟩),
        card_union_of_disjoint (ab.mono ha hb),ea,eb,ec]
  constructor
  · change (D.image glue).card = _
    rw [card_image_of_injOn]
    · simp [D,card_powersetCard]
    · intro s hs t ht eq
      have e := (recover s hs).1
      rw [eq,(recover t ht).1] at e
      exact e.symm
  · intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (show e ∈ D.image glue from he)
    obtain ⟨eq,sz⟩ := recover s hs
    have q : (glue s ∩ A,glue s ∩ B,glue s ∩ C) ∈ D := by rw [eq]; exact hs
    simp only [D,mem_product,mem_powersetCard] at q
    exact ⟨q.1.2,q.2.1.2,q.2.2.2,sz⟩

private def typeOK (a b c : ℕ) : Prop :=
  (a=1 ∧ b=1 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) ∨
  (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2)

private theorem noClique (A B C : Finset V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (all : ∀ v, v ∈ A ∪ B ∪ C)
    (F : Finset (Finset V)) (k : ∀ e ∈ F, typeOK (e ∩ A).card (e ∩ B).card (e ∩ C).card)
    (S : Finset V) (hs : S.card = 4) : ¬ S.powersetCard 3 ⊆ F := by
  intro bad
  have omitOne (x : V) (hx : x ∈ S) : (S.erase x) ∈ F := by
    apply bad
    rw [mem_powersetCard,card_erase_of_mem hx,hs]
    exact ⟨erase_subset _ _,rfl⟩
  have drop (U : Finset V) (x) (h : x ∈ S ∩ U) :
      (S.erase x ∩ U).card = (S ∩ U).card - 1 := by
    rw [show S.erase x ∩ U = (S ∩ U).erase x by ext; simp,card_erase_of_mem h]
  have same (U : Finset V) (x) (h : x ∉ U) : S.erase x ∩ U = S ∩ U := by
    ext y
    simp only [mem_inter,mem_erase]
    grind
  have p : 0 < (S ∩ A).card → typeOK ((S ∩ A).card - 1) (S ∩ B).card (S ∩ C).card := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨hxS,hxA⟩ := mem_inter.mp hx
    have r := k _ (omitOne x hxS)
    rw [drop A x hx,same B x (disjoint_left.mp ab hxA),same C x (disjoint_left.mp ac hxA)] at r
    exact r
  have q : 0 < (S ∩ B).card → typeOK (S ∩ A).card ((S ∩ B).card - 1) (S ∩ C).card := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨hxS,hxB⟩ := mem_inter.mp hx
    have r := k _ (omitOne x hxS)
    rw [drop B x hx,same A x (disjoint_left.mp ab.symm hxB),same C x (disjoint_left.mp bc hxB)] at r
    exact r
  have r : 0 < (S ∩ C).card → typeOK (S ∩ A).card (S ∩ B).card ((S ∩ C).card-1) := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨hxS,hxC⟩ := mem_inter.mp hx
    have v := k _ (omitOne x hxS)
    rw [drop C x hx,same A x (disjoint_left.mp ac.symm hxC),same B x (disjoint_left.mp bc.symm hxC)] at v
    exact v
  have split : S ∩ A ∪ S ∩ B ∪ S ∩ C = S := by
    ext y
    have h := all y
    simp only [mem_inter,mem_union] at *
    tauto
  have card := congrArg Finset.card split
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨ac.mono inter_subset_right inter_subset_right,bc.mono inter_subset_right inter_subset_right⟩),
    card_union_of_disjoint (ab.mono inter_subset_right inter_subset_right),hs] at card
  unfold typeOK at p q r
  omega

set_option maxHeartbeats 900000 in
private theorem sharp (n : ℕ) : ∃ F : Finset (Finset (Fin (3 * n))),
    (∀ e ∈ F, e.card = 3) ∧ (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) ∧
    2 * F.card = n ^ 2 * (5 * n - 3) := by
  obtain ⟨A,_,sa⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (3*n)))) (n := n)
    (by simp; omega)
  obtain ⟨B,sb,szb⟩ := exists_subset_card_eq (s := univ \ A) (n := n)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sa]; omega)
  let C := univ \ (A ∪ B)
  have ab : Disjoint A B := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (sb b)).2 a
  have ac : Disjoint A C := disjoint_left.mpr fun _ a c => (mem_sdiff.mp c).2 (mem_union_left _ a)
  have bc : Disjoint B C := disjoint_left.mpr fun _ b c => (mem_sdiff.mp c).2 (mem_union_right _ b)
  have szc : C.card = n := by
    unfold C
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint ab,sa,szb]
    omega
  have cover (v) : v ∈ A ∪ B ∪ C := by simp [C]
  let E := kind A B C 1 1 1
  let P := kind A B C 2 1 0
  let Q := kind A B C 0 2 1
  let R := kind A B C 1 0 2
  obtain ⟨sE,e⟩ := splitCount ab ac bc 1 1 1
  obtain ⟨sP,p⟩ := splitCount ab ac bc 2 1 0
  obtain ⟨sQ,q⟩ := splitCount ab ac bc 0 2 1
  obtain ⟨sR,r⟩ := splitCount ab ac bc 1 0 2
  have ok (x) (hx : x ∈ E ∪ P ∪ Q ∪ R) :
      x.card = 3 ∧ typeOK (x ∩ A).card (x ∩ B).card (x ∩ C).card := by
    simp only [mem_union] at hx
    unfold typeOK
    rcases hx with ((h|h)|h)|h
    · have := e _ h; omega
    · have := p _ h; omega
    · have := q _ h; omega
    · have := r _ h; omega
  refine ⟨E ∪ P ∪ Q ∪ R,fun x h => (ok x h).1,
    noClique A B C ab ac bc cover _ (fun x h => (ok x h).2),?_⟩
  have ep : Disjoint E P := by
    refine disjoint_left.mpr fun x a b => ?_
    have := e _ a
    have := p _ b
    omega
  have eq : Disjoint (E ∪ P) Q := by
    refine disjoint_left.mpr fun x a b => ?_
    have := q _ b
    rcases mem_union.mp a with i|i
    · have := e _ i; omega
    · have := p _ i; omega
  have er : Disjoint (E ∪ P ∪ Q) R := by
    refine disjoint_left.mpr fun x a b => ?_
    have := r _ b
    simp only [mem_union] at a
    rcases a with (i|i)|i
    · have := e _ i; omega
    · have := p _ i; omega
    · have := q _ i; omega
  rw [card_union_of_disjoint er,card_union_of_disjoint eq,card_union_of_disjoint ep]
  unfold E P Q R
  rw [sE,sP,sQ,sR,sa,szb,szc,Nat.choose_one_right,Nat.choose_zero_right]
  have two : n.choose 2 * 2 = n * (n-1) := by
    simpa using Nat.choose_succ_right_eq n 1
  rcases n with _|m
  · decide
  · rw [show 5*(m+1)-3=5*m+2 by omega]
    rw [Nat.add_sub_cancel] at two
    nlinarith only [congrArg (fun u => (m+1)*u) two]

end TuranTriples

theorem Conjectures.TuranHypergraphs.TetrahedronFrontierEndpoint : (by
  classical
  exact
    (∀ n : ℕ, ∃ F : Finset (Finset (Fin (3 * n))),
      (∀ e ∈ F, e.card = 3) ∧
      (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) ∧
      2 * F.card = n ^ 2 * (5 * n - 3)) ∧
    (∀ n : ℕ, n ≤ 3 → ∀ F : Finset (Finset (Fin (3 * n))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      2 * F.card ≤ n ^ 2 * (5 * n - 3)) ∧
    (∀ (n : ℕ) (F : Finset (Finset (Fin (3 * n)))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      n ^ 2 * (5 * n - 3) < 2 * F.card →
      4 ≤ n ∧
      14 * F.card ≤ 9 * (3 * n).choose 3 ∧
      18 * F.card ≤ (3 * n) * (3 * n - 1) * (6 * n - 3))) := by
  classical
  have small (n : ℕ) (hn : n ≤ 3) (F : Finset (Finset (Fin (3*n))))
      (triples : ∀ e ∈ F, e.card = 3)
      (free : ∀ S : Finset (Fin (3*n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) :
      2 * F.card ≤ n^2 * (5*n-3) := by
    have sub : F ⊆ Finset.univ.powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,triples _ he⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at card
    interval_cases n
    · change F.card ≤ 0 at card
      omega
    · change F.card ≤ 1 at card
      omega
    · have six := Conjectures.TuranHypergraphs.TetrahedronOrderSixUniqueness.2.2.1 F triples free
      omega
    · have nine := Conjectures.TuranHypergraphs.TetrahedronOrderNineAndDensity.2.1 F triples free
      omega
  refine ⟨TuranTriples.sharp,small,?_⟩
  intro n F triples free big
  have hn : 4 ≤ n := by
    by_contra! h
    exact big.not_ge (small n (by omega) F triples free)
  refine ⟨hn,Conjectures.TuranHypergraphs.TetrahedronOrderNineAndDensity.2.2
    (3*n) (by omega) F triples free,?_⟩
  rw [show 6*n = 2*(3*n) by ring]
  exact (Conjectures.TuranHypergraphs.DeCaenCliqueLowerBound (3*n) F triples).2 free
