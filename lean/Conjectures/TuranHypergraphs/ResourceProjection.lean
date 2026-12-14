import Mathlib

noncomputable section
namespace T350
open Finset
variable {V : Type} [DecidableEq V]

lemma one (h B p : Finset V) (b : V) (d : Disjoint h B) (hb : b ∈ B) (hp : p ⊆ h) :
    insert b p ∩ B = {b} := by
  ext y
  rw [mem_inter, mem_insert, mem_singleton]
  constructor
  · intro hy
    exact hy.1.resolve_right fun e => disjoint_left.mp d (hp e) hy.2
  · rintro rfl
    exact ⟨Or.inl rfl,hb⟩

lemma two (h B q : Finset V) (a : V) (d : Disjoint h B) (ha : a ∈ h) (hq : q ⊆ B) :
    insert a q ∩ B = q := by
  ext y
  rw [mem_inter, mem_insert]
  constructor
  · rintro ⟨e,hy⟩
    exact e.resolve_left fun eq => disjoint_left.mp d ha (eq ▸ hy)
  · exact fun h => ⟨Or.inr h,hq h⟩

lemma bound : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let Pairs : Block → Fam → Block → Fam := fun B X h => (B.powersetCard 2).filter (fun q => ∃ a ∈ h, insert a q ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    (∀ A B H X, Split A B H X → ∀ h ∈ H, h ⊆ A → Disjoint (First B X h) (Second B X h) ∧ (Marks B X h).card ≤ (First B X h).card ∧ (Pairs B X h).card ≤ (Second B X h).card ∧ Adj A B X h = First B X h ∪ Second B X h)
) := by
  classical
  intro n V Block Fam All Part Base Split Marks Pairs First Second Opp Adj A B H X sp h hh sub
  have d : Disjoint h B := sp.1.1.mono sub (Subset.refl _)
  let proj : Block → Block := fun T => T ∩ B
  refine ⟨?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨b,hb,p,hp,eq⟩ := (mem_filter.mp hy).2
    obtain ⟨a,ha,q,hq,eq'⟩ := (mem_filter.mp hz).2
    have ey : proj y = {b} := by
      rw [eq]
      exact one h B p b d hb (mem_powersetCard.mp hp).1
    have ex : proj y = q := by
      rw [eq']
      exact two h B q a d ha (mem_powersetCard.mp hq).1
    have c := (mem_powersetCard.mp hq).2
    rw [← ex,ey,card_singleton] at c
    omega
  · let sing := fun b : V => ({b} : Block)
    have inj : Function.Injective sing := by
      intro a b he
      have mem : a ∈ sing a := mem_singleton_self a
      rw [he] at mem
      exact mem_singleton.mp mem
    have inc : (Marks B X h).image sing ⊆ (First B X h).image proj := by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨bb,p,hp,hx⟩ := mem_filter.mp hb
      exact mem_image.mpr ⟨insert b p,mem_filter.mpr ⟨hx,b,bb,p,hp,rfl⟩,
        one h B p b d bb (mem_powersetCard.mp hp).1⟩
    have le := (card_le_card inc).trans card_image_le
    rw [card_image_of_injective _ inj] at le
    exact le
  · have inc : Pairs B X h ⊆ (Second B X h).image proj := by
      intro q hq
      obtain ⟨qb,a,ha,hx⟩ := mem_filter.mp hq
      exact mem_image.mpr ⟨insert a q,mem_filter.mpr ⟨hx,a,ha,q,qb,rfl⟩,
        two h B q a d ha (mem_powersetCard.mp qb).1⟩
    exact (card_le_card inc).trans card_image_le
  · simp only [Adj, Opp, ite_eq_left sub]

end T350
end

theorem Conjectures.TuranHypergraphs.ResourceProjection : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let Pairs : Block → Fam → Block → Fam := fun B X h => (B.powersetCard 2).filter (fun q => ∃ a ∈ h, insert a q ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    (∀ A B H X, Split A B H X → ∀ h ∈ H, h ⊆ A → Disjoint (First B X h) (Second B X h) ∧ (Marks B X h).card ≤ (First B X h).card ∧ (Pairs B X h).card ≤ (Second B X h).card ∧ Adj A B X h = First B X h ∪ Second B X h)
) := by
  classical
  exact T350.bound
