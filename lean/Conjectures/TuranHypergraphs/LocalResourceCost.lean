import Mathlib

noncomputable section
namespace T364
open Finset
-- Projection argument adapted from my ResourceProjection proof, with an additional covering step.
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
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    (∀ A B H X, Legal A B H X → ∀ h ∈ H, h ⊆ A → let s := (B \ Marks B X h).card
      (Marks B X h).card + s.choose 2 ≤ (Adj A B X h).card ∧ n ≤ (Adj A B X h).card + 1)
) := by
  classical
  intro n V Block Fam All Wins Part Base Cover Pack Split Legal Marks First Second Opp Adj
    A B H X leg h hh sub s
  have sp := leg.1
  have d : Disjoint h B := sp.1.1.mono sub (Subset.refl _)
  have size : h.card = 3 := by
    rcases mem_union.mp (sp.2.1 hh) with l|r
    · exact (mem_powersetCard.mp l).2
    · exact (mem_powersetCard.mp r).2
  let proj : Block → Block := fun T => T ∩ B
  have pairs : (B \ Marks B X h).powersetCard 2 ⊆ (Second B X h).image proj := by
    intro q hq
    obtain ⟨qm,sq⟩ := mem_powersetCard.mp hq
    have qb : q ⊆ B := fun i hi => (mem_sdiff.mp (qm hi)).1
    have hqdis : Disjoint h q := d.mono_right qb
    have win : h ∪ q ∈ Wins := by
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_union_of_disjoint hqdis,size,sq]
    obtain ⟨y,hy,ys⟩ := leg.2.2 _ win
    have sy := (mem_powersetCard.mp (leg.2.1 hy)).2
    have yx : y ∈ X := by
      apply (mem_union.mp hy).resolve_left
      intro hn
      obtain ⟨mem,miss⟩ := mem_sdiff.mp hn
      rcases mem_union.mp mem with l|r
      · have subh : y ⊆ h := by
          intro i hi
          exact (mem_union.mp (ys hi)).resolve_right (fun qi =>
            disjoint_left.mp sp.1.1 ((mem_powersetCard.mp l).1 hi) (qb qi))
        have eq := eq_of_subset_of_card_le subh (show h.card ≤ y.card by omega)
        exact miss (eq.symm ▸ hh)
      · have subq : y ⊆ q := by
          intro i hi
          exact (mem_union.mp (ys hi)).resolve_left (fun ih =>
            disjoint_left.mp d ih ((mem_powersetCard.mp r).1 hi))
        have := card_le_card subq
        omega
    let p := y ∩ h
    let r := y ∩ q
    have ph : p ⊆ h := inter_subset_right
    have rq : r ⊆ q := inter_subset_right
    have eq : y = p ∪ r := by
      ext i
      constructor
      · intro hi
        apply mem_union.mpr
        rcases mem_union.mp (ys hi) with ih|iq
        · exact Or.inl (mem_inter.mpr ⟨hi,ih⟩)
        · exact Or.inr (mem_inter.mpr ⟨hi,iq⟩)
      · intro hi
        rcases mem_union.mp hi with a|a
        · exact (mem_inter.mp a).1
        · exact (mem_inter.mp a).1
    have sz : p.card + r.card = 3 := by
      rw [← card_union_of_disjoint (hqdis.mono ph rq),← eq,sy]
    have rpos : 0 < r.card := by
      by_contra! z
      have er := card_eq_zero.mp (show r.card = 0 by omega)
      rw [er,union_empty] at eq
      apply (mem_sdiff.mp (sp.2.2 yx)).2
      apply mem_union_left
      apply mem_powersetCard.mpr
      exact ⟨eq.symm ▸ Subset.trans ph sub,sy⟩
    have rtwo : r.card = 2 := by
      have sr := card_le_card rq
      by_contra ne
      obtain ⟨b,eb⟩ := card_eq_one.mp (show r.card = 1 by omega)
      have bq := rq (show b ∈ r by rw [eb];exact mem_singleton_self b)
      apply (mem_sdiff.mp (qm bq)).2
      refine mem_filter.mpr ⟨qb bq,p,mem_powersetCard.mpr ⟨ph,by omega⟩,?_⟩
      rw [eb,union_comm,singleton_union] at eq
      exact eq ▸ yx
    have er := eq_of_subset_of_card_le rq (show q.card ≤ r.card by omega)
    obtain ⟨a,ea⟩ := card_eq_one.mp (show p.card = 1 by omega)
    have ah := ph (show a ∈ p by rw [ea];exact mem_singleton_self a)
    rw [ea,er,singleton_union] at eq
    exact mem_image.mpr ⟨insert a q,mem_filter.mpr ⟨eq ▸ yx,a,ah,q,
      mem_powersetCard.mpr ⟨qb,sq⟩,rfl⟩,two h B q a d ah qb⟩
  have sep : Disjoint (First B X h) (Second B X h) := by
    apply disjoint_left.mpr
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
  have cnt : (Marks B X h).card ≤ (First B X h).card := by
    let sing := fun b : V => ({b} : Block)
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
  have cnt' := (card_le_card pairs).trans card_image_le
  rw [card_powersetCard] at cnt'
  have cost : (Marks B X h).card + s.choose 2 ≤ (Adj A B X h).card := by
    have adjEq : Adj A B X h = First B X h ∪ Second B X h := by
      simp only [Adj,Opp,ite_eq_left sub]
    rw [adjEq,card_union_of_disjoint sep]
    exact Nat.add_le_add cnt cnt'
  refine ⟨cost,?_⟩
  have bound : s ≤ s.choose 2 + 1 := by
    rw [Nat.choose_two_right]
    by_cases low : s < 2
    · omega
    have := Nat.mul_le_mul_right (s-1) (show 2 ≤ s by omega)
    omega
  have balance : s = n - (Marks B X h).card := by
    unfold s
    rw [card_sdiff_of_subset (show Marks B X h ⊆ B from filter_subset _ _),sp.1.2.2.2]
  omega

end T364
end

theorem Conjectures.TuranHypergraphs.LocalResourceCost : (
by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Pack : Block → Block → Fam → Fam → Fam := fun A B H X => (Base A B \ H) ∪ X
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Legal : Block → Block → Fam → Fam → Prop := fun A B H X => Split A B H X ∧ Cover (Pack A B H X)
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let First : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ b ∈ B, ∃ p ∈ h.powersetCard 2, x = insert b p)
    let Second : Block → Fam → Block → Fam := fun B X h => X.filter (fun x => ∃ a ∈ h, ∃ q ∈ B.powersetCard 2, x = insert a q)
    let Opp : Block → Block → Block → Block := fun A B h => if h ⊆ A then B else A
    let Adj : Block → Block → Fam → Block → Fam := fun A B X h => First (Opp A B h) X h ∪ Second (Opp A B h) X h
    (∀ A B H X, Legal A B H X → ∀ h ∈ H, h ⊆ A → let s := (B \ Marks B X h).card
      (Marks B X h).card + s.choose 2 ≤ (Adj A B X h).card ∧ n ≤ (Adj A B X h).card + 1)
) := by
  classical
  exact T364.bound
