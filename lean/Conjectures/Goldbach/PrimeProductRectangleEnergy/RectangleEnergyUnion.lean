import Mathlib

namespace RectangleEnergyUnion
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def pairDiff (A B : Finset G) (d : G) : Finset (G×G) :=
  (A ×ˢ B).filter (fun z => z.1-z.2=d)

def count (A B : Finset G) (d : G) : ℕ := (pairDiff A B d).card

def diffs (A B : Finset G) : Finset G := (A ×ˢ B).image (fun z => z.1-z.2)

def collisionSet (A B C D : Finset G) : Finset ((G×G)×(G×G)) :=
  ((A ×ˢ B) ×ˢ (C ×ˢ D)).filter (fun z => z.1.1-z.1.2=z.2.1-z.2.2)

def energy (A : Finset G) := (collisionSet A A A A).card

theorem count_outside (A B : Finset G) {d : G} (h : d∉diffs A B) :
    count A B d=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
  exact h (Finset.mem_image.mpr ⟨z,hm,he⟩)

theorem count_mono (d : G) {A B C D : Finset G} (h₁ : A⊆C) (h₂ : B⊆D) :
    count A B d≤count C D d := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁ ha,h₂ hb⟩,he⟩

theorem count_matches (A B C D T : Finset G) (hT : diffs A B⊆T) :
    (collisionSet A B C D).card=∑ d∈T,count A B d*count C D d := by
  let H := collisionSet A B C D
  let f (z : (G×G)×(G×G)) := z.1.1-z.1.2
  have hm : ∀ z∈H,f z∈T := fun z hz =>
    hT (Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)
  have h := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  have h0 : (∑ d∈T,(H.filter (fun z => f z=d)).card)=H.card := by simpa using h
  rw [←show (collisionSet A B C D).card=H.card from rfl, show (collisionSet A B C D)=H from rfl]
  rw [←h0]
  apply Finset.sum_congr rfl
  intro d _
  have he : (H.filter (fun z => f z=d)) = pairDiff A B d ×ˢ pairDiff C D d := by
    ext z
    simp only [H,collisionSet,mem_filter,mem_product,pairDiff,f]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
      exact ⟨⟨ha,hd⟩,⟨hb,hc.symm.trans hd⟩⟩
    · rintro ⟨⟨ha,hd⟩,⟨hb,he'⟩⟩
      exact ⟨⟨⟨ha,hb⟩,hd.trans he'.symm⟩,hd⟩
  rw [he,Finset.card_product]
  rfl

theorem swap (A B : Finset G) : (collisionSet A B A B).card=(collisionSet A A B B).card := by
  let f (z : (G×G)×(G×G)) := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have h (z : (G×G)×(G×G)) (hh : z∈collisionSet A B A B) : f z∈collisionSet A A B B := by
    simp only [collisionSet,mem_filter,mem_product,f] at hh ⊢
    rcases hh with ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩
    exact ⟨⟨⟨ha,hc⟩,hb,hd⟩,by
      apply sub_eq_sub_iff_add_eq_add.mpr
      have h' := sub_eq_sub_iff_add_eq_add.mp he
      exact h'.trans (add_comm _ _)⟩
  have hi (z : (G×G)×(G×G)) (hh : z∈collisionSet A A B B) : f z∈collisionSet A B A B := by
    simp only [collisionSet,mem_filter,mem_product,f] at hh ⊢
    rcases hh with ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩
    exact ⟨⟨⟨ha,hc⟩,hb,hd⟩,by
      apply sub_eq_sub_iff_add_eq_add.mpr
      have h' := sub_eq_sub_iff_add_eq_add.mp he
      exact h'.trans (add_comm _ _)⟩
  exact Finset.card_bij' (fun z _ => f z) (fun z _ => f z) h hi (fun _ _ => rfl) (fun _ _ => rfl)

theorem mixed_square (A B : Finset G) :
    (collisionSet A B A B).card^2 ≤ energy A*energy B := by
  classical
  let T := diffs A A ∪ diffs B B
  rw [swap,count_matches A A B B T Finset.subset_union_left,energy,energy,
    count_matches A A A A T Finset.subset_union_left,
    count_matches B B B B T Finset.subset_union_right]
  simpa [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq T (count A A) (count B B)

theorem cover_count {I : Type*} (J : Finset I) (A : I→Finset G) (V : Finset G)
    (hh : ∀ x∈V, ∃ i∈J, x∈A i) (d : G) :
    count V V d ≤ ∑ ij∈J×ˢJ,count (A ij.1) (A ij.2) d := by
  classical
  simp only [count,←Finset.card_sigma]
  apply Finset.card_le_card_of_surjOn
    (fun z : Sigma (fun _ : I×I => G×G) => z.2)
  intro z hz
  obtain ⟨hV,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz1,hz2⟩ := Finset.mem_product.mp hV
  obtain ⟨i,hi,hzi⟩ := hh _ hz1
  obtain ⟨j,hj,hzj⟩ := hh _ hz2
  exact ⟨⟨(i,j),z⟩,Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzi,hzj⟩,he⟩⟩,rfl⟩


theorem cover_energy {I : Type*} (J : Finset I) (A : I→Finset G) (V : Finset G) (C : ℕ)
    (hh : ∀ x∈V, ∃ i∈J,x∈A i) (hbound : ∀ i∈J,energy (A i)≤C) :
    energy V≤J.card^4*C := by
  classical
  let T := diffs V V
  let P := J×ˢJ
  have hC (q : I×I) (hq : q∈P) : (collisionSet (A q.1) (A q.2) (A q.1) (A q.2)).card≤C := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hq
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Nat.zero_le _)
    exact (mixed_square (A q.1) (A q.2)).trans
      (by simpa [pow_two] using Nat.mul_le_mul (hbound _ h1) (hbound _ h2))
  have hsum (q : I×I) (hq : q∈P) : (∑ d∈T,(count (A q.1) (A q.2) d)^2)≤C := by
    let T' := T ∪ diffs (A q.1) (A q.2)
    calc
      _ ≤ ∑ d∈T',(count (A q.1) (A q.2) d)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by simp)
      _ = _ := by
        symm
        simpa [pow_two] using count_matches (A q.1) (A q.2) (A q.1) (A q.2) T' Finset.subset_union_right
      _ ≤ _ := hC q hq
  have hi (d : G) : count V V d^2 ≤ P.card*∑ q∈P,(count (A q.1) (A q.2) d)^2 := by
    have he := Nat.pow_le_pow_left (cover_count J A V hh d) 2
    refine he.trans ?_
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℕ) P 1 (fun q => count (A q.1) (A q.2) d)
  change (collisionSet V V V V).card≤_
  rw [count_matches V V V V T Subset.rfl]
  simp only [← pow_two]
  calc
    _ ≤ ∑ d∈T,P.card*∑ q∈P,(count (A q.1) (A q.2) d)^2 := Finset.sum_le_sum (fun d _ => hi d)
    _ = P.card*∑ q∈P,∑ d∈T,(count (A q.1) (A q.2) d)^2 := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ P.card*∑ _q∈P,C := Nat.mul_le_mul_left _ (Finset.sum_le_sum hsum)
    _ = _ := by simp [P]; ring

end RectangleEnergyUnion
