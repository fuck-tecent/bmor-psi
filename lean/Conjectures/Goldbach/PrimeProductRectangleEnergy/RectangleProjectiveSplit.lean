import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleEnergyPartial
import Conjectures.Goldbach.PrimeProductRectangleEnergy.ProjectiveRatioAudit

namespace RectangleProjectiveSplit
open Finset

abbrev Cell := ℕ×ℕ
abbrev Quad := (Cell×Cell)×(Cell×Cell)

def val (x : Cell) := x.1*x.2

def products (A B : Finset ℕ) := (A×ˢB).image val

def solutions (A B : Finset ℕ) : Finset Quad :=
  let C := A×ˢB
  ((C×ˢC)×ˢ(C×ˢC)).filter
    (fun x => val x.1.1+val x.1.2=val x.2.1+val x.2.2)

def plus (A B : Finset ℕ) := (solutions A B).filter (fun z => z.2.1.2=z.2.2.2)
def cross (A B : Finset ℕ) := (solutions A B).filter (fun z => z.1.1.2=z.2.2.2)
def cross' (A B : Finset ℕ) := (solutions A B).filter (fun z => z.1.2.2=z.2.2.2)
def good (A B : Finset ℕ) := (solutions A B).filter (fun z =>
  z.1.1.2≠z.2.2.2 ∧ z.1.2.2≠z.2.2.2 ∧ z.2.1.2≠z.2.2.2)

theorem read {A B : Finset ℕ} {z : Quad} (hz : z∈solutions A B) :
    z.1.1∈A×ˢB ∧ z.1.2∈A×ˢB ∧ z.2.1∈A×ˢB ∧ z.2.2∈A×ˢB ∧
      val z.1.1+val z.1.2=val z.2.1+val z.2.2 := by
  simp only [solutions,mem_filter,mem_product] at hz ⊢
  tauto

theorem cross_eq (A B : Finset ℕ) : (cross' A B).card=(cross A B).card := by
  let f (z : Quad) := ((z.1.2,z.1.1),z.2)
  have h (z : Quad) (hz : z∈cross' A B) : f z∈cross A B := by
    simp only [cross,cross',solutions,mem_filter,mem_product,f] at hz ⊢
    rcases hz with ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩,hf⟩
    exact ⟨⟨⟨⟨hb,ha⟩,hc,hd⟩,(Nat.add_comm _ _).trans he⟩,hf⟩
  have h' (z : Quad) (hz : z∈cross A B) : f z∈cross' A B := by
    simp only [cross,cross',solutions,mem_filter,mem_product,f] at hz ⊢
    rcases hz with ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩,hf⟩
    exact ⟨⟨⟨⟨hb,ha⟩,hc,hd⟩,(Nat.add_comm _ _).trans he⟩,hf⟩
  exact Finset.card_bij' (fun z _ => f z) (fun z _ => f z) h h' (fun _ _ => rfl) (fun _ _ => rfl)

theorem split_count (A B : Finset ℕ) :
    (solutions A B).card ≤ (good A B).card+(plus A B).card+2*(cross A B).card := by
  classical
  have hp : solutions A B⊆((good A B∪plus A B)∪cross A B)∪cross' A B := by
    intro z hz
    by_cases h1 : z.1.1.2=z.2.2.2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h1⟩))
    by_cases h2 : z.1.2.2=z.2.2.2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h2⟩)
    by_cases h3 : z.2.1.2=z.2.2.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hz,h3⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hz,h1,h2,h3⟩)))
  have h := Finset.card_le_card hp
  have a := Finset.card_union_le (good A B) (plus A B)
  have b := Finset.card_union_le (good A B∪plus A B) (cross A B)
  have c := Finset.card_union_le ((good A B∪plus A B)∪cross A B) (cross' A B)
  rw [cross_eq] at c
  omega

theorem good_le_pins (A B : Finset ℕ) :
    (good A B).card ≤ ∑ s∈B,(ProjectiveEnergy.integerPin A B s).card := by
  classical
  rw [←Finset.card_sigma]
  let f (z : Quad) : Σ _ : ℕ, ProjectiveEnergy.PinWitness :=
    ⟨z.2.2.2,(((z.1.1.1,z.1.2.1,z.2.1.1),(z.1.1.2,z.1.2.2,z.2.1.2)),z.2.2.1)⟩
  
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hs,he1,he2,he3⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb,hc,hd,he⟩ := read hs
    obtain ⟨ha1,ha2⟩ := Finset.mem_product.mp ha
    obtain ⟨hb1,hb2⟩ := Finset.mem_product.mp hb
    obtain ⟨hc1,hc2⟩ := Finset.mem_product.mp hc
    obtain ⟨hd1,hd2⟩ := Finset.mem_product.mp hd
    exact Finset.mem_sigma.mpr ⟨hd2,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨ha1,Finset.mem_product.mpr ⟨hb1,hc1⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨he1,ha2⟩,Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨he2,hb2⟩,Finset.mem_erase.mpr ⟨he3,hc2⟩⟩⟩⟩,hd1⟩,he⟩⟩
  · intro z _ w _ he
    have p1 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.2.1.1.1) he
    have p2 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.2.1.1.2.1) he
    have p3 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.2.1.1.2.2) he
    have p4 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.2.2) he
    have q1 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.2.1.2.1) he
    have q2 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.2.1.2.2.1) he
    have q3 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.2.1.2.2.2) he
    have q4 := congrArg (fun t : Σ _ : ℕ, ProjectiveEnergy.PinWitness => t.1) he
    exact Prod.ext (Prod.ext (Prod.ext p1 q1) (Prod.ext p2 q2)) (Prod.ext (Prod.ext p3 q3) (Prod.ext p4 q4))

theorem val_inj {K : ℕ} (A B : Finset ℕ)
    (hA : ∀ p∈A,p.Prime ∧ K<p ∧ p≤2*K)
    (hB : ∀ p∈B,p.Prime ∧ 3*K<p ∧ p≤4*K) :
    Set.InjOn val (↑(A×ˢB):Set Cell) := by
  intro z hz w hw he
  exact RectangleEnergyLocal.prime_rectangle_injective A B hA hB hz hw
    (congrArg (fun n : ℕ => 2*n) he)

theorem plus_encode (A B : Finset ℕ)
    (h : Set.InjOn val (↑(A×ˢB):Set Cell)) :
    (plus A B).card ≤ ((products A B ×ˢ products A B).sigma
      (fun j => RectangleEnergyLocal.signedFiber B A 1 ((j.1:ℤ)+j.2))).card := by
  let f (z : Quad) : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ :=
    ⟨(val z.1.1,val z.1.2),((z.2.2.2,z.2.1.1),z.2.2.1)⟩
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb,hc,hd,he⟩ := read hs
    obtain ⟨hc1,_⟩ := Finset.mem_product.mp hc
    obtain ⟨hd1,hd2⟩ := Finset.mem_product.mp hd
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ hb⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd2,hc1⟩,hd1⟩,?_⟩⟩
    change (z.2.2.2:ℤ)*((z.2.1.1:ℤ)+1*(z.2.2.1:ℤ))=(val z.1.1:ℤ)+(val z.1.2:ℤ)
    unfold val at he
    rw [ht] at he
    have hi : (z.1.1.1:ℤ)*z.1.1.2+(z.1.2.1:ℤ)*z.1.2.2 =
        (z.2.1.1:ℤ)*z.2.2.2+(z.2.2.1:ℤ)*z.2.2.2 := by exact_mod_cast he
    simp only [val,Nat.cast_mul]
    linear_combination -hi
  · intro z hz w hw he
    obtain ⟨hZ,hzq⟩ := Finset.mem_filter.mp hz
    obtain ⟨hW,hwq⟩ := Finset.mem_filter.mp hw
    obtain ⟨ha,hb,_,_,_⟩ := read hZ
    obtain ⟨ha',hb',_,_,_⟩ := read hW
    have e1 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.1.1) he
    have e2 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.1.2) he
    have e3 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.2.1.2) he
    have e4 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.2.2) he
    have ep := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.2.1.1) he
    exact Prod.ext (Prod.ext (h ha ha' e1) (h hb hb' e2)) (Prod.ext
      (Prod.ext e3 (hzq.trans (ep.trans hwq.symm))) (Prod.ext e4 ep))

theorem cross_encode (A B : Finset ℕ)
    (h : Set.InjOn val (↑(A×ˢB):Set Cell)) :
    (cross A B).card ≤ ((products A B ×ˢ products A B).sigma
      (fun j => RectangleEnergyLocal.signedFiber B A (-1) ((j.1:ℤ)-j.2))).card := by
  let f (z : Quad) : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ :=
    ⟨(val z.2.1,val z.1.2),((z.2.2.2,z.1.1.1),z.2.2.1)⟩
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb,hc,hd,he⟩ := read hs
    obtain ⟨ha1,_⟩ := Finset.mem_product.mp ha
    obtain ⟨hd1,hd2⟩ := Finset.mem_product.mp hd
    refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hb⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd2,ha1⟩,hd1⟩,?_⟩⟩
    change (z.2.2.2:ℤ)*((z.1.1.1:ℤ)+(-1)*(z.2.2.1:ℤ))=(val z.2.1:ℤ)-(val z.1.2:ℤ)
    unfold val at he
    rw [ht] at he
    have hi : (z.1.1.1:ℤ)*z.2.2.2+(z.1.2.1:ℤ)*z.1.2.2 =
        (z.2.1.1:ℤ)*z.2.1.2+(z.2.2.1:ℤ)*z.2.2.2 := by exact_mod_cast he
    simp only [val,Nat.cast_mul]
    linear_combination hi
  · intro z hz w hw he
    obtain ⟨hZ,hzq⟩ := Finset.mem_filter.mp hz
    obtain ⟨hW,hwq⟩ := Finset.mem_filter.mp hw
    obtain ⟨_,hb,hc,_,_⟩ := read hZ
    obtain ⟨_,hb',hc',_,_⟩ := read hW
    have e1 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.1.1) he
    have e2 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.1.2) he
    have e3 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.2.1.2) he
    have e4 := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.2.2) he
    have ep := congrArg (fun t : Σ _ : ℕ×ℕ, (ℕ×ℕ)×ℕ => t.2.1.1) he
    exact Prod.ext (Prod.ext (Prod.ext e3 (hzq.trans (ep.trans hwq.symm))) (h hb hb' e2))
      (Prod.ext (h hc hc' e1) (Prod.ext e4 ep))

end RectangleProjectiveSplit
