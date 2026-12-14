import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPairMultiplicity

import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticFirstRepeated

noncomputable section
namespace KawadaWooley.QuarticDavenport
open Finset MeasureTheory QuarticRanges QuarticFirstRepeated
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

private theorem parseval {ι : Type*} (S : Finset ι) (φ : ι → ℤ) :
    (∫ x in (0:ℝ)..1, ‖genExpSum (fun _ => 1) φ S x‖^2) =
      (((S ×ˢ S).filter (fun p => φ p.1=φ p.2)).card:ℝ) := by
  classical
  rw [show 2=2*1 by decide,KawadaWooley.evenMoment_eq_collisions]
  unfold KawadaWooley.phaseCollisions
  congr 1
  apply card_bij (fun x _ => x 0)
  · intro x hx
    obtain ⟨hx,hφ⟩ := mem_filter.mp hx
    have h := Fintype.mem_piFinset.mp hx 0
    simp only [Fin.sum_univ_one,sub_eq_zero] at hφ
    exact mem_filter.mpr ⟨h,hφ⟩
  · intro x hx y hy he;funext i;simpa only [Fin.eq_zero i] using he
  · intro p hp
    obtain ⟨hS,hφ⟩ := mem_filter.mp hp
    refine ⟨fun _ => p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => hS),?_⟩,rfl⟩
    simp [hφ]

def tripleTuples (Y Z : ℝ) := dyadic Y ×ˢ (dyadic Z ×ˢ dyadic Z)
def tripleValue (p : ℕ × (ℕ × ℕ)) := p.1^4+(p.2.1^4+p.2.2^4)
def tripleSupport (Y Z : ℝ) := (tripleTuples Y Z).image tripleValue
def tripleWeight (Y Z : ℝ) (a : ℕ) := ((tripleTuples Y Z).filter fun p => tripleValue p=a).card
def quarticSupport (P Y Z : ℝ) :=
  (dyadic P ×ˢ tripleSupport Y Z).image fun p => p.1^4+p.2

private theorem tail_polynomial (Y Z α : ℝ) :
    genExpSum (fun _ => 1) (fun p => (tripleValue p:ℤ)) (tripleTuples Y Z) α =
      block Y α*(block Z α)^2 := by
  simp only [tripleTuples,tripleValue,genExpSum,block,sum_product,one_mul,Nat.cast_add,
    Nat.cast_pow,Int.cast_add,Int.cast_pow,Int.cast_natCast,mul_add,e_add,sq,sum_mul_sum]
  simp only [mul_sum]

theorem fiber_moment {ι : Type*} (S : Finset ι) (φ : ι → ℕ) (V : Finset ℕ)
    (hV : Set.MapsTo φ S V) :
    (∫ α in (0:ℝ)..1, ‖genExpSum (fun _ => 1) (fun x => (φ x:ℤ)) S α‖^2) =
      ∑ a ∈ V,(((S.filter (fun x => φ x=a)).card:ℝ)^2) := by
  classical
  let E := (S ×ˢ S).filter (fun p => (φ p.1:ℤ)=φ p.2)
  have hm : Set.MapsTo (fun p : ι×ι => φ p.1) E V := fun p hp =>
    hV (mem_product.mp (mem_filter.mp hp).1).1
  rw [parseval]
  change (E.card:ℝ)=_
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  have he : E.filter (fun p => φ p.1=a) =
      (S.filter (fun x => φ x=a)) ×ˢ (S.filter (fun x => φ x=a)) := by
    ext p
    simp only [E,mem_filter,mem_product,Int.natCast_inj]
    aesop
  rw [he,card_product,Nat.cast_mul,sq]

/-- The terminal three-block moment is exactly the squared norm of its integer representation weights. -/
theorem triple_moment_weights (Y Z : ℝ) :
    (∫ α in (0:ℝ)..1, ‖block Y α*(block Z α)^2‖^2) =
      ∑ a ∈ tripleSupport Y Z,(tripleWeight Y Z a:ℝ)^2 := by
  simp_rw [←tail_polynomial]
  exact fiber_moment _ _ _ (fun p hp => mem_image_of_mem _ hp)

private theorem convolution_card {ι : Type*} (X : Finset ℕ) (S : Finset ι)
    (φ : ι → ℕ) (t : ℕ) :
    (((X ×ˢ S).filter (fun p => p.1^4+φ p.2=t)).card:ℝ) =
      ∑ a ∈ S.image φ, ((X.filter (fun x => x^4+a=t)).card:ℝ)*((S.filter (fun p => φ p=a)).card:ℝ) := by
  classical
  let E := (X ×ˢ S).filter fun p => p.1^4+φ p.2=t
  have hm : Set.MapsTo (fun p : ℕ × ι => φ p.2) E (S.image φ) := fun p hp =>
    mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).2
  change (E.card:ℝ)=_
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  have he : E.filter (fun p => φ p.2=a) =
      (X.filter (fun x => x^4+a=t)) ×ˢ (S.filter (fun x => φ x=a)) := by
    ext p
    simp only [E,mem_filter,mem_product]
    aesop
  rw [he,card_product,Nat.cast_mul]

theorem prepend_polynomial {ι : Type*} (X : Finset ℕ) (S : Finset ι) (φ : ι→ℕ) (α : ℝ) :
    genExpSum (fun _ => 1) (fun p : ℕ×ι => ((p.1^4+φ p.2:ℕ):ℤ)) (X ×ˢ S) α =
      genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) X α *
      genExpSum (fun _ => 1) (fun p => (φ p:ℤ)) S α := by
  simp only [genExpSum,sum_product,one_mul,Nat.cast_add,Nat.cast_pow,Int.cast_add,Int.cast_pow,
    Int.cast_natCast,mul_add,e_add,sum_mul_sum]

/-- Prepending a quartic block convolves each terminal coefficient with the count of matching fourth powers. -/
theorem quartic_moment_weights (P Y Z : ℝ) :
    (∫ α in (0:ℝ)..1, ‖block P α*(block Y α*(block Z α)^2)‖^2) =
      ∑ t ∈ quarticSupport P Y Z, (∑ a ∈ tripleSupport Y Z,
        ((dyadic P).filter (fun x => x^4+a=t)).card*(tripleWeight Y Z a:ℝ))^2 := by
  let S := dyadic P ×ˢ tripleTuples Y Z
  let φ (p : ℕ × (ℕ × (ℕ × ℕ))) := p.1^4+tripleValue p.2
  have hm : Set.MapsTo φ S (quarticSupport P Y Z) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(p.1,tripleValue p.2),mem_product.mpr ⟨hx,mem_image_of_mem _ hy⟩,rfl⟩
  have hp (α : ℝ) : genExpSum (fun _ => 1) (fun p => (φ p:ℤ)) S α =
      block P α*(block Y α*(block Z α)^2) := by
    rw [←tail_polynomial]
    exact prepend_polynomial _ _ _ _
  simp_rw [←hp]
  rw [fiber_moment _ _ _ hm]
  apply sum_congr rfl
  intro t _
  exact congrArg (fun c : ℝ => c^2) (convolution_card (dyadic P) (tripleTuples Y Z) tripleValue t)

end KawadaWooley.QuarticDavenport
