import Mathlib

open Finset

namespace KcSqrtLogFiber

private theorem matching_count {X : Type*} [Fintype X] (f g : X → ℤ)
    (I : Finset ℤ) (hf : ∀ x, f x ∈ I) :
    (univ.filter (fun z : X × X => f z.1 = g z.2)).card =
      ∑ b ∈ I, (univ.filter (fun x => f x = b)).card * (univ.filter (fun x => g x = b)).card := by
  classical
  let pairs := univ.filter (fun z : X × X => f z.1 = g z.2)
  have hmap : (pairs : Set (X × X)).MapsTo (fun z => f z.1) I := fun z _ => hf z.1
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro b _
  rw [← card_product]
  congr 1
  ext z
  simp only [pairs, mem_filter, mem_univ, true_and, mem_product]
  constructor <;> rintro ⟨ha, hb⟩
  · exact ⟨hb, ha.symm.trans hb⟩
  · exact ⟨ha.trans hb.symm, ha⟩

theorem shifted_card_le_zero {X : Type*} [Fintype X] (f : X → ℤ) (u : ℤ) :
    (univ.filter (fun z : X × X => f z.1 - f z.2 = u)).card ≤
      (univ.filter (fun z : X × X => f z.1 - f z.2 = 0)).card := by
  classical
  let g (x : X) := u + f x
  let I := univ.image f ∪ univ.image g
  have hf (x : X) : f x ∈ I := mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hg (x : X) : g x ∈ I := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  let a (b : ℤ) := (univ.filter (fun x => f x = b)).card
  let b (t : ℤ) := (univ.filter (fun x => g x = t)).card
  have h₁ : (∑ t ∈ I, a t * b t) * 2 ≤
      (∑ t ∈ I, a t * a t) + ∑ t ∈ I, b t * b t := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro t _
    exact_mod_cast (show (a t : ℤ)*b t*2 ≤ a t*a t + b t*b t by
      nlinarith only [sq_nonneg ((a t : ℤ) - b t)])
  have hz : (univ.filter (fun z : X × X => f z.1 = f z.2)).card =
      (univ.filter (fun z : X × X => g z.1 = g z.2)).card := by
    simp only [g, add_right_inj]
  have h₂ := matching_count f g I hf
  have h₃ := matching_count f f I hf
  have h₄ := matching_count g g I hg
  simp only [sub_eq_iff_eq_add, zero_add]
  change (univ.filter (fun z : X × X => f z.1 = g z.2)).card ≤ _
  change _ = ∑ t ∈ I, a t * b t at h₂
  change _ = ∑ t ∈ I, a t * a t at h₃
  change _ = ∑ t ∈ I, b t * b t at h₄
  omega

end KcSqrtLogFiber
