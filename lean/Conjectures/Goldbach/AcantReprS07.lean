import Mathlib

open Finset

private theorem count_by_sum (P : Finset (ℤ × ℤ)) (w : ℤ → ℕ) :
    ∑ s ∈ P.image (fun x => x.1 + x.2), (P.filter (fun x => x.1 + x.2 = s)).card * w s =
      ∑ x ∈ P, w (x.1 + x.2) := by
  classical
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using
    (sum_fiberwise_of_maps_to' (fun x hx => mem_image_of_mem (fun y : ℤ × ℤ => y.1 + y.2) hx)
      w (s := P))

theorem Conjectures.Goldbach.AcantReprS07 : (by
  classical
  exact ∀ A B C : Finset ℤ, ∀ n : ℤ, ∑ s ∈ (((A) ×ˢ (B)).image (fun x : ℤ × ℤ => x.1+x.2)), (((A) ×ˢ (B)).filter (fun x : ℤ × ℤ => x.1+x.2=s)).card * (C.filter (fun c : ℤ => s+c=n)).card = ∑ t ∈ (((B) ×ˢ (C)).image (fun x : ℤ × ℤ => x.1+x.2)), (A.filter (fun a : ℤ => a+t=n)).card * (((B) ×ˢ (C)).filter (fun x : ℤ × ℤ => x.1+x.2=t)).card) := by
  classical
  intro A B C n
  calc
    _ = ∑ x ∈ A ×ˢ B, (C.filter (fun c => x.1 + x.2 + c = n)).card :=
      count_by_sum _ (fun s => (C.filter (fun c => s + c = n)).card)
    _ = ∑ x ∈ B ×ˢ C, (A.filter (fun a => a + (x.1 + x.2) = n)).card := by
      simp only [sum_product, card_filter, add_assoc]
      rw [sum_comm (s := A) (t := B)]
      exact sum_congr rfl (fun b _ => sum_comm)
    _ = _ := by
      simpa only [mul_comm] using
        (count_by_sum (B ×ˢ C) (fun t => (A.filter (fun a => a + t = n)).card)).symm
