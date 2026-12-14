import Mathlib

theorem Conjectures.Goldbach.AcantCriticalG4 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (t : ZMod p), p.Prime → t ≠ 0 → ((((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)).card) = A.card+B.card-1) → ((((A.image (fun x => t*x)) ×ˢ (B.image (fun x => t*x))).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = A.card+B.card-1)) := by
  classical
  intro p _ A B t hp ht h
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  change (Finset.image₂ (· + ·) A B).card = _ at h
  change (Finset.image₂ (· + ·) (A.image (t * ·)) (B.image (t * ·))).card = _
  have heq := Finset.image_image₂_distrib (s := A) (t := B)
    (f := (· + ·)) (f' := (· + ·)) (g := (t * ·)) (g₁ := (t * ·)) (g₂ := (t * ·))
    (mul_add t)
  rw [← heq, Finset.card_image_of_injective _ (fun _ _ hab => mul_left_cancel₀ ht hab)]
  exact h
