import Mathlib

theorem Conjectures.Goldbach.AcantCriticalG3 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)) (t : ZMod p), ((((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)).card) = A.card+B.card-1) → ((((A.image (fun x => x+t)) ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)).card = A.card+B.card-1)) := by
  classical
  intro p _ A B t h
  change (Finset.image₂ (· + ·) A B).card = _ at h
  change (Finset.image₂ (· + ·) (A.image (· + t)) B).card = _
  have heq := Finset.image_image₂_distrib_left (s := A) (t := B)
    (f := (· + ·)) (f' := (· + ·)) (g := (· + t)) (g' := (· + t))
    (fun a b => by ac_rfl)
  rw [← heq, Finset.card_image_of_injective _ (show Function.Injective (fun x : ZMod p => x + t) from fun _ _ hx => add_right_cancel hx)]
  exact h
