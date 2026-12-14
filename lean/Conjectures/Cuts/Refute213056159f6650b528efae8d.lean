import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

theorem Conjectures.Cuts.Refute213056159f6650b528efae8d : ¬ (by
  classical
  exact ∀ (p : ℕ) [NeZero p], p.Prime → ∀ A B : Finset (ZMod p), (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1+x.2)) = Finset.univ) → p+1 ≤ A.card+B.card) := by
  intro h
  have bad := h 5 (by decide) ({0, 1} : Finset (ZMod 5)) ({0, 2, 4} : Finset (ZMod 5)) (by decide)
  exact (by decide : ¬ (5 + 1 ≤ ({0, 1} : Finset (ZMod 5)).card + ({0, 2, 4} : Finset (ZMod 5)).card)) bad
