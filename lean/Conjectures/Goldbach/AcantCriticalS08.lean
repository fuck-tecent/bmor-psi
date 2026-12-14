import Mathlib

theorem Conjectures.Goldbach.AcantCriticalS08 : (by
  classical
  exact ∀ (p k : ℕ) [NeZero p] (a d : ZMod p), ((Finset.range k).image (fun i => a+(i:ZMod p)*d)).image (fun x => -x) = (Finset.range k).image (fun i => -a+(i:ZMod p)*(-d))) := by
  classical
  intro p _ k a d
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  dsimp
  ring
