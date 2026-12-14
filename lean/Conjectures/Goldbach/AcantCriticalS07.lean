import Mathlib



theorem Conjectures.Goldbach.AcantCriticalS07 : (by
  classical
  exact ∀ (p k : ℕ) [NeZero p] (a d t : ZMod p), ((Finset.range k).image (fun i => a+(i:ZMod p)*d)).image (fun x => t*x) = (Finset.range k).image (fun i => t*a+(i:ZMod p)*(t*d))) := by
  classical
  intro p k hp a d t
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  dsimp
  ring
