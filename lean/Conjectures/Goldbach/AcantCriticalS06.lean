import Mathlib



theorem Conjectures.Goldbach.AcantCriticalS06 : (by
  classical
  exact ∀ (p k : ℕ) [NeZero p] (a d t : ZMod p), ((Finset.range k).image (fun i => a+(i:ZMod p)*d)).image (fun x => x+t) = (Finset.range k).image (fun i => a+t+(i:ZMod p)*d)) := by
  classical
  intro p k hp a d t
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  dsimp
  abel
