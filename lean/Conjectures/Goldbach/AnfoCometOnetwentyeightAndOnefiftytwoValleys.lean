import Mathlib

theorem Conjectures.Goldbach.AnfoCometOnetwentyeightAndOnefiftytwoValleys : (by
  classical
  exact
    (((Finset.Icc 2 64).filter (fun p => p.Prime ∧ (128 - p).Prime)).card = 3) ∧
    (((Finset.Icc 2 76).filter (fun p => p.Prime ∧ (152 - p).Prime)).card = 4)) := by
  set_option maxHeartbeats 4000000 in
    decide +kernel
