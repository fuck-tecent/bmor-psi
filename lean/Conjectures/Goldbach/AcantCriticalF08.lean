import Mathlib

theorem Conjectures.Goldbach.AcantCriticalF08 : (by
  classical
  exact ((((Finset.range 3).image (fun j : ℕ => (0:ZMod 11)+(j:ZMod 11)*4)) ×ˢ ((Finset.range 3).image (fun j : ℕ => (2:ZMod 11)+(j:ZMod 11)*4))).image (fun x : ZMod 11 × ZMod 11 => x.1+x.2)).card = 5) := by
  decide
