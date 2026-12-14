import Mathlib

theorem Conjectures.Goldbach.AcantCriticalF03 : (by
  classical
  exact ((((Finset.range 3).image (fun j : ℕ => (2:ZMod 11)+(j:ZMod 11)*3)) ×ˢ ((Finset.range 2).image (fun j : ℕ => (4:ZMod 11)+(j:ZMod 11)*3))).image (fun x : ZMod 11 × ZMod 11 => x.1+x.2)).card = 4) := by
  decide
