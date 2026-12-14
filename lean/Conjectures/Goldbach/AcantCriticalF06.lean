import Mathlib

theorem Conjectures.Goldbach.AcantCriticalF06 : (by
  classical
  exact ((((Finset.range 2).image (fun j : ℕ => (3:ZMod 13)+(j:ZMod 13)*2)) ×ˢ ((Finset.range 4).image (fun j : ℕ => (5:ZMod 13)+(j:ZMod 13)*2))).image (fun x : ZMod 13 × ZMod 13 => x.1+x.2)).card = 5) := by
  decide
