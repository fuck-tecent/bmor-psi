import Mathlib

theorem Conjectures.Goldbach.AcantCriticalF07 : (by
  classical
  exact ((((Finset.range 3).image (fun j : ℕ => (2:ZMod 7)+(j:ZMod 7)*1)) ×ˢ ((Finset.range 2).image (fun j : ℕ => (1:ZMod 7)+(j:ZMod 7)*1))).image (fun x : ZMod 7 × ZMod 7 => x.1+x.2)).card = 4) := by
  decide
