import Mathlib

theorem Conjectures.Goldbach.AcantCriticalF05 : (by
  classical
  exact ((((Finset.range 3).image (fun j : ℕ => (1:ZMod 13)+(j:ZMod 13)*5)) ×ˢ ((Finset.range 3).image (fun j : ℕ => (3:ZMod 13)+(j:ZMod 13)*5))).image (fun x : ZMod 13 × ZMod 13 => x.1+x.2)).card = 5) := by
  decide
