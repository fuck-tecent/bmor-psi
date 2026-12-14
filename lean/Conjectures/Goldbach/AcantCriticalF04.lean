import Mathlib

theorem Conjectures.Goldbach.AcantCriticalF04 : (by
  classical
  exact ((((Finset.range 2).image (fun j : ℕ => (4:ZMod 11)+(j:ZMod 11)*1)) ×ˢ ((Finset.range 4).image (fun j : ℕ => (2:ZMod 11)+(j:ZMod 11)*1))).image (fun x : ZMod 11 × ZMod 11 => x.1+x.2)).card = 5) := by
  decide
