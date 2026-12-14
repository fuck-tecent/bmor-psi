import Mathlib

theorem Conjectures.Goldbach.AcantModsumF04 : (by
  classical
  exact (((({0, 2, 5, 8} : Finset (ZMod 11))) ×ˢ (({1, 4} : Finset (ZMod 11)))).image (fun x : ZMod 11 × ZMod 11 => x.1+x.2)) = ({1, 3, 4, 6, 9} : Finset (ZMod 11))) := by
  decide +revert
