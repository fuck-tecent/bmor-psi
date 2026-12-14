import Mathlib

theorem Conjectures.Goldbach.AcantModsumF03 : (by
  classical
  exact (((({1, 3, 6} : Finset (ZMod 7))) ×ˢ (({0, 4, 5} : Finset (ZMod 7)))).image (fun x : ZMod 7 × ZMod 7 => x.1+x.2)) = ({0, 1, 3, 4, 5, 6} : Finset (ZMod 7))) := by
  decide +revert
