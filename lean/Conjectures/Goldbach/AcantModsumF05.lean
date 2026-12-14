import Mathlib

theorem Conjectures.Goldbach.AcantModsumF05 : (by
  classical
  exact (((({2, 3, 7} : Finset (ZMod 11))) ×ˢ (({0, 5, 9} : Finset (ZMod 11)))).image (fun x : ZMod 11 × ZMod 11 => x.1+x.2)) = ({0, 1, 2, 3, 5, 7, 8} : Finset (ZMod 11))) := by
  decide +revert
