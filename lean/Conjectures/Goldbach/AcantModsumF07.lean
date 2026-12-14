import Mathlib

theorem Conjectures.Goldbach.AcantModsumF07 : (by
  classical
  exact (((({1, 3, 8} : Finset (ZMod 13))) ×ˢ (({4, 6, 12} : Finset (ZMod 13)))).image (fun x : ZMod 13 × ZMod 13 => x.1+x.2)) = ({0, 1, 2, 5, 7, 9, 12} : Finset (ZMod 13))) := by
  decide
