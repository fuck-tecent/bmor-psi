import Mathlib

theorem Conjectures.Goldbach.AcantModsumF02 : (by
  classical
  exact (((({0, 2, 4} : Finset (ZMod 7))) ×ˢ (({1, 2} : Finset (ZMod 7)))).image (fun x : ZMod 7 × ZMod 7 => x.1+x.2)) = ({1, 2, 3, 4, 5, 6} : Finset (ZMod 7))) := by
  convert (by decide : (((({0, 2, 4} : Finset (ZMod 7))) ×ˢ (({1, 2} : Finset (ZMod 7)))).image (fun x : ZMod 7 × ZMod 7 => x.1+x.2)) = ({1, 2, 3, 4, 5, 6} : Finset (ZMod 7)))
