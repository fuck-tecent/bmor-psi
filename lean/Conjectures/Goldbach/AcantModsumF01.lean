import Mathlib

theorem Conjectures.Goldbach.AcantModsumF01 : (by
  classical
  exact (((({0, 1} : Finset (ZMod 5))) ×ˢ (({1, 3} : Finset (ZMod 5)))).image (fun x : ZMod 5 × ZMod 5 => x.1+x.2)) = ({1, 2, 3, 4} : Finset (ZMod 5))) := by
  convert (by decide : (((({0, 1} : Finset (ZMod 5))) ×ˢ (({1, 3} : Finset (ZMod 5)))).image (fun x : ZMod 5 × ZMod 5 => x.1+x.2)) = ({1, 2, 3, 4} : Finset (ZMod 5)))
