import Mathlib



theorem Conjectures.Goldbach.AcantModsumF10 : (by
  classical
  exact (((({1, 4, 6, 9} : Finset (ZMod 11))) ×ˢ (({2, 7, 10} : Finset (ZMod 11)))).image (fun x : ZMod 11 × ZMod 11 => x.1+x.2)) = ({0, 2, 3, 5, 6, 8} : Finset (ZMod 11))) := by
  decide
