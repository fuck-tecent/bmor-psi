import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids

/- AliasInterpVerify5 -/
section

/-! Kernel verification of the joint sign rows and the four local walks. -/
namespace GBLin.Alias.Num

theorem check341 : rows341.all (goodRow 3 3 4) = true := by decide +kernel

end GBLin.Alias.Num

end
