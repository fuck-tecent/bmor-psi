import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids

/- AliasInterpVerify4 -/
section

/-! Kernel verification of the joint sign rows and the four local walks. -/
namespace GBLin.Alias.Num

theorem check340 : rows340.all (goodRow 3 3 4) = true := by decide +kernel

end GBLin.Alias.Num

end
