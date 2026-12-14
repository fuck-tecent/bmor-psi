import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids

/- AliasInterpVerify2 -/
section

/-! Kernel verification of the joint sign rows and the four local walks. -/
namespace GBLin.Alias.Num

theorem check330 : rows330.all (goodRow 3 3 3) = true := by decide +kernel

end GBLin.Alias.Num

end
