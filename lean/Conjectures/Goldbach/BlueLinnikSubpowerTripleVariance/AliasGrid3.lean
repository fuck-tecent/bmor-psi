import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids

/- AliasInterpVerify3 -/
section

/-! Kernel verification of the joint sign rows and the four local walks. -/
namespace GBLin.Alias.Num

theorem check331 : rows331.all (goodRow 3 3 3) = true := by decide +kernel

end GBLin.Alias.Num

end
