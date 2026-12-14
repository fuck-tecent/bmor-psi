import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids

/- AliasInterpVerify6 -/
section

/-! Kernel verification of the joint sign rows and the four local walks. -/
namespace GBLin.Alias.Num

theorem check350 : rows350.all (goodRow 3 3 5) = true := by decide +kernel

theorem check351 : rows351.all (goodRow 3 3 5) = true := by decide +kernel

end GBLin.Alias.Num

end
