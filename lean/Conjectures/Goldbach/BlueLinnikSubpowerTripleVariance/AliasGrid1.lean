import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids

/- AliasInterpVerify1 -/
section

/-! Kernel verification of the joint sign rows and the four local walks. -/
namespace GBLin.Alias.Num

theorem check300 : rows300.all (goodRow 3 3 0) = true := by decide +kernel

theorem check310 : rows310.all (goodRow 3 3 1) = true := by decide +kernel

theorem check320 : rows320.all (goodRow 3 3 2) = true := by decide +kernel

end GBLin.Alias.Num

end
