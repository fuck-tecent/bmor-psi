import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AliasGrids

/- AliasInterpVerify7 -/
section

/-! Kernel verification of the joint sign rows and the four local walks. -/
namespace GBLin.Alias.Num

theorem check200 : rows200.all (goodRow 2 1 0) = true := by decide +kernel

theorem check210 : rows210.all (goodRow 2 1 1) = true := by decide +kernel

theorem check220 : rows220.all (goodRow 2 1 2) = true := by decide +kernel

end GBLin.Alias.Num

end
