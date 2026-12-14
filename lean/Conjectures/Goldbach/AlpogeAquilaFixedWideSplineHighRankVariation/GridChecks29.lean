import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridChecks
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.GridData29

namespace WideSpline29

open AquilaSpline.Mesh

def sevenHalvesQ : ℚ := (powerSevenHalves : ℚ) / powerUnit

def costQ29 (k : ℕ) : ℚ := (costTick29 k : ℚ) / costUnit

def errQ29 (l h : ℚ) : ℚ :=
  (203/100) * h^2 * (2 * (963/1000)) * (23/40000) +
  (203/100) * (963/1000) * (h - l)^2 * 12 / 8

def oneErrQ29 : ℚ := (203/100) * (49/4) * (963/1000) * (23/40000)

def tailQ29 : ℚ := (203/100) * (963/1000) * (1/128) / (7/12)

def rowQ29 (k : ℕ) : ℚ :=
  let r := stepQ k
  let e := errQ29 (gridQ k) (gridQ (k + 1))
  if k < 192 then powerQ k * r * (1 + r / 3) * tickQ (shortTick29 k)
  else powerQ k * r * (leftWeightQ r * (tickQ (leftTick29 k) + e) + rightWeightQ r * (tickQ (rightTick29 k) + e))

def globalQ29 : ℚ :=
  (930/10000) * (sevenHalvesQ * tickQ noneTick29 + sevenHalvesQ * (tickQ oneTick29 + oneErrQ29) +
    tailQ29 + (gridTotalTicks29 : ℚ) / costUnit)

theorem row_check29 : ∀ k : Fin 440, rowQ29 k.val ≤ costQ29 k.val := by decide +kernel

theorem power_seven_halves_check : (2/7 : ℚ)^17 ≤ sevenHalvesQ^12 := by decide +kernel

theorem tick_sum29 : ∑ k ∈ Finset.range 440, costTick29 k = gridTotalTicks29 := by decide +kernel

theorem global_margin29 : 2 * globalQ29 < (997414938/1000000000 : ℚ) := by decide +kernel

end WideSpline29
