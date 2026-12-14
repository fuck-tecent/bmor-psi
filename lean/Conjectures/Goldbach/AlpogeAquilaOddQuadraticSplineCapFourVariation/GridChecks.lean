import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OuterGrid
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridData

namespace AquilaSpline
namespace Mesh

def powerQ (k : ℕ) : ℚ := (powerTick k:ℚ)/powerUnit

def costQ (k : ℕ) : ℚ := (costTick k:ℚ)/costUnit

def tickQ (x : ℕ) : ℚ := (x:ℚ)/endpointUnit

def fiveQ : ℚ := (powerFive:ℚ)/powerUnit

def leftWeightQ (r : ℚ) := 1/2-(5/3)*r/6+(5/3)*(5/3+1)*r^2/24

def rightWeightQ (r : ℚ) := 1/2-(5/3)*r/3+(5/3)*(5/3+1)*r^2/8

def errQ (l h : ℚ) := (203/100)*h^2*(2*(128/125))*(23/40000)+
  (203/100)*(128/125)*(h-l)^2*12/8

def oneErrQ : ℚ := (203/100)*5^2*(128/125)*(23/40000)

def tailQ : ℚ := (203/100)*(128/125)*(1/128)/(7/12)

def rowQ (k : ℕ) : ℚ :=
  let r := stepQ k
  let e := errQ (gridQ k) (gridQ (k+1))
  if k < 192 then powerQ k*r*(1+r/3)*tickQ (shortTick k)
  else powerQ k*r*(leftWeightQ r*(tickQ (leftTick k)+e)+rightWeightQ r*(tickQ (rightTick k)+e))

def globalQ : ℚ := (96/1000)*(fiveQ*tickQ noneTick+fiveQ*(tickQ oneTick+oneErrQ)+tailQ+(gridTotalTicks:ℚ)/costUnit)

theorem power_check : ∀ k : Fin 456,
    (if k.val < 192 then gridQ k^7 else (1/gridQ k)^17) ≤ powerQ k^12 := by decide +kernel

theorem row_check : ∀ k : Fin 456, rowQ k ≤ costQ k := by decide +kernel

theorem power_five_check : (1/5:ℚ)^17 ≤ fiveQ^12 := by decide +kernel

theorem tick_sum : ∑ k ∈ Finset.range 456, costTick k = gridTotalTicks := by decide +kernel

theorem global_value : globalQ = 35803662420364350624522999921/72057594037927936000000000000 := by decide +kernel

theorem global_margin : 2*globalQ < (999414938/1000000000:ℚ) := by decide +kernel

end Mesh
end AquilaSpline
