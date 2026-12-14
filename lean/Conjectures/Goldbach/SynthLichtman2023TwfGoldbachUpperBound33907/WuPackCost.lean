import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFamily
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackBasic

/- Closed regions for the third and fourth correction. The boundary
   between the two fourth-step regions is counted from both sides. -/

noncomputable section
namespace WuChen.Pack.Grid

open MeasureTheory Set

def cost_three (x y z : ℝ) : ℝ :=
  if z ≤ 8305/100000 ∧ 499835/1000000 ≤ x+y+2*z ∧ WuChen.D ≤ x+y+3065/1000*z then
    4/(WuChen.D-(x+y+z)) * Real.log ((WuChen.D-(x+y))/z-2)
  else 0

def highCost (x y z t : ℝ) : ℝ :=
  let P := x+y+z+t
  let R := WuChen.D-P
  if 582885/1000000 ≤ P+3/2*t ∧ 8305/100000 ≤ t ∧ 499835/1000000 ≤ P+z/2 then
    4/highLevel R z t - 4/R
  else 0

def lowCost (x y z t : ℝ) : ℝ :=
  let P := x+y+z+t
  let R := WuChen.D-P
  if 582885/1000000 ≤ P+3/2*t ∧ z ≤ 8305/100000 ∧ 499835/1000000 ≤ P ∧
      x+y+3065/1000*z ≤ WuChen.D then
    4/lowLevel R t - 4/R
  else 0

def cost_four (x y z t : ℝ) : ℝ := highCost x y z t + lowCost x y z t

def firstWeight (x : ℝ) : ℝ := if x ≤ WuChen.b then 1 else 1/2

def kernel_three (x y z : ℝ) : ℝ := firstWeight x * cost_three x y z / (x*y*z)

def kernel_four (x y z t : ℝ) : ℝ := firstWeight x * cost_four x y z t / (x*y*z*t)

def integral_three : ℝ :=
  ∫ x in Icc (8/10000 : ℝ) WuChen.a,
    ∫ y in Icc (8/10000 : ℝ) (min x WuChen.b),
      ∫ z in Icc (8/10000 : ℝ) (min y ((WuChen.D-x-y)/3)), kernel_three x y z

def integral_four : ℝ :=
  ∫ x in Icc (8/10000 : ℝ) WuChen.a,
    ∫ y in Icc (8/10000 : ℝ) (min x WuChen.b),
      ∫ z in Icc (8/10000 : ℝ) (min y ((WuChen.D-x-y)/3)),
        ∫ t in Icc (8/10000 : ℝ) z, kernel_four x y z t

theorem cost_four_eq (x y z t : ℝ) :
    cost_four x y z t = highCost x y z t + lowCost x y z t := rfl

end WuChen.Pack.Grid
end
