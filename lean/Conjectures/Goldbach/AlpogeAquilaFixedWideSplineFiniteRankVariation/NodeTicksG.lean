import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeEndpoints
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.FastGramG

import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.GridDataG

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace FiniteWideG

open NodeCert

def curvatureBoundTickG : ℕ := ceilDiv (962244 * normUnit) 1000000

def cTailTickG : ℕ := ceilDiv (15 * normUnit) 10000

def deltaTickG (h : ℤ) : ℕ :=
  let Q := quartUp (h.toNat ^ 3) ((5000 * posUnit) ^ 3)
  ceilDiv normUnit 5000 +
    ceilDiv (20 * h.toNat * normUnit) (5000 * posUnit) +
    ceilDiv (41 * Q) 10 +
    ceilDiv (34 * Q * Q) normUnit

def smoothTickG (l : ℤ) (raw curv proj : ℕ) : ℕ :=
  if posUnit ≤ l then
    gaugeTick proj raw cTailTickG +
      ceilDiv (8 * raw) 1000 +
      ceilDiv (l.toNat ^ 2 * curv) (posUnit ^ 2 * 2048)
  else
    proj +
      ceilDiv (26834 * raw) 1000000 +
      ceilDiv (l.toNat ^ 2 * curv) (posUnit ^ 2 * 2048)

def curvatureTickG (l : ℤ) (p : ℕ) : ℕ :=
  let tail := ceilDiv (21856 * sqrtUp l.toNat (32 * posUnit)) 10000
  if posUnit ≤ l then
    gaugeTick p curvatureBoundTickG cTailTickG +
      ceilDiv (8 * curvatureBoundTickG) 1000 + tail
  else
    p + ceilDiv (26834 * curvatureBoundTickG) 1000000 + tail

def sizeTickG (l h s v : ℤ) (m raw curv proj cap : ℕ) : ℕ :=
  if (m = 1 ∨ m = 2) ∧ v = 0 then 0
  else
    let t := smoothTickG l raw curv proj
    let u := if m = 2 then min t (doubleCap s v cap) else t
    let e := if m = 2 then min raw (doubleCap s v curvatureBoundTickG) else raw
    gaugeTick u e (deltaTickG h)

def shortTickCalcG (l h : ℤ) (p : ℕ) : ℕ :=
  displayTick (gaugeTick (curvatureTickG l p) curvatureBoundTickG (deltaTickG h))

def sampleTickG (q : ℕ) (l s v : ℤ) (m : ℕ) (b : Bool) : ℕ :=
  rootTick (rawNormNumG q l s v m b) (rawNormDenG q b)

def capTickG (l : ℤ) : ℕ := curvatureTickG l (sampleTickG 1 l 0 0 3 true)

def fieldTickG (l h s v : ℤ) (m : ℕ) : ℕ :=
  sizeTickG l h s v m (sampleTickG 5 l s v m false) (sampleTickG 1 l s v m false)
    (sampleTickG 5 l s v m true) (capTickG l)

def calcNoneG : ℕ := displayTick (fieldTickG wide wide wide 0 0)

def calcOneG : ℕ := hatTick (fun j ↦ fieldTickG wide wide wide (sampleV wide j) 1)

def dyadicL (i : ℕ) : ℤ := (2 : ℤ) ^ (4 + i)

def calcDyadicShortG (i : ℕ) : ℕ :=
  shortTickCalcG (dyadicL i) (2 * dyadicL i) (sampleTickG 1 (dyadicL i) 0 0 3 true)

def calcShortG (k : ℕ) : ℕ :=
  shortTickCalcG (gridInt k) (gridInt (k + 1)) (sampleTickG 1 (gridInt k) 0 0 3 true)

def sideTickG (l h s : ℤ) : ℕ :=
  hatTick (fun j ↦ fieldTickG l h s (sampleV s j) 2)

def calcLeftG (k : ℕ) : ℕ := sideTickG (gridInt k) (gridInt (k + 1)) (gridInt k)

def calcRightG (k : ℕ) : ℕ := sideTickG (gridInt k) (gridInt (k + 1)) (gridInt (k + 1))

structure EndpointTicksG : Prop where
  none : calcNoneG ≤ noneTickG
  one : calcOneG ≤ oneTickG
  dyadicShort : ∀ i : ℕ, i < 6 → calcDyadicShortG i ≤ dyadicShortTickG i
  short : ∀ k : ℕ, k < 192 → calcShortG k ≤ shortTickG k
  left : ∀ k : ℕ, 192 ≤ k → k < 456 → calcLeftG k ≤ leftTickG k
  right : ∀ k : ℕ, 192 ≤ k → k < 456 → calcRightG k ≤ rightTickG k

end FiniteWideG
end AquilaSpline
end
end
