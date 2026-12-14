import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.Tables
import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.Trial

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
structure PhysicalSourceRowData where

  order : ℕ

  lowerBand : ℚ

  upperBand : ℚ

  activation : ℚ

  outerCore : ℚ

  innerCore : ℚ

  outerThreshold : ℚ

  innerThreshold : ℚ

def physicalSourceRho : ℚ := 262499 / 1000000

def physicalSourceOuterRadius : ℚ := 98304 * trialMesh

def physicalSourceInnerRadius (ν : Fin 2) : ℚ :=
  if ν = 0 then 2 - 3 / 1000 - physicalSourceOuterRadius else 2510000 / 2624989

def physicalSourceAdvance : ℚ := (1 / 10000000) / physicalSourceRho

def physicalSourceOrder (t : ℕ) : ℕ :=
  if t < 12 then 1 else if t < 24 then 2 else 3

def physicalSourceAffine (ν : Fin 2) (t : ℕ) : ℚ × ℚ :=
  let σ : ℚ :=
    if ν = 0 then 100001 / 1000000 else 1 / 2 - 40481 / 100000 + 1 / 10000000000
  if physicalSourceOrder t = 1 then ((1 - 5 * σ) / 15, 18 / 5)
  else if physicalSourceOrder t = 2 then ((1 - 4 * σ) / 16, 7 / 2)
  else if ν = 0 then (3 / 80, 3) else ((1 - 2 * σ) / 20, 16 / 5)

def physicalSourceOmegaPrefix (ν : Fin 2) : ℕ → ℚ :=
  Nat.rec 0 (fun t previous =>
    let Ω : ℚ := if ν = 0 then 12499 / 1000000 else 253 / 20000
    let ε : ℚ := if ν = 0 then 1 / 1000000 else 1 / 10000000
    let E : ℚ := physicalSourceRho *
      (physicalSourceOuterRadius + physicalSourceInnerRadius ν) - 1 / 2
    let cs := physicalSourceAffine ν t
    if previous = Ω then Ω else
      min Ω ((cs.1 - ε - E + 2 * previous - 1 / 10000000) / cs.2))

def physicalSourceRow (ν : Fin 2) (t : ℕ) : PhysicalSourceRowData :=
  let cs := physicalSourceAffine ν t
  let ε : ℚ := if ν = 0 then 1 / 1000000 else 1 / 10000000
  let B : ℚ := (1 / 2 + 2 * physicalSourceOmegaPrefix ν t) / physicalSourceRho
  let Bplus : ℚ :=
    (1 / 2 + 2 * physicalSourceOmegaPrefix ν (t + 1)) / physicalSourceRho
  let ξ : ℚ :=
    (cs.1 - cs.2 * physicalSourceOmegaPrefix ν (t + 1) - ε) / physicalSourceRho
  let a : ℚ := B - physicalSourceInnerRadius ν
  let b : ℚ := B - physicalSourceOuterRadius
  let η : ℚ := if physicalSourceOrder t ≤ 2 then ξ else
    (ξ + physicalSourceOuterRadius + physicalSourceInnerRadius ν - B) / 2
  { order := physicalSourceOrder t
    lowerBand := B
    upperBand := Bplus
    activation := ξ
    outerCore := a
    innerCore := b
    outerThreshold := a + η
    innerThreshold := b + η }

structure PhysicalSourceGroupData where

  dimension : ℕ

  order : ℚ

  activation : ℚ

  threshold : ℚ

  lowerRadius : ℚ

  upperRadius : ℚ

  cap : ℚ

  split : ℚ

def physicalSourceGroup (g : Fin 6) : PhysicalSourceGroupData :=
  let S := physicalSourceOuterRadius
  let T0 := physicalSourceInnerRadius 0
  let T1 := physicalSourceInnerRadius 1
  let e := physicalSourceAdvance
  ![{ dimension := 40, order := 2,
      activation := (physicalSourceRow 0 23).activation, threshold := S + e,
      lowerRadius := (physicalSourceRow 1 0).outerCore,
      upperRadius := (physicalSourceRow 1 24).outerCore,
      cap := 49152 * trialMesh, split := 24576 * trialMesh },
    { dimension := 40, order := 5 / 2,
      activation := (physicalSourceRow 1 38).activation, threshold := S + e / 2,
      lowerRadius := (physicalSourceRow 1 24).outerCore,
      upperRadius := 98303 * trialMesh,
      cap := 46580 * trialMesh, split := 19660 * trialMesh },
    { dimension := 39, order := 2,
      activation := (physicalSourceRow 0 23).activation, threshold := T0 + e,
      lowerRadius := (physicalSourceRow 0 12).innerCore,
      upperRadius := (physicalSourceRow 0 24).innerCore,
      cap := 44781 * trialMesh, split := 22390 * trialMesh },
    { dimension := 39, order := 5 / 2,
      activation := (physicalSourceRow 0 27).activation, threshold := T0 + e / 2,
      lowerRadius := (physicalSourceRow 0 24).innerCore,
      upperRadius := 89563 * trialMesh,
      cap := 35265 * trialMesh, split := 17912 * trialMesh },
    { dimension := 39, order := 2,
      activation := (physicalSourceRow 1 23).activation, threshold := T1 + e,
      lowerRadius := (physicalSourceRow 1 12).innerCore,
      upperRadius := (physicalSourceRow 1 24).innerCore,
      cap := 44976 * trialMesh, split := 22488 * trialMesh },
    { dimension := 39, order := 5 / 2,
      activation := (physicalSourceRow 1 38).activation, threshold := T1 + e / 2,
      lowerRadius := (physicalSourceRow 1 24).innerCore,
      upperRadius := 89953 * trialMesh,
      cap := 35419 * trialMesh, split := 17990 * trialMesh }] g

def physicalSourceRows (g : Fin 6) : Finset (Fin 2 × ℕ) :=
  ![(Finset.range 24).biUnion (fun t => {(0, t), (1, t)}),
    (Finset.Icc 24 27).image (fun t => (0, t)) ∪
      (Finset.Icc 24 38).image (fun t => (1, t)),
    (Finset.Icc 12 23).image (fun t => (0, t)),
    (Finset.Icc 24 27).image (fun t => (0, t)),
    (Finset.Icc 12 23).image (fun t => (1, t)),
    (Finset.Icc 24 38).image (fun t => (1, t))] g

def physicalSourceLowBoundaries (g : Fin 6) : List ℚ :=
  let ξ := (physicalSourceGroup g).activation
  let p := (physicalSourceGroup g).split
  let a : ℕ → ℚ := fun j => (1 / 20) * (6 / 5) ^ j
  ![[ξ, (3 / 2) * ξ, a 0, a 4, a 5, a 6, a 7, a 8, (a 8 + a 9) / 2, a 9, p],
    [ξ, 2 * ξ, 4 * ξ, 8 * ξ, 16 * ξ, 32 * ξ, 64 * ξ, 128 * ξ,
      256 * ξ, 1 / 100, 3 / 200, 9 / 400, 27 / 800, a 0, a 1, a 2,
      a 3, a 4, a 5, a 6, a 7, (a 7 + p) / 2, p],
    [ξ, a 0, a 4, a 6, a 8, p],
    [ξ, 2 * ξ, 1 / 100, 27 / 800, a 3, a 5, a 6, p],
    [ξ, a 1, a 4, a 5, a 7, a 8, p],
    [ξ, 2 * ξ, 16 * ξ, 64 * ξ, 256 * ξ, 9 / 400,
      a 1, a 3, a 5, a 6, a 7, p]] g

def physicalSourceRankFractions (g : Fin 6) : List ℚ :=
  ![[0, 1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1],
    [0, 1 / 16, 1 / 8, 3 / 16, 1 / 4, 5 / 16, 3 / 8,
      7 / 16, 1 / 2, 5 / 8, 3 / 4, 7 / 8, 1],
    [0, 1],
    [0, 1 / 2, 1],
    [0, 1 / 6, 1 / 2, 2 / 3, 1],
    [0, 1 / 8, 3 / 8, 1 / 2, 3 / 4, 1]] g

def physicalSourceLowCount (g : Fin 6) : ℕ := (physicalSourceLowBoundaries g).length - 1

def physicalSourceRankCount (g : Fin 6) : ℕ := (physicalSourceRankFractions g).length - 1

def physicalSourceRowCount (g : Fin 6) : ℕ :=
  physicalSourceLowCount g + physicalSourceRankCount g + 1

def physicalSourceComponentKind (g : Fin 6) (j : ℕ) : ℕ :=
  if j < physicalSourceLowCount g then 0
  else if j < physicalSourceLowCount g + physicalSourceRankCount g then 1 else 2

def physicalSourceComponentEndpoints (g : Fin 6) (j : ℕ) : ℚ × ℚ :=
  let G := physicalSourceGroup g
  if physicalSourceComponentKind g j = 0 then
    ((physicalSourceLowBoundaries g).getD j 0,
      (physicalSourceLowBoundaries g).getD (j + 1) 0)
  else if physicalSourceComponentKind g j = 1 then
    let k := j - physicalSourceLowCount g
    let q0 := G.threshold / (G.order + 1)
    (q0 + (physicalSourceRankFractions g).getD k 0 * (G.cap - q0),
      q0 + (physicalSourceRankFractions g).getD (k + 1) 0 * (G.cap - q0))
  else (G.split, G.cap)

def physicalSourceTheta (g : Fin 6) (j : ℕ) : ℚ :=
  if physicalSourceComponentKind g j = 0 then
    if g = 0 ∧ j = 2 then 120 else
      let numerator : ℚ := if g = 5 then 9 else 7
      ((⌈numerator / (physicalSourceComponentEndpoints g j).2⌉ : ℤ) : ℚ)
  else 0

def physicalSourceLowClipping (g : Fin 6) (u : ℚ) : Option ℚ :=
  let G := physicalSourceGroup g
  let absorbed : Finset (Fin 2 × ℕ) :=
    if g = 1 then physicalSourceRows 0
    else if g = 3 then physicalSourceRows 2
    else if g = 5 then physicalSourceRows 4 else ∅
  let eligible := (physicalSourceRows g ∪ absorbed).filter
    (fun row => (physicalSourceRow row.1 row.2).activation < u)
  let values : Finset ℚ := eligible.image (fun row =>
    let R := physicalSourceRow row.1 row.2
    let core := if g.val < 2 then R.outerCore else R.innerCore
    let threshold := if g.val < 2 then R.outerThreshold else R.innerThreshold
    let μ : ℚ := if R.order ≤ 2 then 2 else 5 / 2
    max core (threshold - (μ - 1) * u))
  if hvalues : values.Nonempty then some (max G.lowerRadius (values.min' hvalues)) else none

def physicalSourceAlignedCapIndex (g : Fin 6) (r : ℕ) : ℕ :=
  if g.val < 2 then
    if r ≤ 89196 then 68225 else if r ≤ 95598 then 49152 else 46580
  else if g.val < 4 then
    if r ≤ 84930 then 68225 else if r ≤ 87194 then 44781 else 35265
  else
    if r ≤ 85161 then 68225 else if r ≤ 87249 then 44976 else 35419

def physicalSourceRadialMask (g : Fin 6) (j d r : ℕ) : ℝ :=
  let G := physicalSourceGroup g
  let top : ℕ := if g.val < 2 then 98263 else if g.val < 4 then 89524 else 89914
  let lower : Option ℚ := if physicalSourceComponentKind g j = 0 then
    physicalSourceLowClipping g (physicalSourceComponentEndpoints g j).2
    else some G.lowerRadius
  match lower with
  | none => 0
  | some c =>
    if j < physicalSourceRowCount g ∧ r ≤ top ∧
        (⌊c / trialMesh⌋ : ℤ) - (d : ℤ) + 1 ≤ (r : ℤ) ∧
        (r : ℤ) ≤ (⌊G.upperRadius / trialMesh⌋ : ℤ)
    then 1 else 0

noncomputable def physicalSourceCountMeasure {d : ℕ}
    (X : Fin d → FiniteMeasure ℝ) : Measure ℝ :=
  ((∑ i : Fin d, (X i : Measure ℝ)).restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun t : ℝ => ENNReal.ofReal t⁻¹)

noncomputable def physicalSourceCover (g : Fin 6) (j : ℕ) {d : ℕ}
    (X : Fin d → FiniteMeasure ℝ) : ℝ := by
  classical
  exact
    let P := physicalSourceGroup g
    let e := physicalSourceComponentEndpoints g j
    let r : ℕ := ∑ i : Fin d, trialCellIndex (X i)
    let N := physicalSourceCountMeasure X
    let χ := physicalSourceRadialMask g j d r
    let cap : ℝ := (physicalSourceAlignedCapIndex g r : ℝ) * (trialMesh : ℝ)
    if ∀ i : Fin d, (X i : Measure ℝ) (Set.Ioi cap) = 0 then
      χ *
        (if physicalSourceComponentKind g j = 0 then
          N.real (Set.Ioc (e.1 : ℝ) (e.2 : ℝ)) *
            Real.exp ((physicalSourceTheta g j : ℝ) *
              ((∑ i : Fin d, ((X i).mass : ℝ)) +
                ((P.order : ℝ) - 1) * (e.2 : ℝ) - (P.threshold : ℝ) -
                ∑ i : Fin d, (X i : Measure ℝ).real (Set.Ioc (0 : ℝ) (e.1 : ℝ))))
        else if physicalSourceComponentKind g j = 1 then
          ∫ q : ℝ in Set.Ioc (e.1 : ℝ) (e.2 : ℝ),
            (if N (Set.Ioi q) = 0 ∧
                (2 : ℝ) ≤ N.real (Set.Ioc (((P.threshold : ℝ) - q) / (P.order : ℝ)) q)
              then (1 : ℝ) else 0) ∂N
        else
          (Nat.choose ⌊N.real (Set.Ioi (P.split : ℝ))⌋₊ 3 : ℝ))
    else 0

noncomputable def physicalSourceFaceWeight
    (Y : Fin 39 → FiniteMeasure ℝ) : ℝ := by
  classical
  exact
    if trialBaseMask Y = 1 then 1
    else if trialEnlargedMask Y = 1 then
      max |(2479900401 / 2500000000 : ℝ) + (-843183 / 1000000000 : ℝ)|
        |(-843183 / 1000000000 : ℝ)|
    else |(-843183 / 1000000000 : ℝ)|

noncomputable def physicalSourceOuterRoot (g : Fin 6) (j : ℕ) : ℝ :=
  (∑ i : Fin 40,
    ∫ X : Fin 40 → FiniteMeasure ℝ,
      physicalSourceCover g j X * physicalSourceFaceWeight (i.removeNth X) *
        trialStepFunction X ^ 2
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure)) / trialPhysicalNormalizer

noncomputable def physicalSourceOuterFace (g : Fin 6) (j : ℕ) : ℝ :=
  (∑ i : Fin 40,
    ∫ X : Fin 40 → FiniteMeasure ℝ,
      physicalSourceCover g j X * physicalSourceFaceWeight (i.removeNth X) *
        trialMarginal i (i.removeNth X) ^ 2
      ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure)) / trialPhysicalNormalizer

noncomputable def physicalSourceInnerMass (g : Fin 6) (j : ℕ) : ℝ :=
  (∑ i : Fin 40,
    ∫ Y : Fin 39 → FiniteMeasure ℝ,
      (if g.val < 4 then trialBaseMask Y else trialEnlargedMask Y) *
        physicalSourceCover g j Y * trialMarginal i Y ^ 2
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) / trialPhysicalNormalizer

end PrimeGap186

def PrimeGap186.PhysicalIntegralBounds : Prop :=
  (∀ j : Fin PrimeGap186.outerOrderTwoBounds.length,
    PrimeGap186.physicalSourceOuterRoot 0 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderTwoBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
    PrimeGap186.physicalSourceOuterFace 0 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderTwoBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.outerOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceOuterRoot 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.1 : ℝ) / (10 : ℝ) ^ 18 ∧
    PrimeGap186.physicalSourceOuterFace 1 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.outerOrderFiveHalvesBounds.get j).2.2.1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerBaseOrderTwoBounds.length,
    PrimeGap186.physicalSourceInnerMass 2 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerBaseOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerBaseOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceInnerMass 3 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerBaseOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerEnlargedOrderTwoBounds.length,
    PrimeGap186.physicalSourceInnerMass 4 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerEnlargedOrderTwoBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (∀ j : Fin PrimeGap186.innerEnlargedOrderFiveHalvesBounds.length,
    PrimeGap186.physicalSourceInnerMass 5 j.val /
        ((23685317816 : ℝ) / (10 : ℝ) ^ 24) ≤
      ((PrimeGap186.innerEnlargedOrderFiveHalvesBounds.get j).1 : ℝ) / (10 : ℝ) ^ 18) ∧
  (23685317816 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialIH ∧
  PrimeGap186.trialIH ≤ (23685317890 : ℝ) / (10 : ℝ) ^ 24 ∧
  (90248755123 : ℝ) / (10 : ℝ) ^ 24 ≤ PrimeGap186.trialJLambdaH
