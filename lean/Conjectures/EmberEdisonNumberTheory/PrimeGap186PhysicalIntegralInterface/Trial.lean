import Conjectures.EmberEdisonNumberTheory.PrimeGap186PhysicalIntegralInterface.Measures

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

section
open Set

def trialAngularSignature : Fin 11 → Multiset ℕ :=
  ![0, {2}, {3}, {4}, {5}, {6}, {2, 2}, {2, 3}, {2, 4}, {3, 3}, {2, 2, 2}]

def trialCoefficientInteger : Fin 11 → Fin 7 → ℤ :=
  ![![10000000000, -264598476112, 834262268474, -3540575351215,
      5377491111325, 116705356572254, 121730820431102],
    ![71070047507, 7222861788586, -48747932657986, 290976672545723,
      -1136422724027134, -2058910631434711, 1375878942948547],
    ![6457252424873, -61201446212885, 28811649792090, -2058803084231281,
      9970156747759406, 38278849934023144, 34806920812932737],
    ![-16779263512274, 128033707910825, 169290603857215, 7359669931312727,
      -35090795379920588, -120997133235510923, -141527585901304670],
    ![28114161526671, -276375633435566, -690482702304933, -15120456749385986,
      47650276584638031, 372137534144492224, 2191913505882230103],
    ![-21150553032771, 379875924448266, -929062247569514, -13967219843969236,
      168416050564605519, -248058724714138769, -4161797957833172083],
    ![-19004216224617, 136674974139652, -183344485344333, 1114879023072977,
      1119583327002910, -47568062965320963, 2537631525616777],
    ![31171802814567, -97428388152051, 526635309233054, 1222047580792220,
      15846796161434448, -165623953461271580, -2358019996221938729],
    ![-53602626608739, 329397902441121, 1613505134333316, 13893066541430270,
      -126262434123562668, 239934302929501943, -1506861482386002243],
    ![27653330903418, -290549334488305, -1847330641348475, 28351866831729468,
      -61505472221886320, -424266003419714347, 2585236507449911535],
    ![12374547113901, -244168600145684, 1603694896120437, -21603130476787649,
      -30285492734943698, 381987976419637874, 3605516061450295448]]

noncomputable def trialRadialPolynomial (s : Fin 11) : Polynomial ℚ :=
  Polynomial.ofFn 7 (fun d : Fin 7 => (trialCoefficientInteger s d : ℚ) / 10000000000)

def angularMonomial {R : Type*} [CommSemiring R] {d : ℕ}
    (σ : Multiset ℕ) (t : Fin d → R) : R :=
  (σ.map (fun e => ∑ i : Fin d, t i ^ e)).prod

end

def trialMesh : ℚ := (2742997 / 2624989) / 98304

def trialLargestCap : ℚ := 68225 * trialMesh

noncomputable def trialPhysicalMeasure : Measure (FiniteMeasure ℝ) :=
  ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * (trialLargestCap : ℝ)) •
    fragmentLaw (trialLargestCap : ℝ)

noncomputable def trialCellIndex (X : FiniteMeasure ℝ) : ℕ :=
  ⌊(X.mass : ℝ) / (trialMesh : ℝ)⌋₊

def trialCellMidpoint (j : ℕ) : ℚ := ((j : ℚ) + 1 / 2) * trialMesh

def trialProfile {R : Type*} [Field R] (t : R) : R :=
  (21 / 200) / (1 + t / 100) + (179 / 200) / (1 + (907 / 5) * t)

def trialProfileValue (j : ℕ) : ℚ :=
  trialProfile (trialCellMidpoint j)

theorem trialProfile_ratCast (t : ℚ) :
    trialProfile (t : ℝ) = ((trialProfile t : ℚ) : ℝ) := by
  norm_num [trialProfile]

theorem trialProfile_midpoint (j : ℕ) :
    trialProfile (trialCellMidpoint j : ℝ) = (trialProfileValue j : ℝ) :=
  trialProfile_ratCast (trialCellMidpoint j)

theorem sum_trialCellMidpoint (j : Fin 40 → ℕ) :
    (∑ i : Fin 40, (trialCellMidpoint (j i) : ℝ)) =
      (((∑ i : Fin 40, j i : ℕ) : ℝ) + 20) * (trialMesh : ℝ) := by
  push_cast [trialCellMidpoint]
  norm_num [← Finset.sum_mul, Finset.sum_add_distrib]

theorem trialProfile_pos (t : ℝ) (ht : 0 ≤ t) : 0 < trialProfile t := by
  unfold trialProfile
  positivity

def trialProfileNormalizer : ℚ :=
  ∑ j ∈ Finset.range 98264, trialProfileValue j ^ 2

noncomputable def trialOuterMask (X : Fin 40 → FiniteMeasure ℝ) : ℝ := by
  classical
  exact
    let r : ℕ := ∑ i : Fin 40, trialCellIndex (X i)
    let cap : ℕ := if r ≤ 89196 then 68225 else if r ≤ 95598 then 49152 else 46580
    if r ≤ 98263 ∧
        ∀ i : Fin 40,
          (X i : Measure ℝ) (Set.Ioi ((cap : ℝ) * (trialMesh : ℝ))) = 0
    then 1 else 0

noncomputable def trialBaseMask (Y : Fin 39 → FiniteMeasure ℝ) : ℝ := by
  classical
  exact
    let r : ℕ := ∑ i : Fin 39, trialCellIndex (Y i)
    let cap : ℕ := if r ≤ 84930 then 68225 else if r ≤ 87194 then 44781 else 35265
    if r ≤ 89524 ∧
        ∀ i : Fin 39,
          (Y i : Measure ℝ) (Set.Ioi ((cap : ℝ) * (trialMesh : ℝ))) = 0
    then 1 else 0

noncomputable def trialEnlargedMask (Y : Fin 39 → FiniteMeasure ℝ) : ℝ := by
  classical
  exact
    let r : ℕ := ∑ i : Fin 39, trialCellIndex (Y i)
    let cap : ℕ := if r ≤ 85161 then 68225 else if r ≤ 87249 then 44976 else 35419
    if r ≤ 89914 ∧
        ∀ i : Fin 39,
          (Y i : Measure ℝ) (Set.Ioi ((cap : ℝ) * (trialMesh : ℝ))) = 0
    then 1 else 0

noncomputable def trialFullMask (Y : Fin 39 → FiniteMeasure ℝ) : ℝ := by
  classical
  exact
    if (∑ i : Fin 39, trialCellIndex (Y i)) ≤ 98263 ∧
        ∀ i : Fin 39,
          (Y i : Measure ℝ) (Set.Ioi (trialLargestCap : ℝ)) = 0
    then 1 else 0

noncomputable def trialCore
    (X : Fin 40 → FiniteMeasure ℝ) (t : Fin 40 → ℝ) : ℝ :=
  trialOuterMask X * (∏ i : Fin 40, trialProfile (t i)) *
    ∑ s : Fin 11,
      (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ) ((∑ i, t i) - 9 / 10) *
        angularMonomial (trialAngularSignature s) t

noncomputable def trialFormalFunction (X : Fin 40 → FiniteMeasure ℝ) : ℝ :=
  trialCore X (fun i => ((X i).mass : ℝ))

noncomputable def trialStepFunction (X : Fin 40 → FiniteMeasure ℝ) : ℝ :=
  trialCore X (fun i => (trialCellMidpoint (trialCellIndex (X i)) : ℝ))

theorem trialStepFunction_eq_cellExpression (X : Fin 40 → FiniteMeasure ℝ) :
    trialStepFunction X =
      trialOuterMask X *
        (∏ i : Fin 40, (trialProfileValue (trialCellIndex (X i)) : ℝ)) *
          ∑ s : Fin 11,
            (trialRadialPolynomial s).eval₂ (Rat.castHom ℝ)
                ((((∑ i : Fin 40, trialCellIndex (X i) : ℕ) : ℝ) + 20) *
                  (trialMesh : ℝ) - 9 / 10) *
              angularMonomial (trialAngularSignature s)
                (fun i => (trialCellMidpoint (trialCellIndex (X i)) : ℝ)) := by
  simp only [trialStepFunction, trialCore, trialProfile_midpoint, sum_trialCellMidpoint]

noncomputable def trialMarginal
    (i : Fin 40) (Y : Fin 39 → FiniteMeasure ℝ) : ℝ :=
  ∫ X : FiniteMeasure ℝ, trialStepFunction (i.insertNth X Y) ∂trialPhysicalMeasure

noncomputable def trialPhysicalNormalizer : ℝ :=
  ((trialMesh : ℝ) * (trialProfileNormalizer : ℝ)) ^ 40

noncomputable def trialIH : ℝ :=
  (∫ X : Fin 40 → FiniteMeasure ℝ, trialStepFunction X ^ 2
    ∂Measure.pi (fun _ : Fin 40 => trialPhysicalMeasure)) / trialPhysicalNormalizer

noncomputable def trialJ0 : ℝ :=
  (∑ i : Fin 40,
    ∫ Y : Fin 39 → FiniteMeasure ℝ,
      trialBaseMask Y * trialMarginal i Y ^ 2
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) / trialPhysicalNormalizer

noncomputable def trialJPlus : ℝ :=
  (∑ i : Fin 40,
    ∫ Y : Fin 39 → FiniteMeasure ℝ,
      trialEnlargedMask Y * (1 - trialBaseMask Y) * trialMarginal i Y ^ 2
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) / trialPhysicalNormalizer

noncomputable def trialJTail : ℝ :=
  (∑ i : Fin 40,
    ∫ Y : Fin 39 → FiniteMeasure ℝ,
      trialFullMask Y * (1 - trialEnlargedMask Y) * trialMarginal i Y ^ 2
      ∂Measure.pi (fun _ : Fin 39 => trialPhysicalMeasure)) / trialPhysicalNormalizer

noncomputable def trialJLambdaH : ℝ :=
  trialJ0 +
    ((2479900401 / 2500000000 : ℝ) + (-843183 / 1000000000 : ℝ)) * trialJPlus +
      (-843183 / 1000000000 : ℝ) * trialJTail

end PrimeGap186
