import Conjectures.Erdos.ProgressionsPort.G0190

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PreparedFiniteForwardDegreeModelAttachment
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

set_option maxHeartbeats 950000 in
theorem exists_centered_forecast_twist_model_degree (s : ℕ)
    {Center Ω T X Forecast : Type*} [MeasurableSpace Center] [Nonempty Forecast] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (localBudget Pnative : ℝ) (hlocalBudget : 0 ≤ localBudget) (hPnative : 0 ≤ Pnative)
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : Measure Center) [IsProbabilityMeasure μ]
    (law : Center → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (forecast : Forecast → integerBox N → ℂ)
    {u p P massLog K C forecastCap εtail : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hmassLog : 0 ≤ massLog)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hforecastCapP : forecastCap ≤ Real.exp p)
    (hP : u + 2 * p +
      max (max localBudget (3 * Pnative + 3)) (2 * u + 4 * p + massLog + 20) + 32 ≤ P)
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f u, ‖forecast f u‖ ≤ forecastCap)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ u, ‖signal u‖ ≤ 1) →
      (∀ u, u ∉ integerBox N → signal u = 0) →
      forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp localBudget) (Real.exp localBudget)
          ⟨Real.exp localBudget, Real.exp_nonneg _⟩)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel (1 : X → ℕ) s localBudget
          (fun u : integerBox N => u.val) G) ∧
        Real.exp (-localBudget) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun u => signal u.val)
          (fun u => star (W.eval N poly u.val) * G u)‖)
    (Term : Forecast → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ)
    (centerConstant : Forecast → ∀ j, J j → ℝ)
    (twists : ∀ f, Term f → NormalizedPolynomialTwist X (Σ j, J j)
      (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
      ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
    (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog)
    (happrox : ∀ f v, ‖forecast f v - ∑ i, coefficient f i *
      (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
        Real.exp (-(2 * u + 4 * p + 12)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass ((centeredFiniteMarginal μ law hweight).siteLaw physical) C ≤ εtail)
    (htail : εtail ≤ 6 * positiveProjectionAccuracy P)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Q := max commonBudget (2 * u + 4 * p + massLog + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : X → ℕ) s commonBudget
        (fun u : integerBox N => u.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (u : integerBox N) => W.eval N poly u.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Q + 2) ∧
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests err ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).correlation err (forecast f)‖ ≤
        Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Q + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : Center × Ω → ℂ, Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ law) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ law) ≤ Real.exp (-u) := by
  intro commonBudget Q
  have hlocalCommon : localBudget ≤ commonBudget := le_max_left _ _
  have hcommon : 0 ≤ commonBudget := hlocalBudget.trans hlocalCommon
  obtain ⟨hQ, _, hcommonQ, hthreshold, hgain, _⟩ :=
    forecastAugmented_model_parameters hu hp hmassLog hcommon
  let shifted := fun f i => (twists f i).shiftConstant (centerConstant f)
  let atom := fun f i (v : integerBox N) => (shifted f i).eval N poly v.val
  have hatom (f) (i) : atom f i ∈
      twistedNativeSampleFunctions (1 : X → ℕ) s commonBudget
        (fun v : integerBox N => v.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩) v => W.eval N poly v.val) :=
    centeredForecastTwist_mem_common_family localBudget Pnative hPnative
      twists N poly centerConstant f i
  have happrox' (f) (v : integerBox N) :
      ‖forecast f v - ∑ i, coefficient f i * atom f i v‖ ≤
        forecastAugmentedUnitThreshold u p K C forecastCap / 8 := by
    have he := (happrox f v).trans (forecastAugmented_approximation_precision
      hu hp hK (zero_le_one.trans hC) hKp hCp hforecastCapP)
    change ‖forecast f v - ∑ i, coefficient f i *
      ((twists f i).shiftConstant (centerConstant f)).eval N poly v.val‖ ≤ _
    rw [centeredForecastTwist_sum_eq twists coefficient N poly centerConstant f v.val]
    exact he
  have hdetectCommon (signal : (X → ℤ) → ℂ)
      (hsignal : ∀ v, ‖signal v‖ ≤ 1)
      (hzero : ∀ v, v ∉ integerBox N → signal v = 0)
      (hlarge : forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) site slices tests signal) :
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩) (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel (1 : X → ℕ) s commonBudget
          (fun v : integerBox N => v.val) G) ∧
        Real.exp (-Q) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun v => signal v.val)
          (fun v => star (W.eval N poly v.val) * G v)‖ := by
    obtain ⟨W, G, hG, hc⟩ := hdetect signal hsignal hzero hlarge
    have he : Real.exp localBudget ≤ Real.exp commonBudget := Real.exp_le_exp.mpr hlocalCommon
    let W' := W.mono he he
      (show (⟨Real.exp localBudget, Real.exp_nonneg _⟩ : ℝ≥0) ≤
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩ from he)
    refine ⟨W', G, hG.map (fun model => model.mono hlocalCommon), ?_⟩
    exact hgain.trans ((Real.exp_le_exp.mpr (neg_le_neg hlocalCommon)).trans hc)
  exact exists_averaged_normalizedTwist_forecast_joint_model N poly μ law hweight
    physical site hphysical slices tests (1 : X → ℕ) s commonBudget forecast
    hu hp hQ hmassLog hK hC hforecastCap hKp hCp hforecastCapP hthreshold hP
    hslices hsize htests hforecast hdetectCommon Term coefficient atom hatom
    (Real.exp_nonneg massLog) le_rfl hmass happrox' hexcess htail input hinput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (s + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

def SharedWidthPreparedCenteredForecastModelDegreeInterface
    (Pchart Qstride Pmaster Plate _pGain Pphysical coarseTarget : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ {E : ℝ},
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m s) (s + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn)
      (hξle : ξn ≤ normalizedTupleNarrowWidth (Fin nX)
        (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
        (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect qDetect (α / 2))
        Pphysical coarseTarget),
    ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    let hξone : ξn ≤ 1 := hξle.trans (min_le_left _ _)
    let Pmarginal := r.Pproj
    let required := max r.required ((max Pmarginal E + preparedCenteredMarginalExponent m) ^
      preparedCenteredMarginalExponent m)
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    let Zcenter := fun center => selectedJointDensityMass bases stride cells V
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
    ∃ hnormalizerCenter : ∀ center,
      |Zcenter center - 1| ≤ Real.exp (-E) ∧
      Zcenter center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Zcenter center ∧ (Zcenter center)⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hnormalizerCenter center).2.2.1
    ∃ hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    let pathLaw := centeredFiniteMarginal μ centeredLaw hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    letI : Nonempty Sites := by
      have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
        cases k with
        | inl g => exact S.positive
        | inr j => exact allocatedPrincipalSides_pos B U basis S j
      let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
      exact (integerBox_nonempty sides).to_subtype
    let hrootSum := fun t : Sites => allocatedParameterBox_root_bound B U basis S t
    let physical := narrowPhysicalSiteMap (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτSpatial hξone N hN
      _hmargin e hrootSum
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
      (pathLaw.siteLaw physical) Ctail ≤ 6 * positiveProjectionAccuracy E ∧
    ∀ {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
      {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)] [∀ z j, LieAlgebra ℚ (Ldetect z j)]
      {dims : ∀ z, Tests z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
      (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) s (dims z j))
      (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
      (slices : ∀ z, Tests z → Finset Sites)
      (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
      (stepdetect : ∀ z, Tests z → ℕ)
      (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ),
    (∀ z j, 0 < stepdetect z j) →
    (∀ z j, (slices z j).image e = commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j)) →
    (∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)) pSlice ((slices z j).image e)) →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect →
    (∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect)) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    let budget := r.nativeBudget
    let tests := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))
    ∀ {Forecast : Type} [Nonempty Forecast]
      (forecast : Forecast → integerBox N → ℂ)
      {PforecastNative massLog : ℝ},
      0 ≤ PforecastNative → 0 ≤ massLog →
      u + 2 * p + max (max budget (3 * PforecastNative + 3))
        (2 * u + 4 * p + massLog + 20) + 32 ≤ E →
    ∀ (Term : Forecast → Type) [∀ f, Fintype (Term f)]
      (coefficient : ∀ f, Term f → ℂ)
      (centerConstant : Forecast → ∀ j, J j → ℝ)
      (twists : ∀ f, Term f → NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp (3 * PforecastNative + 3)) (Real.exp (3 * PforecastNative + 3))
        ⟨Real.exp (3 * PforecastNative + 3), Real.exp_nonneg _⟩),
      (∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog) →
      (∀ f v, ‖forecast f v - ∑ i, coefficient f i *
        (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
          Real.exp (-(2 * u + 4 * p + 12))) →
      (∀ f v, ‖forecast f v‖ ≤ forecastCap) →
    ∀ (input : integerBox N → ℂ), (∀ v, ‖input v‖ ≤ Real.exp p) →
    let commonBudget := max budget (3 * PforecastNative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + massLog + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : Fin nX → ℕ) s commonBudget
        (fun v : integerBox N => v.val)
        (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (v : integerBox N) => W.eval N poly v.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Qmodel + 2) ∧
      sampledSliceSeminorm pathLaw physical slices tests err ≤ Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).correlation
        err (forecast f)‖ ≤ Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ,
        Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ centeredLaw) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ centeredLaw) ≤ Real.exp (-u)

omit [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [μ.IsAddLeftInvariant] in

theorem sharedWidthPreparedCenteredForecastModelDegreeInterface_of_radius
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hMaster : 0 ≤ Pmaster) (hLate : Pmaster ≤ Plate)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hCtail : Ctail ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p)
    (hSource : SharedWidthPreparedCenteredModelMarginalRadiusInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) («α» := α) (τ := τ) (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    SharedWidthPreparedCenteredForecastModelDegreeInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff E hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone Pmarginal required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hnormalizerCenter, hweight,
      hexcess, hdetect⟩ :=
    hSource hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn hξle hξLate cells poly hpoly hmem hsize hrank hRank hCells
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path Zcenter
  refine ⟨hnormalizerCenter, ?_⟩
  intro centeredLaw
  refine ⟨hweight, ?_⟩
  intro pathLaw sides Sites e hrootSum physical
  let : Nonempty Sites := by
    have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
      cases k with
      | inl g => exact S.positive
      | inr j => exact allocatedPrincipalSides_pos B U basis S j
    let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
    exact (integerBox_nonempty sides).to_subtype
  refine ⟨hexcess, ?_⟩
  intro Tests instTests Ldetect instLie instAlg dims instTopo instAdd instSmul instT2
    Ddetect Vdetect slices cdetect stepdetect Hdetect hstep hSlices hDense
    hnum hcomplex hcap budget tests Forecast instForecast forecast PforecastNative massLog
    hForecastNative hMassLog hModelPrecision Term instTerm coefficient centerConstant twists
    hCoeffMass hApprox hForecast input hinput
  let : ∀ i, NeZero (N i) := fun i => ⟨(hN i).ne'⟩
  have hKp : Kslice ≤ Real.exp p := Real.exp_le_exp.mpr hSliceLog
  have hCap := marginalCap_max_one_exp_bound hp hCtail
  have hα : 0 < α := (forecastAugmentedUnitThreshold_bounds hu hp
    (Real.exp_nonneg _) (zero_le_one.trans hCap.1) hKp hCap.2 hForecastCapP).1
  have hbudget : 0 ≤ budget :=
    (((Classical.choose_spec (exists_preparedModularGeneralDetector_resource_budget
      (preparedModularGeneralDetectorConstants m s) (s + 1))).2 hMaster hLate).1).nativeBudget.1
  have hslices := preparedCenteredForecast_slice_family_bounds B U basis S slices hDense
  have htests (z) (j) (t : Sites) : ‖tests z j t‖ ≤ 1 :=
    preparedCenteredForecast_niltest_star_eval_bound (Vdetect z j) (hcap z j)
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t))
  have hmodelDetect (signal : (Fin nX → ℤ) → ℂ)
      (hsignal : ∀ t, ‖signal t‖ ≤ 1)
      (hzero : ∀ t, t ∉ integerBox N → signal t = 0)
      (hlarge : α ≤ sampledSliceSeminorm pathLaw
        (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices tests signal) :=
    hdetect Ddetect Vdetect slices cdetect stepdetect Hdetect hstep hSlices hDense
      hnum hcomplex hcap signal hα hsignal hzero hlarge
  have hExcessCap := (FiniteProbabilityWeights.excessMass_max_one_le
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox)
    (pathLaw.siteLaw physical) Ctail).trans hexcess
  exact exists_centered_forecast_twist_model_degree s N poly budget PforecastNative hbudget hForecastNative
    μ centeredLaw hweight physical
    (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val))
    (fun _ _ => rfl) slices tests forecast hu hp hMassLog (Real.exp_nonneg _)
    hCap.1 hForecastCap hKp hCap.2 hForecastCapP hModelPrecision
    hslices.1 hslices.2 htests hForecast hmodelDetect Term coefficient centerConstant twists
    hCoeffMass hApprox hExcessCap le_rfl input hinput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

section Chain

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap

variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

include ν in

theorem preparedUniformDegreeModelChainDegree
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hDirect : PreparedModularGeneralDirectDetectionFreeTrimPreparedSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) («α» := α / 2) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget)
    {D : ℝ} (hMaster : 0 ≤ Pmaster) (hLate : Pmaster ≤ Plate)
    (hd : AllocatedComparisonDimensions (G := G) B (Fin (s + 1)) selectedRows D)
    (hD : D ≤ Pmaster) (hnX : (nX : ℝ) ≤ Pmaster)
    (hChartMaster : Pchart ≤ Pmaster) (hStrideMaster : Qstride ≤ Pmaster)
    (hPhysicalMaster : Pphysical ≤ Pmaster)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp Pmaster)
    (hσLate : ∀ j, (σ j)⁻¹ ≤ Real.exp Plate)
    (hLLate : (S.value : ℝ) ≤ Real.exp Plate) (hσone : ∀ j, σ j ≤ 1)
    (hsmall : ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) →
      (∀ j, C j ≤ Real.exp Pchart) →
      ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hCtail : Ctail ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p) :
    SharedWidthPreparedCenteredForecastModelDegreeInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  have hProjection := sharedWidthPreparedCenteredModelMarginalProjectionData_of_direct
    B U basis hR hσ S selection stride N Pdetect uSource pModel pSlice Vtail α τ hb o ν μ
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hDirect hMaster hLate
    hd hD hnX hChartMaster hStrideMaster hPhysicalMaster hRP hσLate hLLate hσone
  have hRadius := sharedWidthPreparedCenteredModelMarginalRadiusInterface_of_projection
    B U basis hR hσ S selection stride N Pdetect uSource pModel pSlice Vtail α τ hb o μ
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hProjection hsmall
  exact sharedWidthPreparedCenteredForecastModelDegreeInterface_of_radius
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (μ := μ)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hMaster hLate
    hu hp hSliceLog hCtail hForecastCap hForecastCapP hRadius

end Chain

section Geometry

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (u p : ℝ)
local notation "uSource" => u + 2 * p + 1
variable (Pdetect : Polynomial ℕ) (pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap

variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
include ν bW in

theorem preparedUniformDegreeGeometryModelDegree (hsm : s ≤ m)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B))
      (sampledSupportedSlicedDetectionConstant s Pdetect)
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius uSource pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s
      (sampledSupportedSlicedDetectionConstant s Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * uSource + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσone : ∀ j, σ j ≤ 1)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((j.val + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hcapacity : (s + 1) * (s + 3) ≤ Fintype.card G)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hCtail : Ctail ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p) :
    SharedWidthPreparedCenteredForecastModelDegreeInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) («uSource» := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget ∧
    (normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect pDetect pDetect (α / 2)) Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate := by
  let : CompactSpace (CoefficientTorus (K := Fin (s + 1)) U) :=
    coefficientTorus_compact_of_lattice U
  let : MeasurableSpace (CoefficientTorus (K := Fin (s + 1)) U) := borel _
  let : BorelSpace (CoefficientTorus (K := Fin (s + 1)) U) := ⟨rfl⟩
  let : MeasurableSpace (SiteTorus (Finset (Fin (s + 1))) U) := borel _
  let : BorelSpace (SiteTorus (Finset (Fin (s + 1))) U) := ⟨rfl⟩
  have hKp : Kslice ≤ Real.exp p := Real.exp_le_exp.mpr hSliceLog
  have hCap := marginalCap_max_one_exp_bound hp hCtail
  have hC : 0 ≤ max 1 Ctail := zero_le_one.trans hCap.1
  have hαlower := (forecastAugmented_separate_source_precision hu hp scalar.model_master.1
    (Real.exp_nonneg _) hC hKp hCap.2 hForecastCapP).2
  have hαone : α / 2 ≤ 1 := by
    have h := (forecastAugmentedUnitThreshold_bounds hu hp
      (Real.exp_nonneg _) hC hKp hCap.2 hForecastCapP).2.1
    linarith only [h]
  have hDirect := preparedUniformDegreeDirectSource_of_geometry
    (B := B) (U := U) (basis := basis) (hR := hR) (hσ := hσ) (S := S)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) («α» := α / 2) (τ := τ)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := probabilityAddHaar (CoefficientTorus (K := Fin (s + 1)) U))
    hsm Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain
    Pphysical coarseTarget pRadius scalar geometryAt hRone hRinv hσone hSLate
    hBa hBi hcapacity hαlower hαone
  obtain ⟨⟨geometry⟩, hgainKernel⟩ := geometryAt
  constructor
  · exact preparedUniformDegreeModelChainDegree
      (B := B) (U := U) (basis := basis) (hR := hR) (hσ := hσ) (S := S)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) («uSource» := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (ν := ν) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hDirect
      scalar.master_nonneg scalar.late geometry.hdimensions scalar.dimension_master
      scalar.ambient_master scalar.chart_master scalar.stride_master.2 scalar.physical_master.2
      (fun j => (hRinv j).trans (Real.exp_le_exp.mpr scalar.radius_master))
      (fun j => (geometry.hσi j).trans (Real.exp_le_exp.mpr scalar.scale_late))
      hSLate hσone (fun C hC hBound => (geometry.hbudgets C hC hBound).1)
      hu hp hSliceLog hCtail hForecastCap hForecastCapP
  · have hMk := (hgainKernel (α / 2) hαlower).2.1
    have hCoarse : 0 ≤ coarseTarget := by
      linarith only [scalar.gain_master.1, scalar.coarse_lower]
    have hwidth := preparedModularDetector_narrow_width B selection scalar.physical_master.1
      hCoarse (hMk.trans (Real.exp_le_exp.mpr scalar.kernel_physical))
      scalar.detector_physical scalar.variables_physical scalar.ambient_physical
    exact hwidth.2.trans (Real.exp_le_exp.mpr scalar.xi_late)

end Geometry

section Availability

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (sourceU : ℝ)
variable (Pdetect : Polynomial ℕ) (pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog sourceU pModel
local notation "qDetect" => allocatedModelTestLog sourceU pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ : ℝ)

variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

def PreparedScheduledDegreeModelAvailability
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ) : Prop :=
  ∀ (u p forecastCap : ℝ), sourceU = u + 2 * p + 1 →
    0 ≤ u → 0 ≤ p →
    pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p →
    Ctail ≤ Real.exp p → 0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    SharedWidthPreparedCenteredForecastModelDegreeInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := sourceU) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget ∧
    (normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect pDetect pDetect
        (forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap / 2))
      Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate

include ν bW in

theorem preparedFiniteScheduleDegreeGeometryModel
    (Cdetect : ℕ)
    (hCdetect : Cdetect = sampledSupportedSlicedDetectionConstant s Pdetect)
    (hsm : s ≤ m)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B)) Cdetect
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius sourceU pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s Cdetect nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * sourceU + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσone : ∀ j, σ j ≤ 1)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((j.val + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hcapacity : (s + 1) * (s + 3) ≤ Fintype.card G) :
    PreparedScheduledDegreeModelAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  intro u p forecastCap hsource hu hp hslice htail hcap hcapP
  rw [hCdetect, hsource] at scalar geometryAt
  rw [hsource]
  exact preparedUniformDegreeGeometryModelDegree
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ)
    hsm Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius
    scalar geometryAt hRone hRinv hσone hSLate hBa hBi hcapacity
    hu hp hslice htail hcap hcapP

end Availability

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (s + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

variable (Good : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

def SharedWidthPreparedCenteredForecastDegreeModelExtensionInterface
    (Pchart Qstride Pmaster Plate _pGain Pphysical coarseTarget extraRequired : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ {E : ℝ},
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m s) (s + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn)
      (hξle : ξn ≤ normalizedTupleNarrowWidth (Fin nX)
        (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
        (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect qDetect (α / 2))
        Pphysical coarseTarget),
    ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    let hξone : ξn ≤ 1 := hξle.trans (min_le_left _ _)
    let Pmarginal := r.Pproj
    let modelRequired := max r.required ((max Pmarginal E + preparedCenteredMarginalExponent m) ^
      preparedCenteredMarginalExponent m)
    let required := max modelRequired extraRequired
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    let Zcenter := fun center => selectedJointDensityMass bases stride cells V
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
    ∃ hnormalizerCenter : ∀ center,
      |Zcenter center - 1| ≤ Real.exp (-E) ∧
      Zcenter center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Zcenter center ∧ (Zcenter center)⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hnormalizerCenter center).2.2.1
    ∃ hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    Good poly hmem V bases centeredLaw ∧
    let pathLaw := centeredFiniteMarginal μ centeredLaw hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    letI : Nonempty Sites := by
      have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
        cases k with
        | inl g => exact S.positive
        | inr j => exact allocatedPrincipalSides_pos B U basis S j
      let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
      exact (integerBox_nonempty sides).to_subtype
    let hrootSum := fun t : Sites => allocatedParameterBox_root_bound B U basis S t
    let physical := narrowPhysicalSiteMap (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτSpatial hξone N hN
      _hmargin e hrootSum
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
      (pathLaw.siteLaw physical) Ctail ≤ 6 * positiveProjectionAccuracy E ∧
    ∀ {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
      {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)] [∀ z j, LieAlgebra ℚ (Ldetect z j)]
      {dims : ∀ z, Tests z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
      (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) s (dims z j))
      (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
      (slices : ∀ z, Tests z → Finset Sites)
      (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
      (stepdetect : ∀ z, Tests z → ℕ)
      (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ),
    (∀ z j, 0 < stepdetect z j) →
    (∀ z j, (slices z j).image e = commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j)) →
    (∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)) pSlice ((slices z j).image e)) →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect →
    (∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect)) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    let budget := r.nativeBudget
    let tests := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))
    ∀ {Forecast : Type} [Nonempty Forecast]
      (forecast : Forecast → integerBox N → ℂ)
      {PforecastNative massLog : ℝ},
      0 ≤ PforecastNative → 0 ≤ massLog →
      u + 2 * p + max (max budget (3 * PforecastNative + 3))
        (2 * u + 4 * p + massLog + 20) + 32 ≤ E →
    ∀ (Term : Forecast → Type) [∀ f, Fintype (Term f)]
      (coefficient : ∀ f, Term f → ℂ)
      (centerConstant : Forecast → ∀ j, J j → ℝ)
      (twists : ∀ f, Term f → NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp (3 * PforecastNative + 3)) (Real.exp (3 * PforecastNative + 3))
        ⟨Real.exp (3 * PforecastNative + 3), Real.exp_nonneg _⟩),
      (∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog) →
      (∀ f v, ‖forecast f v - ∑ i, coefficient f i *
        (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
          Real.exp (-(2 * u + 4 * p + 12))) →
      (∀ f v, ‖forecast f v‖ ≤ forecastCap) →
    ∀ (input : integerBox N → ℂ), (∀ v, ‖input v‖ ≤ Real.exp p) →
    let commonBudget := max budget (3 * PforecastNative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + massLog + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : Fin nX → ℕ) s commonBudget
        (fun v : integerBox N => v.val)
        (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (v : integerBox N) => W.eval N poly v.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Qmodel + 2) ∧
      sampledSliceSeminorm pathLaw physical slices tests err ≤ Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).correlation
        err (forecast f)‖ ≤ Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ,
        Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ centeredLaw) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ centeredLaw) ≤ Real.exp (-u)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ} (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))

def PreparedFiniteScheduleDegreeModelsAtLaw
    {Path : Type} [Fintype Path] [MeasurableSpace Path] [MeasurableSingletonClass Path]
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hbox : (integerBox N).Nonempty)
    (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U → FiniteProbabilityWeights Path)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Path → integerBox (Sum.elim (fun _ : G => S.value)
      (allocatedPrincipalSides B U basis S)) → integerBox N)
    (degree : ℕ) (uModel pInput cap sliceLog testLog budget E : ℝ) : Prop :=
    let pathLaw := centeredFiniteMarginal μ law hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    ∀ {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
      {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)] [∀ z j, LieAlgebra ℚ (Ldetect z j)]
      {dims : ∀ z, Tests z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
      (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) degree (dims z j))
      (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
      (slices : ∀ z, Tests z → Finset Sites)
      (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
      (stepdetect : ∀ z, Tests z → ℕ)
      (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ),
    (∀ z j, 0 < stepdetect z j) →
    (∀ z j, (slices z j).image e = commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j)) →
    (∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)) sliceLog ((slices z j).image e)) →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) testLog →
    (∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) testLog)) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    let tests := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))
    ∀ {Forecast : Type} [Nonempty Forecast]
      (forecast : Forecast → integerBox N → ℂ)
      {PforecastNative massLog : ℝ},
      0 ≤ PforecastNative → 0 ≤ massLog →
      uModel + 2 * pInput + max (max budget (3 * PforecastNative + 3))
        (2 * uModel + 4 * pInput + massLog + 20) + 32 ≤ E →
    ∀ (Term : Forecast → Type) [∀ f, Fintype (Term f)]
      (coefficient : ∀ f, Term f → ℂ)
      (centerConstant : Forecast → ∀ j, J j → ℝ)
      (twists : ∀ f, Term f → NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp (3 * PforecastNative + 3)) (Real.exp (3 * PforecastNative + 3))
        ⟨Real.exp (3 * PforecastNative + 3), Real.exp_nonneg _⟩),
      (∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog) →
      (∀ f v, ‖forecast f v - ∑ i, coefficient f i *
        (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
          Real.exp (-(2 * uModel + 4 * pInput + 12))) →
      (∀ f v, ‖forecast f v‖ ≤ cap) →
    ∀ {Branch : Type} [Fintype Branch]
      (input : Branch → integerBox N → ℂ), (∀ branch v, ‖input branch v‖ ≤ Real.exp pInput) →
    let commonBudget := max budget (3 * PforecastNative + 3)
    let Qmodel := max commonBudget (2 * uModel + 4 * pInput + massLog + 20)
    let native := twistedNativeSampleFunctions (1 : Fin nX → ℕ) degree commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm := sampledSliceSeminorm pathLaw physical slices tests
    let selectedLocal := fun (err : integerBox N → ℂ)
      (errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) =>
      ∀ center z, ∃ j, errLocal (center, z) =
        𝔼 t ∈ slices z j, err (physical z t) * tests z j t
    ∃ models : Branch → CenteredForecastModel (integerBox N),
      ∀ branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        native (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) forecast
        localSeminorm selectedLocal (input branch) (Real.exp (Qmodel + 2))
        (Real.exp (-uModel)) (Real.exp (2 * Qmodel + 2 * uModel + 4 * pInput + 34))
        (models branch)

variable {Stage : Type} [Fintype Stage] (degree : Stage → ℕ)
variable (selection : ∀ k, Fin (degree k + 1) ↪ G) (kModel : Stage)
variable (uSource modelLog sliceLog uModel pInput forecastCap : Stage → ℝ)
variable (Good : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

def PreparedFiniteScheduleDegreeModelExtensionInterface
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ {E : ℝ},
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := fun k => preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants m (degree k)) (degree k + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn)
      (hξle : ∀ k, ξn ≤ normalizedTupleNarrowWidth (Fin nX)
        (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
        (allocatedDetectedKernelCutoff (degree k) G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect (allocatedModelTestLog (uSource k) (modelLog k))
          (allocatedModelTestLog (uSource k) (modelLog k))
          (forecastAugmentedUnitThreshold (uModel k) (pInput k)
            (Real.exp (sliceLog k * Fintype.card (LayerSamplerVariables G I n B)))
            (max 1 Ctail) (forecastCap k) / 2))
        Pphysical coarseTarget),
    ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    let hξone : ξn ≤ 1 := (hξle kModel).trans (min_le_left _ _)
    let modelRequired := fun k => max (r k).required
      ((max (r k).Pproj E + preparedCenteredMarginalExponent m) ^ preparedCenteredMarginalExponent m)
    let required := max (∑ k, max 0 (modelRequired k)) extraRequired
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-(r kModel).E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    let Zcenter := fun center => selectedJointDensityMass bases stride cells V
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
    ∃ hnormalizerCenter : ∀ center,
      |Zcenter center - 1| ≤ Real.exp (-E) ∧
      Zcenter center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Zcenter center ∧ (Zcenter center)⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hnormalizerCenter center).2.2.1
    ∃ hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    Good poly hmem V bases centeredLaw ∧
    let pathLaw := centeredFiniteMarginal μ centeredLaw hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    letI : Nonempty Sites := by
      have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
        cases k with
        | inl g => exact S.positive
        | inr j => exact allocatedPrincipalSides_pos B U basis S j
      let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
      exact (integerBox_nonempty sides).to_subtype
    let hrootSum := fun t : Sites => allocatedParameterBox_root_bound B U basis S t
    let physical := narrowPhysicalSiteMap (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτSpatial hξone N hN
      _hmargin e hrootSum
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
      (pathLaw.siteLaw physical) Ctail ≤ 6 * positiveProjectionAccuracy E ∧
    ∀ k, PreparedFiniteScheduleDegreeModelsAtLaw B U basis S N Pdetect μ poly hbox
      centeredLaw hweight physical (degree k) (uModel k) (pInput k) (forecastCap k) (sliceLog k)
      (allocatedModelTestLog (uSource k) (modelLog k)) (r k).nativeBudget E

theorem preparedFiniteScheduleDegreeModelAttachment
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired : ℝ)
    (pGain : Stage → ℝ)
    (hModels : ∀ k, SharedWidthPreparedCenteredForecastModelDegreeInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource k) (pModel := modelLog k)
      (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
      (u := uModel k) (p := pInput k) (forecastCap := forecastCap k)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget)
    (hGoodModel : SharedWidthPreparedCenteredForecastDegreeModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection kModel) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource kModel) (pModel := modelLog kModel)
      (pSlice := sliceLog kModel) (Vtail := Vtail) (τ := τ)
      (u := uModel kModel) (p := pInput kModel) (forecastCap := forecastCap kModel)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate (pGain kModel) Pphysical coarseTarget extraRequired) :
    PreparedFiniteScheduleDegreeModelExtensionInterface
      B U basis hR hσ S stride N Pdetect Vtail τ hb o μ
      degree selection kModel uSource modelLog sliceLog uModel pInput forecastCap Good
      Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff E hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z
  have hstageRequired (k : Stage) : modelRequired k ≤ required := by
    have hs : max 0 (modelRequired k) ≤ ∑ j, max 0 (modelRequired j) :=
      Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ k)
    exact (le_max_right _ _).trans (hs.trans (le_max_left _ _))
  have hanchorRequired : max (modelRequired kModel) extraRequired ≤ required :=
    max_le (hstageRequired kModel) (le_max_right _ _)
  have hsizeAnchor (i) : Real.exp (max (modelRequired kModel) extraRequired) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hanchorRequired).trans (hsize i)
  have hRankAnchor : Real.exp (max (modelRequired kModel) extraRequired) ≤ Rrank :=
    (Real.exp_le_exp.mpr hanchorRequired).trans hRank
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hnormalizerCenter,
      hweight, hgood, hexcess, _hbaseModel⟩ :=
    hGoodModel hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn (hξle kModel) hξLate cells poly hpoly hmem hsizeAnchor hrank hRankAnchor hCells
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path Zcenter
  refine ⟨hnormalizerCenter, ?_⟩
  intro centeredLaw
  refine ⟨hweight, hgood, ?_⟩
  intro pathLaw sides Sites e hrootSum physical
  let : Nonempty Sites := by
    have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
      cases k with
      | inl g => exact S.positive
      | inr j => exact allocatedPrincipalSides_pos B U basis S j
    let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
    exact (integerBox_nonempty sides).to_subtype
  refine ⟨hexcess, ?_⟩
  intro k
  have hsizeStage (i) : Real.exp (modelRequired k) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (hstageRequired k)).trans (hsize i)
  have hRankStage : Real.exp (modelRequired k) ≤ Rrank :=
    (Real.exp_le_exp.mpr (hstageRequired k)).trans hRank
  obtain ⟨_hNk, _hbasesk, _hboxk, _hmassk, _hnormk, _hmargink,
      _hnormCenterk, _hweightk, _hexcessk, hstage⟩ :=
    hModels k hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn (hξle k) hξLate cells poly hpoly hmem hsizeStage hrank hRankStage hCells
  unfold PreparedFiniteScheduleDegreeModelsAtLaw
  intro pathLaw' sides' Sites' e' Tests instTests Ldetect instLie instAlg dims
    instTopo instAdd instSmul instT2 Ddetect Vdetect slices cdetect stepdetect Hdetect
    hstep hSlices hDense hnum hcomplex hcap tests Forecast instForecast forecast
    PforecastNative massLog hForecastNative hMassLog hModelPrecision
    Term instTerm coefficient centerConstant twists hCoeffMass hApprox hForecast
    Branch instBranch input hinput commonBudget Qmodel native localSeminorm selectedLocal
  have hsingle := hstage Ddetect Vdetect slices cdetect stepdetect Hdetect
    hstep hSlices hDense hnum hcomplex hcap forecast hForecastNative hMassLog
    hModelPrecision Term coefficient centerConstant twists hCoeffMass hApprox hForecast
  have hsingleModel : ∀ f : integerBox N → ℂ, (∀ v, ‖f v‖ ≤ Real.exp (pInput k)) →
      ∃ model : CenteredForecastModel (integerBox N),
        CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ centeredLaw)
          native (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) forecast
          localSeminorm selectedLocal f (Real.exp (Qmodel + 2)) (Real.exp (-uModel k))
          (Real.exp (2 * Qmodel + 2 * uModel k + 4 * pInput k + 34)) model := by
    intro f hf
    obtain ⟨nterms, hpos, models, coeff, err, hspec⟩ := hsingle f hf
    exact ⟨⟨nterms, hpos, models, coeff, err⟩, hspec⟩
  exact exists_centeredFiniteForecastModels
    (centeredFiniteProbabilityMeasure μ centeredLaw) native
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) forecast
    localSeminorm selectedLocal input (Real.exp (pInput k)) (Real.exp (Qmodel + 2))
    (Real.exp (-uModel k)) (Real.exp (2 * Qmodel + 2 * uModel k + 4 * pInput k + 34))
    hinput hsingleModel

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ} (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))

variable {Stage : Type} [Fintype Stage] (degree : Stage → ℕ)
variable (selection : ∀ k, Fin (degree k + 1) ↪ G) (kModel : Stage)
variable (uSource modelLog sliceLog uModel pInput forecastCap : Stage → ℝ)
variable (Good : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

theorem preparedFiniteScheduleDegreeModelAttachment_of_availability
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired : ℝ)
    (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDegreeModelAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := uSource k) (pModel := modelLog k)
      (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget)
    (hsource : ∀ k, uSource k = uModel k + 2 * pInput k + 1)
    (hu : ∀ k, 0 ≤ uModel k) (hp : ∀ k, 0 ≤ pInput k)
    (hslice : ∀ k, sliceLog k * Fintype.card (LayerSamplerVariables G I n B) ≤ pInput k)
    (htail : ∀ k, Ctail ≤ Real.exp (pInput k))
    (hcap : ∀ k, 0 ≤ forecastCap k) (hcapP : ∀ k, forecastCap k ≤ Real.exp (pInput k))
    (hGoodModel : SharedWidthPreparedCenteredForecastDegreeModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection kModel) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource kModel) (pModel := modelLog kModel)
      (pSlice := sliceLog kModel) (Vtail := Vtail) (τ := τ)
      (u := uModel kModel) (p := pInput kModel) (forecastCap := forecastCap kModel)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate (pGain kModel) Pphysical coarseTarget extraRequired) :
    PreparedFiniteScheduleDegreeModelExtensionInterface
      B U basis hR hσ S stride N Pdetect Vtail τ hb o μ
      degree selection kModel uSource modelLog sliceLog uModel pInput forecastCap Good
      Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired ∧
    0 < Real.exp (-Plate) ∧ (Real.exp (-Plate))⁻¹ = Real.exp Plate ∧
    ∀ k, Real.exp (-Plate) ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
      (allocatedDetectedKernelCutoff (degree k) G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (uSource k) (modelLog k))
        (allocatedModelTestLog (uSource k) (modelLog k))
        (forecastAugmentedUnitThreshold (uModel k) (pInput k)
          (Real.exp (sliceLog k * Fintype.card (LayerSamplerVariables G I n B)))
          (max 1 Ctail) (forecastCap k) / 2)) Pphysical coarseTarget := by
  have hstage (k) := hAvailable k (uModel k) (pInput k) (forecastCap k)
    (hsource k) (hu k) (hp k) (hslice k) (htail k) (hcap k) (hcapP k)
  refine ⟨?_, ?_⟩
  · exact preparedFiniteScheduleDegreeModelAttachment B U basis hR hσ S stride N Pdetect
      Vtail τ hb o μ degree selection kModel uSource modelLog sliceLog uModel pInput forecastCap Good
      Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired pGain
      (fun k => (hstage k).1) hGoodModel
  · exact sharedWidthNormalizedTuplePreparedChoice (fun k : Stage => degree k + 1)
      (fun k => allocatedDetectedKernelCutoff (degree k) G
        (Fintype.card (LayerSamplerVariables G I n B)) Pdetect
        (allocatedModelTestLog (uSource k) (modelLog k))
        (allocatedModelTestLog (uSource k) (modelLog k))
        (forecastAugmentedUnitThreshold (uModel k) (pInput k)
          (Real.exp (sliceLog k * Fintype.card (LayerSamplerVariables G I n B)))
          (max 1 Ctail) (forecastCap k) / 2))
      selection (fun _ => Pphysical) (fun _ => coarseTarget) Plate
      (fun k => (hstage k).2)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ} (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (Vtail : Fin m → ℝ≥0) (τ : ℝ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))

variable (depth A Cslice : ℕ) (stageCountConstant : ℕ → ℕ)
variable (selection : ∀ k : Fin (depth + 1), Fin ((Fin.val k) + 1) ↪ G)
variable (x gainLog stageLog : ℝ)
local notation "Stage" => Fin (depth + 1)
local notation "sourceU" => fun k : Stage =>
  preparedFiniteForwardSourcePrecision A stageCountConstant (Fin.val k) x gainLog stageLog
local notation "modelLog" => fun k : Stage => preparedFiniteForwardWork A stageCountConstant (Fin.val k) x
local notation "sliceLog" => fun k : Stage =>
  (preparedFiniteForwardParameter A stageCountConstant (Fin.val k) x + Cslice) ^ Cslice
local notation "uModel" => fun k : Stage =>
  preparedFiniteForwardModelPrecision A stageCountConstant (Fin.val k) x gainLog stageLog
local notation "cap" => fun k : Stage => Real.exp (modelLog k)
variable (Good : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

theorem preparedFiniteForwardDegreeModelAttachment
    (hA : 2 ≤ A) (hSliceExponent : Cslice + 1 ≤ A) (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (hcount : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired : ℝ)
    (pGain : Stage → ℝ)
    (hAvailable : ∀ k, PreparedScheduledDegreeModelAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection k) (stride := stride) (N := N)
      (Pdetect := Pdetect) («sourceU» := sourceU k) (pModel := modelLog k)
      (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate (pGain k) Pphysical coarseTarget)
    (htail : Ctail ≤ Real.exp (modelLog 0))
    (hGoodModel : SharedWidthPreparedCenteredForecastDegreeModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection 0) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := sourceU 0) (pModel := modelLog 0)
      (pSlice := sliceLog 0) (Vtail := Vtail) (τ := τ)
      (u := uModel 0) (p := modelLog 0) (forecastCap := cap 0)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate (pGain 0) Pphysical coarseTarget extraRequired) :
    PreparedFiniteScheduleDegreeModelExtensionInterface
      B U basis hR hσ S stride N Pdetect Vtail τ hb o μ
      (fun k : Stage => (Fin.val k)) selection 0 sourceU modelLog sliceLog uModel modelLog cap Good
      Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired ∧
    0 < Real.exp (-Plate) ∧ (Real.exp (-Plate))⁻¹ = Real.exp Plate ∧
    ∀ k : Stage, Real.exp (-Plate) ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) (selection k)
      (allocatedDetectedKernelCutoff (Fin.val k) G (Fintype.card (LayerSamplerVariables G I n B))
        Pdetect (allocatedModelTestLog (sourceU k) (modelLog k))
        (allocatedModelTestLog (sourceU k) (modelLog k))
        (forecastAugmentedUnitThreshold (uModel k) (modelLog k)
          (Real.exp (sliceLog k * Fintype.card (LayerSamplerVariables G I n B)))
          (max 1 Ctail) (cap k) / 2)) Pphysical coarseTarget := by
  have hscalar (k : Stage) := preparedFiniteForward_model_scalar_bounds A stageCountConstant
    (Fin.val k) (Fintype.card (LayerSamplerVariables G I n B)) hA hx hcount
  have hslices (k : Stage) := preparedFiniteForward_controlled_slice_bounds A Cslice stageCountConstant
    (Fin.val k) (Fintype.card (LayerSamplerVariables G I n B)) hA hSliceExponent hx hcount
  have hprecision (k : Stage) :=
    preparedFiniteForward_model_precision_bounds A stageCountConstant (Fin.val k) hx hg hstage
  have htailStage (k : Stage) : Ctail ≤ Real.exp (modelLog k) := by
    apply htail.trans
    apply Real.exp_le_exp.mpr
    simp only [preparedFiniteForwardWork_eq]
    exact pow_le_pow_left₀
      (add_nonneg (preparedFiniteForwardParameter_nonneg A stageCountConstant 0 hx)
        (Nat.cast_nonneg A))
      (add_le_add
        (preparedFiniteForwardParameter_monotone A stageCountConstant hx (Nat.zero_le (Fin.val k))) (le_refl (A : ℝ))) A
  exact preparedFiniteScheduleDegreeModelAttachment_of_availability
    B U basis hR hσ S stride N Pdetect Vtail τ hb o μ
    (fun k : Stage => (Fin.val k)) selection 0 sourceU modelLog sliceLog uModel modelLog cap Good
    Pchart Qstride Pmaster Plate Pphysical coarseTarget extraRequired pGain hAvailable
    (fun k => (hprecision k).2.2.1) (fun k => (hprecision k).1)
    (fun k => (hscalar k).1) (fun k => (hslices k).2.2) htailStage
    (fun k => Real.exp_nonneg _) (fun _ => le_rfl) hGoodModel

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedUniformDegreeProductiveSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

def preparedUniformDegreeProductiveCertificateBudget
    (M nX : ℕ) (pRadius Pscale Pseed Qw Elog Vlog : ℝ) : ℝ :=
  1 + (M : ℝ) + (nX : ℝ) + pRadius + Pscale + Pseed + Qw + Elog + Vlog

variable {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
variable [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
variable (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale
  (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
  (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
  (J := fun j : Fin m => RankPreparationLayer.Coord (prep j))
  (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)

theorem preparedUniformDegreeProductiveSourceCertificate
    {pRadius Pscale Pseed Qw Elog Vlog : ℝ} (Qbad : ℕ)
    (hpRadius : 0 ≤ pRadius) (hPscale : 0 ≤ Pscale)
    (hPseed : 0 ≤ Pseed) (hQw : 0 ≤ Qw)
    (hElog : 0 ≤ Elog) (hVlog : 0 ≤ Vlog)
    (hQbad : 1 ≤ Qbad) (hQexp : (Qbad : ℝ) ≤ Real.exp Vlog)
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Pscale)
    (hS : (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw))
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
      8 * (probabilityProfileLipschitz : ℝ) *
        physicalBadProductGap (modularInitialBlockCount m (nX + m * M) * (nX + m * M))
          Elog Vlog Qbad ≤
          (layerSamplerGapWidth
            (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
            (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
            R ⟨j, i⟩ / 2) *
              ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) :
    ∀ Bcert : ℝ,
      preparedUniformDegreeProductiveCertificateBudget M nX pRadius Pscale Pseed Qw Elog Vlog ≤ Bcert →
      PreparedShortCertifiedSameScaleBadProductInterface prep U b S Bcert Elog Vlog Qbad := by
  intro Bcert hcert
  unfold preparedUniformDegreeProductiveCertificateBudget at hcert
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hnX : 0 ≤ (nX : ℝ) := Nat.cast_nonneg nX
  have hB : 1 ≤ Bcert := by linarith only [hcert, hM, hnX, hpRadius, hPscale, hPseed, hQw, hElog, hVlog]
  have hMB : (M : ℝ) ≤ Bcert := by linarith only [hcert, hnX, hpRadius, hPscale, hPseed, hQw, hElog, hVlog]
  have hnXB : (nX : ℝ) ≤ Bcert := by linarith only [hcert, hM, hpRadius, hPscale, hPseed, hQw, hElog, hVlog]
  have hRadiusB : pRadius ≤ Bcert := by linarith only [hcert, hM, hnX, hPscale, hPseed, hQw, hElog, hVlog]
  have hScaleB : Pscale ≤ Bcert := by linarith only [hcert, hM, hnX, hpRadius, hPseed, hQw, hElog, hVlog]
  have hSeedB : Pseed ≤ Bcert := by linarith only [hcert, hM, hnX, hpRadius, hPscale, hQw, hElog, hVlog]
  have hQwB : Qw ≤ Bcert := by linarith only [hcert, hM, hnX, hpRadius, hPscale, hPseed, hElog, hVlog]
  have hEB : Elog ≤ Bcert := by linarith only [hcert, hM, hnX, hpRadius, hPscale, hPseed, hQw, hVlog]
  have hVB : Vlog ≤ Bcert := by linarith only [hcert, hM, hnX, hpRadius, hPscale, hPseed, hQw, hElog]
  apply preparedShortCertifiedSameScaleBadProductInterface_of_bounds prep U b S Qbad
    hB hMB hnXB ⟨hElog, hEB⟩ ⟨hVlog, hVB⟩ hQbad hQexp hm hCoord
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hRadiusB))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hScaleB))
  · exact hS.trans (Real.exp_le_exp.mpr
      (allocatedWitnessScaleLog_le_prepared_envelope (zero_le_one.trans hB)
        ⟨hPseed, hSeedB⟩ ⟨hQw, hQwB⟩ hElog hVlog))
  · exact hprincipal

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
variable [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
variable (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale
  (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
  (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
  (J := fun j : Fin m => RankPreparationLayer.Coord (prep j))
  (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)

theorem preparedUniformDegreeProductiveSourceRawBounds
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (u p forecastCap : ℝ)
    {Pchart Qstride Pmaster Plate Pphysical coarseTarget pRadius Pscale Pseed Qw
      gainLog gain Vlog D target Pk Prho : ℝ} (Qgood : ℕ)
    (geometry : AllocatedEarlyNativeSourceGeometryGeneral
      (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
      (U := U) (basis := b) (S := S) (s := 0) (nX := nX)
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog uSource pModel)
      (Real.toNNReal (Real.exp pRadius)))
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hpRadius : 0 ≤ pRadius) (hPseed : 0 ≤ Pseed) (hQw : 0 ≤ Qw)
    (hVlog : 0 ≤ Vlog) (hg : 0 ≤ gainLog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hMaster : 0 ≤ Pmaster) (hLate : Pmaster ≤ Plate)
    (hD : D ≤ Pmaster) (hnMaster : (nX : ℝ) ≤ Pmaster)
    (hRadiusMaster : pRadius ≤ Pmaster) (hScaleLate : Pscale ≤ Plate)
    (hWitnessLate : allocatedWitnessScaleLog Pseed Qw ≤ Plate)
    (hStrideMaster : Qstride ≤ Pmaster) (hPhysicalMaster : Pphysical ≤ Pmaster)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hchart : 0 ≤ Pchart) (hnChart : (nX : ℝ) ≤ Pchart)
    (hgChart : gainLog ≤ Pchart)
    (hS : (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw))
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
      8 * (probabilityProfileLipschitz : ℝ) *
        physicalBadProductGap (modularInitialBlockCount m (nX + m * M) * (nX + m * M))
          (gainLog + 8) Vlog Qgood ≤
          (layerSamplerGapWidth
            (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
            (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
            R ⟨j, i⟩ / 2) *
              ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)))
    (hξLate : (normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (layerSamplerDegree (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))) selection
      (allocatedDetectedKernelCutoff 0 (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
        (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        Pdetect (allocatedModelTestLog uSource pModel) (allocatedModelTestLog uSource pModel) ((forecastAugmentedUnitThreshold u p (Real.exp (pSlice * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))) (max 1 (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j))) forecastCap) / 2)) Pphysical coarseTarget)⁻¹ ≤ Real.exp Plate) :
    let baseB0 := preparedUniformDegreeProductiveCertificateBudget
      M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
    let Pwidth := 4 * (Plate + 8) ^ 2
    PreparedShortForecastSourceRawBounds prep U b S selection Pdetect uSource pModel pSlice
      Vtail u p forecastCap Pchart Qstride Pmaster Plate Pphysical coarseTarget
      baseB0 Vlog gainLog gain Pwidth Qgood D ∧ Plate ≤ Pwidth := by
  intro baseB0 Pwidth
  have hPlate : 0 ≤ Plate := hMaster.trans hLate
  have hLateWidth : Plate ≤ Pwidth := by
    dsimp only [Pwidth]
    nlinarith only [sq_nonneg Plate]
  have hRi (j) : (R j)⁻¹ ≤ Real.exp pRadius := by
    have h := geometry.hK j
    simpa only [Real.coe_toNNReal (Real.exp pRadius) (Real.exp_pos pRadius).le] using h
  have hcert := preparedUniformDegreeProductiveSourceCertificate prep U b S Qgood
    hpRadius geometry.hP hPseed hQw (by linarith only [hg]) hVlog hQgood hQexp hm hCoord
    hRi geometry.hσi hS hprincipal
  refine ⟨{
    hcert := hcert
    hnX := hnX
    hσ1 := fun j => (geometry.hσsmall j).trans geometry.htone
    hsmall := fun C hC hCB => (geometry.hbudgets C hC hCB).1
    hMaster := hMaster
    hLate := hLate
    hd := geometry.hdimensions
    hD := hD
    hnMaster := hnMaster
    hRi := fun j => (hRi j).trans (Real.exp_le_exp.mpr hRadiusMaster)
    hσi := fun j => (geometry.hσi j).trans (Real.exp_le_exp.mpr hScaleLate)
    hS := hS.trans (Real.exp_le_exp.mpr hWitnessLate)
    hprojection := le_rfl
    hVlog := hVlog
    hQexp := hQexp
    hg := hg
    hgain := hgain
    hstrideWidth := hStrideMaster.trans (hLate.trans hLateWidth)
    hτWidth := hPhysicalMaster.trans (hLate.trans hLateWidth)
    hξWidth := hξLate.trans (Real.exp_le_exp.mpr hLateWidth)
    hbase := ?_
    hchart := hchart
    hwidth := hPlate.trans hLateWidth
    hnChart := hnChart
    hgChart := hgChart }, hLateWidth⟩
  dsimp only [baseB0, preparedUniformDegreeProductiveCertificateBudget]
  have hPscale := geometry.hP
  positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def PreparedUniformDegreeProductiveSourceConclusion
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ) (pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    {Q : Fin m → Type} [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius Pscale
      Pseed Qw gainLog gain Vlog : ℝ) (Qgood : ℕ) : Prop :=
    let baseB0 := preparedUniformDegreeProductiveCertificateBudget
      M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
    let Pwidth := 4 * (Plate + 8) ^ 2
    let Bcert := preparedForecastGoodCertificateBudget baseB0 Pchart Pwidth gainLog Vlog
    let Pgood := preparedForecastGoodAnalyticBudget
      (preparedCenteredShortForecastSpatialExponent m) baseB0 Pchart Pwidth gainLog Vlog
    SharedWidthPreparedCenteredShortForecastProductiveGoodModelInterface
      (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) (Q := Q) (R := R) (σ := σ) prep U b hR hσ S (enlargedPreparedCommonCanonicalSelection m (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m)) stride N Pdetect
      (u + 2 * p + 1) pModel pSlice Vtail τ u p forecastCap hb o bW μ
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      Bcert gainLog gain Pgood Qgood (preparedSpatialKernelBlocks m M nX) Pwidth

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem preparedUniformDegreeProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ) (pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    {Q : Fin m → Type} [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [μ.IsAddLeftInvariant]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m 0 nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      (sampledSupportedSlicedDetectionConstant 0 Pdetect)
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius (u + 2 * p + 1) pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt (m := m) («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S 0
      (sampledSupportedSlicedDetectionConstant 0 Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride (allocatedModelTestLog (u + 2 * p + 1) pModel) pRadius
      (2 * (u + 2 * p + 1) + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p)
    (hCtail : (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p)
    {Pseed Qw Vlog gainLog gain : ℝ} (Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hpRadius : 0 ≤ pRadius) (hPseed : 0 ≤ Pseed) (hQw : 0 ≤ Qw)
    (hVlog : 0 ≤ Vlog) (hg : 0 ≤ gainLog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hWitnessLate : allocatedWitnessScaleLog Pseed Qw ≤ Plate)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hchart : 0 ≤ Pchart) (hnChart : (nX : ℝ) ≤ Pchart)
    (hgChart : gainLog ≤ Pchart) (hGainMaster : gainLog + (nX : ℝ) + 8 ≤ Pmaster)
    (hτeq : τ = Real.exp (-(gainLog + (nX : ℝ) + 8)))
    (hS : (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw))
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
      8 * (probabilityProfileLipschitz : ℝ) *
        physicalBadProductGap (modularInitialBlockCount m (nX + m * M) * (nX + m * M))
          (gainLog + 8) Vlog Qgood ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
              ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) :
    PreparedUniformDegreeProductiveSourceConclusion
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (stride := stride) (N := N) (Pdetect := Pdetect) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius Pscale
      Pseed Qw gainLog gain Vlog Qgood := by
  classical
  unfold PreparedUniformDegreeProductiveSourceConclusion
  intro baseB0 Pwidth Bcert Pgood
  obtain ⟨geometry⟩ := geometryAt.1
  have hσone (j) : σ j ≤ 1 := (geometry.hσsmall j).trans geometry.htone
  have hSLate := hS.trans (Real.exp_le_exp.mpr hWitnessLate)
  obtain ⟨hModel, hξLate⟩ := preparedUniformDegreeGeometryModel
    («B» := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
    («selection» := (enlargedPreparedCommonCanonicalSelection m (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))) (stride := stride) (N := N) (Pdetect := Pdetect) (pModel := pModel)
    (pSlice := pSlice) (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := μrows)
    Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius
    scalar geometryAt hRone hRinv hσone hSLate
    (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep (modularInitialBlockCount m (nX + m * M)) 0
      (Nat.zero_le m) ⟨j, Sum.inr i⟩)
    (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep (modularInitialBlockCount m (nX + m * M)) 0
      (Nat.zero_le m) ⟨j, Sum.inr i⟩)
    (enlargedPreparedCommonKernel_analytic_capacity m (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
    hu hp hSliceLog hCtail hForecastCap hForecastCapP
  obtain ⟨hRaw, hLateWidth⟩ := preparedUniformDegreeProductiveSourceRawBounds
    prep U b S (enlargedPreparedCommonCanonicalSelection m (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m)) Pdetect (u + 2 * p + 1) pModel pSlice Vtail u p forecastCap Qgood geometry
    hm hnX hCoord hpRadius hPseed hQw hVlog hg hQgood hQexp
    scalar.master_nonneg scalar.late scalar.dimension_master scalar.ambient_master
    scalar.radius_master scalar.scale_late hWitnessLate scalar.stride_master.2
    scalar.physical_master.2 hgain hchart hnChart hgChart hS hprincipal hξLate
  exact sharedWidthPreparedShortForecastProductiveModelAttachment
    (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    («selection» := (enlargedPreparedCommonCanonicalSelection m (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))) (stride := stride) (N := N) (Pdetect := Pdetect)
    («uSource» := (u + 2 * p + 1)) (pModel := pModel) (pSlice := pSlice) (Vtail := Vtail)
    (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (bW := bW) (μ := μ) (ν := ν)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    baseB0 Vlog gainLog gain Pwidth Qgood (preparedSpatialKernelBlocks m M nX)
    (D := D) hRaw hLateWidth scalar.chart_master scalar.stride_master.2
    hGainMaster hτeq hξLate hModel

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalCandidateActualShearForecastScore
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {A} {L M : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}

namespace Conclusion

variable (out : P.Conclusion outputCost outputMass outputScore)

local instance : Nonempty A.Site := A.site_nonempty

theorem exists_retained_degreeZero_forecast_score
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {Forecast : Type} {Pnative forecastMassLog capLog Edata : ℝ}
    (data : Forecast → ActualForecastData N poly Pnative forecastMassLog capLog Edata)
    (select : A.Path → Forecast)
    (hreal : ∀ z : out.retained, ∀ x,
      (((data (select z.val)).target x).re : ℂ) = (data (select z.val)).target x)
    (v : integerBox N → ℝ) (model : CenteredForecastModel (integerBox N))
    {budget Q scoreLog massLogTransfer Ecompare u : ℝ}
    (hmodels : ∀ i, model.models i ∈ twistedNativeSampleFunctions (1 : X → ℕ) 0 budget
      (fun x : integerBox N => x.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) (Real.exp budget) (Real.exp budget)
        ⟨Real.exp budget, Real.exp_nonneg _⟩) (x : integerBox N) => W.eval N poly x.val))
    (hmodel : (fun x => (v x : ℂ)) =
      (∑ i, model.coefficient i • model.models i) + model.residual)
    (hcoeff : (∑ i, |model.coefficient i|) ≤ Real.exp Q)
    (hT : 0 ≤ massLogTransfer)
    (hscoreLower : Real.exp (-scoreLog) ≤ outputScore)
    (hmassLower : Real.exp (-massLogTransfer) ≤ outputMass)
    (hu : scoreLog + massLogTransfer + 6 ≤ u)
    (hE : Q + (massLogTransfer + scoreLog) + 8 ≤ Ecompare)
    (hcompare : ∀ z : out.retained,
      ∀ W : NormalizedPolynomialTwist X (Σ j, J j) (Real.exp budget) (Real.exp budget)
        ⟨Real.exp budget, Real.exp_nonneg _⟩,
      ‖(out.siteLaw z).complexMean (fun a => W.eval N poly
          (A.physicalBox hξone hmargin z.val a).val) -
        (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).complexMean
          (fun x => W.eval N poly x.val * (data (select z.val)).target x)‖ ≤
        Real.exp (-Ecompare))
    (hforecast : ∀ g,
      ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).correlation
        model.residual (data g).target‖ ≤ Real.exp (-u))
    (hlocal : A.law.mean (fun z => if hz : z ∈ out.retained then
      ‖(out.siteLaw ⟨z, hz⟩).complexMean
        (fun t => model.residual (A.physicalBox hξone hmargin z t))‖ else 0) ≤ Real.exp (-u))
    (hscore : ∀ z : out.retained, outputScore ≤ (out.siteLaw z).mean
      (fun t => v (A.physicalBox hξone hmargin z.val t))) :
    ∃ z : out.retained, outputScore / 2 ≤
      𝔼 x : integerBox N, ((data (select z.val)).target x).re * v x := by
  classical
  have hcoeff' : (∑ i, ‖(model.coefficient i : ℂ)‖) ≤ Real.exp Q := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hcoeff
  have hmodel' : (fun x => (v x : ℂ)) =
      (∑ i, (model.coefficient i : ℂ) • model.models i) + model.residual := hmodel
  obtain ⟨z, hz, htransfer⟩ := exists_finiteLaw_degreeZero_forecast_transfer
    N A.integerBox_nonempty poly budget A.law out.retained out.allSiteLaw
    (A.physicalBox hξone hmargin) (fun g => (data g).target) select
    (fun z hz => hreal ⟨z, hz⟩) v model.models (fun i => (model.coefficient i : ℂ))
    model.residual hmodels hmodel' hT hscoreLower hmassLower hu hE hcoeff' out.mass
    (fun z hz W => by simpa only [out.allSiteLaw_of_mem z hz] using hcompare ⟨z, hz⟩ W)
    hforecast
    (by simpa only [out.allSiteLaw_restricted_residual_eq] using hlocal)
    (fun z hz => by simpa only [out.allSiteLaw_of_mem z hz] using hscore ⟨z, hz⟩)
  exact ⟨⟨z, hz⟩, htransfer⟩

end Conclusion
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem.Conclusion

variable {A} {Y M : Type} [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    (patch : PolynomialPatch Y s d) [Fintype (PolynomialShearIndex patch.weight)]
    {Fmark : NilpotentLieFiltration M t}
    {φ : PolynomialShearLieAlgebra patch.weight ℚ →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    {cost massThreshold scoreThreshold outputCost outputMass outputScore : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le) Fmark φ marked
      (fun _ z => (patch.shearObservable z : ℂ)) (fun x => ((f x - lam : ℝ) : ℂ))
      cost massThreshold scoreThreshold}
    (out : P.Conclusion outputCost outputMass outputScore)

local instance : Nonempty A.Site := A.site_nonempty

theorem exists_shear_buffered_forecast_score
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget Pnative forecastMassLog capLog Edata precision C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hNative : 0 ≤ Pnative)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hPrecision : u + 2 * p + max (max localBudget (3 * Pnative + 3))
      (2 * u + 4 * p + max 0 forecastMassLog + 20) + 32 ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp capLog)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcost : outputCost ≤ pSlice) (htest : 2 ≤ pTest)
    (hshort : ∀ z : out.retained, ∀ i : {i // ¬(P.chart ⟨z.val, out.subset z.property⟩).keep i},
      (A.sides i.val : ℝ) ≤ Real.exp pSlice)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly Pnative forecastMassLog capLog Edata)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    {tagCount : ℕ} (e : Fin tagCount ≃ Σ j, J j)
    (select : A.Path → Forecast)
    (hreal : ∀ z : out.retained, ∀ x,
      (((data (select z.val)).target x).re : ℂ) = (data (select z.val)).target x)
    {scoreLog massLogTransfer Ecompare : ℝ}
    (hTransferMass : 0 ≤ massLogTransfer)
    (hscoreLower : Real.exp (-scoreLog) ≤ outputScore)
    (hmassLower : Real.exp (-massLogTransfer) ≤ outputMass)
    (hU : scoreLog + massLogTransfer + 6 ≤ u)
    (hEcompare : max (max localBudget (3 * Pnative + 3))
        (2 * u + 4 * p + max 0 forecastMassLog + 20) + 2 +
      massLogTransfer + scoreLog + 8 ≤ Ecompare)
    (hcompare : ∀ z : out.retained,
      ∀ W : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (max localBudget (3 * Pnative + 3)))
        (Real.exp (max localBudget (3 * Pnative + 3)))
        ⟨Real.exp (max localBudget (3 * Pnative + 3)), Real.exp_nonneg _⟩,
      ‖(out.siteLaw z).complexMean
          (fun site => W.eval N poly (A.physical z.val site)) -
        (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).complexMean
          (fun x => W.eval N poly x.val * (data (select z.val)).target x)‖ ≤
        Real.exp (-Ecompare)) :
    let χ := majorPhasePlateauKernel tagCount
    let coords := fullTaggedBufferedCoordinates e poly (fun j => (P.centerLift j).val)
    let returned := patch.ofTaggedWeightedShearOrbit e out.ambient
    let score : integerBox N → ℝ := fun v =>
      bufferedScalarScore χ (fun x : integerBox N => coords x.val)
        (fun x lifts => returned.value
          (Sum.elim (fun i => (x.val i : ℝ)) (fun i => (lifts i : ℝ))))
        (fun x : integerBox N => f x.val) lam v
    ∃ z : out.retained, outputScore / 2 ≤
      𝔼 x : integerBox N, ((data (select z.val)).target x).re * score x := by
  classical
  intro χ coords returned score
  obtain ⟨model, hmodels, hmodel, hcoeff, hlocal, hforecast, _hterms, hscore⟩ :=
    out.exists_fixedCenter_shear_buffered_model patch f lam hξone hmargin
      hu hp hbudget hNative hSliceLog hC hCp hCap hAccuracy hPrecision hdirect hexcess
      hSlice hcost htest hshort data hf hlam hσ1 H hH hchart hsmall hpoly e
  have hE :
      (max (max localBudget (3 * Pnative + 3))
        (2 * u + 4 * p + max 0 forecastMassLog + 20) + 2) +
        (massLogTransfer + scoreLog) + 8 ≤ Ecompare := by
    simpa only [add_assoc] using hEcompare
  exact out.exists_retained_degreeZero_forecast_score hξone hmargin data select hreal
    score model hmodels hmodel hcoeff hTransferMass hscoreLower hmassLower hU hE
    hcompare hforecast hlocal hscore

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal TensorProduct Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}
variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (q : ActualFixedSpatialSlicedForecastNumerics s)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

def actualForecastDataModelRequired (budget Pnative massLog u p : ℝ) : ℝ :=
  u + 2 * p + max (max budget (3 * Pnative + 3))
    (2 * u + 4 * p + max 0 massLog + 20) + 32

def PreparedActualSlicedForecastModelPacket (u p cap : ℝ) : Prop :=
    let Path := ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s q
    ∃ data : Option Path → ActualForecastData physicalN originalpoly q.Pnative q.massLog q.capLog q.E,
      (∀ path, (data (some path)).target =
        path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data (some path)).centerConstant = fun j => (path.slice.path.center j).val) ∧
      (data none).target = (fun _ => 0) ∧
      (data none).centerConstant = (fun _ _ => 0) ∧
      (∀ f, (∑ i, ‖(data f).coefficient i‖) ≤ Real.exp (max 0 q.massLog)) ∧
      (∀ f v, ‖(data f).target v - ∑ i, (data f).coefficient i *
        ((data f).twists i).eval physicalN
          (fun j => subtractConstant ((data f).centerConstant j) (originalpoly j)) v.val‖ ≤
        Real.exp (-(2 * u + 4 * p + 12))) ∧
      (∀ f v, ‖(data f).target v‖ ≤ cap) ∧
      (∀ f (poly' : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hm' : ∀ j d, coefficients (poly' j) d ∈ U j) (v : X → ℤ),
        ‖(match f with
            | none => 0
            | some path => path.slice.targetAt selected s.hBactive o bW hb poly' hm' s.κ v) -
          ∑ t, (data f).coefficient t * ((data f).twists t).eval physicalN
            (fun j => subtractConstant ((data f).centerConstant j) (poly' j)) v‖ ≤
          Real.exp (-q.E)) ∧
      ∀ (qLate : ActualFixedSpatialSlicedForecastNumerics s),
        q.δ = qLate.δ → q.Hchild = qLate.Hchild → q.v = qLate.v → q.Ptail = qLate.Ptail →
        ∀ path : Path,
        ∃ lateData : ActualForecastData physicalN originalpoly
            qLate.Pnative qLate.massLog qLate.capLog qLate.E,
          lateData.target = (data (some path)).target ∧
          lateData.centerConstant = (data (some path)).centerConstant ∧
          ∀ (poly' : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
            (hm' : ∀ j d, coefficients (poly' j) d ∈ U j) (v : X → ℤ),
            ‖path.slice.targetAt selected s.hBactive o bW hb poly' hm' s.κ v -
              ∑ t, lateData.coefficient t * (lateData.twists t).eval physicalN
                (fun j => subtractConstant (lateData.centerConstant j) (poly' j)) v‖ ≤
              Real.exp (-qLate.E)

theorem exists_preparedActualSlicedForecastModelPacket
    (u p cap : ℝ)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ q.E)
    (hCap : Real.exp q.capLog ≤ cap) :
    PreparedActualSlicedForecastModelPacket
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
      s q o bW hb originalpoly hmem u p cap := by
  unfold PreparedActualSlicedForecastModelPacket
  intro Path
  obtain ⟨data, hdata, hnone, hnoneCenter, hcap, hmass, happrox, hUniversal⟩ :=
    exists_actualFixedSpatialSlicedForecastUniversalFamily_option_of_numerics
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
      s q o bW hb originalpoly hmem
  refine ⟨data, hdata, hnone, hnoneCenter,
    (fun f => (hmass f).trans (Real.exp_le_exp.mpr (le_max_right _ _))),
    (fun f v => (happrox f v).trans (Real.exp_le_exp.mpr (neg_le_neg hAccuracy))),
    (fun f v => (hcap f v).trans hCap), hUniversal, ?_⟩
  intro qLate hδ hH hv hPtail path
  obtain ⟨lateData, hLateTarget, hLateCenter, hLateUniversal⟩ :=
    exists_actualSlicedForecast_late_data s q qLate o bW hb originalpoly hmem path
      hδ hH hv hPtail
  exact ⟨lateData, hLateTarget.trans (hdata path).1.symm,
    hLateCenter.trans (hdata path).2.symm, hLateUniversal⟩

theorem exists_preparedActualSlicedForecastModelPacket_from_setup
    (δ : ℝ) (Hchild : ℕ) (kernelV Ptail pSite w vchild localCap : ℝ)
    (hδ : 0 < δ) (hk : 0 ≤ kernelV) (hPtail : 1 ≤ Ptail)
    (hprimitive : s.Pcap ≤ Ptail) (hpSite : 0 ≤ pSite) (hw : 0 ≤ w)
    (hvc : 0 ≤ vchild) (hPp : Ptail ≤ Real.exp pSite)
    (hδw : δ⁻¹ ≤ Real.exp w) (hchild : (Hchild : ℝ) ≤ Real.exp vchild) :
    let capLog := actualSlicedForecastModelCapLog m Dmod (Fintype.card X)
      s.P s.Pscale s.Pbad s.Ppres s.Pκ kernelV pSite w vchild
    let pForecast := max 0 (max localCap capLog)
    0 ≤ pForecast ∧ localCap ≤ pForecast ∧
    ∀ (u : ℝ), 0 ≤ u →
    ∃ qEarly : ActualFixedSpatialSlicedForecastNumerics s,
      qEarly.δ = δ ∧ qEarly.Hchild = Hchild ∧ qEarly.v = kernelV ∧ qEarly.Ptail = Ptail ∧
      qEarly.E = 2 * u + 4 * pForecast + 12 ∧ qEarly.capLog = capLog ∧
      qEarly.capLog ≤ pForecast ∧ 0 ≤ qEarly.massLog ∧ 0 ≤ qEarly.capLog ∧
      PreparedActualSlicedForecastModelPacket
        (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
        (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
        s qEarly o bW hb originalpoly hmem u pForecast (Real.exp pForecast) := by
  intro capLog pForecast
  obtain ⟨hpForecast, hlocal, hprecision⟩ :=
    actualSlicedForecastModelPrecision s δ Hchild kernelV Ptail pSite w vchild localCap
      hδ hk hPtail hprimitive hpSite hw hvc hPp hδw hchild hR
  refine ⟨hpForecast, hlocal, ?_⟩
  intro u hu
  obtain ⟨_hE, _hSource, qEarly, hqδ, hqH, hqv, hqP, hqE, hqcap, hqcapP,
      hqmass, hqcap0, hqcapExp, _hqT⟩ := hprecision hu
  refine ⟨qEarly, hqδ, hqH, hqv, hqP, hqE, hqcap, hqcapP, hqmass, hqcap0, ?_⟩
  exact exists_preparedActualSlicedForecastModelPacket
    (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
    (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
    s qEarly o bW hb originalpoly hmem u pForecast (Real.exp pForecast) hqE.ge hqcapExp

theorem exists_preparedActualSlicedForecastModelPacket_from_setup_with_cap_bound
    (δ : ℝ) (Hchild : ℕ) (kernelV Ptail pSite w vchild : ℝ)
    (hδ : 0 < δ) (hk : 0 ≤ kernelV) (hPtail : 1 ≤ Ptail)
    (hprimitive : s.Pcap ≤ Ptail) (hpSite : 0 ≤ pSite) (hw : 0 ≤ w)
    (hvc : 0 ≤ vchild) (hPp : Ptail ≤ Real.exp pSite)
    (hδw : δ⁻¹ ≤ Real.exp w) (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (u p : ℝ) (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hCapLog : actualSlicedForecastModelCapLog m Dmod (Fintype.card X)
      s.P s.Pscale s.Pbad s.Ppres s.Pκ kernelV pSite w vchild ≤ p) :
    ∃ qEarly : ActualFixedSpatialSlicedForecastNumerics s,
      qEarly.δ = δ ∧ qEarly.Hchild = Hchild ∧ qEarly.v = kernelV ∧ qEarly.Ptail = Ptail ∧
      qEarly.E = 2 * u + 4 * p + 12 ∧
      qEarly.capLog = actualSlicedForecastModelCapLog m Dmod (Fintype.card X)
        s.P s.Pscale s.Pbad s.Ppres s.Pκ kernelV pSite w vchild ∧
      qEarly.capLog ≤ p ∧ 0 ≤ qEarly.massLog ∧ 0 ≤ qEarly.capLog ∧
      PreparedActualSlicedForecastModelPacket
        (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
        (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
        s qEarly o bW hb originalpoly hmem u p (Real.exp p) := by
  have hconstructed := exists_preparedActualSlicedForecastModelPacket_from_setup
    (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
    (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
    s o bW hb originalpoly hmem δ Hchild kernelV Ptail pSite w vchild p
    hδ hk hPtail hprimitive hpSite hw hvc hPp hδw hchild
  simpa only [max_eq_left hCapLog, max_eq_right hp] using hconstructed.2.2 u hu

section AtLaw

variable [DecidableEq G]
variable {nX : ℕ} (N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
variable {Path : Type} [Fintype Path] [MeasurableSpace Path] [MeasurableSingletonClass Path]
variable (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
variable (hbox : (integerBox N).Nonempty)
variable (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U → FiniteProbabilityWeights Path)
variable (hweight : ∀ z, Measurable (fun center => (law center).weight z))
local notation "Sites" => integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S))

theorem preparedFiniteScheduleModelsAtLaw_actualData
    (physical : Path → integerBox (Sum.elim (fun _ : G => S.value)
      (allocatedPrincipalSides B U b S)) → integerBox N)
    (u p cap sliceLog testLog budget E : ℝ)
    (hModel : PreparedFiniteScheduleModelsAtLaw B U b S N Pdetect μ poly hbox law hweight
      physical u p cap sliceLog testLog budget E)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)]
    [∀ z j, LieAlgebra ℚ (Ldetect z j)] {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
    (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) 0 (dims z j))
    (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset Sites)
    (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (stepdetect : ∀ z, Tests z → ℕ)
    (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < stepdetect z j)
    (hSlices : ∀ z j, (slices z j).image Subtype.val =
      commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j))
    (hDense : ∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) sliceLog
      ((slices z j).image Subtype.val))
    (hnum : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) testLog)
    (hcomplex : ∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) testLog))
    (hcap : ∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1)
    {Forecast : Type} [Nonempty Forecast] {Pnative massLog capLog Edata : ℝ}
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (hNative : 0 ≤ Pnative)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hCap : Real.exp capLog ≤ cap)
    (hPrecision : actualForecastDataModelRequired budget Pnative massLog u p ≤ E)
    {Branch : Type} [Fintype Branch]
    (input : Branch → integerBox N → ℂ)
    (hinput : ∀ branch v, ‖input branch v‖ ≤ Real.exp p) :
    let tests : ∀ z, Tests z → Sites → ℂ := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) t.val))
    let commonBudget := max budget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : Fin nX → ℕ) 0 commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm : (integerBox N → ℂ) → ℝ := sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests
    let selectedLocal : (integerBox N → ℂ) →
      (CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) → Prop :=
      fun (err : integerBox N → ℂ)
      (errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) =>
      ∀ center z, ∃ j, errLocal (center, z) =
        𝔼 t ∈ slices z j, err (physical z t) * tests z j t
    ∃ models : Branch → CenteredForecastModel (integerBox N),
      ∀ branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        native (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) (fun f => (data f).target)
        localSeminorm selectedLocal (input branch) (Real.exp (Qmodel + 2))
        (Real.exp (-u)) (Real.exp (2 * Qmodel + 2 * u + 4 * p + 34)) (models branch) :=
  hModel Ddetect Vdetect slices cdetect stepdetect Hdetect
    hstep hSlices hDense hnum hcomplex hcap (fun f => (data f).target)
    hNative (le_max_left _ _) hPrecision
    (fun f => (data f).Term) (fun f => (data f).coefficient)
    (fun f => (data f).centerConstant) (fun f => (data f).twists)
    (fun f => (data f).mass.trans (Real.exp_le_exp.mpr (le_max_right _ _)))
    (fun f v => ((data f).approximation v).trans
      (Real.exp_le_exp.mpr (neg_le_neg hAccuracy)))
    (fun f v => ((data f).cap v).trans hCap) input hinput

end AtLaw
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem actualForecastDataModelRequired_sum_bound
    {budget Pnative massLog u p : ℝ}
    (hbudget : 0 ≤ budget) (hNative : 0 ≤ Pnative) (hMass : 0 ≤ massLog)
    (hu : 0 ≤ u) (hp : 0 ≤ p) :
    actualForecastDataModelRequired budget Pnative massLog u p ∈
      Set.Icc 0 (budget + 3 * Pnative + massLog + 3 * u + 6 * p + 55) := by
  have hcommon : max budget (3 * Pnative + 3) ≤ budget + 3 * Pnative + 3 :=
    max_le (by linarith only [hNative]) (by linarith only [hbudget])
  have hmax : max (max budget (3 * Pnative + 3))
      (2 * u + 4 * p + massLog + 20) ≤
      budget + 3 * Pnative + 3 + 2 * u + 4 * p + massLog + 20 :=
    max_le (by linarith only [hcommon, hu, hp, hMass])
      (by linarith only [hbudget, hNative])
  have hmax0 : 0 ≤ max (max budget (3 * Pnative + 3))
      (2 * u + 4 * p + massLog + 20) :=
    (by linarith only [hu, hp, hMass] : (0 : ℝ) ≤ 2 * u + 4 * p + massLog + 20).trans
      (le_max_right _ _)
  simp only [actualForecastDataModelRequired, max_eq_right hMass, Set.mem_Icc]
  exact ⟨by linarith only [hu, hp, hmax0], by linarith only [hmax]⟩

theorem actualForecastDataModelRequired_common_precision
    {Stage : Type*} (budget Pnative massLog u p : Stage → ℝ)
    {Bglobal allowance : ℝ}
    (hbudget : ∀ k, budget k ≤ Bglobal)
    (hrequired : ∀ k, actualForecastDataModelRequired
      (budget k) (Pnative k) (massLog k) (u k) (p k) ≤ budget k + allowance) :
    ∀ k, actualForecastDataModelRequired
      (budget k) (Pnative k) (massLog k) (u k) (p k) ≤ Bglobal + allowance := by
  intro k
  exact (hrequired k).trans (add_le_add (hbudget k) le_rfl)

theorem exists_actualForecastDataModelRequired_common_polynomial_budget
    (Cbudget Cpacket : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x Bglobal : ℝ}, 0 ≤ x →
      Bglobal ≤ (x + Cbudget) ^ Cbudget →
      Bglobal + (x + Cpacket) ^ Cpacket ≤ (x + C) ^ C := by
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C Cbudget) ^ Cbudget +
    (Polynomial.X + Polynomial.C Cpacket) ^ Cpacket
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro x Bglobal hx hBglobal
  have hpoly : (x + Cbudget) ^ Cbudget + (x + Cpacket) ^ Cpacket ≤ (x + C) ^ C := by
    simpa [Q, Polynomial.eval₂_pow] using hbound x hx
  exact (add_le_add hBglobal le_rfl).trans hpoly

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical NNReal Matrix TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
variable {I J Eout : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
  [∀ j, Fintype (Eout j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {N : X → ℕ} {τ ξ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable (qnum qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
variable {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
variable {hmem : ∀ j d, coefficients (poly j) d ∈ U j}
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable {stride : X → ℕ}
variable {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hmem
  τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem.Conclusion
local instance : Nonempty A.Site := A.site_nonempty
variable {Y M : Type} [LieRing M] [LieAlgebra ℚ M] {degree d t : ℕ}
variable (patch : PolynomialPatch Y degree d) [Fintype (PolynomialShearIndex patch.weight)]
variable {Fmark : NilpotentLieFiltration M t}
variable {φ : PolynomialShearLieAlgebra patch.weight ℚ →ₗ⁅ℚ⁆ M}
variable {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
variable (f : (X → ℤ) → ℝ) (lam : ℝ)
variable {chartCost massThreshold scoreThreshold outputMass outputScore : ℝ}
variable {P : AllocatedExternalCandidateProblem (E := Eout) A
  (polynomialShearNilmanifold patch.weight degree patch.weight_le) Fmark φ marked
  (fun _ z => (patch.shearObservable z : ℂ)) (fun x => ((f x - lam : ℝ) : ℂ))
  chartCost massThreshold scoreThreshold}
variable (out : P.Conclusion cost outputMass outputScore)
variable {δbase PpresBase : ℝ}
variable (path : ∀ _z : out.retained, ActualFixedSpatialForecastPath (Eout := Eout)
  B U b S hR hσ Dmod spatial kernel block spatialEquiv
  (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ) N τ δbase s.P s.Pbad PpresBase)
variable (hkeep : ∀ z : out.retained, ∀ k,
  (P.chart ⟨z.val, out.subset z.property⟩).keep k ↔ qnum.Hchild ≤ A.sides k)
variable (hkernel : Nonempty G) (hcutoff : qnum.Hchild ≤ S.value)
variable (hlate : 2 ≤ Real.exp (-cost) * (S.value : ℝ))
variable (hdensity : qnum.δ ≤ Real.exp (-cost)) (hlog : cost + 1 ≤ qnum.v)
variable (hprescribed : cost + 1 ≤ s.Ppres) (hstride : 2 * Real.exp cost ≤ qnum.Ptail)

local notation "input" z => out.denseSliceInput s qnum z (hkeep z) (ActualFixedSpatialForecastPath.commonTuple (path z))
  hkernel hcutoff hlate hdensity le_rfl hlog hprescribed hstride
local notation "member" z => ActualFixedSpatialForecastPath.toDenseSliceMember (path z) (input z)

include ν in

theorem exists_actual_shear_buffered_forecast_score
    (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
    (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget precision C Ecompare Ptest Rrank Crecovered : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : qnum.capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ qnum.E)
    (hPrecision : actualForecastDataModelRequired localBudget qnum.Pnative qnum.massLog u p ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp qnum.capLog)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcostSlice : cost ≤ pSlice) (hchartCost : chartCost ≤ pSlice)
    (htest : 2 ≤ pTest)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hσ1 : ∀ j, σ j ≤ 1)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    {tagCount : ℕ} (e : Fin tagCount ≃ Σ j, J j)
    {scoreLog massLogTransfer : ℝ}
    (hTransferMass : 0 ≤ massLogTransfer)
    (hscoreLower : Real.exp (-scoreLog) ≤ outputScore)
    (hmassLower : Real.exp (-massLogTransfer) ≤ outputMass)
    (hU : scoreLog + massLogTransfer + 6 ≤ u)
    (hEcompare : max (max localBudget (3 * qnum.Pnative + 3))
        (2 * u + 4 * p + max 0 qnum.massLog + 20) + 2 +
      massLogTransfer + scoreLog + 8 ≤ Ecompare)
    (hcommonTest : max localBudget (3 * qnum.Pnative + 3) ≤ Ptest)
    (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
      s.D (s.D + s.slicedComparisonSourceLog Ptest + 4) (cost + 1)
      (2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14) m))
    (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value
      (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1)
        ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
    (hEprec : 0 ≤ qLate.massLog + Ecompare + 8)
    (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (N i : ℝ))
    (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (sampleFn : out.retained → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (readFn : out.retained → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I Eout n B → ℤ)
    (hglobal : ∀ z : out.retained, AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
      poly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block Crecovered
      center (path z).center (path z).base (sampleFn z) (readFn z))
    (hcost : 0 ≤ cost) (hE : 0 ≤ Ecompare) (hτ1 : τ ≤ 1)
    (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) (2 * Ptest) Ecompare ≤ S.value)
    (hξsmall : ξ ≤ Real.exp (-(2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14)))
    (hEdata : Ecompare + 8 ≤ qLate.E)
    (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
      (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ) ≤ (N i : ℝ))
    (hprimes : ∀ z, (path z).primes = boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊)
    (hexponent : ∀ z, (path z).exponent = fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)
    (hbase : ∀ z, (path z).base = z.val.1.val)
    (hnoise : ∀ z, (path z).noise = z.val.2.val)
    (hsample : ∀ z, (path z).sample = sampleFn z z.val.2.val)
    (hread : ∀ z, (path z).read = allocatedReplaceReadNoise B z.val.2.val
      (allocatedJointFrameRead z.val.1.val (readFn z z.val.2.val))) :
    let χ := majorPhasePlateauKernel tagCount
    let coords := fullTaggedBufferedCoordinates e poly (fun j => (P.centerLift j).val)
    let returned := patch.ofTaggedWeightedShearOrbit e out.ambient
    ∃ z : out.retained, outputScore / 2 ≤
      𝔼 x : integerBox N,
        ((member z).slice.target (allocatedShortIntegerSelection U b S.value) s.hBactive
          o bW hb poly hmem s.κ x).re *
        bufferedScalarScore χ coords
          (fun u lifts => returned.value
            (Sum.elim (fun i => (u i : ℝ)) (fun i => (lifts i : ℝ)))) f lam x.val := by
  classical
  intro χ coords returned
  let Path := ActualFixedSpatialSlicedAdmissiblePath
    (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
    (spatialEquiv := spatialEquiv)
    (Wsp := allocatedPhysicalRootBudget B U b S (fun _ => 0)) (Lsp := (S.value : ℝ))
    (physicalN := N) s qnum
  obtain ⟨data, hdata, _hnone, _hnoneCenter, _hcap, _hmass, _happrox⟩ :=
    exists_actualFixedSpatialSlicedForecastFamily_option_of_numerics
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv)
      (Wsp := allocatedPhysicalRootBudget B U b S (fun _ => 0)) (Lsp := (S.value : ℝ))
      (physicalN := N) s qnum o bW hb poly hmem
  let select : A.Path → Option Path := fun z =>
    if hz : z ∈ out.retained then some (member ⟨z,hz⟩) else none
  have hselect (z : out.retained) : select z.val = some (member z) := by
    simp only [select, dite_eq_left z.property]
  have hreal (z : out.retained) (x : integerBox N) :
      (((data (select z.val)).target x).re : ℂ) = (data (select z.val)).target x := by
    rw [hselect, (hdata (member z)).1]
    exact (member z).slice.target_real (allocatedShortIntegerSelection U b S.value)
      s.hBactive o bW hb s.κ poly hmem x
  have hPtest : 0 ≤ Ptest :=
    (hbudget.trans (le_max_left _ _)).trans hcommonTest
  have hsmall (j : Fin m) :
      s.inverse j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8 := by
    have hnonneg : 0 ≤ s.inverse j * (((Fintype.card (I j) : ℝ) + 1) * R j) :=
      mul_nonneg (s.hinverse j) (mul_nonneg (by positivity) (hR j).le)
    have hb := s.hbudget j
    have hr := s.hr3
    nlinarith only [hb, hr, hnonneg]
  have hshort (z : out.retained)
      (i : {i // ¬(P.chart ⟨z.val, out.subset z.property⟩).keep i}) :
      (A.sides i.val : ℝ) ≤ Real.exp pSlice :=
    (P.frozen_side ⟨z.val,out.subset z.property⟩ i).trans (Real.exp_le_exp.mpr hchartCost)
  have hcompare (z : out.retained)
      (W : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (max localBudget (3 * qnum.Pnative + 3)))
        (Real.exp (max localBudget (3 * qnum.Pnative + 3)))
        ⟨Real.exp (max localBudget (3 * qnum.Pnative + 3)), Real.exp_nonneg _⟩) :
      ‖(out.siteLaw z).complexMean (fun site => W.eval N poly (A.physical z.val site)) -
        (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).complexMean
          (fun x => W.eval N poly x.val * (data (select z.val)).target x)‖ ≤ Real.exp (-Ecompare) := by
    have htarget : (data (select z.val)).target = (member z).slice.target
        (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb poly hmem s.κ := by
      rw [hselect]
      exact (hdata (member z)).1
    have hcenter : (data (select z.val)).centerConstant = fun j => ((path z).center j).val := by
      rw [hselect, (hdata (member z)).2]
      rfl
    exact out.siteLaw_ambient_bounded_original_twist_precision
      (s := s) (qnum := qnum) (qLate := qLate) (hδlate := hδlate) (hHlate := hHlate)
      (hvlate := hvlate) (hTaillate := hTaillate) (path := path z)
      (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := poly) (hmem := hmem)
      (hdegree := hpoly) (ξ := ξ) (hσbound := hσbound) (ν := ν) (hmargin := hmargin)
      (hκ := hκ) (hPtest := hPtest)
      (hLw := Real.exp_le_exp.mpr hcommonTest) (hpw := Real.exp_le_exp.mpr hcommonTest)
      (hcw := Real.exp_le_exp.mpr hcommonTest) (hEprec := hEprec) (hlarge := hlarge)
      (hRrank := hRrank) (hrank := hrank) (C := Crecovered) (hglobal := hglobal z)
      (hcost := hcost) (hE := hE) (hτ1 := hτ1) (hfloor := hfloor)
      (hξsmall := hξsmall) (hEdata := hEdata) (hNgrid := hNgrid)
      (earlyData := data (select z.val)) (hEarlyCenter := hcenter)
      (hprimes := hprimes z) (hexponent := hexponent z) (A := A) (z := z)
      (hkeep := hkeep z) (hkernel := hkernel) (hcutoff := hcutoff) (hlate := hlate)
      (hdensity := hdensity) (hlog := hlog) (hprescribed := hprescribed) (hstride := hstride)
      (hbase := hbase z) (hnoise := hnoise z) (hsample := hsample z) (hread := hread z)
      htarget
  obtain ⟨z, hz⟩ := out.exists_shear_buffered_forecast_score patch f lam hξone hmargin
    hu hp hbudget qnum.hPnative hSliceLog hC hCp hCap hAccuracy hPrecision hdirect hexcess
    hSlice hcostSlice htest hshort data hf hlam hσ1 s.inverse s.hinverse s.hchart hsmall hpoly e
    select hreal hTransferMass hscoreLower hmassLower hU hEcompare hcompare
  refine ⟨z, ?_⟩
  rw [hselect z, (hdata (member z)).1] at hz
  exact hz

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedZeroLayerScalarPassage
noncomputable section
namespace OAI

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v w x
noncomputable section

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card

def IndexedComparableScalarSharedSliceTailStatement (s d r : ℕ) (epsilon : ℝ) : Prop :=
    ∃ A C F : ℕ, 3 ≤ A ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {K : Type x} [Fintype K] [DecidableEq K] (_hK : Fintype.card K = d),
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      {p σ level density : ℝ}, 2 ≤ p → (Fintype.card I : ℝ) ≤ p →
      0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp p → Real.exp (-p) ≤ level → level ≤ 2 →
    0 < density → density⁻¹ ≤ Real.exp p →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ (parameters : K → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ r * L) →
    ∀ {κ : Type w} [Fintype κ] [Nonempty κ]
      (stride : κ → ℕ) (S : ∀ c, ResidueBoxSlice parameters (stride c)),
      (∀ c, 0 < stride c) → (∀ c, stride c ≤ ⌈2 / density⌉₊) →
      (∀ c j, density * L / 2 ≤ ((S c).length j : ℝ)) →
    ∀ (N : I → ℕ), (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := K) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ c j, (0 : ℤ) < (S c).length j),
    budget ≤ (p + F) ^ F ∧
    ∀ (c : κ) (h : (I → ℤ) → ℂ),
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-target) <
          (integerBoxUniformWeights (fun _ : K => (0 : ℤ)) (fun j => ((S c).length j : ℤ)) (hparam c)).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => ((S c).start j : ℤ) + (stride c : ℤ) * (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => ((S c).start j : ℤ) + (stride c : ℤ) * (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-target)

theorem exists_indexed_comparable_scalar_shared_slice_tail (s d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    IndexedComparableScalarSharedSliceTailStatement.{u,v,w,x} s d r epsilon := by
  obtain ⟨A, C, F, hA, hC, hF, htransfer⟩ :=
    exists_indexed_comparable_unconditioned_scalar_slice_transfer.{u,v,x} s d r hd hr hepsilon hepsilon1
  refine ⟨A, C, F, hA, hC, hF, ?_⟩
  intro K _ _ hK I V _ _ _ _ _ _ _ d0 nilmanifold p σ level density hp hn hσ hσ1 hσinv
    hlevel hlevel2 hdensity hdensityInv g hg target budget L parameters hlo hhi
    κ _ _ stride S hq hqCap hlength N hN hunit τ Wsite width margin
  have hfamily (c : κ) := htransfer hK nilmanifold hp hn hσ hσ1 hσinv hlevel hlevel2
    hdensity hdensityInv g hg parameters hlo hhi (stride c) (S c) (hq c) (hqCap c)
    (hlength c) N hN hunit
  choose hwidth hmargin hZ hparam hbudget htail using hfamily
  let c0 : κ := Classical.choice inferInstance
  refine ⟨hwidth c0, hmargin c0, hZ c0, hparam, hbudget c0, ?_⟩
  intro c h hh hnoincrement
  exact htail c h hh hnoincrement

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v w
noncomputable section

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card

theorem exists_indexed_comparable_scalar_retained_slice_patch (s d r : ℕ)
    (hd : 2 ≤ d) (hr : 2 ≤ r) {τ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) :
    ∃ C F : ℕ, 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {K : Type w} [Fintype K] [DecidableEq K] (_hK : Fintype.card K = d),
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d₀ rank : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d₀)
      {p σ Λ density accuracy gain : ℝ},
    2 ≤ p → (Fintype.card I : ℝ) ≤ p →
    0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp p →
    Λ ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-p) ≤ (1 - τ) * Λ →
    0 < density → density ≤ 1 → density⁻¹ ≤ Real.exp p →
    0 < accuracy → accuracy ≤ 1 →
    ∀ (P : PolynomialPatch I s rank) (g : nilmanifold.Niltest (fun _ : I => 1)),
      g.ComplexityLE p → relativePatchComplexity P ≤ p →
      (∀ x, g.eval x = (P.value (fun i => (x i : ℝ)) : ℂ)) →
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    let Q := ⌈2 / density⌉₊
    let meshCap := denseResidueMeshCap d density accuracy (r : ℝ)
    Real.exp (-target) < gain - accuracy / 2 →
    16 * ((d : ℝ) + 1) / (accuracy * density) ≤ L →
    ∀ parameters : K → ℕ,
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ N : I → ℕ, (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
    ∀ f : (I → ℤ) → ℝ,
      (∀ x ∈ translatedIntegerBox (0 : I → ℤ) N, f x ∈ Set.Icc (0 : ℝ) 1) →
    let trim := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := K) Wsite trim N
    let margin := spatialTrimMargin trim N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z),
    let outer := selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ
    ∀ retained : (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) → Prop,
      (Fintype.card (DenseResidueSliceNetCode K Q meshCap) : ℝ) * Real.exp (-target) <
        outer.eventProbability retained →
      (∀ z, retained z → ∀ u : integerBox parameters,
        smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2) ∈
          translatedIntegerBox (0 : I → ℤ) N) →
      (∀ z, retained z → ∃ q, 0 < q ∧ ∃ S : ResidueBoxSlice parameters q,
        ∃ hlen : ∀ j, 0 < S.length j,
        (∀ j, density * (parameters j : ℝ) ≤ (S.length j : ℝ)) ∧
        gain ≤ (S.fullSliceLaw hlen).mean (fun u =>
          (f (smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) - Λ) *
            P.value (fun i => (smoothAffineSample u.val
              (fun k => jointIntegerFrame (z.1.val,z.2.val) k.1 k.2) i : ℝ)))) →
      RelativePatchSliceConclusion s N f ((1 - τ) * Λ) rank ((p + F) ^ F) := by
  obtain ⟨heps, heps1⟩ := relativeScalarPassageSlack_bounds hτ hτhalf
  obtain ⟨_, C, F, _, hC, hF, hscalar⟩ :=
    exists_indexed_comparable_scalar_shared_slice_tail.{u,v,w,w} s d r hd hr heps heps1
  refine ⟨C, F, hC, hF, ?_⟩
  intro K _ decK hK I V _ _ _ _ _ _ _ d₀ rank nilmanifold p σ Λ density accuracy gain hp hn
    hσ hσ1 hσinv hΛ hlevel hdensity hdensity1 hdensityInv haccuracy haccuracy1
    P g hg hP hgval target budget L Q meshCap hgap hmesh parameters hlo hhi N hN f hf
    trim Wsite width margin
  let : Nonempty K := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card K)
  have hnetExists :=
    exists_denseResidueScalarScore_net K hdensity hdensity1 haccuracy haccuracy1
      (show (1 : ℝ) ≤ r by exact_mod_cast (show 1 ≤ r by omega))
      L (by simpa only [hK] using hmesh) parameters (fun j => ⟨hlo j, hhi j⟩)
  rw [hK] at hnetExists
  obtain ⟨stride, slices, hlen, hstride, hlength, hnet⟩ := hnetExists
  have hlevel2 : (1 - τ) * Λ ≤ 2 := by nlinarith [hΛ.1, hΛ.2]
  have hunit (x : I → ℤ) (_hx : x ∈ translatedIntegerBox (0 : I → ℤ) N) :
      (g.eval x).im = 0 ∧ 0 ≤ (g.eval x).re ∧ (g.eval x).re ≤ 1 := by
    rw [hgval]
    exact ⟨Complex.ofReal_im _, by simpa only [Complex.ofReal_re, Set.mem_Icc] using P.value_mem_Icc _⟩
  obtain ⟨hwidth, hmargin, hZ, hparam, hbudgetFinal, htail⟩ :=
    hscalar hK nilmanifold hp hn hσ hσ1 hσinv hlevel hlevel2 hdensity hdensityInv g hg
      parameters hlo hhi stride slices (fun c => (hstride c).1) (fun c => (hstride c).2)
      hlength N hN hunit
  refine ⟨hwidth, hmargin, hZ, ?_⟩
  intro outer retained hmass hinside hretained
  let h : (I → ℤ) → ℂ := fun x => ((f x * P.value (fun i => (x i : ℝ)) : ℝ) : ℂ)
  have hgf : g.eval = fun x => (P.value (fun i => (x i : ℝ)) : ℂ) := funext hgval
  have hh (x : I → ℤ) (hx : x ∈ translatedIntegerBox (0 : I → ℤ) N) :
      0 ≤ (h x).re ∧ (h x).re ≤ 1 := by
    change 0 ≤ f x * P.value _ ∧ f x * P.value _ ≤ 1
    refine ⟨mul_nonneg (hf x hx).1 (P.value_mem_Icc _).1, ?_⟩
    calc
      f x * P.value _ ≤ 1 * P.value _ :=
        mul_le_mul_of_nonneg_right (hf x hx).2 (P.value_mem_Icc _).1
      _ ≤ 1 := by simpa only [one_mul] using (P.value_mem_Icc _).2
  obtain ⟨c, lo, H, M, a, hM, hbox, hcost, hne, _, hscore⟩ :=
    exists_residue_slice_of_rectangular_scalar_family outer
      (fun z i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2) 0 N
      (fun _ => h) (fun _ => g.eval) (fun _ => relativeScalarPassageSlack τ)
      (fun _ => (1 - τ) * Λ) (fun _ => budget) stride
      (fun c j => ((slices c).start j : ℤ)) (fun _ => 0)
      (fun c j => ((slices c).length j : ℤ)) hparam target
      (fun c hupper => by
        have hdec : decK =
            (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
        have ht := htail c h hh hupper
        rw [hdec] at ht
        simpa only [rectangularScalarDiscrepancy, outer, margin, width, Wsite, trim, target, Pi.zero_def]
          using ht)
      retained (by simpa only [hK] using hmass) (by
        intro z hz
        obtain ⟨q, hq, S, hS, hdense, hscore⟩ := hretained z hz
        obtain ⟨c, hc⟩ := hnet P f 0 N
          (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)
          (hinside z hz) hf hτ hτhalf hΛ q hq S hS hdense hscore
        refine ⟨c, hgap.trans_le ?_⟩
        simpa only [h, hgf] using hc)
  have hpTarget : p ≤ target := by
    dsimp [target]
    nlinarith [Nat.cast_nonneg (α := ℝ) (r * d)]
  have htargetBudget : target ≤ budget := by
    have hbase : 1 ≤ target + 2 := by linarith
    have hpow := le_self_pow₀ hbase (by omega : C ≠ 0)
    change target ≤ (target + 2) ^ C
    linarith
  have hresult := relativePatchSliceConclusion_of_scalarNiltest nilmanifold N f P g h hgval
    (fun x => by simp only [h, hgval, Complex.ofReal_mul])
    lo H M a ((1 - τ) * Λ) budget hM hbox hne hcost
    (hP.trans (hpTarget.trans htargetBudget)) hscore
  exact hresult.mono le_rfl hbudgetFinal

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v w
noncomputable section

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card
  trimmedSpatialWidths spatialTrimMargin rectangularWeightIndices unconditionedSpatialTrimFraction
  selectedResidueSmoothWeight RelativePatchSliceConclusion
  FiniteProbabilityWeights.eventProbability

theorem exists_indexed_comparable_scalar_early_retained_slice_patch (s d r : ℕ)
    (hd : 2 ≤ d) (hr : 2 ≤ r) {τ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) :
    ∃ E C F : ℕ, 2 ≤ E ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {K : Type w} [Fintype K] [DecidableEq K] (_hK : Fintype.card K = d)
      {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d₀ rank : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d₀)
      {b σ Λ density : ℝ},
    2 ≤ b → (Fintype.card I : ℝ) ≤ b →
    0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp b →
    Λ ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-b) ≤ Λ →
    Real.exp (-b) ≤ density → density ≤ 1 →
    ∀ (P : PolynomialPatch I s rank) (g : nilmanifold.Niltest (fun _ : I => 1)),
      g.ComplexityLE b → relativePatchComplexity P ≤ b →
      (∀ x, g.eval x = (P.value (fun i => (x i : ℝ)) : ℂ)) →
    let p := (b + 2) ^ E
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ parameters : K → ℕ,
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ N : I → ℕ, (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
    ∀ f : (I → ℤ) → ℝ,
      (∀ x ∈ translatedIntegerBox (0 : I → ℤ) N, f x ∈ Set.Icc (0 : ℝ) 1) →
    let trim := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := K) Wsite trim N
    let margin := spatialTrimMargin trim N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z),
    let outer := selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ
    ∀ retained : (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) → Prop,
      Real.exp (-b) ≤ outer.eventProbability retained →
      (∀ z, retained z → ∀ u : integerBox parameters,
        smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2) ∈
          translatedIntegerBox (0 : I → ℤ) N) →
      (∀ z, retained z → ∃ q, 0 < q ∧ ∃ S : ResidueBoxSlice parameters q,
        ∃ hlen : ∀ j, 0 < S.length j,
        (∀ j, density * (parameters j : ℝ) ≤ (S.length j : ℝ)) ∧
        Real.exp (-b) ≤ (S.fullSliceLaw hlen).mean (fun u =>
          (f (smoothAffineSample u.val (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) - Λ) *
            P.value (fun i => (smoothAffineSample u.val
              (fun k => jointIntegerFrame (z.1.val,z.2.val) k.1 k.2) i : ℝ)))) →
      RelativePatchSliceConclusion s N f ((1 - τ) * Λ) rank ((p + F) ^ F) := by
  obtain ⟨E, hE, hnumeric⟩ := exists_relativeScalarNetPassage_power_budget d r (by omega)
  obtain ⟨C, F, hC, hF, hscalar⟩ :=
    exists_indexed_comparable_scalar_retained_slice_patch.{u,v,w} s d r hd hr hτ hτhalf
  refine ⟨E, C, F, hE, hC, hF, ?_⟩
  intro K _ decK hK I V _ _ _ _ _ _ _ d₀ rank nilmanifold b σ Λ density hb hn
    hσ hσ1 hσinv hΛ hΛlower hdensity hdensity1 P g hg hP hgeval
    p target budget L parameters hlo hhi N hN f hf trim Wsite width margin
  obtain ⟨hp, hbp, _hcard, hmass, hgap, hlevel, hdensityInv, _hQ,
      _hhalf, _hratio, _hwidth, hmesh, _hlong⟩ := hnumeric b density hb hdensity hdensity1
  have hbp' : b ≤ p := by linarith
  have hn' : (Fintype.card I : ℝ) ≤ p := hn.trans hbp'
  have hσinv' : σ⁻¹ ≤ Real.exp p := hσinv.trans (Real.exp_le_exp.mpr hbp')
  have hdensity0 : 0 < density := (Real.exp_pos (-b)).trans_le hdensity
  have haccuracy1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpTarget : p ≤ target := by
    dsimp only [target]
    nlinarith [Nat.cast_nonneg (α := ℝ) (r*d)]
  have htargetBudget : target ≤ budget := by
    have hbase : 1 ≤ target + 2 := by linarith
    have hh := le_self_pow₀ hbase (by omega : C ≠ 0)
    change target ≤ (target + 2)^C
    linarith
  obtain ⟨hwidth, hmargin, hZ, hpassage⟩ :=
    hscalar hK nilmanifold hp hn' hσ hσ1 hσinv' hΛ (hlevel Λ τ hΛlower hτhalf)
      hdensity0 hdensity1 hdensityInv (Real.exp_pos (-b)) haccuracy1
      P g (hg.mono hbp') (hP.trans hbp') hgeval hgap
      (hmesh budget (hpTarget.trans htargetBudget)) parameters hlo hhi N hN f hf
  refine ⟨hwidth, hmargin, hZ, ?_⟩
  intro outer retained hretained hinside hscore
  apply hpassage retained
  · simpa only [DenseResidueSliceNetCode.card, hK, Fintype.card_fin,
      outer, margin, width, Wsite, trim] using hmass.trans_le hretained
  · exact hinside
  · exact hscore

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v w
noncomputable section

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card trimmedSpatialWidths spatialTrimMargin
  rectangularWeightIndices unconditionedSpatialTrimFraction selectedResidueSmoothWeight
  RelativePatchSliceConclusion FiniteProbabilityWeights.eventProbability

theorem exists_indexed_comparable_scalar_physical_family_patch (s d r : ℕ)
    (hd : 2 ≤ d) (hr : 2 ≤ r) {τ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) :
    ∃ E C F : ℕ, 2 ≤ E ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {K : Type w} [Fintype K] [DecidableEq K] (_hK : Fintype.card K = d)
      {I : Type u} {V : Type v} [Fintype I] [_decI : DecidableEq I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d₀ rank : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d₀)
      {b σ Λ density : ℝ},
    2 ≤ b → (Fintype.card I : ℝ) ≤ b →
    0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp b →
    Λ ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-b) ≤ Λ →
    Real.exp (-b) ≤ density → density ≤ 1 →
    ∀ (P : PolynomialPatch I s rank) (g : nilmanifold.Niltest (fun _ : I => 1)),
      g.ComplexityLE b → relativePatchComplexity P ≤ b →
      (∀ x, g.eval x = (P.value (fun i => (x i : ℝ)) : ℂ)) →
    let p := (b + 2) ^ E
    let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ (parameters : K → ℕ) [∀ j, NeZero (parameters j)],
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ N : I → ℕ, (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
    ∀ f : (I → ℤ) → ℝ,
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
    let trim := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := unconditionedResidueSiteBound parameters
    let width := trimmedSpatialWidths (K := K) Wsite trim N
    let margin := spatialTrimMargin trim N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z),
    let outer := selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ
    ∀ (retained : Finset (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1))
      (localLaw : (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) →
        FiniteProbabilityWeights (integerBox parameters)),
      Real.exp (-b) ≤ outer.mass retained →
      (∀ z ∈ retained, ∀ u : integerBox parameters,
        jointIntegerPhysicalSite u.val (z.1.val,z.2.val) ∈
          integerBox N) →
      (∀ z ∈ retained, ∃ q, 0 < q ∧ ∃ S : ResidueBoxSlice parameters q,
        ∃ hlen : ∀ j, 0 < S.length j,
        (∀ j, density * (parameters j : ℝ) ≤ (S.length j : ℝ)) ∧
        localLaw z = S.fullSliceLaw hlen) →
      (∀ z ∈ retained, Real.exp (-b) ≤ (localLaw z).mean (fun u =>
        (f (jointIntegerPhysicalSite u.val (z.1.val,z.2.val)) - Λ) *
          P.value (fun i => (jointIntegerPhysicalSite u.val (z.1.val,z.2.val) i : ℝ)))) →
      RelativePatchSliceConclusion s N f ((1 - τ) * Λ) rank ((p + F) ^ F) := by
  obtain ⟨E, C, F, hE, hC, hF, hscalar⟩ :=
    exists_indexed_comparable_scalar_early_retained_slice_patch.{u,v,w} s d r hd hr hτ hτhalf
  refine ⟨E, C, F, hE, hC, hF, ?_⟩
  intro K _ decK hK I V _ decI _ _ _ _ _ _ d₀ rank nilmanifold b σ Λ density hb hn
    hσ hσ1 hσinv hΛ hΛlower hdensity hdensity1 P g hg hP hgeval
    p target budget L parameters _ hlo hhi N hN f hf trim Wsite width margin
  have hdec : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  have hzero : translatedIntegerBox (0 : I → ℤ) N = integerBox N := by
    ext x
    simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
  have hf' : ∀ x ∈ translatedIntegerBox (0 : I → ℤ) N, f x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [hzero] using hf
  obtain ⟨hwidth, hmargin, hZ, hpassage⟩ :=
    hscalar hK nilmanifold hb hn hσ hσ1 hσinv hΛ hΛlower hdensity hdensity1 P g hg hP hgeval
      parameters hlo hhi N hN f hf'
  refine ⟨hwidth, hmargin, hZ, ?_⟩
  intro outer retained localLaw hmass hinside hslice hscore
  apply hpassage (fun z => z ∈ retained)
  · change Real.exp (-b) ≤ outer.eventProbability (fun z => z ∈ retained)
    rw [FiniteProbabilityWeights.eventProbability_mem]
    exact hmass
  · intro z hz u
    rw [hzero]
    simpa only [smoothAffineSample_jointIntegerFrame] using hinside z hz u
  · intro z hz
    obtain ⟨q, hq, S, hlen, hdense, hlaw⟩ := hslice z hz
    refine ⟨q, hq, S, hlen, hdense, ?_⟩
    have h := hscore z hz
    rw [hlaw] at h
    simpa only [smoothAffineSample_jointIntegerFrame] using h

end
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] selectedJointReference trimmedIntegerBox
  trimmedSpatialWidths spatialTrimMargin rectangularWeightIndices
  unconditionedSpatialTrimFraction selectedResidueSmoothWeight
  AllocatedExternalCandidateProblem.Conclusion.allSiteLaw

theorem exists_allocatedZeroLayer_scalar_passage (s n₀ ratio : ℕ)
    (hn₀ : 2 ≤ n₀) (hratio : 2 ≤ ratio)
    {discount : ℝ} (hdiscount : 0 < discount) (hdiscountHalf : discount ≤ 1 / 2) :
    ∃ scalarE scalarC scalarF : ℕ,
      2 ≤ scalarE ∧ 2 ≤ scalarC ∧ 2 ≤ scalarF ∧
    ∀ {G X : Type} [Fintype G] [Fintype X]
      {I Ecol J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {R σ : Fin 0 → ℝ} {S : LayerSamplerScale (G := G) B U basis R σ}
      {hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {σsurplus : ℝ}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      (A : AllocatedExternalCandidateSampler B U basis S hb o hR hσ N poly hm
        (unconditionedSpatialTrimFraction (Fintype.card X) σsurplus) 1
        (fun _ : X => 1) {0} center)
      (_hK : Fintype.card (LayerSamplerVariables G I n B) = n₀)
      {V : Type} {d : ℕ} (patch : PolynomialPatch V s d)
      [Fintype (PolynomialShearIndex patch.weight)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      {f : (X → ℤ) → ℝ} {lam cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := Ecol) A
        (polynomialShearNilmanifold patch.weight s patch.weight_le)
        (RationalTorus.trivialFiltration s) 0 1
        (fun _ y => (patch.shearObservable y : ℂ))
        (fun x => ((f x - lam : ℝ) : ℂ)) cost massThreshold scoreThreshold)
      (_hkeep : ∀ z : P.productive, (P.chart z).keep = (fun _ => True))
      {outputCost outputMass outputScore : ℝ}
      (out : P.Conclusion outputCost outputMass outputScore)
      (b : ℝ), 2 ≤ b → (Fintype.card X : ℝ) ≤ b →
      0 < σsurplus → σsurplus ≤ 1 → σsurplus⁻¹ ≤ Real.exp b →
      lam ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-b) ≤ lam →
      0 ≤ outputCost → outputCost ≤ b →
      Real.exp (-b) ≤ outputMass → Real.exp (-b) ≤ outputScore →
      relativePatchComplexity patch ≤ b →
      ∀ g : (polynomialShearNilmanifold patch.weight s patch.weight_le).Niltest
        (fun _ : X => 1), g.ComplexityLE b →
      (∀ x : X → ℤ, g.eval x =
        ((patch.ofZeroLayerShearOrbit out.ambient).value (fun i => (x i : ℝ)) : ℂ)) →
      let p := (b + 2) ^ scalarE
      let target := 8 * ((ratio * n₀ : ℕ) + 1 : ℝ) * (p + 1)
      let budget := (target + 2) ^ scalarC
      (∀ i, Real.exp budget ≤ (A.sides i : ℝ)) →
      (∀ i, (A.sides i : ℝ) ≤ (ratio : ℝ) * Real.exp budget) →
      (∀ i, Real.exp ((p + scalarF) ^ scalarF) ≤ (N i : ℝ)) →
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
      RelativePatchSliceConclusion s N f ((1 - discount) * lam) d
        ((p + scalarF) ^ scalarF) := by
  obtain ⟨scalarE, scalarC, scalarF, hE, hC, hF, hscalar⟩ :=
    exists_indexed_comparable_scalar_physical_family_patch s n₀ ratio
      hn₀ hratio hdiscount hdiscountHalf
  refine ⟨scalarE, scalarC, scalarF, hE, hC, hF, ?_⟩
  intro G X _ _ I Ecol J _ _ n B _ U basis R σ S hb o hR hσ N poly hm
    σsurplus center _ A hK V d patch _ _ _ _ _ f lam cost massThreshold scoreThreshold
    P hkeep outputCost outputMass outputScore out b hb2 hX hsurplus hsurplus1 hsurplusInv
    hlam hlamLower houtputCost houtputCostB hmass hscore hpatch g hg heval
    p target budget hlo hhi hN hf
  let : ∀ i, NeZero (A.sides i) := fun i => ⟨(A.sides_pos i).ne'⟩
  have hdensity : Real.exp (-b) ≤ Real.exp (-outputCost) :=
    Real.exp_le_exp.mpr (neg_le_neg houtputCostB)
  have hdensity1 : Real.exp (-outputCost) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr houtputCost)
  have hphysicalPatch : relativePatchComplexity (patch.ofZeroLayerShearOrbit out.ambient) ≤ b :=
    hpatch
  have hresult := hscalar hK (polynomialShearNilmanifold patch.weight s patch.weight_le)
    hb2 hX hsurplus hsurplus1 hsurplusInv hlam hlamLower hdensity hdensity1
    (patch.ofZeroLayerShearOrbit out.ambient) g hg hphysicalPatch heval
    A.sides hlo hhi N hN f hf
  have hwidth := allocatedExternalCandidateWidths_eq_scalar_zero_layers
    B U basis S N (unconditionedSpatialTrimFraction (Fintype.card X) σsurplus) 1
  dsimp only at hresult
  rw [← hwidth] at hresult
  obtain ⟨hwidth', hmargin, hZ, hpassage⟩ := hresult
  have hlaw := AllocatedExternalCandidateSampler.law_zero_layers
    B U basis S hb o hR hσ poly hm center N
    (unconditionedSpatialTrimFraction (Fintype.card X) σsurplus) 1
    (fun _ => 1) {0} A
  apply hpassage out.retained out.allSiteLaw
  · rw [← hlaw]
    exact hmass.trans out.mass
  · intro z _ u
    exact A.physical_mem_integerBox le_rfl z u
  · intro z hz
    obtain ⟨slice, hlen, hlength, heq⟩ := out.exists_fullSliceLaw hkeep ⟨z, hz⟩
    exact ⟨out.step ⟨z, hz⟩, out.step_pos ⟨z, hz⟩, slice, hlen, hlength,
      (out.allSiteLaw_of_mem z hz).trans heq⟩
  · intro z hz
    rw [out.allSiteLaw_of_mem z hz]
    exact hscore.trans (out.zeroLayer_siteLaw_score patch P ⟨z, hz⟩)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteScheduleLocalProductiveSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

private theorem finiteSchedule_affineLength_density_fin
    (m nX : ℕ) (D P Prho Pk target p Qstride : ℝ) :
    Real.exp (allocatedAffineLengthLog m D P Prho Pk target (p + 1)
      (((m + 1 : ℕ) : ℝ) * Pk + Fintype.card (Fin nX) * Qstride)) ≤
    Real.exp (allocatedAffineLengthLog m D P Prho Pk target (p + 2)
      (((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride)) := by
  simp only [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (allocatedAffineLengthLog_prepared_density m D P Prho Pk target p _)

private theorem finiteSchedule_comparison_eta (target cost : ℝ) :
    Real.exp (-(target + cost + 5)) ≤ Real.exp (-(target + 1 + cost + 4)) := by
  apply Real.exp_le_exp.mpr
  linarith only

def PreparedFiniteScheduleGeometryStatement (m : ℕ) {K : Type} [Fintype K] (degree Cdetect : K → ℕ)
    {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {Bstruct pnum Qstride : ℝ} (nX : ℕ)
    (pDetect aDetect target : K → ℝ)
 : Prop :=
    let Aradius := Classical.choose (exists_preparedUniformEarlyRadius.{0,0,0,0} m)
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let gainLog := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables G I n B)) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K =>
      scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) G (gainLog s + pDetect s + 4)
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    pRadius ∈ Set.Icc 0 ((Bstruct + Bstruct + Aradius) ^ Aradius) ∧
    (∀ j, 0 < R j ∧ R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧ 0 ≤ D ∧
    (∀ s, 0 ≤ gainLog s ∧ 0 ≤ Pk s ∧ 0 ≤ Prho s ∧ 0 ≤ Ptail s) ∧
    ∃ t : K → ℝ,
      (∀ s, 0 < t s ∧ t s ≤ 1 ∧ (t s)⁻¹ ≤ Real.exp (Ptail s)) ∧
    ∀ {Qσ : ℝ}, 0 ≤ Qσ →
      let σ := preparedUniformDegreeTolerance t Qσ
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
        (target s) (pDetect s + 2) (Tmod s)
      0 < σ ∧ σ ≤ 1 ∧ (∀ s, σ ≤ t s) ∧ σ ≤ Real.exp (-Qσ) ∧
      σ⁻¹ ≤ Real.exp Pscale ∧ 0 ≤ Pscale ∧ D ≤ Pscale ∧
      (∀ s, Pk s ≤ Pscale) ∧
      ∀ (Lmin : ℕ) {W Qw Pmin : ℝ},
        1 ≤ W → 0 ≤ Qw → W ≤ Real.exp Qw →
        0 ≤ Pmin → (Lmin : ℝ) ≤ Real.exp Pmin →
      ∀ {J : Fin m → Type} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ),
      let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
      ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => σ),
        Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
        (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
          8 * (probabilityProfileLipschitz : ℝ) * W ≤
            (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
              ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
        ∀ s : K, PreparedUniformDegreeGeometryAt B U basis S (degree s) (Cdetect s) nX
          Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (gainLog s)

theorem exists_preparedFiniteScheduleGeometry (m : ℕ) {K : Type} [Fintype K] (degree Cdetect : K → ℕ)
    {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {Bstruct pnum Qstride : ℝ} (nX : ℕ)
    (pDetect aDetect target : K → ℝ)
    (hm : 0 < m) (hdegree : ∀ s, degree s ≤ m) (hB : 0 ≤ Bstruct) (hnum : pnum ∈ Set.Icc 0 Bstruct)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) (hn : ∀ j, (n j : ℝ) ≤ pnum)
    (hblocks : ∀ s : K, ∀ b : LayerSamplerAxis I n,
      (boundedBooleanJetRows (Fin ((degree s) + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b))
    (hp : ∀ s, 0 ≤ pDetect s) (ha : ∀ s, 0 ≤ aDetect s) (hQstride : 0 ≤ Qstride)
    (htarget : ∀ s, 0 ≤ target s) :
    PreparedFiniteScheduleGeometryStatement (G := G) m degree Cdetect B
      (Bstruct := Bstruct) (pnum := pnum) (Qstride := Qstride) nX pDetect aDetect target := by
  delta PreparedFiniteScheduleGeometryStatement
  intro Aradius pRadius R D gainLog Pk E Prho Ptail Tmod
  obtain ⟨hRadius, hR, hgeometry⟩ :=
    (Classical.choose_spec (exists_preparedUniformEarlyRadius.{0,0,0,0} m)).2 hB hB
  have hD : 0 ≤ D := (allocatedComparisonDimension_bounds m hnum.1).1
  have hD1 : 1 ≤ D := by
    have hd := (allocatedComparisonDimension_bounds m hnum.1).2.1
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    exact hm1.trans hd
  have hgain (s) : 0 ≤ gainLog s :=
    slicedDetectionGainLog_nonneg (degree s) (Cdetect s) _ (hp s) (hp s) (ha s)
  have hPk (s) : 0 ≤ Pk s := by
    change 0 ≤ scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) G (gainLog s + pDetect s + 4)
    rw [scalarKernelLogarithmicBudget_eq]
    have := hgain s
    have := hp s
    positivity
  have hcompare (s : K) : 0 ≤ Prho s ∧ 0 ≤ Ptail s ∧
      Nonempty (PreparedUniformDegreeComparison (G := G) B (degree s) D (target s)
        (Pk s) (Prho s) (Ptail s) (pDetect s)) :=
    exists_preparedUniformDegreeComparison B hm (hdegree s) hnum.1
      hvars hI hn (hblocks s) (hp s) (ha s) (htarget s) hQstride (Cdetect s) nX
  let data := fun s => Classical.choice (hcompare s).2.2
  let t := fun s => (data s).t
  have hTail (s) : 0 ≤ Ptail s := (hcompare s).2.1
  have hdimensions (s : K) : AllocatedComparisonDimensions (G := G) B
      (Fin ((degree s) + 1))
      (fun j : Fin m => (boundedBooleanJetRows (Fin ((degree s) + 1)) (j.val + 1) : Type)) D :=
    allocatedComparisonDimensions_of_primitive B
      (fun j => (Subtype.val : boundedBooleanJetRows (Fin ((degree s) + 1)) (j.val + 1) → Finset (Fin ((degree s) + 1))))
      (by simpa only [Fintype.card_fin] using Nat.succ_le_succ (hdegree s))
      (fun _ => Subtype.val_injective) hnum.1 hvars hI hn
  refine ⟨hRadius, hR, hD, fun s => ⟨hgain s, hPk s, (hcompare s).1, hTail s⟩,
    t, fun s => ⟨(data s).ht, (data s).htone, (data s).htinv⟩, ?_⟩
  intro Qσ hQσ σ Pscale lengthLogs
  obtain ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hTailScale⟩ :=
    preparedUniformDegreeTolerance_bounds t Ptail (fun s => (data s).ht)
      (fun s => (data s).htone) hTail (fun s => (data s).htinv)
      hQσ (add_nonneg hD hRadius.1)
  have hsum : 0 ≤ ∑ s, Ptail s := Finset.sum_nonneg (fun s _ => hTail s)
  have hDscale : D ≤ Pscale := by
    change D ≤ D + pRadius + ∑ s, Ptail s + Qσ
    linarith only [hRadius.1, hsum, hQσ]
  have hRadiusScale : pRadius ≤ Pscale := by
    change pRadius ≤ D + pRadius + ∑ s, Ptail s + Qσ
    linarith only [hD, hsum, hQσ]
  have hPkScale (s) : Pk s ≤ Pscale :=
    (prepared_affineProfileToleranceEnvelope_kernel_bound hm canonicalSublevelCutoffLip
      canonicalTransitionLip hD1 (hPk s) (htarget s) (hp s)).trans (hTailScale s)
  have hF (s : K) : 0 ≤ pDetect s + 2 := by linarith only [hp s]
  have hTmod (s) : 0 ≤ Tmod s :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPk s))
      (mul_nonneg (Nat.cast_nonneg _) hQstride)
  have hLengths (s) : 0 ≤ lengthLogs s :=
    (allocatedAffineLengthLog_bounds m hD hPscale (hcompare s).1 (hPk s)
      (htarget s) (hF s) (hTmod s)).2.2.1
  refine ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hDscale, hPkScale, ?_⟩
  intro Lmin W Qw Pmin hW hQw hWexp hPmin hLmin J _ U basis Pseed
  have hRi (j) : (R j)⁻¹ ≤ Real.exp Pscale :=
    (hR j).2.2.trans (Real.exp_le_exp.mpr hRadiusScale)
  have hdimZero : AllocatedComparisonDimensions (G := G) B (Fin 1)
      (fun j : Fin m => (boundedBooleanJetRows (Fin 1) (j.val + 1) : Type)) D :=
    allocatedComparisonDimensions_of_primitive B
      (fun j => (Subtype.val : boundedBooleanJetRows (Fin 1) (j.val + 1) → Finset (Fin 1)))
      (by simp) (fun _ => Subtype.val_injective) hnum.1 hvars hI hn
  obtain ⟨S, hlengths, hfloor, hS, hwidth⟩ :=
    exists_preparedUniformDegreeSampler B U basis R (fun _ => σ) lengthLogs
      hdimZero hDscale (fun j => (hR j).1) (fun _ => hσ)
      hRi (fun _ => hσinv) hLengths hPmin hLmin hW hQw hWexp
  refine ⟨S, hfloor, hS, hwidth, ?_⟩
  intro s
  let rowSets := fun j : Fin m => boundedBooleanJetRows (Fin ((degree s) + 1)) (j.val + 1)
  let : ∀ j : Fin m, Nonempty (rowSets j) := fun j =>
    ⟨⟨∅, (mem_boundedBooleanJetRows (j.val + 1) ∅).mpr (by simp)⟩⟩
  obtain ⟨hrone, _, hT, hsource, hradius, hbudgets⟩ :=
    hgeometry (G := G) B rowSets
      (by simpa only [Fintype.card_fin] using Nat.succ_le_succ (hdegree s))
      (hvars.trans hnum.2) (fun j => (hI j).trans hnum.2) (fun j => (hn j).trans hnum.2)
  have hcount (j : Fin m) : (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp Pscale :=
    ((add_le_add ((hdimensions s).coefficients j) (le_refl (1 : ℝ))).trans
      (Real.add_one_le_exp D)).trans (Real.exp_le_exp.mpr hDscale)
  refine ⟨?_, ?_⟩
  · refine allocatedEarlyNativeSourceGeometryGeneral_of_fields B U basis S
      Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) (Real.toNNReal (Real.exp pRadius))
      hPscale (fun j => (hR j).2.1.trans (Real.one_le_exp hPscale))
      hRi (fun _ => hσinv) hcount (hdimensions s) (hPk s) (hcompare s).1 (htarget s) ?_
      (Real.exp (-(E s))) (Real.exp_pos _).le ?_ (data s).ρ (data s).t (data s).htone
      ((data s).hs)
      (data s).hρ (data s).hρ1 (data s).hρlog (fun _ => hσt s)
      (allocatedIdealCoverSupport (G := G) B rowSets) hT hsource
      (allocatedProductIdealSiteRadius (G := G) B rowSets) hrone hradius hbudgets
      (fun j => (hR j).2.2.trans (Real.le_coe_toNNReal _))
    · exact (finiteSchedule_affineLength_density_fin m nX D Pscale (Prho s) (Pk s)
        (target s) (pDetect s) Qstride).trans (hlengths s)
    · exact finiteSchedule_comparison_eta (target s) (D * ((m * 2 ^ (m + 1) : ℕ) * Pk s))
  · intro α hα gain
    have hcutoff := slicedDetection_kernel_cutoff_bound (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables G I n B)) G (hp s) (hp s) (ha s) hα
    exact ⟨slicedDetectionGain_lower (degree s) (Cdetect s) _ hα, hcutoff,
      allocatedAffineLength_kernel_ready hm hD hPscale (hcompare s).1 (hPk s)
        (htarget s) (hF s) (hTmod s) hcutoff (hlengths s)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteScheduleLocalProductiveSource
    {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
    [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
    (U : ∀ j, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j → ℝ))
    (b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0)

    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    [CompactSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    [BorelSpace (CoefficientTorus (K := Fin (0 + 1)) U)]
    (μrows : Measure (CoefficientTorus (K := Fin (0 + 1)) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]
    [MeasurableSpace (SiteTorus (Finset (Fin (0 + 1))) U)]
    [BorelSpace (SiteTorus (Finset (Fin (0 + 1))) U)]

    {K : Type} [Fintype K] (degree Cdetect : K → ℕ) (kModel : K)
    (hdegree : ∀ k, degree k ≤ m) (hdegreeZero : degree kModel = 0)
    (hCzero : Cdetect kModel = sampledSupportedSlicedDetectionConstant 0 Pdetect)
    (Bstruct Qstride u p forecastCap : ℝ)
    (sourceU modelLog sliceLog : K → ℝ)
    (hModelSource : sourceU kModel = u + 2 * p + 1)
    (Qσ Qw Pmin requestedCoarse gainLog gain Vlog : ℝ)
    (Lmin Qgood : ℕ)
    (hm : 0 < m) (hnX : 0 < nX)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hB : 0 ≤ Bstruct) (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hsourceU : ∀ k, 0 ≤ sourceU k) (hmodelLog : ∀ k, 0 ≤ modelLog k)
    (hsliceModel : ∀ k, sliceLog k ≤ modelLog k)
    (hcountModel : ∀ k, (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤ Real.exp (modelLog k))
    (hQstride : 0 ≤ Qstride)
    (hQσ : 0 ≤ Qσ) (hQw : 0 ≤ Qw) (hPmin : 0 ≤ Pmin)
    (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hg : 0 ≤ gainLog) (hVlog : 0 ≤ Vlog)
    (hQgood : 1 ≤ Qgood) (hQexp : (Qgood : ℝ) ≤ Real.exp Vlog)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hnChart : (nX : ℝ) ≤ Bstruct) (hgChart : gainLog ≤ Bstruct) :
    let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun s : K => slicedDetectionGainLog (degree s) (Cdetect s)
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (pDetect s) (pDetect s) (aDetect s)
    let Pk := fun s : K => scalarKernelLogarithmicBudget (Fin ((degree s) + 1)) (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (detectionGain s + pDetect s + 4)
    let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical m nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) Qstride (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun s : K => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : K => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2) + 2
    let Ptail := fun s : K => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect s + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun s : K => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    let lengthLogs := fun s : K => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
      (target s) (pDetect s + 2) (Tmod s)
    let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
    let W := physicalBadProductGap ((modularInitialBlockCount m (nX + m * M)) * (nX + m * M)) (gainLog + 8) Vlog Qgood
    let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let Plate := ∑ k : K, preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    pnum ≤ Bstruct →
    W ≤ Real.exp Qw →
    sliceLog kModel * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) ≤ p →
    (4 * ∏ j, earlyConstantDensityCap (Fintype.card ((PreparedSamplerContinuous prep) j)) ((preparedSamplerTransverse prep) j) (R j) (Vtail j)) ≤ Real.exp p →
    0 ≤ forecastCap → forecastCap ≤ Real.exp p →
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ)
      (S : LayerSamplerScale («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) («I» := (PreparedSamplerContinuous prep)) («n» := (preparedSamplerTransverse prep)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (prep j))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R (fun _ => σ)),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j, i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
      (∀ s : K, PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (degree s) (Cdetect s) nX
        Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride (pDetect s) pRadius (aDetect s) (detectionGain s)) ∧
      (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect k) Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
        (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
      (∀ k, Cdetect k = sampledSupportedSlicedDetectionConstant (degree k) Pdetect →
        PreparedScheduledDirectSourceAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, degree k = 0 →
        Cdetect k = sampledSupportedSlicedDetectionConstant 0 Pdetect →
        PreparedScheduledModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      (∀ k, Cdetect k = sampledSupportedSlicedDetectionConstant (degree k) Pdetect →
        PreparedScheduledDegreeModelAvailability
          (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
          (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := enlargedPreparedCommonCanonicalSelection m
            (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
          (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o) (μ := μ)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) ∧
      PreparedUniformDegreeProductiveSourceConclusion
        (m := m) (nX := nX) (M := M) (prep := prep) (U := U) (b := b) (S := S)
        (hR := hR) (hσ := fun _ => hσ) (stride := stride) (N := N)
        (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
        (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
        (hb := hb) (o := o) (bW := bW) (μ := μ)
        Bstruct Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget
        pRadius Pscale Pseed Qw gainLog gain Vlog Qgood := by
  intro pnum R pRadius D pDetect aDetect detectionGain Pk Pphysical target E Prho Ptail Pscale Tmod
    lengthLogs Pseed W Pmaster coarseTarget Plate τ hnum hWexp
    hSliceLog hCtail hForecastCap hForecastCapP
  have hpnum : 0 ≤ pnum := Nat.cast_nonneg _
  obtain ⟨hvars, hI, hn⟩ := enlargedPreparedCommonSampler_dimensions prep (modularInitialBlockCount m (nX + m * M)) hCoord
  have hblocks (s : K) (a : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)) :
      (boundedBooleanJetRows (Fin (degree s + 1)) (a.1.val + 1)).card ≤ Fintype.card ((EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) a) := by
    calc
      _ = Fintype.card (BoundedBooleanJet (Fin (degree s + 1)) (a.1.val + 1)) :=
        (Fintype.card_coe _).symm.trans (Fintype.card_congr (boundedBooleanJetRowsEquiv _ _))
      _ ≤ _ := enlargedPreparedCommonSamplerBlock_jets prep (modularInitialBlockCount m (nX + m * M)) (degree s) (hdegree s) a
  have hpDetect (k) : 0 ≤ pDetect k := by
    dsimp only [pDetect, allocatedModelTestLog]
    linarith only [hsourceU k, hmodelLog k]
  have haDetect (k) : 0 ≤ aDetect k := by
    dsimp only [aDetect]
    linarith only [hsourceU k, hmodelLog k]
  have hgainDetect (k) : 0 ≤ detectionGain k :=
    slicedDetectionGainLog_nonneg (degree k) (Cdetect k) _ (hpDetect k) (hpDetect k) (haDetect k)
  have hkernel (k) : 0 ≤ Pk k := by
    dsimp only [Pk]
    rw [scalarKernelLogarithmicBudget_eq]
    have := hgainDetect k
    have := hpDetect k
    positivity
  have hphysical (k) : 0 ≤ Pphysical k := by
    dsimp only [Pphysical, preparedFiniteScheduleLocalPhysical]
    have := hkernel k
    positivity
  have hphysicalX (k) : (nX : ℝ) ≤ Pphysical k := by
    dsimp only [Pphysical, preparedFiniteScheduleLocalPhysical]
    have hcount : (0 : ℝ) ≤ Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) := Nat.cast_nonneg _
    have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hcount, hm2, hkernel k, hQstride]
  have htarget (k) : 0 ≤ target k := by
    have he := coefficientErrorSpatialLog_nonneg (hphysical k)
    dsimp only [target]
    linarith only [hgainDetect k, he]
  have hactual := exists_preparedFiniteScheduleGeometry m degree Cdetect (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) nX pDetect aDetect target
    hm hdegree hB ⟨hpnum, hnum⟩ (Nat.cast_le.mpr hvars) (fun j => Nat.cast_le.mpr (hI j))
    (fun j => Nat.cast_le.mpr (hn j)) hblocks hpDetect haDetect hQstride htarget
  obtain ⟨hpRadius, hR, hD, hlogs, t, ht, hsamplers⟩ := hactual
  obtain ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hDscale, hPkScale, hscales⟩ := hsamplers hQσ
  have hW : 1 ≤ W := (physicalBadProductGap_budget _
    (show 0 ≤ gainLog + 8 by linarith only [hg]) hVlog Qgood hQgood hQexp).1
  obtain ⟨S, hFloor, hS, hgap, hGeometryAll⟩ := hscales Lmin hW hQw hWexp hPmin hLmin U b
  let σ := preparedUniformDegreeTolerance t Qσ
  have hF (s) : 0 ≤ pDetect s + 2 := by linarith only [hpDetect s]
  have hTmod (s) : 0 ≤ Tmod s :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlogs s).2.1)
      (mul_nonneg (Nat.cast_nonneg _) hQstride)
  have hLengths (s) : 0 ≤ lengthLogs s :=
    (allocatedAffineLengthLog_bounds m hD hPscale (hlogs s).2.2.1 (hlogs s).2.1
      (htarget s) (hF s) (hTmod s)).2.2.1
  have hPseed : 0 ≤ Pseed := allocatedScaleLog_nonneg
    (add_nonneg (add_nonneg (add_nonneg hPscale (Finset.sum_nonneg (fun s _ => hLengths s))) hPmin)
      (by norm_num))
  have hmaster (k) : 0 ≤ Pmaster k := by
    dsimp only [Pmaster, preparedFiniteScheduleLocalMaster]
    have hr := (hlogs k).2.2.1
    have ht := htarget k
    have hph := hphysical k
    have hu := hsourceU k
    have hm := hmodelLog k
    have hd := hpDetect k
    have hg := hgainDetect k
    change 0 ≤ Bstruct + D + pRadius + Qstride + Pphysical k +
      (sourceU k + modelLog k + pDetect k + Prho k + target k + detectionGain k + 32)
    linarith only [hB, hD, hpRadius.1, hQstride, hr, ht, hph, hu, hm, hd, hg]
  have hLate (k) : preparedUniformDegreeDirectLate (Pmaster k) Pscale
      (Pphysical k) coarseTarget (allocatedWitnessScaleLog Pseed Qw) ≤ Plate :=
    Finset.single_le_sum
      (f := fun t : K => preparedUniformDegreeDirectLate (Pmaster t) Pscale
        (Pphysical t) coarseTarget (allocatedWitnessScaleLog Pseed Qw))
      (fun t _ => (hmaster t).trans (le_max_left _ _)) (Finset.mem_univ k)
  have hcoarse (k) : detectionGain k + 32 ≤ coarseTarget := by
    exact (Finset.single_le_sum (f := fun t : K => detectionGain t + 32)
      (fun t _ => by linarith only [hgainDetect t])
      (Finset.mem_univ k)).trans (le_max_left _ _)
  have scalarAll (k) := preparedFiniteScheduleLocalScalarBounds_explicit
    m (degree k) (Cdetect k) (hdegree k)
    (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    nX (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
    Bstruct D pRadius Qstride Pscale coarseTarget (allocatedWitnessScaleLog Pseed Qw)
    (sourceU k) (modelLog k) (sliceLog k) (Prho k)
    hB hD hpRadius.1 (hsourceU k) (hmodelLog k) hQstride (hlogs k).2.2.1
    (hsliceModel k) (hcountModel k) (hPkScale k) (hcoarse k) (hLate k)
  have scalar : PreparedUniformDegreeDirectScalarBounds m 0 nX
      (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
      (sampledSupportedSlicedDetectionConstant 0 Pdetect)
      Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride (Pmaster kModel) Plate
      (detectionGain kModel) (Pphysical kModel) coarseTarget pRadius (u + 2 * p + 1)
      (modelLog kModel) (sliceLog kModel) := by
    have hstage : PreparedUniformDegreeDirectScalarBounds m (degree kModel) nX
        (Fintype.card (LayerSamplerVariables
          (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
          (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
          (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))))
        (Cdetect kModel) Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel)
        Qstride (Pmaster kModel) Plate (detectionGain kModel) (Pphysical kModel) coarseTarget pRadius
        (sourceU kModel) (modelLog kModel) (sliceLog kModel) := scalarAll kModel
    rw [hdegreeZero, hCzero, hModelSource] at hstage
    exact hstage
  have hGeometryZero : PreparedUniformDegreeGeometryAt («G» := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S 0
      (sampledSupportedSlicedDetectionConstant 0 Pdetect) nX
      Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride
      (allocatedModelTestLog (u + 2 * p + 1) (modelLog kModel)) pRadius
      (2 * (u + 2 * p + 1) + 4 * modelLog kModel + 7) (detectionGain kModel) := by
    have hstage : PreparedUniformDegreeGeometryAt
        (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
        U b S (degree kModel) (Cdetect kModel) nX
        Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride
        (pDetect kModel) pRadius (aDetect kModel) (detectionGain kModel) := hGeometryAll kModel
    have hpd : pDetect kModel = allocatedModelTestLog (u + 2 * p + 1) (modelLog kModel) := by
      change allocatedModelTestLog (sourceU kModel) (modelLog kModel) = _
      rw [hModelSource]
    have had : aDetect kModel = 2 * (u + 2 * p + 1) + 4 * modelLog kModel + 7 := by
      change 2 * sourceU kModel + 4 * modelLog kModel + 7 = _
      rw [hModelSource]
    rw [hdegreeZero, hCzero, hpd, had] at hstage
    exact hstage
  have hWitnessLate : allocatedWitnessScaleLog Pseed Qw ≤ Plate :=
    (preparedUniformDegreeDirectLate_extra (Pmaster kModel) Pscale
      (Pphysical kModel) coarseTarget (allocatedWitnessScaleLog Pseed Qw)).trans (hLate kModel)
  have hGainMaster : gainLog + (nX : ℝ) + 8 ≤ Pmaster kModel := by
    have hr := (hlogs kModel).2.2.1
    change gainLog + (nX : ℝ) + 8 ≤ Bstruct + D + pRadius + Qstride + Pphysical kModel +
      (sourceU kModel + modelLog kModel + pDetect kModel + Prho kModel + target kModel + detectionGain kModel + 32)
    linarith only [hgChart, hD, hpRadius.1, hQstride, hphysicalX kModel,
      hsourceU kModel, hmodelLog kModel, hpDetect kModel, hr, htarget kModel, hgainDetect kModel]
  refine ⟨(fun j => (hR j).1), σ, hσ, S, hpRadius.1,
    (fun j => (hR j).2), hσone, hσexp, hσinv, hFloor, hS, hgap, hGeometryAll, scalarAll, ?_, ?_, ?_, ?_⟩
  · intro k hconstant
    exact preparedFiniteScheduleGeometryDirectSource
      (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
      (U := U) (basis := b) (S := S) (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
      (selection := enlargedPreparedCommonCanonicalSelection m
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
      (stride := stride) (N := N) (Pdetect := Pdetect) (sourceU := sourceU k)
      (pModel := modelLog k) (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
      (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ)
      (Cdetect k) hconstant (hdegree k)
      Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
      (detectionGain k) (Pphysical k) coarseTarget pRadius (scalarAll k) (hGeometryAll k)
      (fun j => (hR j).2.1) (fun j => (hR j).2.2) (fun _ => hσone)
      (hS.trans (Real.exp_le_exp.mpr hWitnessLate))
      (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
      (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
      (enlargedPreparedCommonKernel_analytic_capacity m
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
  · intro k hzero hconstant
    exact preparedFiniteScheduleGeometryModel
      (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
      (U := U) (basis := b) (S := S) (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
      (selection := enlargedPreparedCommonCanonicalSelection m
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
      (stride := stride) (N := N) (Pdetect := Pdetect) (sourceU := sourceU k)
      (pModel := modelLog k) (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
      (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := μrows)
      (degree k) (Cdetect k) hzero hconstant
      Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
      (detectionGain k) (Pphysical k) coarseTarget pRadius (scalarAll k) (hGeometryAll k)
      (fun j => (hR j).2.1) (fun j => (hR j).2.2) (fun _ => hσone)
      (hS.trans (Real.exp_le_exp.mpr hWitnessLate))
      (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m) ⟨j, Sum.inr i⟩)
      (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m) ⟨j, Sum.inr i⟩)
      (enlargedPreparedCommonKernel_analytic_capacity m
        (modularInitialBlockCount m (nX + m * M)) 0 (Nat.zero_le m))
  · intro k hconstant
    exact preparedFiniteScheduleDegreeGeometryModel
      (B := EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))
      (U := U) (basis := b) (S := S) (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
      (selection := enlargedPreparedCommonCanonicalSelection m
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
      (stride := stride) (N := N) (Pdetect := Pdetect) (sourceU := sourceU k)
      (pModel := modelLog k) (pSlice := sliceLog k) (Vtail := Vtail) (τ := τ)
      (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ)
      (Cdetect k) hconstant (hdegree k)
      Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
      (detectionGain k) (Pphysical k) coarseTarget pRadius (scalarAll k) (hGeometryAll k)
      (fun j => (hR j).2.1) (fun j => (hR j).2.2) (fun _ => hσone)
      (hS.trans (Real.exp_le_exp.mpr hWitnessLate))
      (fun j i => enlargedPreparedCommonSamplerBlock_positiveModerate prep
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
      (fun j i => enlargedPreparedCommonSamplerBlock_uniform prep
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k) ⟨j, Sum.inr i⟩)
      (enlargedPreparedCommonKernel_analytic_capacity m
        (modularInitialBlockCount m (nX + m * M)) (degree k) (hdegree k))
  · exact preparedUniformDegreeProductiveSource
      (prep := prep) (U := U) (b := b) (S := S) (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
      (stride := stride) (N := N) (Pdetect := Pdetect) (pModel := modelLog kModel) (pSlice := sliceLog kModel)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (Q := Q) (hb := hb) (o := o) (bW := bW) (ν := ν) (μ := μ) (μrows := μrows)
      Bstruct Pscale D (target kModel) (Pk kModel) (Prho kModel) Qstride (Pmaster kModel) Plate (detectionGain kModel)
      (Pphysical kModel) coarseTarget pRadius scalar hGeometryZero
      (fun j => (hR j).2.1) (fun j => (hR j).2.2)
      hu hp hSliceLog hCtail hForecastCap hForecastCapP
      Qgood hm hnX hCoord hpRadius.1 hPseed hQw hVlog hg hQgood hQexp
      hWitnessLate hgain hB hnChart hgChart hGainMaster rfl hS hgap

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedFiniteScheduleUniversalDegreeModel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

section ActualData

variable {m nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable (N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
variable {Path : Type} [Fintype Path] [MeasurableSpace Path] [MeasurableSingletonClass Path]
variable (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
variable (hbox : (integerBox N).Nonempty)
variable (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U → FiniteProbabilityWeights Path)
variable (hweight : ∀ z, Measurable (fun center => (law center).weight z))
local notation "Sites" => integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S))

theorem preparedFiniteScheduleDegreeModelsAtLaw_actualData
    (physical : Path → integerBox (Sum.elim (fun _ : G => S.value)
      (allocatedPrincipalSides B U b S)) → integerBox N)
    (degree : ℕ) (u p cap sliceLog testLog budget E : ℝ)
    (hModel : PreparedFiniteScheduleDegreeModelsAtLaw B U b S N Pdetect μ poly hbox law hweight
      physical degree u p cap sliceLog testLog budget E)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)]
    [∀ z j, LieAlgebra ℚ (Ldetect z j)] {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
    (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) degree (dims z j))
    (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset Sites)
    (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (stepdetect : ∀ z, Tests z → ℕ)
    (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < stepdetect z j)
    (hSlices : ∀ z j, (slices z j).image Subtype.val =
      commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j))
    (hDense : ∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) sliceLog
      ((slices z j).image Subtype.val))
    (hnum : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) testLog)
    (hcomplex : ∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) testLog))
    (hcap : ∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1)
    {Forecast : Type} [Nonempty Forecast] {Pnative massLog capLog Edata : ℝ}
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (hNative : 0 ≤ Pnative)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hCap : Real.exp capLog ≤ cap)
    (hPrecision : actualForecastDataModelRequired budget Pnative massLog u p ≤ E)
    {Branch : Type} [Fintype Branch]
    (input : Branch → integerBox N → ℂ)
    (hinput : ∀ branch v, ‖input branch v‖ ≤ Real.exp p) :
    let tests : ∀ z, Tests z → Sites → ℂ := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) t.val))
    let commonBudget := max budget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : Fin nX → ℕ) degree commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm : (integerBox N → ℂ) → ℝ := sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests
    let selectedLocal : (integerBox N → ℂ) →
      (CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) → Prop :=
      fun (err : integerBox N → ℂ)
      (errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) =>
      ∀ center z, ∃ j, errLocal (center, z) =
        𝔼 t ∈ slices z j, err (physical z t) * tests z j t
    ∃ models : Branch → CenteredForecastModel (integerBox N),
      ∀ branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        native (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) (fun f => (data f).target)
        localSeminorm selectedLocal (input branch) (Real.exp (Qmodel + 2))
        (Real.exp (-u)) (Real.exp (2 * Qmodel + 2 * u + 4 * p + 34)) (models branch) :=
  hModel Ddetect Vdetect slices cdetect stepdetect Hdetect
    hstep hSlices hDense hnum hcomplex hcap (fun f => (data f).target)
    hNative (le_max_left _ _) hPrecision
    (fun f => (data f).Term) (fun f => (data f).coefficient)
    (fun f => (data f).centerConstant) (fun f => (data f).twists)
    (fun f => (data f).mass.trans (Real.exp_le_exp.mpr (le_max_right _ _)))
    (fun f v => ((data f).approximation v).trans
      (Real.exp_le_exp.mpr (neg_le_neg hAccuracy)))
    (fun f v => ((data f).cap v).trans hCap) input hinput

end ActualData

set_option maxHeartbeats 1800000 in
theorem exists_preparedFiniteScheduleActualDegreeModelFamily
    {m nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [IsProbabilityMeasure μ]
    {Path : Type} [Fintype Path] [MeasurableSpace Path] [MeasurableSingletonClass Path]
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (hbox : (integerBox N).Nonempty)
    (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U → FiniteProbabilityWeights Path)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Path → integerBox (Sum.elim (fun _ : G => S.value)
      (allocatedPrincipalSides B U b S)) → integerBox N)
    {Stage : Type} {Branch : Stage → Type} [∀ k, Fintype (Branch k)]
    (degree : Stage → ℕ) (u p cap sliceLog testLog budget E : Stage → ℝ)
    (hModel : ∀ k, PreparedFiniteScheduleDegreeModelsAtLaw B U b S N Pdetect μ poly hbox law hweight
      physical (degree k) (u k) (p k) (cap k) (sliceLog k) (testLog k) (budget k) (E k))
    {Tests : Stage → Path → Type} [∀ k z, Nonempty (Tests k z)]
    {Ldetect : ∀ k z, Tests k z → Type} [∀ k z j, LieRing (Ldetect k z j)]
    [∀ k z j, LieAlgebra ℚ (Ldetect k z j)] {dims : ∀ k z, Tests k z → ℕ}
    [∀ k z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, T2Space (ℝ ⊗[ℚ] Ldetect k z j)]
    (Ddetect : ∀ k z j, RationalFilteredNilmanifold (Ldetect k z j) (degree k) (dims k z j))
    (Vdetect : ∀ k z j, (Ddetect k z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ k z, Tests k z → Finset (integerBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S))))
    (cdetect : ∀ k z, Tests k z → LayerSamplerVariables G I n B → ℤ)
    (stepdetect : ∀ k z, Tests k z → ℕ)
    (Hdetect : ∀ k z, Tests k z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ k z j, 0 < stepdetect k z j)
    (hSlices : ∀ k z j, (slices k z j).image Subtype.val =
      commonStrideBox (cdetect k z j) (stepdetect k z j) (Hdetect k z j))
    (hDense : ∀ k z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) (sliceLog k)
      ((slices k z j).image Subtype.val))
    (hnum : ∀ k, (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k))
    (hcomplex : ∀ k z j, (Vdetect k z j).ComplexityLE
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k)))
    (hcap : ∀ k z j, ((Vdetect k z j).normBound : ℝ) ≤ 1)
    {Forecast : Stage → Type} [∀ k, Nonempty (Forecast k)]
    (Pnative massLog capLog Edata : Stage → ℝ)
    (data : ∀ k, Forecast k → ActualForecastData N poly (Pnative k) (massLog k) (capLog k) (Edata k))
    (hNative : ∀ k, 0 ≤ Pnative k)
    (hAccuracy : ∀ k, 2 * u k + 4 * p k + 12 ≤ Edata k)
    (hCap : ∀ k, Real.exp (capLog k) ≤ cap k)
    (hPrecision : ∀ k, actualForecastDataModelRequired (budget k) (Pnative k) (massLog k)
      (u k) (p k) ≤ E k)
    (input : ∀ k, Branch k → integerBox N → ℂ)
    (hinput : ∀ k branch v, ‖input k branch v‖ ≤ Real.exp (p k)) :
    let tests : ∀ k z, Tests k z → integerBox
        (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) → ℂ :=
      fun k z j t => star ((Vdetect k z j).eval
        (commonStrideIndex (cdetect k z j) (stepdetect k z j) t.val))
    let commonBudget := fun k => max (budget k) (3 * Pnative k + 3)
    let Qmodel := fun k => max (commonBudget k) (2 * u k + 4 * p k + max 0 (massLog k) + 20)
    let native := fun k => twistedNativeSampleFunctions (1 : Fin nX → ℕ) (degree k) (commonBudget k)
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp (commonBudget k)) (Real.exp (commonBudget k))
        ⟨Real.exp (commonBudget k), Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm : Stage → (integerBox N → ℂ) → ℝ := fun k =>
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical (slices k) (tests k)
    let selectedLocal : Stage → (integerBox N → ℂ) →
        (CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) → Prop :=
      fun k err errLocal => ∀ center z, ∃ j, errLocal (center, z) =
        𝔼 t ∈ slices k z j, err (physical z t) * tests k z j t
    ∃ models : ∀ k, Branch k → CenteredForecastModel (integerBox N),
      (∀ k branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        (native k) (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox)
        (fun f => (data k f).target) (localSeminorm k) (selectedLocal k) (input k branch)
        (Real.exp (Qmodel k + 2)) (Real.exp (-u k))
        (Real.exp (2 * Qmodel k + 2 * u k + 4 * p k + 34)) (models k branch)) ∧
      (∀ k branch, sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
        physical (slices k) (tests k) (models k branch).residual ≤ Real.exp (-u k)) := by
  classical
  intro tests commonBudget Qmodel native localSeminorm selectedLocal
  have hstage (k : Stage) :
      ∃ models : Branch k → CenteredForecastModel (integerBox N),
        ∀ branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
          (native k) (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox)
          (fun f => (data k f).target) (localSeminorm k) (selectedLocal k) (input k branch)
          (Real.exp (Qmodel k + 2)) (Real.exp (-u k))
          (Real.exp (2 * Qmodel k + 2 * u k + 4 * p k + 34)) (models branch) := by
    exact preparedFiniteScheduleDegreeModelsAtLaw_actualData
      (B := B) (U := U) (b := b) (S := S)
      N Pdetect μ poly hbox law hweight physical
      (degree k) (u k) (p k) (cap k) (sliceLog k) (testLog k) (budget k) (E k) (hModel k)
      (Ddetect k) (Vdetect k) (slices k) (cdetect k) (stepdetect k) (Hdetect k)
      (hstep k) (hSlices k) (hDense k) (hnum k) (hcomplex k) (hcap k)
      (data k) (hNative k) (hAccuracy k) (hCap k) (hPrecision k) (input k) (hinput k)
  choose models hmodels using hstage
  exact ⟨models, hmodels, fun k branch => (hmodels k branch).2.2.2.1⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

noncomputable section

attribute [local irreducible] preparedSamplerTransverse preparedCommonBlockCount RankPreparationLayer.rank
attribute [local irreducible] PreparedFiniteScheduleDegreeModelsAtLaw integerBox allocatedPrincipalSides

variable
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
    (bW : ∀ j, Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    [IsProbabilityMeasure μ]
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (hgood : PreparedCenteredShortForecastGoodConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law)
    (hproductive : PreparedCenteredForecastProductiveConclusion (nX := nX) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S
      hb o hR hσ μ poly hm N width bases gainLog law)
    (htest : ∀ x, |test x| ≤ 1) (hgain : Real.exp (-gainLog) ≤ gain)
    (hmean : gain ≤ 𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ)))

local instance (j : Fin m) : DecidableEq (PreparedSamplerContinuous prep j) := Classical.decEq _
local instance (a : LayerSamplerAxis (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)) :
    DecidableEq (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)) a) :=
  Classical.decEq _

variable
    (Pdetect : Polynomial ℕ) (hbox : (integerBox N).Nonempty)
    (physical : (bases × rectangularWeightIndices 0 width 1) → integerBox (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value)
      (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)) → integerBox N)
variable
    {Stage : Type} [Fintype Stage] {Branch : Stage → Type} [∀ k, Fintype (Branch k)]
    (degree : Stage → ℕ) (u p cap sliceLog testLog budget E : Stage → ℝ)
variable
    (hModel : ∀ k : Stage, PreparedFiniteScheduleDegreeModelsAtLaw
      (m := m) (nX := nX) (R := R) (σ := σ)
      (Path := bases × rectangularWeightIndices 0 width 1) (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N Pdetect μ poly hbox law hweight
      physical (degree k) (u k) (p k) (cap k) (sliceLog k) (testLog k) (budget k) (E k))
variable
    {Tests : Stage → (bases × rectangularWeightIndices 0 width 1) → Type} [∀ k z, Nonempty (Tests k z)]
    {Ldetect : ∀ k z, Tests k z → Type} [∀ k z j, LieRing (Ldetect k z j)]
    [∀ k z j, LieAlgebra ℚ (Ldetect k z j)] {dims : ∀ k z, Tests k z → ℕ}
    [∀ k z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect k z j)]
    [∀ k z j, T2Space (ℝ ⊗[ℚ] Ldetect k z j)]
variable
    (Ddetect : ∀ k z j, RationalFilteredNilmanifold (Ldetect k z j) (degree k) (dims k z j))
    (Vdetect : ∀ k z j, (Ddetect k z j).Niltest (fun _ : LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) => 1))
variable
    (slices : ∀ k z, Tests k z → Finset (integerBox
      (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value) (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S))))
    (cdetect : ∀ k z, Tests k z → LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ)
    (stepdetect : ∀ k z, Tests k z → ℕ)
    (Hdetect : ∀ k z, Tests k z → LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℕ)
variable
    (hstep : ∀ k z j, 0 < stepdetect k z j)
    (hSlices : ∀ k z j, (slices k z j).image Subtype.val =
      commonStrideBox (cdetect k z j) (stepdetect k z j) (Hdetect k z j))
    (hDense : ∀ k z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value) (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)) (sliceLog k)
      ((slices k z j).image Subtype.val))
variable
    (hnum : ∀ k, (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k))
    (hcomplex : ∀ k z j, (Vdetect k z j).ComplexityLE
      (Pdetect.eval₂ (Nat.castRingHom ℝ) (testLog k)))
    (hcap : ∀ k z j, ((Vdetect k z j).normBound : ℝ) ≤ 1)
variable
    {Forecast : Stage → Type} [∀ k, Nonempty (Forecast k)]
    (Pnative massLog capLog Edata : Stage → ℝ)
    (data : ∀ k, Forecast k → ActualForecastData N poly (Pnative k) (massLog k) (capLog k) (Edata k))
variable
    (hNative : ∀ k, 0 ≤ Pnative k)
    (hAccuracy : ∀ k, 2 * u k + 4 * p k + 12 ≤ Edata k)
    (hCap : ∀ k, Real.exp (capLog k) ≤ cap k)
    (hPrecision : ∀ k, actualForecastDataModelRequired (budget k) (Pnative k) (massLog k)
      (u k) (p k) ≤ E k)
variable
    (input : ∀ k, Branch k → integerBox N → ℂ)
    (hinput : ∀ k branch v, ‖input k branch v‖ ≤ Real.exp (p k))
variable
    (Bbranch Eres : Stage → ℝ) (stageLog : ℝ)
    (hBranch : ∀ k, (Fintype.card (Branch k) : ℝ) ≤ Real.exp (Bbranch k))
    (hStageCount : (Fintype.card Stage : ℝ) + 1 ≤ Real.exp stageLog)
    (hErrorBudget : ∀ k, Bbranch k + gainLog + Eres k + stageLog + 6 ≤ u k)

include hgood hproductive htest hgain hmean hModel hstep hSlices hDense hnum hcomplex hcap
  hNative hAccuracy hCap hPrecision hinput hBranch hStageCount hErrorBudget in

theorem exists_preparedFiniteScheduleActualDegreeProductiveGood :
    let tests : ∀ k z, Tests k z → integerBox
        (Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value) (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)) → ℂ :=
      fun k z j t => star ((Vdetect k z j).eval
        (commonStrideIndex (cdetect k z j) (stepdetect k z j) t.val))
    let commonBudget := fun k => max (budget k) (3 * Pnative k + 3)
    let Qmodel := fun k => max (commonBudget k) (2 * u k + 4 * p k + max 0 (massLog k) + 20)
    let native := fun k => twistedNativeSampleFunctions (1 : Fin nX → ℕ) (degree k) (commonBudget k)
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, (fun j : Fin m => RankPreparationLayer.Coord (prep j)) j)
        (Real.exp (commonBudget k)) (Real.exp (commonBudget k))
        ⟨Real.exp (commonBudget k), Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm : Stage → (integerBox N → ℂ) → ℝ := fun k =>
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical (slices k) (tests k)
    let selectedLocal : Stage → (integerBox N → ℂ) →
        (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U × (bases × rectangularWeightIndices 0 width 1) → ℂ) → Prop :=
      fun k err errLocal => ∀ center z, ∃ j, errLocal (center, z) =
        𝔼 t ∈ slices k z j, err (physical z t) * tests k z j t
    ∃ models : ∀ k, Branch k → CenteredForecastModel (integerBox N),
      (∀ k branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        (native k) (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox)
        (fun f => (data k f).target) (localSeminorm k) (selectedLocal k) (input k branch)
        (Real.exp (Qmodel k + 2)) (Real.exp (-u k))
        (Real.exp (2 * Qmodel k + 2 * u k + 4 * p k + 34)) (models k branch)) ∧
      PreparedCenteredStagedModelProductiveGoodConclusion (m := m) (nX := nX) (M := M)
        prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
        physical slices tests models Eres := by
  classical
  intro tests commonBudget Qmodel native localSeminorm selectedLocal
  obtain ⟨models, hmodels, hlocal⟩ := exists_preparedFiniteScheduleActualDegreeModelFamily
    (m := m) (nX := nX) (R := R) (σ := σ)
    (Path := bases × rectangularWeightIndices 0 width 1)
    (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
    (J := fun j : Fin m => RankPreparationLayer.Coord (prep j))
    (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N Pdetect μ poly hbox law hweight physical
    degree u p cap sliceLog testLog budget E hModel
    Ddetect Vdetect slices cdetect stepdetect Hdetect
    hstep hSlices hDense hnum hcomplex hcap
    Pnative massLog capLog Edata data hNative hAccuracy hCap hPrecision input hinput
  refine ⟨models, hmodels, ?_⟩
  let sides := Sum.elim (fun _ : (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) => S.value) (allocatedPrincipalSides (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S)
  let Sites := integerBox sides
  let : Nonempty Sites := by
    have hpos (k : LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : 0 < sides k := by
      cases k with
      | inl g => exact S.positive
      | inr a => exact allocatedPrincipalSides_pos (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S a
    let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
    exact (integerBox_nonempty sides).to_subtype
  have hsliceBounds (k) := preparedCenteredForecast_slice_family_bounds (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S
    (slices k) (hDense k)
  have htests (k) (z) (j) (t : Sites) : ‖tests k z j t‖ ≤ 1 :=
    preparedCenteredForecast_niltest_star_eval_bound (Vdetect k z j) (hcap k z j)
      (commonStrideIndex (cdetect k z j) (stepdetect k z j) t.val)
  exact preparedCenteredStagedModelProductiveGood (m := m) (nX := nX) (M := M)
    prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test
    hweight hgood hproductive htest hgain hmean physical slices tests
    (fun k => (hsliceBounds k).1) (fun k => (hsliceBounds k).2) htests
    models u Bbranch Eres hlocal hBranch hStageCount hErrorBudget

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable (N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
variable {Path : Type} [Fintype Path] [MeasurableSpace Path] [MeasurableSingletonClass Path]
variable (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
variable (hbox : (integerBox N).Nonempty)
variable (law : CoefficientTorus (K := LayerSamplerVariables G I n B) U → FiniteProbabilityWeights Path)
variable (hweight : ∀ z, Measurable (fun center => (law center).weight z))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "Sites" => integerBox sides

theorem preparedFiniteScheduleDegreeModelsAtLaw_universal_actualData
    (physical : Path → Sites → integerBox N)
    (degree : ℕ) (u p cap sliceLog testLog budget E : ℝ)
    (hModel : PreparedFiniteScheduleDegreeModelsAtLaw B U b S N Pdetect μ poly hbox law hweight
      physical degree u p cap sliceLog testLog budget E)
    {L : Type} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L degree d)
    (hSides : ∀ i, 0 < sides i) (hSliceLog : 0 ≤ sliceLog)
    (hDetectorBudget : 1 ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) testLog)
    (hGeometry : D.GeometryComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) testLog))
    (hnum : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) testLog)
    {Forecast : Type} [Nonempty Forecast] {Pnative massLog capLog Edata : ℝ}
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (hNative : 0 ≤ Pnative)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hCap : Real.exp capLog ≤ cap)
    (hPrecision : actualForecastDataModelRequired budget Pnative massLog u p ≤ E)
    {Branch : Type} [Fintype Branch]
    (input : Branch → integerBox N → ℂ)
    (hinput : ∀ branch v, ‖input branch v‖ ≤ Real.exp p) :
    let Packet := LocalMajorSliceTest D sides sliceLog (Pdetect.eval₂ (Nat.castRingHom ℝ) testLog)
    let commonBudget := max budget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : Fin nX → ℕ) degree commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    let localSeminorm : (integerBox N → ℂ) → ℝ :=
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical
        (fun _ (j : Packet) => j.slice.subtypeSites)
        (fun _ (j : Packet) t => j.weight t.val)
    let selectedLocal : (integerBox N → ℂ) →
      (CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ) → Prop :=
      fun err errLocal => ∀ center z, ∃ j : Packet, errLocal (center, z) =
        𝔼 t ∈ j.slice.subtypeSites, err (physical z t) * j.weight t.val
    ∃ models : Branch → CenteredForecastModel (integerBox N),
      ∀ branch, CenteredForecastModelBounds (centeredFiniteProbabilityMeasure μ law)
        native (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox) (fun f => (data f).target)
        localSeminorm selectedLocal (input branch) (Real.exp (Qmodel + 2))
        (Real.exp (-u)) (Real.exp (2 * Qmodel + 2 * u + 4 * p + 34)) (models branch) := by
  classical
  intro Packet commonBudget Qmodel native localSeminorm selectedLocal
  let : Nonempty Packet := LocalMajorSliceTest.nonempty D sides hSides sliceLog
    (Pdetect.eval₂ (Nat.castRingHom ℝ) testLog) hSliceLog hDetectorBudget hGeometry
  exact preparedFiniteScheduleDegreeModelsAtLaw_actualData
    (B := B) (U := U) (b := b) (S := S)
    N Pdetect μ poly hbox law hweight physical degree u p cap sliceLog testLog budget E hModel
    (Tests := fun _ => Packet) (Ldetect := fun _ _ => L) (dims := fun _ _ => d)
    (fun _ _ => D) (fun _ j => j.test) (fun _ j => j.slice.subtypeSites)
    (fun _ j i => (j.slice.start i : ℤ)) (fun _ j => j.stride) (fun _ j => j.slice.length)
    (fun _ j => j.stride_pos)
    (fun _ j => j.slice.subtypeSites_image_val.trans j.slice.integerPoints_eq_commonStrideBox)
    (fun _ j => j.slice.subtypeSites_dense j.dense) hnum
    (fun _ j => j.complexity) (fun _ j => j.norm)
    data hNative hAccuracy hCap hPrecision input hinput

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedZeroLayerDegreeScalarConclusion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal TensorProduct Classical

namespace PolynomialPatch

variable {V : Type*} {s d : ℕ} (P : PolynomialPatch V s d)
  [Fintype (PolynomialShearIndex P.weight)]
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]

structure ExternalObservableRegularity (M : ℝ≥0) (p : ℝ) : Prop where
  geometry : (polynomialShearNilmanifold P.weight s P.weight_le).GeometryComplexityLE p
  lip_bound : (P.shearObservableLipBound M : ℝ) ≤ Real.exp p
  lipschitz :
    letI : MetricSpace
      ((polynomialShearFiltration P.weight s P.weight_le).realification.Group ⧸
        polynomialShearRealLattice s P.weight_le) :=
      (polynomialShearNilmanifold P.weight s P.weight_le).metricSpace
    LipschitzWith (P.shearObservableLipBound M) (fun y => (P.shearObservable y : ℂ))
  positive : ∀ y, (P.shearObservable y : ℂ).im = 0 ∧
    0 ≤ (P.shearObservable y : ℂ).re ∧ (P.shearObservable y : ℂ).re ≤ 1

theorem externalObservableRegularity_of_niltest_complexity
    (M : ℝ≥0) (hP : ∀ i, realPolynomialMass (P.form.center i) ≤ M)
    {p : ℝ} (h : (P.shearNiltest M hP).ComplexityLE p) :
    P.ExternalObservableRegularity M p := by
  refine ⟨h.1, ?_, (P.shearNiltest M hP).lipschitz, ?_⟩
  · have hbound := RationalFilteredNilmanifold.Niltest.observable_budget h
    change 2 + 1 + (P.shearObservableLipBound M : ℝ) ≤ Real.exp p at hbound
    linarith
  · exact P.shearNiltest_unitInterval M hP

theorem ExternalObservableRegularity.mono {M : ℝ≥0} {p q : ℝ}
    (h : P.ExternalObservableRegularity M p) (hpq : p ≤ q) :
    P.ExternalObservableRegularity M q where
  geometry := RationalFilteredNilmanifold.GeometryComplexityLE.mono _ h.geometry hpq
  lip_bound := h.lip_bound.trans (Real.exp_le_exp.mpr hpq)
  lipschitz := h.lipschitz
  positive := h.positive

omit [Fintype (PolynomialShearIndex P.weight)]
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
  [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)] in

theorem shearObservable_memberNets {X : Type*} [Fintype X]
    (N : X → ℕ) (hN : ∀ x, 0 < N x) {p : ℝ} (hp : 0 ≤ p) (e : ℕ) :
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖(fun (_ : X → ℤ) y => (P.shearObservable y : ℂ)) x y -
            (fun (_ : X → ℤ) y => (P.shearObservable y : ℂ)) (oc i).val y‖ ≤ η :=
  constantObservable_integerBox_memberNets N hN
    (fun y => (P.shearObservable y : ℂ)) hp e

end PolynomialPatch

theorem exists_polynomialPatch_external_observable_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {V : Type*} {d : ℕ} (P : PolynomialPatch V s d)
      [Fintype (PolynomialShearIndex P.weight)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra P.weight ℚ)]
      (p : ℝ) (hp : 0 ≤ p), (d : ℝ) ≤ p →
      (∀ i, realPolynomialMass (P.form.center i) ≤ p) →
      (P.kernel.lip : ℝ) ≤ Real.exp p →
      P.ExternalObservableRegularity ⟨p, hp⟩ ((p + 2) ^ C) := by
  obtain ⟨C, hC, hbudget⟩ := exists_mass_bounded_patch_niltest_budget s
  refine ⟨C, hC, ?_⟩
  intro V d P _ _ _ _ _ p hp hd hcenters hLip
  let M : ℝ≥0 := ⟨p, hp⟩
  have hM : ∀ i, realPolynomialMass (P.form.center i) ≤ M := hcenters
  exact P.externalObservableRegularity_of_niltest_complexity M hM
    (hbudget P M hM p hp hd le_rfl hLip)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

def DegreeGlobalizationAt (weight : (X → ℤ) → ℂ)
    (degree netExponent : ℕ) (p outputCost : ℝ) : Prop :=
  ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {d f : ℕ} (D : RationalFilteredNilmanifold L degree d)
    (Fmark : RationalFilteredNilmanifold M degree f) (φ : L →ₗ⁅ℚ⁆ M),
    (∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j) →
    (∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
    D.GeometryComplexityLE p → Fmark.GeometryComplexityLE p →
    (∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p) →
    ∀ (marked : Fmark.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
      (observable : (X → ℤ) → D.Space → ℂ) (ℓ : ℝ≥0),
    (ℓ : ℝ) ≤ Real.exp p →
    (∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x)) →
    (∀ x y, (observable x y).im = 0 ∧ 0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1) →
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + netExponent) ^ netExponent) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η) →
    (∀ x, ‖weight x‖ ≤ Real.exp p) →
    ∀ P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight p (Real.exp (-p)) (Real.exp (-p)),
    Nonempty (P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost)))

theorem degreeGlobalizationAt_zero (weight : (X → ℤ) → ℂ)
    (netExponent : ℕ) (p : ℝ) : A.DegreeGlobalizationAt (E := E) weight 0 netExponent p p := by
  intro L M _ _ _ _ _ _ _ _ d f D Fmark φ hφ hsurj hD hF hmap
    marked observable ℓ hℓ hLip hpositive hnet hweight P
  exact P.conclusion_stepZero A D Fmark.filtration φ marked observable weight

theorem DegreeGlobalizationAt.mono_output
    {weight : (X → ℤ) → ℂ} {degree netExponent : ℕ} {p outputCost largerCost : ℝ}
    (rule : A.DegreeGlobalizationAt (E := E) weight degree netExponent p outputCost)
    (hcost : outputCost ≤ largerCost) :
    A.DegreeGlobalizationAt (E := E) weight degree netExponent p largerCost := by
  intro L M _ _ _ _ _ _ _ _ d f D Fmark φ hφ hsurj hD hF hmap
    marked observable ℓ hℓ hLip hpositive hnet hweight P
  obtain ⟨out⟩ := rule D Fmark φ hφ hsurj hD hF hmap marked observable ℓ
    hℓ hLip hpositive hnet hweight P
  exact ⟨out.mono hcost (Real.exp_le_exp.mpr (neg_le_neg hcost))
    (Real.exp_le_exp.mpr (neg_le_neg hcost))⟩

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

theorem DegreeGlobalizationAt.mono_input
    {weight : (X → ℤ) → ℂ} {degree netExponent : ℕ} {p q outputCost : ℝ}
    (rule : A.DegreeGlobalizationAt (E := E) weight degree netExponent q outputCost)
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    A.DegreeGlobalizationAt (E := E) weight degree netExponent p outputCost := by
  intro L M _ _ _ _ _ _ _ _ d f D Fmark φ hφ hsurj hD hF hmap
    marked observable ℓ hℓ hLip hpositive hnet hweight P
  have hexp : Real.exp p ≤ Real.exp q := Real.exp_le_exp.mpr hpq
  have hneg : Real.exp (-q) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (neg_le_neg hpq)
  let ref := P.budgetRefinement hpq hneg hneg
  have hnet' : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((q + Real.log (1 / η) + netExponent) ^ netExponent) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η := by
    intro η hη hηone
    obtain ⟨n, hn, oc, hoc⟩ := hnet η hη hηone
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr hηone)
    refine ⟨n, hn.trans (Real.exp_le_exp.mpr ?_), oc, hoc⟩
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hpq]) netExponent
  obtain ⟨out⟩ := rule D Fmark φ hφ hsurj
    (RationalFilteredNilmanifold.GeometryComplexityLE.mono D hD hpq)
    (RationalFilteredNilmanifold.GeometryComplexityLE.mono Fmark hF hpq)
    (fun i j => (hmap i j).trans hpq) marked observable ℓ (hℓ.trans hexp)
    hLip hpositive hnet' (fun x => (hweight x).trans hexp) ref.problem
  exact ⟨ref.conclusion out⟩

theorem DegreeGlobalizationAt.mono_netExponent
    {weight : (X → ℤ) → ℂ} {degree netExponent largerExponent : ℕ} {p outputCost : ℝ}
    (rule : A.DegreeGlobalizationAt (E := E) weight degree largerExponent p outputCost)
    (hp : 1 ≤ p) (hnetExponent : netExponent ≤ largerExponent) :
    A.DegreeGlobalizationAt (E := E) weight degree netExponent p outputCost := by
  intro L M _ _ _ _ _ _ _ _ d f D Fmark φ hφ hsurj hD hF hmap
    marked observable ℓ hℓ hLip hpositive hnet hweight P
  apply rule D Fmark φ hφ hsurj hD hF hmap marked observable ℓ hℓ hLip hpositive
    _ hweight P
  intro η hη hηone
  obtain ⟨n, hn, oc, hoc⟩ := hnet η hη hηone
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr hηone)
  refine ⟨n, hn.trans (Real.exp_le_exp.mpr ?_), oc, hoc⟩
  apply (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (Nat.cast_le.mpr hnetExponent)) netExponent).trans
  exact pow_le_pow_right₀ (by have h := Nat.cast_nonneg (α := ℝ) largerExponent; linarith)
    hnetExponent

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {V : Type*} {s d : ℕ} (patch : PolynomialPatch V s d)
    [Fintype (PolynomialShearIndex patch.weight)]
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
    [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
    {f : (X → ℤ) → ℝ} {lam cost mass score : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le)
      (RationalTorus.trivialFiltration s) 0 1
      (fun _ y => (patch.shearObservable y : ℂ))
      (fun x => ((f x - lam : ℝ) : ℂ)) cost mass score)

theorem conclusion_of_shearDegreeGlobalization
    {M : ℝ≥0} {p outputCost : ℝ} {netExponent : ℕ}
    (hregularity : patch.ExternalObservableRegularity M p)
    (hp : 0 ≤ p) (hcost : cost ≤ p)
    (hmass : Real.exp (-p) ≤ mass) (hscore : Real.exp (-p) ≤ score)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (rule : A.DegreeGlobalizationAt (E := E)
      (fun x => ((f x - lam : ℝ) : ℂ)) s netExponent p outputCost) :
    Nonempty (P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  let refinement := P.budgetRefinement hcost hmass hscore
  have hweight (x : X → ℤ) : ‖((f x - lam : ℝ) : ℂ)‖ ≤ Real.exp p := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [(hf x).1, hlam.2],
      by linarith [(hf x).2, hlam.1]⟩).trans (Real.one_le_exp hp)
  obtain ⟨out⟩ := rule
    (polynomialShearNilmanifold patch.weight s patch.weight_le)
    (RationalTorus.trivialNilmanifold s) 0
    (fun _ _ _ => Submodule.zero_mem _)
    (fun j y _ => ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩)
    hregularity.geometry (RationalTorus.trivialNilmanifold_geometry s hp)
    (fun _ j => Fin.elim0 j) 1 (fun _ y => (patch.shearObservable y : ℂ))
    (patch.shearObservableLipBound M) hregularity.lip_bound
    (fun _ => hregularity.lipschitz) (fun _ => hregularity.positive)
    (patch.shearObservable_memberNets N A.size_pos hp netExponent)
    hweight refinement.problem
  exact ⟨refinement.conclusion out⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

noncomputable def allocatedNormalizedShearObservableExponent (s : ℕ) : ℕ :=
  (exists_polynomialPatch_external_observable_budget.{0} s).choose

theorem allocatedNormalizedShearObservableExponent_ge_two (s : ℕ) :
    2 ≤ allocatedNormalizedShearObservableExponent s :=
  (exists_polynomialPatch_external_observable_budget.{0} s).choose_spec.1

noncomputable def allocatedNormalizedCandidateBudget (s dimension : ℕ) (childCost : ℝ) : ℝ :=
  (childCost + (dimension : ℝ) + 2 + 2) ^
    (exists_relative_finite_returned_fiber_normalization.{0,0} s).choose

theorem childCost_le_allocatedNormalizedCandidateBudget (s dimension : ℕ)
    {childCost : ℝ} (hchild : 0 ≤ childCost) :
    childCost ≤ allocatedNormalizedCandidateBudget s dimension childCost := by
  have hpower := (exists_relative_finite_returned_fiber_normalization.{0,0} s).choose_spec.1
  have hbase : 1 ≤ childCost + (dimension : ℝ) + 2 + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) dimension]
  have hpow := le_self_pow₀ hbase (by omega :
    (exists_relative_finite_returned_fiber_normalization.{0,0} s).choose ≠ 0)
  exact (by linarith [Nat.cast_nonneg (α := ℝ) dimension] :
    childCost ≤ childCost + (dimension : ℝ) + 2 + 2).trans hpow

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {V : Type} {s d : ℕ} (patch : PolynomialPatch V s d)
    [Fintype (PolynomialShearIndex patch.weight)]
    {f : (X → ℤ) → ℝ} {target cost childCost normBudget : ℝ}
    {rankBound : ℕ} {productive : Finset A.Path}
    (P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le)
      (RationalTorus.trivialFiltration s) 0 1
      (fun _ y => (patch.shearObservable y : ℂ))
      (fun x => ((f x - target : ℝ) : ℂ)) cost
      ((A.law.mass productive /
        ((min rankBound ⌊childCost⌋₊ + 1) * (s + 1) ^ min rankBound ⌊childCost⌋₊ : ℕ)) *
        Real.exp (-normBudget)) (Real.exp (-normBudget)))

theorem exists_normalizedShearDegreeConclusion
    {gainLog gain pGlobal outputCost : ℝ} {netExponent : ℕ}
    (hchild : 0 ≤ childCost) (hd : d ≤ min rankBound ⌊childCost⌋₊)
    (hchildBudget : childCost ≤ normBudget)
    (hcenters : ∀ i, realPolynomialMass (patch.form.center i) ≤ normBudget)
    (hLip : (patch.kernel.lip : ℝ) ≤ Real.exp normBudget)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hReady : gain / 16 < A.law.mass productive)
    (hregularityBudget : (normBudget + 2) ^ allocatedNormalizedShearObservableExponent s ≤ pGlobal)
    (hpGlobal : 0 ≤ pGlobal) (hcost : cost ≤ pGlobal)
    (hscoreBudget : normBudget ≤ pGlobal)
    (hmassBudget : gainLog + 16 + ((s : ℝ) + 1) * childCost + normBudget ≤ pGlobal)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (htarget : target ∈ Set.Icc (0 : ℝ) 1)
    (rule : A.DegreeGlobalizationAt (E := E)
      (fun x => ((f x - target : ℝ) : ℂ)) s netExponent pGlobal outputCost) :
    Nonempty (P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2
    (polynomialShearNilmanifold patch.weight s patch.weight_le).basis
  have hnorm : 0 ≤ normBudget := hchild.trans hchildBudget
  have hdBudget : (d : ℝ) ≤ normBudget :=
    (Nat.cast_le.mpr (hd.trans (min_le_right _ _))).trans
      ((Nat.floor_le hchild).trans hchildBudget)
  have regularity := PolynomialPatch.ExternalObservableRegularity.mono patch
    ((exists_polynomialPatch_external_observable_budget s).choose_spec.2
      patch normBudget hnorm hdBudget hcenters hLip) hregularityBudget
  have hmass := (Real.exp_le_exp.mpr (neg_le_neg hmassBudget)).trans
    (preparedReady_capped_normalized_mass_lower rankBound s hchild hgain hReady
      (normBudget := normBudget))
  exact P.conclusion_of_shearDegreeGlobalization patch regularity hpGlobal hcost hmass
    (Real.exp_le_exp.mpr (neg_le_neg hscoreBudget)) hf htarget rule

noncomputable def normalizedShearDegreeConclusion
    {gainLog gain pGlobal outputCost : ℝ} {netExponent : ℕ}
    (hchild : 0 ≤ childCost) (hd : d ≤ min rankBound ⌊childCost⌋₊)
    (hchildBudget : childCost ≤ normBudget)
    (hcenters : ∀ i, realPolynomialMass (patch.form.center i) ≤ normBudget)
    (hLip : (patch.kernel.lip : ℝ) ≤ Real.exp normBudget)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hReady : gain / 16 < A.law.mass productive)
    (hregularityBudget : (normBudget + 2) ^ allocatedNormalizedShearObservableExponent s ≤ pGlobal)
    (hpGlobal : 0 ≤ pGlobal) (hcost : cost ≤ pGlobal)
    (hscoreBudget : normBudget ≤ pGlobal)
    (hmassBudget : gainLog + 16 + ((s : ℝ) + 1) * childCost + normBudget ≤ pGlobal)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (htarget : target ∈ Set.Icc (0 : ℝ) 1)
    (rule : A.DegreeGlobalizationAt (E := E)
      (fun x => ((f x - target : ℝ) : ℂ)) s netExponent pGlobal outputCost) :
    P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost)) :=
  Classical.choice (P.exists_normalizedShearDegreeConclusion patch
    hchild hd hchildBudget hcenters hLip hgain hReady hregularityBudget
    hpGlobal hcost hscoreBudget hmassBudget hf htarget rule)

end AllocatedExternalCandidateProblem

theorem AllocatedNormalizedCandidateConclusion.degreeGlobalization
    {s : ℕ} {keep : LayerSamplerVariables G I n B → Prop}
    {centerLift : ∀ j, U j} {productive : Finset A.Path}
    {childCost cost : ℝ} {rankBound : ℕ} {f : (X → ℤ) → ℝ} {target : ℝ}
    (hinit : AllocatedNormalizedCandidateConclusion (E := E) (A := A)
      s keep centerLift productive childCost cost rankBound f target)
    {gainLog gain pGlobal outputCost : ℝ} {netExponent : ℕ}
    (hchild : 0 ≤ childCost)
    (hgain : Real.exp (-gainLog) ≤ gain)
    (hReady : gain / 16 < A.law.mass productive)
    (hregularityBudget :
      (allocatedNormalizedCandidateBudget s (Fintype.card (LayerSamplerVariables G I n B))
        childCost + 2) ^ allocatedNormalizedShearObservableExponent s ≤ pGlobal)
    (hpGlobal : 0 ≤ pGlobal) (hcost : cost ≤ pGlobal)
    (hscoreBudget : allocatedNormalizedCandidateBudget s
      (Fintype.card (LayerSamplerVariables G I n B)) childCost ≤ pGlobal)
    (hmassBudget : gainLog + 16 + ((s : ℝ) + 1) * childCost +
      allocatedNormalizedCandidateBudget s (Fintype.card (LayerSamplerVariables G I n B))
        childCost ≤ pGlobal)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (htarget : target ∈ Set.Icc (0 : ℝ) 1)
    (rule : A.DegreeGlobalizationAt (E := E)
      (fun x => ((f x - target : ℝ) : ℂ)) s netExponent pGlobal outputCost) :
    let D := min rankBound ⌊childCost⌋₊
    let normalizedBudget := allocatedNormalizedCandidateBudget s
      (Fintype.card (LayerSamplerVariables G I n B)) childCost
    let retainedMass := (A.law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
      Real.exp (-normalizedBudget)
    ∃ (d : ℕ) (patch : PolynomialPatch (LayerSamplerVariables G I n B) s d),
      d ≤ D ∧ d ≤ rankBound ∧
      (patch.kernel.lip : ℝ) ≤ Real.exp normalizedBudget ∧
      (∀ i, realPolynomialMass (patch.form.center i) ≤ normalizedBudget) ∧
      let := polynomialShearIndexFintype patch.weight (fun i => patch.weight_pos i)
      ∃ P : AllocatedExternalCandidateProblem (E := E) A
        (polynomialShearNilmanifold patch.weight s patch.weight_le)
        (RationalTorus.trivialFiltration s) 0 1
        (fun _ y => (patch.shearObservable y : ℂ))
        (fun x => ((f x - target : ℝ) : ℂ)) cost retainedMass (Real.exp (-normalizedBudget)),
        P.productive ⊆ productive ∧ P.centerLift = centerLift ∧
          (∀ z, (P.chart z).keep = keep) ∧
          Nonempty (P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  obtain ⟨d, patch, hd, hrank, hLip, hcenters, hP⟩ := hinit
  let := polynomialShearIndexFintype patch.weight (fun i => patch.weight_pos i)
  obtain ⟨P, hsubset, hcenter, hkeep⟩ := hP
  refine ⟨d, patch, hd, hrank, hLip, hcenters, P, hsubset, hcenter, hkeep, ?_⟩
  exact P.exists_normalizedShearDegreeConclusion patch hchild hd
    (childCost_le_allocatedNormalizedCandidateBudget s _ hchild)
    hcenters hLip hgain hReady hregularityBudget hpGlobal hcost hscoreBudget
    hmassBudget hf htarget rule

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

theorem exists_allocatedZeroLayer_degree_scalar_conclusion (s n₀ ratio : ℕ)
    (hn₀ : 2 ≤ n₀) (hratio : 2 ≤ ratio)
    {discount : ℝ} (hdiscount : 0 < discount) (hdiscountHalf : discount ≤ 1 / 2) :
    ∃ observableC nativeC scalarE scalarC scalarF : ℕ,
      2 ≤ observableC ∧ 2 ≤ nativeC ∧
      2 ≤ scalarE ∧ 2 ≤ scalarC ∧ 2 ≤ scalarF ∧
    ∀ {G X : Type} [Fintype G] [Fintype X]
      {I Ecol J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {R σ : Fin 0 → ℝ} {S : LayerSamplerScale (G := G) B U basis R σ}
      {hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {σsurplus : ℝ}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      (A : AllocatedExternalCandidateSampler B U basis S hb o hR hσ N poly hm
        (unconditionedSpatialTrimFraction (Fintype.card X) σsurplus) 1
        (fun _ : X => 1) {0} center)
      (_hK : Fintype.card (LayerSamplerVariables G I n B) = n₀)
      {V : Type} {d : ℕ} (patch : PolynomialPatch V s d)
      [Fintype (PolynomialShearIndex patch.weight)]
      [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
      {f : (X → ℤ) → ℝ} {lam cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := Ecol) A
        (polynomialShearNilmanifold patch.weight s patch.weight_le)
        (RationalTorus.trivialFiltration s) 0 1
        (fun _ y => (patch.shearObservable y : ℂ))
        (fun x => ((f x - lam : ℝ) : ℂ)) cost massThreshold scoreThreshold)
      (_hkeep : ∀ z : P.productive, (P.chart z).keep = (fun _ => True))
      (pPatch pGlobal outputCost b : ℝ) (netExponent : ℕ),
      0 ≤ pPatch → (d : ℝ) ≤ pPatch →
      (∀ i, realPolynomialMass (patch.form.center i) ≤ pPatch) →
      (patch.kernel.lip : ℝ) ≤ Real.exp pPatch →
      (pPatch + 2) ^ observableC ≤ pGlobal →
      (pPatch + 2) ^ nativeC ≤ b →
      0 ≤ pGlobal → cost ≤ pGlobal →
      Real.exp (-pGlobal) ≤ massThreshold → Real.exp (-pGlobal) ≤ scoreThreshold →
      2 ≤ b → (Fintype.card X : ℝ) ≤ b →
      0 < σsurplus → σsurplus ≤ 1 → σsurplus⁻¹ ≤ Real.exp b →
      lam ∈ Set.Icc (0 : ℝ) 1 → Real.exp (-b) ≤ lam →
      0 ≤ outputCost → outputCost ≤ b →
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      A.DegreeGlobalizationAt (E := Ecol) (fun x => ((f x - lam : ℝ) : ℂ))
        s netExponent pGlobal outputCost →
      let p := (b + 2) ^ scalarE
      let target := 8 * ((ratio * n₀ : ℕ) + 1 : ℝ) * (p + 1)
      let budget := (target + 2) ^ scalarC
      (∀ i, Real.exp budget ≤ (A.sides i : ℝ)) →
      (∀ i, (A.sides i : ℝ) ≤ (ratio : ℝ) * Real.exp budget) →
      (∀ i, Real.exp ((p + scalarF) ^ scalarF) ≤ (N i : ℝ)) →
      RelativePatchSliceConclusion s N f ((1 - discount) * lam) d
        ((p + scalarF) ^ scalarF) := by
  obtain ⟨observableC, hObservableC, hregularity⟩ :=
    exists_polynomialPatch_external_observable_budget s
  obtain ⟨nativeC, hNativeC, hnative⟩ :=
    exists_zeroLayer_physical_niltest_of_mass_bounds s
  obtain ⟨scalarE, scalarC, scalarF, hE, hC, hF, hpassage⟩ :=
    exists_allocatedZeroLayer_scalar_passage s n₀ ratio hn₀ hratio hdiscount hdiscountHalf
  refine ⟨observableC, nativeC, scalarE, scalarC, scalarF,
    hObservableC, hNativeC, hE, hC, hF, ?_⟩
  intro G X _ _ I Ecol J _ _ n B _ U basis R σ S hb o hR hσ N poly hm
    σsurplus center _ A hK V d patch _ _ _ _ _ f lam cost massThreshold scoreThreshold
    P hkeep pPatch pGlobal outputCost b netExponent
    hpPatch hd hcenter hLip hObservableBudget hNativeBudget
    hpGlobal hcost hmass hscore hb2 hX hsurplus hsurplus1 hsurplusInv
    hlam hlamLower houtputCost houtputCostB hf rule p target budget hlo hhi hN
  have regularity := PolynomialPatch.ExternalObservableRegularity.mono patch
    (hregularity patch pPatch hpPatch hd hcenter hLip) hObservableBudget
  obtain ⟨out⟩ := P.conclusion_of_shearDegreeGlobalization patch regularity
    hpGlobal hcost hmass hscore hf hlam rule
  obtain ⟨hphysicalComplexity, g, _hunit, hg, heval⟩ :=
    hnative patch pPatch hpPatch hd hcenter hLip out.ambient
  have hpatch : relativePatchComplexity patch ≤ b :=
    hphysicalComplexity.trans hNativeBudget
  have houtputThreshold : Real.exp (-b) ≤ Real.exp (-outputCost) :=
    Real.exp_le_exp.mpr (neg_le_neg houtputCostB)
  exact hpassage A hK patch P hkeep out b hb2 hX hsurplus hsurplus1 hsurplusInv
    hlam hlamLower houtputCost houtputCostB houtputThreshold houtputThreshold hpatch
    g (hg.mono hNativeBudget) heval hlo hhi hN (fun x _ => hf x)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PreparedGeometryDecidableTransport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical NNReal

theorem preparedUniformDegreeGeometryAt_decidableTransport
    {m : ℕ} {G : Type} [fG : Fintype G]
    {I : Fin m → Type} [fI : ∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [fB : ∀ a, Fintype (B a)]
    {J : Fin m → Type} [fJ : ∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U basis R σ}
    {s Cdetect nX : ℕ}
    {Bstruct Pscale D target Pk Prho Qstride pDetect pRadius aDetect gainLog : ℝ}
    {dG dG' : DecidableEq G}
    {dB dB' : ∀ a, DecidableEq (B a)}
    (h : @PreparedUniformDegreeGeometryAt m G fG dG I fI n B fB dB J fJ
      U basis R σ S s Cdetect nX Bstruct Pscale D target Pk Prho Qstride
      pDetect pRadius aDetect gainLog) :
    @PreparedUniformDegreeGeometryAt m G fG dG' I fI n B fB dB' J fJ
      U basis R σ S s Cdetect nX Bstruct Pscale D target Pk Prho Qstride
      pDetect pRadius aDetect gainLog := by
  cases Subsingleton.elim dG dG'
  cases Subsingleton.elim dB dB'
  exact h

theorem preparedScheduledDirectSourceAvailability_decidableTransport
    {m s : ℕ} {G : Type} [Fintype G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {S : LayerSamplerScale (G := G) B U basis R σ} {nX : ℕ}
    {selection : Fin (s + 1) ↪ G} {stride N : Fin nX → ℕ}
    {Pdetect : Polynomial ℕ} {sourceU pModel pSlice : ℝ} {Vtail : Fin m → ℝ≥0}
    {τ : ℝ}
    {hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ}
    {dG dG' : DecidableEq G}
    (h : letI := dG
      PreparedScheduledDirectSourceAvailability
        (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
        (selection := selection) (stride := stride) (N := N)
        (Pdetect := Pdetect) (sourceU := sourceU) (pModel := pModel) (pSlice := pSlice)
        (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
        Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    letI := dG'
    PreparedScheduledDirectSourceAvailability
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (sourceU := sourceU) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  cases Subsingleton.elim dG dG'
  exact h

end Erdos3.VectorPolynomial

end

end OAI
end

