import Conjectures.Erdos.ProgressionsPort.G0122
import Conjectures.Erdos.ProgressionsPort.G0169

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFixedPathSlicedNativeAmbientComparison
noncomputable section
namespace OAI

section

namespace Erdos3

namespace VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedFixedPath_sliced_kernel_geometry
    (HG : G → ℕ) (hHG : ∀ g, 2 ≤ HG g) (cG : G → ℤ)
    (stepG : ℕ) (hstepG : 0 < stepG)
    (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ)) :
    (∀ g, 0 ≤ (cG g : ℝ) / S.value) ∧
    (∀ g, 0 ≤ (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value) ∧
    (∀ g, (cG g : ℝ) / S.value +
      (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value ≤ 1) ∧
    (∀ g, 0 < (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value) := by
  have hg (g : G) := progression_slice_endpoint_unit_box (cG g) S.positive
    hstepG (by have := hHG g; omega) (hcontainedG g)
  refine ⟨fun g => (hg g).1, fun g => (hg g).2.1, fun g => (hg g).2.2, ?_⟩
  intro g
  simpa only [Int.cast_natCast] using fixedSpatialKernelProgression_width_pos S.positive
    (show (0 : ℤ) < stepG by exact_mod_cast hstepG) (hHG g)

local notation "Active" => {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))

theorem allocatedFixedPath_sliced_principal_geometry
    (stepG : ℕ) (hstepG : 0 < stepG) (H : Input → ℕ) (c : Input → ℤ)
    (hH : ∀ j, 2 ≤ H j) {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (stepG : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (stepG : ℤ) (H j)).card : ℝ)) :
    let lower := fun (a : Active) (p : B a.val × Fin (layerSamplerDegree I n a.val)) =>
      (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (layerSamplerDegree I n a.val)) =>
      (stepG : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    (∀ a p, δ / 2 ≤ width a p) ∧ (∀ a p, 0 ≤ lower a p) ∧
      (∀ a p, |lower a p| + |width a p| ≤ 1) := by
  intro lower width
  have hg (j : Input) := progression_slice_endpoint_geometry (c j) S.positive hstepG
    (hH j) hδ (hsubset j) (hdense j)
  exact ⟨fun a p => (hg ⟨a, p⟩).2.1, fun a p => (hg ⟨a, p⟩).1,
    fun a p => (hg ⟨a, p⟩).2.2.1⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype T] [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "Ncrt" => (∏ l, primes l ^ exponent l)
local instance slicedPhysicalDensityCRTNeZero : NeZero Ncrt :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
variable (HP stepP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (cP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinsideP : ∀ j (v : Fin (HP j)), 0 ≤ cP j + (stepP j : ℤ) * v.val ∧
  cP j + (stepP j : ℤ) * v.val < allocatedPrincipalSides B U basis S j)
variable (hHP : ∀ j, 0 < HP j)

variable (τ ξ : ℝ)
variable (hτ : 0 < τ)
variable (hξ : 0 < ξ)
variable (box : X → ℕ)
variable (hbox : ∀ x, 0 < box x)
variable (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) τ ξ box) 1)
variable (HG : G → ℕ)
variable (hHG : ∀ g, 2 ≤ HG g)
variable (cG : G → ℤ)
variable (stepG : ℕ)
variable (hstepG : 0 < stepG)
variable (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (e : G ≃ X ⊕ (X ⊕ T))
variable (h0 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
variable (h1 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (sample : (CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n))
variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
variable {t : ℝ}
variable (ht : 0 < t)
variable (hσbound : ∀ j, |σ j| ≤ t)
variable (H : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℕ)
variable (c : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℤ)
variable (hH : ∀ j, 2 ≤ H j)
variable {δ : ℝ}
variable (hδ : 0 < δ)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (stepG : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (stepG : ℤ) (H j)).card : ℝ))
variable (q : ℕ)
variable [NeZero q]
variable (hsizeG : ∀ g, q ≤ HG g)
variable (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1)
variable (hsize : ∀ j, q ≤ H j)
variable (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
variable {ε : ℝ}
variable (hε : 0 ≤ ε)
variable (hmesh : ∀ _j : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)), (stepG : ℝ) / S.value ≤ ε)
variable (hδone : δ ≤ 1)
variable (b : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val)
variable {η : ℝ}
variable (hη : 0 < η)
variable (A : ℝ≥0)
variable (hA : LipschitzWith A Real.smoothTransition)
variable (htail : |t| * polynomialMassC2Budget (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)
variable {Cidx : Type*}
variable (selected : Cidx → Σ j : Fin m, Fin (n j))
variable (hshort : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
variable (xref : G → IntegerScalarCubeBox Empty S.value)
variable (base : X → ℤ)
variable (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U basis S.value) j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable (hp : ∀ l, (primes l).Prime)
variable (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
variable (hqN : q ∣ (∏ l, primes l ^ exponent l))
variable {gridVolume : ℝ}
variable (hV : gridVolume ≠ 0)
variable (test : (Cidx → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      ((Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value))) → ZMod q) → (((Σ _ : X, Unit ⊕ Empty) → ℝ) × ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℂ)
variable {Kφ : ℝ≥0}
variable (htest : ∀ grid residue, LipschitzWith Kφ (test grid residue))
variable (hbound : ∀ grid residue y, ‖test grid residue y‖ ≤ 1)

noncomputable def allocatedSlicedPhysicalForecastDensity : Domain → ℝ :=
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (stepG : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    fixedSpatialKernelSliceOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) (fun g => (cG g : ℝ) / S.value)
      (fun g => (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value) h0 h1
      (fun g => ne_of_gt (fixedSpatialKernelProgression_width_pos S.positive
        (show (0 : ℤ) < stepG by exact_mod_cast hstepG) (hHG g))) hB lower width sample

noncomputable def allocatedSlicedPhysicalSourceMean : ℂ :=
    let kernel := FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (HG g) (lt_of_lt_of_le (by decide : 0 < 2) (hHG g)))
    let active := FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (H j)
      (lt_of_lt_of_le (by decide : 0 < 2) (hH j)))
    let embed := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) g =>
      containedProgressionCubeMap Empty S.value (HG g) stepG (cG g) S.positive (hcontainedG g) (x g)
    let activeEmbed := allocatedActiveContainedProgression B U basis S (fun _ => stepG) H c hsubset
    let joined := fun u v => principalAxisJoin short u (activeEmbed v)
    let shortLaw := allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let φ := fun u rG rA => test (forecastInactiveShortGrid B U basis S selected coeff u)
      (allocatedJointResidueOutput B U basis S base integerFrame deck projection q rG
        (allocatedPrincipalResidueJoin B U basis S q u rA))
    shortLaw.complexMean (fun u => kernel.complexMean (fun x => active.complexMean (fun v =>
        φ u (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
          (fun j => ((c j + (stepG : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
          ((fun o : Σ _ : X, Unit ⊕ Empty =>
              (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0)
                (embed x) (joined u v)) integerFrame o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8)),
            (fun o : Output => allocatedFullMixedSiteValue (R := R) U basis
              (allocatedOriginalSamplePhysicalMixedValue B U basis S sample (embed x) (joined u v))
                o.1.val)))))

noncomputable def allocatedSlicedPhysicalRationalMean (g : Domain → ℝ) : ℂ :=
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let poly := allocatedForecastPolynomial short base integerFrame deck projection
    (∑' grid, 𝔼 residue : Out → ZMod Ncrt,
        ((rationalInactiveForecast
          (principalAffineIntervalLaw B degree (allocatedPrincipalSides B U basis S) HP stepP cP hinsideP hHP)
          (fun _ => crtPolynomialInputLaw primes exponent
            (fun l => padicValNat (primes l) stepG) hcoprime
            (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l))))
          (forecastInactiveFixedOutput B U basis S selected coeff xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) Ncrt)
          Ncrt gridVolume grid residue / gridVolume : ℝ) : ℂ) *
        ∫ y, test grid (fun j => ZMod.castHom hqN (ZMod q) (residue j)) y
          ∂realDensityMeasure volume g)

noncomputable def allocatedSlicedPhysicalResidueMean (g : Domain → ℝ) : ℂ :=
    let shortLaw := allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let φ := fun u rG rA => test (forecastInactiveShortGrid B U basis S selected coeff u)
      (allocatedJointResidueOutput B U basis S base integerFrame deck projection q rG
        (allocatedPrincipalResidueJoin B U basis S q u rA))
    shortLaw.complexMean (fun u =>
      (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          ∫ y, φ u (fun g => (cG g : ZMod q) + (stepG : ZMod q) * rG g)
            (fun j => (c j : ZMod q) + (stepG : ZMod q) * rA j) y
            ∂realDensityMeasure volume g)))

noncomputable def allocatedSlicedPhysicalComparisonError : ℝ :=
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    ((∑ j, (q : ℝ) / H j) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j, (q : ℝ) / H j + K * ε) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ) + Kφ) * ∑ g, (q : ℝ) / HG g + (Kφ : ℝ) * ξ

local notation "actualDensity" => allocatedSlicedPhysicalForecastDensity B U basis S τ ξ box
  integerFrame HG hHG cG stepG hstepG e h0 h1 hB sample H c
local notation "sourceMean" => allocatedSlicedPhysicalSourceMean B U basis S HP stepP cP hinsideP hHP
  τ box integerFrame HG hHG cG stepG hcontainedG sample H c hH hsubset q selected base deck projection test
local notation "finiteReference" => allocatedSlicedPhysicalResidueMean B U basis S HP stepP cP hinsideP hHP
  integerFrame cG stepG sample c q selected base deck projection test actualDensity
local notation "rationalReference" => allocatedSlicedPhysicalRationalMean B U basis S primes exponent
  HP stepP cP hinsideP hHP integerFrame cG stepG sample c q selected xref base deck projection
  hcoprime hqN (gridVolume := gridVolume) test actualDensity
local notation "comparisonError" => allocatedSlicedPhysicalComparisonError B U basis S ξ HG
  (t := t) H q (ε := ε) (η := η) (Kφ := Kφ)

omit [∀ j, Fintype (E j)] in
include hR hσ hs ht hσbound hδ hsubset hdense hsizeG hsmallG hsize hsmall hε hmesh
  hδone b hη hA htail htest hbound hτ hξ hbox hframe in
theorem allocatedSlicedPhysicalSourceMean_residue_comparison :
    ‖sourceMean - finiteReference‖ ≤ comparisonError := by
  classical
  unfold allocatedSlicedPhysicalSourceMean allocatedSlicedPhysicalResidueMean
  dsimp only
  apply ((allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP).norm_complexMean_sub_le
    _ _ (fun _ => comparisonError) ?_).trans_eq
      ((allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP).mean_const _)
  intro u _
  exact allocatedFixedPath_sliced_physical_density_residue_comparison B U basis hR hσ S u
    τ ξ hτ hξ box hbox integerFrame hframe HG hHG cG
    stepG hstepG hcontainedG e h0 h1 hB sample hs ht hσbound
    (fun _ => stepG) H c (fun _ => hstepG) hH hδ hsubset hdense q hsizeG hsmallG hsize hsmall
    hε hmesh hδone b hη A hA htail
    (fun uG uA => test
      (forecastInactiveShortGrid B U basis S selected (allocatedOriginalSampleInactiveCoefficients B selected sample) u)
      (allocatedJointResidueOutput B U basis S base integerFrame deck projection q uG
        (allocatedPrincipalResidueJoin B U basis S q u uA)))
    (fun rG rA => htest _ _) (fun rG rA y => hbound _ _ y)

include hR hσ hs hshort hp hV in
theorem allocatedSlicedPhysicalResidueMean_eq_rationalMean :
    finiteReference = rationalReference := by
  exact allocatedAffineFixedPath_joint_crtRationalForecast_reference
    B U basis S HP stepP cP hinsideP hHP primes exponent hR hσ selected hshort sample hs xref
    base integerFrame deck projection stepG (Nat.ne_of_gt hstepG) (Sum.elim cG c)
    hp hcoprime hqN hV
    (fun grid residue => ∫ y, test grid residue y ∂realDensityMeasure volume actualDensity)

include hR hσ hs ht hσbound hδ hsubset hdense hsizeG hsmallG hsize hsmall hε hmesh
  hδone b hη hA htail hshort hp hV htest hbound hτ hξ hbox hframe in
theorem allocatedFixedPath_sliced_physical_rational_density_comparison :
    ‖sourceMean - rationalReference‖ ≤ comparisonError := by
  rw [← allocatedSlicedPhysicalResidueMean_eq_rationalMean B U basis hR hσ S primes exponent
    HP stepP cP hinsideP hHP τ ξ box integerFrame HG hHG cG stepG hstepG e h0 h1 hB sample hs
    H c q selected hshort xref base deck projection hp hcoprime hqN hV test]
  exact allocatedSlicedPhysicalSourceMean_residue_comparison B U basis hR hσ S
    HP stepP cP hinsideP hHP τ ξ hτ hξ box hbox integerFrame hframe HG hHG cG stepG hstepG
    hcontainedG e h0 h1 hB sample hs ht hσbound H c hH hδ hsubset hdense q hsizeG hsmallG
    hsize hsmall hε hmesh hδone b hη A hA htail selected base deck projection test htest hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {T : Type*} [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => (Spatial × (Output → ℝ))
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)

local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty sides

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "Grid" => AllocatedShortIntegerAxis U basis S.value →
  ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ

local instance slicedNativeSourceMeanCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
  (allocatedLayerWidths B U basis S j)
  (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
variable (base : X → ℤ) (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (box : X → ℕ) (hbox : ∀ a, 0 < box a) {τ : ℝ} (hτ : τ ≠ 0)
variable (q : ℕ) [NeZero q] (hm : 0 < m)
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (nativePoly j))
variable (hbase : canonicalCoefficientSample U basis hb o sample =
  affineSampleCoefficientTorus U nativePoly hmem
    (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
      integerFrame) (k, x) : ℝ)))
variable (hsmallChart : ∀ a, |coefficientSamplerAmbientPoint U basis o sample a| < 1 / 2)
variable (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
variable (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E W.cover → Prop,
  coefficientDeckChartEvent U bW basis hb o W.cover event
    (affineCoefficientCoverSample U nativePoly hmem W.cover
      (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
        integerFrame) (k, x) : ℝ))) ↔
    event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod W.cover))))

variable (HP stepP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (cP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinsideP : ∀ j (v : Fin (HP j)), 0 ≤ cP j + (stepP j : ℤ) * v.val ∧
  cP j + (stepP j : ℤ) * v.val < allocatedPrincipalSides B U basis S j)
variable (hHP : ∀ j, 0 < HP j)
variable (HG : G → ℕ) (hHG : ∀ g, 2 ≤ HG g) (cG : G → ℤ) (stepG : ℕ)
variable (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
  Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (H : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val)) → ℕ)
variable (c : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val)) → ℤ)
variable (hH : ∀ j, 2 ≤ H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (stepG : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (S.value : ℤ))

noncomputable def allocatedSlicedNativeEvalMean : ℂ :=
  let kernel := FiniteProbabilityWeights.pi (fun g =>
    integerScalarCubeWeights Empty (HG g) (lt_of_lt_of_le (by decide : 0 < 2) (hHG g)))
  let active := FiniteProbabilityWeights.pi (fun j : Input =>
    integerScalarCubeWeights Empty (H j) (lt_of_lt_of_le (by decide : 0 < 2) (hH j)))
  let embed := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) g =>
    containedProgressionCubeMap Empty S.value (HG g) stepG (cG g)
      S.positive (hcontainedG g) (x g)
  let joined := fun u v => principalAxisJoin short u
    (allocatedActiveContainedProgression B U basis S (fun _ => stepG) H c hsubset v)
  let shortLaw := allocatedInactiveAffineIntervalLaw B U basis S HP stepP cP hinsideP hHP
  shortLaw.complexMean (fun u => kernel.complexMean (fun x => active.complexMean (fun v =>
    W.eval box nativePoly (fun a => base a + integerPhysicalSite
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) (embed x) (joined u v)) integerFrame a))))

include hs hbox hτ hdegree hbase hsmallChart hread in

theorem allocatedSlicedPhysicalSourceMean_eq_native :
    allocatedSlicedPhysicalSourceMean B U basis S HP stepP cP hinsideP hHP
      τ box integerFrame HG hHG cG stepG hcontainedG sample H c hH hsubset q selected base
      (allocatedReadDeck read) (allocatedOriginalSampleCongruenceProjection B U basis S sample)
      (W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
        (fun a => (base a : ℝ) / box a) τ) =
      allocatedSlicedNativeEvalMean B U basis S W base integerFrame box nativePoly
        HP stepP cP hinsideP hHP HG hHG cG stepG hcontainedG H c hH hsubset := by
  unfold allocatedSlicedPhysicalSourceMean allocatedSlicedNativeEvalMean
  apply FiniteProbabilityWeights.complexMean_congr_support
  intro u _
  apply FiniteProbabilityWeights.complexMean_congr_support
  intro x hx
  apply FiniteProbabilityWeights.complexMean_congr_support
  intro v hv
  exact allocatedFixedPath_sliced_recovered_native_atom B U basis hR hσ S hb o bW W
    sample hs base integerFrame box hbox hτ q hm hperiod hcover nativePoly hmem hdegree
    hbase hsmallChart read hread HG
    (fun g => lt_of_lt_of_le (by decide : 0 < 2) (hHG g)) cG stepG hcontainedG
    (fun _ => stepG) H c (fun j => lt_of_lt_of_le (by decide : 0 < 2) (hH j)) hsubset u x hx v hv

end Erdos3.VectorPolynomial

end

section

namespace Erdos3
open scoped BigOperators NNReal Classical

noncomputable def allocatedFixedPathSlicedAmbientFloorLog
    (d : ℕ) (D P V cost E Pg PR : ℝ) : ℝ :=
  max (D + 2 * P + V + cost + E + 32)
    (forecastJointGridSamplerLog d Pg (E + 4) V PR + 1)

namespace VectorPolynomial
variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem allocatedSlicedPhysicalComparisonError_eq_sourceError
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (ξ : ℝ) (HG : G → ℕ)
    (H : PrincipalTupleIndex
      (fun a : {a // ¬allocatedShortAxis (I := I) U basis S.value a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → ℕ)
    (q : ℕ) {t ε η : ℝ} (Kφ : ℝ≥0) :
    allocatedSlicedPhysicalComparisonError B U basis S ξ HG (t := t) H q
      (ε := ε) (η := η) (Kφ := Kφ) =
    fixedPathSlicedSourceError (∑ j, (q : ℝ) / H j) (∑ g, (q : ℝ) / HG g)
      (scalarCubeGridBoundaryConstant Empty)
      ((Kφ : ℝ) * allocatedOriginalSampleFullSliceLip B U basis S t) Kφ ε η ξ := by
  simp only [allocatedSlicedPhysicalComparisonError, fixedPathSlicedSourceError, NNReal.coe_mul]
  ring

theorem exists_allocatedFixedPathSlicedUniformPrecision
    (d : ℕ) {D P V cost E Pg PR Q : ℝ}
    (hD : 0 ≤ D) (hP : 2 ≤ P) (hV : 0 ≤ V) (hcost : 0 ≤ cost) (hE : 0 ≤ E)
    (hPg : 0 ≤ Pg) (hPR : 0 ≤ PR) (hQ : 0 ≤ Q)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hAxis : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (hG : (Fintype.card G : ℝ) ≤ D)
    (hLift : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) * m ≤ P)
    (A : ℝ≥0) (hAP : (A : ℝ) ≤ Real.exp P) :
    let F := 2 * P + (E + 4) + 14
    let η := Real.exp (-F)
    let Qσ := fixedPathSlicedPerturbationLog D (D + P + 4) (cost + 1) F m
    let t := Real.exp (-Qσ)
    let δnative := Real.exp (-(E + 8))
    let Eprec := Q + E + 8
    let cutoff := forecastJointGridCutoff Pg (E + 4)
    let δgrid := forecastJointGridMesh d Pg (E + 4)
    0 < δnative ∧ δnative ≤ 1 ∧ 0 ≤ Eprec ∧
    1 ≤ cutoff ∧ (cutoff : ℝ) ≤ Real.exp (Pg + E + 9) ∧
    0 < δgrid ∧ δgrid ≤ 1 ∧ 0 < t ∧ t ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
    ∃ Lmin : ℕ, 0 < Lmin ∧
      (Lmin : ℝ) ≤ Real.exp (allocatedFixedPathSlicedAmbientFloorLog d D P V cost E Pg PR) ∧
      ∀ {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ),
      let active := fun a => ¬allocatedShortAxis (I := I) U basis S.value a
      let Input := PrincipalTupleIndex (fun a : {a // active a} => B a.val)
        (fun a => layerSamplerDegree I n a.val)
      |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
        slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card {a // active a})
          m 1 (unitProfilePrincipalLowerBound B) (Real.exp (-cost) / 2) A η ∧
      ∀ (HP : Input → ℕ) (HG : G → ℕ) (Kφ : ℝ≥0), (Kφ : ℝ) ≤ Real.exp P →
      ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ Real.exp V → Lmin ≤ S.value →
      (∀ i, Real.exp (-cost) * S.value ≤ (HP i : ℝ)) →
      (∀ i, Real.exp (-cost) * S.value ≤ (HG i : ℝ)) →
      ∀ {ξ : ℝ}, 0 ≤ ξ → ξ ≤ η →
      forecastJointGridSamplerFloor d Pg (E + 4) V PR ≤ S.value ∧
      (∀ i, 2 ≤ HP i ∧ q ≤ HP i ∧
        scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HP i) < 1) ∧
      (∀ i, 2 ≤ HG i ∧ q ≤ HG i ∧
        scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG i) < 1) ∧
      ∀ {dout dj dc : ℕ}, dout ≤ d → dj ≤ d → dc ≤ d →
      ∀ {Dgrid Lgrid Cgrid Kgrid Mmass : ℝ},
      0 ≤ Dgrid → 0 ≤ Lgrid → 0 ≤ Cgrid → 0 ≤ Kgrid →
      Dgrid ≤ Real.exp Pg → Lgrid ≤ Real.exp Pg → Cgrid ≤ Real.exp Pg → Kgrid ≤ Real.exp Pg →
      Mmass ≤ Real.exp Q →
      allocatedSlicedPhysicalComparisonError B U basis S ξ HG (t := t) HP q
        (ε := 2 * Real.exp cost / S.value) (η := η) (Kφ := Kφ) +
        ((2 * δnative + Mmass * Real.exp (-Eprec)) +
          forecastJointGridError dout dj dc cutoff Dgrid Lgrid Cgrid Kgrid δgrid) ≤ Real.exp (-E) := by
  intro F η Qσ t δnative Eprec cutoff δgrid
  have hE4 : 0 ≤ E + 4 := by linarith
  obtain ⟨hLsrc, hsrcBound, ht, ht1, hη, hη1, hsource⟩ :=
    allocatedFixedPathSlicedSourceErrorBudget (G := G) B U basis hD hP hV hcost hE4
      hInput hAxis hG hLift A hAP
  let Lsrc := fixedPathSlicedGridMeshFloor D 4 V cost F
  let Lgrid := forecastJointGridSamplerFloor d Pg (E + 4) V PR
  have hgrid := forecastJointGridErrorBudget d hPg hE4
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith),
    by dsimp only [Eprec]; linarith, hgrid.1, ?_, hgrid.2.2.1, hgrid.2.2.2.1,
    ht, ht1, hη, hη1, max Lsrc Lgrid, hLsrc.trans_le (le_max_left _ _), ?_, ?_⟩
  · convert hgrid.2.1 using 1
    congr 1
    ring
  · rw [Nat.cast_max]
    apply max_le
    · apply hsrcBound.trans (Real.exp_le_exp.mpr _)
      apply le_trans _ (le_max_left _ _)
      linarith
    · exact (forecastJointGridSamplerFloor_le_exp d hPg hE4 hV hPR).trans
        (Real.exp_le_exp.mpr (le_max_right _ _))
  intro R σ S active Input
  refine ⟨(hsource S).1, ?_⟩
  intro HP HG Kφ hKφ q hq0 hq hfloor hHP hHG ξ hξ0 hξ
  have hsrcFloor : Lsrc ≤ S.value := (le_max_left _ _).trans hfloor
  have hgridFloor : Lgrid ≤ S.value := (le_max_right _ _).trans hfloor
  obtain ⟨hPmesh, hGmesh, herror⟩ := (hsource S).2 HP HG Kφ hKφ hq0 hq hsrcFloor hHP hHG hξ0 hξ
  refine ⟨hgridFloor, hPmesh, hGmesh, ?_⟩
  intro dout dj dc hdout hdj hdc Dgrid Lgrid Cgrid Kgrid Mmass hDg hLg hCg hKg hDexp hLexp hCexp hKexp hM
  rw [allocatedSlicedPhysicalComparisonError_eq_sourceError]
  simpa only [η, F, t, Qσ, δnative, Eprec, cutoff, δgrid, add_assoc] using
    fixedPathSlicedAmbientScalarPrecision_error dout dj dc d hdout hdj hdc hPg hE
      herror hM hDg hLg hCg hKg hDexp hLexp hCexp hKexp hgrid.2.2.1.le le_rfl

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype T] [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "Ncrt" => (∏ l, primes l ^ exponent l)
local instance slicedRecoveredNativeCRTNeZero : NeZero Ncrt :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
variable (HP stepP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (cP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinsideP : ∀ j (v : Fin (HP j)), 0 ≤ cP j + (stepP j : ℤ) * v.val ∧
  cP j + (stepP j : ℤ) * v.val < allocatedPrincipalSides B U basis S j)
variable (hHP : ∀ j, 0 < HP j)

variable (τ ξ : ℝ)
variable (hτ : 0 < τ)
variable (hξ : 0 < ξ)
variable (box : X → ℕ)
variable (hbox : ∀ x, 0 < box x)
variable (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) τ ξ box) 1)
variable (HG : G → ℕ)
variable (hHG : ∀ g, 2 ≤ HG g)
variable (cG : G → ℤ)
variable (stepG : ℕ)
variable (hstepG : 0 < stepG)
variable (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (e : G ≃ X ⊕ (X ⊕ T))
variable (h0 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
variable (h1 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (sample : (CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n))
variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
variable {t : ℝ}
variable (ht : 0 < t)
variable (hσbound : ∀ j, |σ j| ≤ t)
variable (H : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℕ)
variable (c : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℤ)
variable (hH : ∀ j, 2 ≤ H j)
variable {δ : ℝ}
variable (hδ : 0 < δ)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (stepG : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (stepG : ℤ) (H j)).card : ℝ))
variable (q : ℕ)
variable [NeZero q]
variable (hsizeG : ∀ g, q ≤ HG g)
variable (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1)
variable (hsize : ∀ j, q ≤ H j)
variable (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
variable {ε : ℝ}
variable (hε : 0 ≤ ε)
variable (hmesh : ∀ _j : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)), (stepG : ℝ) / S.value ≤ ε)
variable (hδone : δ ≤ 1)
variable (b : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val)
variable {η : ℝ}
variable (hη : 0 < η)
variable (A : ℝ≥0)
variable (hA : LipschitzWith A Real.smoothTransition)
variable (htail : |t| * polynomialMassC2Budget (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (xref : G → IntegerScalarCubeBox Empty S.value)
variable (base : X → ℤ)
variable (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
variable (hp : ∀ l, (primes l).Prime)
variable (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
variable (hqN : q ∣ (∏ l, primes l ^ exponent l))
variable {gridVolume : ℝ} (hV : gridVolume ≠ 0)

local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "nativeTest" => W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
  (fun a => (base a : ℝ) / box a) τ
local notation "Knative" => Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
local notation "actualDensity" => allocatedSlicedPhysicalForecastDensity B U basis S τ ξ box
  integerFrame HG hHG cG stepG hstepG e h0 h1 hB sample H c
local notation "projection" => allocatedOriginalSampleCongruenceProjection B U basis S sample
local notation "sourceMean" => allocatedSlicedPhysicalSourceMean B U basis S HP stepP cP hinsideP hHP
  τ box integerFrame HG hHG cG stepG hcontainedG sample H c hH hsubset q selected base
  (allocatedReadDeck read) projection nativeTest
local notation "rationalReference" => allocatedSlicedPhysicalRationalMean B U basis S primes exponent
  HP stepP cP hinsideP hHP integerFrame cG stepG sample c q selected xref base
  (allocatedReadDeck read) projection hcoprime hqN (gridVolume := gridVolume) nativeTest actualDensity
local notation "comparisonError" => allocatedSlicedPhysicalComparisonError B U basis S ξ HG
  (t := t) H q (ε := ε) (η := η) (Kφ := Knative)

include hR hσ hs ht hσbound hδ hsubset hdense hsizeG hsmallG hsize hsmall hε hmesh
  hδone b hη hA htail hp hV hτ hξ hbox hframe in
theorem allocatedFixedPath_sliced_native_test_rational_comparison :
    ‖sourceMean - rationalReference‖ ≤ comparisonError := by
  have htest := W.forecastShortGridTest_bounds U basis S.value hb o bW R q hm hperiod hcover
    (fun a => (base a : ℝ) / box a) τ
  exact allocatedFixedPath_sliced_physical_rational_density_comparison B U basis hR hσ S primes exponent
    HP stepP cP hinsideP hHP τ ξ hτ hξ box hbox integerFrame hframe HG hHG cG stepG hstepG
    hcontainedG e h0 h1 hB sample hs ht hσbound H c hH hδ hsubset hdense q hsizeG hsmallG
    hsize hsmall hε hmesh hδone b hη A hA htail selected
    (allocatedShortIntegerSelection_small U basis S.value) xref base (allocatedReadDeck read)
    projection hp hcoprime hqN hV nativeTest (fun grid residue => (htest grid residue).2)
    (fun grid residue => (htest grid residue).1)

local instance slicedNativeRecoveredCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

variable (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (nativePoly j))
variable (hbase : canonicalCoefficientSample U basis hb o sample =
  affineSampleCoefficientTorus U nativePoly hmem
    (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
      integerFrame) (k, x) : ℝ)))
variable (hsmallChart : ∀ a, |coefficientSamplerAmbientPoint U basis o sample a| < 1 / 2)
variable (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E W.cover → Prop,
  coefficientDeckChartEvent U bW basis hb o W.cover event
    (affineCoefficientCoverSample U nativePoly hmem W.cover
      (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
        integerFrame) (k, x) : ℝ))) ↔
    event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod W.cover))))

include hR hσ hs ht hσbound hδ hsubset hdense hsizeG hsmallG hsize hsmall hε hmesh
  hδone b hη hA htail hp hV hτ hξ hbox hframe hmem hdegree hbase hsmallChart hread in

theorem allocatedFixedPath_sliced_recovered_native_rational_comparison :
    ‖allocatedSlicedNativeEvalMean B U basis S W base integerFrame box nativePoly
        HP stepP cP hinsideP hHP HG hHG cG stepG hcontainedG H c hH hsubset -
      rationalReference‖ ≤ comparisonError := by
  have he := allocatedFixedPath_sliced_native_test_rational_comparison B U basis hR hσ S
    primes exponent HP stepP cP hinsideP hHP τ ξ hτ hξ box hbox integerFrame hframe HG hHG cG
    stepG hstepG hcontainedG e h0 h1 hB sample hs ht hσbound H c hH hδ hsubset hdense q
    hsizeG hsmallG hsize hsmall hε hmesh hδone b hη A hA htail hb o bW W hm hperiod hcover
    xref base read hp hcoprime hqN hV
  rw [allocatedSlicedPhysicalSourceMean_eq_native B U basis hR hσ S hb o bW W sample hs
    base integerFrame box hbox hτ.ne' q hm hperiod hcover nativePoly hmem hdegree
    hbase hsmallChart read hread HP stepP cP hinsideP hHP HG hHG cG stepG hcontainedG
    H c hH hsubset] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G T : Type*} {X : Type} [Fintype T] [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "Ncrt" => (∏ l, primes l ^ exponent l)
local instance slicedAmbientNativeCRTNeZero : NeZero Ncrt :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
variable (HP stepP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (cP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinsideP : ∀ j (v : Fin (HP j)), 0 ≤ cP j + (stepP j : ℤ) * v.val ∧
  cP j + (stepP j : ℤ) * v.val < allocatedPrincipalSides B U basis S j)
variable (hHP : ∀ j, 0 < HP j)

variable (τ ξ : ℝ)
variable (hτ : 0 < τ)
variable (hξ : 0 < ξ)
variable (box : X → ℕ)
variable (hbox : ∀ x, 0 < box x)
variable (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) τ ξ box) 1)
variable (HG : G → ℕ)
variable (hHG : ∀ g, 2 ≤ HG g)
variable (cG : G → ℤ)
variable (stepG : ℕ)
variable (hstepG : 0 < stepG)
variable (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (e : G ≃ X ⊕ (X ⊕ T))
variable (h0 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
variable (h1 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (sample : (CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n))
variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
variable {t : ℝ}
variable (ht : 0 < t)
variable (hσbound : ∀ j, |σ j| ≤ t)
variable (H : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℕ)
variable (c : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℤ)
variable (hH : ∀ j, 2 ≤ H j)
variable {δ : ℝ}
variable (hδ : 0 < δ)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (stepG : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (stepG : ℤ) (H j)).card : ℝ))
variable (q : ℕ)
variable [NeZero q]
variable (hsizeG : ∀ g, q ≤ HG g)
variable (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1)
variable (hsize : ∀ j, q ≤ H j)
variable (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
variable {ε : ℝ}
variable (hε : 0 ≤ ε)
variable (hmesh : ∀ _j : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)), (stepG : ℝ) / S.value ≤ ε)
variable (hδone : δ ≤ 1)
variable (b : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val)
variable {η : ℝ}
variable (hη : 0 < η)
variable (A : ℝ≥0)
variable (hA : LipschitzWith A Real.smoothTransition)
variable (htail : |t| * polynomialMassC2Budget (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (xref : G → IntegerScalarCubeBox Empty S.value)
variable (base : X → ℤ)
variable (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
variable (hp : ∀ l, (primes l).Prime)
variable (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
variable (hqN : q ∣ (∏ l, primes l ^ exponent l))
variable {gridVolume : ℝ} (hV : gridVolume ≠ 0)

local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "nativeTest" => W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
  (fun a => (base a : ℝ) / box a) τ
local notation "Knative" => Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
local notation "actualDensity" => allocatedSlicedPhysicalForecastDensity B U basis S τ ξ box
  integerFrame HG hHG cG stepG hstepG e h0 h1 hB sample H c
local notation "projection" => allocatedOriginalSampleCongruenceProjection B U basis S sample
local notation "sourceMean" => allocatedSlicedPhysicalSourceMean B U basis S HP stepP cP hinsideP hHP
  τ box integerFrame HG hHG cG stepG hcontainedG sample H c hH hsubset q selected base
  (allocatedReadDeck read) projection nativeTest
local notation "rationalReference" => allocatedSlicedPhysicalRationalMean B U basis S primes exponent
  HP stepP cP hinsideP hHP integerFrame cG stepG sample c q selected xref base
  (allocatedReadDeck read) projection hcoprime hqN (gridVolume := gridVolume) nativeTest actualDensity
local notation "comparisonError" => allocatedSlicedPhysicalComparisonError B U basis S ξ HG
  (t := t) H q (ε := ε) (η := η) (Kφ := Knative)

local instance slicedAmbientRecoveredCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

variable (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (nativePoly j))
variable (hbase : canonicalCoefficientSample U basis hb o sample =
  affineSampleCoefficientTorus U nativePoly hmem
    (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
      integerFrame) (k, x) : ℝ)))
variable (hsmallChart : ∀ a, |coefficientSamplerAmbientPoint U basis o sample a| < 1 / 2)
variable (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E W.cover → Prop,
  coefficientDeckChartEvent U bW basis hb o W.cover event
    (affineCoefficientCoverSample U nativePoly hmem W.cover
      (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
        integerFrame) (k, x) : ℝ))) ↔
    event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod W.cover))))

local notation "actualLaw" => principalAffineIntervalLaw B degree
  (allocatedPrincipalSides B U basis S) HP stepP cP hinsideP hHP
local notation "actualActive" => (fun _ : Original => crtPolynomialInputLaw primes exponent
  (fun l => padicValNat (primes l) stepG) hcoprime
  (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l))))
local notation "actualOutput" => (fun v : Original => integerLongPolynomialOutput
  (allocatedForecastPolynomial short base integerFrame (allocatedReadDeck read) projection)
  (fun k => (v (Prod.fst k) (Prod.snd k) : ℤ)) Ncrt)
local notation "κ" => ((forecastGeometricJacobian (X := X) (I := I)
  U basis R S.value gridVolume τ : ℝ) : ℂ)
local notation "actualTarget" => forecastLawDensityPhysicalTarget B U basis S actualLaw
  actualDensity selected sample xref actualActive actualOutput Ncrt gridVolume
  base box τ o hb bW

variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
variable (radius : ℝ≥0) (hradius0 : 0 < radius) (hradius3 : (3 : ℝ) ≤ radius)
variable (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
  (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ radius)
variable (chartCap : Fin m → ℝ) (hchartCap : ∀ j, 0 ≤ chartCap j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
  chartCap j * ‖v‖)
variable (hchartBudget : ∀ j, chartCap j * (((Fintype.card (I j) : ℝ) + 1) *
  (2 * (radius : ℝ) * R j)) ≤ 1 / 4)
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ box i ≤ box i)
variable (htrimbase : base ∈ trimmedIntegerBox box (spatialTrimMargin τ box))
variable (hVpos : 0 < gridVolume)
variable {Findex : Type} [Fintype Findex] {pf cf : ℝ} {Lf : ℝ≥0}
variable (F : Findex → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
variable (nativeCoeff : Findex → ℂ) (δnative : ℝ)
variable (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hpoly : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖((forecastGeometricJacobian (X := X) (I := I) U basis R S.value gridVolume τ : ℝ) : ℂ) * (forecastLawDensityPhysicalTarget B U basis S (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) HP stepP cP hinsideP hHP) (allocatedSlicedPhysicalForecastDensity B U basis S τ ξ box integerFrame HG hHG cG stepG hstepG e h0 h1 hB sample H c) (allocatedShortIntegerSelection U basis S.value) sample xref (fun _ : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => crtPolynomialInputLaw primes exponent (fun l => padicValNat (primes l) stepG) hcoprime (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l)))) (fun v : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => integerLongPolynomialOutput (allocatedForecastPolynomial (allocatedShortAxis (I := I) U basis S.value) base integerFrame (allocatedReadDeck read) (allocatedOriginalSampleCongruenceProjection B U basis S sample)) (fun k => (v (Prod.fst k) (Prod.snd k) : ℤ)) (∏ l, primes l ^ exponent l)) (∏ l, primes l ^ exponent l) gridVolume base box τ o hb bW) poly hpoly u - ∑ i, nativeCoeff i * (F i).eval box poly u‖ ≤ δnative)
variable {Pambient Eprec Rrank M : ℝ} (hPambient : 0 ≤ Pambient) (hEprec : 0 ≤ Eprec)
variable (hX : (Fintype.card X : ℝ) ≤ Pambient)
variable (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ Pambient)
variable (hLip : ((Lip * max 1 (Real.toNNReal cf) + Lf * max 1 (Real.toNNReal coverCap) : ℝ≥0) : ℝ) ≤ Real.exp Pambient)
variable (hcoverF : ∀ i, ((W.cover * (F i).cover : ℕ) : ℝ) ≤ Real.exp Pambient)
variable (hmodF : ∀ i, ((W.modulus * (F i).modulus : ℕ) : ℝ) ≤ Real.exp Pambient)
variable (hmass : ∑ i, ‖nativeCoeff i‖ ≤ M)
variable (hlarge : ∀ i, Real.exp ((max Pambient Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (box i : ℝ))
variable (hRrank : Real.exp ((max Pambient Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (box i : ℝ))
  Rrank (U j) (nativePoly j))
variable (cutoff : ℕ) (hcutoff : 0 < cutoff)
variable {D Pdecay δgrid : ℝ} (hD : 0 ≤ D)
variable (hPdecay : ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value))) + 2 : ℕ) : ℝ) ≤ Pdecay)
variable (hdecay : ∀ i (χ : AddChar ((Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value))) → ZMod (∏ l, primes l ^ exponent l)) ℂ),
  ‖finiteImageCharacteristic ((fun _ : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => crtPolynomialInputLaw primes exponent (fun l => padicValNat (primes l) stepG) hcoprime (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l)))) i) (fun x j => ((fun v : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => integerLongPolynomialOutput (allocatedForecastPolynomial (allocatedShortAxis (I := I) U basis S.value) base integerFrame (allocatedReadDeck read) (allocatedOriginalSampleCongruenceProjection B U basis S sample)) (fun k => (v (Prod.fst k) (Prod.snd k) : ℤ)) (∏ l, primes l ^ exponent l)) i x j : ZMod (∏ l, primes l ^ exponent l))) χ‖ ≤
    D * (orderOf χ : ℝ) ^ (-Pdecay))
variable (hδgrid : 0 ≤ δgrid) (hδgrid1 : δgrid ≤ 1)
variable (hgridmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) /
  forecastJointGridScale U basis R S.value box τ j ≤ δgrid)

noncomputable def allocatedSlicedPhysicalAmbientMean : ℂ :=
  𝔼 u ∈ integerBox box, W.eval box nativePoly u * (κ * actualTarget nativePoly hmem u)

noncomputable def allocatedSlicedPhysicalAmbientGridError : ℝ :=
  let lowerG := fun g => (cG g : ℝ) / S.value
  let widthG := fun g => (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value
  let frame := allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame
  let hwGne := fun g => ne_of_gt (fixedSpatialKernelProgression_width_pos S.positive
    (show (0 : ℤ) < stepG by exact_mod_cast hstepG) (hHG g))
  let slicedFrame := fixedSpatialKernelSliceFrame budget (S.value : ℝ) frame lowerG widthG
  let h0slice := fixedSpatialKernelBlock_slice_det_ne_zero e budget (S.value : ℝ) frame
    lowerG widthG false h0 hwGne
  let h1slice := fixedSpatialKernelBlock_slice_det_ne_zero e budget (S.value : ℝ) frame
    lowerG widthG true h1 hwGne
  let hδP : 0 < δ / 2 := div_pos hδ (by norm_num)
  let Cgrid := fixedSpatialOriginalForecastCap B
    (fixedSpatialKernelBlockEquiv e budget (S.value : ℝ) slicedFrame true h1slice) hδP
  let Lgrid := fixedSpatialOriginalForecastLip B
    (fixedSpatialKernelBlockEquiv e budget (S.value : ℝ) slicedFrame false h0slice)
    (fixedSpatialKernelBlockEquiv e budget (S.value : ℝ) slicedFrame true h1slice) hδP
  forecastJointGridError (Fintype.card Out)
    (Fintype.card (X ⊕ AllocatedActiveIntegerAxis U basis S.value))
    (Fintype.card (Σ j, I j)) cutoff D Lgrid Cgrid Knative δgrid

include hR hσ hs hτ hξ hbox hframe hcontainedG hH hδ hsubset hdense ν hlattice hcompact hσ1
  hradius0 hradius3 hradius hchartCap hchart hchartBudget hmargin htrimbase hVpos
  happrox hdegree hPambient hEprec hX hdim hLip hcoverF hmodF hmass hlarge hRrank hrank
  hcutoff hD hPdecay hdecay hδgrid hδgrid1 hgridmesh in

theorem allocatedFixedPath_sliced_ambient_rational_comparison :
    ‖(𝔼 u ∈ integerBox box, W.eval box nativePoly u *
        (κ * actualTarget nativePoly hmem u)) - rationalReference‖ ≤
      (2 * δnative + M * Real.exp (-Eprec)) +
        allocatedSlicedPhysicalAmbientGridError (B := B) (U := U) (basis := basis) (S := S)
          (E := E) (τ := τ) (ξ := ξ) (box := box) (integerFrame := integerFrame)
          (HG := HG) (hHG := hHG) (cG := cG) (stepG := stepG) (hstepG := hstepG)
          (e := e) (h0 := h0) (h1 := h1) (hδ := hδ) (o := o) (Lip := Lip)
          (cutoff := cutoff) (D := D) (δgrid := δgrid) := by
  let lowerP := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
    (c ⟨a, p⟩ : ℝ) / S.value
  let widthP := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
    (stepG : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
  let lowerG := fun g => (cG g : ℝ) / S.value
  let widthG := fun g => (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value
  let frame := allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame
  have hwGne : ∀ g, widthG g ≠ 0 := fun g => ne_of_gt
    (fixedSpatialKernelProgression_width_pos S.positive
      (show (0 : ℤ) < stepG by exact_mod_cast hstepG) (hHG g))
  have hδP : 0 < δ / 2 := div_pos hδ (by norm_num)
  have hPgeo := allocatedFixedPath_sliced_principal_geometry B U basis S
    stepG hstepG H c hH hδ hsubset hdense
  have hGgeo := allocatedFixedPath_sliced_kernel_geometry B U basis S
    HG hHG cG stepG hstepG hcontainedG
  have hframegeo := allocatedFixedPathKernelFrame_geometry B U basis S
    hτ hξ box hbox integerFrame hframe
  have hcomparison := fixedSpatialSliceNativeAmbientRationalMean_comparison B U basis hR hσ S
    actualLaw lowerP widthP sample xref actualActive actualOutput Ncrt gridVolume base box τ
    o hb bW W ν e budget (S.value : ℝ) frame lowerG widthG hwGne h0 h1 hB
    hs hδP hPgeo.1 hPgeo.2.1 hPgeo.2.2 hGgeo.1 hGgeo.2.1 hGgeo.2.2.1
    hσ1 radius hradius0 hradius3 hradius chartCap hchartCap hchart hchartBudget
    hframegeo.1 hframegeo.2.1 hframegeo.2.2.1 hframegeo.2.2.2 hτ hmargin htrimbase
    q hqN hm hperiod hcover hVpos F nativeCoeff δnative happrox nativePoly hdegree hmem
    hPambient hEprec hX hdim hLip hcoverF hmodF hmass hlarge hRrank hrank
    cutoff hcutoff hD hPdecay hdecay hδgrid hδgrid1 hgridmesh
  exact hcomparison

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G T : Type*} {X : Type} [Fintype T] [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "Ncrt" => (∏ l, primes l ^ exponent l)
local instance slicedCompleteNativeCRTNeZero : NeZero Ncrt :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
variable (HP stepP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (cP : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
variable (hinsideP : ∀ j (v : Fin (HP j)), 0 ≤ cP j + (stepP j : ℤ) * v.val ∧
  cP j + (stepP j : ℤ) * v.val < allocatedPrincipalSides B U basis S j)
variable (hHP : ∀ j, 0 < HP j)

variable (τ ξ : ℝ)
variable (hτ : 0 < τ)
variable (hξ : 0 < ξ)
variable (box : X → ℕ)
variable (hbox : ∀ x, 0 < box x)
variable (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) τ ξ box) 1)
variable (HG : G → ℕ)
variable (hHG : ∀ g, 2 ≤ HG g)
variable (cG : G → ℤ)
variable (stepG : ℕ)
variable (hstepG : 0 < stepG)
variable (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (e : G ≃ X ⊕ (X ⊕ T))
variable (h0 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
variable (h1 : (fixedSpatialKernelBlock e (allocatedPhysicalRootBudget B U basis S (fun _ => 0)) (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (sample : (CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n))
variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
variable {t : ℝ}
variable (ht : 0 < t)
variable (hσbound : ∀ j, |σ j| ≤ t)
variable (H : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℕ)
variable (c : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)) → ℤ)
variable (hH : ∀ j, 2 ≤ H j)
variable {δ : ℝ}
variable (hδ : 0 < δ)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (stepG : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
variable (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (stepG : ℤ) (H j)).card : ℝ))
variable (q : ℕ)
variable [NeZero q]
variable (hsizeG : ∀ g, q ≤ HG g)
variable (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1)
variable (hsize : ∀ j, q ≤ H j)
variable (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
variable {ε : ℝ}
variable (hε : 0 ≤ ε)
variable (hmesh : ∀ _j : (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val)), (stepG : ℝ) / S.value ≤ ε)
variable (hδone : δ ≤ 1)
variable (b : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val)
variable {η : ℝ}
variable (hη : 0 < η)
variable (A : ℝ≥0)
variable (hA : LipschitzWith A Real.smoothTransition)
variable (htail : |t| * polynomialMassC2Budget (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val))) (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (xref : G → IntegerScalarCubeBox Empty S.value)
variable (base : X → ℤ)
variable (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
variable (hp : ∀ l, (primes l).Prime)
variable (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
variable (hqN : q ∣ (∏ l, primes l ^ exponent l))
variable {gridVolume : ℝ} (hV : gridVolume ≠ 0)

local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "nativeTest" => W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
  (fun a => (base a : ℝ) / box a) τ
local notation "Knative" => Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
local notation "actualDensity" => allocatedSlicedPhysicalForecastDensity B U basis S τ ξ box
  integerFrame HG hHG cG stepG hstepG e h0 h1 hB sample H c
local notation "projection" => allocatedOriginalSampleCongruenceProjection B U basis S sample
local notation "sourceMean" => allocatedSlicedPhysicalSourceMean B U basis S HP stepP cP hinsideP hHP
  τ box integerFrame HG hHG cG stepG hcontainedG sample H c hH hsubset q selected base
  (allocatedReadDeck read) projection nativeTest
local notation "rationalReference" => allocatedSlicedPhysicalRationalMean B U basis S primes exponent
  HP stepP cP hinsideP hHP integerFrame cG stepG sample c q selected xref base
  (allocatedReadDeck read) projection hcoprime hqN (gridVolume := gridVolume) nativeTest actualDensity
local notation "comparisonError" => allocatedSlicedPhysicalComparisonError B U basis S ξ HG
  (t := t) H q (ε := ε) (η := η) (Kφ := Knative)

local instance slicedCompleteRecoveredCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

variable (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (nativePoly j))
variable (hbase : canonicalCoefficientSample U basis hb o sample =
  affineSampleCoefficientTorus U nativePoly hmem
    (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
      integerFrame) (k, x) : ℝ)))
variable (hsmallChart : ∀ a, |coefficientSamplerAmbientPoint U basis o sample a| < 1 / 2)
variable (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E W.cover → Prop,
  coefficientDeckChartEvent U bW basis hb o W.cover event
    (affineCoefficientCoverSample U nativePoly hmem W.cover
      (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
        integerFrame) (k, x) : ℝ))) ↔
    event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod W.cover))))

local notation "actualLaw" => principalAffineIntervalLaw B degree
  (allocatedPrincipalSides B U basis S) HP stepP cP hinsideP hHP
local notation "actualActive" => (fun _ : Original => crtPolynomialInputLaw primes exponent
  (fun l => padicValNat (primes l) stepG) hcoprime
  (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l))))
local notation "actualOutput" => (fun v : Original => integerLongPolynomialOutput
  (allocatedForecastPolynomial short base integerFrame (allocatedReadDeck read) projection)
  (fun k => (v (Prod.fst k) (Prod.snd k) : ℤ)) Ncrt)
local notation "κ" => ((forecastGeometricJacobian (X := X) (I := I)
  U basis R S.value gridVolume τ : ℝ) : ℂ)
local notation "actualTarget" => forecastLawDensityPhysicalTarget B U basis S actualLaw
  actualDensity selected sample xref actualActive actualOutput Ncrt gridVolume
  base box τ o hb bW

variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
variable (radius : ℝ≥0) (hradius0 : 0 < radius) (hradius3 : (3 : ℝ) ≤ radius)
variable (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
  (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ radius)
variable (chartCap : Fin m → ℝ) (hchartCap : ∀ j, 0 ≤ chartCap j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
  chartCap j * ‖v‖)
variable (hchartBudget : ∀ j, chartCap j * (((Fintype.card (I j) : ℝ) + 1) *
  (2 * (radius : ℝ) * R j)) ≤ 1 / 4)
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ box i ≤ box i)
variable (htrimbase : base ∈ trimmedIntegerBox box (spatialTrimMargin τ box))
variable (hVpos : 0 < gridVolume)
variable {Findex : Type} [Fintype Findex] {pf cf : ℝ} {Lf : ℝ≥0}
variable (F : Findex → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
variable (nativeCoeff : Findex → ℂ) (δnative : ℝ)
variable (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hpoly : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖((forecastGeometricJacobian (X := X) (I := I) U basis R S.value gridVolume τ : ℝ) : ℂ) * (forecastLawDensityPhysicalTarget B U basis S (principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U basis S) HP stepP cP hinsideP hHP) (allocatedSlicedPhysicalForecastDensity B U basis S τ ξ box integerFrame HG hHG cG stepG hstepG e h0 h1 hB sample H c) (allocatedShortIntegerSelection U basis S.value) sample xref (fun _ : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => crtPolynomialInputLaw primes exponent (fun l => padicValNat (primes l) stepG) hcoprime (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l)))) (fun v : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => integerLongPolynomialOutput (allocatedForecastPolynomial (allocatedShortAxis (I := I) U basis S.value) base integerFrame (allocatedReadDeck read) (allocatedOriginalSampleCongruenceProjection B U basis S sample)) (fun k => (v (Prod.fst k) (Prod.snd k) : ℤ)) (∏ l, primes l ^ exponent l)) (∏ l, primes l ^ exponent l) gridVolume base box τ o hb bW) poly hpoly u - ∑ i, nativeCoeff i * (F i).eval box poly u‖ ≤ δnative)
variable {Pambient Eprec Rrank M : ℝ} (hPambient : 0 ≤ Pambient) (hEprec : 0 ≤ Eprec)
variable (hX : (Fintype.card X : ℝ) ≤ Pambient)
variable (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ Pambient)
variable (hLip : ((Lip * max 1 (Real.toNNReal cf) + Lf * max 1 (Real.toNNReal coverCap) : ℝ≥0) : ℝ) ≤ Real.exp Pambient)
variable (hcoverF : ∀ i, ((W.cover * (F i).cover : ℕ) : ℝ) ≤ Real.exp Pambient)
variable (hmodF : ∀ i, ((W.modulus * (F i).modulus : ℕ) : ℝ) ≤ Real.exp Pambient)
variable (hmass : ∑ i, ‖nativeCoeff i‖ ≤ M)
variable (hlarge : ∀ i, Real.exp ((max Pambient Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (box i : ℝ))
variable (hRrank : Real.exp ((max Pambient Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (box i : ℝ))
  Rrank (U j) (nativePoly j))
variable (cutoff : ℕ) (hcutoff : 0 < cutoff)
variable {D Pdecay δgrid : ℝ} (hD : 0 ≤ D)
variable (hPdecay : ((Fintype.card (Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value))) + 2 : ℕ) : ℝ) ≤ Pdecay)
variable (hdecay : ∀ i (χ : AddChar ((Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value))) → ZMod (∏ l, primes l ^ exponent l)) ℂ),
  ‖finiteImageCharacteristic ((fun _ : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => crtPolynomialInputLaw primes exponent (fun l => padicValNat (primes l) stepG) hcoprime (fun l v => ((Sum.elim cG c v : ℤ) : ZMod (primes l ^ exponent l)))) i) (fun x j => ((fun v : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)) => integerLongPolynomialOutput (allocatedForecastPolynomial (allocatedShortAxis (I := I) U basis S.value) base integerFrame (allocatedReadDeck read) (allocatedOriginalSampleCongruenceProjection B U basis S sample)) (fun k => (v (Prod.fst k) (Prod.snd k) : ℤ)) (∏ l, primes l ^ exponent l)) i x j : ZMod (∏ l, primes l ^ exponent l))) χ‖ ≤
    D * (orderOf χ : ℝ) ^ (-Pdecay))
variable (hδgrid : 0 ≤ δgrid) (hδgrid1 : δgrid ≤ 1)
variable (hgridmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) /
  forecastJointGridScale U basis R S.value box τ j ≤ δgrid)

include hR hσ hs ht hσbound hδ hsubset hdense hsizeG hsmallG hsize hsmall hε hmesh
  hδone b hη hA htail hp hV hτ hξ hbox hframe hmem hdegree hbase hsmallChart hread
  hm hperiod hcover hqN ν hlattice hcompact hσ1 hradius0 hradius3 hradius hchartCap hchart hchartBudget
  hmargin htrimbase hVpos happrox hPambient hEprec hX hdim hLip hcoverF hmodF hmass
  hlarge hRrank hrank hcutoff hD hPdecay hdecay hδgrid hδgrid1 hgridmesh in

theorem allocatedFixedPath_sliced_native_ambient_comparison :
    ‖allocatedSlicedNativeEvalMean B U basis S W base integerFrame box nativePoly
        HP stepP cP hinsideP hHP HG hHG cG stepG hcontainedG H c hH hsubset -
      (𝔼 u ∈ integerBox box, W.eval box nativePoly u *
        (κ * actualTarget nativePoly hmem u))‖ ≤
      comparisonError + ((2 * δnative + M * Real.exp (-Eprec)) +
        allocatedSlicedPhysicalAmbientGridError (B := B) (U := U) (basis := basis) (S := S)
          (E := E) (τ := τ) (ξ := ξ) (box := box) (integerFrame := integerFrame)
          (HG := HG) (hHG := hHG) (cG := cG) (stepG := stepG) (hstepG := hstepG)
          (e := e) (h0 := h0) (h1 := h1) (hδ := hδ) (o := o) (Lip := Lip)
          (cutoff := cutoff) (D := D) (δgrid := δgrid)) := by
  have hsource := allocatedFixedPath_sliced_recovered_native_rational_comparison
    B U basis hR hσ S primes exponent HP stepP cP hinsideP hHP τ ξ hτ hξ box hbox
    integerFrame hframe HG hHG cG stepG hstepG hcontainedG e h0 h1 hB sample hs ht
    hσbound H c hH hδ hsubset hdense q hsizeG hsmallG hsize hsmall hε hmesh hδone
    b hη A hA htail hb o bW W hm hperiod hcover xref base read hp hcoprime hqN hV
    nativePoly hmem hdegree hbase hsmallChart hread
  have hamb := allocatedFixedPath_sliced_ambient_rational_comparison
    (B := B) (U := U) (basis := basis) (hR := hR) (hσ := hσ)
    (S := S) (primes := primes) (exponent := exponent) (HP := HP) (stepP := stepP)
    (cP := cP) (hinsideP := hinsideP) (hHP := hHP) (τ := τ) (ξ := ξ)
    (hτ := hτ) (hξ := hξ) (box := box) (hbox := hbox) (integerFrame := integerFrame)
    (hframe := hframe) (HG := HG) (hHG := hHG) (cG := cG) (stepG := stepG)
    (hstepG := hstepG) (hcontainedG := hcontainedG) (e := e) (h0 := h0) (h1 := h1)
    (hB := hB) (sample := sample) (hs := hs) (H := H) (c := c)
    (hH := hH) (hδ := hδ) (hsubset := hsubset) (hdense := hdense) (q := q)
    (hb := hb) (o := o) (bW := bW) (W := W) (hm := hm)
    (hperiod := hperiod) (hcover := hcover) (xref := xref) (base := base) (read := read)
    (hcoprime := hcoprime) (hqN := hqN) (nativePoly := nativePoly) (hmem := hmem) (hdegree := hdegree)
    (ν := ν) (hσ1 := hσ1) (radius := radius) (hradius0 := hradius0) (hradius3 := hradius3)
    (hradius := hradius) (chartCap := chartCap) (hchartCap := hchartCap) (hchart := hchart) (hchartBudget := hchartBudget)
    (hmargin := hmargin) (htrimbase := htrimbase) (hVpos := hVpos) (F := F) (nativeCoeff := nativeCoeff)
    (δnative := δnative) (happrox := happrox) (hPambient := hPambient) (hEprec := hEprec) (hX := hX)
    (hdim := hdim) (hLip := hLip) (hcoverF := hcoverF) (hmodF := hmodF) (hmass := hmass)
    (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank) (cutoff := cutoff) (hcutoff := hcutoff)
    (hD := hD) (hPdecay := hPdecay) (hdecay := hdecay) (hδgrid := hδgrid) (hδgrid1 := hδgrid1)
    (hgridmesh := hgridmesh)
  rw [norm_sub_rev] at hamb
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hsource hamb)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualSlicedForecastLateData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

variable {Vact Out : Type*} [Fintype Vact] [DecidableEq Vact] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_sliced_separateTail_continuous_rational_source
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (poly : Out → MvPolynomial (Vact ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (Vact → ZMod N))
    (T : ℕ) (hT : 0 < T)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * T : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt)
    (Ptail Ctail : ℝ) (hPtail : 1 ≤ Ptail)
    (hsPtail : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Ptail)
    (hstrideTail : ∀ a b v,
      (step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ) ≤ Ptail)
    (hCtail : 0 ≤ Ctail)
    (htailactual : ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail)
    {Cdecay Pdecay : ℝ} (hCdecay : 0 ≤ Cdecay)
    (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)
    (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U basis S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay))
    {SmoothCoord : Type*} [PseudoMetricSpace SmoothCoord]
    (density : SmoothCoord → ℝ) (Hdensity : ℝ) (hHdensity : 1 ≤ Hdensity)
    (hdensity : ∀ y, ‖density y‖ ≤ Hdensity)
    (densityLip : ℝ≥0) (hdensityLip : LipschitzWith densityLip density) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let law := p.fiberLaw map
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val
          (progressionPrincipalResidue B (layerSamplerDegree I n) step c (orderOf χ.val) r.val)
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds Nt Vt Ct Lt Ht) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (Hdensity : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (Hdensity : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ Hdensity * ((T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith (densityLip + Fintype.card A * Lt) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U basis S selected coefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (height a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / height a)‖ ≤
          Hdensity * (Ctail ^ Fintype.card A * (Cdecay / T) +
            (T : ℝ) ^ (Fintype.card Out + 1) * δout) := by
  intro p map law Ch Pos height weight
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
    dsimp only [Pos]
    infer_instance
  obtain ⟨e, he, hrest⟩ := exists_forecastInactive_sliced_continuous_rational_source
    B U basis hR hσ S H step c hH hsubset selected hselected poly N pRat T hT
    δ P Hchild hδ hreg hsmall hgrid coefficients hcoefficients hσ1 L hL hP hsP
    hstride hB Cactual δout Q Nt Vt Ct Ht Lt hCactual hCtNonneg hδout hQ hnumerics
    hCdecay hPdecay hdecay density Hdensity hHdensity hdensity densityLip hdensityLip
  refine ⟨e, he, ?_⟩
  intro Term coeff factor
  refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, ?_⟩
  intro x z outPoint y
  have hcap := forecastInactive_sliced_fixed_grid_mass_le
    B U basis hR hσ S H step c hH hsubset selected hselected δ Ptail Hchild hδ hreg hsmall hgrid
    coefficients hcoefficients L hL hPtail hsPtail hstrideTail hB Ctail hCtail
    htailactual x z
  exact (hrest.2.2.2 x z outPoint y).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hcap (div_nonneg hCdecay (Nat.cast_nonneg T))) le_rfl)
      (zero_le_one.trans hHdensity))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

variable {Vact : Type*} [Fintype Vact] [DecidableEq Vact]
variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)

local instance slicedSeparateTailCharOrderNeZero (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_sliced_separateTail_native_source
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (poly : Out → MvPolynomial (Vact ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (Vact → ZMod N))
    (T : ℕ) (hT : 0 < T)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * T : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt)
    (Ptail Ctail : ℝ) (hPtail : 1 ≤ Ptail)
    (hsPtail : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Ptail)
    (hstrideTail : ∀ a b v,
      (step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ) ≤ Ptail)
    (hCtail : 0 ≤ Ctail)
    (htailactual : ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail)
    {Cdecay Pdecay : ℝ} (hCdecay : 0 ≤ Cdecay)
    (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)
    (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U basis S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay))
    (density : ((Spatial → ℝ) × (Active → ℝ)) → ℝ)
    (cap lip : ℝ≥0) (hbound : ∀ y, |density y| ≤ (cap : ℝ))
    (hLips : LipschitzWith lip density)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ) (hτ : 0 < τ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) w‖ ≤ forward j * ‖w‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (radius : ℝ≥0) (hr : 0 < radius) (hr3 : (3 : ℝ) ≤ radius)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ radius)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm w‖ ≤ inverse j * ‖w‖)
    (hbudget : ∀ j, inverse j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (radius : ℝ) * R j)) ≤ 1 / 4)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let law := p.fiberLaw map
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val
          (progressionPrincipalResidue B (layerSamplerDegree I n) step c (orderOf χ.val) r.val)
    let Hdensity : ℝ := (cap : ℝ) + 1
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * Lt) * Lspatial
    let Lcoord := K * ∑ j, forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * radius)) * Lcoord
    ∀ {Pnative : ℝ}, 0 ≤ Pnative →
      (T : ℝ) * Vt ^ Fintype.card A ≤ Real.exp Pnative →
      (Lfactor : ℝ) ≤ Real.exp Pnative → (Lcoord : ℝ) ≤ Real.exp Pnative →
      (Lcut : ℝ) ≤ Real.exp Pnative →
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds Nt Vt Ct Lt Ht) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (Hdensity : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      ∃ twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
        ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩,
        (∀ t, (twists t).modulus = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2 ∧
          (twists t).cover = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2) ∧
        (∑ t : Term, ‖(2 : ℂ) * coeff t‖) ≤
          2 * Hdensity * ((T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A) ∧
        ∀ (x : G → IntegerScalarCubeBox Empty S.value)
          (physicalPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hphysical : ∀ j v, coefficients (physicalPoly j) v ∈ U j) (u : X → ℤ),
          ‖forecastLawDensityPhysicalTarget B U basis S law density selected sample x (fun _ => pRat)
            (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
            N (∏ a, (height a : ℝ)) base physicalN τ o hb bW physicalPoly hphysical u -
              ∑ t : Term, ((2 : ℂ) * coeff t) * (twists t).eval physicalN physicalPoly u‖ ≤
            Hdensity * (Ctail ^ Fintype.card A * (Cdecay / T) +
              (T : ℝ) ^ (Fintype.card Out + 1) * δout) := by
  intro p map law Ch Pos height weight Hdensity Lspatial Lfactor Lcoord Lcut
    Pnative hPnative hperiod hfactor hcoord hcut
  have hHdensity : 1 ≤ Hdensity := by dsimp only [Hdensity]; linarith [cap.property]
  have hdensity : ∀ y, ‖density y‖ ≤ Hdensity := fun y =>
    (show ‖density y‖ ≤ (cap : ℝ) by simpa only [Real.norm_eq_abs] using hbound y).trans
      (by dsimp only [Hdensity]; linarith)
  have hcoefficients := allocatedOriginalSampleInactiveCoefficients_supported
    B selected U basis hR hσ S sample hs
  obtain ⟨e, he, hmass, _, _, herror⟩ :=
    exists_forecastInactive_sliced_separateTail_continuous_rational_source
      B U basis hR hσ S H step c hH hsubset selected hselected poly N pRat T hT
      δ P Hchild hδ hreg hsmall hgrid
      (allocatedOriginalSampleInactiveCoefficients B selected sample) hcoefficients
      hσ1 L hL hP hsP hstride hB Cactual δout Q Nt Vt Ct Ht Lt hCactual hCtNonneg hδout hQ hnumerics
      Ptail Ctail hPtail hsPtail hstrideTail hCtail htailactual
      hCdecay hPdecay hdecay density Hdensity hHdensity hdensity lip hLips
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by dsimp only [Pos]; infer_instance
  let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
  let _ : Fintype Term := by dsimp only [Term]; infer_instance
  let coeff := fun t : Term => (Hdensity : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
  have hperiodTerm (t : Term) :
      ((orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2 : ℕ) : ℝ) ≤ Real.exp Pnative := by
    have horder : (orderOf t.1.val : ℝ) ≤ T :=
      Nat.cast_le.mpr (Finset.mem_filter.mp t.1.property).2
    have hsite := commonSitePeriod_le_pow (e t.1 t.2.1) (he t.1 t.2.1)
      (fun _ => le_rfl) t.2.2
    rw [Nat.cast_mul]
    exact (mul_le_mul horder hsite (Nat.cast_nonneg _) (Nat.cast_nonneg T)).trans hperiod
  obtain ⟨twists, hmod, htransfer⟩ := exists_forecastDensityBufferedNativeExpansion
    B U basis hR S density cap lip hbound hLips selected hR1
    (fun t : Term => t.1.val) (fun t : Term => e t.1 t.2.1)
    (fun t a => he t.1 t.2.1 a) (fun t : Term => t.2.2) ∅ base physicalN τ hτ
    o bW hb forward hforward K hK radius hr inverse hinverse hchart hbudget
    hPnative hperiodTerm hfactor hcoord hcut
  refine ⟨e, he, twists, hmod, ?_, ?_⟩
  · simpa only [mul_assoc] using forecastPhysicalBufferedCoefficientMass coeff hmass
  · intro x physicalPoly hphysical
    let target := forecastLawDensityPhysicalTarget B U basis S law density selected sample x (fun _ => pRat)
      (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
      N (∏ a, (height a : ℝ)) base physicalN τ o hb bW physicalPoly hphysical
    have hε : 0 ≤ Hdensity * (Ctail ^ Fintype.card A * (Cdecay / T) +
        (T : ℝ) ^ (Fintype.card Out + 1) * δout) := by positivity
    apply (htransfer physicalPoly hphysical coeff target
      (Hdensity * ((T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A))
      (Hdensity * (Ctail ^ Fintype.card A * (Cdecay / T) +
        (T : ℝ) ^ (Fintype.card Out + 1) * δout))
      hmass hε ?_ ?_).2
    · intro u hu
      exact forecastLawDensityPhysicalTarget_cutoff_of_active_support
        B U basis S law density selected sample x (fun _ => pRat)
        (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
        N (∏ a, (height a : ℝ)) base physicalN τ o hb bW
        hR hσ hs hσ1 hexhaustive hactive radius hr hr3 hradius
        inverse hinverse hchart hbudget physicalPoly hphysical u hu
    · intro u w deck hdeck hquarter
      exact forecastLawDensityPhysicalApproximation B U basis S law density selected sample x
        (fun _ => pRat)
        (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
        N (∏ a, (height a : ℝ)) base physicalN τ o hb bW
        (fun t : Term => t.1.val) (fun t : Term => e t.1 t.2.1)
        (fun t : Term => t.2.2) ∅ coeff cap (herror x)
        physicalPoly hphysical u w deck hdeck hquarter

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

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
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

attribute [local instance] ScalarSiteExpansion.termFinite

theorem exists_actualFixedSpatialSlicedForecast_native_source
    (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres)
    (T : ℕ) (hT : 0 < T) (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ i v, δ * allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ ≤
        (slice.principalLength ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ)) ∧
       (∀ i v, 0 < slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩)))
    (hP : 1 ≤ P) (hprimitive : scalarCubePrimitiveEnvelope Empty s.L 1 0 T ≤ P)
    (hstride : ∀ a b0 v, ((slice.principalStep
      ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v⟩ * T : ℕ) : ℝ) ≤ P)
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCt : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt)
    (Ptail Ctail : ℝ) (hPtail : 1 ≤ Ptail)
    (hsPtail : scalarCubePrimitiveEnvelope Empty s.L 1 0 1 ≤ Ptail)
    (hstrideTail : ∀ a b v,
      (slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ) ≤ Ptail)
    (hCtail : 0 ≤ Ctail)
    (htailactual : ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail)
    :
    let cap := fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) s.hδslice
    let lip := fixedSpatialOriginalForecastLip B (slice.slicedBlockEquiv false)
      (slice.slicedBlockEquiv true) s.hδslice
    let H : ℝ := cap + 1
    let Lfactor := (lip + Fintype.card A * Lt) * max ⟨8 / τ, div_nonneg (by norm_num) s.hτ.le⟩ 1
    let Lcoord := s.K * ∑ j, s.forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * s.radius)) * Lcoord
    let Out := Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
    let Cdecay := (((slice.path.Rbad * ∏ p : slice.path.primes,
      p.val ^ slice.path.prescribed p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) * modularRankChargeFactor m))
    ∀ {Pnative : ℝ}, 0 ≤ Pnative →
      (T : ℝ) * Vt ^ Fintype.card A ≤ Real.exp Pnative →
      (Lfactor : ℝ) ≤ Real.exp Pnative → (Lcoord : ℝ) ≤ Real.exp Pnative →
      (Lcut : ℝ) ≤ Real.exp Pnative →
    ∃ (Term : Type) (_ : Fintype Term) (coeff : Term → ℂ)
      (twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
        ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩),
      (∑ t, ‖coeff t‖) ≤ s.κ * (2 * H * ((T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A)) ∧
      ∀ u : integerBox physicalN,
        ‖slice.target selected s.hBactive o bW hb originalpoly hmem s.κ u -
          ∑ t, coeff t * (twists t).eval physicalN
            (slice.path.physicalPolynomial originalpoly) u.val‖ ≤
          s.κ * (H * (Ctail ^ Fintype.card A * (Cdecay / T) +
            (T : ℝ) ^ (Fintype.card Out + 1) * δout)) := by
  classical
  intro cap lip H Lfactor Lcoord Lcut Out Cdecay Pnative hPnative hperiod hfactor hcoord hcut
  let path := slice.path
  let _ := path.primeNeZero
  let N := ∏ p : path.primes, p.val ^ path.exponent p.val
  let _ : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
  let _ (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
    ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩
  let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
    path.base path.noise (allocatedReadDeck path.read)
    (fun j a => allocatedReadProjection path.read ⟨j,a.val⟩)
  let pRat := crtPolynomialInputLaw (fun p : path.primes => p.val)
    (fun p : path.primes => path.exponent p.val) (fun p : path.primes => path.prescribed p.val)
    (primePower_crt_coprime (fun p : path.primes => p.val)
      (fun p : path.primes => path.exponent p.val)
      (fun p => path.prime p.val p.property) Subtype.val_injective) path.origin
  have hgrid (a : A) : allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩ := by
    exact (s.hsmall a).trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree (selected a).1).trans (Nat.le_succ _)))
  have hdecay (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ) :=
    allocatedForecastPolynomial_crt_decay_of_bad_product
      (allocatedShortAxis (I := I) U b S.value) path.noise (allocatedReadDeck path.read)
      (fun j a => allocatedReadProjection path.read ⟨j,a.val⟩) spatial kernel block
      s.hm path.primes path.exponent path.prescribed path.prime
      (modularForecastRankConstant m Dmod : ℝ) (Nat.cast_nonneg _) path.Rbad path.hbad
      path.base path.origin (fun k => (y k.1 k.2 : ℤ)) χ
  have hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) :=
    allocatedCongruenceForecastRankConstant_dimension
      (allocatedShortAxis (I := I) U b S.value) s.hm Dmod s.hDmod
  obtain ⟨hbound, hLips⟩ := slice.density_bounds s.hBactive s.hδslice
  have habs : ∀ y, |slice.density s.hBactive y| ≤ (cap : ℝ) := by
    simpa only [Real.norm_eq_abs] using hbound
  obtain ⟨e, he, twists, hmod, hmass, herror⟩ :=
    exists_forecastInactive_sliced_separateTail_native_source
      B U b hR hσ S slice.principalLength slice.principalStep slice.principalStart
      slice.principalLength_pos slice.principalSupport selected s.hselected poly N pRat T hT
      δ P Hchild hδ hreg s.hsmall hgrid path.sample path.hs s.hσ1 s.L s.hL
      hP hprimitive hstride s.hB Cactual δout Q Nt Vt Ct Ht Lt
      hCactual hCt hδout hQ hnumerics
      Ptail Ctail hPtail hsPtail hstrideTail hCtail htailactual
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hPdecay hdecay
      (slice.density s.hBactive) cap lip habs hLips
      (slice.density_active_support s.hBactive s.hδslice)
      s.hR1 path.base physicalN τ s.hτ o bW hb s.forward s.hforward s.K s.hK
      s.radius (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) s.hr3))
      s.hr3 s.hradius s.inverse s.hinverse s.hchart s.hbudget s.hexhaustive
      hPnative hperiod hfactor hcoord hcut
  let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
    slice.principalLength slice.principalLength_pos
  let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
  let Pos := fun χ : Ch =>
    {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
      0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by dsimp only [Pos]; infer_instance
  let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
  let _ : Fintype Term := by dsimp only [Term]; infer_instance
  let weight := fun (χ : Ch) (r : Pos χ) =>
    (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
      forecastInactiveCharacterCoefficient poly N pRat χ.val
        (progressionPrincipalResidue B (layerSamplerDegree I n)
          slice.principalStep slice.principalStart (orderOf χ.val) r.val)
  let coeff₀ := fun t : Term => (2 : ℂ) * ((H : ℂ) *
    forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2)
  refine ⟨Term, inferInstance, fun t => (s.κ : ℂ) * coeff₀ t, twists, ?_, ?_⟩
  · calc
      _ = s.κ * ∑ t, ‖coeff₀ t‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.hκ,
          Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass s.hκ
  · intro u
    have hh := herror path.commonTuple (path.physicalPolynomial originalpoly)
      (path.physicalPolynomial_mem originalpoly hmem) u.val
    have heq := slice.principalLaw_eq_contained
    rw [← heq] at hh
    have scaled := mul_le_mul_of_nonneg_left hh s.hκ
    simpa only [ActualFixedSpatialSlicedForecastPath.target, coeff₀, H, mul_assoc,
      ← Finset.mul_sum, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg s.hκ] using scaled

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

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
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))

namespace ActualFixedSpatialSlicedForecastPath

noncomputable def targetAt
    {Ppath Pbad Ppres : ℝ}
    (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice Ppath Pbad Ppres)
    (selected : A → Σ j : Fin m, Fin (n j))
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ)
    (u : X → ℤ) : ℂ := by
  let : ∀ p : slice.path.primes, NeZero p.val := slice.path.primeNeZero
  let N := ∏ p : slice.path.primes, p.val ^ slice.path.exponent p.val
  let : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
  let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
    slice.path.base slice.path.noise (allocatedReadDeck slice.path.read)
    (fun j a => allocatedReadProjection slice.path.read ⟨j,a.val⟩)
  let pRat := crtPolynomialInputLaw (fun p : slice.path.primes => p.val)
    (fun p : slice.path.primes => slice.path.exponent p.val)
    (fun p : slice.path.primes => slice.path.prescribed p.val)
    (primePower_crt_coprime (fun p : slice.path.primes => p.val)
      (fun p : slice.path.primes => slice.path.exponent p.val)
      (fun p => slice.path.prime p.val p.property) Subtype.val_injective) slice.path.origin
  exact (κ : ℂ) * forecastLawDensityPhysicalTarget B U b S slice.principalLaw
    (slice.density hBactive) selected slice.path.sample slice.path.commonTuple (fun _ => pRat)
    (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
    N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    slice.path.base physicalN τ o hb bW (slice.path.physicalPolynomial originalpoly)
    (slice.path.physicalPolynomial_mem originalpoly hmem) u

@[simp] theorem targetAt_eq_target
    {Ppath Pbad Ppres : ℝ}
    (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice Ppath Pbad Ppres)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ)
    (u : integerBox physicalN) :
    slice.targetAt selected hBactive o bW hb originalpoly hmem κ u.val =
      slice.target selected hBactive o bW hb originalpoly hmem κ u := rfl

end ActualFixedSpatialSlicedForecastPath

attribute [local instance] ScalarSiteExpansion.termFinite

theorem exists_actualFixedSpatialSlicedForecast_universal_native_source
    (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres)
    (T : ℕ) (hT : 0 < T) (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ i v, δ * allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ ≤
        (slice.principalLength ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ)) ∧
       (∀ i v, 0 < slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩)))
    (hP : 1 ≤ P) (hprimitive : scalarCubePrimitiveEnvelope Empty s.L 1 0 T ≤ P)
    (hstride : ∀ a b0 v, ((slice.principalStep
      ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v⟩ * T : ℕ) : ℝ) ≤ P)
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCt : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt)
    (Ptail Ctail : ℝ) (hPtail : 1 ≤ Ptail)
    (hsPtail : scalarCubePrimitiveEnvelope Empty s.L 1 0 1 ≤ Ptail)
    (hstrideTail : ∀ a b v,
      (slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ) ≤ Ptail)
    (hCtail : 0 ≤ Ctail)
    (htailactual : ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail)
    :
    let cap := fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) s.hδslice
    let lip := fixedSpatialOriginalForecastLip B (slice.slicedBlockEquiv false)
      (slice.slicedBlockEquiv true) s.hδslice
    let H : ℝ := cap + 1
    let Lfactor := (lip + Fintype.card A * Lt) * max ⟨8 / τ, div_nonneg (by norm_num) s.hτ.le⟩ 1
    let Lcoord := s.K * ∑ j, s.forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * s.radius)) * Lcoord
    let Out := Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
    let Cdecay := (((slice.path.Rbad * ∏ p : slice.path.primes,
      p.val ^ slice.path.prescribed p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) * modularRankChargeFactor m))
    ∀ {Pnative : ℝ}, 0 ≤ Pnative →
      (T : ℝ) * Vt ^ Fintype.card A ≤ Real.exp Pnative →
      (Lfactor : ℝ) ≤ Real.exp Pnative → (Lcoord : ℝ) ≤ Real.exp Pnative →
      (Lcut : ℝ) ≤ Real.exp Pnative →
    ∃ (Term : Type) (_ : Fintype Term) (coeff : Term → ℂ)
      (twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
        ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩),
      (∑ t, ‖coeff t‖) ≤ s.κ * (2 * H * ((T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A)) ∧
      ∀ (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (u : X → ℤ),
        ‖slice.targetAt selected s.hBactive o bW hb originalpoly hmem s.κ u -
          ∑ t, coeff t * (twists t).eval physicalN
            (slice.path.physicalPolynomial originalpoly) u‖ ≤
          s.κ * (H * (Ctail ^ Fintype.card A * (Cdecay / T) +
            (T : ℝ) ^ (Fintype.card Out + 1) * δout)) := by
  classical
  intro cap lip H Lfactor Lcoord Lcut Out Cdecay Pnative hPnative hperiod hfactor hcoord hcut
  let path := slice.path
  let _ := path.primeNeZero
  let N := ∏ p : path.primes, p.val ^ path.exponent p.val
  let _ : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
  let _ (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
    ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩
  let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
    path.base path.noise (allocatedReadDeck path.read)
    (fun j a => allocatedReadProjection path.read ⟨j,a.val⟩)
  let pRat := crtPolynomialInputLaw (fun p : path.primes => p.val)
    (fun p : path.primes => path.exponent p.val) (fun p : path.primes => path.prescribed p.val)
    (primePower_crt_coprime (fun p : path.primes => p.val)
      (fun p : path.primes => path.exponent p.val)
      (fun p => path.prime p.val p.property) Subtype.val_injective) path.origin
  have hgrid (a : A) : allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩ := by
    exact (s.hsmall a).trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree (selected a).1).trans (Nat.le_succ _)))
  have hdecay (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ) :=
    allocatedForecastPolynomial_crt_decay_of_bad_product
      (allocatedShortAxis (I := I) U b S.value) path.noise (allocatedReadDeck path.read)
      (fun j a => allocatedReadProjection path.read ⟨j,a.val⟩) spatial kernel block
      s.hm path.primes path.exponent path.prescribed path.prime
      (modularForecastRankConstant m Dmod : ℝ) (Nat.cast_nonneg _) path.Rbad path.hbad
      path.base path.origin (fun k => (y k.1 k.2 : ℤ)) χ
  have hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) :=
    allocatedCongruenceForecastRankConstant_dimension
      (allocatedShortAxis (I := I) U b S.value) s.hm Dmod s.hDmod
  obtain ⟨hbound, hLips⟩ := slice.density_bounds s.hBactive s.hδslice
  have habs : ∀ y, |slice.density s.hBactive y| ≤ (cap : ℝ) := by
    simpa only [Real.norm_eq_abs] using hbound
  obtain ⟨e, he, twists, hmod, hmass, herror⟩ :=
    exists_forecastInactive_sliced_separateTail_native_source
      B U b hR hσ S slice.principalLength slice.principalStep slice.principalStart
      slice.principalLength_pos slice.principalSupport selected s.hselected poly N pRat T hT
      δ P Hchild hδ hreg s.hsmall hgrid path.sample path.hs s.hσ1 s.L s.hL
      hP hprimitive hstride s.hB Cactual δout Q Nt Vt Ct Ht Lt
      hCactual hCt hδout hQ hnumerics
      Ptail Ctail hPtail hsPtail hstrideTail hCtail htailactual
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hPdecay hdecay
      (slice.density s.hBactive) cap lip habs hLips
      (slice.density_active_support s.hBactive s.hδslice)
      s.hR1 path.base physicalN τ s.hτ o bW hb s.forward s.hforward s.K s.hK
      s.radius (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) s.hr3))
      s.hr3 s.hradius s.inverse s.hinverse s.hchart s.hbudget s.hexhaustive
      hPnative hperiod hfactor hcoord hcut
  let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
    slice.principalLength slice.principalLength_pos
  let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
  let Pos := fun χ : Ch =>
    {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
      0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by dsimp only [Pos]; infer_instance
  let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
  let _ : Fintype Term := by dsimp only [Term]; infer_instance
  let weight := fun (χ : Ch) (r : Pos χ) =>
    (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
      forecastInactiveCharacterCoefficient poly N pRat χ.val
        (progressionPrincipalResidue B (layerSamplerDegree I n)
          slice.principalStep slice.principalStart (orderOf χ.val) r.val)
  let coeff₀ := fun t : Term => (2 : ℂ) * ((H : ℂ) *
    forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2)
  refine ⟨Term, inferInstance, fun t => (s.κ : ℂ) * coeff₀ t, twists, ?_, ?_⟩
  · calc
      _ = s.κ * ∑ t, ‖coeff₀ t‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.hκ,
          Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass s.hκ
  · intro originalpoly hmem u
    have hh := herror path.commonTuple (path.physicalPolynomial originalpoly)
      (path.physicalPolynomial_mem originalpoly hmem) u
    have heq := slice.principalLaw_eq_contained
    rw [← heq] at hh
    have scaled := mul_le_mul_of_nonneg_left hh s.hκ
    simpa only [ActualFixedSpatialSlicedForecastPath.targetAt, coeff₀, H, mul_assoc,
      ← Finset.mul_sum, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg s.hκ] using scaled

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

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

structure ActualFixedSpatialSlicedAdmissiblePath where
  slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
    Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres
  regular : ∀ a, (∃ b0 v0,
    allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < q.Hchild) ∨
    ((∀ i v, q.δ * allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ ≤
      (slice.principalLength ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ)) ∧
     (∀ i v, 0 < slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩))
  stride : ∀ a i v,
    (slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ) ≤ q.Ptail
  kernelWidth : ∀ g, Real.exp (-q.v) ≤ slice.kernelWidth g

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

theorem exists_actualFixedSpatialSlicedForecastFamily_of_numerics :
    let Path := ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s q
    ∃ data : Path → ActualForecastData physicalN originalpoly q.Pnative q.massLog q.capLog q.E,
      ∀ path, (data path).target =
        path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data path).centerConstant = fun j => (path.slice.path.center j).val := by
  classical
  intro Path
  have hT1 : (1 : ℝ) ≤ q.T := by exact_mod_cast q.hT
  have hPsite : 1 ≤ q.Ptail * q.T := by
    simpa only [one_mul] using mul_le_mul q.hPtail hT1 (by norm_num : (0 : ℝ) ≤ 1)
      (zero_le_one.trans q.hPtail)
  have hprimitive : scalarCubePrimitiveEnvelope Empty s.L 1 0 q.T ≤ q.Ptail * q.T := by
    have hx := scalarCubePrimitiveEnvelope_le_scaled Empty s.L 1 0 (show 1 ≤ q.T from q.hT)
    simp only [Fintype.card_empty, zero_add, pow_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right
      (s.hprimitiveCap.trans q.hprimitive) (Nat.cast_nonneg _))
  let Out := Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
  have hOut : Fintype.card Out + 1 ≤ Dmod + 1 := by
    apply Nat.add_le_add_right
    change Fintype.card (Sigma _) ≤ Dmod
    rw [Fintype.card_sigma]
    exact (allocatedCongruenceRankOutput_sum_card_le (X := X) (E := Eout)
      s.hm (allocatedShortAxis (I := I) U b S.value)).trans s.hDmod
  have hpow : (q.T : ℝ) ^ (Fintype.card Out + 1) ≤ (q.T : ℝ) ^ (Dmod + 1) :=
    pow_le_pow_right₀ hT1 hOut
  have hdata : ∀ member : Path, ∃ data : ActualForecastData physicalN originalpoly
      q.Pnative q.massLog q.capLog q.E,
      data.target = member.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        data.centerConstant = fun j => (member.slice.path.center j).val := by
    intro member
    let slice := member.slice
    let cap := fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) s.hδslice
    let lip := fixedSpatialOriginalForecastLip B (slice.slicedBlockEquiv false)
      (slice.slicedBlockEquiv true) s.hδslice
    let H : ℝ := cap + 1
    let Cdecay := (((slice.path.Rbad * ∏ p : slice.path.primes,
      p.val ^ slice.path.prescribed p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) * modularRankChargeFactor m))
    have hH0 : 0 ≤ H := by dsimp only [H]; positivity
    have hC0 : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hC : Cdecay ≤ actualSlicedForecastDecayBudget s :=
      forecastModularCharge_exp_bound m Dmod slice.path.Rbad
        (∏ p : slice.path.primes, p.val ^ slice.path.prescribed p.val)
        slice.path.RbadBound slice.path.presBound
    obtain ⟨hH, hlip, _, _⟩ := slice.density_uniform_budget s.hBactive s.hP s.hδslice
      s.hδsliceInv s.hX (s.haxes.trans s.hDP) s.hblocks q.hv member.kernelWidth
    change H ≤ actualSlicedForecastDensityBudget s q.v at hH
    change (lip : ℝ) ≤ actualSlicedForecastDensityBudget s q.v at hlip
    have hstride : ∀ a i v, ((slice.principalStep
        ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ * q.T : ℕ) : ℝ) ≤ q.Ptail * q.T := by
      intro a i v
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (member.stride a i v) (Nat.cast_nonneg _)
    have hfactor : (((lip + Fintype.card A * q.Lt) *
        max ⟨8 / τ, div_nonneg (by norm_num) s.hτ.le⟩ 1 : ℝ≥0) : ℝ) ≤ Real.exp q.Pnative := by
      change ((lip : ℝ) + Fintype.card A * (q.Lt : ℝ)) * max (8 / τ) 1 ≤ _
      exact (mul_le_mul_of_nonneg_right (add_le_add hlip le_rfl)
        (le_trans zero_le_one (le_max_right (8 / τ) 1))).trans q.hfactor
    obtain ⟨Term, hTerm, coeff, twists, hmass, herror⟩ :=
      exists_actualFixedSpatialSlicedForecast_native_source selected s o bW hb originalpoly hmem slice
        q.T q.hT q.δ (q.Ptail * q.T) q.Hchild q.hδ member.regular hPsite hprimitive hstride
        q.Cactual q.δout q.Q q.Nt q.Vt q.Ct q.Ht q.Lt q.hCactual q.hCt q.hδout q.hQ q.hnumerics
        q.Ptail q.Ctail q.hPtail (s.hprimitiveCap.trans q.hprimitive)
        member.stride q.hCtail q.htailactual q.hPnative q.hperiod hfactor q.hcoord q.hcut
    let _ := hTerm
    have hmfinal : (∑ t, ‖coeff t‖) ≤ Real.exp q.massLog := hmass.trans (le_trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_right hpow (pow_nonneg q.hCt _))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg q.hCt _))
          (mul_nonneg (by norm_num) (Real.exp_nonneg _))) s.hκ) q.hmass)
    have hcap : ∀ u, ‖slice.target selected s.hBactive o bW hb originalpoly hmem s.κ u‖ ≤
        Real.exp q.capLog := by
      intro u
      have hc := ActualFixedSpatialSlicedForecastPath.target_norm_le s slice q.δ q.Hchild q.hδ member.regular
        q.Ptail q.Ctail q.hPtail q.hprimitive member.stride q.hCtail q.htailactual
        o bW hb originalpoly hmem u
      have hcapH : (cap : ℝ) ≤ actualSlicedForecastDensityBudget s q.v := by
        exact (le_add_of_nonneg_right zero_le_one).trans hH
      exact hc.trans ((mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcapH s.hκ)
          (pow_nonneg q.hCtail _))
        (add_le_add le_rfl hC) (add_nonneg zero_le_one hC0)
        (mul_nonneg (mul_nonneg s.hκ (Real.exp_nonneg _)) (pow_nonneg q.hCtail _))).trans q.hcap)
    have hefinal : ∀ u : integerBox physicalN,
        ‖slice.target selected s.hBactive o bW hb originalpoly hmem s.κ u -
          ∑ t, coeff t * (twists t).eval physicalN
            (slice.path.physicalPolynomial originalpoly) u.val‖ ≤ Real.exp (-q.E) := by
      intro u
      apply (herror u).trans
      apply le_trans _ q.herror
      apply mul_le_mul_of_nonneg_left _ s.hκ
      apply mul_le_mul hH
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _))
            (pow_nonneg q.hCtail _))
          (mul_le_mul_of_nonneg_right hpow q.hδout.le)
      · exact add_nonneg (mul_nonneg (pow_nonneg q.hCtail _)
          (div_nonneg hC0 (Nat.cast_nonneg _)))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) q.hδout.le)
      · exact Real.exp_nonneg _
    refine ⟨{
      target := slice.target selected s.hBactive o bW hb originalpoly hmem s.κ
      centerConstant := fun j => (slice.path.center j).val
      Term := Term
      coefficient := coeff
      twists := twists
      cap := hcap
      mass := hmfinal
      approximation := hefinal }, rfl, rfl⟩
  choose data hdataSpec using hdata
  exact ⟨data, hdataSpec⟩

theorem exists_actualFixedSpatialSlicedForecastFamily_option_of_numerics :
    let Path := ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s q
    ∃ data : Option Path → ActualForecastData physicalN originalpoly q.Pnative q.massLog q.capLog q.E,
      (∀ path, (data (some path)).target =
        path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data (some path)).centerConstant = fun j => (path.slice.path.center j).val) ∧
      (data none).target = (fun _ => 0) ∧
      (data none).centerConstant = (fun _ _ => 0) ∧
      (∀ f v, ‖(data f).target v‖ ≤ Real.exp q.capLog) ∧
      (∀ f, (∑ i, ‖(data f).coefficient i‖) ≤ Real.exp q.massLog) ∧
      (∀ f v, ‖(data f).target v - ∑ i, (data f).coefficient i *
        ((data f).twists i).eval physicalN
          (fun j => subtractConstant ((data f).centerConstant j) (originalpoly j)) v.val‖ ≤
        Real.exp (-q.E)) := by
  intro Path
  obtain ⟨data, hdata⟩ := exists_actualFixedSpatialSlicedForecastFamily_of_numerics
    (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
    (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
    s q o bW hb originalpoly hmem
  exact ⟨actualForecastOptionFamily data, hdata, rfl, rfl, actualForecastOptionFamily_bounds data⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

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

theorem exists_actualFixedSpatialSlicedForecastUniversalFamily_of_numerics :
    let Path := ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s q
    ∃ data : Path → ActualForecastData physicalN originalpoly q.Pnative q.massLog q.capLog q.E,
      ∀ path, (data path).target =
        path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data path).centerConstant = (fun j => (path.slice.path.center j).val) ∧
        ∀ (poly' : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hm' : ∀ j d, coefficients (poly' j) d ∈ U j) (u : X → ℤ),
          ‖path.slice.targetAt selected s.hBactive o bW hb poly' hm' s.κ u -
            ∑ t, (data path).coefficient t * ((data path).twists t).eval physicalN
              (fun j => subtractConstant ((data path).centerConstant j) (poly' j)) u‖ ≤
            Real.exp (-q.E) := by
  classical
  intro Path
  have hT1 : (1 : ℝ) ≤ q.T := by exact_mod_cast q.hT
  have hPsite : 1 ≤ q.Ptail * q.T := by
    simpa only [one_mul] using mul_le_mul q.hPtail hT1 (by norm_num : (0 : ℝ) ≤ 1)
      (zero_le_one.trans q.hPtail)
  have hprimitive : scalarCubePrimitiveEnvelope Empty s.L 1 0 q.T ≤ q.Ptail * q.T := by
    have hx := scalarCubePrimitiveEnvelope_le_scaled Empty s.L 1 0 (show 1 ≤ q.T from q.hT)
    simp only [Fintype.card_empty, zero_add, pow_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right
      (s.hprimitiveCap.trans q.hprimitive) (Nat.cast_nonneg _))
  let Out := Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
  have hOut : Fintype.card Out + 1 ≤ Dmod + 1 := by
    apply Nat.add_le_add_right
    change Fintype.card (Sigma _) ≤ Dmod
    rw [Fintype.card_sigma]
    exact (allocatedCongruenceRankOutput_sum_card_le (X := X) (E := Eout)
      s.hm (allocatedShortAxis (I := I) U b S.value)).trans s.hDmod
  have hpow : (q.T : ℝ) ^ (Fintype.card Out + 1) ≤ (q.T : ℝ) ^ (Dmod + 1) :=
    pow_le_pow_right₀ hT1 hOut
  have hdata : ∀ member : Path, ∃ data : ActualForecastData physicalN originalpoly
      q.Pnative q.massLog q.capLog q.E,
      data.target = member.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        data.centerConstant = (fun j => (member.slice.path.center j).val) ∧
        ∀ (poly' : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hm' : ∀ j d, coefficients (poly' j) d ∈ U j) (u : X → ℤ),
          ‖member.slice.targetAt selected s.hBactive o bW hb poly' hm' s.κ u -
            ∑ t, data.coefficient t * (data.twists t).eval physicalN
              (fun j => subtractConstant (data.centerConstant j) (poly' j)) u‖ ≤
            Real.exp (-q.E) := by
    intro member
    let slice := member.slice
    let cap := fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) s.hδslice
    let lip := fixedSpatialOriginalForecastLip B (slice.slicedBlockEquiv false)
      (slice.slicedBlockEquiv true) s.hδslice
    let H : ℝ := cap + 1
    let Cdecay := (((slice.path.Rbad * ∏ p : slice.path.primes,
      p.val ^ slice.path.prescribed p.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) * modularRankChargeFactor m))
    have hH0 : 0 ≤ H := by dsimp only [H]; positivity
    have hC0 : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hC : Cdecay ≤ actualSlicedForecastDecayBudget s :=
      forecastModularCharge_exp_bound m Dmod slice.path.Rbad
        (∏ p : slice.path.primes, p.val ^ slice.path.prescribed p.val)
        slice.path.RbadBound slice.path.presBound
    obtain ⟨hH, hlip, _, _⟩ := slice.density_uniform_budget s.hBactive s.hP s.hδslice
      s.hδsliceInv s.hX (s.haxes.trans s.hDP) s.hblocks q.hv member.kernelWidth
    change H ≤ actualSlicedForecastDensityBudget s q.v at hH
    change (lip : ℝ) ≤ actualSlicedForecastDensityBudget s q.v at hlip
    have hstride : ∀ a i v, ((slice.principalStep
        ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ * q.T : ℕ) : ℝ) ≤ q.Ptail * q.T := by
      intro a i v
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (member.stride a i v) (Nat.cast_nonneg _)
    have hfactor : (((lip + Fintype.card A * q.Lt) *
        max ⟨8 / τ, div_nonneg (by norm_num) s.hτ.le⟩ 1 : ℝ≥0) : ℝ) ≤ Real.exp q.Pnative := by
      change ((lip : ℝ) + Fintype.card A * (q.Lt : ℝ)) * max (8 / τ) 1 ≤ _
      exact (mul_le_mul_of_nonneg_right (add_le_add hlip le_rfl)
        (le_trans zero_le_one (le_max_right (8 / τ) 1))).trans q.hfactor
    obtain ⟨Term, hTerm, coeff, twists, hmass, herror⟩ :=
      exists_actualFixedSpatialSlicedForecast_universal_native_source selected s o bW hb slice
        q.T q.hT q.δ (q.Ptail * q.T) q.Hchild q.hδ member.regular hPsite hprimitive hstride
        q.Cactual q.δout q.Q q.Nt q.Vt q.Ct q.Ht q.Lt q.hCactual q.hCt q.hδout q.hQ q.hnumerics
        q.Ptail q.Ctail q.hPtail (s.hprimitiveCap.trans q.hprimitive)
        member.stride q.hCtail q.htailactual q.hPnative q.hperiod hfactor q.hcoord q.hcut
    let _ := hTerm
    have hmfinal : (∑ t, ‖coeff t‖) ≤ Real.exp q.massLog := hmass.trans (le_trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_right hpow (pow_nonneg q.hCt _))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg q.hCt _))
          (mul_nonneg (by norm_num) (Real.exp_nonneg _))) s.hκ) q.hmass)
    have hcap : ∀ u, ‖slice.target selected s.hBactive o bW hb originalpoly hmem s.κ u‖ ≤
        Real.exp q.capLog := by
      intro u
      have hc := ActualFixedSpatialSlicedForecastPath.target_norm_le s slice q.δ q.Hchild q.hδ member.regular
        q.Ptail q.Ctail q.hPtail q.hprimitive member.stride q.hCtail q.htailactual
        o bW hb originalpoly hmem u
      have hcapH : (cap : ℝ) ≤ actualSlicedForecastDensityBudget s q.v := by
        exact (le_add_of_nonneg_right zero_le_one).trans hH
      exact hc.trans ((mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcapH s.hκ)
          (pow_nonneg q.hCtail _))
        (add_le_add le_rfl hC) (add_nonneg zero_le_one hC0)
        (mul_nonneg (mul_nonneg s.hκ (Real.exp_nonneg _)) (pow_nonneg q.hCtail _))).trans q.hcap)
    have hefinal : ∀ (poly' : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (hm' : ∀ j d, coefficients (poly' j) d ∈ U j) (u : X → ℤ),
        ‖slice.targetAt selected s.hBactive o bW hb poly' hm' s.κ u -
          ∑ t, coeff t * (twists t).eval physicalN
            (slice.path.physicalPolynomial poly') u‖ ≤ Real.exp (-q.E) := by
      intro poly' hm' u
      apply (herror poly' hm' u).trans
      apply le_trans _ q.herror
      apply mul_le_mul_of_nonneg_left _ s.hκ
      apply mul_le_mul hH
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _))
            (pow_nonneg q.hCtail _))
          (mul_le_mul_of_nonneg_right hpow q.hδout.le)
      · exact add_nonneg (mul_nonneg (pow_nonneg q.hCtail _)
          (div_nonneg hC0 (Nat.cast_nonneg _)))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) q.hδout.le)
      · exact Real.exp_nonneg _
    refine ⟨{
      target := slice.target selected s.hBactive o bW hb originalpoly hmem s.κ
      centerConstant := fun j => (slice.path.center j).val
      Term := Term
      coefficient := coeff
      twists := twists
      cap := hcap
      mass := hmfinal
      approximation := fun u => hefinal originalpoly hmem u.val }, rfl, rfl, hefinal⟩
  choose data hdataSpec using hdata
  exact ⟨data, hdataSpec⟩

theorem exists_actualFixedSpatialSlicedForecastUniversalFamily_option_of_numerics :
    let Path := ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s q
    ∃ data : Option Path → ActualForecastData physicalN originalpoly q.Pnative q.massLog q.capLog q.E,
      (∀ path, (data (some path)).target =
        path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data (some path)).centerConstant = fun j => (path.slice.path.center j).val) ∧
      (data none).target = (fun _ => 0) ∧
      (data none).centerConstant = (fun _ _ => 0) ∧
      (∀ f v, ‖(data f).target v‖ ≤ Real.exp q.capLog) ∧
      (∀ f, (∑ i, ‖(data f).coefficient i‖) ≤ Real.exp q.massLog) ∧
      (∀ f v, ‖(data f).target v - ∑ i, (data f).coefficient i *
        ((data f).twists i).eval physicalN
          (fun j => subtractConstant ((data f).centerConstant j) (originalpoly j)) v.val‖ ≤
        Real.exp (-q.E)) ∧
      (∀ f (poly' : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hm' : ∀ j d, coefficients (poly' j) d ∈ U j) (u : X → ℤ),
        ‖(match f with
            | none => 0
            | some path => path.slice.targetAt selected s.hBactive o bW hb poly' hm' s.κ u) -
          ∑ t, (data f).coefficient t * ((data f).twists t).eval physicalN
            (fun j => subtractConstant ((data f).centerConstant j) (poly' j)) u‖ ≤
          Real.exp (-q.E)) := by
  intro Path
  obtain ⟨data, hdata⟩ := exists_actualFixedSpatialSlicedForecastUniversalFamily_of_numerics
    (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
    (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
    s q o bW hb originalpoly hmem
  refine ⟨actualForecastOptionFamily data, ?_, rfl, rfl,
    (actualForecastOptionFamily_bounds data).1,
    (actualForecastOptionFamily_bounds data).2.1,
    (actualForecastOptionFamily_bounds data).2.2, ?_⟩
  · intro path
    exact ⟨(hdata path).1, (hdata path).2.1⟩
  · intro f poly' hm' u
    cases f with
    | none =>
      have hsum (f : Empty → ℂ) : (∑ t, f t) = 0 :=
        Finset.sum_eq_zero (fun t _ => isEmptyElim t)
      change ‖(0 : ℂ) - (∑ t : Empty, _)‖ ≤ _
      rw [hsum, sub_zero, norm_zero]
      exact Real.exp_nonneg (-q.E)
    | some path => exact (hdata path).2.2 poly' hm' u

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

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
variable {s} {qEarly : ActualFixedSpatialSlicedForecastNumerics s}

namespace ActualFixedSpatialSlicedAdmissiblePath

def withNumerics (path : ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qEarly)
    (qLate : ActualFixedSpatialSlicedForecastNumerics s)
    (hδ : qEarly.δ = qLate.δ) (hH : qEarly.Hchild = qLate.Hchild)
    (hv : qEarly.v = qLate.v) (hTail : qEarly.Ptail = qLate.Ptail) :
    ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qLate where
  slice := path.slice
  regular := by simpa only [hδ, hH] using path.regular
  stride := by simpa only [hTail] using path.stride
  kernelWidth := by simpa only [hv] using path.kernelWidth

omit [Fintype Tsp] in
@[simp] theorem withNumerics_slice (path : ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qEarly)
    (qLate : ActualFixedSpatialSlicedForecastNumerics s)
    (hδ : qEarly.δ = qLate.δ) (hH : qEarly.Hchild = qLate.Hchild)
    (hv : qEarly.v = qLate.v) (hTail : qEarly.Ptail = qLate.Ptail) :
    (path.withNumerics qLate hδ hH hv hTail).slice = path.slice := rfl

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

@[simp] theorem withNumerics_target (path : ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qEarly)
    (qLate : ActualFixedSpatialSlicedForecastNumerics s)
    (hδ : qEarly.δ = qLate.δ) (hH : qEarly.Hchild = qLate.Hchild)
    (hv : qEarly.v = qLate.v) (hTail : qEarly.Ptail = qLate.Ptail) :
    (path.withNumerics qLate hδ hH hv hTail).slice.target
      selected s.hBactive o bW hb originalpoly hmem s.κ =
    path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ := rfl

@[simp] theorem withNumerics_targetAt (path : ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qEarly)
    (qLate : ActualFixedSpatialSlicedForecastNumerics s)
    (hδ : qEarly.δ = qLate.δ) (hH : qEarly.Hchild = qLate.Hchild)
    (hv : qEarly.v = qLate.v) (hTail : qEarly.Ptail = qLate.Ptail) :
    (path.withNumerics qLate hδ hH hv hTail).slice.targetAt
      selected s.hBactive o bW hb originalpoly hmem s.κ =
    path.slice.targetAt selected s.hBactive o bW hb originalpoly hmem s.κ := rfl

end ActualFixedSpatialSlicedAdmissiblePath

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

theorem actualSlicedForecastOptionFamily_accuracy_transport
    (qLate : ActualFixedSpatialSlicedForecastNumerics s)
    (hδ : qEarly.δ = qLate.δ) (hH : qEarly.Hchild = qLate.Hchild)
    (hv : qEarly.v = qLate.v) (hTail : qEarly.Ptail = qLate.Ptail)
    (dataEarly : Option (ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qEarly) →
      ActualForecastData physicalN originalpoly qEarly.Pnative qEarly.massLog qEarly.capLog qEarly.E)
    (dataLate : Option (ActualFixedSpatialSlicedAdmissiblePath
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qLate) →
      ActualForecastData physicalN originalpoly qLate.Pnative qLate.massLog qLate.capLog qLate.E)
    (hdataEarly : ∀ path, (dataEarly (some path)).target =
      path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
      (dataEarly (some path)).centerConstant = fun j => (path.slice.path.center j).val)
    (hdataLate : ∀ path, (dataLate (some path)).target =
      path.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
      (dataLate (some path)).centerConstant = fun j => (path.slice.path.center j).val)
    (hnoneEarly : (dataEarly none).target = fun _ => 0)
    (hnoneLate : (dataLate none).target = fun _ => 0)
    (hcenterEarly : (dataEarly none).centerConstant = fun _ _ => 0)
    (hcenterLate : (dataLate none).centerConstant = fun _ _ => 0) :
    ∀ f, (dataLate (f.map (fun path => path.withNumerics qLate hδ hH hv hTail))).target =
        (dataEarly f).target ∧
      (dataLate (f.map (fun path => path.withNumerics qLate hδ hH hv hTail))).centerConstant =
        (dataEarly f).centerConstant := by
  intro f
  cases f with
  | none => exact ⟨hnoneLate.trans hnoneEarly.symm, hcenterLate.trans hcenterEarly.symm⟩
  | some path =>
    exact ⟨(hdataLate (path.withNumerics qLate hδ hH hv hTail)).1.trans
        (hdataEarly path).1.symm,
      (hdataLate (path.withNumerics qLate hδ hH hv hTail)).2.trans
        (hdataEarly path).2.symm⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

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
variable (qEarly qLate : ActualFixedSpatialSlicedForecastNumerics s)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

variable (member : ActualFixedSpatialSlicedAdmissiblePath
  (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
  (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN) s qEarly)
variable (hδ : qEarly.δ = qLate.δ) (hH : qEarly.Hchild = qLate.Hchild)
variable (hv : qEarly.v = qLate.v) (hPtail : qEarly.Ptail = qLate.Ptail)

include hδ hH hv hPtail in

theorem exists_actualSlicedForecast_late_data :
    ∃ data : ActualForecastData physicalN originalpoly qLate.Pnative qLate.massLog qLate.capLog qLate.E,
      data.target = member.slice.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
      data.centerConstant = (fun j => (member.slice.path.center j).val) ∧
      ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
        ‖member.slice.targetAt selected s.hBactive o bW hb poly hm s.κ u -
          ∑ t, data.coefficient t * (data.twists t).eval physicalN
            (fun j => subtractConstant (data.centerConstant j) (poly j)) u‖ ≤ Real.exp (-qLate.E) := by
  obtain ⟨family, hfamily⟩ := exists_actualFixedSpatialSlicedForecastUniversalFamily_of_numerics
    (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
    (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
    s qLate o bW hb originalpoly hmem
  let lateMember := member.withNumerics qLate hδ hH hv hPtail
  exact ⟨family lateMember, hfamily lateMember⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFrozenTaggedTwistStepDrop
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.VectorPolynomial
open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (hσ1 : ∀ j, σ j ≤ 1)
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

include hσ1 hC hchart

theorem allocatedLayerSupported_polynomial_variation
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (x y : LayerSamplerVariables G I n B → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ k, |x k| ≤ layerSamplerBox B U b S k)
    (hy : ∀ k, |y k| ≤ layerSamplerBox B U b S k)
    (hxy : ∀ k, |x k - y k| ≤ layerSamplerBox B U b S k * δ) (i : J j) :
    |mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x i -
      mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 y i| ≤
      (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) * δ := by
  rw [← mixedLiftPolynomial_eval, ← mixedLiftPolynomial_eval]
  apply abs_eval_sub_eval_normalized_mass_bound _ _
    (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)) x y
    (allocatedLayerSupported_normalized_mass_uniform B U b o hR hσ S hσ1 C hC hchart
      hsmall j a ha i) hδ hx hy hxy
  exact (mixedLiftPolynomial_degree (euclideanSubspace (U j)) (b j) (o j) Subtype.val
    a (fun d => d.property) i).trans (by omega)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist
open scoped NNReal

variable {X : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem eval_sub_eval_of_component_dist
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (u v : X → ℤ) {ε : ℝ}
    (hres : (fun i => (u i : ZMod W.modulus)) = (fun i => (v i : ZMod W.modulus)))
    (hspatial : dist (fun i => (u i : ℝ) / N i) (fun i => (v i : ℝ) / N i) ≤ ε)
    (htag : dist (physicalGridFactorInput W.cover poly (fun i => (u i : ℝ)))
      (physicalGridFactorInput W.cover poly (fun i => (v i : ℝ))) ≤ ε) :
    ‖W.eval N poly u - W.eval N poly v‖ ≤ (L : ℝ) * ε := by
  have hdist := W.smooth_lipschitz.dist_le_mul
    (fun i => (u i : ℝ) / N i, physicalGridFactorInput W.cover poly (fun i => (u i : ℝ)))
    (fun i => (v i : ℝ) / N i, physicalGridFactorInput W.cover poly (fun i => (v i : ℝ)))
  have hbound : ‖W.smooth (fun i => (u i : ℝ) / N i,
      physicalGridFactorInput W.cover poly (fun i => (u i : ℝ))) -
      W.smooth (fun i => (v i : ℝ) / N i,
      physicalGridFactorInput W.cover poly (fun i => (v i : ℝ)))‖ ≤ (L : ℝ) * ε := by
    rw [dist_eq_norm, Prod.dist_eq] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (max_le hspatial htag) L.coe_nonneg)
  simp only [eval, hres, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_right (W.mask_bound _) (norm_nonneg _)).trans
    (by simpa only [one_mul] using hbound)

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold BooleanCubeKernel
open VectorPolynomial
open scoped TensorProduct BigOperators NNReal

theorem exists_native_twist_variation_slice_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K : Type*}
      [Fintype K] [DecidableEq K] [Nonempty K]
      {P : K → ℕ} {q : ℕ} (S : ResidueBoxSlice P q) (_hq : 0 < q)
      (hlen : ∀ k, 0 < S.length k) {p : ℝ} (_hp : 0 ≤ p)
      (_hS : ∀ k, Real.exp (-p) * (P k : ℝ) ≤ S.length k)
      (_hP : ∀ k, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤ (P k : ℝ))
      {M : ℕ} (_hM : 0 < M) (_hperiod : (M : ℝ) ≤ Real.exp p)
      (twist : integerBox P → ℂ) (_htwist : ∀ t, ‖twist t‖ ≤ 1)
      {variation : ℝ} (_hvariation_nonneg : 0 ≤ variation)
      (_hvariation_bound : variation ≤ Real.exp p)
      (_hvariation : ∀ u v : integerBox P,
        (∀ k, (u.val k : ZMod M) = (v.val k : ZMod M)) →
        ∀ δ : ℝ, 0 ≤ δ →
        (∀ k, |(u.val k : ℝ) / P k - (v.val k : ℝ) / P k| ≤ δ) →
        ‖twist u - twist v‖ ≤ variation * δ)
      {LG MG : Type u} [LieRing LG] [LieAlgebra ℚ LG] [LieRing MG] [LieAlgebra ℚ MG]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
      [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
      (D : RationalFilteredNilmanifold LG s d) (E : RationalFilteredNilmanifold MG s e)
      (V : D.Niltest (fun _ : K => 1)) (W : E.Niltest (fun _ : K => 1))
      (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p) (_hWnorm : W.normBound ≤ 1)
      (η : LG →ₗ[ℚ] ℚ) (θ : MG →ₗ[ℚ] ℚ)
      (_hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
      (_hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
      (_hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        V.observable (z • x) = CircleFourier.character
          ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x)
      (_hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
        W.observable (z • x) = CircleFourier.character
          ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x)
      (_hK : (Fintype.card K : ℝ) ≤ p)
      (_hbias : Real.exp (-p) ≤ ‖(S.fullSliceLaw hlen).complexMean (fun t =>
        star (twist t) *
          (V.eval t.val * W.eval t.val))‖),
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra LG MG))) ℚ (PairAlgebra LG MG))
        (ω : Fin (finrank ℚ (PairAlgebra LG MG)) → ℕ)
        (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (b '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤
          (p + 2 + C) ^ C) ∧
        (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
          (pairFrequency η θ) (fun k => (P k : ℝ))
          (pairOrbitSymbol D E V.orbit W.orbit b ω hF)
          ((p + 2 + C) ^ C + (s : ℝ) * (9 * p + 23)) := by
  obtain ⟨C, hC, hstep⟩ := exists_native_pair_affine_cell_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro K _ _ _ P q S hq hlen p hp hS hP M hM hperiod twist htwist
    variation hvariation_nonneg hvariation_bound hvariation
    LG MG _ _ _ _ d e _ _ _ _ _ _ _ _
    D E V W hV hW hWnorm η θ hηheight hθheight hη hθ hK hbias
  have hbudget : 0 ≤ (p + 2 + C) ^ C := by positivity
  have hPfreeze (k : K) : Real.exp (p + (3 * (2 * p + 2) + 16)) ≤ (P k : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hP k)
  have hperiod' : ((M : ℕ) : ℝ) ≤ Real.exp (2 * p + 2) :=
    hperiod.trans (Real.exp_le_exp.mpr (by linarith))
  have hfreeze : ∀ u v : integerBox P,
      (∀ k, (u.val k : ZMod M) = (v.val k : ZMod M)) →
      (∀ k, |(u.val k : ℝ) / P k - (v.val k : ℝ) / P k| ≤
        2 * (Real.exp (-(2 * (2 * p + 2))) / 4)) →
      ‖twist u - twist v‖ ≤ variation *
        (2 * (Real.exp (-(2 * (2 * p + 2))) / 4)) := by
    intro u v hres hnear
    exact hvariation u v hres _ (by positivity) hnear
  obtain ⟨T, hTq, hTlen, hTside, hcorr⟩ :=
    NormalizedPolynomialTwist.exists_niltest_pair_correlation_subrectangle_of_variation
      S hq hlen (by linarith : 0 ≤ 2 * p + 2) hS hPfreeze hM hperiod'
      twist htwist hfreeze V W hV hWnorm (Real.exp_pos (-p)) hbias
  have herror : Real.exp p *
      (variation * (2 * (Real.exp (-(2 * (2 * p + 2))) / 4))) ≤
      Real.exp (-p) / 4 := by
    convert nativeTwistedSlice_freezing_error hp hvariation_nonneg hvariation_bound
      (by norm_num : (0 : ℝ) ≤ 1) (le_refl (1 : ℝ)) using 1
    ring
  have hbias' : Real.exp (-(p + 2)) ≤ ‖𝔼 x ∈ translatedIntegerBox (0 : K → ℤ) T.length,
      V.eval (fun k => ((q * M : ℕ) : ℤ) * x k + T.start k) *
        W.eval (fun k => ((q * M : ℕ) : ℤ) * x k + T.start k)‖ :=
    (nativeTwistedSlice_bias_precision p).trans (by linarith)
  have hTside' (k : K) : Real.exp (-(7 * p + 22)) * (P k : ℝ) ≤ T.length k := by
    simpa only [show p + (3 * (2 * p + 2) + 16) = 7 * p + 22 by ring] using hTside k
  have hlong (k : K) : Real.exp ((p + 2 + C) ^ C) ≤ (T.length k : ℝ) := by
    calc
      _ = Real.exp (-(7 * p + 22)) * Real.exp ((p + 2 + C) ^ C + 7 * p + 22) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-(7 * p + 22)) * (P k : ℝ) :=
        mul_le_mul_of_nonneg_left (hP k) (Real.exp_nonneg _)
      _ ≤ _ := hTside' k
  have hPpos (k : K) : (0 : ℝ) < P k := (Real.exp_pos _).trans_le (hP k)
  have hphysical (k : K) : Real.exp (-(7 * p + 22)) *
      ((P k : ℝ) / (q * M : ℕ)) ≤ T.length k := by
    apply le_trans _ (hTside' k)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact div_le_self (hPpos k).le (by exact_mod_cast hTq)
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have htwo : 2 ≤ S.length k₀ := by
    have he := S.length_large_of_cost hS hPfreeze k₀
    have ht := Real.add_one_le_exp (3 * (2 * p + 2) + 16)
    have : (2 : ℝ) ≤ S.length k₀ := by linarith
    exact_mod_cast this
  have hstride : ((q * M : ℕ) : ℝ) ≤ Real.exp (2 * p + 1) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (2 * Real.exp p) * Real.exp p :=
        mul_le_mul (S.stride_le_twice_exp_cost k₀ htwo (hS k₀)) hperiod
          (Nat.cast_nonneg _) (by positivity)
      _ ≤ Real.exp 1 * (Real.exp p * Real.exp p) := by
        have := Real.add_one_le_exp 1
        nlinarith [mul_pos (Real.exp_pos p) (Real.exp_pos p)]
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp' : p ≤ p + 2 := by linarith
  obtain ⟨b, ω, hF, hb, hf⟩ := hstep D E V W (by linarith : 2 ≤ p + 2)
    (by linarith : 0 ≤ 7 * p + 22) (by linarith : 0 ≤ 2 * p + 1)
    (hV.mono hp') (hW.mono hp') _ hTq hstride (fun k => (T.start k : ℤ)) η θ
    (fun i => (hηheight i).trans hp') (fun i => (hθheight i).trans hp') hη hθ
    0 T.length (fun k => (P k : ℝ)) hTlen hPpos (hK.trans hp') hlong hphysical hbias'
  refine ⟨b, ω, hF, hb, ?_⟩
  convert hf using 1; ring

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem AllocatedCenteredFramedRecoveredSampleAt.twist_variation
    [Fintype X]
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (x y : LayerSamplerVariables G I n B → ℤ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ k, |(x k : ℝ)| ≤ layerSamplerBox B U b S k)
    (hy : ∀ k, |(y k : ℝ)| ≤ layerSamplerBox B U b S k)
    (hxy : ∀ k, |(x k : ℝ) - (y k : ℝ)| ≤ layerSamplerBox B U b S k * δ)
    (hmod : ∀ k, (x k : ZMod W.modulus) = (y k : ZMod W.modulus))
    (hcover : ∀ k, (x k : ZMod W.cover) = (y k : ZMod W.cover)) :
    ‖W.eval N poly (jointIntegerPhysicalSite x (a, v)) -
      W.eval N poly (jointIntegerPhysicalSite y (a, v))‖ ≤
      (L : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) * δ := by
  let D : ℝ := (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
    ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hε : 0 ≤ D * δ := mul_nonneg hD hδ
  have htag := h.integerFullChart_torus_dist B U b hb o S hR hσ poly hm hp c a v sample read
    W.cover W.cover_pos x y hcover hε
    (fun j i => allocatedLayerSupported_polynomial_variation B U b o hR hσ S hσ1 C hC hchart
      hsmall j (sample j) (h.2.2.1 j).2 _ _ hδ hx hy hxy i)
  have htag' : dist (physicalGridFactorInput W.cover poly (fun z => (jointIntegerPhysicalSite x (a, v) z : ℝ)))
      (physicalGridFactorInput W.cover poly (fun z => (jointIntegerPhysicalSite y (a, v) z : ℝ))) ≤ (1 + D) * δ := by
    apply htag.trans
    have hc : (1 : ℝ) ≤ W.cover := by exact_mod_cast W.cover_pos
    exact (div_le_self hε hc).trans (by nlinarith)
  have hspatial := narrowSpatial_jointPhysicalSite_normalized_dist_le_cell
    (allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)) hτ hτ1 hξ N hN
    (layerSamplerBox B U b S)
    (fun k => (by norm_num : (0 : ℝ) ≤ 1).trans (layerSamplerBox_one_le B U b S k))
    (layerSamplerBox_sum_le_zero_root_budget B U b S) a v hv x y hδ hxy
  have hres : (fun z => (jointIntegerPhysicalSite x (a, v) z : ZMod W.modulus)) =
      (fun z => (jointIntegerPhysicalSite y (a, v) z : ZMod W.modulus)) := by
    funext z
    simp only [jointIntegerPhysicalSite, Pi.add_apply, integerPhysicalSite,
      Int.cast_add, Int.cast_sum, Int.cast_mul, hmod]
  have hout := W.eval_sub_eval_of_component_dist N poly _ _ hres
    (hspatial.trans (show δ ≤ (1 + D) * δ by nlinarith)) htag'
  exact hout.trans_eq (by dsimp [D]; ring)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G X : Type*} [Fintype G] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem AllocatedCenteredFramedRecoveredSampleAt.frozen_twist_variation
    [Fintype X]
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)

    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i <
      Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val)
    (x y : integerBox (fun i : {i // keep i} =>
      Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val))
    (hres : ∀ i, (x.val i : ZMod (W.modulus * W.cover)) = (y.val i : ZMod (W.modulus * W.cover)))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcell : ∀ i, |(x.val i : ℝ) /
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val : ℕ) : ℝ) -
      (y.val i : ℝ) /
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val : ℕ) : ℝ)| ≤ δ) :
    ‖W.eval N poly (integerSampledSpatial
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) x.val) -
      W.eval N poly (integerSampledSpatial
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) y.val)‖ ≤
      (L : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) * δ := by
  classical
  let xx := finiteSplitPoint keep x.val fixed
  let yy := finiteSplitPoint keep y.val fixed
  have hT : ∀ i, 0 < layerSamplerBox B U b S i :=
    fun i => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S i)
  have hxy : ∀ i, |(xx i : ℝ) - (yy i : ℝ)| ≤ layerSamplerBox B U b S i * δ := by
    intro i
    by_cases hi : keep i
    · have hc := hcell ⟨i, hi⟩
      rw [← allocatedParameterBox_side_eq B U b S i, ← sub_div, abs_div,
        abs_of_pos (hT i)] at hc
      simpa only [xx, yy, finiteSplitPoint, dite_eq_left hi, mul_comm] using
        (div_le_iff₀ (hT i)).mp hc
    · simp only [xx, yy, finiteSplitPoint, dite_eq_right hi, sub_self, abs_zero]
      exact mul_nonneg (hT i).le hδ
  have hmod : ∀ i, (xx i : ZMod W.modulus) = (yy i : ZMod W.modulus) := by
    intro i
    by_cases hi : keep i
    · have hc := congrArg (ZMod.castHom (dvd_mul_right W.modulus W.cover) (ZMod W.modulus))
        (hres ⟨i, hi⟩)
      simpa only [map_intCast, xx, yy, finiteSplitPoint, dite_eq_left hi] using hc
    · simp only [xx, yy, finiteSplitPoint, dite_eq_right hi]
  have hcover : ∀ i, (xx i : ZMod W.cover) = (yy i : ZMod W.cover) := by
    intro i
    by_cases hi : keep i
    · have hc := congrArg (ZMod.castHom (dvd_mul_left W.cover W.modulus) (ZMod W.cover))
        (hres ⟨i, hi⟩)
      simpa only [map_intCast, xx, yy, finiteSplitPoint, dite_eq_left hi] using hc
    · simp only [xx, yy, finiteSplitPoint, dite_eq_right hi]
  rw [allocatedFrozenIntegerFullChart_spatial, allocatedFrozenIntegerFullChart_spatial]
  exact h.twist_variation B U b hb o S hR hσ poly hm hp c a N hN hτ hτ1 hξ v hv sample read
    hσ1 C hC hchart hsmall W xx yy hδ
    (allocatedFrozenParameterBox_bound B U b S keep fixed hfixed x.val x.property)
    (allocatedFrozenParameterBox_bound B U b S keep fixed hfixed y.val y.property)
    hxy hmod hcover

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial RationalFilteredNilmanifold
open scoped BigOperators NNReal Classical TensorProduct

theorem exists_allocated_frozen_tagged_twist_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I Deck J : Fin m → Type*}
      [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      (hbtag : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j)))
      (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U btag R σ)
      (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j d, coefficients (poly j) d ∈ U j)
      (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
      (c : ∀ j, U j) (a : X → ℤ) (N : X → ℕ) (_hN : ∀ x, 0 < N x)
      {τ ξ : ℝ} (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (_hξ : ξ ≤ 1)
      (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
      (_hv : v ∈ rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U btag S (fun _ => 0)) τ ξ N) 1)
      (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
      (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ)
      (_hread : AllocatedCenteredFramedRecoveredSampleAt B U btag hbtag o S hR hσ poly hm c a v sample read)
      (_hσ1 : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (_hCgeo : ∀ j, 0 ≤ Cgeo j)
      (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
      (_hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
      {periodCap coverCap : ℝ} {L : ℝ≥0}
      (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      {p : ℝ} (_hp : 0 ≤ p)
      (_hperiod : ((twist.modulus * twist.cover : ℕ) : ℝ) ≤ Real.exp p)
      (_hvariationBound : (L : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p)
      (keep : LayerSamplerVariables G I n B → Prop) [Nonempty {i // keep i}]
      (fixed : {i // ¬keep i} → ℤ)
      (_hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i <
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U btag S) i.val),
      let P := fun i : {i // keep i} =>
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U btag S) i.val
      let β := allocatedFrozenIntegerFullChart B U btag o poly hm c a v sample keep fixed
      ∀ {q : ℕ} (Q : ResidueBoxSlice P q) (_hq : 0 < q)
        (hlen : ∀ i, 0 < Q.length i)
        (_hQ : ∀ i, Real.exp (-p) * (P i : ℝ) ≤ Q.length i)
        (_hP : ∀ i, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤ (P i : ℝ))
        {LG MG : Type u} [LieRing LG] [LieAlgebra ℚ LG] [LieRing MG] [LieAlgebra ℚ MG]
        {d e : ℕ}
        [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
        [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
        (D : RationalFilteredNilmanifold LG s d) (E : RationalFilteredNilmanifold MG s e)
        (V : D.Niltest (fun _ : {i // keep i} => 1))
        (W : E.Niltest (fun _ : {i // keep i} => 1))
        (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p) (_hWnorm : W.normBound ≤ 1)
        (η : LG →ₗ[ℚ] ℚ) (θ : MG →ₗ[ℚ] ℚ)
        (_hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
        (_hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
        (_hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          V.observable (z • x) = CircleFourier.character
            ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x)
        (_hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
          W.observable (z • x) = CircleFourier.character
            ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x)
        (_hK : (Fintype.card {i // keep i} : ℝ) ≤ p)
        (_hbias : Real.exp (-p) ≤ ‖(Q.fullSliceLaw hlen).complexMean (fun t =>
          star (twist.eval N poly (integerSampledSpatial β t.val)) *
            (V.eval t.val * W.eval t.val))‖),
        ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra LG MG))) ℚ (PairAlgebra LG MG))
          (ω : Fin (finrank ℚ (PairAlgebra LG MG)) → ℕ)
          (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
            Submodule.span ℚ (b '' {i | k ≤ ω i})),
          (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤
            (p + 2 + C) ^ C) ∧
          (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
            (pairFrequency η θ) (fun k => (P k : ℝ))
            (pairOrbitSymbol D E V.orbit W.orbit b ω hF)
            ((p + 2 + C) ^ C + (s : ℝ) * (9 * p + 23)) := by
  obtain ⟨C, hC, hstep⟩ := exists_native_twist_variation_slice_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro m G X _ _ I Deck J _ _ n B _ U btag hbtag o R σ S hR hσ poly hm hpoly
    c a N hN τ ξ hτ hτ1 hξ v hv sample read hread hσ1 Cgeo hCgeo hchart hsmall
    periodCap coverCap L twist p hp hperiod hvariationBound keep _ fixed hfixed
  dsimp only
  intro q Q hq hlen hQ hP LG MG _ _ _ _ d e _ _ _ _ _ _ _ _
    D E V W hV hW hWnorm η θ hηheight hθheight hη hθ hK hbias
  have hsmallOne : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 :=
    fun j => (hsmall j).trans (by norm_num)
  apply hstep Q hq hlen hp hQ hP (mul_pos twist.modulus_pos twist.cover_pos)
    hperiod (fun t => twist.eval N poly (integerSampledSpatial
      (allocatedFrozenIntegerFullChart B U btag o poly hm c a v sample keep fixed) t.val))
    (fun _ => twist.norm_eval_le N poly _)
    (by positivity) hvariationBound ?_
    D E V W hV hW hWnorm η θ hηheight hθheight hη hθ hK hbias
  intro x y hres δ hδ hcell
  exact hread.frozen_twist_variation B U btag hbtag o S hR hσ poly hm hpoly
    c a N hN hτ hτ1 hξ v hv sample read hσ1 Cgeo hCgeo hchart hsmallOne
    twist keep fixed hfixed x y hres hδ hcell

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialSlicedAnalyticIdentification
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

local notation "Active" => {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}

omit [Fintype Tsp] in
theorem kernelSupport (g : G) :
    integerProgressionSupport (slice.kernelStart g) (slice.step : ℤ) (slice.kernelLength g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ) :=
  integerProgressionSupport_subset_of_fin _ _ _ _ (slice.kernelInside g)

omit [Fintype Tsp] in
theorem activeSide (a : Active) (p : B a.val × Fin (layerSamplerDegree I n a.val)) :
    allocatedPrincipalSides B U b S ⟨a.val,p⟩ = S.value :=
  allocatedPrincipalSides_long_of_not_short B U b S a.val a.property p.1 p.2

omit [Fintype Tsp] in
theorem activeLength_two (hδ : 0 < δslice)
    (a : Active) (p : B a.val × Fin (layerSamplerDegree I n a.val)) :
    2 ≤ slice.principalLength ⟨a.val,p⟩ := by
  by_contra h
  have hlen : slice.principalLength ⟨a.val,p⟩ - 1 = 0 := by omega
  have hw := slice.path.hwidth a p
  rw [slice.width_eq a p, hlen, Nat.cast_zero, mul_zero, zero_div] at hw
  exact (not_le_of_gt hδ) hw

omit [Fintype Tsp] in
theorem activeSupport (a : Active) (p : B a.val × Fin (layerSamplerDegree I n a.val)) :
    integerProgressionSupport (slice.principalStart ⟨a.val,p⟩) (slice.step : ℤ)
      (slice.principalLength ⟨a.val,p⟩) ⊆ Finset.Ico (0 : ℤ) (S.value : ℤ) := by
  simpa only [slice.principalStep_active a p, activeSide (B := B) (U := U) (b := b) (S := S) a p] using
    slice.principalSupport ⟨a.val,p⟩

omit [Fintype Tsp] in
theorem activeLower_eq (a : Active) (p : B a.val × Fin (layerSamplerDegree I n a.val)) :
    slice.path.lower a p = (slice.principalStart ⟨a.val,p⟩ : ℝ) / S.value := by
  rw [slice.lower_eq a p, activeSide (B := B) (U := U) (b := b) (S := S) a p]

omit [Fintype Tsp] in
theorem activeWidth_eq (hδ : 0 < δslice)
    (a : Active) (p : B a.val × Fin (layerSamplerDegree I n a.val)) :
    slice.path.width a p = (slice.step : ℝ) * ((slice.principalLength ⟨a.val,p⟩ : ℝ) - 1) /
      S.value := by
  have hlen : 1 ≤ slice.principalLength ⟨a.val,p⟩ :=
    le_trans (by decide : 1 ≤ 2) (slice.activeLength_two hδ a p)
  rw [slice.width_eq a p, slice.principalStep_active a p, activeSide (B := B) (U := U) (b := b) (S := S) a p,
    Nat.cast_sub hlen, Nat.cast_one]

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp))
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ) physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in
theorem normalizedNoise_eq_kernelFrame (ξ : ℝ) :
    slice.path.normalizedNoise =
      allocatedFixedPathKernelFrame B U b S τ ξ physicalN slice.path.noise := by
  funext k
  rcases k with ⟨_ | g, x⟩ <;>
    rfl

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialSlicedTargetReal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

noncomputable def referenceModulus : ℕ := ∏ p : path.primes, p.val ^ path.exponent p.val

omit [Fintype Tsp] in
theorem referenceModulus_pos : 0 < path.referenceModulus := by
  apply Finset.prod_pos
  intro p _
  exact pow_pos (path.prime p.val p.property).pos _

local instance actualPathReferenceNeZero : NeZero path.referenceModulus :=
  ⟨path.referenceModulus_pos.ne'⟩

noncomputable def referencePolynomial :=
  allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) path.base path.noise
    (allocatedReadDeck path.read) (fun j a => allocatedReadProjection path.read ⟨j,a.val⟩)

noncomputable def referenceInputLaw : FiniteProbabilityWeights
    (LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
      ZMod path.referenceModulus) := by
  letI := path.primeNeZero
  exact crtPolynomialInputLaw (fun p : path.primes => p.val)
    (fun p : path.primes => path.exponent p.val) (fun p : path.primes => path.prescribed p.val)
    (primePower_crt_coprime (fun p : path.primes => p.val)
      (fun p : path.primes => path.exponent p.val)
      (fun p => path.prime p.val p.property) Subtype.val_injective) path.origin

omit [Fintype Tsp] in
theorem reference_characteristic_decay (hm : 0 < m)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S))
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X Eout
      (allocatedShortAxis (I := I) U b S.value)) → ZMod path.referenceModulus) ℂ) :
    ‖finiteImageCharacteristic path.referenceInputLaw
      (fun t j => (integerLongPolynomialOutput path.referencePolynomial
        (fun k => (y k.1 k.2 : ℤ)) path.referenceModulus t j : ZMod path.referenceModulus)) χ‖ ≤
      ((path.Rbad * ∏ p : path.primes, p.val ^ path.prescribed p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
          modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ)) := by
  let _ := path.primeNeZero
  exact allocatedForecastPolynomial_crt_decay_of_bad_product
    (allocatedShortAxis (I := I) U b S.value) path.noise (allocatedReadDeck path.read)
    (fun j a => allocatedReadProjection path.read ⟨j,a.val⟩) spatial kernel block
    hm path.primes path.exponent path.prescribed path.prime
    (modularForecastRankConstant m Dmod : ℝ) (Nat.cast_nonneg _) path.Rbad path.hbad
    path.base path.origin (fun k => (y k.1 k.2 : ℤ)) χ

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem boundedPrimes_log_prime_power_le_slicedTargetReal (Q : ℕ) :
    ∀ p ∈ boundedPrimes Q, p ^ Nat.log p Q ≤ Q := by
  intro p hp
  exact boundedPrimePower_le Q ⟨p, hp⟩

theorem boundedPrimes_prime_slicedTargetReal (Q : ℕ) :
    ∀ p ∈ boundedPrimes Q, p.Prime := by
  intro p hp
  exact ((mem_boundedPrimes Q p).mp hp).1

namespace VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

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
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in

theorem referenceModulus_eq_boundedPrimeProduct_slicedTargetReal (Q : ℕ)
    (hprimes : path.primes = boundedPrimes Q)
    (hexponent : path.exponent = fun p => Nat.log p Q) :
    path.referenceModulus = boundedPrimeProduct Q := by
  unfold referenceModulus
  rw [hexponent, hprimes]
  rfl

omit [Fintype Tsp] in

theorem dvd_referenceModulus_of_le_bound_slicedTargetReal (Q : ℕ)
    (hprimes : path.primes = boundedPrimes Q)
    (hexponent : path.exponent = fun p => Nat.log p Q)
    {q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q) :
    q ∣ path.referenceModulus := by
  rw [path.referenceModulus_eq_boundedPrimeProduct_slicedTargetReal Q hprimes hexponent]
  exact boundedPrimeProduct_captures hq hqQ

end ActualFixedSpatialForecastPath
end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

theorem boundedPrimes_log_prime_power_le (Q : ℕ) :
    ∀ p ∈ boundedPrimes Q, p ^ Nat.log p Q ≤ Q := by
  intro p hp
  exact boundedPrimePower_le Q ⟨p, hp⟩

theorem boundedPrimes_prime (Q : ℕ) :
    ∀ p ∈ boundedPrimes Q, p.Prime := by
  intro p hp
  exact ((mem_boundedPrimes Q p).mp hp).1

namespace VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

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
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in

theorem referenceModulus_eq_boundedPrimeProduct (Q : ℕ)
    (hprimes : path.primes = boundedPrimes Q)
    (hexponent : path.exponent = fun p => Nat.log p Q) :
    path.referenceModulus = boundedPrimeProduct Q := by
  unfold referenceModulus
  rw [hexponent, hprimes]
  rfl

omit [Fintype Tsp] in

theorem dvd_referenceModulus_of_le_bound (Q : ℕ)
    (hprimes : path.primes = boundedPrimes Q)
    (hexponent : path.exponent = fun p => Nat.log p Q)
    {q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q) :
    q ∣ path.referenceModulus := by
  rw [path.referenceModulus_eq_boundedPrimeProduct Q hprimes hexponent]
  exact boundedPrimeProduct_captures hq hqQ

end ActualFixedSpatialForecastPath
end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

noncomputable def rawTarget (κ : ℝ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ) : ℂ := by
  letI : NeZero slice.path.referenceModulus := ⟨slice.path.referenceModulus_pos.ne'⟩
  exact (κ : ℂ) * forecastLawDensityPhysicalTarget B U b S slice.principalLaw
    (slice.density hB) selected slice.path.sample slice.path.commonTuple
    (fun _ => slice.path.referenceInputLaw)
    (fun y t j => integerLongPolynomialOutput slice.path.referencePolynomial
      (fun k => (y k.1 k.2 : ℤ)) slice.path.referenceModulus t j)
    slice.path.referenceModulus (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    slice.path.base physicalN τ o hb bW poly hm u

theorem targetAt_eq_rawTarget
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (poly j) d ∈ U j) (κ : ℝ) (u : X → ℤ) :
    slice.targetAt selected hB o bW hb poly hm κ u =
      slice.rawTarget selected hB o bW hb κ (slice.path.physicalPolynomial poly)
        (slice.path.physicalPolynomial_mem poly hm) u := by
  rfl

theorem rawTarget_universal_approx
    {Findex : Type} [Fintype Findex] {period cover : ℝ} {L : ℝ≥0}
    (F : Findex → NormalizedPolynomialTwist X (Σ j, J j) period cover L)
    (c : Findex → ℂ) (κ δ : ℝ)
    (h : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
      ‖slice.targetAt selected hB o bW hb poly hm κ u -
        ∑ i, c i * (F i).eval physicalN (slice.path.physicalPolynomial poly) u‖ ≤ δ) :
    ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
      ‖slice.rawTarget selected hB o bW hb κ poly hm u -
        ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ := by
  apply slice.path.forall_physicalPolynomial_of_universal
    (fun poly hm => ∀ u, ‖slice.rawTarget selected hB o bW hb κ poly hm u -
      ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ)
  intro poly hm u
  simpa only [slice.targetAt_eq_rawTarget selected hB o bW hb poly hm κ u] using h poly hm u

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

theorem rawTarget_actualForecastData_approx
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    {Pnative massLog capLog E : ℝ}
    (data : ActualForecastData physicalN originalpoly Pnative massLog capLog E)
    (hc : data.centerConstant = fun j => (slice.path.center j).val)
    (κ : ℝ)
    (h : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
      ‖slice.targetAt selected hB o bW hb poly hm κ u -
        ∑ i, data.coefficient i * (data.twists i).eval physicalN
          (fun j => subtractConstant (data.centerConstant j) (poly j)) u‖ ≤ Real.exp (-E)) :
    ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
      ‖slice.rawTarget selected hB o bW hb κ poly hm u -
        ∑ i, data.coefficient i * (data.twists i).eval physicalN poly u‖ ≤ Real.exp (-E) := by
  apply slice.rawTarget_universal_approx selected hB o bW hb data.twists data.coefficient
    κ (Real.exp (-E))
  intro poly hm u
  change ‖slice.targetAt selected hB o bW hb poly hm κ u -
    ∑ i, data.coefficient i * (data.twists i).eval physicalN
      (fun j => subtractConstant (slice.path.center j).val (poly j)) u‖ ≤ Real.exp (-E)
  simpa only [hc] using h poly hm u

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable (κ : ℝ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem rawTarget_real (u : X → ℤ) :
    ((slice.rawTarget selected hB o bW hb κ poly hm u).re : ℂ) =
      slice.rawTarget selected hB o bW hb κ poly hm u := by
  let : NeZero slice.path.referenceModulus := ⟨slice.path.referenceModulus_pos.ne'⟩
  unfold rawTarget
  apply forecastLawDensityPhysicalTarget_scaled_real

theorem rawTarget_star (u : X → ℤ) :
    star (slice.rawTarget selected hB o bW hb κ poly hm u) =
      slice.rawTarget selected hB o bW hb κ poly hm u := by
  rw [← slice.rawTarget_real selected hB o bW hb κ poly hm u]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem targetAt_real (u : X → ℤ) :
    ((slice.targetAt selected hB o bW hb poly hm κ u).re : ℂ) =
      slice.targetAt selected hB o bW hb poly hm κ u := by
  rw [slice.targetAt_eq_rawTarget selected hB o bW hb poly hm κ u]
  exact slice.rawTarget_real selected hB o bW hb κ _ _ u

theorem targetAt_star (u : X → ℤ) :
    star (slice.targetAt selected hB o bW hb poly hm κ u) =
      slice.targetAt selected hB o bW hb poly hm κ u := by
  rw [← slice.targetAt_real selected hB o bW hb κ poly hm u]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem target_real (u : integerBox physicalN) :
    ((slice.target selected hB o bW hb poly hm κ u).re : ℂ) =
      slice.target selected hB o bW hb poly hm κ u := by
  exact slice.targetAt_real selected hB o bW hb κ poly hm u.val

theorem target_star (u : integerBox physicalN) :
    star (slice.target selected hB o bW hb poly hm κ u) =
      slice.target selected hB o bW hb poly hm κ u := by
  exact slice.targetAt_star selected hB o bW hb κ poly hm u.val

variable {Pnative massLog capLog E : ℝ}
variable (data : ActualForecastData physicalN poly Pnative massLog capLog E)
variable (htarget : data.target = slice.target selected hB o bW hb poly hm κ)

include htarget in
theorem actualForecastData_target_real (u : integerBox physicalN) :
    ((data.target u).re : ℂ) = data.target u := by
  rw [htarget]
  exact slice.target_real selected hB o bW hb κ poly hm u

include htarget in
theorem actualForecastData_target_star (u : integerBox physicalN) :
    star (data.target u) = data.target u := by
  rw [htarget]
  exact slice.target_star selected hB o bW hb κ poly hm u

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalLocalChartKeepBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep)

noncomputable def withKeep : AllocatedExternalLocalChart (E := E) A cost where
  path := C.path
  path_supported := C.path_supported
  centerLift := C.centerLift
  center_eq := C.center_eq
  sample := C.sample
  read := C.read
  recovered := C.recovered
  keep := keep
  fixed := hkeep ▸ C.fixed
  fixed_in_box := by cases hkeep; exact C.fixed_in_box
  step := C.step
  step_pos := C.step_pos
  slice := hkeep ▸ C.slice
  dense := by cases hkeep; exact C.dense

@[simp] theorem withKeep_self : C.withKeep C.keep rfl = C := rfl

theorem withKeep_slice_transport {q : ℕ} {outputCost outputScore : ℝ}
    (slice : ResidueBoxSlice (fun i : {i // keep i} => A.sides i.val) q)
    (hdense : IsDenseCommonStrideBox (fun i : {i // keep i} => A.sides i.val)
      outputCost slice.integerPoints)
    (hinside : slice.integerPoints ⊆ (C.withKeep keep hkeep).slice.integerPoints)
    (f : (X → ℤ) → (X ⊕ (Σ j, J j) → ℤ) → ℂ)
    (hscore : outputScore ≤ (𝔼 u ∈ slice.integerPoints,
      f ((C.withKeep keep hkeep).physical u) ((C.withKeep keep hkeep).chartValues u)).re) :
    ∃ oldSlice : ResidueBoxSlice (fun i : C.Variables => A.sides i.val) q,
      IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
        outputCost oldSlice.integerPoints ∧
      oldSlice.integerPoints ⊆ C.slice.integerPoints ∧
      outputScore ≤ (𝔼 u ∈ oldSlice.integerPoints, f (C.physical u) (C.chartValues u)).re := by
  cases hkeep
  exact ⟨slice, hdense, hinside, hscore⟩

end AllocatedExternalLocalChart

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep)

noncomputable def withKeep :
    AllocatedExternalLocalCandidate (C.withKeep keep hkeep) D Fmark φ marked := by
  cases hkeep
  exact candidate

@[simp] theorem withKeep_score :
    (candidate.withKeep keep hkeep).score observable weight = candidate.score observable weight := by
  cases hkeep
  rfl

end AllocatedExternalLocalCandidate

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)

noncomputable def withKeep :
    AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold where
  productive := P.productive
  mass := P.mass
  chart z := (P.chart z).withKeep keep (hkeep z)
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side z := by
    change ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost
    rw [← hkeep z]
    exact P.frozen_side z
  candidate z := (P.candidate z).withKeep keep (hkeep z)
  score z := by rw [AllocatedExternalLocalCandidate.withKeep_score]; exact P.score z

@[simp] theorem withKeep_chart_keep (z : P.productive) :
    ((P.withKeep keep hkeep).chart z).keep = keep := rfl

noncomputable def conclusion_of_withKeep {outputCost outputMass outputScore : ℝ}
    (result : (P.withKeep keep hkeep).Conclusion outputCost outputMass outputScore) :
    P.Conclusion outputCost outputMass outputScore := by
  have hex (z : result.retained) :
      ∃ slice : ResidueBoxSlice
          (fun i : (P.chart ⟨z.val, result.subset z.property⟩).Variables => A.sides i.val)
          (result.step z),
        IsDenseCommonStrideBox
          (fun i : (P.chart ⟨z.val, result.subset z.property⟩).Variables => A.sides i.val)
          outputCost slice.integerPoints ∧
        slice.integerPoints ⊆ (P.chart ⟨z.val, result.subset z.property⟩).slice.integerPoints ∧
        outputScore ≤ P.ambientScore result.ambient ⟨z.val, result.subset z.property⟩
          slice.integerPoints := by
    exact (P.chart ⟨z.val, result.subset z.property⟩).withKeep_slice_transport
      keep (hkeep _) (result.slice z) (result.dense z) (result.inside z)
      (fun x y => weight x * observable x (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          y result.ambient))) (result.score z)
  choose slice hdense hinside hscore using hex
  exact
    { ambient := result.ambient
      marked := result.marked
      retained := result.retained
      subset := result.subset
      mass := result.mass
      step := result.step
      step_pos := result.step_pos
      slice := slice
      dense := hdense
      inside := hinside
      score := hscore }

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := Deck) A cost)

theorem slice_transport_of_eq_withKeep
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep)
    (C' : AllocatedExternalLocalChart (E := Deck) A cost)
    (hchart : C' = C.withKeep keep hkeep)
    {q : ℕ} {outputCost outputScore : ℝ}
    (slice : ResidueBoxSlice (fun i : C'.Variables => A.sides i.val) q)
    (hdense : IsDenseCommonStrideBox (fun i : C'.Variables => A.sides i.val)
      outputCost slice.integerPoints)
    (hinside : slice.integerPoints ⊆ C'.slice.integerPoints)
    (f : (X → ℤ) → (X ⊕ (Σ j, J j) → ℤ) → ℂ)
    (hscore : outputScore ≤ (𝔼 u ∈ slice.integerPoints,
      f (C'.physical u) (C'.chartValues u)).re) :
    ∃ oldSlice : ResidueBoxSlice (fun i : C.Variables => A.sides i.val) q,
      IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
        outputCost oldSlice.integerPoints ∧
      oldSlice.integerPoints ⊆ C.slice.integerPoints ∧
      outputScore ≤ (𝔼 u ∈ oldSlice.integerPoints, f (C.physical u) (C.chartValues u)).re := by
  subst C'
  exact C.withKeep_slice_transport keep hkeep slice hdense hinside f hscore

end AllocatedExternalLocalChart

namespace AllocatedExternalCandidateProblem

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold massThreshold' scoreThreshold' : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked
      observable weight cost massThreshold scoreThreshold)
    (Q : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked
      observable weight cost massThreshold' scoreThreshold')

def conclusion_of_chartwise_withKeep
    (hsub : Q.productive ⊆ P.productive)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : Q.productive, (P.chart ⟨z.val, hsub z.property⟩).keep = keep)
    (hchart : ∀ z : Q.productive,
      Q.chart z = (P.chart ⟨z.val, hsub z.property⟩).withKeep keep (hkeep z))
    {outputCost outputMass outputScore : ℝ}
    (result : Q.Conclusion outputCost outputMass outputScore) :
    P.Conclusion outputCost outputMass outputScore := by
  have hex (z : result.retained) :
      ∃ slice : ResidueBoxSlice
          (fun i : (P.chart ⟨z.val, hsub (result.subset z.property)⟩).Variables => A.sides i.val)
          (result.step z),
        IsDenseCommonStrideBox
          (fun i : (P.chart ⟨z.val, hsub (result.subset z.property)⟩).Variables => A.sides i.val)
          outputCost slice.integerPoints ∧
        slice.integerPoints ⊆ (P.chart ⟨z.val, hsub (result.subset z.property)⟩).slice.integerPoints ∧
        outputScore ≤ P.ambientScore result.ambient
          ⟨z.val, hsub (result.subset z.property)⟩ slice.integerPoints := by
    exact (P.chart ⟨z.val, hsub (result.subset z.property)⟩).slice_transport_of_eq_withKeep
      keep (hkeep ⟨z.val, result.subset z.property⟩)
      (Q.chart ⟨z.val, result.subset z.property⟩) (hchart ⟨z.val, result.subset z.property⟩)
      (result.slice z) (result.dense z) (result.inside z)
      (fun x y => weight x * observable x (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          y result.ambient))) (result.score z)
  choose slice hdense hinside hscore using hex
  exact {
    ambient := result.ambient
    marked := result.marked
    retained := result.retained
    subset := fun _ hz => hsub (result.subset hz)
    mass := result.mass
    step := result.step
    step_pos := result.step_pos
    slice := slice
    dense := hdense
    inside := hinside
    score := hscore
  }

@[simp] theorem conclusion_of_chartwise_withKeep_retained
    (hsub : Q.productive ⊆ P.productive)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : Q.productive, (P.chart ⟨z.val, hsub z.property⟩).keep = keep)
    (hchart : ∀ z : Q.productive,
      Q.chart z = (P.chart ⟨z.val, hsub z.property⟩).withKeep keep (hkeep z))
    {outputCost outputMass outputScore : ℝ}
    (result : Q.Conclusion outputCost outputMass outputScore) :
    (P.conclusion_of_chartwise_withKeep Q hsub keep hkeep hchart result).retained =
      result.retained := rfl

@[simp] theorem conclusion_of_chartwise_withKeep_ambient
    (hsub : Q.productive ⊆ P.productive)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : Q.productive, (P.chart ⟨z.val, hsub z.property⟩).keep = keep)
    (hchart : ∀ z : Q.productive,
      Q.chart z = (P.chart ⟨z.val, hsub z.property⟩).withKeep keep (hkeep z))
    {outputCost outputMass outputScore : ℝ}
    (result : Q.Conclusion outputCost outputMass outputScore) :
    (P.conclusion_of_chartwise_withKeep Q hsub keep hkeep hchart result).ambient =
      result.ambient := rfl

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct
attribute [local irreducible] weightedAdaptedRealChartHom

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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep)

theorem withKeep_chart_fixed
    (β : X ⊕ (Σ j, J j) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ)
    (hfixed : ∀ x : C.Variables → ℝ,
      (fun v => MvPolynomial.eval
        (fun i => MvPolynomial.eval x (integerSampledRealChart C.integerChart i)) (β v)) =
      (fun i => MvPolynomial.eval x (integerSampledRealChart C.integerChart i))) :
    ∀ x : (C.withKeep keep hkeep).Variables → ℝ,
      (fun v => MvPolynomial.eval
        (fun i => MvPolynomial.eval x
          (integerSampledRealChart (C.withKeep keep hkeep).integerChart i)) (β v)) =
      (fun i => MvPolynomial.eval x
        (integerSampledRealChart (C.withKeep keep hkeep).integerChart i)) := by
  cases hkeep
  exact hfixed

theorem withKeep_polynomialSlowBound
    {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (basis : Basis κ ℚ L)
    (g : (F.realification.adaptedPolynomialFiltration (fullTaggedVariableWeight (X := X) J)).Group)
    (M : ℝ)
    (hslow : F.PolynomialSlowBound basis (fun _ : C.Variables => 1)
      (fun i : C.Variables => (A.sides i.val : ℝ)) M
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
        C.integerChart_support g)) :
    F.PolynomialSlowBound basis (fun _ : (C.withKeep keep hkeep).Variables => 1)
      (fun i : (C.withKeep keep hkeep).Variables => (A.sides i.val : ℝ)) M
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : (C.withKeep keep hkeep).Variables => 1)
        (integerSampledRealChart (C.withKeep keep hkeep).integerChart)
        (C.withKeep keep hkeep).integerChart_support g) := by
  cases hkeep
  exact hslow

theorem withKeep_dense (dCost : ℝ)
    (hdense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      dCost C.slice.integerPoints) :
    IsDenseCommonStrideBox (fun i : (C.withKeep keep hkeep).Variables => A.sides i.val)
      dCost (C.withKeep keep hkeep).slice.integerPoints := by
  cases hkeep
  exact hdense

theorem withKeep_original_dense :
    IsDenseCommonStrideBox (fun i : (C.withKeep keep hkeep).Variables => A.sides i.val)
      cost (C.withKeep keep hkeep).slice.integerPoints :=
  C.withKeep_dense keep hkeep cost C.dense

end AllocatedExternalLocalChart
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedFrozenTaggedTwistFixedBasisStepDrop
noncomputable section
namespace OAI

universe u

section

namespace Erdos3
open Module RationalFilteredNilmanifold BooleanCubeKernel
open VectorPolynomial
open scoped TensorProduct BigOperators NNReal

theorem exists_native_twist_variation_slice_fixed_basis_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C A : ℕ, 2 ≤ C ∧ 2 ≤ A ∧ ∀
      {LG MG : Type u} [LieRing LG] [LieAlgebra ℚ LG] [LieRing MG] [LieAlgebra ℚ MG]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
      [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
      (D : RationalFilteredNilmanifold LG s d) (E : RationalFilteredNilmanifold MG s e)
      {pGeo : ℝ} (_hpGeo : 0 ≤ pGeo)
      (_hGeo : (pi (pairModels D E)).GeometryComplexityLE pGeo),
      ∃ (c : Basis (Fin (finrank ℚ (PairAlgebra LG MG))) ℚ (PairAlgebra LG MG))
        (ν : Fin (finrank ℚ (PairAlgebra LG MG)) → ℕ)
        (hC : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (c '' {i | k ≤ ν i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (c i) j) ≤ pGeo + 1) ∧
        (∀ i j, rationalLogHeight (c.repr ((pi (pairModels D E)).basis i) j) ≤ (pGeo + 3) ^ 5) ∧
        ∀ {K : Type*}
      [Fintype K] [DecidableEq K] [Nonempty K]
      {P : K → ℕ} {q : ℕ} (S : ResidueBoxSlice P q) (_hq : 0 < q)
      (hlen : ∀ k, 0 < S.length k) {p : ℝ} (_hp : 0 ≤ p)
      (_hS : ∀ k, Real.exp (-p) * (P k : ℝ) ≤ S.length k)
      (_hP : ∀ k, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤ (P k : ℝ))
      {M : ℕ} (_hM : 0 < M) (_hperiod : (M : ℝ) ≤ Real.exp p)
      (twist : integerBox P → ℂ) (_htwist : ∀ t, ‖twist t‖ ≤ 1)
      {variation : ℝ} (_hvariation_nonneg : 0 ≤ variation)
      (_hvariation_bound : variation ≤ Real.exp p)
      (_hvariation : ∀ u v : integerBox P,
        (∀ k, (u.val k : ZMod M) = (v.val k : ZMod M)) →
        ∀ δ : ℝ, 0 ≤ δ →
        (∀ k, |(u.val k : ℝ) / P k - (v.val k : ℝ) / P k| ≤ δ) →
        ‖twist u - twist v‖ ≤ variation * δ)
      (V : D.Niltest (fun _ : K => 1)) (W : E.Niltest (fun _ : K => 1))
      (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p) (_hWnorm : W.normBound ≤ 1)
      (η : LG →ₗ[ℚ] ℚ) (θ : MG →ₗ[ℚ] ℚ)
      (_hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
      (_hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
      (_hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        V.observable (z • x) = CircleFourier.character
          ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x)
      (_hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
        W.observable (z • x) = CircleFourier.character
          ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x)
      (_hK : (Fintype.card K : ℝ) ≤ p)
      (_hbias : Real.exp (-p) ≤ ‖(S.fullSliceLaw hlen).complexMean (fun t =>
        star (twist t) *
          (V.eval t.val * W.eval t.val))‖),
      (pi (pairModels D E)).filtration.ControlledSymbolFactorization c ν hC
        (pairFrequency η θ) (fun k => (P k : ℝ))
        (pairOrbitSymbol D E V.orbit W.orbit c ν hC)
        ((fixedAdaptedSymbolTransferInput pGeo
          (pGeo + p + ((p + 2 + C) ^ C + (s : ℝ) * (9 * p + 23))) + A) ^ A) := by
  obtain ⟨C, hC, hstep⟩ := exists_native_twist_variation_slice_step_drop s hs
  obtain ⟨A, hA, hfixed⟩ := exists_fixed_adapted_symbol_factorization_basis s
  refine ⟨C, A, hC, hA, ?_⟩
  intro LG MG _ _ _ _ d e _ _ _ _ _ _ _ _ D E pGeo hpGeo hGeo
  obtain ⟨c, ν, N, hc, _, _, hforward, hinverse, _, _, _, _, _, htransfer⟩ :=
    hfixed (pi (pairModels D E)) hpGeo hGeo
  refine ⟨c, ν, hc, hforward, hinverse, ?_⟩
  intro K _ _ _ P q S hq hlen p hp hS hP M hM hperiod twist htwist
    variation hvariation_nonneg hvariation_bound hvariation
    V W hV hW hWnorm η θ hηheight hθheight hη hθ hK hbias
  obtain ⟨b, ω, hF, hb, hfactor⟩ := hstep S hq hlen hp hS hP hM hperiod
    twist htwist hvariation_nonneg hvariation_bound hvariation
    D E V W hV hW hWnorm η θ hηheight hθheight hη hθ hK hbias
  let cost := (p + 2 + C) ^ C + (s : ℝ) * (9 * p + 23)
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hPpos (k : K) : (0 : ℝ) < P k := (Real.exp_pos _).trans_le (hP k)
  have hqGeo : pGeo ≤ pGeo + p + cost := by linarith
  have hqP : p ≤ pGeo + p + cost := by linarith
  have hqCost : cost ≤ pGeo + p + cost := by linarith
  have hbase : (p + 2 + C) ^ C ≤ cost := by
    dsimp only [cost]
    linarith [show 0 ≤ (s : ℝ) * (9 * p + 23) by positivity]
  have htransferred := htransfer hqGeo (hK.trans hqP) b ω hF
    (fun i j => (hb i j).trans (hbase.trans hqCost)) (fun k => (P k : ℝ)) hPpos
    (pairFrequency η θ) (pairOrbitSymbol D E V.orbit W.orbit b ω hF)
    (hfactor.mono (pi (pairModels D E)).filtration b ω hF hqCost hPpos)
  rw [pairOrbitSymbol_basis_independent D E V.orbit W.orbit b ω hF c ν hc] at htransferred
  exact htransferred

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial RationalFilteredNilmanifold
open scoped BigOperators NNReal Classical TensorProduct

theorem exists_allocated_frozen_tagged_twist_fixed_basis_step_drop
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C A : ℕ, 2 ≤ C ∧ 2 ≤ A ∧ ∀
      {LG MG : Type u} [LieRing LG] [LieAlgebra ℚ LG] [LieRing MG] [LieAlgebra ℚ MG]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
      [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
      (D : RationalFilteredNilmanifold LG s d) (E : RationalFilteredNilmanifold MG s e)
      {pGeo : ℝ} (_hpGeo : 0 ≤ pGeo)
      (_hGeo : (pi (pairModels D E)).GeometryComplexityLE pGeo),
      ∃ (bFixed : Basis (Fin (finrank ℚ (PairAlgebra LG MG))) ℚ (PairAlgebra LG MG))
        (ωFixed : Fin (finrank ℚ (PairAlgebra LG MG)) → ℕ)
        (hFixed : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (bFixed '' {i | k ≤ ωFixed i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (bFixed i) j) ≤ pGeo + 1) ∧
        (∀ i j, rationalLogHeight (bFixed.repr ((pi (pairModels D E)).basis i) j) ≤ (pGeo + 3) ^ 5) ∧
    ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I Deck J : Fin m → Type*}
      [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      (hbtag : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j)))
      (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U btag R σ)
      (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j d, coefficients (poly j) d ∈ U j)
      (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
      (c : ∀ j, U j) (a : X → ℤ) (N : X → ℕ) (_hN : ∀ x, 0 < N x)
      {τ ξ : ℝ} (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (_hξ : ξ ≤ 1)
      (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
      (_hv : v ∈ rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U btag S (fun _ => 0)) τ ξ N) 1)
      (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
      (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ)
      (_hread : AllocatedCenteredFramedRecoveredSampleAt B U btag hbtag o S hR hσ poly hm c a v sample read)
      (_hσ1 : ∀ j, σ j ≤ 1) (Cgeo : Fin m → ℝ) (_hCgeo : ∀ j, 0 ≤ Cgeo j)
      (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
      (_hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
      {periodCap coverCap : ℝ} {L : ℝ≥0}
      (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      {p : ℝ} (_hp : 0 ≤ p)
      (_hperiod : ((twist.modulus * twist.cover : ℕ) : ℝ) ≤ Real.exp p)
      (_hvariationBound : (L : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p)
      (keep : LayerSamplerVariables G I n B → Prop) [Nonempty {i // keep i}]
      (fixed : {i // ¬keep i} → ℤ)
      (_hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i <
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U btag S) i.val),
      let P := fun i : {i // keep i} =>
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U btag S) i.val
      let β := allocatedFrozenIntegerFullChart B U btag o poly hm c a v sample keep fixed
      ∀ {q : ℕ} (Q : ResidueBoxSlice P q) (_hq : 0 < q)
        (hlen : ∀ i, 0 < Q.length i)
        (_hQ : ∀ i, Real.exp (-p) * (P i : ℝ) ≤ Q.length i)
        (_hP : ∀ i, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤ (P i : ℝ))
        (V : D.Niltest (fun _ : {i // keep i} => 1))
        (W : E.Niltest (fun _ : {i // keep i} => 1))
        (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p) (_hWnorm : W.normBound ≤ 1)
        (η : LG →ₗ[ℚ] ℚ) (θ : MG →ₗ[ℚ] ℚ)
        (_hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
        (_hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
        (_hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          V.observable (z • x) = CircleFourier.character
            ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x)
        (_hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
          W.observable (z • x) = CircleFourier.character
            ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x)
        (_hK : (Fintype.card {i // keep i} : ℝ) ≤ p)
        (_hbias : Real.exp (-p) ≤ ‖(Q.fullSliceLaw hlen).complexMean (fun t =>
          star (twist.eval N poly (integerSampledSpatial β t.val)) *
            (V.eval t.val * W.eval t.val))‖),
        (pi (pairModels D E)).filtration.ControlledSymbolFactorization bFixed ωFixed hFixed
          (pairFrequency η θ) (fun k => (P k : ℝ))
          (pairOrbitSymbol D E V.orbit W.orbit bFixed ωFixed hFixed)
          ((fixedAdaptedSymbolTransferInput pGeo
            (pGeo + p + ((p + 2 + C) ^ C + (s : ℝ) * (9 * p + 23))) + A) ^ A) := by
  obtain ⟨C, A, hC, hA, hstep⟩ :=
    exists_native_twist_variation_slice_fixed_basis_step_drop s hs
  refine ⟨C, A, hC, hA, ?_⟩
  intro LG MG _ _ _ _ d e _ _ _ _ _ _ _ _ D E pGeo hpGeo hGeo
  obtain ⟨bFixed, ωFixed, hFixed, hforward, hinverse, hlocal⟩ := hstep D E hpGeo hGeo
  refine ⟨bFixed, ωFixed, hFixed, hforward, hinverse, ?_⟩
  intro m G X _ _ I Deck J _ _ n B _ U btag hbtag o R σ S hR hσ poly hm hpoly
    c a N hN τ ξ hτ hτ1 hξ v hv sample read hread hσ1 Cgeo hCgeo hchart hsmall
    periodCap coverCap L twist p hp hperiod hvariationBound keep _ fixed hfixed
  dsimp only
  intro q Q hq hlen hQ hP V W hV hW hWnorm η θ hηheight hθheight hη hθ hK hbias
  have hsmallOne : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 :=
    fun j => (hsmall j).trans (by norm_num)
  apply hlocal Q hq hlen hp hQ hP (mul_pos twist.modulus_pos twist.cover_pos)
    hperiod (fun t => twist.eval N poly (integerSampledSpatial
      (allocatedFrozenIntegerFullChart B U btag o poly hm c a v sample keep fixed) t.val))
    (fun _ => twist.norm_eval_le N poly _)
    (by positivity) hvariationBound ?_
    V W hV hW hWnorm η θ hηheight hθheight hη hθ hK hbias
  intro x y hres δ hδ hcell
  exact hread.frozen_twist_variation B U btag hbtag o S hR hσ poly hm hpoly
    c a N hN hτ hτ1 hξ v hv sample read hσ1 Cgeo hCgeo hchart hsmallOne
    twist keep fixed hfixed x y hres hδ hcell

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ActualFixedSpatialSlicedDensityIdentification
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [decX : DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp))
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ) physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in
theorem analyticKernelDetFalse (ξ : ℝ) :
    let M := fixedSpatialKernelBlock spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U b S τ ξ physicalN slice.path.noise) false
    let := Classical.decEq X
    M.det ≠ 0 := by
  cases Subsingleton.elim decX (Classical.decEq X)
  let := Classical.decEq X
  rw [← slice.normalizedNoise_eq_kernelFrame ξ]
  exact slice.path.detFalse

omit [Fintype Tsp] in
theorem analyticKernelDetTrue (ξ : ℝ) :
    let M := fixedSpatialKernelBlock spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U b S τ ξ physicalN slice.path.noise) true
    let := Classical.decEq X
    M.det ≠ 0 := by
  cases Subsingleton.elim decX (Classical.decEq X)
  let := Classical.decEq X
  rw [← slice.normalizedNoise_eq_kernelFrame ξ]
  exact slice.path.detTrue

theorem density_eq_allocatedSlicedPhysicalForecastDensity
    (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val)) (hδ : 0 < δslice) (ξ : ℝ) :
    slice.density hB = allocatedSlicedPhysicalForecastDensity B U b S τ ξ physicalN
      slice.path.noise slice.kernelLength slice.kernelLength_two slice.kernelStart slice.step
      slice.step_pos spatialEquiv (slice.analyticKernelDetFalse ξ) (slice.analyticKernelDetTrue ξ)
      hB slice.path.sample
      (fun j => slice.principalLength ⟨j.1.val,j.2⟩)
      (fun j => slice.principalStart ⟨j.1.val,j.2⟩) := by
  cases Subsingleton.elim decX (Classical.decEq X)
  let := Classical.decEq X
  have hl : slice.path.lower = fun a p => (slice.principalStart ⟨a.val,p⟩ : ℝ) / S.value :=
    funext (fun a => funext (slice.activeLower_eq a))
  have hw : slice.path.width = fun a p =>
      (slice.step : ℝ) * ((slice.principalLength ⟨a.val,p⟩ : ℝ) - 1) / S.value :=
    funext (fun a => funext (slice.activeWidth_eq hδ a))
  unfold density allocatedSlicedPhysicalForecastDensity
  dsimp only
  simp only [hl, hw]
  congr 1
  exact slice.normalizedNoise_eq_kernelFrame ξ

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ActualFixedSpatialSlicedCRTIdentification
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

local instance slicedReferenceModulusNeZero : NeZero slice.path.referenceModulus :=
  ⟨slice.path.referenceModulus_pos.ne'⟩

noncomputable def stepInputLaw : FiniteProbabilityWeights
    (LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
      ZMod slice.path.referenceModulus) := by
  letI := slice.path.primeNeZero
  exact crtPolynomialInputLaw (fun p : slice.path.primes => p.val)
    (fun p : slice.path.primes => slice.path.exponent p.val)
    (fun p : slice.path.primes => padicValNat p.val slice.step)
    (primePower_crt_coprime (fun p : slice.path.primes => p.val)
      (fun p : slice.path.primes => slice.path.exponent p.val)
      (fun p => slice.path.prime p.val p.property) Subtype.val_injective)
    (fun p v => ((Sum.elim slice.kernelStart
      (fun a => slice.principalStart ⟨a.1.val,a.2⟩) v : ℤ) :
        ZMod (p.val ^ slice.path.exponent p.val)))

omit [Fintype Tsp] in
theorem referenceInputLaw_eq_step : slice.path.referenceInputLaw = slice.stepInputLaw := by
  have hp : (fun p : slice.path.primes => slice.path.prescribed p.val) =
      (fun p : slice.path.primes => padicValNat p.val slice.step) :=
    funext fun p => slice.prescribed_eq p.val
  have ho : slice.path.origin = (fun (p : slice.path.primes)
      (v : LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B) => ((Sum.elim slice.kernelStart
      (fun a => slice.principalStart ⟨a.1.val,a.2⟩) v : ℤ) :
        ZMod (p.val ^ slice.path.exponent p.val))) :=
    funext fun p => funext fun v => slice.origin_eq p v
  simp only [ActualFixedSpatialForecastPath.referenceInputLaw, stepInputLaw, hp, ho]
  congr 1

omit [Fintype Tsp] in
theorem referencePolynomial_eq_sample : slice.path.referencePolynomial =
    allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
      slice.path.base slice.path.noise (allocatedReadDeck slice.path.read)
      (allocatedOriginalSampleCongruenceProjection B U b S slice.path.sample) := by
  have h := allocatedRecoveredForecastPolynomial_eq B U b S slice.path.base slice.path.noise
    slice.path.read slice.path.readNoise slice.path.sample slice.path.readProjection
  rw [slice.path.readNoise] at h
  exact h.symm

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateTaggedPairFamily
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {N : X → ℕ} {q : ℕ}

noncomputable def fullSlicePoints (S : ResidueBoxSlice N q) : Finset (integerBox N) :=
  Finset.univ.image S.fullSlicePointInIntegerBox

theorem fullSlicePointInIntegerBox_injective_residue (S : ResidueBoxSlice N q) (hq : 0 < q) :
    Function.Injective S.fullSlicePointInIntegerBox := by
  intro u v h
  exact S.integerPoint_injective hq (congrArg Subtype.val h)

theorem fullSlicePoints_image_val (S : ResidueBoxSlice N q) :
    S.fullSlicePoints.image Subtype.val = S.integerPoints := by
  simp only [fullSlicePoints, integerPoints, Finset.image_image]
  rfl

theorem fullSlicePoints_nonempty (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) : S.fullSlicePoints.Nonempty := by
  let u : ∀ i, Fin (S.length i) := fun i => ⟨0, hlen i⟩
  exact ⟨S.fullSlicePointInIntegerBox u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩

theorem expect_fullSlicePoints (S : ResidueBoxSlice N q) (hq : 0 < q)
    {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V] (f : integerBox N → V) :
    (𝔼 x ∈ S.fullSlicePoints, f x) = 𝔼 u, f (S.fullSlicePointInIntegerBox u) :=
  Finset.expect_image (S.fullSlicePointInIntegerBox_injective_residue hq).injOn

theorem fullSliceLaw_complexMean_eq_expect_points (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) (hq : 0 < q) (f : integerBox N → ℂ) :
    (S.fullSliceLaw hlen).complexMean f = 𝔼 x ∈ S.fullSlicePoints, f x := by
  rw [S.fullSliceLaw_complexMean hlen]
  exact (S.expect_fullSlicePoints hq f).symm

theorem fullSliceLaw_mean_eq_expect_points (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) (hq : 0 < q) (f : integerBox N → ℝ) :
    (S.fullSliceLaw hlen).mean f = 𝔼 x ∈ S.fullSlicePoints, f x := by
  rw [S.fullSliceLaw_mean hlen]
  exact (S.expect_fullSlicePoints hq f).symm

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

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

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

theorem low_residual
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (k : ℕ) (u : C.Variables → ℤ)
    (hu : u ∈ integerBox (fun i : C.Variables => A.sides i.val))
    (i : Fin (Fintype.card (LowTaggedIndex J k))) :
    |MvPolynomial.eval (fun x => (C.physical u x : ℝ)) (lowTaggedPolynomial J k poly i) -
      (C.centerLift (lowTaggedIndex J k i).1).val (lowTaggedIndex J k i).2 -
      (integerSampledLowTags J k C.integerChart u i : ℝ)| ≤ 1 / 8 := by
  rw [← C.integerChart_spatial]
  exact C.recovered.integerFrozenFullChart_low_residual B U b hb o S hR hσ poly hm
    hσ1 H hH hchart hsmall hp C.centerLift C.path.1.val C.path.2.val C.sample C.read
    C.keep C.fixed C.fixed_in_box k u hu i

theorem low_residual_on_slice
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (k : ℕ) (u : C.Variables → ℤ) (hu : u ∈ C.slice.integerPoints)
    (i : Fin (Fintype.card (LowTaggedIndex J k))) :
    |MvPolynomial.eval (fun x => (C.physical u x : ℝ)) (lowTaggedPolynomial J k poly i) -
      (C.centerLift (lowTaggedIndex J k i).1).val (lowTaggedIndex J k i).2 -
      (integerSampledLowTags J k C.integerChart u i : ℝ)| ≤ 1 / 8 :=
  C.low_residual hσ1 H hH hchart hsmall hp k u
    (C.slice.integerPoints_subset_integerBox hu) i

end AllocatedExternalLocalChart
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

noncomputable def fullTaggedPhysicalIntegerPoint {m : ℕ} {X : Type*}
    (J : Fin m → Type*) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : ∀ j, J j → ℝ) (x : X → ℤ) : X ⊕ (Σ j, J j) → ℤ :=
  Sum.elim x (fun a => round (eval (fun i => (x i : ℝ)) (poly a.1) a.2 - c a.1 a.2))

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

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

theorem chartValues_tag_eq_round (u : C.Variables → ℤ)
    (hu : u ∈ integerBox (fun i : C.Variables => A.sides i.val))
    (j : Fin m) (i : J j) :
    C.chartValues u (Sum.inr ⟨j, i⟩) =
      round (eval (fun x => (C.physical u x : ℝ)) (poly j) i - (C.centerLift j).val i) := by
  have hj : j.val + 1 ≤ m + 1 := by omega
  have hr := C.low_residual hσ1 H hH hchart hsmall hp (m + 1) u hu
    (lowTaggedSlot J (m + 1) j hj i)
  rw [lowTaggedPolynomial_eval] at hr
  simp only [integerSampledLowTags] at hr
  rw [lowTaggedIndex_slot] at hr
  change |eval (fun x => (C.physical u x : ℝ)) (poly j) i - (C.centerLift j).val i -
    (C.chartValues u (Sum.inr ⟨j, i⟩) : ℝ)| ≤ 1 / 8 at hr
  symm
  apply round_eq_iff.mpr
  have hb := abs_le.mp hr
  constructor <;> linarith

theorem chartValues_eq_physicalIntegerPoint (u : C.Variables → ℤ)
    (hu : u ∈ integerBox (fun i : C.Variables => A.sides i.val)) :
    C.chartValues u = fullTaggedPhysicalIntegerPoint J poly
      (fun j => (C.centerLift j).val) (C.physical u) := by
  funext a
  rcases a with x | ⟨j, i⟩
  · exact C.chartValues_spatial u x
  · exact C.chartValues_tag_eq_round hσ1 H hH hchart hsmall hp u hu j i

theorem chartValues_eq_physicalIntegerPoint_on_slice (u : C.Variables → ℤ)
    (hu : u ∈ C.slice.integerPoints) :
    C.chartValues u = fullTaggedPhysicalIntegerPoint J poly
      (fun j => (C.centerLift j).val) (C.physical u) :=
  C.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp u
    (C.slice.integerPoints_subset_integerBox hu)

theorem chartValues_eq_physicalIntegerPoint_of_center
    (c : ∀ j, U j) (hc : C.centerLift = c) (u : C.Variables → ℤ)
    (hu : u ∈ C.slice.integerPoints) :
    C.chartValues u = fullTaggedPhysicalIntegerPoint J poly
      (fun j => (c j).val) (C.physical u) := by
  rw [← hc]
  exact C.chartValues_eq_physicalIntegerPoint_on_slice hσ1 H hH hchart hsmall hp u hu

end AllocatedExternalLocalChart
end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct NNReal

variable {X : Type*} {J : Fin 0 → Type*}

def zeroLayerPhysicalPoint (x : X → ℤ) : X ⊕ Sigma J → ℤ :=
  Sum.elim x (fun a => Fin.elim0 a.1)

theorem fullTaggedPhysicalIntegerPoint_zero_layers
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (x : X → ℤ) :
    fullTaggedPhysicalIntegerPoint J poly c x = zeroLayerPhysicalPoint x := by
  funext v
  rcases v with x | a
  · rfl
  · exact Fin.elim0 a.1

noncomputable def zeroLayerSpatialChart : X ⊕ Sigma J → MvPolynomial X ℝ :=
  Sum.elim MvPolynomial.X (fun a => Fin.elim0 a.1)

theorem zeroLayerSpatialChart_support (v : X ⊕ Sigma J) :
    zeroLayerSpatialChart v ∈ weightedSupportLE (fun _ : X => 1)
      (fullTaggedVariableWeight J v) := by
  rcases v with x | a
  · exact weightedSupportLE_X (fun _ : X => 1) x
  · exact Fin.elim0 a.1

namespace PolynomialPatch

variable {V : Type*} {s d : ℕ} (A : PolynomialPatch V s d)

noncomputable def ofZeroLayerShearOrbit
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) : PolynomialPatch X s d :=
  A.ofWeightedChartShearOrbit (fullTaggedVariableWeight J)
    zeroLayerSpatialChart zeroLayerSpatialChart_support g

@[simp] theorem ofZeroLayerShearOrbit_kernel
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) :
    (A.ofZeroLayerShearOrbit g).kernel = A.kernel := rfl

@[simp] theorem ofZeroLayerShearOrbit_complexity
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) :
    relativePatchComplexity (A.ofZeroLayerShearOrbit g) = relativePatchComplexity A := rfl

theorem ofZeroLayerShearOrbit_value_integer
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) (x : X → ℤ) :
    (A.ofZeroLayerShearOrbit g).value (fun i => (x i : ℝ)) =
      A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          (fullTaggedVariableWeight J) (zeroLayerPhysicalPoint x) g)) := by
  rw [ofZeroLayerShearOrbit, ofWeightedChartShearOrbit_value]
  have hpoint : (fun i => MvPolynomial.eval (fun k => (x k : ℝ)) (zeroLayerSpatialChart i)) =
      fun i => (zeroLayerPhysicalPoint (J := J) x i : ℝ) := by
    funext v
    rcases v with k | a
    · simp only [zeroLayerSpatialChart, Sum.elim_inl, MvPolynomial.eval_X,
        zeroLayerPhysicalPoint]
    · exact Fin.elim0 a.1
  rw [hpoint, NilpotentLieFiltration.polynomialOrbitRealEval_integer]

variable [Fintype (PolynomialShearIndex A.weight)]
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]
    [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra A.weight ℚ)]

theorem exists_zeroLayer_physical_niltest
    (M : ℝ≥0) (hA : ∀ i, realPolynomialMass (A.form.center i) ≤ M)
    {p : ℝ} (hcomplex : (A.shearNiltest M hA).ComplexityLE p)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) :
    ∃ T : (polynomialShearNilmanifold A.weight s A.weight_le).Niltest (fun _ : X => 1),
      T.observable = (A.shearNiltest M hA).observable ∧
      T.UnitIntervalValued ∧ T.ComplexityLE p ∧
      ∀ x : X → ℤ, T.eval x = ((A.ofZeroLayerShearOrbit g).value
        (fun i => (x i : ℝ)) : ℂ) := by
  obtain ⟨T, hobs, _, _, hunit, hcomp, hval⟩ := A.exists_ordinary_niltest_of_weighted_chart
    M hA hcomplex (fullTaggedVariableWeight J) zeroLayerSpatialChart
    zeroLayerSpatialChart_support g
  exact ⟨T, hobs, hunit, hcomp, hval⟩

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial RationalFilteredNilmanifold
open scoped BigOperators NNReal Classical TensorProduct

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
  {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
  {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]

structure AllocatedFrozenTaggedContext where
  U : ∀ j, Submodule ℝ (J j → ℝ)
  btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ
  hbtag : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))
  o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))
  R : Fin m → ℝ
  σ : Fin m → ℝ
  S : LayerSamplerScale (G := G) B U btag R σ
  hR : ∀ j, 0 < R j
  hσ : ∀ j, 0 < σ j
  poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)
  hm : ∀ j d, coefficients (poly j) d ∈ U j
  hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)
  N : X → ℕ
  hN : ∀ x, 0 < N x
  τ : ℝ
  ξ : ℝ
  hτ : 0 < τ
  hτ1 : τ ≤ 1
  hξ : ξ ≤ 1
  hσ1 : ∀ j, σ j ≤ 1
  Cgeo : Fin m → ℝ
  hCgeo : ∀ j, 0 ≤ Cgeo j
  hchart : ∀ j x,
    ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖
  hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8
  periodCap : ℝ
  coverCap : ℝ
  L : ℝ≥0

variable {B}

def AllocatedFrozenTaggedContext.sides
    (Γ : AllocatedFrozenTaggedContext (G := G) (X := X) (J := J) B)
    (keep : LayerSamplerVariables G I n B → Prop) : {i // keep i} → ℕ :=
  fun i => Sum.elim (fun _ : G => Γ.S.value)
    (allocatedPrincipalSides B Γ.U Γ.btag Γ.S) i.val

variable {LG MG : Type u} [LieRing LG] [LieAlgebra ℚ LG]
  [LieRing MG] [LieAlgebra ℚ MG] {s d e : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
  [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]

structure AllocatedFrozenTaggedPairInput
    (Γ : AllocatedFrozenTaggedContext (G := G) (X := X) (J := J) B)
    (Deck : Fin m → Type*) (keep : LayerSamplerVariables G I n B → Prop)
    (D : RationalFilteredNilmanifold LG s d) (E : RationalFilteredNilmanifold MG s e)
    (p : ℝ) where
  twist : NormalizedPolynomialTwist X (Σ j, J j) Γ.periodCap Γ.coverCap Γ.L
  c : ∀ j, Γ.U j
  a : X → ℤ
  v : Option (LayerSamplerVariables G I n B) × X → ℤ
  hv : v ∈ rectangularWeightIndices 0
    (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B Γ.U Γ.btag Γ.S (fun _ => 0))
      Γ.τ Γ.ξ Γ.N) 1
  sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
  read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ
  hread : AllocatedCenteredFramedRecoveredSampleAt B Γ.U Γ.btag Γ.hbtag Γ.o Γ.S
    Γ.hR Γ.hσ Γ.poly Γ.hm c a v sample read
  fixed : {i // ¬keep i} → ℤ
  hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i <
    Sum.elim (fun _ : G => Γ.S.value) (allocatedPrincipalSides B Γ.U Γ.btag Γ.S) i.val
  q : ℕ
  Q : ResidueBoxSlice (Γ.sides keep) q
  hq : 0 < q
  hlen : ∀ i, 0 < Q.length i
  hQ : ∀ i, Real.exp (-p) * (Γ.sides keep i : ℝ) ≤ Q.length i
  V : D.Niltest (fun _ : {i // keep i} => 1)
  W : E.Niltest (fun _ : {i // keep i} => 1)
  hp : 0 ≤ p
  hperiod : ((twist.modulus * twist.cover : ℕ) : ℝ) ≤ Real.exp p
  hvariationBound : (Γ.L : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
    ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p
  hV : V.ComplexityLE p
  hW : W.ComplexityLE p
  hWnorm : W.normBound ≤ 1
  η : LG →ₗ[ℚ] ℚ
  θ : MG →ₗ[ℚ] ℚ
  hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p
  hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p
  hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
    V.observable (z • x) = CircleFourier.character
      ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x
  hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
    W.observable (z • x) = CircleFourier.character
      ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x
  hK : (Fintype.card {i // keep i} : ℝ) ≤ p
  hbias : Real.exp (-p) ≤ ‖(Q.fullSliceLaw hlen).complexMean (fun t =>
    star (twist.eval Γ.N Γ.poly (integerSampledSpatial
      (allocatedFrozenIntegerFullChart B Γ.U Γ.btag Γ.o Γ.poly Γ.hm c a v sample keep fixed)
      t.val)) * (V.eval t.val * W.eval t.val))‖

theorem exists_allocatedFrozenTaggedPairInput_fixed_basis_step_drop
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ C A : ℕ, 2 ≤ C ∧ 2 ≤ A ∧ ∀
      {LG MG : Type u} [LieRing LG] [LieAlgebra ℚ LG] [LieRing MG] [LieAlgebra ℚ MG]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
      [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
      (D : RationalFilteredNilmanifold LG s d) (E : RationalFilteredNilmanifold MG s e)
      {pGeo : ℝ} (_hpGeo : 0 ≤ pGeo)
      (_hGeo : (pi (pairModels D E)).GeometryComplexityLE pGeo),
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra LG MG))) ℚ (PairAlgebra LG MG))
        (ω : Fin (finrank ℚ (PairAlgebra LG MG)) → ℕ)
        (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (b '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤ pGeo + 1) ∧
        (∀ i j, rationalLogHeight (b.repr ((pi (pairModels D E)).basis i) j) ≤ (pGeo + 3) ^ 5) ∧
      ∀ {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
        {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
        {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
        (Γ : AllocatedFrozenTaggedContext (G := G) (X := X) (J := J) B)
        (Deck : Fin m → Type*) (keep : LayerSamplerVariables G I n B → Prop)
        [Nonempty {i // keep i}] {p : ℝ}
        (input : AllocatedFrozenTaggedPairInput Γ Deck keep D E p)
        (_hP : ∀ i, Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤ (Γ.sides keep i : ℝ)),
        (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
          (pairFrequency input.η input.θ) (fun k => (Γ.sides keep k : ℝ))
          (pairOrbitSymbol D E input.V.orbit input.W.orbit b ω hF)
          ((fixedAdaptedSymbolTransferInput pGeo
            (pGeo + p + ((p + 2 + C) ^ C + (s : ℝ) * (9 * p + 23))) + A) ^ A) := by
  obtain ⟨C, A, hC, hA, hstep⟩ :=
    exists_allocated_frozen_tagged_twist_fixed_basis_step_drop s hs
  refine ⟨C, A, hC, hA, ?_⟩
  intro LG MG _ _ _ _ d e _ _ _ _ _ _ _ _ D E pGeo hpGeo hGeo
  obtain ⟨b, ω, hF, hforward, hinverse, hlocal⟩ := hstep D E hpGeo hGeo
  refine ⟨b, ω, hF, hforward, hinverse, ?_⟩
  intro m G X _ _ I J _ _ n B _ Γ Deck keep _ p input hP
  exact hlocal B Γ.U Γ.btag Γ.hbtag Γ.o Γ.S Γ.hR Γ.hσ Γ.poly Γ.hm Γ.hpoly
    input.c input.a Γ.N Γ.hN Γ.hτ Γ.hτ1 Γ.hξ input.v input.hv input.sample
    input.read input.hread Γ.hσ1 Γ.Cgeo Γ.hCgeo Γ.hchart Γ.hsmall input.twist
    input.hp input.hperiod input.hvariationBound keep input.fixed input.hfixed
    input.Q input.hq input.hlen input.hQ hP input.V input.W input.hV input.hW
    input.hWnorm input.η input.θ input.hηheight input.hθheight input.hη input.hθ
    input.hK input.hbias

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

def frozenTaggedContext
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (periodCap coverCap : ℝ) (Lip : ℝ≥0) :
    AllocatedFrozenTaggedContext (G := G) (X := X) (J := J) B where
  U := U
  btag := b
  hbtag := hb
  o := o
  R := R
  σ := σ
  S := S
  hR := hR
  hσ := hσ
  poly := poly
  hm := hm
  hpoly := hpoly
  N := N
  hN := A.size_pos
  τ := τ
  ξ := ξ
  hτ := A.trim_pos
  hτ1 := hτ1
  hξ := hξ
  hσ1 := hσ1
  Cgeo := Cgeo
  hCgeo := hCgeo
  hchart := hchart
  hsmall := hsmall
  periodCap := periodCap
  coverCap := coverCap
  L := Lip

end AllocatedExternalCandidateSampler

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    {periodCap coverCap : ℝ} {Lip : ℝ≥0}

local notation "Γ" => A.frozenTaggedContext hpoly hτ1 hξ hσ1 Cgeo hCgeo hchart hsmall
  periodCap coverCap Lip

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := Deck) A cost)

theorem localLaw_complexMean_eq_fullSliceLaw
    (f : (LayerSamplerVariables G I n B → ℤ) → ℂ) :
    C.localLaw.complexMean (fun site => f site.val) =
      (C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean
        (fun t => f (C.parameter t.val)) := by
  rw [C.localLaw_complexMean_parameter,
    C.slice.fullSliceLaw_complexMean_eq_expect_points _ C.step_pos,
    ← C.slice.fullSlicePoints_image_val]
  exact Finset.expect_image Subtype.val_injective.injOn

end AllocatedExternalLocalChart

namespace AllocatedFrozenTaggedPairInput

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := Deck) A cost)
    {LG MG LM : Type u} [LieRing LG] [LieAlgebra ℚ LG]
    [LieRing MG] [LieAlgebra ℚ MG] [LieRing LM] [LieAlgebra ℚ LM]
    {s d e t : ℕ} {D : RationalFilteredNilmanifold LG s d}
    {E : RationalFilteredNilmanifold MG s e} {Fmark : NilpotentLieFiltration LM t}
    {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (reference : D.Niltest (fullTaggedVariableWeight (X := X) J))
    (partner : E.Niltest (fullTaggedVariableWeight (X := X) J))
    (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    {p : ℝ} (hp : 0 ≤ p) (hcost : cost ≤ p)
    (hperiod : ((twist.modulus * twist.cover : ℕ) : ℝ) ≤ Real.exp p)
    (hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
      ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p)
    (hV : reference.ComplexityLE p) (hW : partner.ComplexityLE p)
    (hWnorm : partner.normBound ≤ 1)
    (η : LG →ₗ[ℚ] ℚ) (θ : MG →ₗ[ℚ] ℚ)
    (hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
    (hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
      reference.observable (z • x) = CircleFourier.character
        ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * reference.observable x)
    (hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
      partner.observable (z • x) = CircleFourier.character
        ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * partner.observable x)
    (hK : (Fintype.card C.Variables : ℝ) ≤ p)

def ofCandidate
    (hcorr : Real.exp (-p) ≤
      ‖(C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean (fun t =>
        star (twist.eval N poly (C.physical t.val)) *
          (reference.observable (candidate.value t.val) * partner.eval (C.chartValues t.val)))‖) :
    AllocatedFrozenTaggedPairInput Γ Deck C.keep D E p where
  twist := twist
  c := C.centerLift
  a := C.path.1.val
  v := C.path.2.val
  hv := by
    change C.path.2.val ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1
    simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq]
      using C.path.2.property
  sample := C.sample
  read := C.read
  hread := C.recovered
  fixed := C.fixed
  hfixed := C.fixed_in_box
  q := C.step
  Q := C.slice
  hq := C.step_pos
  hlen := C.slice.length_pos_of_dense C.dense
  hQ := fun i =>
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hcost))
      (Nat.cast_nonneg (A.sides i.val))).trans
        (C.slice.length_lower_of_dense C.step_pos C.dense i)
  V := reference.withOrbit candidate.orbit
  W := partner.integerChartPullback (fun _ : C.Variables => 1) C.integerChart C.integerChart_support
  hp := hp
  hperiod := hperiod
  hvariationBound := hvariation
  hV := hV
  hW := hW
  hWnorm := hWnorm
  η := η
  θ := θ
  hηheight := hηheight
  hθheight := hθheight
  hη := hη
  hθ := hθ
  hK := hK
  hbias := by
    change Real.exp (-p) ≤
      ‖(C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean (fun t =>
        star (twist.eval N poly (integerSampledSpatial C.integerChart t.val)) *
          ((reference.withOrbit candidate.orbit).eval t.val *
            (partner.integerChartPullback (fun _ : C.Variables => 1)
              C.integerChart C.integerChart_support).eval t.val))‖
    simp only [C.integerChart_spatial, Niltest.integerChartPullback_eval,
      Niltest.withOrbit_eval]
    exact hcorr

variable (hcorr : Real.exp (-p) ≤
  ‖(C.slice.fullSliceLaw (C.slice.length_pos_of_dense C.dense)).complexMean (fun t =>
    star (twist.eval N poly (C.physical t.val)) *
      (reference.observable (candidate.value t.val) * partner.eval (C.chartValues t.val)))‖)

local notation "candidateInput" => ofCandidate A hpoly hτ1 hξ hσ1 Cgeo hCgeo hchart hsmall
  C candidate reference partner twist hp hcost hperiod hvariation hV hW hWnorm
  η θ hηheight hθheight hη hθ hK hcorr

@[simp] theorem ofCandidate_V_orbit :
    (candidateInput).V.orbit = candidate.orbit := rfl

@[simp] theorem ofCandidate_W_orbit :
    (candidateInput).W.orbit =
      (partner.integerChartPullback (fun _ : C.Variables => 1)
        C.integerChart C.integerChart_support).orbit := rfl

def ofCandidate_of_localLaw
    (hcorr : Real.exp (-p) ≤ ‖C.localLaw.complexMean (fun site =>
      star (twist.eval N poly (A.physical C.path site)) *
        (reference.observable (candidate.value (C.retainedParameter site.val)) *
          partner.eval (fullTaggedPhysicalIntegerPoint J poly
            (fun j => (C.centerLift j).val) (A.physical C.path site))))‖) :
    AllocatedFrozenTaggedPairInput Γ Deck C.keep D E p := by
  apply ofCandidate A hpoly hτ1 hξ hσ1 Cgeo hCgeo hchart hsmall C candidate
    reference partner twist hp hcost hperiod hvariation hV hW hWnorm
    η θ hηheight hθheight hη hθ hK
  have he := C.localLaw_complexMean_eq_fullSliceLaw (fun x =>
    star (twist.eval N poly (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val))) *
      (reference.observable (candidate.value (C.retainedParameter x)) *
        partner.eval (fullTaggedPhysicalIntegerPoint J poly
          (fun j => (C.centerLift j).val)
          (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)))))
  change Real.exp (-p) ≤ ‖C.localLaw.complexMean (fun site =>
    star (twist.eval N poly (jointIntegerPhysicalSite site.val (C.path.1.val, C.path.2.val))) *
      (reference.observable (candidate.value (C.retainedParameter site.val)) *
        partner.eval (fullTaggedPhysicalIntegerPoint J poly
          (fun j => (C.centerLift j).val)
          (jointIntegerPhysicalSite site.val (C.path.1.val, C.path.2.val)))))‖ at hcorr
  rw [he] at hcorr
  have hf : (fun t : integerBox (fun i : C.Variables => A.sides i.val) =>
      star (twist.eval N poly (C.physical t.val)) *
        (reference.observable (candidate.value t.val) * partner.eval (C.chartValues t.val))) =
      (fun t => star (twist.eval N poly
        (jointIntegerPhysicalSite (C.parameter t.val) (C.path.1.val, C.path.2.val))) *
          (reference.observable (candidate.value (C.retainedParameter (C.parameter t.val))) *
            partner.eval (fullTaggedPhysicalIntegerPoint J poly
              (fun j => (C.centerLift j).val)
              (jointIntegerPhysicalSite (C.parameter t.val) (C.path.1.val, C.path.2.val))))) := by
    funext t
    rw [C.retainedParameter_parameter,
      C.chartValues_eq_physicalIntegerPoint hσ1 Cgeo hCgeo hchart hsmall hpoly t.val t.property]
    rfl
  rw [hf]
  exact hcorr

end AllocatedFrozenTaggedPairInput

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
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

namespace AllocatedExternalLocalChart

theorem withKeep_localLaw {cost : ℝ} {Deck : Fin m → Type*}
    (C : AllocatedExternalLocalChart (E := Deck) A cost)
    (keep : LayerSamplerVariables G I n B → Prop) (hkeep : C.keep = keep) :
    (C.withKeep keep hkeep).localLaw = C.localLaw := by
  cases hkeep
  rfl

end AllocatedExternalLocalChart

structure AllocatedExternalCandidateTaggedPairFamily
    (Deck : Fin m → Type*) (Ω Pivot : Type*) [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {s d₀ t : ℕ} {d : Pivot → ℕ}
    (D : RationalFilteredNilmanifold LG s d₀)
    (E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j))
    (Fmark : NilpotentLieFiltration LM t) (φ : LG →ₗ⁅ℚ⁆ LM)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (keep : LayerSamplerVariables G I n B → Prop)
    (cost p periodCap coverCap : ℝ) (Lip : ℝ≥0) where
  hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)
  hτ1 : τ ≤ 1
  hξ : ξ ≤ 1
  hσ1 : ∀ j, σ j ≤ 1
  Cgeo : Fin m → ℝ
  hCgeo : ∀ j, 0 ≤ Cgeo j
  hchart : ∀ j x,
    ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖
  hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8
  sourceChart : Ω → AllocatedExternalLocalChart (E := Deck) A cost
  keep_eq : ∀ a, (sourceChart a).keep = keep
  sourceCandidate : ∀ a, AllocatedExternalLocalCandidate (sourceChart a) D Fmark φ marked
  reference : Ω → Pivot → D.Niltest (fullTaggedVariableWeight (X := X) J)
  ambient : ∀ j, (E j).Niltest (fullTaggedVariableWeight (X := X) J)
  selected : ∀ j, (E j).Niltest (fullTaggedVariableWeight (X := X) J)
  selected_orbit : ∀ j, (selected j).orbit = (ambient j).orbit
  twist : Ω → Pivot → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip
  hp : 0 ≤ p
  hcost : cost ≤ p
  hperiod : ∀ a j, (((twist a j).modulus * (twist a j).cover : ℕ) : ℝ) ≤ Real.exp p
  hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
    ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p
  hV : ∀ a j, (reference a j).ComplexityLE p
  hW : ∀ j, (selected j).ComplexityLE p
  hWnorm : ∀ j, (selected j).normBound ≤ 1
  η : Pivot → LG →ₗ[ℚ] ℚ
  θ : ∀ j, MG j →ₗ[ℚ] ℚ
  hηheight : ∀ j i, rationalLogHeight (η j (D.basis i)) ≤ p
  hθheight : ∀ j i, rationalLogHeight (θ j ((E j).basis i)) ≤ p
  hη : ∀ a j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
    (reference a j).observable (z • x) = CircleFourier.character
      ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * (reference a j).observable x
  hθ : ∀ j z, z ∈ (E j).filtration.realification.subgroup s → ∀ x,
    (selected j).observable (z • x) = CircleFourier.character
      ((realifyFunctional (θ j) z.coord : ℝ) : CircleFourier.Circle) * (selected j).observable x
  hK : (Fintype.card {i // keep i} : ℝ) ≤ p
  hcorr : ∀ a j,
    let C := (sourceChart a).withKeep keep (keep_eq a)
    let candidate := (sourceCandidate a).withKeep keep (keep_eq a)
    Real.exp (-p) ≤ ‖(sourceChart a).localLaw.complexMean (fun site =>
      star ((twist a j).eval N poly (A.physical (sourceChart a).path site)) *
        ((reference a j).observable (candidate.value (C.retainedParameter site.val)) *
          (selected j).eval (fullTaggedPhysicalIntegerPoint J poly
            (fun k => ((sourceChart a).centerLift k).val)
            (A.physical (sourceChart a).path site))))‖

namespace AllocatedExternalCandidateTaggedPairFamily

variable {A} {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [∀ j, TopologicalSpace (ℝ ⊗[ℚ] MG j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] MG j)]
    [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] MG j)] [∀ j, T2Space (ℝ ⊗[ℚ] MG j)]
    {s d₀ t : ℕ} {d : Pivot → ℕ}
    {D : RationalFilteredNilmanifold LG s d₀}
    {E : ∀ j, RationalFilteredNilmanifold (MG j) s (d j)}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateTaggedPairFamily A Deck Ω Pivot D E Fmark φ marked
      keep cost p periodCap coverCap Lip)

def context : AllocatedFrozenTaggedContext (G := G) (X := X) (J := J) B :=
  A.frozenTaggedContext F.hpoly F.hτ1 F.hξ F.hσ1 F.Cgeo F.hCgeo F.hchart F.hsmall
    periodCap coverCap Lip

@[simp] theorem context_sides : F.context.sides keep = fun i => A.sides i.val := rfl

def chart (a : Ω) : AllocatedExternalLocalChart (E := Deck) A cost :=
  (F.sourceChart a).withKeep keep (F.keep_eq a)

def candidate (a : Ω) : AllocatedExternalLocalCandidate (F.chart a) D Fmark φ marked :=
  (F.sourceCandidate a).withKeep keep (F.keep_eq a)

@[simp] theorem chart_keep (a : Ω) : (F.chart a).keep = keep := rfl

@[simp] theorem chart_localLaw (a : Ω) : (F.chart a).localLaw = (F.sourceChart a).localLaw := by
  exact (F.sourceChart a).withKeep_localLaw A keep (F.keep_eq a)

def input (a : Ω) (j : Pivot) :
    AllocatedFrozenTaggedPairInput F.context Deck keep D (E j) p :=
  AllocatedFrozenTaggedPairInput.ofCandidate_of_localLaw A
    F.hpoly F.hτ1 F.hξ F.hσ1 F.Cgeo F.hCgeo F.hchart F.hsmall
    (F.chart a) (F.candidate a) (F.reference a j) (F.selected j) (F.twist a j)
    F.hp F.hcost (F.hperiod a j) F.hvariation (F.hV a j) (F.hW j) (F.hWnorm j)
    (F.η j) (F.θ j) (F.hηheight j) (F.hθheight j) (F.hη a j) (F.hθ j) F.hK
    (by rw [F.chart_localLaw]; exact F.hcorr a j)

def jointOrbit (a : Ω) : ∀ i : Option Pivot,
    (optionFactors D E i).filtration.realification.PolynomialOrbit
      (fun _ : {i // keep i} => 1)
  | none => (F.candidate a).orbit
  | some j => ((F.ambient j).integerChartPullback (fun _ : {i // keep i} => 1)
      (F.chart a).integerChart (F.chart a).integerChart_support).orbit

@[simp] theorem input_η (a : Ω) (j : Pivot) : (F.input a j).η = F.η j := rfl

@[simp] theorem input_θ (a : Ω) (j : Pivot) : (F.input a j).θ = F.θ j := rfl

@[simp] theorem input_V_orbit (a : Ω) (j : Pivot) :
    (F.input a j).V.orbit = (F.candidate a).orbit := rfl

theorem input_W_orbit (a : Ω) (j : Pivot) :
    (F.input a j).W.orbit = F.jointOrbit a (some j) := by
  change ((F.selected j).integerChartPullback (fun _ : {i // keep i} => 1)
    (F.chart a).integerChart (F.chart a).integerChart_support).orbit = _
  exact Niltest.integerChartPullback_orbit_eq_of_orbit_eq _ _ _ _ _ (F.selected_orbit j)

theorem pair_symbol (a : Ω) (j : Pivot)
    (c : Basis (Fin (finrank ℚ (PairAlgebra LG (MG j)))) ℚ (PairAlgebra LG (MG j)))
    (w : Fin (finrank ℚ (PairAlgebra LG (MG j))) → ℕ)
    (hc : ∀ k, (pi (pairModels D (E j))).filtration.layer k =
      Submodule.span ℚ (c '' {i | k ≤ w i})) :
    pairOrbitSymbol D (E j) (F.input a j).V.orbit (F.input a j).W.orbit c w hc =
      pairOrbitSymbol D (E j) (F.jointOrbit a none) (F.jointOrbit a (some j)) c w hc := by
  rw [F.input_V_orbit, F.input_W_orbit]
  rfl

end AllocatedExternalCandidateTaggedPairFamily

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalCandidatePhysicalScore
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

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

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    (D : RationalFilteredNilmanifold L r d) (Fmark : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)

namespace AllocatedExternalCandidateProblem
variable {A D Fmark φ marked observable weight cost massThreshold scoreThreshold}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

noncomputable def physicalIntegerPoint (x : X → ℤ) : X ⊕ (Σ j, J j) → ℤ :=
  fullTaggedPhysicalIntegerPoint J poly (fun j => (P.centerLift j).val) x

noncomputable def ambientPhysicalValue
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (x : X → ℤ) : D.Space :=
  QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
    (fullTaggedVariableWeight J) (P.physicalIntegerPoint x) ambient)

variable (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

theorem chartValues_eq_physicalIntegerPoint (z : P.productive)
    (u : (P.chart z).Variables → ℤ) (hu : u ∈ (P.chart z).slice.integerPoints) :
    (P.chart z).chartValues u = P.physicalIntegerPoint ((P.chart z).physical u) :=
  (P.chart z).chartValues_eq_physicalIntegerPoint_of_center
    hσ1 H hH hchart hsmall hp P.centerLift (P.chart_centerLift z) u hu

theorem ambientScore_eq_physical
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) (points : Finset ((P.chart z).Variables → ℤ))
    (hpoints : points ⊆ (P.chart z).slice.integerPoints) :
    P.ambientScore ambient z points =
      (𝔼 u ∈ points, weight ((P.chart z).physical u) *
        observable ((P.chart z).physical u)
          (P.ambientPhysicalValue ambient ((P.chart z).physical u))).re := by
  unfold ambientScore ambientPhysicalValue
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro u hu
  rw [P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp z u (hpoints hu)]

theorem localLaw_ambientPhysicalValue_score
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) :
    ((P.chart z).localLaw.complexMean (fun site => weight (A.physical z.val site) *
      observable (A.physical z.val site)
        (P.ambientPhysicalValue ambient (A.physical z.val site)))).re =
      P.ambientScore ambient z (P.chart z).slice.integerPoints := by
  rw [P.ambientScore_eq_physical hσ1 H hH hchart hsmall hp ambient z _ (Finset.Subset.refl _)]
  have he := (P.chart z).localLaw_complexMean_physical (fun x =>
    weight x * observable x (P.ambientPhysicalValue ambient x))
  rw [P.chart_path z] at he
  exact congrArg Complex.re he

theorem candidate_mark_eq_physical (z : P.productive)
    (u : (P.chart z).Variables → ℤ) (hu : u ∈ (P.chart z).slice.integerPoints) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval
        (fun _ : (P.chart z).Variables => 1) u (P.candidate z).orbit) =
      Fmark.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
        (P.physicalIntegerPoint ((P.chart z).physical u)) marked := by
  rw [(P.candidate z).mark_on_slice u hu,
    P.chartValues_eq_physicalIntegerPoint hσ1 H hH hchart hsmall hp z u hu]

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ForecastComparisonFloorPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def forecastComparisonMeshPolynomial (t grid : ℝ) : ℝ :=
  (2 * t + 1) * (grid + t + 9) + 12 * t + 2 * grid + t + 12

def forecastComparisonFloorPolynomial (t source grid : ℝ) : ℝ :=
  (5 * t + 2 * source + 32) +
    (4 * t + grid + forecastComparisonMeshPolynomial t grid + 12)

theorem forecastComparisonMeshPolynomial_nonneg {t grid : ℝ}
    (ht : 0 ≤ t) (hgrid : 0 ≤ grid) :
    0 ≤ forecastComparisonMeshPolynomial t grid := by
  unfold forecastComparisonMeshPolynomial
  positivity

theorem forecastComparisonFloorPolynomial_nonneg {t source grid : ℝ}
    (ht : 0 ≤ t) (hsource : 0 ≤ source) (hgrid : 0 ≤ grid) :
    0 ≤ forecastComparisonFloorPolynomial t source grid := by
  unfold forecastComparisonFloorPolynomial
  have := forecastComparisonMeshPolynomial_nonneg ht hgrid
  positivity

theorem forecastJointGridMeshLog_le_comparisonPolynomial (d : ℕ)
    {t P E grid : ℝ} (ht : 0 ≤ t) (hd : (d : ℝ) ≤ 2 * t)
    (hP0 : 0 ≤ P) (hP : P ≤ grid) (hE0 : 0 ≤ E) (hE : E ≤ t) :
    forecastJointGridMeshLog d P (E + 4) ≤ forecastComparisonMeshPolynomial t grid := by
  have hmul : ((d : ℝ) + 1) * (P + (E + 4) + 5) ≤
      (2 * t + 1) * (grid + t + 9) :=
    mul_le_mul (by linarith only [hd]) (by linarith only [hP, hE])
      (by linarith only [hP0, hE0]) (by linarith only [ht])
  unfold forecastJointGridMeshLog forecastComparisonMeshPolynomial
  linarith only [hmul, hd, hP, hE]

theorem forecastJointGridAmbientLog_le_comparisonPolynomial (d : ℕ)
    {t P E V Pτ grid : ℝ} (ht : 0 ≤ t) (hd : (d : ℝ) ≤ 2 * t)
    (hP0 : 0 ≤ P) (hP : P ≤ grid) (hE0 : 0 ≤ E) (hE : E ≤ t)
    (hV : V ≤ 2 * t) (hPτ : Pτ ≤ t) :
    forecastJointGridAmbientLog d P (E + 4) V Pτ ≤
      4 * t + grid + forecastComparisonMeshPolynomial t grid + 12 := by
  have hmesh := forecastJointGridMeshLog_le_comparisonPolynomial d ht hd hP0 hP hE0 hE
  unfold forecastJointGridAmbientLog
  linarith only [hmesh, hP, hE, hV, hPτ]

theorem allocatedFixedPathSlicedAmbientFloorLog_le_comparisonPolynomial (d : ℕ)
    {t D P V cost E Pg PR source grid : ℝ}
    (ht : 0 ≤ t) (hd : (d : ℝ) ≤ 2 * t)
    (hD : D ≤ t) (hP : P ≤ source) (hV : V ≤ 2 * t)
    (hcost : cost ≤ t) (hE0 : 0 ≤ E) (hE : E ≤ t)
    (hPg0 : 0 ≤ Pg) (hPg : Pg ≤ grid) (hPR : PR ≤ t)
    (hsource : 0 ≤ source) (hgrid : 0 ≤ grid) :
    allocatedFixedPathSlicedAmbientFloorLog d D P V cost E Pg PR ≤
      forecastComparisonFloorPolynomial t source grid := by
  have hmesh := forecastJointGridMeshLog_le_comparisonPolynomial d ht hd hPg0 hPg hE0 hE
  have hfirst : D + 2 * P + V + cost + E + 32 ≤ 5 * t + 2 * source + 32 := by
    linarith only [hD, hP, hV, hcost, hE]
  have hsecond : forecastJointGridSamplerLog d Pg (E + 4) V PR + 1 ≤
      4 * t + grid + forecastComparisonMeshPolynomial t grid + 12 := by
    unfold forecastJointGridSamplerLog
    linarith only [hmesh, hPg, hE, hV, hPR]
  have hfirst0 : 0 ≤ 5 * t + 2 * source + 32 := by positivity
  have hsecond0 : 0 ≤ 4 * t + grid + forecastComparisonMeshPolynomial t grid + 12 := by
    have := forecastComparisonMeshPolynomial_nonneg ht hgrid
    positivity
  unfold allocatedFixedPathSlicedAmbientFloorLog forecastComparisonFloorPolynomial
  exact max_le (hfirst.trans (le_add_of_nonneg_right hsecond0))
    (hsecond.trans (le_add_of_nonneg_left hfirst0))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalCandidateSamplerFacts
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct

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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem chart_recovered_at_common_center (z : P.productive) :
    AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      P.centerLift z.val.1.val z.val.2.val (P.chart z).sample (P.chart z).read := by
  have h := (P.chart z).recovered
  rw [P.chart_centerLift z, P.chart_path z] at h
  exact h

theorem currentGrade_spatial_support (z : P.productive) :
    z.val.2.val ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1 := by
  simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq]
    using z.val.2.property

theorem currentGrade_sampler_facts (z : P.productive) :
    AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      P.centerLift z.val.1.val z.val.2.val (P.chart z).sample (P.chart z).read ∧
    z.val.2.val ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1 ∧
    (∀ i : {i // ¬(P.chart z).keep i},
      0 ≤ (P.chart z).fixed i ∧ (P.chart z).fixed i <
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val) := by
  exact ⟨P.chart_recovered_at_common_center z, P.currentGrade_spatial_support z,
    (P.chart z).fixed_in_box⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

