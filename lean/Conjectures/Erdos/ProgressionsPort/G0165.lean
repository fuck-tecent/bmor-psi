import Conjectures.Erdos.ProgressionsPort.G0163

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFixedPathRationalComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Active" => PrincipalTupleIndex
  (fun a : {a // ¬short a} => B (Subtype.val a))
  (fun a : {a // ¬short a} => layerSamplerDegree I n (Subtype.val a))
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "law" => principalTupleWeights (α := Empty) B degree sides hSides

variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance fixedPathCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩

theorem allocatedFixedPath_crtRationalForecast_reference
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    {q : ℕ} [NeZero q] (hq : q ∣ N)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → ℂ) :
    let poly := allocatedForecastPolynomial short base noise deck projection
    (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
      (FiniteProbabilityWeights.uniform (Active → ZMod q)).complexMean (fun ar =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          test (forecastInactiveShortGrid B U basis S selected c u)
            (allocatedJointResidueOutput B U basis S base noise deck projection q rG
              (allocatedPrincipalResidueJoin B U basis S q u ar))))) =
      ∑' z, 𝔼 b : Out → ZMod N,
        ((rationalInactiveForecast (law)
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume z b / gridVolume : ℝ) : ℂ) *
            test z (fun j => ZMod.castHom hq (ZMod q) (b j)) := by
  simpa only [allocatedJointResidueOutput_join, FiniteProbabilityWeights.complexMean_const] using
    (allocatedJoint_crtRationalForecast_reference B U basis S primes exponent hR hσ
      selected hsmall c hc base noise deck projection hp hinj hcoprime origin hq hV
      (FiniteProbabilityWeights.uniform Unit) (fun _ => xref) (fun _ => test))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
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

include hR hσ in
theorem allocatedFixedPath_full_principal_residue_riemann
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → (FullInput → Option Empty → ZMod q) → ShortTuple → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ rG r u, LipschitzWith Kφ (φ rG r u))
    (hbound : ∀ rG r u y, ‖φ rG r u y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        φ (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v) (principalAxisRestrict short v)
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v) (fun _ _ => 0) (fun _ _ => 1)
              sample (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)))) -
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          ∫ k, ∫ v, φ rG (allocatedPrincipalResidueJoin B U basis S q u rA) u (fixedSpatialKernelMap budget (S.value : ℝ) z k,
            allocatedOriginalSampleLiftMap B U basis S lower width sample v)
            ∂unitBoxMeasure Input ∂unitBoxMeasure G)))‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  classical
  intro lower width K kernel law
  let shortLaw := allocatedUnconditionalShortPrincipalLaw B U basis S
  let active := FiniteProbabilityWeights.pi (fun _ : Input => integerScalarCubeWeights Empty S.value S.positive)
  let E := ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
      (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
    (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
      (Fintype.card G * ((q : ℝ) / S.value))
  let value := fun (x : G → IntegerScalarCubeBox Empty S.value) (u : ShortTuple) (v : Input → ℤ) =>
    φ (fun g => ((x g none : ℤ) : ZMod q))
      (allocatedPrincipalResidueJoin B U basis S q u (fun j => (v j : ZMod q))) u
      (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
        allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j : ℝ) / S.value))
  have hlabel (v : Original) :
      allocatedPrincipalResidueJoin B U basis S q (principalAxisRestrict short v)
        (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ZMod q)) =
        principalResidueLabel q v := by
    rw [← allocatedPrincipalResidueJoin_label_join B U basis S q,
      principalAxisJoin_restrict]
  have hpart (x : G → IntegerScalarCubeBox Empty S.value) :=
    allocatedPrincipal_integer_partition B U basis S (value x)
  simp only [value, hlabel] at hpart
  dsimp only [law]
  simp_rw [hpart]
  rw [FiniteProbabilityWeights.complexMean_commute kernel shortLaw]
  apply (shortLaw.norm_complexMean_sub_le _ _ (fun _ => E) ?_).trans_eq (shortLaw.mean_const E)
  intro u _
  exact allocatedFixedPath_joint_residue_riemann B U basis hR hσ S z hz u sample hs
    ht hσbound b hη A hA htail hS q hsize hsmall
    (fun rG rA => φ rG (allocatedPrincipalResidueJoin B U basis S q u rA) u)
    (fun rG rA => hφ rG _ u) (fun rG rA => hbound rG _ u)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance fixedPathComparisonCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

include hR hσ in
theorem allocatedFixedPath_rational_forecast_comparison
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    {Cidx : Type*} (selected : Cidx → Σ j : Fin m, Fin (n j))
    (hshort : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (physicalNoise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    (hqN : q ∣ N) {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (Cidx → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ grid residue, LipschitzWith Kφ (test grid residue))
    (hbound : ∀ grid residue y, ‖test grid residue y‖ ≤ 1) :
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let poly := allocatedForecastPolynomial short base physicalNoise deck projection
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        test (forecastInactiveShortGrid B U basis S selected c (principalAxisRestrict short v))
          (allocatedJointResidueOutput B U basis S base physicalNoise deck projection q
            (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
              (fun _ _ => 0) (fun _ _ => 1) sample
              (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)))) -
      (∑' grid, 𝔼 residue : Out → ZMod N,
        ((rationalInactiveForecast law
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume grid residue / gridVolume : ℝ) : ℂ) *
          ∫ k, ∫ v, test grid (fun j => ZMod.castHom hqN (ZMod q) (residue j))
            (fixedSpatialKernelMap budget (S.value : ℝ) z k,
              allocatedOriginalSampleLiftMap B U basis S lower width sample v)
            ∂unitBoxMeasure Input ∂unitBoxMeasure G)‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  classical
  intro c poly lower width K kernel law
  have hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support := by
    intro a d
    exact ((mixedArraySupported_iff_rows _ _ _ (sample (selected a).1)).mp
      (hs (selected a).1)).2 (selected a).2 d
  have he := allocatedFixedPath_full_principal_residue_riemann B U basis hR hσ S
    z hz sample hs ht hσbound b hη A hA htail hS q hsize hsmall
    (fun rG r u => test (forecastInactiveShortGrid B U basis S selected c u)
      (allocatedJointResidueOutput B U basis S base physicalNoise deck projection q rG r))
    (fun _ _ _ => hφ _ _) (fun _ _ _ => hbound _ _)
  have href := allocatedFixedPath_crtRationalForecast_reference B U basis S primes exponent
    hR hσ selected hshort c hc xref base physicalNoise deck projection hp hinj hcoprime origin hqN hV
    (fun grid residue => ∫ k, ∫ v, test grid residue
      (fixedSpatialKernelMap budget (S.value : ℝ) z k,
        allocatedOriginalSampleLiftMap B U basis S lower width sample v)
      ∂unitBoxMeasure Input ∂unitBoxMeasure G)
  dsimp only [lower, width] at he href
  rw [href] at he
  exact he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedCenteredMeasurableFramedBadTail
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}

def allocatedJointFrameRead {R : Type*} [Add R] (a : X → R)
    (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    AllocatedActualCoefficientIndex G X I E n B → R
  | .inl (none,x) => a x + f (.inl (none,x))
  | .inl (some k,x) => f (.inl (some k,x))
  | .inr k => f (.inr k)

theorem allocatedJointFrameRead_noise (a : X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedReadNoise (allocatedJointFrameRead a f) =
      fun t => BooleanCubeKernel.jointIntegerFrame (a, allocatedReadNoise f) t.1 t.2 := by
  funext t
  rcases t with ⟨k,x⟩
  cases k <;> rfl

@[simp] theorem allocatedJointFrameRead_noise_some {R : Type*} [Add R] (a : X → R)
    (f : AllocatedActualCoefficientIndex G X I E n B → R)
    (k : LayerSamplerVariables G I n B) (x : X) :
    allocatedReadNoise (allocatedJointFrameRead a f) (some k,x) =
      allocatedReadNoise f (some k,x) := rfl

@[simp] theorem allocatedJointFrameRead_deck {R : Type*} [Add R] (a : X → R)
    (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    allocatedReadDeck (allocatedJointFrameRead a f) = allocatedReadDeck f := rfl

@[simp] theorem allocatedJointFrameRead_projection {R : Type*} [Add R] (a : X → R)
    (f : AllocatedActualCoefficientIndex G X I E n B → R) :
    allocatedReadProjection (allocatedJointFrameRead a f) = allocatedReadProjection f := rfl

theorem allocatedJointFrameRead_reduce (M : ℕ) (a : X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    (fun i => ((allocatedJointFrameRead a f i : ℤ) : ZMod M)) =
      allocatedJointFrameRead (fun x => (a x : ZMod M)) (fun i => (f i : ZMod M)) := by
  funext i
  rcases i with ⟨k,x⟩ | k
  · cases k
    · exact Int.cast_add _ _
    · rfl
  · rfl

variable [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]

theorem allocatedOriginalCongruenceTop_congr_slopes
    (inactive : LayerSamplerAxis I n → Prop) (M : ℕ)
    (f g : AllocatedActualCoefficientIndex G X I E n B → ZMod M)
    (hnoise : ∀ (k : LayerSamplerVariables G I n B) (x : X),
      allocatedReadNoise f (some k,x) = allocatedReadNoise g (some k,x))
    (hdeck : allocatedReadDeck f = allocatedReadDeck g)
    (hinteger : ∀ (j : Fin m) (i : Fin (n j)),
      allocatedReadProjection f ⟨j,Sum.inr i⟩ = allocatedReadProjection g ⟨j,Sum.inr i⟩)
    (j : Fin m) (v : LayerSamplerVariables G I n B → ZMod M)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    allocatedOriginalTaggedTop inactive j (allocatedReadNoise f) (allocatedReadDeck f)
      (fun a => allocatedReadProjection f ⟨j,a.val⟩) v
      (allocatedCongruenceOutputEmbedding inactive j o) =
    allocatedOriginalTaggedTop inactive j (allocatedReadNoise g) (allocatedReadDeck g)
      (fun a => allocatedReadProjection g ⟨j,a.val⟩) v
      (allocatedCongruenceOutputEmbedding inactive j o) := by
  rcases o with x | i | a
  · exact spatialRankPolynomial_conditioned_top_congr (allocatedLongEmbedding inactive)
      (fun k => allocatedReadNoise f (k,x.val)) (fun k => allocatedReadNoise g (k,x.val))
      (fun k => hnoise k x.val) v v
  · simp only [allocatedCongruenceOutputEmbedding_deck, allocatedOriginalTaggedTop, hdeck]
  · simp only [allocatedCongruenceOutputEmbedding_integer, allocatedOriginalTaggedTop, hinteger]

variable [Fintype X] [∀ j, Fintype (E j)]

theorem allocatedResidueModulusBad_congr_slopes
    (inactive : LayerSamplerAxis I n → Prop) (C : ℝ) (M : ℕ) [NeZero M]
    (f g : AllocatedActualCoefficientIndex G X I E n B → ZMod M)
    (hnoise : ∀ (k : LayerSamplerVariables G I n B) (x : X),
      allocatedReadNoise f (some k,x) = allocatedReadNoise g (some k,x))
    (hdeck : allocatedReadDeck f = allocatedReadDeck g)
    (hinteger : ∀ (j : Fin m) (i : Fin (n j)),
      allocatedReadProjection f ⟨j,Sum.inr i⟩ = allocatedReadProjection g ⟨j,Sum.inr i⟩) :
    allocatedResidueModulusBad inactive C M f = allocatedResidueModulusBad inactive C M g := by
  unfold allocatedResidueModulusBad
  simp only [allocatedOriginalCongruenceTop_congr_slopes inactive M f g hnoise hdeck hinteger]

theorem allocatedActualModulusBad_jointFrame
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (M : ℕ) [NeZero M] (a : X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedActualModulusBad inactive spatial kernel block C M (allocatedJointFrameRead a f) =
      allocatedActualModulusBad inactive spatial kernel block C M f := by
  rw [allocatedActualModulusBad_eq_residue, allocatedActualModulusBad_eq_residue,
    allocatedJointFrameRead_reduce]
  exact allocatedResidueModulusBad_congr_slopes inactive C M _ _ (fun _ _ => rfl) rfl (fun _ _ => rfl)

theorem allocatedJointFrameRead_rankBad
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) (p d : ℕ)
    (a : X → ℤ) (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedCongruenceRankBad inactive
      (allocatedReadNoise (allocatedJointFrameRead a f)) (allocatedReadDeck (allocatedJointFrameRead a f))
      (fun j b => allocatedReadProjection (allocatedJointFrameRead a f) ⟨j,b.val⟩)
      spatial kernel block P C p d
      (allocatedCongruenceIntegerSelectedCoefficients inactive
        (allocatedReadNoise (allocatedJointFrameRead a f)) (allocatedReadDeck (allocatedJointFrameRead a f))
        (fun j b => allocatedReadProjection (allocatedJointFrameRead a f) ⟨j,b.val⟩)
        spatial kernel block) =
    allocatedCongruenceRankBad inactive (allocatedReadNoise f) (allocatedReadDeck f)
      (fun j b => allocatedReadProjection f ⟨j,b.val⟩) spatial kernel block P C p d
      (allocatedCongruenceIntegerSelectedCoefficients inactive (allocatedReadNoise f) (allocatedReadDeck f)
        (fun j b => allocatedReadProjection f ⟨j,b.val⟩) spatial kernel block) := by
  unfold allocatedCongruenceRankBad smoothResiduePrimeBad
  apply propext
  apply exists_congr
  intro hp
  let : NeZero p := inferInstanceAs (NeZero (⟨p,hp⟩ : P).val)
  exact (allocatedActualModulusBad_jointFrame inactive spatial kernel block C (p ^ d) a f).to_iff

theorem allocatedJointFrameRead_badDepth
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (C : ℝ) (p : ℕ)
    (a : X → ℤ) (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedCongruenceBadDepth inactive
      (allocatedReadNoise (allocatedJointFrameRead a f)) (allocatedReadDeck (allocatedJointFrameRead a f))
      (fun j b => allocatedReadProjection (allocatedJointFrameRead a f) ⟨j,b.val⟩)
      spatial kernel block P A C p =
    allocatedCongruenceBadDepth inactive (allocatedReadNoise f) (allocatedReadDeck f)
      (fun j b => allocatedReadProjection f ⟨j,b.val⟩) spatial kernel block P A C p := by
  unfold allocatedCongruenceBadDepth largestTestedBadDepth
  simp only [allocatedJointFrameRead_rankBad]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

omit [Fintype G] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ a, Fintype (B a)] in

theorem allocatedReplaceReadNoise_eq_jointFrame
    (base : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hf : allocatedReadNoise f = integerBaseTranslation base + z) :
    allocatedReplaceReadNoise B z f = allocatedJointFrameRead (-base) f := by
  funext i
  rcases i with ⟨k,x⟩ | i
  · have h := congrFun hf (k,x)
    cases k with
    | none =>
      change z (none,x) = -base x + f (.inl (none,x))
      change f (.inl (none,x)) = base x + z (none,x) at h
      omega
    | some k =>
      change z (some k,x) = f (.inl (some k,x))
      simpa only [allocatedReadNoise, Pi.add_apply, integerBaseTranslation,
        baseArrayJoin, Pi.zero_apply, zero_add] using h.symm
  · rfl

variable [Fintype X]

theorem allocatedReplaceReadNoise_modulusBad
    (base : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hf : allocatedReadNoise f = integerBaseTranslation base + z)
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,b.val⟩)
    (C : ℝ) (M : ℕ) [NeZero M] :
    allocatedActualModulusBad inactive spatial kernel block C M (allocatedReplaceReadNoise B z f) =
      allocatedActualModulusBad inactive spatial kernel block C M f := by
  rw [allocatedReplaceReadNoise_eq_jointFrame B base z f hf]
  exact allocatedActualModulusBad_jointFrame inactive spatial kernel block C M (-base) f

theorem allocatedReplaceReadNoise_primeBad
    (base : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hf : allocatedReadNoise f = integerBaseTranslation base + z)
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,b.val⟩)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) (p d : ℕ) :
    allocatedActualPrimeBad inactive spatial kernel block P C p d (allocatedReplaceReadNoise B z f) =
      allocatedActualPrimeBad inactive spatial kernel block P C p d f := by
  rw [allocatedReplaceReadNoise_eq_jointFrame B base z f hf]
  exact allocatedJointFrameRead_rankBad inactive spatial kernel block P C p d (-base) f

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

section BadDepth
variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]
variable (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ)

theorem allocatedActualPrimeBad_jointFrame (p d : ℕ) (a : X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedActualPrimeBad inactive spatial kernel block P C p d (allocatedJointFrameRead a f) =
      allocatedActualPrimeBad inactive spatial kernel block P C p d f := by
  rw [allocatedActualPrimeBad_eq_rankBad, allocatedActualPrimeBad_eq_rankBad]
  exact allocatedJointFrameRead_rankBad inactive spatial kernel block P C p d a f

theorem allocatedActualPrimeBad_depth_jointFrame (A : ℕ → ℕ) (p : ℕ) (a : X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P C) p
        (allocatedJointFrameRead a f) =
      largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P C) p f := by
  rw [allocatedActualPrimeBad_depth, allocatedActualPrimeBad_depth]
  exact allocatedJointFrameRead_badDepth inactive spatial kernel block P A C p a f

theorem allocatedActualPrimeBad_product_jointFrame (A : ℕ → ℕ) (a : X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    (∏ p ∈ P, p ^ largestTestedBadDepth A
      (allocatedActualPrimeBad inactive spatial kernel block P C) p (allocatedJointFrameRead a f)) =
    ∏ p ∈ P, p ^ largestTestedBadDepth A
      (allocatedActualPrimeBad inactive spatial kernel block P C) p f := by
  simp only [allocatedActualPrimeBad_depth_jointFrame]

end BadDepth

section RecoveredSample
variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {c : ∀ j, U j} {a : X → ℤ}
variable {sample : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I E n B → ℤ}

theorem AllocatedCenteredRecoveredSampleReadAt.jointFrame
    (h : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
      inactive spatial kernel block C center c a sample read)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedReadNoise (allocatedJointFrameRead a (read z)) =
        (fun t => jointIntegerFrame (a,z) t.1 t.2) ∧
    allocatedReadDeck (allocatedJointFrameRead a (read z)) = allocatedReadDeck (read z) ∧
    allocatedReadProjection (allocatedJointFrameRead a (read z)) = allocatedReadProjection (read z) ∧
    (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center a z ≠ 0 →
      canonicalCoefficientSample U b hb o (sample z) =
        affineSampleCoefficientTorus U (fun j => subtractConstant (c j).val (poly j))
          (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hm j))
          (fun k x => (jointIntegerFrame (a,z) k x : ℝ)) ∧
      (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (sample z j) ∧
        mixedArraySupported (allocatedLayerCenters B U b S j)
          (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample z j)) ∧
      (∀ d, |coefficientSamplerAmbientPoint U b o (sample z) d| < 1/2) ∧
      (∀ (j : Fin m) (i : Fin (n j))
        (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
        allocatedReadProjection (allocatedJointFrameRead a (read z)) ⟨j, Sum.inr i⟩ e =
          (sample z j).2 i e)) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · rw [allocatedJointFrameRead_noise, (h z).1]
  · intro hz
    have hs := (h z).2 hz
    refine ⟨?_, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
    exact hs.1.trans (affineSampleCoefficientTorus_joint_frame U
      (fun j => subtractConstant (c j).val (poly j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hm j)) a z)

end RecoveredSample
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {c : ∀ j, U j} {a : X → ℤ}
variable {sample : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I E n B → ℤ}

theorem AllocatedCenteredRecoveredSampleReadAt.centeredJointFrame_read
    (h : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
      inactive spatial kernel block C center c a sample read)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedReplaceReadNoise B z (allocatedJointFrameRead a (read z)) = read z := by
  funext i
  rcases i with i | i
  · exact (congrFun (h z).1 i).symm
  · rfl

theorem AllocatedCenteredRecoveredSampleReadAt.centeredJointFrame_cover
    (h : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
      inactive spatial kernel block C center c a sample read)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hz : allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center a z ≠ 0)
    (q : ℕ) [NeZero q]
    (event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop) :
    coefficientDeckChartEvent U bW b hb o q event
      (affineCoefficientCoverSample U (fun j => subtractConstant (c j).val (poly j))
        (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hm j)) q
        (fun k x => (jointIntegerFrame (a,z) k x : ℝ))) ↔
      event (allocatedReadCoefficientChartResidues
        (fun i => (allocatedReplaceReadNoise B z
          (allocatedJointFrameRead a (read z)) i : ZMod q))) := by
  have hs := ((h z).2 hz).2.2.2.2.1 q (NeZero.pos q) event
  rw [h.centeredJointFrame_read B U bW b hb o S hR hσ poly hm
    inactive spatial kernel block C z]
  change coefficientDeckChartEvent U bW b hb o q event
    (affineCoefficientCoverSample U
      (fun j => translate (fun x => (a x : ℝ)) (subtractConstant (c j).val (poly j)))
      (fun j => coefficients_translate_mem (U j) (fun x => (a x : ℝ))
        (subtractConstant (c j).val (poly j))
        (coefficients_subtractConstant_mem (U j) (c j) (poly j) (hm j))) q
      (fun k x => (z (k,x) : ℝ))) ↔
    event (allocatedReadCoefficientChartResidues (fun i => (read z i : ZMod q))) at hs
  rw [affineCoefficientCoverSample_joint_frame] at hs
  exact hs

theorem AllocatedCenteredRecoveredSampleReadAt.centeredJointFrame_recovery
    (h : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
      inactive spatial kernel block C center c a sample read)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hz : allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center a z ≠ 0) :
    allocatedReadNoise (allocatedReplaceReadNoise B z
      (allocatedJointFrameRead a (read z))) = z ∧
    canonicalCoefficientSample U b hb o (sample z) =
      affineSampleCoefficientTorus U (fun j => subtractConstant (c j).val (poly j))
        (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hm j))
        (fun k x => (jointIntegerFrame (a,z) k x : ℝ)) ∧
    (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (sample z j) ∧
      mixedArraySupported (allocatedLayerCenters B U b S j)
        (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j)
        (sample z j)) ∧
    (∀ d, |coefficientSamplerAmbientPoint U b o (sample z) d| < 1/2) ∧
    (∀ (j : Fin m) (i : Fin (n j))
      (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
      allocatedReadProjection (allocatedReplaceReadNoise B z
        (allocatedJointFrameRead a (read z))) ⟨j, Sum.inr i⟩ e = (sample z j).2 i e) ∧
    (∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
      ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E q → Prop,
        coefficientDeckChartEvent U bW b hb o q event
          (affineCoefficientCoverSample U (fun j => subtractConstant (c j).val (poly j))
            (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hm j)) q
            (fun k x => (jointIntegerFrame (a,z) k x : ℝ))) ↔
          event (allocatedReadCoefficientChartResidues
            (fun i => (allocatedReplaceReadNoise B z
              (allocatedJointFrameRead a (read z)) i : ZMod q)))) := by
  have hs := (h.jointFrame B U bW b hb o S hR hσ poly hm
    inactive spatial kernel block C z).2.2.2 hz
  refine ⟨rfl, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
  intro q hq
  let : NeZero q := ⟨hq.ne'⟩
  exact h.centeredJointFrame_cover B U bW b hb o S hR hσ poly hm
    inactive spatial kernel block C z hz q

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (rankC : ℝ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (c : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ∀ j, U j)
variable (hc : Measurable c)
variable (sample : CoefficientTorus (K := LayerSamplerVariables G I n B) U → (X → ℤ) →
  (Option (LayerSamplerVariables G I n B) × X → ℤ) → CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (read : CoefficientTorus (K := LayerSamplerVariables G I n B) U → (X → ℤ) →
  (Option (LayerSamplerVariables G I n B) × X → ℤ) → AllocatedActualCoefficientIndex G X I E n B → ℤ)
variable (hread : ∀ center a, AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
  inactive spatial kernel block rankC center (c center) a (sample center a) (read center a))
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
variable (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (hD : ∀ center, 0 < selectedJointDensityMass bases stride cells width
  (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center))
local notation "jointLaw" => (fun center => selectedJointFiniteLaw bases hbases stride cells width hwidth hZ
  (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)
  (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm center) (hD center))
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U)) [IsProbabilityMeasure μ]
variable (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (cutoff : ℕ)

omit [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)] in
theorem allocatedCentered_joint_weight_measurable : ∀ x, Measurable (fun center => (jointLaw center).weight x) :=
    selectedJointFiniteLaw_weight_measurable bases hbases stride cells width hwidth hZ
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm)
      (allocatedCenteredJointDensity_measurable_center B U b hb o hR hσ S poly hm)
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) hD

omit [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)] in
include hread in
theorem allocatedCentered_joint_positive_rankCertificate : ∀ center (x : bases × rectangularWeightIndices 0 width 1),
      0 < (jointLaw center).weight x →
      AllocatedPhysicalRankReadCertificate B U bW b hb o
        (allocatedCenteredConditionalPolynomial U poly (c center) x.1.val)
        (allocatedCenteredConditionalPolynomial_mem U poly hm (c center) x.1.val)
        inactive spatial kernel block rankC x.2.val (read center x.1.val x.2.val) := by
    intro center x hx
    have hdensity := (selectedJointFiniteLaw_support bases hbases stride cells width hwidth hZ
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm center) (hD center) x hx).2.ne'
    exact ((hread center x.1.val x.2.val).2 hdensity).2.2.2.2.2

include hc hread in

theorem exists_allocatedCentered_measurable_unframed_bad_tail
    {ε : ℝ} (hbound : (centeredFiniteProbabilityMeasure μ jointLaw).real
      {z | cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
        (allocatedActualPrimeBad inactive spatial kernel block P rankC) p
        (read z.1 z.2.1.val z.2.2.val)} ≤ ε) :
    ∃ bad : Set (CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
        (bases × rectangularWeightIndices 0 width 1)),
      MeasurableSet bad ∧ (centeredFiniteProbabilityMeasure μ jointLaw).real bad ≤ ε ∧
      ∀ center x, 0 < (jointLaw center).weight x →
        (cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
          (allocatedActualPrimeBad inactive spatial kernel block P rankC) p
          (read center x.1.val x.2.val) ↔ (center,x) ∈ bad) := by
  have hweight := allocatedCentered_joint_weight_measurable B U b hb o S hR hσ poly hm
    stride cells width hwidth hZ bases hbases hD
  have hcertificate := allocatedCentered_joint_positive_rankCertificate B U bW b hb o S hR hσ poly hm
    inactive spatial kernel block rankC c sample read hread stride cells width hwidth hZ bases hbases hD
  obtain ⟨bad, hbad, hmassbad, heq, _⟩ := exists_allocatedCentered_badProduct_measurable_tail
    (C := CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (Ω := bases × rectangularWeightIndices 0 width 1) B U bW b hb o poly hm inactive spatial kernel block rankC c hc
    (fun x => x.1.val) (fun x => x.2.val) jointLaw
    (fun center x => read center x.1.val x.2.val) hcertificate P A cutoff μ hweight hbound
  exact ⟨bad, hbad, hmassbad, heq⟩

include hc hread in

theorem exists_allocatedCentered_measurable_framed_bad_tail
    {ε : ℝ} (hbound : (centeredFiniteProbabilityMeasure μ jointLaw).real
      {z | cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
        (allocatedActualPrimeBad inactive spatial kernel block P rankC) p
        (read z.1 z.2.1.val z.2.2.val)} ≤ ε) :
    ∃ bad : Set (CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
        (bases × rectangularWeightIndices 0 width 1)),
      MeasurableSet bad ∧ (centeredFiniteProbabilityMeasure μ jointLaw).real bad ≤ ε ∧
      (∀ center x, 0 < (jointLaw center).weight x →
        ((center,x) ∈ bad ↔ cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
          (allocatedActualPrimeBad inactive spatial kernel block P rankC) p
          (allocatedJointFrameRead x.1.val (read center x.1.val x.2.val)))) ∧
      ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ jointLaw,
        z ∈ bad ↔ cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
          (allocatedActualPrimeBad inactive spatial kernel block P rankC) p
          (allocatedJointFrameRead z.2.1.val (read z.1 z.2.1.val z.2.2.val)) := by
  have hweight := allocatedCentered_joint_weight_measurable B U b hb o S hR hσ poly hm
    stride cells width hwidth hZ bases hbases hD
  obtain ⟨bad, hbad, hmassbad, heq⟩ := exists_allocatedCentered_measurable_unframed_bad_tail
    B U bW b hb o S hR hσ poly hm inactive spatial kernel block rankC c hc sample read hread
    stride cells width hwidth hZ bases hbases hD μ P A cutoff hbound
  have hpositive : ∀ center x, 0 < (jointLaw center).weight x →
      ((center,x) ∈ bad ↔ cutoff < ∏ p ∈ P, p ^ largestTestedBadDepth A
        (allocatedActualPrimeBad inactive spatial kernel block P rankC) p
        (allocatedJointFrameRead x.1.val (read center x.1.val x.2.val))) := by
    intro center x hx
    rw [allocatedActualPrimeBad_product_jointFrame]
    exact (heq center x hx).symm
  refine ⟨bad, hbad, hmassbad, hpositive, ?_⟩
  exact (centeredFiniteProbabilityMeasure_ae_positive_weight μ jointLaw hweight).mono
    (fun z hz => hpositive z.1 z.2 hz)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FixedSpatialKernelNativeForecastSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {V Out : Type*} [Fintype V] [DecidableEq V] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_retained_character_sites
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    (poly : Out → MvPolynomial (V ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (V → ZMod N))
    (T : ℕ) (_hT : 0 < T)
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hTv : (T : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E)
    (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : T ≤ S.value) (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    {Pscale : ℝ} (hPscale : 0 ≤ Pscale)
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      (∑ χ : Ch, ∑ t : Σ r : Pos χ, ∀ a, (e χ r a).Term,
        ‖forecastSiteMixtureCoefficient (e χ)
          (fun r => (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
            forecastInactiveCharacterCoefficient poly N pRat χ.val r.val) t‖)
        ≤ (T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ) (outPoint : Out → ZMod N),
        ‖(∑ χ : Ch, ((∏ a, (scale a : ℝ)) : ℂ) *
          law.complexMean (fun y => finiteImageCharacteristic pRat
            (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ.val *
            (if forecastInactiveFixedOutput B U b S selected c x y = (fun a _ => z a)
              then (1 : ℂ) else 0)) * star (χ.val outPoint)) -
          (∑ χ : Ch, (∑ r : Pos χ, (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
            forecastInactiveCharacterCoefficient poly N pRat χ.val r.val *
            siteFamilyEval (e χ r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a)) *
              star (χ.val outPoint))‖ ≤ (T : ℝ) ^ (Fintype.card Out + 1) * δ := by
  intro law Ch Pos scale W O
  have horder (χ : Ch) : orderOf χ.val ≤ T := (Finset.mem_filter.mp χ.property).2
  have heach (χ : Ch) := exists_forecastInactive_character_physical_site B U b S hR hσ
    selected hselected poly N pRat χ.val hD hP hp hv hPp
    ((Nat.cast_le.mpr (horder χ)).trans hTv) hδ hE hδE
    ((horder χ).trans hsize) hR1 hsmall hgrid c hc hσ1 L hL
    ((scalarCubePrimitiveEnvelope_mono Empty L (le_refl (1 : ℝ≥0))
      (le_refl (0 : ℝ≥0)) (horder χ)).trans hprimitive)
    hB hPscale hRinv hslots
  choose e he hmass herr using heach
  have hcard : (Fintype.card Ch : ℝ) ≤ (T : ℝ) ^ (Fintype.card Out + 1) := by
    have hb := finiteCharacter_boundedOrder_card_le (integerResidueTuple (J := Out) N)
      (integerResidueTuple_surjective N) T
    have hnat : Fintype.card Ch ≤ T ^ (Fintype.card Out + 1) := by
      simpa only [Fintype.card_coe] using hb
    exact_mod_cast hnat
  refine ⟨e, he, ?_, ?_⟩
  · calc
      _ ≤ ∑ _χ : Ch, Real.exp (Fintype.card A * O) :=
        Finset.sum_le_sum (fun χ _ => hmass χ)
      _ = (Fintype.card Ch : ℝ) * Real.exp (Fintype.card A * O) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
  · intro x z outPoint
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ χ : Ch, ‖((∏ a, (scale a : ℝ)) : ℂ) *
          law.complexMean (fun y => finiteImageCharacteristic pRat
            (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ.val *
            (if forecastInactiveFixedOutput B U b S selected c x y = (fun a _ => z a)
              then (1 : ℂ) else 0)) * star (χ.val outPoint) -
          (∑ r : Pos χ, (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
            forecastInactiveCharacterCoefficient poly N pRat χ.val r.val *
            siteFamilyEval (e χ r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a)) *
              star (χ.val outPoint)‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : Ch, δ := by
        apply Finset.sum_le_sum
        intro χ _
        rw [← sub_mul, norm_mul, norm_star, AddChar.norm_apply, mul_one]
        exact herr χ x z
      _ = (Fintype.card Ch : ℝ) * δ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hδ.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {V Out : Type*} [Fintype V] [DecidableEq V] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecast_rational_site_approximation
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    (poly : Out → MvPolynomial (V ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (V → ZMod N))
    (T : ℕ) (hT : 0 < T)
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hTv : (T : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E)
    (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : T ≤ S.value) (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    {Pscale : ℝ} (hPscale : 0 ≤ Pscale)
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    {Cdecay Pdecay : ℝ} (hCdecay : 0 ≤ Cdecay)
    (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)
    (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay)) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      (∑ χ : Ch, ∑ t : Σ r : Pos χ, ∀ a, (e χ r a).Term,
        ‖forecastSiteMixtureCoefficient (e χ)
          (fun r => (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
            forecastInactiveCharacterCoefficient poly N pRat χ.val r.val) t‖)
        ≤ (T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ) (outPoint : Out → ZMod N),
        ‖(rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected c x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          (∑ χ : Ch, (∑ r : Pos χ, (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
            forecastInactiveCharacterCoefficient poly N pRat χ.val r.val *
            siteFamilyEval (e χ r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a)) *
              star (χ.val outPoint))‖ ≤
          (∏ a, (scale a : ℝ)) * law.fiberMean (forecastInactiveFixedOutput B U b S selected c x)
            (fun a _ => z a) (fun _ => 1) * (Cdecay / T) +
            (T : ℝ) ^ (Fintype.card Out + 1) * δ := by
  intro law Ch Pos scale W O
  obtain ⟨e, he, hmass, herr⟩ := exists_forecastInactive_retained_character_sites B U b S hR hσ
    selected hselected poly N pRat T hT hD hP hp hv hPp hTv hδ hE hδE
    hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
  refine ⟨e, he, hmass, ?_⟩
  intro x z outPoint
  apply rationalInactiveForecast_retained_approximation law (fun _ => pRat)
    (forecastInactiveFixedOutput B U b S selected c x)
    (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
    N (show 0 ≤ ∏ a, (scale a : ℝ) from
      Finset.prod_nonneg (fun a _ => Nat.cast_nonneg (scale a))) hCdecay hPdecay hdecay
    T hT (fun a _ => z a) outPoint _
  simpa only [Complex.ofReal_prod, Complex.ofReal_natCast] using herr x z outPoint

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {V Out : Type*} [Fintype V] [DecidableEq V] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (poly : Out → MvPolynomial (V ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)

variable (N : ℕ)

variable [siteInst2 : NeZero N]

variable (pRat : FiniteProbabilityWeights (V → ZMod N))

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)

variable (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)

variable (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

variable {Cdecay Pdecay : ℝ}

variable (hCdecay : 0 ≤ Cdecay)

variable (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)

variable (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay))

include selected hselected siteInst1 poly N siteInst2 pRat T hT hD hP hp hv hPp hTv hδ hE hδE hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots hCdecay hPdecay hdecay

theorem exists_forecast_actual_smooth_rational_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
    (Pg : LayerSamplerAxis I n → Prop) [DecidablePred Pg]
    (site : Empty ↪ Zsp) (root : Zsp → ℤ) (dirs : Matrix Empty Zsp ℤ)
    (hpivot : (selectedSpatialPivot root dirs site).det ≠ 0)
    {Wsp Lsp : ℝ} (hWsp : 0 ≤ Wsp) (hLsp : 0 < Lsp)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬Pg a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬Pg a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {amin δslice : ℝ} (hamin : 0 < amin) (hδslice : 0 < δslice)
    (hprincipal : ∀ a : {a : LayerSamplerAxis I n // ¬Pg a},
      amin ≤ unitProfilePrincipalSize (B := B) a.val)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (ractive : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) Pg → ℝ)
    (hractive : ∀ e, |ractive e| ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wsp)
    (hminor : κ ≤ |(Matrix.of (fun i j => (dirs i (site j) : ℝ) / Lsp)).det|) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let SmoothCoord := (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬Pg a}, Unit) → ℝ))
    let density := allocatedFixedPathForecastDensity (X := X)
      B Pg R σ site root dirs hpivot hWsp hLsp hBactive lower width ractive
    let Cs := (Real.toNNReal (anisotropicSpatialDensityCap site κ) + 1) ^ Fintype.card X
    let Ks := Fintype.card X * Real.toNNReal (anisotropicSpatialDensityLip site κ) *
      (Real.toNNReal (anisotropicSpatialDensityCap site κ) + 1) ^ Fintype.card X
    let Acap := allocatedFixedPathLiftRowCap Pg hamin hδslice
    let Cl := ∏ j, Acap j
    let Kl := (∏ j, (Acap j + 1)) * ∑ j, Acap j * (2 * Acap j)
    let H : ℝ := Cs * Cl + 1
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (Cl * Ks + Cs * Kl + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected c x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  intro law Ch Pos scale W O SmoothCoord density Cs Ks Acap Cl Kl H Ig weight
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
    dsimp only [Pos]
    infer_instance
  obtain ⟨e, he, hmass, herr⟩ := exists_forecast_rational_site_approximation B U b S hR hσ
    selected hselected poly N pRat T hT hD hP hp hv hPp hTv hδ hE hδE
    hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
    hCdecay hPdecay hdecay
  refine ⟨e, he, ?_⟩
  intro Term coeff factor
  have hext (outPoint : Out → ZMod N) := forecastRetained_actual_smooth_expansion (X := X)
    B Pg R σ site root dirs hpivot hWsp hLsp (fun j => (hR j).ne') hBactive lower width
    hamin hδslice hprincipal hwidth hlower ractive hractive hκ hroot hminor e he weight
    (fun χ : Ch => star (χ.val outPoint)) (fun χ => by simp only [norm_star, AddChar.norm_apply]; exact le_rfl)
    hmass
  refine ⟨(hext 0).1, (fun b t z => (hext b).2.1 t z),
    (fun b t z => (hext b).2.2.1 t z), ?_⟩
  intro x z outPoint y
  have hcap := forecastInactive_fixed_grid_mass_exp_bound B U b S hR hσ selected hselected
    hD hPcap hpcap hPcapp hR1 hsmall c hc L hL hprimitiveCap hB hRinv hslots x z
  have herror := (herr x z outPoint).trans
    (add_le_add (mul_le_mul_of_nonneg_right hcap
      (div_nonneg hCdecay (Nat.cast_nonneg T))) (le_refl _))
  have hfinal := forecastRetained_actual_smooth_error (X := X)
    B Pg R σ site root dirs hpivot hWsp hLsp (fun j => (hR j).ne') hBactive lower width
    hamin hδslice hprincipal hwidth hlower ractive hractive hκ hroot hminor y herror
  rw [(hext outPoint).2.2.2 z (y, fun a => (z a : ℝ) / scale a)] at hfinal
  exact hfinal

end RationalSite

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {V Out : Type*} [Fintype V] [DecidableEq V] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (poly : Out → MvPolynomial (V ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)

variable (N : ℕ)

variable [siteInst2 : NeZero N]

variable (pRat : FiniteProbabilityWeights (V → ZMod N))

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)

variable (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)

variable (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

variable {Cdecay Pdecay : ℝ}

variable (hCdecay : 0 ≤ Cdecay)

variable (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)

variable (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay))

include selected hselected siteInst1 poly N siteInst2 pRat T hT hD hP hp hv hPp hTv hδ hE hδE hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots hCdecay hPdecay hdecay

theorem exists_forecast_continuous_rational_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {SmoothCoord : Type*} [PseudoMetricSpace SmoothCoord]
    (density : SmoothCoord → ℝ) (H : ℝ) (hH : 1 ≤ H)
    (hdensity : ∀ y, ‖density y‖ ≤ H)
    (densityLip : ℝ≥0) (hdensityLip : LipschitzWith densityLip density) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (densityLip + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected c x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  intro law Ch Pos scale W O Ig weight
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
    dsimp only [Pos]
    infer_instance
  obtain ⟨e, he, hmass, herr⟩ := exists_forecast_rational_site_approximation B U b S hR hσ
    selected hselected poly N pRat T hT hD hP hp hv hPp hTv hδ hE hδE
    hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
    hCdecay hPdecay hdecay
  refine ⟨e, he, ?_⟩
  intro Term coeff factor
  have hext (outPoint : Out → ZMod N) := forecastRetained_continuous_expansion
    density H hH hdensity densityLip hdensityLip e he weight
    (fun χ : Ch => star (χ.val outPoint)) (fun χ => by simp only [norm_star, AddChar.norm_apply]; exact le_rfl)
    hmass
  refine ⟨(hext 0).1, (fun b t z => (hext b).2.1 t z),
    (fun b t z => (hext b).2.2.1 t z), ?_⟩
  intro x z outPoint y
  have hcap := forecastInactive_fixed_grid_mass_exp_bound B U b S hR hσ selected hselected
    hD hPcap hpcap hPcapp hR1 hsmall c hc L hL hprimitiveCap hB hRinv hslots x z
  have herror := (herr x z outPoint).trans
    (add_le_add (mul_le_mul_of_nonneg_right hcap
      (div_nonneg hCdecay (Nat.cast_nonneg T))) (le_refl _))
  have hfinal := forecastRetained_continuous_error density H hH hdensity y herror
  rw [(hext outPoint).2.2.2 z (y, fun a => (z a : ℝ) / scale a)] at hfinal
  exact hfinal

end RationalSite

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (inactive : LayerSamplerAxis I n → Prop)
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  inactive noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables inactive G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables inactive G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout inactive)
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial inactive base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance modularSourceModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)

variable (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)

variable (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hPr hDmod hbad

theorem exists_allocated_modular_forecast_continuous_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {SmoothCoord : Type*} [PseudoMetricSpace SmoothCoord]
    (density : SmoothCoord → ℝ) (H : ℝ) (hH : 1 ≤ H)
    (hdensity : ∀ y, ‖density y‖ ≤ H)
    (densityLip : ℝ≥0) (hdensityLip : LipschitzWith densityLip density) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (densityLip + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected c x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  have hCdecay : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay :=
    allocatedCongruenceForecastRankConstant_dimension inactive hm Dmod hDmod
  have hdecay (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ) :=
    allocatedForecastPolynomial_crt_decay_of_bad_product inactive noise rdeck projection spatial kernel block
      hm Pr Aexp epres hPr Cmod (Nat.cast_nonneg _) Rbad hbad base origin
      (fun k => (y k.1 k.2 : ℤ)) χ
  exact exists_forecast_continuous_rational_source B U b S hR hσ
    selected hselected poly N pRat T hT hD hP hp hv hPp hTv hδ hE hδE
    hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
    hCdecay hPdecay hdecay hPcap hpcap hPcapp hprimitiveCap
    density H hH hdensity densityLip hdensityLip

end RationalSite

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  (allocatedShortAxis (I := I) U b S.value) noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance originalSampleSourceModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)

variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
  (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))

local notation "pathCoefficients" => allocatedOriginalSampleInactiveCoefficients B selected sample

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall sample hs hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hPr hDmod hbad

theorem exists_allocated_original_sample_modular_forecast_continuous_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {SmoothCoord : Type*} [PseudoMetricSpace SmoothCoord]
    (density : SmoothCoord → ℝ) (H : ℝ) (hH : 1 ≤ H)
    (hdensity : ∀ y, ‖density y‖ ≤ H)
    (densityLip : ℝ≥0) (hdensityLip : LipschitzWith densityLip density) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (densityLip + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected pathCoefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  have hc := allocatedOriginalSampleInactiveCoefficients_supported B selected U b hR hσ S sample hs
  have hgrid (a : A) := allocatedShortAxis_grid B U b S
    ⟨(selected a).1, Sum.inr (selected a).2⟩ (hsmall a)
  exact exists_allocated_modular_forecast_continuous_source
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (inactive := (allocatedShortAxis (I := I) U b S.value)) (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres)
    (hPr := hPr) (Dmod := Dmod) (hDmod := hDmod)
    (noise := noise) (rdeck := rdeck) (projection := projection)
    (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    (selected := selected) (hselected := hselected) (T := T) (hT := hT)
    (hD := hD) (hP := hP) (hp := hp) (hv := hv) (hPp := hPp) (hTv := hTv)
    (hδ := hδ) (hE := hE) (hδE := hδE) (hsize := hsize)
    (hR1 := hR1) (hsmall := hsmall) (hgrid := hgrid) (c := pathCoefficients) (hc := hc)
    (hσ1 := hσ1) (L := L) (hL := hL) (hprimitive := hprimitive) (hB := hB)
    (hPscale := hPscale) (hRinv := hRinv) (hslots := hslots)
    (hPcap := hPcap) (hpcap := hpcap) (hPcapp := hPcapp) (hprimitiveCap := hprimitiveCap)
    (density := density) (H := H) (hH := hH) (hdensity := hdensity)
    (densityLip := densityLip) (hdensityLip := hdensityLip)

end RationalSite

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  (allocatedShortAxis (I := I) U b S.value) noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance nativeForecastSourceModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)

variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
  (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))

local notation "pathCoefficients" => allocatedOriginalSampleInactiveCoefficients B selected sample

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall sample hs hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hPr hDmod hbad

theorem exists_allocated_density_native_forecast_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (density : ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U b S.value a}, Unit) → ℝ) → ℝ)
    (cap lip : ℝ≥0) (hbound : ∀ y, |density y| ≤ (cap : ℝ))
    (hLips : LipschitzWith lip density)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (physicalN : X → ℕ) (τ : ℝ) (hτ : 0 < τ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (radius : ℝ≥0) (hr : 0 < radius) (hr3 : (3 : ℝ) ≤ radius)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ radius)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hbudget : ∀ j, inverse j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (radius : ℝ) * R j)) ≤ 1 / 4)
    (hexhaustive : ∀ a, allocatedShortAxis (I := I) U b S.value a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    let H : ℝ := (cap : ℝ) + 1
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) * Lspatial
    let Lcoord := K * ∑ j, forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * radius)) * Lcoord
    ∀ {Pnative : ℝ}, 0 ≤ Pnative → v + Fintype.card A * O ≤ Pnative →
      (Lfactor : ℝ) ≤ Real.exp Pnative → (Lcoord : ℝ) ≤ Real.exp Pnative →
      (Lcut : ℝ) ≤ Real.exp Pnative →
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      ∃ twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
        ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩,
        (∀ t, (twists t).modulus = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2 ∧
          (twists t).cover = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2) ∧
        (∑ t : Term, ‖(2 : ℂ) * coeff t‖) ≤
          2 * H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
        ∀ (x : G → IntegerScalarCubeBox Empty S.value)
          (physicalPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hphysical : ∀ j v, coefficients (physicalPoly j) v ∈ U j) (u : X → ℤ),
          ‖forecastDensityPhysicalTarget B U b S density selected sample x (fun _ => pRat)
            (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
            N (∏ a, (scale a : ℝ)) base physicalN τ o hb bW physicalPoly hphysical u -
              ∑ t : Term, ((2 : ℂ) * coeff t) * (twists t).eval physicalN physicalPoly u‖ ≤
            H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  intro law Ch Pos scale W O Ig weight H Lspatial Lfactor Lcoord Lcut
    Pnative hPnative hperiod hfactor hcoord hcut
  have hH : 1 ≤ H := by dsimp only [H]; linarith [cap.property]
  have hdensity : ∀ y, ‖density y‖ ≤ H := fun y =>
    (show ‖density y‖ ≤ (cap : ℝ) by simpa only [Real.norm_eq_abs] using hbound y).trans (by dsimp only [H]; linarith)
  obtain ⟨e, he, hmass, _, _, herror⟩ :=
    exists_allocated_original_sample_modular_forecast_continuous_source
      (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
      (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
      (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
      (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
      (selected := selected) (hselected := hselected) (T := T) (hT := hT)
      (hD := hD) (hP := hP) (hp := hp) (hv := hv) (hPp := hPp) (hTv := hTv)
      (hδ := hδ) (hE := hE) (hδE := hδE) (hsize := hsize) (hR1 := hR1) (hsmall := hsmall)
      (sample := sample) (hs := hs) (hσ1 := hσ1) (L := L) (hL := hL)
      (hprimitive := hprimitive) (hB := hB) (hPscale := hPscale) (hRinv := hRinv) (hslots := hslots)
      hPcap hpcap hPcapp hprimitiveCap density H hH hdensity lip hLips
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
    dsimp only [Pos]
    infer_instance
  let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
  let _ : Fintype Term := by dsimp only [Term]; infer_instance
  let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
  have hperiodTerm (t : Term) :
      ((orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2 : ℕ) : ℝ) ≤ Real.exp Pnative := by
    have horder : (orderOf t.1.val : ℝ) ≤ Real.exp v :=
      (Nat.cast_le.mpr (Finset.mem_filter.mp t.1.property).2).trans hTv
    have hsite := commonSitePeriod_le_pow (e t.1 t.2.1) (he t.1 t.2.1)
      (fun _ => le_rfl) t.2.2
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp v * (Real.exp O) ^ Fintype.card A :=
        mul_le_mul horder hsite (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (v + Fintype.card A * O) := by conv_rhs => rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr hperiod
  obtain ⟨twists, hmod, htransfer⟩ := exists_forecastDensityBufferedNativeExpansion
    B U b hR S density cap lip hbound hLips selected hR1
    (fun t : Term => t.1.val) (fun t : Term => e t.1 t.2.1)
    (fun t a => he t.1 t.2.1 a) (fun t : Term => t.2.2) ∅ base physicalN τ hτ
    o bW hb forward hforward K hK radius hr inverse hinverse hchart hbudget
    hPnative hperiodTerm hfactor hcoord hcut
  refine ⟨e, he, twists, hmod, ?_, ?_⟩
  · simpa only [mul_assoc] using forecastPhysicalBufferedCoefficientMass coeff hmass
  · intro x physicalPoly hphysical
    let target := forecastDensityPhysicalTarget B U b S density selected sample x (fun _ => pRat)
      (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
      N (∏ a, (scale a : ℝ)) base physicalN τ o hb bW physicalPoly hphysical
    have hε : 0 ≤ H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
      have hdec : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    apply (htransfer physicalPoly hphysical coeff target
      (H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)))
      (H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ))
      hmass hε ?_ ?_).2
    · intro u hu
      exact forecastDensityPhysicalTarget_cutoff_of_active_support
        B U b S density selected sample x (fun _ => pRat)
        (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
        N (∏ a, (scale a : ℝ)) base physicalN τ o hb bW
        hR hσ hs hσ1 hexhaustive hactive radius hr hr3 hradius
        inverse hinverse hchart hbudget physicalPoly hphysical u hu
    · intro u w deck hdeck hquarter
      exact forecastDensityPhysicalApproximation B U b S density selected sample x
        (fun _ => pRat)
        (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
        N (∏ a, (scale a : ℝ)) base physicalN τ o hb bW
        (fun t : Term => t.1.val) (fun t : Term => e t.1 t.2.1)
        (fun t : Term => t.2.2) ∅ coeff cap (herror x)
        physicalPoly hphysical u w deck hdeck hquarter

end RationalSite
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  (allocatedShortAxis (I := I) U b S.value) noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance fixedSpatialNativeForecastSourceModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)

variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
  (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))

local notation "pathCoefficients" => allocatedOriginalSampleInactiveCoefficients B selected sample

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall sample hs hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hPr hDmod hbad

variable {Tsp : Type*} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ : ℝ) (hτ : 0 < τ)
variable (hdet0 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) false).det ≠ 0)
variable (hdet1 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) true).det ≠ 0)
variable (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
variable {δslice : ℝ} (hδslice : 0 < δslice)
variable (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
variable (hcontained : ∀ a p, |lower a p| + |width a p| ≤ 1)
include hτ hwidth hlower hcontained hdet0 hdet1

theorem exists_fixedSpatialKernel_native_forecast_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (radius : ℝ≥0) (hr : 0 < radius) (hr3 : (3 : ℝ) ≤ radius)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ radius)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hbudget : ∀ j, inverse j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (radius : ℝ) * R j)) ≤ 1 / 4)
    (hexhaustive : ∀ a, allocatedShortAxis (I := I) U b S.value a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a) :
    let density := fixedSpatialKernelOriginalForecastDensity B U b S
      spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) hdet0 hdet1 hBactive lower width sample
    let cap := fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) true hdet1) hδslice
    let lip := fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) false hdet0)
      (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) true hdet1) hδslice
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    let H : ℝ := (cap : ℝ) + 1
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) * Lspatial
    let Lcoord := K * ∑ j, forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * radius)) * Lcoord
    ∀ {Pnative : ℝ}, 0 ≤ Pnative → v + Fintype.card A * O ≤ Pnative →
      (Lfactor : ℝ) ≤ Real.exp Pnative → (Lcoord : ℝ) ≤ Real.exp Pnative →
      (Lcut : ℝ) ≤ Real.exp Pnative →
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      ∃ twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
        ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩,
        (∀ t, (twists t).modulus = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2 ∧
          (twists t).cover = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2) ∧
        (∑ t : Term, ‖(2 : ℂ) * coeff t‖) ≤
          2 * H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
        ∀ (x : G → IntegerScalarCubeBox Empty S.value)
          (physicalPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hphysical : ∀ j v, coefficients (physicalPoly j) v ∈ U j) (u : X → ℤ),
          ‖forecastDensityPhysicalTarget B U b S density selected sample x (fun _ => pRat)
            (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
            N (∏ a, (scale a : ℝ)) base physicalN τ o hb bW physicalPoly hphysical u -
              ∑ t : Term, ((2 : ℂ) * coeff t) * (twists t).eval physicalN physicalPoly u‖ ≤
            H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  intro density cap lip law Ch Pos instPos scale W O Ig weight H Lspatial Lfactor Lcoord Lcut
    Pnative hPnative hperiod hfactor hcoord hcut
  have hG := fixedSpatialKernelOriginalForecastDensity_bounds B U b hR hσ S
    spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) hdet0 hdet1 hBactive lower width
    hδslice hwidth hlower sample hs
  have hGbound (y) : |density y| ≤ (cap : ℝ) := by
    rw [abs_of_nonneg (hG.1 y).1]
    exact (hG.1 y).2
  have hactive (y) (hy : density y ≠ 0) (a) : |y.2 a| ≤ (3 : ℝ) := by
    have hn : ‖y.2‖ ≤ (2 : ℝ) := by
      by_contra hnorm
      have hzero := allocatedFixedPathLiftDensity_zero_off_ball B
        (allocatedShortAxis (I := I) U b S.value) R σ (fun j => (hR j).ne')
        hBactive lower width hcontained (unitProfilePrincipalLowerBound_pos B)
        hδslice (fun a => unitProfilePrincipalLowerBound_le B a.val) hwidth hlower
        (allocatedSampleRestrictedProfileNoise B U b S
          (allocatedShortAxis (I := I) U b S.value) sample)
        (allocatedSampleRestrictedProfileNoise_short_abs_le B U b hR hσ S sample hs)
        y.2 (lt_of_not_ge hnorm)
      apply hy
      simp only [density, fixedSpatialKernelOriginalForecastDensity, binaryDensity, hzero, mul_zero]
    have ha : |y.2 a| ≤ ‖y.2‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.2 a
    linarith
  exact exists_allocated_density_native_forecast_source
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
    (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
    (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    (selected := selected) (hselected := hselected) (T := T) (hT := hT)
    (hD := hD) (hP := hP) (hp := hp) (hv := hv) (hPp := hPp) (hTv := hTv)
    (hδ := hδ) (hE := hE) (hδE := hδE) (hsize := hsize) (hR1 := hR1) (hsmall := hsmall)
    (sample := sample) (hs := hs) (hσ1 := hσ1) (L := L) (hL := hL)
    (hprimitive := hprimitive) (hB := hB) (hPscale := hPscale) (hRinv := hRinv) (hslots := hslots)
    hPcap hpcap hPcapp hprimitiveCap density cap lip hGbound hG.2 hactive physicalN τ hτ
    o bW hb forward hforward K hK radius hr hr3 hradius inverse hinverse hchart hbudget hexhaustive
    hPnative hperiod hfactor hcoord hcut

end RationalSite
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedFixedPathSlicedPhysicalDensityComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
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
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance fixedPathDensityCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

include hR hσ in
theorem allocatedFixedPath_rational_density_comparison
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) z true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    {Cidx : Type*} (selected : Cidx → Σ j : Fin m, Fin (n j))
    (hshort : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ) (physicalNoise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    (hqN : q ∣ N) {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (Cidx → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ grid residue, LipschitzWith Kφ (test grid residue))
    (hbound : ∀ grid residue y, ‖test grid residue y‖ ≤ 1) :
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let poly := allocatedForecastPolynomial short base physicalNoise deck projection
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) z h0 h1 hB lower width sample
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        test (forecastInactiveShortGrid B U basis S selected c (principalAxisRestrict short v))
          (allocatedJointResidueOutput B U basis S base physicalNoise deck projection q
            (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
              (fun _ _ => 0) (fun _ _ => 1) sample
              (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)))) -
      (∑' grid, 𝔼 residue : Out → ZMod N,
        ((rationalInactiveForecast law
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume grid residue / gridVolume : ℝ) : ℂ) *
          ∫ y, test grid (fun j => ZMod.castHom hqN (ZMod q) (residue j)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  classical
  intro c poly lower width K kernel law density
  have hSpos : (0 : ℝ) < S.value := by exact_mod_cast S.positive
  have hSreal : (2 : ℝ) ≤ S.value := by exact_mod_cast hS
  have hw : (1 / 2 : ℝ) ≤ ((S.value : ℝ) - 1) / S.value := by
    apply (le_div_iff₀ hSpos).mpr
    linarith
  have hid (grid : Cidx → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ)
      (residue : Out → ZMod q) :
      (∫ y, test grid residue y ∂realDensityMeasure volume density) =
        ∫ k, ∫ v, test grid residue (fixedSpatialKernelMap budget (S.value : ℝ) z k,
          allocatedOriginalSampleLiftMap B U basis S lower width sample v)
          ∂unitBoxMeasure Input ∂unitBoxMeasure G :=
    fixedSpatialKernelOriginalForecastDensity_iterated_test_integral B U basis hR hσ S
      e budget (S.value : ℝ) z h0 h1 hB lower width (δ := 1 / 2) (by norm_num)
      (fun _ _ => hw) (fun _ _ => le_rfl) sample hs (test grid residue)
      (hφ grid residue).continuous.measurable (hbound grid residue)
  simp_rw [hid]
  exact allocatedFixedPath_rational_forecast_comparison B U basis hR hσ S primes exponent
    z hz sample hs ht hσbound b hη A hA htail hS q hsize hsmall selected hshort xref
    base physicalNoise deck projection hp hinj hcoprime origin hqN hV test hφ hbound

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
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance fixedPathPhysicalDensityCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

noncomputable def allocatedFixedPathKernelFrame (τ ξ : ℝ) (box : X → ℕ)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    Option G × X → ℝ :=
  (fun k => (integerFrame k : ℝ) /
    narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box k) ∘
      canonicalZeroSpatialKernelEmbedding G FullInput X

include hR hσ in
theorem allocatedFixedPath_physical_rational_density_comparison
    (τ ξ : ℝ) (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box) 1)
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    {Cidx : Type*} (selected : Cidx → Σ j : Fin m, Fin (n j))
    (hshort : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis short j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    (hqN : q ∣ N) {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (test : (Cidx → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) →
      (Out → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ grid residue, LipschitzWith Kφ (test grid residue))
    (hbound : ∀ grid residue y, ‖test grid residue y‖ ≤ 1) :
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let poly := allocatedForecastPolynomial short base integerFrame deck projection
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) h0 h1 hB lower width sample
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        test (forecastInactiveShortGrid B U basis S selected c (principalAxisRestrict short v))
          (allocatedJointResidueOutput B U basis S base integerFrame deck projection q
            (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
          ((fun o : Σ _ : X, Unit ⊕ Empty =>
              (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v)
                integerFrame o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8)),
            allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
              (fun _ _ => 0) (fun _ _ => 1) sample
              (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)))) -
      (∑' grid, 𝔼 residue : Out → ZMod N,
        ((rationalInactiveForecast law
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume grid residue / gridVolume : ℝ) : ℂ) *
          ∫ y, test grid (fun j => ZMod.castHom hqN (ZMod q) (residue j)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) + (Kφ : ℝ) * ξ := by
  classical
  intro c poly lower width K kernel law density
  let zK := allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame
  have hnorm := rectangularWeightIndices_normalized_norm_le _
    (narrowTrimmedSpatialWidths_pos
      (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)) hτ hξ box hbox) hframe
  have hzK : ∀ g x, |zK (some g, x)| ≤ 1 := by
    intro g x
    change |(integerFrame (some (Sum.inl g), x) : ℝ) /
      narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box (some (Sum.inl g), x)| ≤ 1
    exact (Real.norm_eq_abs _).symm ▸
      (norm_le_pi_norm _ (some (Sum.inl g), x)).trans hnorm
  have hmain := allocatedFixedPath_rational_density_comparison B U basis hR hσ S primes exponent
    zK hzK e h0 h1 hB sample hs ht hσbound b hη A hA htail hS q hsize hsmall
    selected hshort xref base integerFrame deck projection hp hinj hcoprime origin hqN hV
    test hφ hbound
  let F := fun (x : G → IntegerScalarCubeBox Empty S.value) (v : Original) =>
    test (forecastInactiveShortGrid B U basis S selected c (principalAxisRestrict short v))
      (allocatedJointResidueOutput B U basis S base integerFrame deck projection q
        (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
      ((fun o : Σ _ : X, Unit ⊕ Empty =>
              (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v)
                integerFrame o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8)),
        allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
          (fun _ _ => 0) (fun _ _ => 1) sample
          (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value))
  let H := fun (x : G → IntegerScalarCubeBox Empty S.value) (v : Original) =>
    test (forecastInactiveShortGrid B U basis S selected c (principalAxisRestrict short v))
      (allocatedJointResidueOutput B U basis S base integerFrame deck projection q
        (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
      (fixedSpatialKernelMap budget (S.value : ℝ) zK (fun g => (x g none : ℝ) / S.value),
        allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
          (fun _ _ => 0) (fun _ _ => 1) sample
          (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value))
  have hpoint (x : G → IntegerScalarCubeBox Empty S.value) (v : Original) :
      ‖F x v - H x v‖ ≤ (Kφ : ℝ) * ξ := by
    dsimp only [F, H]
    rw [← dist_eq_norm]
    apply le_trans ((hφ _ _).dist_le_mul _ _)
    rw [dist_prod_same_right]
    exact mul_le_mul_of_nonneg_left
      (allocatedFixedSpatialKernelMap_supported_narrow_physical_dist
        B U basis S x v hτ hξ box hbox integerFrame hframe) Kφ.coe_nonneg
  have hinner (x : G → IntegerScalarCubeBox Empty S.value) :
      ‖law.complexMean (F x) - law.complexMean (H x)‖ ≤ (Kφ : ℝ) * ξ :=
    (law.norm_complexMean_sub_le (F x) (H x) (fun _ => (Kφ : ℝ) * ξ)
      (fun v _ => hpoint x v)).trans_eq (law.mean_const _)
  have hchange := (kernel.norm_complexMean_sub_le
    (fun x => law.complexMean (F x)) (fun x => law.complexMean (H x))
    (fun _ => (Kφ : ℝ) * ξ) (fun x _ => hinner x)).trans_eq (kernel.mean_const _)
  change ‖kernel.complexMean (fun x => law.complexMean (F x)) - _‖ ≤ _
  have he := (norm_sub_le_norm_sub_add_norm_sub
    (kernel.complexMean (fun x => law.complexMean (F x)))
    (kernel.complexMean (fun x => law.complexMean (H x))) _).trans (add_le_add hchange hmain)
  simpa only [add_comm ((Kφ : ℝ) * ξ)] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype T] [Fintype G] [DecidableEq G] [Fintype X]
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

variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

include hR hσ in
theorem allocatedFixedPath_sliced_physical_density_residue_comparison
    (τ ξ : ℝ) (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B degree) budget τ ξ box) 1)
    (HG : G → ℕ) (hHG : ∀ g, 2 ≤ HG g) (cG : G → ℤ)
    (stepG : ℕ) (hstepG : 0 < stepG)
    (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (q : ℕ) [NeZero q]
    (hsizeG : ∀ g, q ≤ HG g)
    (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1) (hsize : ∀ j, q ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (hδone : δ ≤ 1) (b : ∀ a : Active, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)
    (φ : (G → ZMod q) → (Input → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ rG r, LipschitzWith Kφ (φ rG r)) (hφone : ∀ rG r y, ‖φ rG r y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (HG g) (by have := hHG g; omega))
    let active := FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (H j)
      (by have := hH j; omega))
    let embed := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) g =>
      containedProgressionCubeMap Empty S.value (HG g) stepG (cG g) S.positive (hcontainedG g) (x g)
    let activeEmbed := allocatedActiveContainedProgression B U basis S step H c hsubset
    let joined := fun v => principalAxisJoin short u (activeEmbed v)
    let density := fixedSpatialKernelSliceOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) (fun g => (cG g : ℝ) / S.value)
      (fun g => (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) / S.value) h0 h1
      (fun g => ne_of_gt (fixedSpatialKernelProgression_width_pos S.positive
        (show (0 : ℤ) < stepG by exact_mod_cast hstepG) (hHG g))) hB lower width sample
    ‖kernel.complexMean (fun x => active.complexMean (fun v =>
        φ (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
          (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
          ((fun o : Σ _ : X, Unit ⊕ Empty =>
              (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0)
                (embed x) (joined v)) integerFrame o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8)),
            (fun o : Output => allocatedFullMixedSiteValue (R := R) U basis
              (allocatedOriginalSamplePhysicalMixedValue B U basis S sample (embed x) (joined v))
                o.1.val)))) -
      (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          ∫ y, φ (fun g => (cG g : ZMod q) + (stepG : ZMod q) * rG g)
            (fun j => (c j : ZMod q) + (step j : ZMod q) * rA j) y
            ∂realDensityMeasure volume density))‖ ≤
      ((∑ j, (q : ℝ) / H j) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j, (q : ℝ) / H j + K * ε) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ) + Kφ) * ∑ g, (q : ℝ) / HG g + (Kφ : ℝ) * ξ := by
  classical
  intro lower width K kernel active embed activeEmbed joined density
  let zK := allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame
  have hnorm := rectangularWeightIndices_normalized_norm_le _
    (narrowTrimmedSpatialWidths_pos
      (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)) hτ hξ box hbox) hframe
  have hzK : ∀ g x, |zK (some g, x)| ≤ 1 := by
    intro g x
    change |(integerFrame (some (Sum.inl g), x) : ℝ) /
      narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B degree)
        budget τ ξ box (some (Sum.inl g), x)| ≤ 1
    exact (Real.norm_eq_abs _).symm ▸
      (norm_le_pi_norm _ (some (Sum.inl g), x)).trans hnorm
  have hmain := allocatedFixedPath_sliced_density_residue_comparison B U basis hR hσ S u
    zK hzK HG hHG cG stepG hstepG hcontainedG e h0 h1 hB sample hs ht hσbound
    step H c hstep hH hδ hsubset hdense q hsizeG hsmallG hsize hsmall hε hmesh
    hδone b hη A hA htail φ hφ hφone
  let F := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g))
      (v : ∀ j : Input, IntegerScalarCubeBox Empty (H j)) =>
    φ (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
      (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
      ((fun o : Σ _ : X, Unit ⊕ Empty =>
          (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0)
            (embed x) (joined v)) integerFrame o.1 : ℝ) / (τ * (box o.1 : ℝ) / 8)),
        (fun o : Output => allocatedFullMixedSiteValue (R := R) U basis
          (allocatedOriginalSamplePhysicalMixedValue B U basis S sample (embed x) (joined v)) o.1.val))
  let Fideal := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g))
      (v : ∀ j : Input, IntegerScalarCubeBox Empty (H j)) =>
    φ (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
      (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
      (fixedSpatialKernelMap budget (S.value : ℝ) zK
        (fun g => ((cG g : ℝ) + (stepG : ℝ) * (x g none : ℝ)) / S.value),
        allocatedOriginalSampleFullSliceMap B U basis S (embed x) u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => ((c j : ℝ) + (step j : ℝ) * (v j none : ℝ)) / S.value))
  have hpoint (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) (hx : kernel.weight x ≠ 0)
      (v : ∀ j : Input, IntegerScalarCubeBox Empty (H j)) (hv : active.weight v ≠ 0) :
      ‖F x v - Fideal x v‖ ≤ (Kφ : ℝ) * ξ := by
    have hid := allocatedOriginalSampleFullSliceMap_contained_physical B U basis S
      step H c (fun j => by have := hH j; omega) hsubset v hv sample (embed x) u
    dsimp only [F, Fideal]
    rw [hid, ← dist_eq_norm]
    apply le_trans ((hφ _ _).dist_le_mul _ _)
    rw [dist_prod_same_right]
    exact mul_le_mul_of_nonneg_left
      (allocatedContainedKernel_supported_narrow_physical_dist B U basis S
        HG (fun _ => stepG) cG (fun g => by have := hHG g; omega) hcontainedG x hx
        (joined v) hτ hξ box hbox integerFrame hframe) Kφ.coe_nonneg
  have hinner (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) (hx : kernel.weight x ≠ 0) :
      ‖active.complexMean (F x) - active.complexMean (Fideal x)‖ ≤ (Kφ : ℝ) * ξ :=
    (active.norm_complexMean_sub_le (F x) (Fideal x) (fun _ => (Kφ : ℝ) * ξ)
      (fun v hv => hpoint x hx v hv)).trans_eq (active.mean_const _)
  have hchange := (kernel.norm_complexMean_sub_le
    (fun x => active.complexMean (F x)) (fun x => active.complexMean (Fideal x))
    (fun _ => (Kφ : ℝ) * ξ) hinner).trans_eq (kernel.mean_const _)
  change ‖kernel.complexMean (fun x => active.complexMean (F x)) - _‖ ≤ _
  have he := (norm_sub_le_norm_sub_add_norm_sub
    (kernel.complexMean (fun x => active.complexMean (F x)))
    (kernel.complexMean (fun x => active.complexMean (Fideal x))) _).trans (add_le_add hchange hmain)
  simpa only [add_comm ((Kφ : ℝ) * ξ)] using he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRecoveredPreparedFreeze
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G V : Type*} [Fintype G]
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

theorem allocatedLayerSupported_polynomial_bound (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (x : LayerSamplerVariables G I n B → ℝ) (hx : ∀ v, |x v| ≤ layerSamplerBox B U b S v)
    (i : J j) :
    |mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x i| ≤
      C j * (((Fintype.card (I j) : ℝ) + 1) * R j) := by
  have hT : ∀ v, 0 < layerSamplerBox B U b S v :=
    fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v)
  have hs := (allocatedArraySupported_iff_rows Subtype.val (layerSamplerBox B U b S)
    (layerContinuousPrincipalSlots B j) (constantCoefficientSlot _ _) (R j) (σ j)
    (allocatedLayerIntegerPMFs B U b hR hσ S j) a).mp ha
  have hc (k : I j) : |MvPolynomial.eval x (monomialArrayPolynomial Subtype.val (a.1 k))| ≤ R j :=
    (continuousPolynomialDensity_box Subtype.val _ hT _ _
      (layerContinuousPrincipalSlots_not_constant B j k) (hR j) (hσ j) (hσ1 j)
      (hs.1 k) x hx).trans (by linarith [hR j])
  have hz (k : Fin (n j)) :
      |MvPolynomial.eval x (monomialArrayPolynomial Subtype.val
        (fun d => (a.2 k d : ℝ) / basisAxisScale (b j) k))| ≤ R j := by
    exact (allocatedIntegerPolynomial_box (layerIntegerPrincipalSlots B j k) (constantCoefficientSlot _ _)
      (j.val + 1) (basisAxisScale (b j) k) S.value (layerTailDegree m) (Nat.zero_lt_succ _)
      (basisAxisScale_pos (b j) k) S.positive (layerSamplerBox B U b S) hT
      (layerSamplerBox_le B U b S) Subtype.val (fun d => d.property.trans (layerDegree_le_tailDegree j))
      (R j) (σ j) (hR j) (hσ j) (S.gap j k) (S.width j)
      (layerIntegerPrincipalSlots_not_constant B j k) rfl (hσ1 j)
      (layerSamplerSides_integer_principal B U b R S.value j k) (a.2 k) (hs.2 k) x hx).trans
        (by linarith [hR j])
  have hnorm := mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j)
    (hC j) (hR j).le (hchart j) _ _ hc hz
  have hi := PiLp.norm_apply_le
    (mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x) i
  simpa only [Real.norm_eq_abs] using hi.trans hnorm

theorem allocatedAffineDensity_small_integer_remainder
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : V → ℕ) (j.val + 1) (p j))
    (center : ∀ j, U j)
    (frame : Option (LayerSamplerVariables G I n B) → V → ℝ)
    (hframe : allocatedAffineDensity B U b hb o hR hσ S p hm center frame ≠ 0) :
    ∃ β : ∀ j, J j → MvPolynomial (LayerSamplerVariables G I n B) ℤ,
      (∀ j i, (β j i).totalDegree ≤ j.val + 1) ∧
      ∀ (x : LayerSamplerVariables G I n B → ℝ), (∀ v, |x v| ≤ layerSamplerBox B U b S v) →
        ∀ j i,
          |eval (fun v => frame none v + ∑ k, frame (some k) v * x k) (p j) i - (center j).val i -
            MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β j i))| ≤
              C j * (((Fintype.card (I j) : ℝ) + 1) * R j) := by
  obtain ⟨a, ha, _⟩ := allocatedCoefficientDensity_recover B U b hb o hR hσ S
    hσ1 C hC hchart hsmall hframe
  obtain ⟨β, hβ⟩ := canonicalCoefficientSample_polynomial_remainder U b hb o a
    (centeredAffineCoefficientArray U p hm center frame) ha.1.1
  refine ⟨β, fun j i => (hβ j i).2, ?_⟩
  intro x hx j i
  rw [← coefficientRowPolynomial_centered_affine_eval U p hm hp center frame j i x,
    (hβ j i).1, map_add, add_sub_cancel_right, mixedLiftPolynomial_eval]
  exact allocatedLayerSupported_polynomial_bound B U b o hR hσ S hσ1 C hC hchart j (a j)
    (ha.1.2 j).2 x hx i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open Module Submodule VectorPolynomial
open scoped BigOperators TensorProduct

variable {X G : Type} [Fintype G] {s D E m : ℕ}
variable {A : PolynomialPatch X s (D + E)}
variable (L : RankPreparationFamily X (Fin D) m)
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (L j).space)ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (L j).space))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B (fun j => (L j).space) b R σ)

theorem allocated_prepared_freezing
    (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err)
    (hdeg : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L j).poly)
    (hmem : ∀ j α, coefficients (L j).poly α ∈ (L j).space)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (L j).space))
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (L j).space) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (center : ∀ j, (L j).space)
    (frame : Option (LayerSamplerVariables G I n B) → X → ℤ)
    (hframe : allocatedAffineDensity B (fun j => (L j).space) b hb o hR hσ S
      (fun j => (L j).poly) hmem center (fun k v => (frame k v : ℝ)) ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (Ω : Set (LayerSamplerVariables G I n B → ℝ))
    (hinteger : ∀ x ∈ Ω, ∃ z : LayerSamplerVariables G I n B → ℤ, x = fun i => (z i : ℝ))
    (hbox : ∀ x ∈ Ω, ∀ v, |x v| ≤ layerSamplerBox B (fun j => (L j).space) b S v)
    (herr : ∀ x ∈ Ω, ∀ i,
      |VectorPolynomial.eval (fun v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x k)
        err i| ≤ δ)
    (x₀ : LayerSamplerVariables G I n B → ℝ) (hx₀ : x₀ ∈ Ω) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots
      (fun v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x₀ k)).residual bref) ≠ 0)
    (hbudget : (D : ℝ) * (2 * ((∑ j, (Fintype.card (L j).Coord : ℝ) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j))) + δ)) < 1 / 12) :
    ∃ A' : PolynomialPatch (LayerSamplerVariables G I n B) s E,
      A'.kernel.lip = A.kernel.lip ∧
      (∀ i, A'.weight i = A.weight (i.natAdd D)) ∧
      ∀ x ∈ Ω, dist (A.value
          (fun v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x k)) (A'.value x) ≤
        A.kernel.lip * ((D : ℝ) * (2 * ((∑ j, (Fintype.card (L j).Coord : ℝ) *
          (C j * (((Fintype.card (I j) : ℝ) + 1) * R j))) + δ))) := by
  obtain ⟨β, hβ, hrem⟩ := allocatedAffineDensity_small_integer_remainder B (fun j => (L j).space)
    b o hR hσ S hσ1 C hC hchart hb hsmall (fun j => (L j).poly) hmem hdeg center
    (fun k v => (frame k v : ℝ)) hframe
  apply F.exists_freeze_prepared_affine L ip hip c err hprepare frame β hβ (fun j => (center j).val)
    (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * R j))
    (fun j => mul_nonneg (hC j) (mul_nonneg (by positivity) (hR j).le))
    hδ Ω hinteger (fun x hx => hrem x (hbox x hx)) herr x₀ hx₀ bref href hbudget

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable (inactive : LayerSamplerAxis I n → Prop) {L : ℕ} (spatial : Fin L ↪ G)
variable (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
variable (C : ℝ)
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

def AllocatedCenteredFramedRecoveredSampleAt
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (s : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) : Prop :=
  allocatedReadNoise f = (fun t => jointIntegerFrame (a,v) t.1 t.2) ∧
  canonicalCoefficientSample U b hb o s =
    affineSampleCoefficientTorus U (fun j => subtractConstant (c j).val (poly j))
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hm j))
      (fun k x => (jointIntegerFrame (a,v) k x : ℝ)) ∧
  (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (s j) ∧
    mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (s j)) ∧
  (∀ d, |coefficientSamplerAmbientPoint U b o s d| < 1/2) ∧
  (∀ (j : Fin m) (i : Fin (n j))
    (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
    allocatedReadProjection f ⟨j, Sum.inr i⟩ e = (s j).2 i e)

theorem allocatedCentered_recovered_sample_ae
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    (bases : Finset (X → ℤ)) (hbases : bases.Nonempty) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z)
    (hD : ∀ center, 0 < selectedJointDensityMass bases stride cells width
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center))
    (c : CoefficientTorus (K := LayerSamplerVariables G I n B) U → ∀ j, U j)
    (sample : CoefficientTorus (K := LayerSamplerVariables G I n B) U → (X → ℤ) →
      (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : CoefficientTorus (K := LayerSamplerVariables G I n B) U → (X → ℤ) →
      (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ center a, AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ poly hm
      inactive spatial kernel block C center (c center) a (sample center a) (read center a)) :
    let law := fun center => selectedJointFiniteLaw bases hbases stride cells width hwidth hmass
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm center) (hD center)
    ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law,
      columnResiduePattern stride z.2.2.val ∈ cells ∧
      0 < allocatedCenteredJointDensity B U b hb o hR hσ S poly hm z.1 z.2.1.val z.2.2.val ∧
      AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
        (c z.1) z.2.1.val z.2.2.val (sample z.1 z.2.1.val z.2.2.val)
        (allocatedJointFrameRead z.2.1.val (read z.1 z.2.1.val z.2.2.val)) := by
  intro law
  have hweight : ∀ x, Measurable (fun center => (law center).weight x) :=
    selectedJointFiniteLaw_weight_measurable bases hbases stride cells width hwidth hmass
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm)
      (allocatedCenteredJointDensity_measurable_center B U b hb o hR hσ S poly hm)
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) hD
  apply (centeredFiniteProbabilityMeasure_ae_positive_weight μ law hweight).mono
  intro z hz
  have hs := selectedJointFiniteLaw_support bases hbases stride cells width hwidth hmass
    (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm z.1)
    (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm z.1) (hD z.1) z.2 hz
  have hf := (hread z.1 z.2.1.val).jointFrame B U bW b hb o S hR hσ poly hm
    inactive spatial kernel block C z.2.2.val
  exact ⟨hs.1, hs.2, hf.1, hf.2.2.2 hs.2.ne'⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

omit [Fintype X] [∀ j, Fintype (E j)] in

theorem AllocatedCenteredFramedRecoveredSampleAt.freezing_lifts
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      c a v sample read) :
    ∃ β : ∀ j, J j → MvPolynomial (LayerSamplerVariables G I n B) ℤ,
      (∀ j i, (β j i).totalDegree ≤ j.val + 1) ∧
      (∀ x : LayerSamplerVariables G I n B → ℝ, ∀ j i,
        eval (fun z => (jointIntegerFrame (a,v) none z : ℝ) +
          ∑ k, (jointIntegerFrame (a,v) (some k) z : ℝ) * x k) (poly j) i - (c j).val i =
        mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
          (sample j).1 (sample j).2 x i +
            MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β j i))) ∧
      ∀ x : LayerSamplerVariables G I n B → ℝ,
        (∀ k, |x k| ≤ layerSamplerBox B U b S k) → ∀ j i,
        |eval (fun z => (jointIntegerFrame (a,v) none z : ℝ) +
          ∑ k, (jointIntegerFrame (a,v) (some k) z : ℝ) * x k) (poly j) i - (c j).val i -
          MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β j i))| ≤
            C j * (((Fintype.card (I j) : ℝ) + 1) * R j) := by
  let frame : Option (LayerSamplerVariables G I n B) → X → ℝ :=
    fun k z => (jointIntegerFrame (a,v) k z : ℝ)
  have hc : canonicalCoefficientSample U b hb o sample =
      QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (centeredAffineCoefficientArray U poly hm c frame) :=
    h.2.1.trans (affineSampleCoefficientTorus_subtractConstant U poly hm c frame)
  let β := coefficientIntegerFloorPolynomial U b o sample
    (centeredAffineCoefficientArray U poly hm c frame)
  have hβ := canonicalCoefficientSample_floor_polynomial_remainder U b hb o sample
    (centeredAffineCoefficientArray U poly hm c frame) hc
  have heval (x : LayerSamplerVariables G I n B → ℝ) (j : Fin m) (i : J j) :
      eval (fun z => frame none z + ∑ k, frame (some k) z * x k) (poly j) i - (c j).val i =
        mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
          (sample j).1 (sample j).2 x i +
            MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) (β j i)) := by
    rw [← coefficientRowPolynomial_centered_affine_eval U poly hm hp c frame j i x,
      (hβ j i).1, map_add, mixedLiftPolynomial_eval]
  refine ⟨β, fun j i => (hβ j i).2, heval, ?_⟩
  intro x hx j i
  change |eval (fun z => frame none z + ∑ k, frame (some k) z * x k) (poly j) i -
    (c j).val i - _| ≤ _
  rw [heval, add_sub_cancel_right]
  exact allocatedLayerSupported_polynomial_bound B U b o hR hσ S hσ1 C hC hchart j
    (sample j) (h.2.2.1 j).2 x hx i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped Classical

instance coefficientTorus_zeroLayer_subsingleton {K : Type*} {J : Fin 0 → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    Subsingleton (CoefficientTorus (K := K) U) where
  allEq x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro c d
    change QuotientAddGroup.mk' (coefficientIntegerLattice U) c =
      QuotientAddGroup.mk' (coefficientIntegerLattice U) d
    apply congrArg (QuotientAddGroup.mk' (coefficientIntegerLattice U))
    funext t
    exact Fin.elim0 t.1

variable {G X : Type*} {I E J : Fin 0 → Type*} {n : Fin 0 → ℕ}
variable (B : LayerSamplerAxis I n → Type*)

def allocatedZeroLayerFramedRead (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    AllocatedActualCoefficientIndex G X I E n B → ℤ
  | .inl t => jointIntegerFrame (a, v) t.1 t.2
  | .inr (.inl ⟨j, _, _⟩) => Fin.elim0 j
  | .inr (.inr ⟨⟨j, _⟩, _⟩) => Fin.elim0 j

@[simp] theorem allocatedZeroLayerFramedRead_noise (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedReadNoise (allocatedZeroLayerFramedRead (E := E) B a v) =
      fun t => jointIntegerFrame (a, v) t.1 t.2 := rfl

def allocatedZeroLayerSample :
    CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n :=
  fun j => Fin.elim0 j

variable [Fintype G]
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

def allocatedZeroLayerCenterLift : ∀ j, U j := fun j => Fin.elim0 j

omit [∀ j, Fintype (J j)] in
theorem allocatedZeroLayerCenterLift_spec
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => allocatedZeroLayerCenterLift U s.1))) := by
  exact Subsingleton.elim _ _

variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin 0 → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem allocatedZeroLayer_recovered_sample
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n) :
    AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      c a v sample (allocatedZeroLayerFramedRead (E := E) B a v) := by
  refine ⟨rfl, Subsingleton.elim _ _, ?_, ?_, ?_⟩
  · intro j
    exact Fin.elim0 j
  · intro d
    exact Fin.elim0 d.1.1
  · intro j
    exact Fin.elim0 j

theorem allocatedZeroLayer_recovered
    (a : X → ℤ) (v : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      (allocatedZeroLayerCenterLift U) a v (allocatedZeroLayerSample B)
      (allocatedZeroLayerFramedRead (E := E) B a v) :=
  allocatedZeroLayer_recovered_sample B U b hb o S hR hσ poly hm _ _ _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel
open scoped BigOperators TensorProduct Classical

variable {m s D E : ℕ} {X G : Type} [Fintype X] [Fintype G]
variable (L : RankPreparationFamily X (Fin D) m)
variable {I Deck : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (Deck j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B

omit [Fintype X] [∀ j, Fintype (Deck j)] in

theorem exists_freeze_allocated_recovered_sample
    {A : PolynomialPatch X s (D + E)} (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (c : ∀ j, U j) (a : X → ℤ) (v : Option Vars × X → ℤ)
    (sample : CoefficientSamplerArrays (K := Vars) I n)
    (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ)
    (hread : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      (fun j => (L j).poly) hm c a v sample read)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain)
    (parentDomain : Set (X → ℤ))
    (herr : ∀ x ∈ parentDomain, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    (hbudget : (D : ℝ) * (2 * ((∑ j, (Fintype.card (L j).Coord : ℝ) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j))) + δ)) < 1 / 12)
    (hscoreBudget : A.kernel.lip * ((D : ℝ) * (2 *
      ((∑ j, (Fintype.card (L j).Coord : ℝ) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * R j))) + δ))) ≤ gain / 16)
    {Ω : Type} [Fintype Ω] (t : Ω → Vars → ℤ)
    (hbox : ∀ u k, |(t u k : ℝ)| ≤ layerSamplerBox B U b S k)
    (hinside : ∀ u, integerAffineMap (fun x k => jointIntegerFrame (a,v) (some k) x)
      (jointIntegerFrame (a,v) none) (t u) ∈ parentDomain)
    (score : Ω → ℝ) (hscoreBound : ∀ u, |score u| ≤ 1)
    (hscore : gain / 2 ≤ 𝔼 u, score u * A.value
      (fun x => (integerAffineMap (fun x k => jointIntegerFrame (a,v) (some k) x)
        (jointIntegerFrame (a,v) none) (t u) x : ℝ))) :
    ∃ A' : PolynomialPatch Vars s E,
      A'.kernel.lip = A.kernel.lip ∧
      (∀ i, A'.weight i = A.weight (i.natAdd D)) ∧
      7 * gain / 16 ≤ 𝔼 u, score u * A'.value (fun k => (t u k : ℝ)) := by
  let frame := jointIntegerFrame (a,v)
  let point : Ω → X → ℝ := fun u x =>
    (frame none x : ℝ) + ∑ k, (frame (some k) x : ℝ) * (t u k : ℝ)
  have hscore' : gain / 2 ≤ 𝔼 u, score u * A.value (point u) := by
    simpa only [point, frame, integerAffineMap, Int.cast_add, Int.cast_sum, Int.cast_mul] using hscore
  obtain ⟨β, hβ, _, hsmall⟩ := hread.freezing_lifts B U b hb o S hR hσ
    (fun j => (L j).poly) hm hσ1 C hC hchart hp c a v sample read
  let ε : Fin m → ℝ := fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * R j)
  have hε : ∀ j, 0 ≤ ε j := by
    intro j
    exact mul_nonneg (hC j) (mul_nonneg (by positivity) (hR j).le)
  let domain : Set (Vars → ℝ) := Set.range (fun u k => (t u k : ℝ))
  obtain ⟨u₀, bref, href⟩ := A.exists_contributing_site_of_pos_score point score
    ((half_pos hgain).trans_le hscore')
  let : Nonempty Ω := ⟨u₀⟩
  obtain ⟨A', hLip, hweight, hclose⟩ := F.exists_freeze_prepared_affine L ip hip c₀ err
    hprepare frame β hβ (fun j => (c j).val) ε hε hδ domain
    (by rintro x ⟨u, rfl⟩; exact ⟨t u, rfl⟩)
    (by rintro x ⟨u, rfl⟩; exact hsmall _ (hbox u))
    (by
      rintro x ⟨u, rfl⟩ i
      simpa only [frame, integerAffineMap, Int.cast_add, Int.cast_sum, Int.cast_mul] using
        herr _ (hinside u) i)
    (fun k => (t u₀ k : ℝ)) ⟨u₀, rfl⟩ bref href hbudget
  refine ⟨A', hLip, hweight, ?_⟩
  have hcompare : (𝔼 u, score u * A.value (point u)) ≤
      (𝔼 u, score u * A'.value (fun k => (t u k : ℝ))) + gain / 16 := by
    calc
      _ ≤ 𝔼 u, (score u * A'.value (fun k => (t u k : ℝ)) + gain / 16) := by
        apply Finset.expect_le_expect
        intro u _
        exact unit_weight_score_error (hscoreBound u)
          ((hclose _ ⟨u, rfl⟩).trans hscoreBudget)
      _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  linarith

end Erdos3.PolynomialPatch.LowestLayerModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedRecoveredForecastDecay
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]
variable (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) (A : ℕ → ℕ)

theorem allocatedActualPrimeBad_read_depth {Ω : Type*}
    (read : Ω → AllocatedActualCoefficientIndex G X I E n B → ℤ) (p : ℕ) (z : Ω) :
    largestTestedBadDepth A
      (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (read z)) p z =
    allocatedCongruenceBadDepth inactive (allocatedReadNoise (read z)) (allocatedReadDeck (read z))
      (fun j a => allocatedReadProjection (read z) ⟨j,a.val⟩) spatial kernel block P A C p := by
  change largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P C)
    p (read z) = _
  exact allocatedActualPrimeBad_depth inactive spatial kernel block P C A p (read z)

theorem allocatedActualPrimeBad_read_product {Ω : Type*}
    (read : Ω → AllocatedActualCoefficientIndex G X I E n B → ℤ) (z : Ω) :
    (∏ p ∈ P, p ^ largestTestedBadDepth A
      (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (read z)) p z) =
    ∏ p : P, p.val ^ allocatedCongruenceBadDepth
      inactive (allocatedReadNoise (read z)) (allocatedReadDeck (read z))
      (fun j a => allocatedReadProjection (read z) ⟨j,a.val⟩) spatial kernel block P A C p.val := by
  simp only [allocatedActualPrimeBad_read_depth]
  exact Finset.prod_subtype P (fun _ => Iff.rfl) _

theorem allocatedActualPrimeBad_read_deep_product {Ω : Type*}
    (read : Ω → AllocatedActualCoefficientIndex G X I E n B → ℤ) (stride : ℕ) (z : Ω) :
    (∏ p ∈ P, p ^ largestTestedBadDepth A
      (prescribedDeepBad (fun p => 2 * stride.factorization p)
        (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (read z))) p z) =
    ∏ p : P, p.val ^ allocatedCongruenceDeepBadDepth
      inactive (allocatedReadNoise (read z)) (allocatedReadDeck (read z))
      (fun j a => allocatedReadProjection (read z) ⟨j,a.val⟩) spatial kernel block P A C stride p.val := by
  have hdepth (p : ℕ) : largestTestedBadDepth A
      (prescribedDeepBad (fun p => 2 * stride.factorization p)
        (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (read z))) p z =
      allocatedCongruenceDeepBadDepth
        inactive (allocatedReadNoise (read z)) (allocatedReadDeck (read z))
        (fun j a => allocatedReadProjection (read z) ⟨j,a.val⟩) spatial kernel block P A C stride p := by
    exact allocatedActualPrimeBad_deep_depth inactive spatial kernel block P C A
      (fun p => 2 * stride.factorization p) p (read z)
  simp only [hdepth]
  exact Finset.prod_subtype P (fun _ => Iff.rfl) _

theorem allocatedPhysical_forecast_bad_product_le
    (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hnoise : allocatedReadNoise (read z) = z) (Rbad : ℕ)
    (hbad : (∏ p ∈ P, p ^ largestTestedBadDepth A
      (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (read z)) p z) ≤ Rbad) :
    (∏ p : P, p.val ^ allocatedCongruenceBadDepth inactive z (allocatedReadDeck (read z))
      (fun j a => allocatedReadProjection (read z) ⟨j,a.val⟩) spatial kernel block P A C p.val) ≤ Rbad := by
  rw [allocatedActualPrimeBad_read_product] at hbad
  simpa only [hnoise] using hbad

theorem allocatedPhysical_forecast_bad_product_le_of_deep
    (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hnoise : allocatedReadNoise (read z) = z)
    (hp : ∀ p ∈ P, p.Prime) {stride : ℕ} (hstride : 0 < stride) (Rbad : ℕ)
    (hdeep : (∏ p ∈ P, p ^ largestTestedBadDepth A
      (prescribedDeepBad (fun p => 2 * stride.factorization p)
        (fun p a z => allocatedActualPrimeBad inactive spatial kernel block P C p a (read z))) p z) ≤ Rbad) :
    (∏ p : P, p.val ^ allocatedCongruenceBadDepth inactive z (allocatedReadDeck (read z))
      (fun j a => allocatedReadProjection (read z) ⟨j,a.val⟩) spatial kernel block P A C p.val) ≤
      stride ^ 2 * Rbad := by
  rw [allocatedActualPrimeBad_read_deep_product] at hdeep
  have h := allocatedCongruence_bad_product_le_of_deep
    inactive (allocatedReadNoise (read z)) (allocatedReadDeck (read z))
    (fun j a => allocatedReadProjection (read z) ⟨j,a.val⟩) spatial kernel block
    P A C hp hstride hdeep
  simpa only [hnoise] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

local instance physicalForecastModulusNeZero (Pr : Finset ℕ) (A : ℕ → ℕ)
    [∀ p : Pr, NeZero p.val] : NeZero (∏ p : Pr, p.val ^ A p.val) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩

variable (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hnoise : allocatedReadNoise (read z) = z)

include hnoise

theorem allocatedPhysicalForecast_crt_decay
    (hm : 0 < m) (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ Pr, p.Prime) (C : ℝ) (hC : 0 ≤ C) (Rbad : ℕ)
    (hbad : (∏ p ∈ Pr, p ^ largestTestedBadDepth A
      (fun p a z => allocatedActualPrimeBad inactive spatial kernel block Pr C p a (read z)) p z) ≤ Rbad)
    (base : X → ℤ)
    (origin : ∀ p : Pr, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
      ZMod (∏ p : Pr, p.val ^ A p.val)) ℂ) :
    letI : DecidableEq Pr := Classical.decEq _
    ‖finiteImageCharacteristic
      (crtPolynomialInputLaw (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun p : Pr => e p.val)
        (primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
          (fun p => hp p.val p.property) Subtype.val_injective) origin)
      (fun t j => (integerLongPolynomialOutput
        (allocatedForecastPolynomial inactive base z (allocatedReadDeck (read z))
          (fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩)) raw
        (∏ p : Pr, p.val ^ A p.val) t j : ZMod (∏ p : Pr, p.val ^ A p.val))) χ‖ ≤
      ((Rbad * ∏ p : Pr, p.val ^ e p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent m C * modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m C) := by
  have hactual := allocatedPhysical_forecast_bad_product_le inactive spatial kernel block
    Pr C A read z hnoise Rbad hbad
  exact allocatedForecastPolynomial_crt_decay_of_bad_product
    inactive z (allocatedReadDeck (read z))
    (fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩) spatial kernel block
    hm Pr A e hp C hC Rbad hactual base origin raw χ

theorem allocatedPhysicalForecast_crt_decay_of_deep
    (hm : 0 < m) (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ Pr, p.Prime) (C : ℝ) (hC : 0 ≤ C)
    {stride : ℕ} (hstride : 0 < stride) (Rbad : ℕ)
    (hdeep : (∏ p ∈ Pr, p ^ largestTestedBadDepth A
      (prescribedDeepBad (fun p => 2 * stride.factorization p)
        (fun p a z => allocatedActualPrimeBad inactive spatial kernel block Pr C p a (read z))) p z) ≤ Rbad)
    (base : X → ℤ)
    (origin : ∀ p : Pr, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
      ZMod (∏ p : Pr, p.val ^ A p.val)) ℂ) :
    letI : DecidableEq Pr := Classical.decEq _
    ‖finiteImageCharacteristic
      (crtPolynomialInputLaw (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun p : Pr => e p.val)
        (primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
          (fun p => hp p.val p.property) Subtype.val_injective) origin)
      (fun t j => (integerLongPolynomialOutput
        (allocatedForecastPolynomial inactive base z (allocatedReadDeck (read z))
          (fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩)) raw
        (∏ p : Pr, p.val ^ A p.val) t j : ZMod (∏ p : Pr, p.val ^ A p.val))) χ‖ ≤
      (((stride ^ 2 * Rbad) * ∏ p : Pr, p.val ^ e p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent m C * modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m C) := by
  have hactual := allocatedPhysical_forecast_bad_product_le_of_deep inactive spatial kernel block
    Pr C A read z hnoise hp hstride Rbad hdeep
  exact allocatedForecastPolynomial_crt_decay_of_bad_product
    inactive z (allocatedReadDeck (read z))
    (fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩) spatial kernel block
    hm Pr A e hp C hC (stride ^ 2 * Rbad) hactual base origin raw χ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (base : X → ℤ)
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (ambientPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (ambientPoly j) d ∈ U j)

local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)

local instance physicalContinuousSourceModulusNeZero (Pr : Finset ℕ) (Aexp : ℕ → ℕ)
    [∀ q : Pr, NeZero q.val] : NeZero (∏ q : Pr, q.val ^ Aexp q.val) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hDmod

theorem exists_allocated_physical_modular_forecast_continuous_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {SmoothCoord : Type*} [PseudoMetricSpace SmoothCoord]
    (densityFamily : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n → SmoothCoord → ℝ)
    (H : ℝ) (hH : 1 ≤ H)
    (hdensity : ∀ z sample,
      (∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
        (allocatedLayerWidths B U b S j)
        (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j)) →
      ∀ y, ‖densityFamily z sample y‖ ≤ H)
    (densityLip : ℝ≥0)
    (hdensityLip : ∀ z sample,
      (∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
        (allocatedLayerWidths B U b S j)
        (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j)) →
      LipschitzWith densityLip (densityFamily z sample)) :
    ∃ (sample : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
      (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I Eout n B → ℤ),
      (∀ z, allocatedReadNoise (read z) = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U ambientPoly hmem (fun k x => (z (k,x) : ℝ))) ≠ 0 →
        (canonicalCoefficientSample U b hb o (sample z) =
          affineSampleCoefficientTorus U ambientPoly hmem (fun k x => (z (k,x) : ℝ))) ∧
        (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (sample z j) ∧
          mixedArraySupported (allocatedLayerCenters B U b S j)
            (allocatedLayerWidths B U b S j)
            (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample z j)) ∧
        (∀ (j : Fin m) (i : Fin (n j))
          (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
          allocatedReadProjection (read z) ⟨j, Sum.inr i⟩ e = (sample z j).2 i e) ∧
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n Eout q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U ambientPoly hmem q (fun k x => (z (k,x) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (read z i : ZMod q)))) ) ∧
      ∀ (z : Option (LayerSamplerVariables G I n B) × X → ℤ),
        allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U ambientPoly hmem (fun k x => (z (k,x) : ℝ))) ≠ 0 →
      ∀ (Pr : Finset ℕ) (primeNZ : ∀ q : Pr, NeZero q.val), letI := primeNZ;
      ∀ (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime) (Rbad : ℕ),
        (∏ q ∈ Pr, q ^ largestTestedBadDepth Aexp
          (fun q a z => allocatedActualPrimeBad (allocatedShortAxis (I := I) U b S.value)
            spatial kernel block Pr Cmod q a (read z)) q z) ≤ Rbad →
      ∀ (origin : ∀ q : Pr,
          LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
            ZMod (q.val ^ Aexp q.val)),
    let N := ∏ q : Pr, q.val ^ Aexp q.val
    let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
      base z (allocatedReadDeck (read z))
      (fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩)
    let pRat := crtPolynomialInputLaw (fun q : Pr => q.val)
      (fun q : Pr => Aexp q.val) (fun q : Pr => epres q.val)
      (primePower_crt_coprime (fun q : Pr => q.val) (fun q : Pr => Aexp q.val)
        (fun q => hPr q.val q.property) Subtype.val_injective) origin
    let Cdecay := (((Rbad * ∏ q : Pr, q.val ^ epres q.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m Cmod * modularRankChargeFactor m))
    let pathCoefficients := allocatedOriginalSampleInactiveCoefficients B selected (sample z)
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let density := densityFamily z (sample z)
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (densityLip + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected pathCoefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  obtain ⟨sample, read, hread⟩ := exists_allocatedPhysical_recovered_sample_read
    B U bW b hb o S hR hσ ambientPoly hmem
  refine ⟨sample, read, hread, ?_⟩
  intro z hz Pr primeNZ
  let _ := primeNZ
  intro Aexp epres hPr Rbad htail origin
  have hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j)
      (sample z j) := fun j => (((hread z).2 hz).2.1 j).2
  have hbad := allocatedPhysical_forecast_bad_product_le
    (allocatedShortAxis (I := I) U b S.value) spatial kernel block Pr Cmod Aexp
    read z (hread z).1 Rbad htail
  exact exists_allocated_original_sample_modular_forecast_continuous_source
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres)
    (hPr := hPr) (Dmod := Dmod) (hDmod := hDmod)
    (noise := z) (rdeck := allocatedReadDeck (read z))
    (projection := fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩)
    (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    (selected := selected) (hselected := hselected) (T := T) (hT := hT)
    (hD := hD) (hP := hP) (hp := hp) (hv := hv) (hPp := hPp) (hTv := hTv)
    (hδ := hδ) (hE := hE) (hδE := hδE) (hsize := hsize)
    (hR1 := hR1) (hsmall := hsmall) (sample := sample z) (hs := hs)
    (hσ1 := hσ1) (L := L) (hL := hL) (hprimitive := hprimitive) (hB := hB)
    (hPscale := hPscale) (hRinv := hRinv) (hslots := hslots)
    (hPcap := hPcap) (hpcap := hpcap) (hPcapp := hPcapp) (hprimitiveCap := hprimitiveCap)
    (density := densityFamily z (sample z)) (H := H) (hH := hH)
    (hdensity := hdensity z (sample z) hs) (densityLip := densityLip)
    (hdensityLip := hdensityLip z (sample z) hs)

end RationalSite

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable [∀ j, Fintype (J j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Long" => LayerSamplerLongVariables short G B

omit [Fintype X] [∀ j, Fintype (E j)] in

theorem allocatedRecoveredForecastPolynomial_eq
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hnoise : allocatedReadNoise read = noise) (sample : Sample)
    (hinteger : ∀ j i d, allocatedReadProjection read ⟨j, Sum.inr i⟩ d = (sample j).2 i d) :
    allocatedForecastPolynomial short base noise (allocatedReadDeck read)
      (allocatedOriginalSampleCongruenceProjection B U basis S sample) =
    allocatedForecastPolynomial short base (allocatedReadNoise read) (allocatedReadDeck read)
      (fun j a => allocatedReadProjection read ⟨j,a.val⟩) := by
  rw [hnoise]
  funext output
  rcases output with ⟨j, a | a | a⟩
  · rfl
  · rfl
  · have hi : (sample j).2 a.val = allocatedReadProjection read ⟨j, Sum.inr a.val⟩ :=
      (funext (hinteger j a.val)).symm
    simp only [allocatedForecastPolynomial, allocatedSeparatedCongruencePolynomial,
      allocatedUnconditionedCongruenceIntegerPolynomial, allocatedOriginalSampleCongruenceProjection,
      allocatedCongruenceIntegerEmbedding]
    change MvPolynomial.rename _ (modularBoundedCoefficientPolynomial (j.val + 1)
      ((sample j).2 a.val)) = MvPolynomial.rename _
      (modularBoundedCoefficientPolynomial (j.val + 1)
        (allocatedReadProjection read ⟨j, Sum.inr a.val⟩))
    rw [hi]

local instance recoveredForecastModulusNeZero (Pr : Finset ℕ) (A : ℕ → ℕ)
    [∀ p : Pr, NeZero p.val] : NeZero (∏ p : Pr, p.val ^ A p.val) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩

theorem allocatedRecoveredForecast_crt_decay
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hnoise : allocatedReadNoise read = noise) (sample : Sample)
    (hinteger : ∀ j i d, allocatedReadProjection read ⟨j, Sum.inr i⟩ d = (sample j).2 i d)
    {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis short j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (hm : 0 < m) (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val]
    (A : ℕ → ℕ) (hp : ∀ p ∈ Pr, p.Prime) (C : ℝ) (hC : 0 ≤ C) (Rbad : ℕ)
    (hbad : (∏ p ∈ Pr, p ^ largestTestedBadDepth A
      (allocatedActualPrimeBad short spatial kernel block Pr C) p read) ≤ Rbad)
    (origin : ∀ p : Pr, Long → ZMod (p.val ^ A p.val))
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (χ : AddChar (Out → ZMod (∏ p : Pr, p.val ^ A p.val)) ℂ) :
    ‖finiteImageCharacteristic
      (crtPolynomialInputLaw (fun p : Pr => p.val) (fun p : Pr => A p.val)
        (fun _ : Pr => 0)
        (primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => A p.val)
          (fun p => hp p.val p.property) Subtype.val_injective) origin)
      (fun t j => (integerLongPolynomialOutput
        (allocatedForecastPolynomial short base noise (allocatedReadDeck read)
          (allocatedOriginalSampleCongruenceProjection B U basis S sample)) raw
        (∏ p : Pr, p.val ^ A p.val) t j : ZMod (∏ p : Pr, p.val ^ A p.val))) χ‖ ≤
      (Rbad : ℝ) ^ (modularRankDecayExponent m C * modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m C) := by
  have he := allocatedActualPrimeBad_read_product short spatial kernel block Pr C A
    (fun _ : Unit => read) ()
  have hbad' := he.symm.trans_le hbad
  rw [allocatedRecoveredForecastPolynomial_eq B U basis S base noise read hnoise sample hinteger]
  have hd := allocatedForecastPolynomial_crt_decay_of_bad_product short (allocatedReadNoise read)
    (allocatedReadDeck read) (fun j a => allocatedReadProjection read ⟨j,a.val⟩)
    spatial kernel block hm Pr A (fun _ => 0) hp C hC Rbad hbad' base origin raw χ
  simpa only [pow_zero, Finset.prod_const_one, mul_one] using hd

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFixedPathAnchoredNativeComparison
noncomputable section
namespace OAI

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
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance fixedPathNativeCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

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

include hR hσ in
theorem allocatedFixedPath_native_test_eq_eval
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (base : X → ℤ) (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (box : X → ℕ) (hbox : ∀ a, 0 < box a) {τ : ℝ} (hτ : τ ≠ 0)
    (q : ℕ) [NeZero q] (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
    (x : G → IntegerScalarCubeBox Empty S.value) (v : Original)
    (hchart : let _ : NeZero W.cover := ⟨W.cover_pos.ne'⟩
      ∀ j, physicalSingleSiteValue U W.cover nativePoly hmem
        (fun a => ((base a + integerPhysicalSite
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a : ℤ) : ℝ)) j () =
        normalizedCoveredChart (euclideanSubspace (U j)) (basis j) (hb j) (bW j) W.cover
          (orthonormalMixedChart (o j) (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x v j),
            integerResidueMap (E j) W.cover (allocatedOriginalSampleDeckValue B U basis S deck x v j))) :
    W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
      (forecastInactiveShortGrid B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) (principalAxisRestrict short v))
      (allocatedJointResidueOutput B U basis S base integerFrame deck
        (allocatedOriginalSampleCongruenceProjection B U basis S sample) q
        (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
      ((fun a : Σ _ : X, Unit ⊕ Empty =>
          (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v)
            integerFrame a.1 : ℝ) / (τ * (box a.1 : ℝ) / 8)),
        allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
          (fun _ _ => 0) (fun _ _ => 1) sample
          (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)) =
      W.eval box nativePoly (fun a => base a + integerPhysicalSite
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a) := by
  have hfull := allocatedOriginalSampleFullSliceMap_physical B U basis S sample x v
  change allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
    (fun _ _ => 0) (fun _ _ => 1) sample
    (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value) = _ at hfull
  rw [allocatedOriginalSample_jointResidueOutput_eq_congruence, hfull]
  have hsite : base + integerPhysicalSite
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame =
        fun a => base a + integerPhysicalSite
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a := rfl
  rw [hsite]
  simpa only [Int.cast_add, add_sub_cancel_left] using
    W.forecastShortGridTest_originalSample_eq_eval U basis hb o bW R B S hR hσ sample hs x v
      q hm hperiod hcover base
      (fun a => base a + integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a)
      box hbox hτ (allocatedOriginalSampleDeckValue B U basis S deck x v) nativePoly hmem hchart

include hR hσ in
theorem allocatedFixedPath_native_rational_density_comparison
    (τ ξ : ℝ) (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box) 1)
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ)
    (deck : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
    (hchart : let _ : NeZero W.cover := ⟨W.cover_pos.ne'⟩
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (v : Original) j,
        physicalSingleSiteValue U W.cover nativePoly hmem
          (fun a => ((base a + integerPhysicalSite
            (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a : ℤ) : ℝ)) j () =
          normalizedCoveredChart (euclideanSubspace (U j)) (basis j) (hb j) (bW j) W.cover
            (orthonormalMixedChart (o j) (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x v j),
              integerResidueMap (E j) W.cover (allocatedOriginalSampleDeckValue B U basis S deck x v j)))
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    (hqN : q ∣ N) {gridVolume : ℝ} (hV : gridVolume ≠ 0) :
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let projection := allocatedOriginalSampleCongruenceProjection B U basis S sample
    let poly := allocatedForecastPolynomial short base integerFrame deck projection
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let Kφ := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) h0 h1 hB lower width sample
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        W.eval box nativePoly (fun a => base a + integerPhysicalSite
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a))) -
      (∑' grid, 𝔼 residue : Out → ZMod N,
        ((rationalInactiveForecast law
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume grid residue / gridVolume : ℝ) : ℂ) *
          ∫ y, W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
            (fun a => (base a : ℝ) / box a) τ grid
            (fun j => ZMod.castHom hqN (ZMod q) (residue j)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) + (Kφ : ℝ) * ξ := by
  classical
  intro c projection poly lower width Kφ K kernel law density
  have htest := W.forecastShortGridTest_bounds U basis S.value hb o bW R q hm hperiod hcover
    (fun a => (base a : ℝ) / box a) τ
  have he := allocatedFixedPath_physical_rational_density_comparison B U basis hR hσ S primes exponent
    τ ξ hτ hξ box hbox integerFrame hframe e h0 h1 hB sample hs
    ht hσbound b hη A hA htail hS q hsize hsmall selected
    (allocatedShortIntegerSelection_small U basis S.value) xref base deck projection
    hp hinj hcoprime origin hqN hV
    (W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ)
    (fun grid residue => (htest grid residue).2) (fun grid residue => (htest grid residue).1)
  have hid (x : G → IntegerScalarCubeBox Empty S.value) (v : Original) :=
    allocatedFixedPath_native_test_eq_eval B U basis hR hσ S hb o bW W sample hs
      base integerFrame deck box hbox hτ.ne' q hm hperiod hcover nativePoly hmem x v (hchart x v)
  let F := fun (x : G → IntegerScalarCubeBox Empty S.value) (v : Original) =>
    W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
      (forecastInactiveShortGrid B U basis S selected c (principalAxisRestrict short v))
      (allocatedJointResidueOutput B U basis S base integerFrame deck projection q
        (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
      ((fun a : Σ _ : X, Unit ⊕ Empty =>
          (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v)
            integerFrame a.1 : ℝ) / (τ * (box a.1 : ℝ) / 8)),
        allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short v)
          (fun _ _ => 0) (fun _ _ => 1) sample
          (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value))
  have hF : F = fun x v => W.eval box nativePoly (fun a => base a + integerPhysicalSite
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a) := by
    funext x v
    exact hid x v
  change ‖kernel.complexMean (fun x => law.complexMean (F x)) - _‖ ≤ _ at he
  rw [hF] at he
  exact he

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
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance fixedPathRecoveredNativeCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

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

local instance fixedPathRecoveredNativeCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

include hR hσ in
theorem allocatedFixedPath_recovered_native_rational_density_comparison
    (τ ξ : ℝ) (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box) 1)
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ)
    (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
    (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (nativePoly j))
    (hbase : canonicalCoefficientSample U basis hb o sample =
      affineSampleCoefficientTorus U nativePoly hmem
        (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
          integerFrame) (k, x) : ℝ)))
    (hsmallChart : ∀ a, |coefficientSamplerAmbientPoint U basis o sample a| < 1 / 2)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E W.cover → Prop,
      coefficientDeckChartEvent U bW basis hb o W.cover event
        (affineCoefficientCoverSample U nativePoly hmem W.cover
          (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
            integerFrame) (k, x) : ℝ))) ↔
        event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod W.cover))))
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    (hqN : q ∣ N) {gridVolume : ℝ} (hV : gridVolume ≠ 0) :
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let projection := allocatedOriginalSampleCongruenceProjection B U basis S sample
    let poly := allocatedForecastPolynomial short base integerFrame (allocatedReadDeck read) projection
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let Kφ := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) h0 h1 hB lower width sample
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        W.eval box nativePoly (fun a => base a + integerPhysicalSite
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a))) -
      (∑' grid, 𝔼 residue : Out → ZMod N,
        ((rationalInactiveForecast law
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume grid residue / gridVolume : ℝ) : ℂ) *
          ∫ y, W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
            (fun a => (base a : ℝ) / box a) τ grid
            (fun j => ZMod.castHom hqN (ZMod q) (residue j)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) + (Kφ : ℝ) * ξ := by
  exact allocatedFixedPath_native_rational_density_comparison B U basis hR hσ S primes exponent
    hb o bW W τ ξ hτ hξ box hbox integerFrame hframe e h0 h1 hB sample hs
    ht hσbound b hη A hA htail hS q hsize hsmall hm hperiod hcover xref base
    (allocatedReadDeck read) nativePoly hmem
    (fun x v j => by
      simpa only [Pi.add_apply, Int.cast_add] using
        allocatedRecoveredSample_site_chart_base U B bW basis hb o S W.cover
          nativePoly hdegree hmem base integerFrame sample hbase hsmallChart read hread x v j)
    hp hinj hcoprime origin hqN hV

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

local instance slicedNativeAtomCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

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

include hs hbox hτ hdegree hbase hsmallChart hread in

theorem allocatedFixedPath_recovered_physical_native_atom
    (x : G → IntegerScalarCubeBox Empty S.value) (v : Original) :
    W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
      (forecastInactiveShortGrid B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) (principalAxisRestrict short v))
      (allocatedJointResidueOutput B U basis S base integerFrame (allocatedReadDeck read)
        (allocatedOriginalSampleCongruenceProjection B U basis S sample) q
        (fun g => ((x g none : ℤ) : ZMod q)) (principalResidueLabel q v))
      ((fun a : Σ _ : X, Unit ⊕ Empty =>
          (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v)
            integerFrame a.1 : ℝ) / (τ * (box a.1 : ℝ) / 8)),
        fun a : Output => allocatedFullMixedSiteValue (R := R) U basis
          (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x v) a.1.val) =
      W.eval box nativePoly (fun a => base a + integerPhysicalSite
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a) := by
  rw [allocatedOriginalSample_jointResidueOutput_eq_congruence]
  have hsite : base + integerPhysicalSite
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame =
        fun a => base a + integerPhysicalSite
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a := rfl
  rw [hsite]
  have hc j := allocatedRecoveredSample_site_chart_base U B bW basis hb o S W.cover
    nativePoly hdegree hmem base integerFrame sample hbase hsmallChart read hread x v j
  simpa only [Pi.add_apply, Int.cast_add, add_sub_cancel_left] using
    W.forecastShortGridTest_originalSample_eq_eval U basis hb o bW R B S hR hσ sample hs x v
      q hm hperiod hcover base
      (fun a => base a + integerPhysicalSite
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a)
      box hbox hτ (allocatedOriginalSampleDeckValue B U basis S (allocatedReadDeck read) x v)
      nativePoly hmem (fun j => by simpa only [Pi.add_apply, Int.cast_add] using hc j)

include hs hbox hτ hdegree hbase hsmallChart hread in

theorem allocatedFixedPath_sliced_recovered_native_atom
    (HG : G → ℕ) (hHG : ∀ g, 0 < HG g) (cG : G → ℤ) (stepG : ℕ)
    (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (step H : Input → ℕ) (c : Input → ℤ) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (u : ShortTuple)
    (x : ∀ g, IntegerScalarCubeBox Empty (HG g))
    (hx : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (HG g) (hHG g))).weight x ≠ 0)
    (v : ∀ j, IntegerScalarCubeBox Empty (H j))
    (hv : (FiniteProbabilityWeights.pi
      (fun j => integerScalarCubeWeights Empty (H j) (hH j))).weight v ≠ 0) :
    let embed := fun g => containedProgressionCubeMap Empty S.value (HG g) stepG (cG g)
      S.positive (hcontainedG g) (x g)
    let joined := principalAxisJoin short u (allocatedActiveContainedProgression B U basis S step H c hsubset v)
    W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
      (forecastInactiveShortGrid B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) u)
      (allocatedJointResidueOutput B U basis S base integerFrame (allocatedReadDeck read)
        (allocatedOriginalSampleCongruenceProjection B U basis S sample) q
        (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
        (allocatedPrincipalResidueJoin B U basis S q u
          (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))))
      ((fun a : Σ _ : X, Unit ⊕ Empty =>
          (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) embed joined)
            integerFrame a.1 : ℝ) / (τ * (box a.1 : ℝ) / 8)),
        fun a : Output => allocatedFullMixedSiteValue (R := R) U basis
          (allocatedOriginalSamplePhysicalMixedValue B U basis S sample embed joined) a.1.val) =
      W.eval box nativePoly (fun a => base a + integerPhysicalSite
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) embed joined) integerFrame a) := by
  intro embed joined
  have he := allocatedFixedPath_recovered_physical_native_atom B U basis hR hσ S hb o bW W
    sample hs base integerFrame box hbox hτ q hm hperiod hcover nativePoly hmem hdegree
    hbase hsmallChart read hread embed joined
  dsimp only [embed, joined] at he
  rw [principalAxisRestrict_join_left,
    containedProgressionCubePi_residue S.value S.positive HG (fun _ => stepG) cG hHG
      hcontainedG x hx q,
    allocatedActiveContainedProgression_residue_join B U basis S step H c hH hsubset v hv q u] at he
  exact he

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
variable {PrimeIndex : Type*} [Fintype PrimeIndex]
variable (primes exponent : PrimeIndex → ℕ) [∀ l, NeZero (primes l)]
local notation "N" => (∏ l, primes l ^ exponent l)
local instance fixedPathAnchoredNativeCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (NeZero.ne (primes l)))⟩
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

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

local instance fixedPathAnchoredNativeCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

include hR hσ in
theorem allocatedFixedPath_anchored_native_rational_density_comparison
    (τ ξ : ℝ) (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box) 1)
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ)
    (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
    (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (nativePoly j))
    (hden : allocatedCoefficientDensity B U basis hb o hR hσ S
      (affineSampleCoefficientTorus U nativePoly hmem
        (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
          integerFrame) (k, x) : ℝ))) ≠ 0)
    (hp : ∀ l, (primes l).Prime) (hinj : Function.Injective primes)
    (hcoprime : Pairwise (fun l k => (primes l ^ exponent l).Coprime (primes k ^ exponent k)))
    (origin : ∀ l, Long → ZMod (primes l ^ exponent l))
    (hqN : q ∣ N) {gridVolume : ℝ} (hV : gridVolume ≠ 0) :
    let sample := allocatedAnchoredRecoveredSample B U bW basis hb o S hR hσ nativePoly hmem base integerFrame
    let read := allocatedAnchoredRecoveredRead B U bW basis hb o S hR hσ nativePoly hmem base integerFrame
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let projection := allocatedOriginalSampleCongruenceProjection B U basis S sample
    let poly := allocatedForecastPolynomial short base integerFrame (allocatedReadDeck read) projection
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let Kφ := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) h0 h1 hB lower width sample
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        W.eval box nativePoly (fun a => base a + integerPhysicalSite
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a))) -
      (∑' grid, 𝔼 residue : Out → ZMod N,
        ((rationalInactiveForecast law
          (fun _ => crtPolynomialInputLaw primes exponent (fun _ => 0) hcoprime origin)
          (forecastInactiveFixedOutput B U basis S selected c xref)
          (fun v => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N)
          N gridVolume grid residue / gridVolume : ℝ) : ℂ) *
          ∫ y, W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
            (fun a => (base a : ℝ) / box a) τ grid
            (fun j => ZMod.castHom hqN (ZMod q) (residue j)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) + (Kφ : ℝ) * ξ := by
  let sample := allocatedAnchoredRecoveredSample B U bW basis hb o S hR hσ nativePoly hmem base integerFrame
  let read := allocatedAnchoredRecoveredRead B U bW basis hb o S hR hσ nativePoly hmem base integerFrame
  have hrec := (allocatedAnchoredRecoveredSource_spec B U bW basis hb o S hR hσ
    nativePoly hmem base integerFrame).2 hden
  obtain ⟨hbase, hs, hprojection, hread⟩ := hrec
  have hsmallChart : ∀ a, |coefficientSamplerAmbientPoint U basis o sample a| < 1 / 2 := by
    intro a
    exact (hs a.1.1).1 a.1.2 a.2
  exact allocatedFixedPath_recovered_native_rational_density_comparison B U basis hR hσ S primes exponent
    hb o bW W τ ξ hτ hξ box hbox integerFrame hframe e h0 h1 hB sample (fun j => (hs j).2)
    ht hσbound b hη A hA htail hS q hsize hsmall hm hperiod hcover xref base
    nativePoly hmem hdegree hbase hsmallChart read (hread W.cover W.cover_pos)
    hp hinj hcoprime origin hqN hV

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedFixedPathKernelFrameBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel
open scoped Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)
local notation "FullInput" => PrincipalTupleIndex B (layerSamplerDegree I n)

theorem allocatedFixedPathKernel_card_mul_scale_le_budget :
    (Fintype.card G : ℝ) * (S.value : ℝ) ≤ budget := by
  rw [allocatedPhysicalRootBudget_zero]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective
    (Sum.inl : G → LayerSamplerVariables G I n B) Sum.inl_injective)

theorem allocatedFixedPathKernelFrame_abs_le_one
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ)
    (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box) 1)
    (a : Option G × X) :
    |allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame a| ≤ 1 := by
  have hnorm := rectangularWeightIndices_normalized_norm_le _
    (narrowTrimmedSpatialWidths_pos
      (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)) hτ hξ box hbox) hframe
  change |(integerFrame (canonicalZeroSpatialKernelEmbedding G FullInput X a) : ℝ) /
    narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box
      (canonicalZeroSpatialKernelEmbedding G FullInput X a)| ≤ 1
  exact (Real.norm_eq_abs _).symm ▸
    (norm_le_pi_norm _ (canonicalZeroSpatialKernelEmbedding G FullInput X a)).trans hnorm

theorem allocatedFixedPathKernelFrame_geometry
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ)
    (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box) 1) :
    0 ≤ budget ∧ 0 ≤ (S.value : ℝ) ∧
      (Fintype.card G : ℝ) * (S.value : ℝ) ≤ budget ∧
      ∀ a, |allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame a| ≤ 1 :=
  ⟨allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0), Nat.cast_nonneg _,
    allocatedFixedPathKernel_card_mul_scale_le_budget B U basis S,
    allocatedFixedPathKernelFrame_abs_le_one B U basis S hτ hξ box hbox integerFrame hframe⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedRecoveredIntegerFullChart
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators
variable {m : ℕ} {K X : Type*} [Fintype K] (J : Fin m → Type*)
    (a : X → ℤ) (v : Option K × X → ℤ)
    (tag : ∀ j, J j → MvPolynomial K ℤ)

noncomputable def jointIntegerFullChart : X ⊕ (Σ j, J j) → MvPolynomial K ℤ :=
  Sum.elim (affineFramePolynomial (jointIntegerFrame (a, v))) (fun z => tag z.1 z.2)

theorem jointIntegerFullChart_support
    (htag : ∀ j b, (tag j b).totalDegree ≤ j.val + 1) :
    ∀ i, integerSampledRealChart (jointIntegerFullChart J a v tag) i ∈
      weightedSupportLE (fun _ : K => 1) (fullTaggedVariableWeight J i) := by
  intro i
  apply (mem_weightedSupportLE_one_iff _ _).mpr
  cases i with
  | inl x =>
    change (MvPolynomial.map (Int.castRingHom ℝ)
      (affineFramePolynomial (jointIntegerFrame (a, v)) x)).totalDegree ≤ 1
    exact (totalDegree_map_le _ _).trans (affineFramePolynomial_degree _ _)
  | inr z =>
    change (MvPolynomial.map (Int.castRingHom ℝ) (tag z.1 z.2)).totalDegree ≤ z.1.val + 1
    exact (totalDegree_map_le _ _).trans (htag z.1 z.2)

theorem jointIntegerFullChart_spatial (x : K → ℤ) :
    integerSampledSpatial (jointIntegerFullChart J a v tag) x =
      jointIntegerPhysicalSite x (a, v) := by
  funext i
  change MvPolynomial.aeval x (affineFramePolynomial (jointIntegerFrame (a, v)) i) = _
  rw [affineFramePolynomial_eval]
  have h := congrFun (integerAffineMap_jointIntegerFrame (a, v) x) i
  simpa only [integerAffineMap] using h

theorem cast_jointIntegerPhysicalSite_eq_frame (x : K → ℤ) :
    (fun i => (jointIntegerPhysicalSite x (a, v) i : ℝ)) =
      (fun i => (jointIntegerFrame (a, v) none i : ℝ) +
        ∑ k, (jointIntegerFrame (a, v) (some k) i : ℝ) * (x k : ℝ)) := by
  rw [← integerAffineMap_jointIntegerFrame]
  funext i
  simp only [integerAffineMap, Int.cast_add, Int.cast_sum, Int.cast_mul]

theorem eval_jointIntegerPhysicalSite_eq_frame
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : VectorPolynomial X ℝ V) (x : K → ℤ) :
    eval (fun i => (jointIntegerPhysicalSite x (a, v) i : ℝ)) p =
      eval (fun i => (jointIntegerFrame (a, v) none i : ℝ) +
        ∑ k, (jointIntegerFrame (a, v) (some k) i : ℝ) * (x k : ℝ)) p := by
  rw [cast_jointIntegerPhysicalSite_eq_frame]
end Erdos3.VectorPolynomial

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators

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

noncomputable def allocatedRecoveredIntegerFullChart
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n) :
    X ⊕ (Σ j, J j) → MvPolynomial (LayerSamplerVariables G I n B) ℤ :=
  jointIntegerFullChart J a v
    (coefficientIntegerFloorPolynomial U b o sample
      (centeredAffineCoefficientArray U poly hm c
        (fun k z => (jointIntegerFrame (a, v) k z : ℝ))))

theorem allocatedRecoveredIntegerFullChart_support
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n) :
    ∀ i, integerSampledRealChart (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) i ∈
      weightedSupportLE (fun _ : LayerSamplerVariables G I n B => 1) (fullTaggedVariableWeight J i) := by
  apply jointIntegerFullChart_support
  exact coefficientIntegerFloorPolynomial_degree U b o sample _

theorem allocatedRecoveredIntegerFullChart_spatial
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (x : LayerSamplerVariables G I n B → ℤ) :
    integerSampledSpatial (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) x =
      jointIntegerPhysicalSite x (a, v) :=
  jointIntegerFullChart_spatial J a v _ x

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_remainder
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (x : LayerSamplerVariables G I n B → ℝ) (j : Fin m) (i : J j) :
    eval (fun z => (jointIntegerFrame (a, v) none z : ℝ) +
      ∑ k, (jointIntegerFrame (a, v) (some k) z : ℝ) * x k) (poly j) i - (c j).val i =
      mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
        (sample j).1 (sample j).2 x i +
      MvPolynomial.eval x (integerSampledRealChart
        (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) (Sum.inr ⟨j, i⟩)) := by
  let frame : Option (LayerSamplerVariables G I n B) → X → ℝ :=
    fun k z => (jointIntegerFrame (a, v) k z : ℝ)
  have hc : canonicalCoefficientSample U b hb o sample =
      QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (centeredAffineCoefficientArray U poly hm c frame) :=
    h.2.1.trans (affineSampleCoefficientTorus_subtractConstant U poly hm c frame)
  have hβ := canonicalCoefficientSample_floor_polynomial_remainder U b hb o sample
    (centeredAffineCoefficientArray U poly hm c frame) hc j i
  change eval (fun z => frame none z + ∑ k, frame (some k) z * x k) (poly j) i - (c j).val i =
    mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
      (sample j).1 (sample j).2 x i +
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ)
        (coefficientIntegerFloorPolynomial U b o sample
          (centeredAffineCoefficientArray U poly hm c frame) j i))
  rw [← coefficientRowPolynomial_centered_affine_eval U poly hm hp c frame j i x,
    hβ.1, map_add, mixedLiftPolynomial_eval]

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_residual
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (x : LayerSamplerVariables G I n B → ℤ)
    (hx : ∀ k, |(x k : ℝ)| ≤ layerSamplerBox B U b S k) (j : Fin m) (i : J j) :
    |eval (fun z => (jointIntegerPhysicalSite x (a, v) z : ℝ)) (poly j) i - (c j).val i -
      (MvPolynomial.eval x (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample
        (Sum.inr ⟨j, i⟩)) : ℝ)| ≤ C j * (((Fintype.card (I j) : ℝ) + 1) * R j) := by
  rw [eval_jointIntegerPhysicalSite_eq_frame a v,
    ← integerSampledRealChart_eval (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample),
    h.integerFullChart_remainder B U b hb o S hR hσ poly hm hp c a v sample read,
    add_sub_cancel_right]
  exact allocatedLayerSupported_polynomial_bound B U b o hR hσ S hσ1 C hC hchart
    j (sample j) (h.2.2.1 j).2 (fun k => (x k : ℝ)) hx i

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_low_residual
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (k : ℕ) (x : LayerSamplerVariables G I n B → ℤ)
    (hx : ∀ z, |(x z : ℝ)| ≤ layerSamplerBox B U b S z)
    (i : Fin (Fintype.card (LowTaggedIndex J k))) :
    |MvPolynomial.eval
      (fun z => (integerSampledSpatial (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) x z : ℝ))
      (lowTaggedPolynomial J k poly i) - (c (lowTaggedIndex J k i).1).val (lowTaggedIndex J k i).2 -
      (integerSampledLowTags J k (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) x i : ℝ)| ≤ 1 / 8 := by
  rw [allocatedRecoveredIntegerFullChart_spatial, lowTaggedPolynomial_eval]
  exact (h.integerFullChart_residual B U b hb o S hR hσ poly hm hσ1 C hC hchart hp
    c a v sample read x hx (lowTaggedIndex J k i).1 (lowTaggedIndex J k i).2).trans
      (hsmall (lowTaggedIndex J k i).1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CertifiedFullChartFrozenTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

theorem allocatedParameterBox_coordinate_bound (t : integerBox sides)
    (k : LayerSamplerVariables G I n B) : |(t.val k : ℝ)| ≤ S.value := by
  have ht := (mem_integerBox sides t.val).mp t.property k
  have hside : sides k ≤ S.value := by
    cases k with
    | inl g => exact le_rfl
    | inr j => exact allocatedPrincipalSides_le_scale B U b S j
  have ht0 : (0 : ℝ) ≤ t.val k := by exact_mod_cast ht.1
  rw [abs_of_nonneg ht0]
  exact (by exact_mod_cast ht.2.le : (t.val k : ℝ) ≤ sides k).trans (Nat.cast_le.mpr hside)

theorem allocatedParameterBox_root_bound (t : integerBox sides) :
    (∑ k, |(t.val k : ℝ)|) ≤ allocatedPhysicalRootBudget B U b S (fun _ => 0) := by
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    allocatedParameterBox_coordinate_bound B U b S t k)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    allocatedPhysicalRootBudget, Int.cast_zero, abs_zero, Finset.sum_const_zero, mul_zero, zero_add] using hsum

theorem allocatedParameterBox_slice_cost {p : ℝ} {A : Finset (integerBox sides)}
    (hA : IsDenseCommonStrideBox sides p (A.image Subtype.val)) :
    (Fintype.card (integerBox sides) : ℝ) / A.card ≤
      Real.exp (p * Fintype.card (LayerSamplerVariables G I n B)) := by
  exact dense_commonStride_slice_card_ratio Subtype.val Subtype.val_injective
    (by ext t; simp) hA

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

theorem allocatedParameterBox_side_eq (i : LayerSamplerVariables G I n B) :
    layerSamplerBox B U b S i = (sides i : ℝ) := by
  cases i <;> rfl

theorem allocatedFrozenParameterBox_mem
    (keep : LayerSamplerVariables G I n B → Prop) [DecidablePred keep]
    (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < sides i.val)
    (u : {i // keep i} → ℤ)
    (hu : u ∈ integerBox (fun i : {i // keep i} => sides i.val)) :
    finiteSplitPoint keep u fixed ∈ integerBox sides := by
  apply (mem_integerBox sides _).mpr
  intro i
  by_cases hi : keep i
  · simpa only [finiteSplitPoint, dite_eq_left hi] using
      (mem_integerBox _ u).mp hu ⟨i, hi⟩
  · simpa only [finiteSplitPoint, dite_eq_right hi] using hfixed ⟨i, hi⟩

theorem allocatedFrozenParameterBox_bound
    (keep : LayerSamplerVariables G I n B → Prop) [DecidablePred keep]
    (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < sides i.val)
    (u : {i // keep i} → ℤ)
    (hu : u ∈ integerBox (fun i : {i // keep i} => sides i.val)) :
    ∀ i, |((finiteSplitPoint keep u fixed i : ℤ) : ℝ)| ≤ layerSamplerBox B U b S i := by
  intro i
  have hi := (mem_integerBox sides _).mp
    (allocatedFrozenParameterBox_mem B U b S keep fixed hfixed u hu) i
  have hnonneg : (0 : ℝ) ≤ (finiteSplitPoint keep u fixed i : ℤ) := by exact_mod_cast hi.1
  rw [abs_of_nonneg hnonneg, allocatedParameterBox_side_eq B U b S]
  exact_mod_cast hi.2.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
local notation "Vars" => LayerSamplerVariables G I n B
local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

theorem allocatedParameterBox_physical_input
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1/2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n))
          (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    {k : ℕ} (hk : 2 ≤ k)
    (f : (X → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} k)
    (hinj : Function.Injective (fun t : integerBox sides =>
      jointIntegerPhysicalSite t.val (z.1.val,z.2.val))) :
    (∀ t ∈ integerBox sides,
      jointIntegerPhysicalSite t (z.1.val,z.2.val) ∈ integerBox N) ∧
    (∀ t ∈ integerBox sides,
      f (jointIntegerPhysicalSite t (z.1.val,z.2.val)) ∈ Set.Icc (0 : ℝ) 1) ∧
    IntegerVectorAPFree {t | t ∈ integerBox sides ∧
      f (jointIntegerPhysicalSite t (z.1.val,z.2.val)) ≠ 0} k := by
  have hinside (t : Vars → ℤ) (ht : t ∈ integerBox sides) :
      jointIntegerPhysicalSite t (z.1.val,z.2.val) ∈ integerBox N :=
    narrow_jointIntegerPhysicalSite_mem_box
      (allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)) hτ hτhalf hξ1 t
      (allocatedParameterBox_root_bound B U b S ⟨t,ht⟩) N hN hsize z
  refine ⟨hinside, fun t ht => hf _ (hinside t ht), ?_⟩
  have hset : Set.InjOn (fun t => jointIntegerPhysicalSite t (z.1.val,z.2.val))
      (integerBox sides : Set (Vars → ℤ)) := by
    intro u hu v hv huv
    exact congrArg Subtype.val (hinj (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) huv)
  apply (joint_sample_progression_free hfree hk (z.1.val,z.2.val)
    (integerBox sides) hset).mono
  intro t ht
  exact ⟨ht.1, hinside t ht.1, ht.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_fullBox_normalized_approximation (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P E : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hLP : (S.value : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {W τ ξ : ℝ} (_hW : 0 ≤ W) (_hWP : W ≤ Real.exp P)
    (hRootBudget : allocatedPhysicalRootBudget B U basis S (fun _ => 0) ≤ W)
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hτhalf : τ ≤ 1 / 2) (_hτdim : (Fintype.card X : ℝ) * τ ≤ 1 / 2)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((max P E + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((max P E + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let density := allocatedJointBaseDensity B U basis hb o hR hσ S X p hm
    let Z := selectedJointDensityMass bases stride T widths density
    ∃ (hN : ∀ x, 0 < N x) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∃ hnormalizer : |Z - 1| ≤ Real.exp (-E) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2,
    ∃ hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x,
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let root : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    let hrootSum := fun t => (allocatedParameterBox_root_bound B U basis S t).trans hRootBudget
      let pathLaw := allocatedOriginalPathLaw B U basis hb o hR hσ S X p hm N hN _hW _hτ _hξ
        stride T hmass bases hbases hnormalizer.2.2.1
      let physical := narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
        _hW _hτ _hξ1 N hN hmargin root hrootSum
      let Ctail := 4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)
      ∀ {Tests : (bases × rectangularWeightIndices 0 widths 1) → Type*}
        [∀ z, Nonempty (Tests z)]
        (slices : ∀ z, Tests z → Finset Sites) (tests : ∀ z, Tests z → Sites → ℂ)
        (w : X → ℕ) (degree : ℕ) {u pModel budget pSlice : ℝ}
        (_hu : 0 ≤ u) (_hpModel : 0 ≤ pModel) (_hbudget : 0 ≤ budget)
        (_hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ pModel)
        (_hCtail : Ctail ≤ Real.exp pModel)
        (_hDense : ∀ z j, IsDenseCommonStrideBox sides pSlice ((slices z j).image root))
        (_htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
        {periodCap coverCap : ℝ} {lip : ℝ≥0},
        let K := Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
        u + 2 * pModel + budget + 30 ≤ E →
        (∀ signal : (X → ℤ) → ℂ, (∀ t, ‖signal t‖ ≤ 1) →
          (∀ t, t ∉ integerBox N → signal t = 0) →
          allocatedModelUnitThreshold u pModel K Ctail ≤ sampledSliceSeminorm pathLaw
            (fun z t => jointIntegerPhysicalSite (root t) (z.1.val, z.2.val)) slices tests signal →
          ∃ (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
            (F : integerBox N → ℂ),
            Nonempty (NativeSampleModel w degree budget (fun t : integerBox N => t.val) F) ∧
            Real.exp (-budget) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).correlation
              (fun t => signal t.val) (fun t => star (twist.eval N p t.val) * F t)‖) →
        ∀ (input : integerBox N → ℂ), (∀ t, ‖input t‖ ≤ Real.exp pModel) →
        ∃ (nterms : ℕ) (_ : 0 < nterms)
          (Q : Fin nterms → (integerBox N → ℂ))
          (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
          (∀ i, Q i ∈ twistedNativeSampleFunctions w degree budget
            (fun t : integerBox N => t.val)
            (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
              (t : integerBox N) => twist.eval N p t.val)) ∧
          input = (∑ i, coeff i • Q i) + err ∧
          (∑ i, |coeff i|) ≤ Real.exp (budget + 2) ∧
          sampledSliceSeminorm pathLaw physical slices tests err ≤ Real.exp (-u) ∧
          (nterms : ℝ) ≤ Real.exp (2 * budget + 2 * u + 4 * pModel + 30) := by
  obtain ⟨A, hA, hmodel⟩ := exists_allocated_narrow_normalized_approximation m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ _ I _ _ n B _ _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hRootBudget hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density Z
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hmodel⟩ :=
    hmodel B U basis S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall
      hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
      hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize hrank hRank T hT
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro sides Sites root hrootSum pathLaw physical Ctail Tests _ slices tests
    w degree u pModel budget pSlice hu hpModel hbudget hSliceLog hCtail hDense htests
    periodCap coverCap lip K htail hdetect input hinput
  have hsides (k : LayerSamplerVariables G I n B) : 0 < sides k := by
    cases k with
    | inl g => exact S.positive
    | inr j => exact allocatedPrincipalSides_pos B U basis S j
  let : ∀ k, NeZero (sides k) := fun k => ⟨(hsides k).ne'⟩
  let : Nonempty Sites := (integerBox_nonempty sides).to_subtype
  have hroot (t : Sites) (k) : |(root t k : ℝ)| ≤ Real.exp P :=
    (allocatedParameterBox_coordinate_bound B U basis S t k).trans hLP
  have hsizeModel (z) (j) : (Fintype.card Sites : ℝ) / (slices z j).card ≤ K :=
    allocatedParameterBox_slice_cost B U basis S (hDense z j)
  exact hmodel root hroot hrootSum slices tests w degree hu hpModel hbudget
    (Real.exp_nonneg _) (Real.exp_le_exp.mpr hSliceLog) hCtail hsizeModel htests
    htail hdetect input hinput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
open scoped BigOperators Classical

theorem integerSampledRealChart_freeze {A V : Type*}
    (β : A → MvPolynomial V ℤ) (keep : V → Prop)
    (fixed : {i // ¬keep i} → ℤ) (i : A) :
    integerSampledRealChart (fun z => freezePolynomial keep fixed (β z)) i =
      freezePolynomial keep (fun i => (fixed i : ℝ)) (integerSampledRealChart β i) :=
  freezePolynomial_map (Int.castRingHom ℝ) keep fixed (β i)

theorem integerSampledSpatial_freeze {m : ℕ} {X V : Type*} {J : Fin m → Type*}
    (β : X ⊕ (Σ j, J j) → MvPolynomial V ℤ) (keep : V → Prop)
    (fixed : {i // ¬keep i} → ℤ) (u : {i // keep i} → ℤ) :
    integerSampledSpatial (fun z => freezePolynomial keep fixed (β z)) u =
      integerSampledSpatial β (finiteSplitPoint keep u fixed) := by
  funext i
  exact freezePolynomial_eval keep fixed (β (Sum.inl i)) u

theorem integerSampledLowTags_freeze {m : ℕ} {X V : Type*}
    (J : Fin m → Type*) [∀ j, Fintype (J j)] (k : ℕ)
    (β : X ⊕ (Σ j, J j) → MvPolynomial V ℤ) (keep : V → Prop)
    (fixed : {i // ¬keep i} → ℤ) (u : {i // keep i} → ℤ) :
    integerSampledLowTags J k (fun z => freezePolynomial keep fixed (β z)) u =
      integerSampledLowTags J k β (finiteSplitPoint keep u fixed) := by
  funext i
  exact freezePolynomial_eval keep fixed (β (Sum.inr (lowTaggedIndex J k i))) u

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

noncomputable def allocatedFrozenIntegerFullChart
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ) :
    X ⊕ (Σ j, J j) → MvPolynomial {i // keep i} ℤ :=
  fun z => freezePolynomial keep fixed
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)

theorem allocatedFrozenIntegerFullChart_support
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ) :
    ∀ i, integerSampledRealChart
      (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) i ∈
      weightedSupportLE (fun _ : {i // keep i} => 1) (fullTaggedVariableWeight J i) := by
  intro i
  change integerSampledRealChart (fun z => freezePolynomial keep fixed
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)) i ∈ _
  rw [integerSampledRealChart_freeze]
  exact freezePolynomial_support keep _
    (allocatedRecoveredIntegerFullChart_support B U b o poly hm c a v sample i)

theorem allocatedFrozenIntegerFullChart_spatial
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (u : {i // keep i} → ℤ) :
    integerSampledSpatial
      (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) u =
      jointIntegerPhysicalSite (finiteSplitPoint keep u fixed) (a, v) := by
  change integerSampledSpatial (fun z => freezePolynomial keep fixed
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)) u = _
  rw [integerSampledSpatial_freeze, allocatedRecoveredIntegerFullChart_spatial]

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFrozenFullChart_low_residual
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i <
      Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val)
    (k : ℕ) (u : {i // keep i} → ℤ)
    (hu : u ∈ integerBox (fun i : {i // keep i} =>
      Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) i.val))
    (i : Fin (Fintype.card (LowTaggedIndex J k))) :
    |MvPolynomial.eval
      (fun z => (integerSampledSpatial
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) u z : ℝ))
      (lowTaggedPolynomial J k poly i) - (c (lowTaggedIndex J k i).1).val (lowTaggedIndex J k i).2 -
      (integerSampledLowTags J k
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) u i : ℝ)| ≤ 1 / 8 := by
  have hs := integerSampledSpatial_freeze
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) keep fixed u
  have ht := integerSampledLowTags_freeze J k
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) keep fixed u
  change integerSampledSpatial
    (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) u = _ at hs
  change integerSampledLowTags J k
    (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) u = _ at ht
  rw [hs, ht]
  exact h.integerFullChart_low_residual B U b hb o S hR hσ poly hm hσ1 C hC hchart hsmall hp
    c a v sample read k (finiteSplitPoint keep u fixed)
    (allocatedFrozenParameterBox_bound B U b S keep fixed hfixed u hu) i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module Submodule VectorPolynomial
open scoped TensorProduct

variable {A V L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

attribute [local irreducible] realChartSubstitute weightedAdaptedRealChartLie weightedAdaptedRealChartHom

theorem weightedAdaptedRealChartHom_integer_freeze
    (w : A → ℕ) (β : A → MvPolynomial V ℤ)
    (keep : V → Prop) (fixed : {i // ¬keep i} → ℤ)
    (hβ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE (fun _ : V => 1) (w i))
    (hfreeze : ∀ i, integerSampledRealChart (fun z => freezePolynomial keep fixed (β z)) i ∈
      weightedSupportLE (fun _ : {i // keep i} => 1) (w i))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.weightedAdaptedRealChartHom w (fun _ : {i // keep i} => 1)
      (integerSampledRealChart (fun z => freezePolynomial keep fixed (β z))) hfreeze g =
      F.weightedAdaptedRealChartHom (fun _ : V => 1) (fun _ : {i // keep i} => 1)
        (frozenCoordinate keep (fun i => (fixed i : ℝ)))
        (frozenCoordinate_support keep (fun i => (fixed i : ℝ)))
        (F.weightedAdaptedRealChartHom w (fun _ : V => 1) (integerSampledRealChart β) hβ g) := by
  have hchart : integerSampledRealChart (fun z => freezePolynomial keep fixed (β z)) =
      fun i => MvPolynomial.aeval (frozenCoordinate keep (fun j => (fixed j : ℝ)))
        (integerSampledRealChart β i) := by
    funext i
    exact integerSampledRealChart_freeze β keep fixed i
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  simp only [weightedAdaptedRealChartHom_coord]
  rw [hchart]
  exact (realChartSubstitute_comp (integerSampledRealChart β)
    (frozenCoordinate keep (fun i => (fixed i : ℝ))) _).symm

variable {m : ℕ} {G X : Type*} [Fintype G] {I J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem weightedAdaptedRealChartHom_allocatedFrozenIntegerFullChart
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group) :
    F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i // keep i} => 1)
      (integerSampledRealChart
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed))
      (allocatedFrozenIntegerFullChart_support B U b o poly hm c a v sample keep fixed) g =
      F.weightedAdaptedRealChartHom (fun _ : LayerSamplerVariables G I n B => 1)
        (fun _ : {i // keep i} => 1)
        (frozenCoordinate keep (fun i => (fixed i : ℝ)))
        (frozenCoordinate_support keep (fun i => (fixed i : ℝ)))
        (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fun _ : LayerSamplerVariables G I n B => 1)
          (integerSampledRealChart (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample))
          (allocatedRecoveredIntegerFullChart_support B U b o poly hm c a v sample) g) := by
  exact F.weightedAdaptedRealChartHom_integer_freeze (fullTaggedVariableWeight J)
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) keep fixed
    (allocatedRecoveredIntegerFullChart_support B U b o poly hm c a v sample)
    (allocatedFrozenIntegerFullChart_support B U b o poly hm c a v sample keep fixed) g

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

namespace CertifiedFullChartFiniteHistory

variable {m s : ℕ} {G X ι η L : Type} [Fintype G] [Fintype η]
  [LieRing L] [LieAlgebra ℚ L]
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
  {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (Utag j))ᗮ)
  (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (Utag j)))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hm : ∀ j d, coefficients (poly j) d ∈ Utag j)
  {fast : Submodule ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
  {lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {Kinitial : Set (X ⊕ (Σ j, J j) → ℝ)} {N : X → ℕ} {Bphase : ℝ}

theorem allocatedFrozen_terminal_mem_fast
    (history : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift
      Z Kinitial Utag poly N Bphase s)
    (hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
    (c : ∀ j, Utag j) (origin : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g = Z)
    (htop : ∀ u : {i // keep i} → ℝ,
      (fun z => MvPolynomial.eval u (homogeneousComponent (fullTaggedVariableWeight J z)
        (integerSampledRealChart
          (allocatedFrozenIntegerFullChart B Utag btag otag poly hm
            c origin v sample keep fixed) z))) ∈ history.K) :
    let β := allocatedFrozenIntegerFullChart B Utag btag otag poly hm
      c origin v sample keep fixed
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
      (fun _ : {i // keep i} => 1)
      (fun z => homogeneousComponent (fullTaggedVariableWeight J z) (integerSampledRealChart β z))
      (fun z => sampledTopPhase_coordinate_homogeneous
        (fullTaggedVariableWeight J z) (integerSampledRealChart β z))
    ∀ u : {i // keep i} → ℝ,
      eval₂ u (F.realGradedSymbolPolynomial b ω hF (fun _ : {i // keep i} => 1)
        ((pull history.outer.1)⁻¹ *
          F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
            (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
              (fun _ : {i // keep i} => 1) (integerSampledRealChart β)
              (allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm
                c origin v sample keep fixed) g) *
          (pull history.outer.2)⁻¹).coord) ∈ fast.baseChange ℝ := by
  intro β pull u
  have hactual : F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : {i // keep i} => 1) (integerSampledRealChart β)
        (allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm
          c origin v sample keep fixed) g) = pull Z := by
    rw [F.realPolynomialSymbolHom_weightedAdaptedRealChart b ω hF
      (fullTaggedVariableWeight J) (fun _ : {i // keep i} => 1)
      (integerSampledRealChart β)
      (allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm
        c origin v sample keep fixed) g, hZ]
    rfl
  rw [hactual, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
  simp only [pull, F.realSymbolHomogeneousPullbackHom_coord]
  rw [F.realGradedSymbolPolynomial_homogeneousPullback b ω hF
    (fullTaggedVariableWeight J) (fun _ : {i // keep i} => 1)
    (fun z => homogeneousComponent (fullTaggedVariableWeight J z) (integerSampledRealChart β z))
    (fun z => sampledTopPhase_coordinate_homogeneous
      (fullTaggedVariableWeight J z) (integerSampledRealChart β z)), eval₂_realChartSubstitute]
  exact history.terminal_mem_fast hfast _ (htop u)

theorem allocatedFrozen_terminal_mem_symbolPointwiseSubalgebra
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    {basisW : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ W.toSubmodule))}
    {liftW : (F.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] F.AssociatedGraded}
    (history : CertifiedFullChartFiniteHistory F b ω hF J W.toSubmodule basisW liftW
      Z Kinitial Utag poly N Bphase s)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (c : ∀ j, Utag j) (origin : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g = Z)
    (htop : ∀ u : {i // keep i} → ℝ,
      (fun z => MvPolynomial.eval u (homogeneousComponent (fullTaggedVariableWeight J z)
        (integerSampledRealChart
          (allocatedFrozenIntegerFullChart B Utag btag otag poly hm
            c origin v sample keep fixed) z))) ∈ history.K) :
    let β := allocatedFrozenIntegerFullChart B Utag btag otag poly hm
      c origin v sample keep fixed
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
      (fun _ : {i // keep i} => 1)
      (fun z => homogeneousComponent (fullTaggedVariableWeight J z) (integerSampledRealChart β z))
      (fun z => sampledTopPhase_coordinate_homogeneous
        (fullTaggedVariableWeight J z) (integerSampledRealChart β z))
    ((pull history.outer.1)⁻¹ *
      F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
        (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fun _ : {i // keep i} => 1) (integerSampledRealChart β)
          (allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm
            c origin v sample keep fixed) g) *
      (pull history.outer.2)⁻¹).coord ∈ realificationLieSubalgebra
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i // keep i} => 1) W) := by
  intro β pull
  apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF
    (fun _ : {i // keep i} => 1) W _).mpr
  exact history.allocatedFrozen_terminal_mem_fast B Utag btag otag poly hm hW
    c origin v sample keep fixed g hZ htop

end CertifiedFullChartFiniteHistory
end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedRecoveredTagTorusVariation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem unitCircle_dist_div_integer_parts {q : ℕ} (hq : 0 < q)
    (center r₀ r₁ : ℝ) (z₀ z₁ : ℤ)
    (hz : (((z₀ : ℝ) / q : ℝ) : UnitAddCircle) =
      (((z₁ : ℝ) / q : ℝ) : UnitAddCircle)) :
    dist (((center + r₀ + z₀) / q : ℝ) : UnitAddCircle)
      (((center + r₁ + z₁) / q : ℝ) : UnitAddCircle) ≤ |r₀ - r₁| / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [add_div, AddCircle.coe_add, hz, dist_add_right, dist_add_left]
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  calc
    _ ≤ ‖r₀ / (q : ℝ) - r₁ / q‖ := QuotientAddGroup.norm_mk_le_norm
    _ = |r₀ - r₁| / q := by rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hqR]

namespace VectorPolynomial

variable {m : ℕ} {X : Type*} {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem physicalGridFactorInput_dist_le_of_integer_remainders
    (q : ℕ) (hq : 0 < q) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (u v : X → ℝ) (center r₀ r₁ : ∀ j, J j → ℝ) (z₀ z₁ : ∀ j, J j → ℤ)
    (hu : ∀ j i, eval u (poly j) i = center j i + r₀ j i + (z₀ j i : ℝ))
    (hv : ∀ j i, eval v (poly j) i = center j i + r₁ j i + (z₁ j i : ℝ))
    (hz : ∀ j i, (((z₀ j i : ℝ) / q : ℝ) : UnitAddCircle) =
      (((z₁ j i : ℝ) / q : ℝ) : UnitAddCircle))
    {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ j i, |r₀ j i - r₁ j i| ≤ ε) :
    dist (physicalGridFactorInput q poly u) (physicalGridFactorInput q poly v) ≤ ε / q := by
  apply (dist_pi_le_iff (div_nonneg hε (Nat.cast_nonneg q))).mpr
  intro z
  change dist (((eval u (poly z.1) z.2 / q : ℝ) : UnitAddCircle))
    (((eval v (poly z.1) z.2 / q : ℝ) : UnitAddCircle)) ≤ _
  rw [hu, hv]
  exact (unitCircle_dist_div_integer_parts hq _ _ _ _ _ (hz z.1 z.2)).trans
    (div_le_div_of_nonneg_right (herr z.1 z.2) (Nat.cast_nonneg q))

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {G : Type*} [Fintype G] {I E : Fin m → Type*}
variable [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_remainder_at_site
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (x : LayerSamplerVariables G I n B → ℤ) (j : Fin m) (i : J j) :
    eval (fun z => (jointIntegerPhysicalSite x (a, v) z : ℝ)) (poly j) i =
      (c j).val i + mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
        (sample j).1 (sample j).2 (fun k => (x k : ℝ)) i +
      (MvPolynomial.eval x (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample
        (Sum.inr ⟨j, i⟩)) : ℝ) := by
  have hr := h.integerFullChart_remainder B U b hb o S hR hσ poly hm hp c a v sample read
    (fun k => (x k : ℝ)) j i
  rw [← eval_jointIntegerPhysicalSite_eq_frame a v, integerSampledRealChart_eval] at hr
  linarith

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_torus_dist
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (q : ℕ) (hq : 0 < q) (x y : LayerSamplerVariables G I n B → ℤ)
    (hxy : ∀ k, (x k : ZMod q) = (y k : ZMod q))
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ j i, |mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
        (sample j).1 (sample j).2 (fun k => (x k : ℝ)) i -
      mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
        (sample j).1 (sample j).2 (fun k => (y k : ℝ)) i| ≤ ε) :
    dist (physicalGridFactorInput q poly (fun z => (jointIntegerPhysicalSite x (a, v) z : ℝ)))
      (physicalGridFactorInput q poly (fun z => (jointIntegerPhysicalSite y (a, v) z : ℝ))) ≤ ε / q := by
  apply physicalGridFactorInput_dist_le_of_integer_remainders q hq poly
    (fun z => (jointIntegerPhysicalSite x (a, v) z : ℝ))
    (fun z => (jointIntegerPhysicalSite y (a, v) z : ℝ))
    (fun j => (c j).val)
    (fun j => mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
      (sample j).1 (sample j).2 (fun k => (x k : ℝ)))
    (fun j => mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
      (sample j).1 (sample j).2 (fun k => (y k : ℝ)))
    (fun j i => MvPolynomial.eval x
      (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample (Sum.inr ⟨j, i⟩)))
    (fun j i => MvPolynomial.eval y
      (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample (Sum.inr ⟨j, i⟩)))
    (h.integerFullChart_remainder_at_site B U b hb o S hR hσ poly hm hp c a v sample read x)
    (h.integerFullChart_remainder_at_site B U b hb o S hR hσ poly hm hp c a v sample read y)
    (fun j i => integerPolynomial_eval_addCircle_div_eq _ q x y hxy) hε herr

theorem AllocatedCenteredFramedRecoveredSampleAt.frozenIntegerFullChart_torus_dist
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬ keep i} → ℤ)
    (q : ℕ) (hq : 0 < q) (x y : {i // keep i} → ℤ)
    (hxy : ∀ k, (x k : ZMod q) = (y k : ZMod q))
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ j i, |mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
        (sample j).1 (sample j).2 (fun k => ((finiteSplitPoint keep x fixed k : ℤ) : ℝ)) i -
      mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
        (sample j).1 (sample j).2 (fun k => ((finiteSplitPoint keep y fixed k : ℤ) : ℝ)) i| ≤ ε) :
    dist (physicalGridFactorInput q poly (fun z => (integerSampledSpatial
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) x z : ℝ)))
      (physicalGridFactorInput q poly (fun z => (integerSampledSpatial
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) y z : ℝ))) ≤ ε / q := by
  rw [allocatedFrozenIntegerFullChart_spatial, allocatedFrozenIntegerFullChart_spatial]
  apply h.integerFullChart_torus_dist B U b hb o S hR hσ poly hm hp c a v sample read q hq
    (finiteSplitPoint keep x fixed) (finiteSplitPoint keep y fixed) _ hε herr
  intro k
  classical
  by_cases hk : keep k
  · simpa only [finiteSplitPoint, dite_eq_left hk] using hxy ⟨k, hk⟩
  · simp only [finiteSplitPoint, dite_eq_right hk]

end VectorPolynomial
end Erdos3

end

end OAI
end

