import Conjectures.Erdos.ProgressionsPort.G0167

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.ForecastLawRecoveredRationalCardinalityCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators NNReal Classical

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

noncomputable def forecastFrozenIntegerMixedValue
    (z : ∀ j, Fin (n j) → ℤ) (v : (Σ j, J j) → ℝ) :
    ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
  fun j => ((mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j)
    ((EuclideanSpace.equiv (J j) ℝ).symm (fun i => v ⟨j,i⟩))).1, z j)

private theorem taggedAmbient_lipschitz :
    LipschitzWith 1 (fun v : (Σ j, J j) → ℝ =>
      fun a : JetAmbientIndex (fun _ : Fin m => Unit) J => v ⟨a.1,a.2.2⟩) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr (fun a => dist_le_pi_dist v w ⟨a.1,a.2.2⟩)

theorem forecastFrozenIntegerMixedValue_lipschitz
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (z : ∀ j, Fin (n j) → ℤ) :
    LipschitzWith (K * ∑ j, C j * Fintype.card (J j))
      (fun v => allocatedFullMixedSiteValue (R := R) U b
        (forecastFrozenIntegerMixedValue U b o z v)) := by
  have hf := (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR C hC K hK).comp
    (taggedAmbient_lipschitz (J := J))
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨j, i | i⟩
  · have h := (dist_le_pi_dist _ _ (⟨j, Sum.inl i⟩ : LayerSamplerAxis I n)).trans
      (hf.dist_le_mul v w)
    simpa only [Function.comp_apply, allocatedFullAmbientSiteCoordinates,
      allocatedFullMixedSiteValue, forecastFrozenIntegerMixedValue, Sum.elim_inl,
      mul_one] using h
  · change dist ((z j i : ℝ) / _ / _) ((z j i : ℝ) / _ / _) ≤ _
    simp only [dist_self]
    positivity

theorem forecastFrozenIntegerActiveCoordinates_lipschitz
    (inactive : LayerSamplerAxis I n → Prop)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (z : ∀ j, Fin (n j) → ℤ) :
    LipschitzWith (K * ∑ j, C j * Fintype.card (J j))
      (fun v => forecastNormalizedActiveCoordinates inactive
        (allocatedFullMixedSiteValue (R := R) U b
          (forecastFrozenIntegerMixedValue U b o z v))) := by
  simpa only [one_mul, Function.comp_def] using (forecastNormalizedActiveCoordinates_lipschitz inactive).comp
    (forecastFrozenIntegerMixedValue_lipschitz U b o hR C hC K hK z)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

noncomputable def forecastRecoveredIntegerLabels (β : (Σ j, J j) → ℤ) :
    ∀ j, Fin (n j) ⊕ Eout j → ℤ :=
  fun j => standardLatticeCoordinates (euclideanSubspace (U j)) (bW j) (basis j) (hb j)
    (fun i => β ⟨j,i⟩)

noncomputable def forecastLawRecoveredRationalFactor
    (r : X → ZMod N) (β : (Σ j, J j) → ℤ) : ℝ :=
  rationalInactiveForecast law active
    (forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
    Y N volume
    (fun a _ => forecastRecoveredIntegerLabels U basis hb bW β (selected a).1
      (Sum.inl (selected a).2))
    (forecastCongruenceOutput short r
      (fun j i => (forecastRecoveredIntegerLabels U basis hb bW β j i : ZMod N)))

noncomputable def forecastLawRecoveredKernel
    (v : X → ℝ) (r : X → ZMod N) (β : (Σ j, J j) → ℤ)
    (y : (Σ j, J j) → ℝ) : ℝ :=
  density (forecastNormalizedSpatialCoordinates base physicalN τ v,
    forecastNormalizedActiveCoordinates short
      (allocatedFullMixedSiteValue (R := R) U basis
        (forecastFrozenIntegerMixedValue U basis o
          (fun j i => forecastRecoveredIntegerLabels U basis hb bW β j (Sum.inl i)) y))) *
    forecastLawRecoveredRationalFactor B U basis S law selected sample x active Y N volume hb bW r β

local notation "rat" => forecastLawRecoveredRationalFactor B U basis S law selected sample x
  active Y N volume hb bW
local notation "kernel" => forecastLawRecoveredKernel B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW

theorem forecastLawRecoveredRationalFactor_nonneg (hV : 0 ≤ volume)
    (r : X → ZMod N) (β : (Σ j, J j) → ℤ) : 0 ≤ rat r β :=
  rationalInactiveForecast_nonneg _ _ _ _ N hV _ _

theorem forecastLawRecoveredKernel_mem_Icc
    {Dcap Rcap : ℝ≥0} (hdensity : ∀ y, density y ∈ Set.Icc (0 : ℝ) Dcap)
    (hV : 0 ≤ volume) (hcap : ∀ r β, rat r β ≤ Rcap)
    (v : X → ℝ) (r : X → ZMod N) (β : (Σ j, J j) → ℤ)
    (y : (Σ j, J j) → ℝ) :
    kernel v r β y ∈ Set.Icc (0 : ℝ) (Dcap * Rcap : ℝ≥0) := by
  exact ⟨mul_nonneg (hdensity _).1
    (forecastLawRecoveredRationalFactor_nonneg B U basis S law selected sample x active Y N
      volume hb bW hV r β),
    mul_le_mul (hdensity _).2 (hcap r β)
      (forecastLawRecoveredRationalFactor_nonneg B U basis S law selected sample x active Y N
        volume hb bW hV r β) Dcap.coe_nonneg⟩

theorem forecastLawRecoveredKernel_lift_lipschitz
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {Dlip Rcap : ℝ≥0} (hdensity : LipschitzWith Dlip density)
    (hcap : ∀ r β, |rat r β| ≤ Rcap)
    (v : X → ℝ) (r : X → ZMod N) (β : (Σ j, J j) → ℤ) :
    LipschitzWith (Rcap * (Dlip * (K * ∑ j, C j * Fintype.card (J j))))
      (kernel v r β) := by
  have hc := forecastFrozenIntegerActiveCoordinates_lipschitz U basis o short hR C hC K hK
    (fun j i => forecastRecoveredIntegerLabels U basis hb bW β j (Sum.inl i))
  have hpair := (LipschitzWith.const (forecastNormalizedSpatialCoordinates base physicalN τ v)).prodMk hc
  have hd := hdensity.comp hpair
  apply LipschitzWith.of_dist_le_mul
  intro y z
  change |density _ * rat r β - density _ * rat r β| ≤ _
  rw [← sub_mul, abs_mul, mul_comm]
  calc
    _ ≤ (Rcap : ℝ) * |density _ - density _| :=
      mul_le_mul_of_nonneg_right (hcap r β) (abs_nonneg _)
    _ ≤ (Rcap : ℝ) * ((Dlip * (K * ∑ j, C j * Fintype.card (J j)) : ℝ≥0) * dist y z) := by
      apply mul_le_mul_of_nonneg_left _ Rcap.coe_nonneg
      simpa only [Function.comp_apply, zero_max, Real.dist_eq] using hd.dist_le_mul y z
    _ = _ := by simp only [NNReal.coe_mul]; ring

theorem forecastLawRecoveredKernel_spatial_lipschitz
    (hτ : 0 < τ) {Dlip Rcap : ℝ≥0} (hdensity : LipschitzWith Dlip density)
    (hcap : ∀ r β, |rat r β| ≤ Rcap)
    (r : X → ZMod N) (β : (Σ j, J j) → ℤ) (y : (Σ j, J j) → ℝ) :
    LipschitzWith (Rcap * (Dlip * ⟨8 / τ, by positivity⟩)) (fun v => kernel v r β y) := by
  have hc := forecastNormalizedSpatialCoordinates_lipschitz base physicalN hτ
  have hpair := hc.prodMk (LipschitzWith.const
    (forecastNormalizedActiveCoordinates short
      (allocatedFullMixedSiteValue (R := R) U basis
        (forecastFrozenIntegerMixedValue U basis o
          (fun j i => forecastRecoveredIntegerLabels U basis hb bW β j (Sum.inl i)) y))))
  have hd := hdensity.comp hpair
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change |density _ * rat r β - density _ * rat r β| ≤ _
  rw [← sub_mul, abs_mul, mul_comm]
  calc
    _ ≤ (Rcap : ℝ) * |density _ - density _| :=
      mul_le_mul_of_nonneg_right (hcap r β) (abs_nonneg _)
    _ ≤ (Rcap : ℝ) * ((Dlip * ⟨8 / τ, by positivity⟩ : ℝ≥0) * dist v w) := by
      apply mul_le_mul_of_nonneg_left _ Rcap.coe_nonneg
      simpa only [Function.comp_apply, max_eq_left (show (0 : ℝ≥0) ≤ ⟨8 / τ, by positivity⟩ from bot_le), Real.dist_eq] using hd.dist_le_mul v w
    _ = _ := by simp only [NNReal.coe_mul]; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "labels" => forecastRecoveredIntegerLabels U basis hb bW
local notation "rat" => forecastLawRecoveredRationalFactor B U basis S law selected sample x
  active Y N volume hb bW
local notation "kernel" => forecastLawRecoveredKernel B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW

theorem forecastLawRecoveredRationalFactor_eq_of_labels
    (β γ : (Σ j, J j) → ℤ)
    (htrans : ∀ j i, labels β j (Sum.inl i) = labels γ j (Sum.inl i))
    (hres : ∀ j i, (labels β j i : ZMod N) = (labels γ j i : ZMod N))
    (r : X → ZMod N) : rat r β = rat r γ := by
  have hg : (fun a (_ : (Finset.univ : Finset (Finset Empty))) =>
      labels β (selected a).1 (Sum.inl (selected a).2)) =
      (fun a (_ : (Finset.univ : Finset (Finset Empty))) =>
        labels γ (selected a).1 (Sum.inl (selected a).2)) := by
    funext a t
    exact htrans (selected a).1 (selected a).2
  have hr : (fun j i => (labels β j i : ZMod N)) =
      (fun j i => (labels γ j i : ZMod N)) := by
    funext j i
    exact hres j i
  unfold forecastLawRecoveredRationalFactor
  rw [hg, hr]

theorem forecastLawRecoveredKernel_eq_of_labels
    (β γ : (Σ j, J j) → ℤ)
    (htrans : ∀ j i, labels β j (Sum.inl i) = labels γ j (Sum.inl i))
    (hres : ∀ j i, (labels β j i : ZMod N) = (labels γ j i : ZMod N))
    (v : X → ℝ) (r : X → ZMod N) : kernel v r β = kernel v r γ := by
  have hz : (fun j i => labels β j (Sum.inl i)) =
      (fun j i => labels γ j (Sum.inl i)) := by
    funext j i
    exact htrans j i
  funext y
  unfold forecastLawRecoveredKernel
  rw [hz, forecastLawRecoveredRationalFactor_eq_of_labels B U basis S law selected sample x
    active Y N volume hb bW β γ htrans hres r]

theorem forecastLawRecoveredKernel_recovered_invariant {d d' : ℕ}
    (e : Fin d ≃ Σ j, J j) (M : Fin d → Fin d' → ℤ)
    (hcol : ∀ j a, (standardEuclideanPoint (J j)
      (fun i => M (e.symm ⟨j,i⟩) a)).val ∈ euclideanSubspace (U j))
    (hdiv : ∀ i a, (N : ℤ) ∣ M i a)
    (v : X → ℝ) (r : X → ZMod N) (β : (Σ j, J j) → ℤ) (k : Fin d' → ℤ) :
    kernel v r (recoveredLayeredIntegerLift e M β k) = kernel v r β := by
  apply forecastLawRecoveredKernel_eq_of_labels B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW
  · intro j i
    exact congrFun (recoveredIntegerTransverse_layer_matrix U bW basis hb e M hcol β k j) i
  · intro j i
    exact congrFun (standardLatticeCoordinates_layer_matrix_residue U bW basis hb e M N
      hdiv β k j) i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "kernel" => forecastLawRecoveredKernel B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW
local notation "labels" => forecastRecoveredIntegerLabels U basis hb bW
local notation "mixed" => forecastFrozenIntegerMixedValue U basis o

theorem forecastLawDensityPhysicalDeckSource_eq_recoveredKernel
    (u : X → ℤ) (β : (Σ j, J j) → ℤ) (y : (Σ j, J j) → ℝ) :
    forecastLawDensityPhysicalDeckSource B U basis S law density selected sample x active Y N volume
      base physicalN τ u
      (mixed (fun j i => labels β j (Sum.inl i)) y)
      (fun j i => labels β j (Sum.inr i)) =
      (kernel (fun i => (u i : ℝ) / physicalN i) (fun i => (u i : ZMod N)) β y : ℂ) := by
  unfold forecastLawDensityPhysicalDeckSource forecastLawRecoveredKernel
  rw [Complex.ofReal_mul]
  apply congrArg₂ (fun v w : ℝ => (v : ℂ) * (w : ℂ))
  · apply congrArg density
    apply Prod.ext
    · funext a
      exact (forecastNormalizedSpatialCoordinates_eval base u physicalN τ a).symm
    · rfl
  · unfold forecastLawRecoveredRationalFactor
    apply congrArg (rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
      Y N volume (fun a _ => labels β (selected a).1 (Sum.inl (selected a).2)))
    rw [forecastCongruenceOutput_intCast]
    apply congrArg (forecastCongruenceOutput short (fun i => (u i : ZMod N)))
    funext j i
    cases i <;> rfl

omit [Fintype X] in
theorem forecastRecoveredPhysicalDeck
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ)
    (β : (Σ j, J j) → ℤ) (y : (Σ j, J j) → ℝ)
    (hpoint : ∀ j i, y ⟨j,i⟩ + (β ⟨j,i⟩ : ℝ) =
      eval (fun i => (u i : ℝ)) (poly j) i) (j : Fin m) :
    normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
        (orthonormalMixedChart (o j)
          (forecastFrozenIntegerMixedValue U basis o
            (fun j i => forecastRecoveredIntegerLabels U basis hb bW β j (Sum.inl i)) y j)) +
        ((bW j).equivFun.symm
          (fun i => forecastRecoveredIntegerLabels U basis hb bW β j (Sum.inr i))).val =
      physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j := by
  let v : EuclideanSpace ℝ (J j) :=
    (EuclideanSpace.equiv (J j) ℝ).symm (fun i => y ⟨j,i⟩)
  have hv : v + (standardEuclideanPoint (J j) (fun i => β ⟨j,i⟩)).val =
      (physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j).val := by
    ext i
    rw [physicalEuclideanSitePoint_apply]
    exact hpoint j i
  have hm : v + (standardEuclideanPoint (J j) (fun i => β ⟨j,i⟩)).val ∈
      euclideanSubspace (U j) := by
    rw [hv]
    exact (physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j).property
  change normalizedLatticeRepresentative _ _ _
      (orthonormalMixedChart (o j)
        (recoveredMixedCoordinates (euclideanSubspace (U j)) (bW j) (basis j) (hb j)
          (o j) v (fun i => β ⟨j,i⟩))) +
      ((bW j).equivFun.symm
        (recoveredIntegerDeck (euclideanSubspace (U j)) (bW j) (basis j) (hb j)
          (fun i => β ⟨j,i⟩))).val = _
  rw [recoveredMixedCoordinates_deck _ _ _ _ _ _ _ hm]
  apply Subtype.ext
  exact hv

omit [Fintype X] in
theorem forecastRecoveredPhysicalPoint
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ)
    (β : (Σ j, J j) → ℤ) (y : (Σ j, J j) → ℝ)
    (hpoint : ∀ j i, y ⟨j,i⟩ + (β ⟨j,i⟩ : ℝ) =
      eval (fun i => (u i : ℝ)) (poly j) i) (j : Fin m) :
    normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
        (orthonormalMixedChart (o j)
          (forecastFrozenIntegerMixedValue U basis o
            (fun j i => forecastRecoveredIntegerLabels U basis hb bW β j (Sum.inl i)) y j)) =
      (EuclideanSpace.equiv (J j) ℝ).symm (fun i => y ⟨j,i⟩) := by
  let v : EuclideanSpace ℝ (J j) :=
    (EuclideanSpace.equiv (J j) ℝ).symm (fun i => y ⟨j,i⟩)
  have hv : v + (standardEuclideanPoint (J j) (fun i => β ⟨j,i⟩)).val =
      (physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j).val := by
    ext i
    rw [physicalEuclideanSitePoint_apply]
    exact hpoint j i
  have hm : v + (standardEuclideanPoint (J j) (fun i => β ⟨j,i⟩)).val ∈
      euclideanSubspace (U j) := by
    rw [hv]
    exact (physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j).property
  exact recoveredMixedCoordinates_point (euclideanSubspace (U j)) (bW j) (basis j) (hb j)
    (o j) v (fun i => β ⟨j,i⟩) hm

theorem forecastLawDensityPhysicalTarget_eq_recoveredKernel
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ)
    (β : (Σ j, J j) → ℤ) (y : (Σ j, J j) → ℝ)
    (hpoint : ∀ j i, y ⟨j,i⟩ + (β ⟨j,i⟩ : ℝ) = eval (fun i => (u i : ℝ)) (poly j) i)
    (hquarter : ∀ a, |y a| ≤ 1 / 4) :
    forecastLawDensityPhysicalTarget B U basis S law density selected sample x active Y N volume
      base physicalN τ o hb bW poly hpoly u =
      (kernel (fun i => (u i : ℝ) / physicalN i) (fun i => (u i : ZMod N)) β y : ℂ) := by
  let w := mixed (fun j i => labels β j (Sum.inl i)) y
  let deck := fun j i => labels β j (Sum.inr i)
  have hdeck := forecastRecoveredPhysicalDeck U basis o hb bW poly hpoly u β y hpoint
  have hsmall (j : Fin m) (i : J j) :
      |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
        (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4 := by
    have hp := forecastRecoveredPhysicalPoint U basis o hb bW poly hpoly u β y hpoint j
    change |normalizedLatticePoint _ _ _ i| ≤ _
    rw [hp]
    exact hquarter ⟨j, i⟩
  exact (forecastLawDensityPhysicalTarget_integer_deck B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW poly hpoly u w deck hdeck hsmall).trans
      (forecastLawDensityPhysicalDeckSource_eq_recoveredKernel B U basis S law density selected
        sample x active Y N volume base physicalN τ o hb bW u β y)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rat" => forecastLawRecoveredRationalFactor B U basis S law selected sample x
  active Y N volume hb bW

theorem forecastLawRecoveredRationalFactor_le_of_decay
    {Icap C P : ℝ} (hV : 0 ≤ volume) (hC : 0 ≤ C)
    (hgrid : ∀ z : A → ℤ,
      volume * law.fiberMean
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        (fun a _ => z a) (fun _ => 1) ≤ Icap)
    (hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun t j => (Y i t j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P))
    (r : X → ZMod N) (β : (Σ j, J j) → ℤ) :
    rat r β ≤ Icap * (1 + C) := by
  let z : A → ℤ := fun a => forecastRecoveredIntegerLabels U basis hb bW β
    (selected a).1 (Sum.inl (selected a).2)
  exact (rationalInactiveForecast_cap law active
    (forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
    Y N hV hC hP hdecay (fun a _ => z a) _).trans
      (mul_le_mul_of_nonneg_right (hgrid z) (add_nonneg zero_le_one hC))

theorem forecastLawRecoveredRationalFactor_abs_le_of_decay
    {Icap C P : ℝ} (hV : 0 ≤ volume) (hC : 0 ≤ C)
    (hgrid : ∀ z : A → ℤ,
      volume * law.fiberMean
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        (fun a _ => z a) (fun _ => 1) ≤ Icap)
    (hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun t j => (Y i t j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P))
    (r : X → ZMod N) (β : (Σ j, J j) → ℤ) :
    |rat r β| ≤ Icap * (1 + C) := by
  rw [abs_of_nonneg (forecastLawRecoveredRationalFactor_nonneg B U basis S law selected sample x
    active Y N volume hb bW hV r β)]
  exact forecastLawRecoveredRationalFactor_le_of_decay B U basis S law selected sample x
    active Y N volume hb bW hV hC hgrid hP hdecay r β

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rat" => forecastLawRecoveredRationalFactor B U basis S law selected sample x
  active Y N volume hb bW

theorem forecastLawRecoveredRationalFactor_le_exp_of_grid_modulus
    {Pgrid Pmod : ℝ} (hV : 0 ≤ volume)
    (hgrid : ∀ z : A → ℤ,
      volume * law.fiberMean
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        (fun a _ => z a) (fun _ => 1) ≤ Real.exp Pgrid)
    (hN : (N : ℝ) ≤ Real.exp Pmod)
    (r : X → ZMod N) (β : (Σ j, J j) → ℤ) :
    rat r β ≤ Real.exp (Pgrid + (Fintype.card Out : ℝ) * Pmod) := by
  have hgridAll (z : A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) :
      volume * law.fiberMean
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        z (fun _ => 1) ≤ Real.exp Pgrid := by
    have hz : z = (fun a _ => z a ⟨∅, Finset.mem_univ _⟩) := by
      funext a row
      exact congrArg (z a) (Subsingleton.elim _ _)
    rw [hz]
    exact hgrid (fun a => z a ⟨∅, Finset.mem_univ _⟩)
  exact rationalInactiveForecast_le_exp_of_grid_modulus law active
    (forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
    Y N hV hgridAll hN _ _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastLawCenteredRecoveredKernel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rat" => forecastLawRecoveredRationalFactor B U basis S law selected sample x
  active Y N volume hb bW
local notation "kernel" => forecastLawRecoveredKernel B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW

variable {d : ℕ} (e : Fin d ≃ Σ j, J j) (c : (Σ j, J j) → ℝ)

private theorem centeredTagCoordinates_lipschitz :
    LipschitzWith 1 (fun y : Fin d → ℝ => fun a => y (e.symm a) + c a) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro a
  simpa only [dist_add_right] using dist_le_pi_dist y z (e.symm a)

private def centeredTagPullback (f : ((Σ j, J j) → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun y => f (fun a => y (e.symm a) + c a)

private theorem centeredTagPullback_lipschitz {L : ℝ≥0}
    {f : ((Σ j, J j) → ℝ) → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith L (centeredTagPullback e c f) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  exact (hf.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul] using
        (centeredTagCoordinates_lipschitz e c).dist_le_mul y z) L.coe_nonneg)

noncomputable def forecastLawCenteredRecoveredKernel
    (v : X → ℝ) (r : X → ZMod N) (β : Fin d → ℤ) (y : Fin d → ℝ) : ℝ :=
  centeredTagPullback e c (kernel v r (fun a => β (e.symm a))) y

local notation "centered" => forecastLawCenteredRecoveredKernel B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW e c

theorem forecastLawCenteredRecoveredKernel_lift_lipschitz
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {Dlip Rcap : ℝ≥0} (hdensity : LipschitzWith Dlip density)
    (hcap : ∀ r β, |rat r β| ≤ Rcap)
    (v : X → ℝ) (r : X → ZMod N) (β : Fin d → ℤ) :
    LipschitzWith (Rcap * (Dlip * (K * ∑ j, C j * Fintype.card (J j))))
      (centered v r β) := by
  exact centeredTagPullback_lipschitz e c
    (forecastLawRecoveredKernel_lift_lipschitz B U basis S law density selected sample x
      active Y N volume base physicalN τ o hb bW hR C hC K hK hdensity hcap v r
      (fun a => β (e.symm a)))

theorem forecastLawCenteredRecoveredKernel_spatial_lipschitz
    (hτ : 0 < τ) {Dlip Rcap : ℝ≥0} (hdensity : LipschitzWith Dlip density)
    (hcap : ∀ r β, |rat r β| ≤ Rcap)
    (r : X → ZMod N) (β : Fin d → ℤ) (y : Fin d → ℝ) :
    LipschitzWith (Rcap * (Dlip * ⟨8 / τ, by positivity⟩))
      (fun v => centered v r β y) :=
  forecastLawRecoveredKernel_spatial_lipschitz B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW hτ hdensity hcap r
    (fun a => β (e.symm a)) (fun a => y (e.symm a) + c a)

theorem forecastLawCenteredRecoveredKernel_mem_Icc
    {Dcap Rcap : ℝ≥0} (hdensity : ∀ y, density y ∈ Set.Icc (0 : ℝ) Dcap)
    (hV : 0 ≤ volume) (hcap : ∀ r β, rat r β ≤ Rcap)
    (v : X → ℝ) (r : X → ZMod N) (β : Fin d → ℤ) (y : Fin d → ℝ) :
    centered v r β y ∈ Set.Icc (0 : ℝ) (Dcap * Rcap : ℝ≥0) :=
  forecastLawRecoveredKernel_mem_Icc B U basis S law density selected sample x active Y N volume
    base physicalN τ o hb bW hdensity hV hcap v r
    (fun a => β (e.symm a)) (fun a => y (e.symm a) + c a)

theorem forecastLawCenteredRecoveredKernel_recovered_invariant {d' : ℕ}
    (M : Fin d → Fin d' → ℤ)
    (hcol : ∀ j a, (standardEuclideanPoint (J j)
      (fun i => M (e.symm ⟨j,i⟩) a)).val ∈ euclideanSubspace (U j))
    (hdiv : ∀ i a, (N : ℤ) ∣ M i a)
    (v : X → ℝ) (r : X → ZMod N) (β : Fin d → ℤ) (k : Fin d' → ℤ) :
    centered v r (recoveredIntegerLift M β k) = centered v r β := by
  have heq : (fun a => recoveredIntegerLift M β k (e.symm a)) =
      recoveredLayeredIntegerLift e M (fun a => β (e.symm a)) k := by
    funext a
    change recoveredIntegerLift M β k (e.symm a) =
      recoveredIntegerLift M (fun i => β (e.symm (e i))) k (e.symm a)
    have hb : (fun i => β (e.symm (e i))) = β := by
      funext i
      rw [e.symm_apply_apply]
    rw [hb]
  unfold forecastLawCenteredRecoveredKernel
  rw [heq, forecastLawRecoveredKernel_recovered_invariant B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW e M hcol hdiv]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalLocalFiniteFreezing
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

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : F.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (candidate : AllocatedExternalLocalCandidate C D F φ marked)

noncomputable def freezingNativeOrbit :
    (D.filtration.realification.adaptedPolynomialFiltration (fun _ : C.Variables => 1)).Group :=
  D.filtration.realification.polynomialOrbitCoordinates (fun _ : C.Variables => 1) candidate.orbit

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in

theorem freezingNativeOrbit_value (u : C.Variables → ℤ) :
    (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom
      (fun _ : C.Variables => 1) (fun i => (u i : ℝ)) (C.freezingNativeOrbit candidate)) : D.Space) =
      candidate.value u := by
  rw [freezingNativeOrbit, D.filtration.nativeFrozenMarkedOrbitCoordinates_realValue,
    polynomialOrbitRealEval_integer]
  rfl

noncomputable def freezingOriginalValue
    (tests : (X → ℤ) → D.Niltest (fun _ : C.Variables => 1)) (u : C.Variables → ℤ) : ℂ :=
  (tests (C.physical u)).observable (QuotientGroup.mk
    (D.filtration.adaptedPolynomialRealValueHom (fun _ : C.Variables => 1)
      (fun i => (u i : ℝ)) (C.freezingNativeOrbit candidate)))

@[simp] theorem freezingOriginalValue_eq
    (tests : (X → ℤ) → D.Niltest (fun _ : C.Variables => 1)) (u : C.Variables → ℤ) :
    C.freezingOriginalValue candidate tests u =
      (tests (C.physical u)).observable (candidate.value u) := by
  unfold freezingOriginalValue
  rw [C.freezingNativeOrbit_value candidate]

variable (sectionMap : M →ₗ[ℚ] L)
    (hsectionLayer : ∀ j, ∀ y ∈ F.layer j, sectionMap y ∈ D.filtration.layer j)
    (EF RF : (F.realification.adaptedPolynomialFiltration (fun _ : C.Variables => 1)).Group)
    (middle : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : C.Variables => 1)).Group)

noncomputable def freezingFrozenValue
    (tests : (X → ℤ) → D.Niltest (fun _ : C.Variables => 1))
    (left right : D.RealGroup) (u : C.Variables → ℤ) : ℂ :=
  (tests (C.physical u)).markedFrozenValue F (fun _ : C.Variables => 1)
    sectionMap hsectionLayer EF RF middle left right u

theorem finiteFreezing_of_selection
    {Left Right : Type*} (Q modulus : ℕ) (hQ : 0 < Q) (hmodulus : 0 < modulus)
    (left : Left → D.RealGroup) (right : Right → D.RealGroup)
    (tests : (X → ℤ) → D.Niltest (fun _ : C.Variables => 1)) (weight : (X → ℤ) → ℂ)
    {budget Bweight Lip ε τ θ Sscore : ℝ}
    (hQbound : (Q : ℝ) ≤ max 1 budget) (hmodulusBound : (modulus : ℝ) ≤ budget)
    (htwo : ∀ i, 2 ≤ C.slice.length i)
    (hlong : ∀ i, 2 * budget * max 1 budget ≤ (C.slice.length i : ℝ))
    {densityCost : ℝ}
    (hsourceDense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      densityCost C.slice.integerPoints)
    (hθ : 0 < θ) (herr : 0 ≤ Bweight * (Lip * ε))
    (hscore : Sscore ≤ candidate.score (fun x value => (tests x).observable value) weight)
    (hselect :
      (∀ i, 0 < C.slice.length i) →
      (∀ i v, v < C.slice.length i →
        |((C.slice.start i : ℤ) : ℝ) + C.step * v| ≤ (A.sides i.val : ℝ)) →
      (∀ i, (C.step : ℝ) * C.slice.length i ≤ 2 * (A.sides i.val : ℝ)) →
      (∀ i, 2 * (modulus : ℝ) ≤ (1 / (Q : ℝ)) * C.slice.length i) →
      (Sscore ≤ 𝔼 x : (∀ i, Fin (C.slice.length i)),
        (weight (C.physical (affineParentIntegerPoint C.slice.length
            (fun i => (C.slice.start i : ℤ)) C.step x)) *
          C.freezingOriginalValue candidate tests (affineParentIntegerPoint C.slice.length
            (fun i => (C.slice.start i : ℤ)) C.step x)).re) →
      ∃ T : ResidueBoxSlice C.slice.length modulus, (∀ i, 0 < T.length i) ∧
        (∀ i, θ * C.slice.length i /
          (4 * modulus * Q * (Fintype.card C.Variables + 1 : ℝ)) ≤ T.length i) ∧
        ∃ i j,
          (∀ x : ∀ k, Fin (T.length k),
            ‖C.freezingOriginalValue candidate tests
                (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x) -
              C.freezingFrozenValue sectionMap hsectionLayer EF RF middle tests (left i) (right j)
                (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)‖ ≤ Lip * ε) ∧
          (∀ x : ∀ k, Fin (T.length k),
            ‖weight (C.physical (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)) *
                C.freezingOriginalValue candidate tests
                  (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x) -
              weight (C.physical (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)) *
                C.freezingFrozenValue sectionMap hsectionLayer EF RF middle tests (left i) (right j)
                  (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)‖ ≤ Bweight * (Lip * ε)) ∧
          τ < 𝔼 x : (∀ k, Fin (T.length k)),
            (weight (C.physical (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)) *
              C.freezingFrozenValue sectionMap hsectionLayer EF RF middle tests (left i) (right j)
                (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)).re) :
    ∃ slice : ResidueBoxSlice (fun i : C.Variables => A.sides i.val) (C.step * modulus),
      IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
        (densityCost + Real.log ((4 * modulus * Q * (Fintype.card C.Variables + 1 : ℝ)) / θ))
        slice.integerPoints ∧
      slice.integerPoints ⊆ C.slice.integerPoints ∧
      ∃ i j,
        (∀ u ∈ slice.integerPoints,
          ‖(tests (C.physical u)).observable (candidate.value u) -
            C.freezingFrozenValue sectionMap hsectionLayer EF RF middle tests (left i) (right j) u‖ ≤ Lip * ε) ∧
        (∀ u ∈ slice.integerPoints,
          ‖weight (C.physical u) * (tests (C.physical u)).observable (candidate.value u) -
            weight (C.physical u) *
              C.freezingFrozenValue sectionMap hsectionLayer EF RF middle tests (left i) (right j) u‖ ≤
            Bweight * (Lip * ε)) ∧
        τ < (𝔼 u ∈ slice.integerPoints, weight (C.physical u) *
          C.freezingFrozenValue sectionMap hsectionLayer EF RF middle tests (left i) (right j) u).re ∧
        τ - Bweight * (Lip * ε) ≤
          (𝔼 u ∈ slice.integerPoints, weight (C.physical u) *
            (tests (C.physical u)).observable (candidate.value u)).re := by
  have hparent (i) (v : ℕ) (hv : v < C.slice.length i) :
      |((C.slice.start i : ℤ) : ℝ) + C.step * v| ≤ (A.sides i.val : ℝ) := by
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (C.slice.inside i v hv).le
  have hwidth (i) : (C.step : ℝ) * C.slice.length i ≤ 2 * (A.sides i.val : ℝ) := by
    exact_mod_cast C.slice.stride_mul_length_le_twice i (htwo i)
  have hlarge (i) : 2 * (modulus : ℝ) ≤ (1 / (Q : ℝ)) * C.slice.length i := by
    have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    have hmnonneg : (0 : ℝ) ≤ modulus := Nat.cast_nonneg _
    have hBnonneg : 0 ≤ budget := hmnonneg.trans hmodulusBound
    have hprod : (2 * (modulus : ℝ)) * Q ≤ (C.slice.length i : ℝ) := by
      calc
        _ ≤ (2 * budget) * max 1 budget :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmodulusBound (by norm_num)) hQbound
            (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hBnonneg)
        _ ≤ _ := hlong i
    have hdiv := (le_div_iff₀ hQpos).mpr hprod
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm (C.slice.length i : ℝ)] using hdiv
  have hindexed : Sscore ≤ 𝔼 x : (∀ i, Fin (C.slice.length i)),
      (weight (C.physical (affineParentIntegerPoint C.slice.length
          (fun i => (C.slice.start i : ℤ)) C.step x)) *
        C.freezingOriginalValue candidate tests (affineParentIntegerPoint C.slice.length
          (fun i => (C.slice.start i : ℤ)) C.step x)).re := by
    rw [AllocatedExternalLocalCandidate.score, C.slice.expect_integerPoints C.step_pos,
      Complex.re_expect] at hscore
    have hpoint (x : ∀ i, Fin (C.slice.length i)) :
        affineParentIntegerPoint C.slice.length (fun i => (C.slice.start i : ℤ)) C.step x =
          C.slice.integerPoint x := by
      funext i
      simp only [affineParentIntegerPoint, ResidueBoxSlice.integerPoint,
        ResidueBoxSlice.point, Nat.cast_add, Nat.cast_mul]
    simpa only [C.freezingOriginalValue_eq candidate tests, hpoint] using hscore
  obtain ⟨T, hTlen, hTlong, i, j, herror, hweighted, hfrozen⟩ :=
    hselect (C.slice.length_pos_of_dense hsourceDense) hparent hwidth hlarge hindexed
  have hdenom : (0 : ℝ) < 4 * modulus * Q * (Fintype.card C.Variables + 1) := by
    have hmpos : (0 : ℝ) < modulus := Nat.cast_pos.mpr hmodulus
    have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    positivity
  refine ⟨C.slice.composeSlice T,
    C.slice.composeSlice_isDenseCommonStrideBox_of_fraction T C.step_pos hmodulus hsourceDense
      hθ hdenom hTlong,
    C.slice.composeSlice_integerPoints_subset T, i, j, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [C.slice.composeSlice_integerPoints_eq_affine_image T] at hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    simpa only [C.freezingOriginalValue_eq candidate tests] using herror x
  · intro u hu
    rw [C.slice.composeSlice_integerPoints_eq_affine_image T] at hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    simpa only [C.freezingOriginalValue_eq candidate tests] using hweighted x
  · rw [C.slice.expect_composeSlice_integerPoints T C.step_pos hmodulus, Complex.re_expect]
    exact hfrozen
  · rw [C.slice.expect_composeSlice_integerPoints T C.step_pos hmodulus, Complex.re_expect]
    let orig := fun x : ∀ k, Fin (T.length k) =>
      weight (C.physical (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)) *
        C.freezingOriginalValue candidate tests
          (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)
    let froz := fun x : ∀ k, Fin (T.length k) =>
      weight (C.physical (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)) *
        C.freezingFrozenValue sectionMap hsectionLayer EF RF middle tests (left i) (right j)
          (T.affineIntegerPoint (fun k => (C.slice.start k : ℤ)) C.step x)
    have he := complex_expect_error_le Finset.univ froz orig herr (by
      intro x _
      simpa only [norm_sub_rev] using hweighted x)
    have hre := (Complex.re_le_norm _).trans he
    rw [Complex.sub_re, Complex.re_expect, Complex.re_expect] at hre
    have hmean : τ - Bweight * (Lip * ε) ≤ 𝔼 x, (orig x).re := by
      change τ < 𝔼 x, (froz x).re at hfrozen
      linarith
    simpa only [orig, C.freezingOriginalValue_eq candidate tests] using hmean

end AllocatedExternalLocalChart
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalLocalGlobalMarkedCandidate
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

namespace AllocatedExternalLocalCandidate
variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d f nD nF : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (orbit : Dref.filtration.realification.PolynomialOrbit (fun _ : C.Variables => 1))

noncomputable def ofRefilteredIncludedMark
    (hincluded : ∀ u ∈ C.slice.integerPoints,
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
        (realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u orbit)) =
      realificationMap (hnil := Fref.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot)
        (Fmark.filtration.gradedRefiltrationSubalgebra
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).incl
        (Fref.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          (C.chartValues u) markedMiddle)) :
    AllocatedExternalLocalCandidate C Dref Fref.filtration
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle where
  orbit := orbit
  mark_on_slice u hu := by
    apply realificationMap_incl_injective (hnil := Fmark.filtration.lowerCentralSeries_eq_bot)
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    rw [← D.refiltered_mark_realification_commutes Fmark φ hφ W Dref Fref]
    exact hincluded u hu

noncomputable def ofNativeRefilteredMiddle
    (nativeMiddle : (D.filtration.realification.adaptedPolynomialFiltration
      (fun _ : C.Variables => 1)).Group)
    (nativeMark : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fun _ : C.Variables => 1)).Group)
    (hprojection : D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ => 1) nativeMiddle = nativeMark)
    (hinclusion : ∀ u ∈ C.slice.integerPoints,
      realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot)
        (D.filtration.gradedRefiltrationSubalgebra W).incl
        (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u orbit) =
      D.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ)) nativeMiddle)
    (hmarked : ∀ u ∈ C.slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ)) nativeMark =
      realificationMap (hnil := Fref.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot)
        (Fmark.filtration.gradedRefiltrationSubalgebra
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).incl
        (Fref.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          (C.chartValues u) markedMiddle)) :
    AllocatedExternalLocalCandidate C Dref Fref.filtration
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle :=
  ofRefilteredIncludedMark C D Fmark φ hφ W Dref Fref markedMiddle orbit
    (fun point hpoint =>
      (congrArg (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ)
        (hinclusion point hpoint)).trans
      ((D.filtration.realPolynomialGroupMap_value Fmark.filtration φ hφ
        (fun _ => 1) nativeMiddle (fun index => (point index : ℝ))).symm.trans
      ((congrArg (Fmark.filtration.adaptedPolynomialRealValueHom
        (fun _ : C.Variables => 1) (fun index => (point index : ℝ))) hprojection).trans
        (hmarked point hpoint))))

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration.GlobalMarkedNativeFactors

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
    {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
    {w : σ → ℕ} {W : LieSubalgebra ℚ F.AssociatedGraded}
    {g : (F.realification.adaptedPolynomialFiltration w).Group}
    {E R : F.RealPolynomialSymbolGroup w}
    (A : GlobalMarkedNativeFactors F b ω hF w W g E R)
    (Fref : RationalFilteredNilmanifold (F.gradedRefiltrationSubalgebra W) s d)
    (hFref : Fref.filtration = F.gradedRefiltration W)

noncomputable def markedMiddleOn : Fref.filtration.realification.PolynomialOrbit w :=
  (F.gradedRefiltration W).realPolynomialOrbitChangeFiltration
    Fref.filtration hFref w A.markedMiddle

@[simp] theorem markedMiddleOn_log :
    (A.markedMiddleOn Fref hFref).log = A.markedMiddle.log := rfl

theorem markedMiddleOn_values (t : σ → ℝ) :
    realificationMap (hnil := Fref.filtration.lowerCentralSeries_eq_bot)
      (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
      (Fref.filtration.realification.polynomialOrbitRealEval w t
        (A.markedMiddleOn Fref hFref)) =
      F.adaptedPolynomialRealValueHom w t A.middle := by
  apply NilpotentLieBCHGroup.ext
  exact congrArg NilpotentLieBCHGroup.coord (A.middle_values t)

end Erdos3.NilpotentLieFiltration.GlobalMarkedNativeFactors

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
    {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

namespace AllocatedExternalLocalChart

variable {M κ : Type*} [LieRing M] [LieAlgebra ℚ M] {s f : ℕ}
    {F : NilpotentLieFiltration M s} {c : Basis κ ℚ M} {ν : κ → ℕ}
    {hF : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})}
    {W : LieSubalgebra ℚ F.AssociatedGraded}
    {g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors F c ν hF (fullTaggedVariableWeight J) W g EF RF)
    (Fref : RationalFilteredNilmanifold (F.gradedRefiltrationSubalgebra W) s f)
    (hFref : Fref.filtration = F.gradedRefiltration W)

theorem globalMarked_middle_values (u : C.Variables → ℤ) :
    F.adaptedPolynomialRealValueHom (fun _ : C.Variables => 1) (fun i => (u i : ℝ))
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
        C.integerChart_support factors.middle) =
      realificationMap (hnil := Fref.filtration.lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        (Fref.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          (C.chartValues u) (factors.markedMiddleOn Fref hFref)) := by
  rw [F.adaptedPolynomialRealValueHom_weightedChart]
  have heval : (fun i => MvPolynomial.eval (fun j => (u j : ℝ))
      (integerSampledRealChart C.integerChart i)) =
      (fun i => (C.chartValues u i : ℝ)) := by
    funext i
    exact integerSampledRealChart_eval C.integerChart u i
  rw [heval, ← factors.markedMiddleOn_values Fref hFref,
    polynomialOrbitRealEval_integer]

end AllocatedExternalLocalChart

namespace AllocatedExternalLocalCandidate

variable {L M κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d f nD nF : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    {c : Basis κ ℚ M} {ν : κ → ℕ}
    {hF : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ ν i})}
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    (nativeMiddle : (D.filtration.realification.adaptedPolynomialFiltration
      (fun _ : C.Variables => 1)).Group)
    (native : (D.filtration.gradedRefiltration W).realification.PolynomialOrbit
      (fun _ : C.Variables => 1))
    (hprojection : D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ => 1) nativeMiddle =
      Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
        C.integerChart_support factors.middle)
    (hlog : map
      (realLieHomToRat (realificationLieHom
        (D.filtration.gradedRefiltrationSubalgebra W).incl)).toLinearMap native.log =
      (nativeMiddle.coord : VectorPolynomial C.Variables ℚ (ℝ ⊗[ℚ] L)))

noncomputable def ofGlobalMarkedNativeMiddle :
    AllocatedExternalLocalCandidate C Dref Fref.filtration
      (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W)
      (factors.markedMiddleOn Fref hFref) :=
  ofNativeRefilteredMiddle C D Fmark φ hφ W Dref Fref
    (factors.markedMiddleOn Fref hFref)
    ((D.filtration.gradedRefiltration W).realPolynomialOrbitChangeFiltration
      Dref.filtration hDref (fun _ : C.Variables => 1) native)
    nativeMiddle _ hprojection
    (by
      intro u _
      rw [← polynomialOrbitRealEval_integer]
      apply NilpotentLieBCHGroup.ext
      exact congrArg NilpotentLieBCHGroup.coord
        (D.filtration.native_refiltered_orbit_real_value W
          (fun _ : C.Variables => 1) native _ hlog (fun i => (u i : ℝ))))
    (by
      intro u _
      exact C.globalMarked_middle_values factors Fref hFref u)

@[simp] theorem ofGlobalMarkedNativeMiddle_orbit_log :
    (ofGlobalMarkedNativeMiddle C D Fmark φ hφ W Dref hDref Fref hFref
      factors nativeMiddle native hprojection hlog).orbit.log = native.log := rfl

theorem ofGlobalMarkedNativeMiddle_included_log :
    map (realLieHomToRat (realificationLieHom
      (D.filtration.gradedRefiltrationSubalgebra W).incl)).toLinearMap
      (ofGlobalMarkedNativeMiddle C D Fmark φ hφ W Dref hDref Fref hFref
        factors nativeMiddle native hprojection hlog).orbit.log =
      (nativeMiddle.coord : VectorPolynomial C.Variables ℚ (ℝ ⊗[ℚ] L)) := hlog

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

end OAI
end

