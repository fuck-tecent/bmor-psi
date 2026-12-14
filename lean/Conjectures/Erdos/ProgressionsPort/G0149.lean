import Conjectures.Erdos.ProgressionsPort.G0132
import Conjectures.Erdos.ProgressionsPort.G0145
import Conjectures.Erdos.ProgressionsPort.G0146

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCutoffReferenceEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

universe uX uJ

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
variable (r : ℝ≥0) (hr : 0 < r) (hR₀ : ∀ j, 0 < R₀ j) (hσ1 : ∀ j, σ j ≤ 1)
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

variable (rowSets : Fin m → Finset (Finset (Fin dim)))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "amp" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖
local notation "ampN" => ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖₊

variable (hbudgetRows : ∀ j, ((rowSets j).card + 1 : ℝ) *
  (Fintype.card (Finset (Fin dim)) * (C j * (((Fintype.card (I j) : ℝ) + 1) *
    (2 * (r : ℝ) * R₀ j)))) ≤ 1 / 4)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (D : Fin m → ℝ≥0)
variable (hD : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ D j * ‖v‖)
variable (κ : ℝ≥0) (hκ : ∀ j, (R₀ j)⁻¹ ≤ κ)

local notation "kernelLip" => (ampN * (Fintype.card (Finset (Fin dim)) *
  (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
    (κ * ∑ j, D j * Fintype.card (J j))) * ∑ j, (Finset.card (rowSets j) : ℝ≥0))))
local notation "massCap" => (allocatedUniformGridVolumeCap B rowSets r *
  (2 * ((2 : ℝ) ^ dim * (2 * (r : ℝ))) + 1) ^
    Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)))

include hR₀ hσ1 hC hchart hbudgetRows hb bW hD hκ in
theorem allocatedNormalizedCutoff_reference_envelope {K : ℕ}
    (hSampling : PhysicalAmbientRowsKernelSampling.{uX, uJ, 0} m dim K rowTypes rows)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P : ℝ} (hP : 0 ≤ P) (hn : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d] (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (hS : 0 ≤ S₀) (hSP : S₀ ≤ Real.exp P) (hρ : 0 < ρ) (hε : 0 < ε)
    (hρP : 1 / ρ ≤ Real.exp P) (hεP : 1 / ε ≤ Real.exp P)
    (hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ (N x : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun x => (N x : ℝ)) R (U j) (p j))
    (hR : Real.exp ((P + K) ^ K) ≤ R)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (hamb : (Fintype.card (JetAmbientIndex rowTypes J) : ℝ) ≤ L)
    (hηL : η⁻¹ ≤ Real.exp L) (hLip : (kernelLip : ℝ) ≤ Real.exp L)
    (hfreqP : Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P)
    (hcoeffP : Real.exp (2 * L * (2 * L + 2) ^ 4) * amp ≤ Real.exp P)
    (base : X → ℤ) (cell : ColumnResiduePattern (Option (Fin dim)) X stride) :
    let V := referenceJetEnvelopeWidths (q := dim) stride (trimmedSpatialRootScale ρ N stride)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride {cell} V z,
      selectedResidueDensityMass stride {cell} V
        (fun z => amp * ‖allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
          (physicalCubeRowSample U d rows p hm (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤
        massCap + 2 * η + ε := by
  intro V
  have hN (t : X) : (0 : ℝ) < N t := (Real.exp_pos _).trans_le (hsize t)
  have hV (z : Option (Fin dim) × X) : 0 < V z := by
    change 0 < referenceJetEnvelopeWidths stride (trimmedSpatialRootScale ρ N stride) z
    rw [referenceJetEnvelopeWidths_trimmed stride N hs ρ z]
    exact mul_pos (mul_pos (by norm_num) hρ) (hN z.2)
  have hwidth (z : Option (Fin dim) × X) : ρ * (N z.2 : ℝ) ≤ V z := by
    change _ ≤ referenceJetEnvelopeWidths stride (trimmedSpatialRootScale ρ N stride) z
    rw [referenceJetEnvelopeWidths_trimmed stride N hs ρ z]
    nlinarith only [mul_pos hρ (hN z.2)]
  exact allocatedNormalizedCutoff_sampled_translate (X := X) (J := J) B U b o S r hr hR₀ hσ1 C hC hchart
    rowSets hbudgetRows hb bW D hD κ hκ hSampling hP hn hdim μ ν p hp hm
    d stride hs hS hSP hρ hε hρP hεP hstride (fun t => (N t : ℝ)) hsize hrank hR
    {cell} (Finset.singleton_nonempty cell) V hV hwidth hη hL hamb hηL hLip hfreqP hcoeffP base

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedResidueAmbientFactor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J
local notation "RI" => MaskedSiteResidueIndex n E
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))

theorem exists_allocated_residue_ambient_factor
    (hR : ∀ j, 0 < R j) (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    let Lout := max (L * (K * ∑ j, Cforward j * Fintype.card (J j))) (2 * period)
    ∃ g : (RI → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ,
      LipschitzWith Lout g ∧ (∀ z, ‖g z‖ ≤ 1) ∧
      ∀ w : MixedCoveredJetSource I single E n d, w ∈ region →
        g ((fun i => (((mixedCoveredSiteResidueIntegers d w i : ℝ) / period : ℝ) : UnitAddCircle)),
          coveredJetAmbientTorus U d (chart w)) =
          ((if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) *
            f (allocatedFullMixedSiteValue (R := R) U b
              (fun j => mixedArrayRegroup _ _ _ ((Prod.fst w) j) ()))) / 4 := by
  intro Lout
  let F := f
  let decode := fun a : RI → ZMod period =>
    ((fun j i => a (.inl ⟨j,i⟩)), (fun j i => a (.inr ⟨j,i⟩)))
  let raw := fun a : RI → ZMod period => fun v : ambient → ℝ =>
    if decode a = label then F (allocatedFullAmbientSiteCoordinates (R := R) U b o v) else 0
  have hFl : LipschitzWith L F := hf
  have hFb : ∀ z, ‖F z‖ ≤ 1 := hf1
  have hraw (a) : LipschitzWith (L * (K * ∑ j, Cforward j * Fintype.card (J j))) (raw a) := by
    dsimp only [raw]
    split_ifs
    · exact hFl.comp (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR Cforward hforward K hK)
    · apply LipschitzWith.of_dist_le_mul
      intro v w
      simp only [dist_self]
      positivity
  have hrawb (a) (v) : ‖raw a v‖ ≤ 1 := by
    dsimp only [raw]
    split_ifs
    · exact hFb _
    · simp only [norm_zero, zero_le_one]
  obtain ⟨g₀, hg₀, hgb, hgv⟩ := exists_residue_quarter_extension (fun _ : RI => period)
    (period : ℝ≥0) (L * (K * ∑ j, Cforward j * Fintype.card (J j))) (fun _ => le_rfl) raw hraw hrawb
  refine ⟨fun z => g₀ z / 4, lipschitz_complex_div_four g₀ Lout hg₀,
    fun z => complex_div_four_norm_le (hgb z), ?_⟩
  intro w hw
  rw [coveredJetAmbientTorus_chart U b hb o bW d w]
  have hsmall : ∀ i, |mixedJetAmbientPoint U b o w.1 i| ≤ 1 / 4 := by
    rintro ⟨j, t, i⟩
    exact (hw j (mem_univ j) t (mem_univ t)).1 i
  have hv := hgv (fun i => (mixedCoveredSiteResidueIntegers d w i : ZMod period))
    (mixedJetAmbientPoint U b o w.1) hsmall
  have hc : (residueTuplePoint (fun _ : RI => period)
      (fun i => (mixedCoveredSiteResidueIntegers d w i : ZMod period))) =
      (fun i => (((mixedCoveredSiteResidueIntegers d w i : ℝ) / period : ℝ) : UnitAddCircle)) := by
    funext i
    exact ZMod.toAddCircle_intCast _
  rw [hc] at hv
  dsimp only
  rw [hv]
  congr 1
  dsimp only [raw]
  rw [allocatedFullAmbientSiteCoordinates_point]
  have hdecode : decode (fun i => (mixedCoveredSiteResidueIntegers d w i : ZMod period)) =
      mixedCoveredSiteResidue d period w := by
    apply Prod.ext
    · rfl
    · funext j i
      exact Int.cast_natCast _
  rw [hdecode]
  change (if mixedCoveredSiteResidue d period w = label then F _ else 0) =
    (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) * F _
  split_ifs <;> simp only [one_mul, zero_mul]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedMaskedAmbientFactor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J
local notation "RI" => MaskedSiteResidueIndex n E
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))

theorem exists_allocated_supported_masked_ambient_factor
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord
    let Lout := Lcut + max (L * Lcoord) (2 * period)
    ∃ g : (RI → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ,
      LipschitzWith Lout g ∧ (∀ z, ‖g z‖ ≤ 1) ∧
      (∀ z, (∃ i, 1 / 4 < ‖z.2 i‖) → g z = 0) ∧
      ∀ w : MixedCoveredJetSource I single E n d, w ∈ region →
        g ((fun i => (((mixedCoveredSiteResidueIntegers d w i : ℝ) / period : ℝ) : UnitAddCircle)),
          coveredJetAmbientTorus U d (chart w)) =
          allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f (chart w) / 4 := by
  intro Lcoord Lcut Lout
  let F := fun z => f (coordinateZeroProjection (allocatedGridAxis (I := I) U b S.value) z)
  have hF : LipschitzWith L F := by
    simpa only [F, Function.comp_def, mul_one] using hf.comp (coordinateZeroProjection_lipschitz (allocatedGridAxis (I := I) U b S.value))
  obtain ⟨g₀, hg₀, hgb, hgv⟩ := exists_allocated_residue_ambient_factor U b o hb bW d period
    hR Cforward hforward K hK label F hF (fun z => hf1 _)
  let χ := allocatedBufferedTorusCutoff (R := R) U b o r hr
  have hχ := allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget
  have hχL : LipschitzWith Lcut χ :=
    allocatedBufferedTorusCutoff_lipschitz U b o r hr hR C hC hchart hbudget Cforward hforward K hK
  have hχCL : LipschitzWith Lcut (fun z : (RI → UnitAddCircle) × (ambient → UnitAddCircle) => (χ z.2 : ℂ)) := by
    simpa only [one_mul, mul_one, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp (hχL.comp LipschitzWith.prod_snd)
  have hχb (z : (RI → UnitAddCircle) × (ambient → UnitAddCircle)) : ‖(χ z.2 : ℂ)‖ ≤ (1 : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ z.2).1]
    exact (hχ z.2).2
  refine ⟨fun z => (χ z.2 : ℂ) * g₀ z, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, mul_one, add_comm] using
      lipschitz_mul_of_bounds _ _ hχCL hg₀ (Bf := 1) (Bg := 1) hχb hgb
  · intro z
    rw [norm_mul]
    exact (mul_le_mul (hχb z) (hgb z) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro z hz
    have hzero := allocatedBufferedTorusCutoff_zero_outside_quarter U b o r hr hR C hC hchart hbudget z.2 hz
    change (allocatedBufferedTorusCutoff U b o r hr z.2 : ℂ) * g₀ z = 0
    rw [hzero, Complex.ofReal_zero, zero_mul]
  · intro w hw
    dsimp only
    rw [hgv w hw, allocatedMaskedSiteChartFactor_normalized B U b S o hb bW d r hr period label f w hw]
    have hsmall : ∀ i, |mixedJetAmbientPoint U b o w.1 i| < 1 / 2 := by
      rintro ⟨j, t, i⟩
      exact ((hw j (mem_univ j) t (mem_univ t)).1 i).trans_lt (by norm_num)
    have hχv : χ (coveredJetAmbientTorus U d (chart w)) =
        normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
          (allocatedFullMixedSiteValue (R := R) U b
            (fun j => mixedArrayRegroup _ _ _ ((Prod.fst w) j) ())) := by
      dsimp only [χ]
      rw [coveredJetAmbientTorus_chart U b hb o bW d w,
        allocatedBufferedTorusCutoff_local U b o r hr hR C hC hchart hbudget _ hsmall]
      exact congrArg _ (allocatedFullAmbientSiteCoordinates_point U b o w.1)
    rw [hχv]
    dsimp only [F, bufferedCoordinateProjection]
    ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFiniteModelGridCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "O" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} →
  ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem exists_allocated_finite_model_grid_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (r : ℝ≥0) (hr : 0 < r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
      (Fintype.card (Finset (Fin dim)) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4) :
    ∃ g : (∀ a, (e a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
        (q period : ℕ) [NeZero period] {K₀ : Type*} [Fintype K₀]
        (a₀ : K₀ → ℂ) (f : K₀ → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
        {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a₀ f
                (physicalCubeRowSample U d rows p hm v) *
              allocatedFullGridChartModel B U b S rowSets d hb o bW e
                (physicalCubeRowSample U d rows p hm v) =
              allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a₀ f
                (physicalCubeRowSample U d rows p hm v) *
                ∑ k, coverSiteCoefficient e k * ∏ s,
                  g k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
                    (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) := by
  obtain ⟨g, hg, hc, hv⟩ := exists_allocated_cover_site_expansion (G := G)
    (A := gridAxes) (S := Finset (Fin dim)) B U b e ig hR he Q hQ
    o Cforward hforward K hK hb bW
  refine ⟨g, hg, hc, ?_⟩
  intro x y₀ q period _ K₀ _ a₀ f X p hp hm v
  let model := allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a₀ f
  by_cases hy : physicalCubeRowSample U d rows p hm v ∈ chart '' region
  · obtain ⟨z, hz, hzy⟩ := hy
    rw [← hzy, allocatedFullGridChartModel_mixed B U b S rowSets d hb o bW e z hz]
    by_cases hzero : model (chart z) = 0
    · change model (chart z) * _ = model (chart z) * _
      rw [hzero, zero_mul, zero_mul]
    · have hcut : allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr (chart z) ≠ 0 := by
        intro hcut
        apply hzero
        unfold model allocatedProductChartIdealApproximation
        apply Finset.sum_eq_zero
        intro label _
        apply Finset.sum_eq_zero
        intro k _
        rw [allocatedMaskedChartProduct_zero_of_cutoff_zero B U b S o hb bW d r hr period rowSets
          (f k) label _ hcut, mul_zero]
      have hs := allocatedProductSiteCutoff_sites_quarter B U b S rowSets o hb bW d r hr hR
        C hC hchart hbudget z hz hcut
      have hmatch := physicalRowChart_base_matching U o b hb bW d p hp hm v z hzy
      have hval := hv
        (fun s => physicalEuclideanSitePoint U p hm (fun z => (physicalCubeVertexValue v s z : ℝ)))
        (fun s j => mixedArrayRegroup (I j) (Fin (n j)) Unit
          ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) hmatch
        (fun s j i => (hs s j (Set.mem_univ j) () (Set.mem_univ ())).1 i)
      apply congrArg (fun c : ℂ => model (chart z) * c)
      rw [allocatedFullGridSiteApproximation_mixed B U b S rowSets d e z]
      simpa only [allocatedGridNaturalScale, physicalEuclideanSitePoint_apply,
        mixedArrayRegroup_apply] using hval.symm
  · rw [allocatedProductChartIdealApproximation_zero_outside B U b S rowSets x y₀ q d period r hr hb o bW
      hR C hC hchart hbudget a₀ f _ hy, zero_mul, zero_mul]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFiniteModelPhysicalExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

variable {m : ℕ} {O J : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

omit [∀ j, Fintype (O j)] in
set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 750000 in
theorem coveredJetAmbientTorus_nsmul_output (d : ℕ) (y : EuclideanJetLayers U O) :
    coveredJetAmbientTorus U d y = d • coveredJetAmbientTorus U 1 y := by
  funext a
  simp [coveredJetAmbientTorus, quotientIntegerCover, map_nsmul]

omit [∀ j, Fintype (O j)] in
theorem coveredJetAmbientTorus_mk (d : ℕ) (v : ∀ j, O j → euclideanSubspace (U j)) :
    coveredJetAmbientTorus U d (fun j t => QuotientAddGroup.mk (v j t)) =
      fun a => (((d : ℝ) * (v a.1 a.2.1).val a.2.2 : ℝ) : UnitAddCircle) := by
  funext a
  change subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
    (quotientIntegerCover _ d (QuotientAddGroup.mk' _ (v a.1 a.2.1)))) a.2.2 = _
  rw [quotientIntegerCover_mk, euclideanSubspaceTorusEquiv_mk, subspaceAmbientTorus_mk,
    euclideanSubspaceArrayEquiv_apply]
  rfl

theorem ambient_nsmul_lipschitz {A : Type*} [Fintype A] (d : ℕ) :
    LipschitzWith (d : ℝ≥0) (fun z : A → UnitAddCircle => d • z) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm, ← smul_sub]
  simpa only [dist_eq_norm, NNReal.coe_natCast] using (norm_nsmul_le (a := z - w) (n := d))

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

noncomputable def rowsAmbientSite
    (s : Finset α)
    (z : JetAmbientIndex (fun j => {t : Finset α // t ∈ rowSets j}) J → UnitAddCircle) :
    JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle :=
  fun a => ∑ t, rowRestrictedSiteMatrix (rowSets a.1) s t • z ⟨a.1, t, a.2.2⟩

omit [Fintype α] in
set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 750000 in
theorem rowsAmbientSite_eq (s : Finset α) (d : ℕ)
    (y : EuclideanJetLayers U (fun j => {t : Finset α // t ∈ rowSets j})) :
    rowsAmbientSite rowSets s (coveredJetAmbientTorus U d y) =
      coveredJetAmbientTorus U d (coveredRowsSiteValue rowSets U y s) := by
  funext a
  simp only [rowsAmbientSite, coveredRowsSiteValue, coveredJetAmbientTorus,
    map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]

omit [Fintype α] in
theorem rowsAmbientSite_lipschitz (s : Finset α) :
    LipschitzWith (∑ j : Fin m, ((rowSets j).card : ℝ≥0))
      (rowsAmbientSite (J := J) rowSets s) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨j, t, i⟩
  have hterm (r : {t : Finset α // t ∈ rowSets j}) :
      dist (rowRestrictedSiteMatrix (rowSets j) s r • z ⟨j,r,i⟩)
        (rowRestrictedSiteMatrix (rowSets j) s r • w ⟨j,r,i⟩) ≤ dist z w := by
    simp only [rowRestrictedSiteMatrix, booleanReconstructionMatrix]
    split_ifs
    · simpa only [one_zsmul] using dist_le_pi_dist z w ⟨j,r,i⟩
    · simpa only [zero_zsmul, dist_self] using (dist_nonneg : 0 ≤ dist z w)
  have hc : ((rowSets j).card : ℝ≥0) ≤ ∑ j : Fin m, ((rowSets j).card : ℝ≥0) :=
    Finset.single_le_sum (f := fun j : Fin m => ((rowSets j).card : ℝ≥0))
      (fun _ _ => zero_le) (Finset.mem_univ j)
  calc
    _ ≤ ∑ _r : {t : Finset α // t ∈ rowSets j}, dist z w :=
      (dist_sum_sum_le _ _ _).trans (Finset.sum_le_sum (fun r _ => hterm r))
    _ = ((rowSets j).card : ℝ) * dist z w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) dist_nonneg

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J
local notation "RI" => MaskedSiteResidueIndex n E
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))

theorem exists_allocated_masked_cover_factor
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    ∃ g : ((Σ j, J j) → UnitAddCircle) → ℂ,
      LipschitzWith (max (L * (K * ∑ j, Cforward j * Fintype.card (J j)) * period) (4 * period)) g ∧
      (∀ z, ‖g z‖ ≤ 1) ∧
      ∀ (u : ∀ j, euclideanSubspace (U j)) (y : EuclideanJetLayers U single),
        (∀ j, (QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) = y j ()) →
        allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f y =
          2 * (allocatedBufferedTorusCutoff (R := R) U b o r hr (coveredJetAmbientTorus U d y) : ℂ) *
            g (fun a => (((u a.1).val a.2 / period : ℝ) : UnitAddCircle)) := by
  classical
  let decode := fun a : ∀ j, Fin (n j) ⊕ E j → ZMod period =>
    ((fun j i => a j (.inl i)), (fun j i => a j (.inr i)))
  let F := fun a (v : (Σ j, J j) → ℝ) =>
    if decode a = label then
      f (coordinateZeroProjection (allocatedGridAxis (I := I) U b S.value)
        (allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered v))) else 0
  let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
  have hFl (a) : LipschitzWith (L * Lcoord) (F a) := by
    dsimp only [F]
    split_ifs
    · simpa only [mul_one, one_mul, mul_assoc, Function.comp_def] using
        hf.comp ((coordinateZeroProjection_lipschitz (allocatedGridAxis (I := I) U b S.value)).comp
          ((allocatedFullAmbientSiteCoordinates_lipschitz U b o hR Cforward hforward K hK).comp
            singleSiteFromLayered_lipschitz))
    · apply LipschitzWith.of_dist_le_mul
      intro v w
      simp only [dist_self]
      positivity
  have hFb (a) (v) : ‖F a v‖ ≤ (1 : ℝ≥0) := by
    dsimp only [F]
    split_ifs
    · exact hf1 _
    · simp
  obtain ⟨g₀, hg₀, hgb, hgv⟩ := exists_layered_full_residue_covered_extension
    (fun j => euclideanSubspace (U j)) bW b hb period d hdiv F (L * Lcoord) 1 hFl hFb
  refine ⟨fun z => g₀ z / 2, ?_, ?_, ?_⟩
  · apply lipschitz_complex_div_two
    simpa only [mul_one] using hg₀
  · intro z
    apply complex_div_two_norm_le
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, mul_one] using hgb z
  · intro u y hu
    have hcut := allocatedBufferedTorusCutoff_eq_siteChart U b o r hr hR C hC hchart hbudget B S hb bW d y
    by_cases hc : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) y = 0
    · rw [allocatedMaskedSiteChartFactor_zero_of_cutoff_zero B U b S o hb bW d r hr period label f y hc,
        hcut, hc, mul_zero, zero_mul]
    have hy : y ∈ chart '' region := by
      by_contra hn
      exact hc (restrictedComplexChartDensity_zero _ _ _ _ hn)
    obtain ⟨w, hw, rfl⟩ := hy
    have hu' (j : Fin m) : (QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) d
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (w.1 j) ()), w.2 j ()) := hu j
    have hsmall (j : Fin m) (i : J j) :
        |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (w.1 j) ())) i| ≤ 1 / 4 :=
      (hw j (mem_univ j) () (mem_univ ())).1 i
    have hv := hgv u (fun j => orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (w.1 j) ()))
      (fun j => w.2 j ()) hu' hsmall
    dsimp only [F] at hv
    rw [allocatedFullAmbientSiteCoordinates_layered_point (R := R) U b o
      (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())] at hv
    change g₀ _ = (if mixedCoveredSiteResidue d period w = label then
      f (coordinateZeroProjection (allocatedGridAxis (I := I) U b S.value)
        (allocatedFullMixedSiteValue (R := R) U b (fun j => mixedArrayRegroup _ _ _ (w.1 j) ()))) else 0) at hv
    dsimp only
    rw [hv, allocatedMaskedSiteChartFactor_normalized B U b S o hb bW d r hr period label f w hw]
    rw [hcut, allocatedBufferedSiteChartFactor,
      restrictedComplexChartDensity_apply _ _ _ _
        (mixedCoveredJetChart_injOn U o b hb bW d _
          (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hw]
    dsimp only [allocatedBufferedMixedSiteFactor, bufferedCoordinateProjection]
    simp only [Complex.ofReal_one]
    split_ifs <;> ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J
local notation "RI" => MaskedSiteResidueIndex n E
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))

theorem exists_allocated_masked_ambient_lift
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord
    let Lout := Lcut * d + max (L * Lcoord * period) (4 * period) * (d / period : ℕ)
    ∃ F : (ambient → UnitAddCircle) → ℂ,
      LipschitzWith Lout F ∧ (∀ z, ‖F z‖ ≤ 1) ∧
      ∀ y : EuclideanJetLayers U single,
        allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f y =
          2 * F (coveredJetAmbientTorus U 1 y) := by
  intro Lcoord Lcut Lout
  obtain ⟨g, hg, hgb, hgv⟩ := exists_allocated_masked_cover_factor B U b S o hb bW d r hr period
    hdiv hR C hC hchart hbudget Cforward hforward K hK label f hf hf1
  let χ := allocatedBufferedTorusCutoff (R := R) U b o r hr
  have hχ := allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget
  have hχL : LipschitzWith Lcut χ :=
    allocatedBufferedTorusCutoff_lipschitz U b o r hr hR C hC hchart hbudget Cforward hforward K hK
  let e := fun z : ambient → UnitAddCircle => fun a : Σ j, J j => z ⟨a.1, (), a.2⟩
  have he : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro a
    simpa only [one_mul] using dist_le_pi_dist z w ⟨a.1, (), a.2⟩
  let F := fun z : ambient → UnitAddCircle =>
    (χ (d • z) : ℂ) * g ((d / period) • e z)
  have hχCL : LipschitzWith (Lcut * d) (fun z : ambient → UnitAddCircle => (χ (d • z) : ℂ)) := by
    simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitzWith.comp
      (hχL.comp (ambient_nsmul_lipschitz d))
  have hgL : LipschitzWith (max (L * Lcoord * period) (4 * period) * (d / period : ℕ))
      (fun z : ambient → UnitAddCircle => g ((d / period) • e z)) := by
    simpa only [mul_one, Function.comp_def, Lcoord] using hg.comp ((ambient_nsmul_lipschitz (d / period)).comp he)
  have hχb (z : ambient → UnitAddCircle) : ‖(χ (d • z) : ℂ)‖ ≤ (1 : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ _).1]
    exact (hχ _).2
  refine ⟨F, ?_, ?_, ?_⟩
  · simpa only [one_mul, add_comm] using
      lipschitz_mul_of_bounds _ _ hχCL hgL hχb (Bf := 1) (Bg := 1) (fun z => hgb _)
  · intro z
    exact (norm_mul _ _).trans_le
      ((mul_le_mul (hχb z) (hgb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  · intro y
    choose v hv using fun j => QuotientAddGroup.mk'_surjective
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup (y j ())
    have hy : (fun j (_ : Unit) => QuotientAddGroup.mk (v j)) = y := by
      funext j t
      cases t
      exact hv j
    have hu (j) :
        (QuotientAddGroup.mk ((d : ℝ)⁻¹ • ((d : ℝ) • v j)) :
          euclideanSubspace (U j) ⧸
            (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) = y j () := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), one_smul]
      exact hv j
    have hz : coveredJetAmbientTorus U 1 y =
        fun a => ((v a.1).val a.2.2 : UnitAddCircle) := by
      rw [← hy, coveredJetAmbientTorus_mk]
      simp only [Nat.cast_one, one_mul]
    have hratio : (d : ℝ) / period = (d / period : ℕ) := by
      apply (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne period))).mpr
      exact_mod_cast (Nat.div_mul_cancel hdiv).symm
    have heq : (fun a : Σ j, J j => ((((d : ℝ) • v a.1).val a.2 / period : ℝ) : UnitAddCircle)) =
        (d / period) • e (coveredJetAmbientTorus U 1 y) := by
      rw [hz]
      funext a
      change (((d : ℝ) * (v a.1).val a.2 / period : ℝ) : UnitAddCircle) =
        (d / period) • ((v a.1).val a.2 : UnitAddCircle)
      rw [mul_div_right_comm, hratio]
      simpa only [nsmul_eq_mul] using (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := d / period) (x := (v a.1).val a.2))
    rw [hgv _ y hu, heq, coveredJetAmbientTorus_nsmul_output]
    dsimp only [F]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J
local notation "RI" => MaskedSiteResidueIndex n E
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))

theorem exists_allocated_physical_masked_factor
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord
    let Lout := Lcut + max (L * Lcoord * period) (4 * period)
    ∃ g : (ambient → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle) → ℂ,
      LipschitzWith Lout g ∧ (∀ z, ‖g z‖ ≤ 1) ∧
      ∀ {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (hm : ∀ j e, coefficients (p j) e ∈ U j) (t : X → ℝ),
        allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f
          (BooleanCubeKernel.physicalSingleSiteValue U d p hm t) =
          2 * g ((fun a => (eval t (p a.1) a.2.2 : UnitAddCircle)),
            (fun a => ((eval t (p a.1) a.2 / period : ℝ) : UnitAddCircle))) := by
  intro Lcoord Lcut Lout
  obtain ⟨g₀, hg₀, hgb, hgv⟩ := exists_allocated_masked_cover_factor B U b S o hb bW d r hr period
    hdiv hR C hC hchart hbudget Cforward hforward K hK label f hf hf1
  let χ := allocatedBufferedTorusCutoff (R := R) U b o r hr
  have hχ := allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget
  have hχL : LipschitzWith Lcut χ :=
    allocatedBufferedTorusCutoff_lipschitz U b o r hr hR C hC hchart hbudget Cforward hforward K hK
  have hχCL : LipschitzWith Lcut
      (fun z : (ambient → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle) => (χ z.1 : ℂ)) := by
    simpa only [one_mul, mul_one, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp (hχL.comp LipschitzWith.prod_fst)
  have hχb (z : (ambient → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) : ‖(χ z.1 : ℂ)‖ ≤ (1 : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ z.1).1]
    exact (hχ z.1).2
  refine ⟨fun z => (χ z.1 : ℂ) * g₀ z.2, ?_, ?_, ?_⟩
  · simpa only [one_mul, mul_one, add_comm, Function.comp_def] using
      lipschitz_mul_of_bounds _ _ hχCL (hg₀.comp LipschitzWith.prod_snd)
        (Bf := 1) (Bg := 1) hχb (fun z => hgb z.2)
  · intro z
    rw [norm_mul]
    exact (mul_le_mul (hχb z) (hgb z.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro X p hm t
    have h := hgv (BooleanCubeKernel.physicalEuclideanSitePoint U p hm t)
      (BooleanCubeKernel.physicalSingleSiteValue U d p hm t)
      (fun j => (BooleanCubeKernel.physicalSingleSiteValue_eq_mk U p hm d t j).symm)
    rw [BooleanCubeKernel.physicalSingleSiteValue_ambient] at h
    simpa only [BooleanCubeKernel.physicalEuclideanSitePoint_apply, χ, mul_assoc] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

theorem exists_allocated_physical_masked_expansion
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {T : Type*} [Fintype T] (a : T → ℂ)
    (f : T → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : ∀ k s, LipschitzWith L (f k s)) (hf1 : ∀ k s z, ‖f k s z‖ ≤ 1) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lout := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord +
      max (L * Lcoord * period) (4 * period)
    ∃ g : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) →
        T → Finset (Fin dim) →
        ((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) → ℂ,
      (∀ label k s, LipschitzWith Lout (g label k s)) ∧
      (∀ label k s z, ‖g label k s z‖ ≤ 1) ∧
      ∀ {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
        (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
        allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f
          (BooleanCubeKernel.physicalCubeRowSample U d rows p hm v) =
          ∑ label, ∑ k, ((2 : ℂ) ^ Fintype.card (Finset (Fin dim)) *
            allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k) *
              ∏ s, g label k s
                ((fun a => (eval (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)) (p a.1) a.2.2 : UnitAddCircle)),
                  (fun a => ((eval (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ)) (p a.1) a.2 / period : ℝ) : UnitAddCircle))) := by
  intro Lcoord Lout
  have hex (label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)))
      (k : T) (s : Finset (Fin dim)) :=
    exists_allocated_physical_masked_factor B U b S o hb bW d r hr period hdiv hR C hC hchart hbudget
      Cforward hforward K hK (label s) (f k s) (hf k s) (hf1 k s)
  choose g hL hg hv using hex
  refine ⟨g, hL, hg, ?_⟩
  intro X p hp hm v
  unfold allocatedProductChartIdealApproximation
  apply Finset.sum_congr rfl
  intro label _
  apply Finset.sum_congr rfl
  intro k _
  have hs (s : Finset (Fin dim)) := hv label k s p hm
    (fun z => (BooleanCubeKernel.physicalCubeVertexValue v s z : ℝ))
  simp_rw [BooleanCubeKernel.coveredRowsSiteValue_physical U d p hm hp v, hs]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} → ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_long_physical_expansion_identity
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {T : Type*} [Fintype T] (a : T → ℂ)
    (f : T → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : ∀ k s, LipschitzWith L (f k s)) (hf1 : ∀ k s z, ‖f k s z‖ ≤ 1)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lout := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord +
      max (L * Lcoord * period) (4 * period)
    ∃ g : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) →
        T → Finset (Fin dim) →
        ((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) → ℂ,
      (∀ label k s, LipschitzWith Lout (g label k s)) ∧
      (∀ label k s z, ‖g label k s z‖ ≤ 1) ∧
      AllocatedLongPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW a f p hm g := by
  intro Lcoord Lout
  obtain ⟨g, hg, hbnd, hv⟩ := exists_allocated_physical_masked_expansion B U b S x y₀ q d period r hr hb o bW
    hdiv hR C hC hchart hbudget Cforward hforward K hK a f hf hf1
  exact ⟨g, hg, hbnd, hv p hp hm⟩

theorem exists_allocated_grid_physical_expansion_identity
    (hR : ∀ j, 0 < R j)
    {Nt V Cc Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
      (Fintype.card (Finset (Fin dim)) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)
    {T : Type*} [Fintype T] (a : T → ℂ)
    (f : T → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) :
    ∃ g : (∀ a, (e a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card {a // allocatedGridAxis (I := I) U b S.value a} * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      AllocatedGridPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW e a f p hm g := by
  classical
  obtain ⟨g, hg, _hcoeff, hv⟩ := exists_allocated_finite_model_grid_cover B U b hR S d hb o bW e he Q hQ
    Cforward hforward K hK r hr C hC hchart hbudget
  exact ⟨g, hg, hv x y₀ q period a f p hp hm⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} → ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_finite_model_physical_expansion
    (hdiv : period ∣ d) (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin dim)) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {T : Type*} [Fintype T] (a : T → ℂ)
    (f : T → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : ∀ k s, LipschitzWith L (f k s)) (hf1 : ∀ k s z, ‖f k s z‖ ≤ 1)
    {Nt V Cc Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {Lg : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2) : ℝ) + 1) ≤ Q)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Llong := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord +
      max (L * Lcoord * period) (4 * period)
    let Lgrid := fun k => max (((Fintype.card {a // allocatedGridAxis (I := I) U b S.value a} * Lg) * Q) *
      Lcoord * commonSitePeriod e k) (4 * commonSitePeriod e k)
    ∃ g : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) →
        T → (∀ a, (e a).Term) → Finset (Fin dim) →
        (((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) ×
          ((Σ j, J j) → UnitAddCircle)) → ℂ,
      (∀ label i k s, LipschitzWith (Llong + Lgrid k) (g label i k s)) ∧
      (∀ label i k s z, ‖g label i k s z‖ ≤ 1) ∧
      AllocatedModelPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW e a f p hm g := by
  classical
  intro Lcoord Llong Lgrid
  have hsite (j : Fin m) : C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4 := by
    exact siteBudget_of_rowBudget (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos)
      (mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le))) (hbudget j)
  obtain ⟨gl, hgl, hglb, hlong⟩ := exists_allocated_long_physical_expansion_identity B U b S x y₀ q d period r hr hb o bW
    hdiv hR C hC hchart hsite Cforward hforward K hK a f hf hf1 p hp hm
  obtain ⟨gg, hgg, hgrid⟩ := exists_allocated_grid_physical_expansion_identity B U b S x y₀ q d period r hr hb o bW e hR he Q hQ
    Cforward hforward K hK C hC hchart hbudget a f p hp hm
  exact join_allocated_physical_expansions B U b S x y₀ q d period r hr hb o bW e a f p hm gl gg hgl
    (fun k s => (hgg k s).1) hglb (fun k s => (hgg k s).2)
    hlong hgrid

theorem exists_allocated_finite_model_uniform_physical_expansion
    (hdiv : period ∣ d) (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin dim)) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    {T : Type*} [Fintype T] (a : T → ℂ)
    (f : T → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : ∀ k s, LipschitzWith L (f k s)) (hf1 : ∀ k s z, ‖f k s z‖ ≤ 1)
    {Nt V Cc Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {Lg : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (allocatedGridIntegerAxis B U b S a).1 (allocatedGridIntegerAxis B U b S a).2) : ℝ) + 1) ≤ Q)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (Pperiod Vmax : ℝ≥0) (hPperiod : (period : ℝ≥0) ≤ Pperiod)
    (hVmax : ∀ a, V a ≤ Vmax) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Llong := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord +
      max (L * Lcoord * Pperiod) (4 * Pperiod)
    let Lgrid := max (((Fintype.card {a // allocatedGridAxis (I := I) U b S.value a} * Lg) * Q) *
      Lcoord * Vmax ^ Fintype.card {a // allocatedGridAxis (I := I) U b S.value a}) (4 * Vmax ^ Fintype.card {a // allocatedGridAxis (I := I) U b S.value a})
    ∃ g : (Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))) →
        T → (∀ a, (e a).Term) → Finset (Fin dim) →
        (((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) ×
          ((Σ j, J j) → UnitAddCircle)) → ℂ,
      (∀ label i k s, LipschitzWith (Llong + Lgrid) (g label i k s)) ∧
      (∀ label i k s z, ‖g label i k s z‖ ≤ 1) ∧
      AllocatedModelPhysicalExpansionIdentity B U b S x y₀ q d period r hr hb o bW e a f p hm g := by
  intro Lcoord Llong Lgrid
  obtain ⟨g, hg, hgb, hidentity⟩ := exists_allocated_finite_model_physical_expansion
    B U b S x y₀ q d period r hr hb o bW e hdiv hR C hC hchart hbudget
    Cforward hforward K hK a f hf hf1 he Q hQ p hp hm
  refine ⟨g, ?_, hgb, hidentity⟩
  intro label i k s
  apply (hg label i k s).weaken
  have hk : (commonSitePeriod e k : ℝ≥0) ≤ Vmax ^ Fintype.card {a // allocatedGridAxis (I := I) U b S.value a} := by
    exact_mod_cast commonSitePeriod_le_pow e he hVmax k
  apply add_le_add
  · exact add_le_add le_rfl (max_le_max (mul_le_mul_of_nonneg_left hPperiod zero_le) (mul_le_mul_of_nonneg_left hPperiod zero_le))
  · exact max_le_max (mul_le_mul_of_nonneg_left hk zero_le) (mul_le_mul_of_nonneg_left hk zero_le)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualForecastModelPrecision
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

namespace VectorPolynomial

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def forecastCoverCutoffInput (period : ℕ)
    (z : (Σ j, J j) → UnitAddCircle) :
    JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle :=
  fun a => period • z ⟨a.1, a.2.2⟩

theorem forecastCoverCutoffInput_lipschitz (period : ℕ) :
    LipschitzWith (period : ℝ≥0) (forecastCoverCutoffInput (J := J) period) :=
  torus_nsmul_reindex_lipschitz
    (fun a : JetAmbientIndex (fun _ : Fin m => Unit) J => (⟨a.1, a.2.2⟩ : Σ j, J j)) period

omit [∀ j, Fintype (J j)] in
theorem forecastCoverCutoffInput_physicalGridFactorInput {X : Type*}
    (period : ℕ) [NeZero period]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (t : X → ℝ) :
    forecastCoverCutoffInput period (physicalGridFactorInput period p t) =
      fun a => (eval t (p a.1) a.2.2 : UnitAddCircle) := by
  have hp : (period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne period)
  funext a
  simp only [forecastCoverCutoffInput, physicalGridFactorInput,
    ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  field_simp

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3
open scoped NNReal

theorem exists_forecast_early_approximation_budget (m Dmod d : ℕ)
    {D pcap Pscale Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ}
    (hD : 0 ≤ D) (hpcap : 0 ≤ pcap) (hscale : 0 ≤ Pscale)
    (hsm : 0 ≤ Psm) (hlip : 0 ≤ Plip) (hbad : 0 ≤ Pbad)
    (hpres : 0 ≤ Ppres) (hE : 0 ≤ E) (hspatial : 0 ≤ Pspatial)
    (hcoord : 0 ≤ Pcoord) (hcut : 0 ≤ Pcut) :
    let W := 4 * (Pscale + 8)
    let Pin := D * (VectorPolynomial.allocatedInactivePointCapLog m D pcap 0 + W)
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let O := VectorPolynomial.allocatedInactiveJointSiteLog m D (pcap + V) V (Esite + D * W) + W
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    0 ≤ Pin ∧ 0 ≤ V ∧ 0 ≤ Esite ∧ 0 ≤ O ∧ 0 ≤ Pnative ∧
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp V ∧
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp Esite ∧
      (∀ (Rbad Qpres : ℕ) (H I : ℝ),
        0 ≤ H → H ≤ Real.exp Psm → I ≤ Real.exp Pin →
        (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres →
        H * (I * ((((Rbad * Qpres : ℕ) : ℝ) ^
          (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
            modularRankChargeFactor m)) / T) + (T : ℝ) ^ d * δ) ≤ Real.exp (-E)) ∧
      (∀ (H C : ℝ), 0 ≤ H → H ≤ Real.exp Psm → 0 ≤ C → C ≤ Real.exp Pdec →
        H * Real.exp Pin * (1 + C) ≤ Real.exp Pcap) ∧
      (∀ (a : ℕ) (H : ℝ), (a : ℝ) ≤ D → 0 ≤ H → H ≤ Real.exp Psm →
        2 * H * ((T : ℝ) ^ d * Real.exp (a * O)) ≤ Real.exp Pmass) ∧
      (∀ (a : ℕ) (q : ℕ) (L Lsp : ℝ≥0), (a : ℝ) ≤ D →
        (q : ℝ) ≤ Real.exp (V + a * O) → (L : ℝ) ≤ Real.exp Plip →
        (Lsp : ℝ) ≤ Real.exp Pspatial →
        (q : ℝ) ≤ Real.exp Pnative ∧
        (((L + a * ⟨Real.exp O, Real.exp_nonneg _⟩) * Lsp : ℝ≥0) : ℝ) ≤
          Real.exp Pnative) ∧
      Real.exp Pcoord ≤ Real.exp Pnative ∧ Real.exp Pcut ≤ Real.exp Pnative := by
  intro W Pin Pdec V Esite O Pperiod Pfactor Pnative Pmass Pcap
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hPin : 0 ≤ Pin := mul_nonneg hD (add_nonneg
    (VectorPolynomial.allocatedInactivePointCapLog_nonneg m hD hpcap (le_refl 0)) hW)
  have hPdec : 0 ≤ Pdec := by dsimp only [Pdec]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hEs : 0 ≤ Esite := by dsimp only [Esite]; positivity
  have hO : 0 ≤ O := add_nonneg
    (VectorPolynomial.allocatedInactiveJointLogs_nonneg m hD (add_nonneg hpcap hV) hV
      (add_nonneg hEs (mul_nonneg hD hW))).2 hW
  have hperiod : 0 ≤ Pperiod := add_nonneg hV (mul_nonneg hD hO)
  have hfactor : 0 ≤ Pfactor := by dsimp only [Pfactor]; positivity
  have hn : 0 ≤ Pnative := by dsimp only [Pnative]; positivity
  obtain ⟨T, δ, hT, hTv, hδ, hδ1, hδb, he⟩ :=
    exists_forecast_modular_approximation_parameters m Dmod d hsm hPin hbad hpres hE
  refine ⟨hPin, hV, hEs, hO, hn, T, δ, hT, hTv, hδ, hδ1, hδb, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro H C hH hHb hC hCb
    have hsum : 1 + C ≤ 2 * Real.exp Pdec := by
      have h1 := Real.one_le_exp_iff.mpr hPdec
      linarith
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp Psm * Real.exp Pin * (2 * Real.exp Pdec) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hHb (Real.exp_nonneg _)) hsum
          (by positivity) (by positivity)
      _ ≤ Real.exp Psm * Real.exp Pin * (Real.exp 1 * Real.exp Pdec) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)) (by positivity)
      _ = Real.exp Pcap := by simp only [Pcap, Real.exp_add]; ring
  · intro a H ha hH hHb
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg T) hTv d
    have hao : Real.exp ((a : ℝ) * O) ≤ Real.exp (D * O) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hO)
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp 1 * Real.exp Psm * ((Real.exp V) ^ d * Real.exp (D * O)) :=
        mul_le_mul (mul_le_mul htwo hHb hH (Real.exp_nonneg _))
          (mul_le_mul hp hao (Real.exp_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = Real.exp Pmass := by rw [← Real.exp_nat_mul]; simp only [Pmass, Real.exp_add]; ring
  · intro a q L Lsp ha hq hL hLsp
    have hpq : V + a * O ≤ Pperiod := by
      dsimp only [Pperiod]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hO)
    have hpN : Pperiod ≤ Pnative := by dsimp only [Pnative]; linarith
    refine ⟨hq.trans (Real.exp_le_exp.mpr (hpq.trans hpN)), ?_⟩
    have haexp : (a : ℝ) ≤ Real.exp D := ha.trans (by linarith [Real.add_one_le_exp D])
    have hsum : (L : ℝ) + a * Real.exp O ≤ Real.exp (Plip + D + O + 1) := by
      have h1 : (L : ℝ) ≤ Real.exp (Plip + D + O) :=
        hL.trans (Real.exp_le_exp.mpr (by linarith))
      have h2 : (a : ℝ) * Real.exp O ≤ Real.exp (Plip + D + O) := by
        calc
          _ ≤ Real.exp D * Real.exp O := mul_le_mul_of_nonneg_right haexp (Real.exp_nonneg _)
          _ = Real.exp (D + O) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
      have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        _ ≤ 2 * Real.exp (Plip + D + O) := by linarith
        _ ≤ Real.exp 1 * Real.exp (Plip + D + O) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hfactorN : Pfactor ≤ Pnative := by dsimp only [Pnative]; linarith
    simp only [NNReal.coe_mul, NNReal.coe_add]
    calc
      _ ≤ Real.exp (Plip + D + O + 1) * Real.exp Pspatial :=
        mul_le_mul hsum hLsp (NNReal.coe_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp Pfactor := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hfactorN
  · apply Real.exp_le_exp.mpr
    dsimp only [Pnative]
    linarith
  · apply Real.exp_le_exp.mpr
    dsimp only [Pnative]
    linarith

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_forecast_early_native_family_budget
    {X : Type*} [Fintype X]
    (m Dmod d : ℕ) {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (localBudget : ℝ)
    {D pcap Pscale Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ}
    (hD : 0 ≤ D) (hpcap : 0 ≤ pcap) (hscale : 0 ≤ Pscale)
    (hsm : 0 ≤ Psm) (hlip : 0 ≤ Plip) (hbad : 0 ≤ Pbad)
    (hpres : 0 ≤ Ppres) (hE : 0 ≤ E) (hspatial : 0 ≤ Pspatial)
    (hcoord : 0 ≤ Pcoord) (hcut : 0 ≤ Pcut) :
    let W := 4 * (Pscale + 8)
    let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + W)
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let O := allocatedInactiveJointSiteLog m D (pcap + V) V (Esite + D * W) + W
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    let budget := max localBudget (3 * Pnative + 3)
    0 ≤ Pnative ∧ 2 ≤ budget ∧
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp V ∧
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp Esite ∧
      ∀ (H Icap : ℝ) (Rbad Qpres a dactual : ℕ),
        0 ≤ H → H ≤ Real.exp Psm → Icap ≤ Real.exp Pin →
        (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres → (a : ℝ) ≤ D → dactual ≤ d →
        let Cdecay := ((Rbad * Qpres : ℕ) : ℝ) ^
          (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) * modularRankChargeFactor m)
        H * Real.exp Pin * (1 + Cdecay) ≤ Real.exp Pcap ∧
        ∀ {Term Ω : Type*} [Fintype Term],
        ∀ (twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
              (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
              ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
          (coeff : Term → ℂ) (N : X → ℕ)
          (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) (target : Ω → ℂ),
          (∑ t, ‖coeff t‖) ≤ 2 * H * ((T : ℝ) ^ dactual * Real.exp (a * O)) →
          (∀ y, ‖target y - ∑ t, coeff t * (twists t).eval N poly (sample y)‖ ≤
            H * (Icap * (Cdecay / T) + (T : ℝ) ^ dactual * δ)) →
          (∀ t, (fun y => (twists t).eval N poly (sample y)) ∈
            twistedNativeSampleFunctions w degree budget sample
              (fun (V : NormalizedPolynomialTwist X (Σ j, J j)
                (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) y =>
                  V.eval N poly (sample y))) ∧
          (twistedNativeSampleFunctions w degree localBudget sample
              (fun (V : NormalizedPolynomialTwist X (Σ j, J j)
                (Real.exp localBudget) (Real.exp localBudget)
                ⟨Real.exp localBudget, Real.exp_nonneg _⟩) y => V.eval N poly (sample y)) ⊆
            twistedNativeSampleFunctions w degree budget sample
              (fun (V : NormalizedPolynomialTwist X (Σ j, J j)
                (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) y =>
                  V.eval N poly (sample y))) ∧
          (∑ t, ‖coeff t‖) ≤ Real.exp Pmass ∧
          ∀ y, ‖target y - ∑ t, coeff t * (twists t).eval N poly (sample y)‖ ≤ Real.exp (-E) := by
  intro W Pin Pdec V Esite O Pperiod Pfactor Pnative Pmass Pcap budget
  obtain ⟨_, _, _, _, hN, T, δ, hT, hTv, hδ, hδ1, hδb,
      herror, hcap, hmass, _, _, _⟩ :=
    exists_forecast_early_approximation_budget m Dmod d hD hpcap hscale hsm hlip
      hbad hpres hE hspatial hcoord hcut
  have hbudget : 2 ≤ budget :=
    (show (2 : ℝ) ≤ 3 * Pnative + 3 by linarith).trans (le_max_right _ _)
  refine ⟨hN, hbudget, T, δ, hT, hTv, hδ, hδ1, hδb, ?_⟩
  intro H Icap Rbad Qpres a dactual hH hHb hI hRbad hQpres ha hdegree Cdecay
  have hdecay : Cdecay ≤ Real.exp Pdec := forecastModularCharge_exp_bound m Dmod Rbad Qpres hRbad hQpres
  refine ⟨hcap H Cdecay hH hHb (Real.rpow_nonneg (Nat.cast_nonneg _) _) hdecay, ?_⟩
  intro Term Ω instTerm twists coeff N poly sample w degree target hcoeff happrox
  have hfamily := forecastFiniteTwists_common_family localBudget Pnative hN twists N poly sample w degree
  have hTone : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.succ_le_of_lt hT)
  have hpow : (T : ℝ) ^ dactual ≤ (T : ℝ) ^ d := pow_le_pow_right₀ hTone hdegree
  have hcoeff' : (∑ t, ‖coeff t‖) ≤ 2 * H * ((T : ℝ) ^ d * Real.exp (a * O)) :=
    hcoeff.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) (by positivity))
  refine ⟨hfamily.1, hfamily.2, hcoeff'.trans (hmass a H ha hH hHb), ?_⟩
  intro y
  exact ((happrox y).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow hδ.le)) hH)).trans
      (herror Rbad Qpres H Icap hH hHb hI hRbad hQpres)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]
variable {Y : Type*} [PseudoMetricSpace Y]

local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))

noncomputable def forecastBufferedFullResidue (w : MixedCoveredJetSource I single E n d) :
    ∀ j, Fin (n j) ⊕ E j → ZMod period :=
  fun j => Sum.elim (fun i => ((w.1 j).2 i () : ZMod period))
    (fun i => ((w.2 j () i).val : ZMod period))

noncomputable def forecastBufferedCoveredSiteFactor
    (F : (∀ j, Fin (n j) ⊕ E j → ZMod period) → Y × (LayerSamplerAxis I n → ℝ) → ℂ)
    (s : Y) : EuclideanJetLayers U single → ℂ :=
  restrictedComplexChartDensity chart region 1 (fun w =>
    allocatedBufferedMixedSiteFactor B U b S r hr (fun _ => 1)
      (fun j => mixedArrayRegroup _ _ _ (w.1 j) ()) *
    F (forecastBufferedFullResidue d period w)
      (s, allocatedFullMixedSiteValue (R := R) U b
        (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())))

omit [NeZero period] [PseudoMetricSpace Y] in
theorem forecastBufferedCoveredSiteFactor_on_chart
    (F : (∀ j, Fin (n j) ⊕ E j → ZMod period) → Y × (LayerSamplerAxis I n → ℝ) → ℂ)
    (s : Y) (w : MixedCoveredJetSource I single E n d) (hw : w ∈ region) :
    forecastBufferedCoveredSiteFactor B U b S o hb bW d r hr period F s (chart w) =
      allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) (chart w) *
        F (forecastBufferedFullResidue d period w)
          (s, allocatedFullMixedSiteValue (R := R) U b
            (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())) := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  simp only [forecastBufferedCoveredSiteFactor, allocatedBufferedSiteChartFactor,
    restrictedComplexChartDensity_apply _ _ _ _ hinj hw, Complex.ofReal_one, one_mul]

omit [NeZero period] [PseudoMetricSpace Y] in
theorem forecastBufferedCoveredSiteFactor_zero_of_cutoff_zero
    (F : (∀ j, Fin (n j) ⊕ E j → ZMod period) → Y × (LayerSamplerAxis I n → ℝ) → ℂ)
    (s : Y) (y : EuclideanJetLayers U single)
    (hy : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) y = 0) :
    forecastBufferedCoveredSiteFactor B U b S o hb bW d r hr period F s y = 0 := by
  by_cases hmem : y ∈ chart '' region
  · obtain ⟨w, hw, rfl⟩ := hmem
    rw [forecastBufferedCoveredSiteFactor_on_chart B U b S o hb bW d r hr period F s w hw,
      hy, zero_mul]
  · unfold forecastBufferedCoveredSiteFactor
    exact restrictedComplexChartDensity_zero _ _ _ _ hmem

theorem exists_forecast_buffered_cover_factor
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (F : (∀ j, Fin (n j) ⊕ E j → ZMod period) → Y × (LayerSamplerAxis I n → ℝ) → ℂ)
    {L : ℝ≥0} (hf : ∀ a, LipschitzWith L (F a)) (hf1 : ∀ a z, ‖F a z‖ ≤ 1) :
    ∃ g : Y × ((Σ j, J j) → UnitAddCircle) → ℂ,
      LipschitzWith
        (max ((L * max 1 (K * ∑ j, Cforward j * Fintype.card (J j))) *
          max 1 (period : ℝ≥0)) (4 * period)) g ∧
      (∀ z, ‖g z‖ ≤ 1) ∧
      ∀ (s : Y) (u : ∀ j, euclideanSubspace (U j)) (y : EuclideanJetLayers U single),
        (∀ j, (QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) = y j ()) →
        forecastBufferedCoveredSiteFactor B U b S o hb bW d r hr period F s y =
          2 * (allocatedBufferedTorusCutoff (R := R) U b o r hr (coveredJetAmbientTorus U d y) : ℂ) *
            g (s, fun a => (((u a.1).val a.2 / period : ℝ) : UnitAddCircle)) := by
  classical
  let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
  let coordinates := fun v : (Σ j, J j) → ℝ =>
    allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered v)
  have hcoord : LipschitzWith Lcoord coordinates := by
    simpa only [Lcoord, coordinates, mul_one, Function.comp_def] using
      (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR Cforward hforward K hK).comp
        singleSiteFromLayered_lipschitz
  have hprod : LipschitzWith (max 1 Lcoord)
      (fun p : Y × ((Σ j, J j) → ℝ) => (p.1, coordinates p.2)) := by
    simpa only [mul_one, Function.comp_def] using
      (LipschitzWith.prod_fst.prodMk (hcoord.comp LipschitzWith.prod_snd))
  let Fambient := fun a (p : Y × ((Σ j, J j) → ℝ)) => F a (p.1, coordinates p.2)
  have hFl (a) : LipschitzWith (L * max 1 Lcoord) (Fambient a) :=
    (hf a).comp hprod
  have hFb (a) (v) : ‖Fambient a v‖ ≤ (1 : ℝ≥0) := hf1 a _
  obtain ⟨g₀, hg₀, hgb, hgv⟩ := exists_parametric_layered_full_residue_covered_extension
    (fun j => euclideanSubspace (U j)) bW b hb period d hdiv Fambient
      (L * max 1 Lcoord) 1 hFl hFb
  refine ⟨fun z => g₀ z / 2, ?_, ?_, ?_⟩
  · apply lipschitz_complex_div_two
    simpa only [mul_one, Lcoord] using hg₀
  · intro z
    apply complex_div_two_norm_le
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, mul_one] using hgb z
  · intro s u y hu
    have hcut := allocatedBufferedTorusCutoff_eq_siteChart U b o r hr hR C hC hchart hbudget B S hb bW d y
    by_cases hc : allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) y = 0
    · rw [forecastBufferedCoveredSiteFactor_zero_of_cutoff_zero B U b S o hb bW d r hr period F s y hc,
        hcut, hc, mul_zero, zero_mul]
    have hy : y ∈ chart '' region := by
      by_contra hn
      exact hc (restrictedComplexChartDensity_zero _ _ _ _ hn)
    obtain ⟨w, hw, rfl⟩ := hy
    have hu' (j : Fin m) : (QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) d
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (w.1 j) ()), w.2 j ()) := hu j
    have hsmall (j : Fin m) (i : J j) :
        |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (w.1 j) ())) i| ≤ 1 / 4 :=
      (hw j (mem_univ j) () (mem_univ ())).1 i
    have hv := hgv s u (fun j => orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (w.1 j) ()))
      (fun j => w.2 j ()) hu' hsmall
    dsimp only [Fambient, coordinates] at hv
    rw [allocatedFullAmbientSiteCoordinates_layered_point (R := R) U b o
      (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())] at hv
    change g₀ _ = F (forecastBufferedFullResidue d period w)
      (s, allocatedFullMixedSiteValue (R := R) U b
        (fun j => mixedArrayRegroup _ _ _ (w.1 j) ())) at hv
    dsimp only
    rw [hv, forecastBufferedCoveredSiteFactor_on_chart B U b S o hb bW d r hr period F s w hw,
      hcut]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) (period : ℕ) [NeZero period]
variable {X : Type*} [Fintype X]

theorem exists_forecast_buffered_normalized_twist
    (hdiv : period ∣ d)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (mask : (X → ZMod period) → ℂ) (hmask : ∀ a, ‖mask a‖ ≤ 1)
    (F : (∀ j, Fin (n j) ⊕ E j → ZMod period) → (X → ℝ) × (LayerSamplerAxis I n → ℝ) → ℂ)
    {L : ℝ≥0} (hf : ∀ a, LipschitzWith L (F a)) (hf1 : ∀ a z, ‖F a z‖ ≤ 1) :
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord
    let Lg := max ((L * max 1 Lcoord) * max 1 (period : ℝ≥0)) (4 * period)
    let Lout := Lcut * period + Lg
    ∃ twist : NormalizedPolynomialTwist X (Σ j, J j) period period Lout,
      twist.modulus = period ∧ twist.cover = period ∧
      ∀ (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (hp : ∀ j e, coefficients (p j) e ∈ U j) (u : X → ℤ),
        mask (fun i => (u i : ZMod period)) *
          forecastBufferedCoveredSiteFactor B U b S o hb bW d r hr period F
            (fun i => (u i : ℝ) / N i)
            (BooleanCubeKernel.physicalSingleSiteValue U d p hp (fun i => (u i : ℝ))) =
          2 * twist.eval N p u := by
  intro Lcoord Lcut Lg Lout
  obtain ⟨g, hg, hgb, hgv⟩ := exists_forecast_buffered_cover_factor B U b S o hb bW d r hr period
    hdiv hR C hC hchart hbudget Cforward hforward K hK F hf hf1
  let χ := allocatedBufferedTorusCutoff (R := R) U b o r hr
  have hχ := allocatedBufferedTorusCutoff_range U b o r hr hR C hC hchart hbudget
  have hχL : LipschitzWith Lcut χ :=
    allocatedBufferedTorusCutoff_lipschitz U b o r hr hR C hC hchart hbudget Cforward hforward K hK
  have hχCL : LipschitzWith (Lcut * period)
      (fun z : (X → ℝ) × ((Σ j, J j) → UnitAddCircle) =>
        (χ (forecastCoverCutoffInput period z.2) : ℂ)) := by
    simpa only [one_mul, mul_one, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp
        ((hχL.comp (forecastCoverCutoffInput_lipschitz period)).comp LipschitzWith.prod_snd)
  have hχb (z : (X → ℝ) × ((Σ j, J j) → UnitAddCircle)) :
      ‖(χ (forecastCoverCutoffInput period z.2) : ℂ)‖ ≤ (1 : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ _).1]
    exact (hχ _).2
  let smooth := fun z : (X → ℝ) × ((Σ j, J j) → UnitAddCircle) =>
    (χ (forecastCoverCutoffInput period z.2) : ℂ) * g z
  have hsmooth : LipschitzWith Lout smooth := by
    simpa only [one_mul, mul_one, add_comm, Function.comp_def, smooth, Lout, Lg] using
      lipschitz_mul_of_bounds _ _ hχCL hg (Bf := 1) (Bg := 1) hχb hgb
  have hsmoothb (z) : ‖smooth z‖ ≤ 1 := by
    dsimp only [smooth]
    rw [norm_mul]
    exact (mul_le_mul (hχb z) (hgb z) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let twist : NormalizedPolynomialTwist X (Σ j, J j) period period Lout :=
    { modulus := period
      modulus_pos := Nat.pos_of_ne_zero (NeZero.ne period)
      modulus_bound := le_rfl
      cover := period
      cover_pos := Nat.pos_of_ne_zero (NeZero.ne period)
      cover_bound := le_rfl
      mask := mask
      mask_bound := hmask
      smooth := smooth
      smooth_bound := hsmoothb
      smooth_lipschitz := hsmooth }
  refine ⟨twist, rfl, rfl, ?_⟩
  intro N p hp u
  have h := hgv (fun i => (u i : ℝ) / N i)
    (BooleanCubeKernel.physicalEuclideanSitePoint U p hp (fun i => (u i : ℝ)))
    (BooleanCubeKernel.physicalSingleSiteValue U d p hp (fun i => (u i : ℝ)))
    (fun j => (BooleanCubeKernel.physicalSingleSiteValue_eq_mk U p hp d
      (fun i => (u i : ℝ)) j).symm)
  rw [BooleanCubeKernel.physicalSingleSiteValue_ambient] at h
  simp only [BooleanCubeKernel.physicalEuclideanSitePoint_apply] at h
  dsimp only [NormalizedPolynomialTwist.eval, twist, smooth]
  rw [forecastCoverCutoffInput_physicalGridFactorInput]
  rw [h]
  dsimp only [χ]
  unfold physicalGridFactorInput
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

theorem forecast_spatial_coordinate_exp_bound {τ Pτ : ℝ}
    (hτ : 0 < τ) (hPτ : 0 ≤ Pτ) (hτinv : τ⁻¹ ≤ Real.exp Pτ) :
    (max ⟨8 / τ, by positivity⟩ 1 : ℝ≥0) ≤
      ⟨Real.exp (Pτ + 8), Real.exp_nonneg _⟩ := by
  change max (8 / τ) (1 : ℝ) ≤ Real.exp (Pτ + 8)
  apply max_le
  · have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    rw [div_eq_mul_inv, Real.exp_add]
    exact (mul_le_mul_of_nonneg_left hτinv (by norm_num)).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left h8 (Real.exp_nonneg Pτ))
  · exact Real.one_le_exp_iff.mpr (by linarith)

theorem forecast_ambient_coordinate_cutoff_exp_bounds
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {Axis : Type*} [Fintype Axis]
    (forward : Fin m → ℝ≥0) (K r : ℝ≥0)
    {D PK PF : ℝ} (_hD : 0 ≤ D) (_hPK : 0 ≤ PK) (_hPF : 0 ≤ PF)
    (hdim : (∑ j, Fintype.card (J j) : ℕ) ≤ D)
    (haxes : (Fintype.card Axis : ℝ) ≤ D)
    (hforward : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (hK : (K : ℝ) ≤ Real.exp PK) (hr : 1 ≤ r) :
    let Lcoord := K * ∑ j, forward j * Fintype.card (J j)
    let Lcut := (Fintype.card Axis * normalizedSiteCutoffBound / (2 * r)) * Lcoord
    (Lcoord : ℝ) ≤ Real.exp (PK + PF + D) ∧
    (Lcut : ℝ) ≤ Real.exp (PK + PF + 2 * D + normalizedSiteCutoffBound + 1) := by
  intro Lcoord Lcut
  have hDexp : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hsum : (∑ j, (forward j : ℝ) * Fintype.card (J j)) ≤ Real.exp PF * D := by
    calc
      _ ≤ ∑ j, Real.exp PF * Fintype.card (J j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hforward j) (Nat.cast_nonneg _))
      _ = Real.exp PF * (∑ j, (Fintype.card (J j) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hdim) (Real.exp_nonneg _)
  have hc : (Lcoord : ℝ) ≤ Real.exp (PK + PF + D) := by
    dsimp only [Lcoord]
    simp only [NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_natCast]
    calc
      _ ≤ Real.exp PK * (Real.exp PF * D) :=
        mul_le_mul hK hsum (by positivity) (Real.exp_nonneg _)
      _ ≤ Real.exp PK * (Real.exp PF * Real.exp D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDexp (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = _ := by simp only [Real.exp_add]; ring
  refine ⟨hc, ?_⟩
  have hr' : (1 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (show (1 : ℝ≥0) ≤ 2 * r by nlinarith)
  have hq : ((Fintype.card Axis * normalizedSiteCutoffBound / (2 * r) : ℝ≥0) : ℝ) ≤
      Real.exp (D + normalizedSiteCutoffBound + 1) := by
    change (Fintype.card Axis : ℝ) * normalizedSiteCutoffBound / (2 * (r : ℝ)) ≤ _
    have hb : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp (normalizedSiteCutoffBound + 1) := by
      linarith [Real.add_one_le_exp ((normalizedSiteCutoffBound : ℝ) + 1)]
    calc
      _ ≤ (Fintype.card Axis : ℝ) * normalizedSiteCutoffBound :=
        div_le_self (by positivity) hr'
      _ ≤ Real.exp D * Real.exp (normalizedSiteCutoffBound + 1) :=
        mul_le_mul (haxes.trans hDexp) hb (NNReal.coe_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  change ((Fintype.card Axis * normalizedSiteCutoffBound / (2 * r) : ℝ≥0) : ℝ) * (Lcoord : ℝ) ≤ _
  calc
    _ ≤ Real.exp (D + normalizedSiteCutoffBound + 1) * Real.exp (PK + PF + D) :=
      mul_le_mul hq hc (NNReal.coe_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_preparedFixedSpatialForecastParameters
    {m : ℕ} (Dmod d : ℕ)
    {X : Type*} [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P δslice : ℝ} (hP : 1 ≤ P) (hδslice : 0 < δslice)
    (hδsliceInv : δslice⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (forward : Fin m → ℝ≥0) (K r : ℝ≥0)
    {D pcap Pscale Pbad Ppres E Pτ PK PF τ : ℝ}
    (hD : 0 ≤ D) (hDP : D ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (hdim : ((∑ j, Fintype.card (J j) : ℕ) : ℝ) ≤ D)
    (hpcap : 0 ≤ pcap) (hscale : 0 ≤ Pscale)
    (hbad : 0 ≤ Pbad) (hpres : 0 ≤ Ppres) (hE : 0 ≤ E)
    (hPτ : 0 ≤ Pτ) (hPK : 0 ≤ PK) (hPF : 0 ≤ PF)
    (hτ : 0 < τ) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hforward : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (hK : (K : ℝ) ≤ Real.exp PK) (hr : 1 ≤ r) :
    let Psm := forecastOriginalSmoothBudget m P
    let Pspatial := Pτ + 8
    let Pcoord := PK + PF + D
    let Pcut := PK + PF + 2 * D + normalizedSiteCutoffBound + 1
    let Lsp : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lcoord := K * ∑ j, forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) * Lcoord
    let W := 4 * (Pscale + 8)
    let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + W)
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let O := allocatedInactiveJointSiteLog m D (pcap + V) V (Esite + D * W) + W
    let Pperiod := V + D * O
    let Pfactor := Psm + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    0 ≤ Pin ∧ 0 ≤ V ∧ 0 ≤ Esite ∧ 0 ≤ O ∧ 0 ≤ Pnative ∧
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp V ∧
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp Esite ∧
      ∀ A₀ A₁ : (X → ℝ) ≃L[ℝ] (X → ℝ),
        inverseJacobian A₁ ≤ Real.exp P → ‖A₀.symm.toContinuousLinearMap‖ ≤ Real.exp P →
        let H := (fixedSpatialOriginalForecastCap B A₁ hδslice : ℝ) + 1
        let L := fixedSpatialOriginalForecastLip B A₀ A₁ hδslice
        H ≤ Real.exp Psm ∧ (L : ℝ) ≤ Real.exp Psm ∧
        (∀ (Rbad Qpres : ℕ) (Icap : ℝ), Icap ≤ Real.exp Pin →
          (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres →
          H * (Icap * ((((Rbad * Qpres : ℕ) : ℝ) ^
            (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
              modularRankChargeFactor m)) / T) + (T : ℝ) ^ d * δ) ≤ Real.exp (-E)) ∧
        (∀ C : ℝ, 0 ≤ C → C ≤ Real.exp Pdec →
          H * Real.exp Pin * (1 + C) ≤ Real.exp Pcap) ∧
        (∀ a : ℕ, (a : ℝ) ≤ D →
          2 * H * ((T : ℝ) ^ d * Real.exp (a * O)) ≤ Real.exp Pmass) ∧
        (∀ (a q : ℕ), (a : ℝ) ≤ D → (q : ℝ) ≤ Real.exp (V + a * O) →
          (q : ℝ) ≤ Real.exp Pnative ∧
          (((L + a * ⟨Real.exp O, Real.exp_nonneg _⟩) * Lsp : ℝ≥0) : ℝ) ≤ Real.exp Pnative) ∧
        (Lcoord : ℝ) ≤ Real.exp Pnative ∧ (Lcut : ℝ) ≤ Real.exp Pnative := by
  intro Psm Pspatial Pcoord Pcut Lsp Lcoord Lcut W Pin Pdec V Esite O Pperiod Pfactor Pnative Pmass Pcap
  have hsm : 0 ≤ Psm := (forecastOriginalSmoothBudget_bounds m (zero_le_one.trans hP)).1
  have hspatial : 0 ≤ Pspatial := by dsimp only [Pspatial]; positivity
  have hcoord : 0 ≤ Pcoord := by dsimp only [Pcoord]; positivity
  have hcut : 0 ≤ Pcut := by dsimp only [Pcut]; positivity
  have hparameters := exists_forecast_early_approximation_budget m Dmod d
    hD hpcap hscale hsm hsm hbad hpres hE hspatial hcoord hcut
  obtain ⟨hPin, hV, hEsite, hO, hN, T, δ, hT, hTv, hδ, hδ1, hδb,
    herror, hcap, hmass, hfactor, hcoordN, hcutN⟩ := hparameters
  have hgeometry := forecast_ambient_coordinate_cutoff_exp_bounds
    (J := J) (Axis := LayerSamplerAxis I n) forward K r hD hPK hPF hdim haxes hforward hK hr
  have hspatialBound : (Lsp : ℝ) ≤ Real.exp Pspatial := by
    exact NNReal.coe_le_coe.mpr (forecast_spatial_coordinate_exp_bound hτ hPτ hτinv)
  refine ⟨hPin, hV, hEsite, hO, hN, T, δ, hT, hTv, hδ, hδ1, hδb, ?_⟩
  intro A₀ A₁ hjac hinverse H L
  have hactual := fixedSpatialOriginalForecast_uniform_budget B A₀ A₁ hP hδslice
    hδsliceInv hX (haxes.trans hDP) hblocks hjac hinverse
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨hactual.1, hactual.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Rbad Qpres Icap hI hRbad hQpres
    exact herror Rbad Qpres H Icap hH hactual.1 hI hRbad hQpres
  · intro C hC hCb
    exact hcap H C hH hactual.1 hC hCb
  · intro a ha
    exact hmass a H ha hH hactual.1
  · intro a q ha hq
    exact hfactor a q L Lsp ha hq hactual.2 hspatialBound
  · exact hgeometry.1.trans hcoordN
  · exact hgeometry.2.trans hcutN

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

structure ActualFixedSpatialForecastLogs where
  sm : ℝ
  spatial : ℝ
  coord : ℝ
  cut : ℝ
  W : ℝ
  Pin : ℝ
  Pdec : ℝ
  V : ℝ
  Esite : ℝ
  O : ℝ
  period : ℝ
  factor : ℝ
  native : ℝ
  mass : ℝ
  cap : ℝ

noncomputable def actualFixedSpatialForecastLogs (m Dmod d : ℕ)
    (P D pcap Pscale Pbad Ppres E Pτ PK PF : ℝ) : ActualFixedSpatialForecastLogs :=
  let sm := forecastOriginalSmoothBudget m P
  let spatial := Pτ + 8
  let coord := PK + PF + D
  let cut := PK + PF + 2 * D + normalizedSiteCutoffBound + 1
  let W := 4 * (Pscale + 8)
  let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + W)
  let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
  let V := Pin + Pdec + (E + sm) + 3
  let Esite := E + sm + 1 + d * V
  let O := allocatedInactiveJointSiteLog m D (pcap + V) V (Esite + D * W) + W
  let period := V + D * O
  let factor := sm + D + O + 1 + spatial
  let native := period + factor + coord + cut + 1
  let mass := sm + d * V + D * O + 1
  let cap := sm + Pin + Pdec + 1
  ⟨sm, spatial, coord, cut, W, Pin, Pdec, V, Esite, O, period, factor, native, mass, cap⟩

structure ActualFixedSpatialForecastLogs.Nonnegative (q : ActualFixedSpatialForecastLogs) : Prop where
  sm : 0 ≤ q.sm
  spatial : 0 ≤ q.spatial
  coord : 0 ≤ q.coord
  cut : 0 ≤ q.cut
  W : 0 ≤ q.W
  Pin : 0 ≤ q.Pin
  Pdec : 0 ≤ q.Pdec
  V : 0 ≤ q.V
  Esite : 0 ≤ q.Esite
  O : 0 ≤ q.O
  period : 0 ≤ q.period
  factor : 0 ≤ q.factor
  native : 0 ≤ q.native
  mass : 0 ≤ q.mass
  cap : 0 ≤ q.cap

variable (m Dmod d : ℕ)
variable {P D pcap Pscale Pbad Ppres E Pτ PK PF : ℝ}
variable (hP : 1 ≤ P) (hD : 0 ≤ D) (hpcap : 0 ≤ pcap) (hscale : 0 ≤ Pscale)
variable (hbad : 0 ≤ Pbad) (hpres : 0 ≤ Ppres) (hE : 0 ≤ E)
variable (hPτ : 0 ≤ Pτ) (hPK : 0 ≤ PK) (hPF : 0 ≤ PF)

include hP hD hpcap hscale hbad hpres hE hPτ hPK hPF

theorem actualFixedSpatialForecastLogs_nonneg :
    (actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres E Pτ PK PF).Nonnegative := by
  let q := actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres E Pτ PK PF
  have hsm : 0 ≤ q.sm := (forecastOriginalSmoothBudget_bounds m (zero_le_one.trans hP)).1
  have hspatial : 0 ≤ q.spatial := by change 0 ≤ Pτ + 8; positivity
  have hcoord : 0 ≤ q.coord := by change 0 ≤ PK + PF + D; positivity
  have hcut : 0 ≤ q.cut := by
    change 0 ≤ PK + PF + 2 * D + normalizedSiteCutoffBound + 1
    positivity
  have hW : 0 ≤ q.W := by change 0 ≤ 4 * (Pscale + 8); positivity
  have hPin : 0 ≤ q.Pin := mul_nonneg hD (add_nonneg
    (allocatedInactivePointCapLog_nonneg m hD hpcap (le_refl 0)) hW)
  have hPdec : 0 ≤ q.Pdec := by
    change 0 ≤ (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    positivity
  have hV : 0 ≤ q.V := by change 0 ≤ q.Pin + q.Pdec + (E + q.sm) + 3; positivity
  have hEsite : 0 ≤ q.Esite := by change 0 ≤ E + q.sm + 1 + d * q.V; positivity
  have hO : 0 ≤ q.O := add_nonneg
    (allocatedInactiveJointLogs_nonneg m hD (add_nonneg hpcap hV) hV
      (add_nonneg hEsite (mul_nonneg hD hW))).2 hW
  have hperiod : 0 ≤ q.period := add_nonneg hV (mul_nonneg hD hO)
  have hfactor : 0 ≤ q.factor := by change 0 ≤ q.sm + D + q.O + 1 + q.spatial; positivity
  have hnative : 0 ≤ q.native := by
    change 0 ≤ q.period + q.factor + q.coord + q.cut + 1
    positivity
  have hmass : 0 ≤ q.mass := by change 0 ≤ q.sm + d * q.V + D * q.O + 1; positivity
  have hcap : 0 ≤ q.cap := by change 0 ≤ q.sm + q.Pin + q.Pdec + 1; positivity
  exact ⟨hsm, hspatial, hcoord, hcut, hW, hPin, hPdec, hV, hEsite,
    hO, hperiod, hfactor, hnative, hmass, hcap⟩

include hP hD hpcap hscale hbad hpres hE hPτ hPK hPF

theorem actualFixedSpatialForecastLogs_period_le_native (a : ℕ) (ha : (a : ℝ) ≤ D) :
    let q := actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres E Pτ PK PF
    q.V + a * q.O ≤ q.native := by
  intro q
  have hq := actualFixedSpatialForecastLogs_nonneg m Dmod d
    hP hD hpcap hscale hbad hpres hE hPτ hPK hPF
  have hperiod : q.V + a * q.O ≤ q.period :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hq.O)
  have hnative : q.period ≤ q.native := by
    change q.period ≤ q.period + q.factor + q.coord + q.cut + 1
    linarith [hq.factor, hq.coord, hq.cut]
  exact hperiod.trans hnative

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem actualFixedSpatialForecastLogs_cap_accuracy_independent
    (m Dmod d : ℕ) (P D pcap Pscale Pbad Ppres E E' Pτ PK PF : ℝ) :
    (actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres
      E Pτ PK PF).cap =
    (actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres
      E' Pτ PK PF).cap := rfl

theorem actualForecastModelPrecision
    (m Dmod d : ℕ) (P D pcap Pscale Pbad Ppres Pτ PK PF Pκ localCap : ℝ) :
    let p := max 0 (max localCap
      (Pκ + (actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale Pbad Ppres
        0 Pτ PK PF).cap))
    0 ≤ p ∧ localCap ≤ p ∧
      ∀ {u : ℝ}, 0 ≤ u →
        let E := 2 * u + 4 * p + 12
        0 ≤ E ∧
        Real.exp (Pκ + (actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale
          Pbad Ppres E Pτ PK PF).cap) ≤ Real.exp p ∧
        0 ≤ u + 2 * p + 1 := by
  intro p
  have hp : 0 ≤ p := le_max_left _ _
  have hlocal : localCap ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hcap : Pκ + (actualFixedSpatialForecastLogs m Dmod d P D pcap Pscale
      Pbad Ppres 0 Pτ PK PF).cap ≤ p :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hp, hlocal, ?_⟩
  intro u hu E
  refine ⟨by dsimp only [E]; positivity, ?_, by positivity⟩
  exact Real.exp_le_exp.mpr hcap

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ForecastBufferedIntegerDeckFactor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "single" => (fun _ : Fin m => Unit)

theorem forecastBufferedCoveredSiteFactor_integer_deck
    (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r) {Y : Type*}
    (F : (∀ j, Fin (n j) ⊕ E j → ZMod d) → Y × (LayerSamplerAxis I n → ℝ) → ℂ)
    (s : Y) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, E j → ℤ)
    (u : ∀ j, euclideanSubspace (U j))
    (hdeck : ∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (b j) (hb j)
        (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val = u j)
    (hquarter : ∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) :
    let y : EuclideanJetLayers U single := fun j _ => QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j)
    forecastBufferedCoveredSiteFactor B U b S o hb bW d r hr d F s y =
      allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (fun _ => 1) y *
        F (fun j => Sum.elim (fun i => ((w j).2 i : ZMod d))
          (fun i => (deck j i : ZMod d))) (s, allocatedFullMixedSiteValue (R := R) U b w) := by
  let z : MixedCoveredJetSource I single E n d :=
    (fun j => (fun i _ => (w j).1 i, fun i _ => (w j).2 i),
      fun j _ => integerResidueMap (E j) d (deck j))
  have hz : z ∈ mixedCoveredJetRegion (O := single) (E := E) U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
    intro j _ t _
    exact ⟨hquarter j, mem_univ _⟩
  have hchart : mixedCoveredJetChart U o b hb bW d z =
      fun j (_ : Unit) => QuotientAddGroup.mk ((d : ℝ)⁻¹ • u j) := by
    funext j t
    exact (normalizedCoveredChart_of_integer_deck (euclideanSubspace (U j)) (bW j) (b j) (hb j)
      d (u j) (orthonormalMixedChart (o j) (w j)) (deck j) (hdeck j)).symm
  have h := forecastBufferedCoveredSiteFactor_on_chart B U b S o hb bW d r hr d F s z hz
  rw [hchart] at h
  have hres : forecastBufferedFullResidue d d z = fun j =>
      Sum.elim (fun i => ((w j).2 i : ZMod d)) (fun i => (deck j i : ZMod d)) := by
    funext j i
    cases i with
    | inl i => rfl
    | inr i => exact ZMod.natCast_zmod_val (deck j i : ZMod d)
  rw [hres] at h
  exact h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedGlobalMaskedDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)

local notation "single" => (fun _ : Fin m => Unit)
local notation "siteChart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "siteRegion" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "factor" => allocatedBufferedSiteChartFactor B U b S o hb bW d r hr

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr

include hR hC hchart hbudget in
theorem allocatedBufferedRowDensityProduct_error {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (D : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ) (ε : ℝ) (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region)
    (herr : ‖((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (D
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ) -
        ∑ k, a k * ∏ s, f k s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s)‖ ≤ ε) :
    ‖cutoff (chart z) * (((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (D
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ)) -
      ∑ k, a k * ∏ s, factor (f k s) (coveredRowsSiteValue rowSets U (chart z) s)‖ ≤ ε := by
  have hsum : (∑ k, a k * ∏ s, factor (f k s) (coveredRowsSiteValue rowSets U (chart z) s)) =
      cutoff (chart z) *
        ∑ k, a k * ∏ s, f k s (allocatedRowIdealCoordinates B U b S rowSets (split z.1).2 s) := by
    simp_rw [allocatedBufferedRowIdealProduct B U b S o hb bW d r hr rowSets hR C hC hchart hbudget _ z hz]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_right (allocatedProductSiteCutoff_norm B U b S rowSets o hb bW d r hr _)
    (norm_nonneg _)).trans (by simpa only [one_mul] using herr)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

include hperiod hM hm in
theorem allocatedProductPrefactor_masked_density_error (hR : ∀ j, 0 < R j)
    {K : Type*} [Fintype K] (a : K → ℂ)
    (f : K → Finset α → MixedCoveredJetSource I (fun _ => Unit) E n d → ℂ)
    (D : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ) (ε : ℝ) (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region)
    (herr : ‖cutoff (chart z) * (((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (D
          (allocatedLongJetRealCoordinates B U b S (split z.1).2) : ℂ)) -
      ∑ k, a k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s)‖ ≤ ε) :
    ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
        (D) (chart z) -
      ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
          ∏ s, maskedSiteFactor
            (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
              fun j i => ((v.2 j () i).val : ZMod period))) label f k s
              (mixedCoveredRowsSiteValue rowSets d z s)‖ ≤
      ‖inverseNormalizer‖ *
        (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) * ε := by
  let label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) := fun s =>
    (fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period),
      fun j i => (((mixedCoveredRowsSiteValue rowSets d z s).2 j () i).val : ZMod period))
  have hmask : ‖(mask label : ℂ)‖ ≤
      M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact allocatedClippedPrefactorSiteMask_bound B U b S rowSets x y₀ q d period hperiod hM hm label
  have hcap : 0 ≤ M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hM) _) (coefficientDeckPeriodCap_nonneg rowTypes E period)
  have hV : ((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) ≠ 0 := by
    have hp : 0 < (∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) := Finset.prod_pos (fun i _ => hR i.1.val.1)
    exact_mod_cast hp.ne'
  have halgebra (c t v a : ℂ) :
      c * (t * v / (baseVolume : ℂ)) - inverseNormalizer * (t * a) =
        inverseNormalizer * t * (c * (((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) * v) - a) := by
    simp only [allocatedProductIdealNormalizer, Complex.ofReal_mul]
    by_cases hN : (baseVolume : ℂ) = 0
    · simp only [hN, zero_mul, inv_zero, div_zero, mul_zero, zero_sub, neg_zero]
    · field_simp [hN, hV]
  have hsum : (∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
      allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k *
        ∏ s, maskedSiteFactor
          (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
            fun j i => ((v.2 j () i).val : ZMod period))) label f k s
            (mixedCoveredRowsSiteValue rowSets d z s)) =
      inverseNormalizer * ((mask label : ℂ) * ∑ k, a k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s)) := by
    have hexp := maskedSiteExpansion_identity
      (fun (_ : Finset α) (v : MixedCoveredJetSource I (fun _ => Unit) E n d) =>
        (fun j i => ((v.1 j).2 i () : ZMod period), fun j i => ((v.2 j () i).val : ZMod period)))
      (fun label => (mask label : ℂ)) a f (mixedCoveredRowsSiteValue rowSets d z)
    change (∑ label, ∑ k, ((mask label : ℂ) * a k) * ∏ s, maskedSiteFactor
      (fun _ v => (fun j i => ((v.1 j).2 i () : ZMod period),
        fun j i => ((v.2 j () i).val : ZMod period))) label f k s
        (mixedCoveredRowsSiteValue rowSets d z s)) =
      (mask label : ℂ) * ∑ k, a k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s) at hexp
    rw [← hexp]
    simp only [allocatedProductMaskedIdealCoefficient, Finset.mul_sum, mul_assoc]
  rw [hsum, allocatedProductFullGridPrefactor_site_masks B U b S rowSets x y₀ q d period
    r hr hb o bW (D) hperiod z hz]
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  rw [halgebra, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmask (norm_nonneg _)) herr (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) hcap)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset α // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset α // t ∈ rowSets j} → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

include hperiod hM hm hR hC hchart hbudget in
theorem allocatedProductChartDensityApproximation_error {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (D : ((Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ v : AllocatedLongJetRows B U b S rowTypes,
      ‖((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
        (D (allocatedLongJetRealCoordinates B U b S v) : ℂ) -
        ∑ k, a k * ∏ s, f k s (allocatedRowIdealCoordinates B U b S rowSets v s)‖ ≤ ε)
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ D y -
      allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
      ‖inverseNormalizer‖ *
        (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) * ε := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedProductChartIdealApproximation_eq_mixed B U b S rowSets x y₀ q d period r hr hb o bW
      hR C hC hchart hbudget a f z hz]
    apply allocatedProductPrefactor_masked_density_error B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR a
      (fun k s v => allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f k s) (chart v)) D ε z hz
    have he := allocatedBufferedRowDensityProduct_error B U b S o hb bW d r hr rowSets
      hR C hC hchart hbudget a f D ε z hz (herr (split z.1).2)
    simpa only [mixedCoveredRowsSiteValue_chart] using he
  · rw [allocatedProductFullGridPrefactor_zero B U b S rowSets d r hr x hb o bW q y₀ D y hy,
      allocatedProductChartIdealApproximation_zero_outside B U b S rowSets x y₀ q d period r hr hb o bW
        hR C hC hchart hbudget a f y hy,
      sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hM) _)
        (coefficientDeckPeriodCap_nonneg rowTypes E period))) hε

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedProductPrefactorCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "Output" => (Σ _e : Row, Unit)

theorem exists_allocatedSlicedPhysical_supported_site_expansion
    [∀ j, DecidableEq (I j)]
    (hR : ∀ j, 0 < R j)
    (O : ℕ) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε)
    (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let Q := slicedJointDensityLogBudget O m P + P
    let C : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    ∃ z : ℕ, (z : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      ∃ (c : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (NNReal.mk (Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12)) (Real.exp_nonneg _) + C) (f k s)) ∧
        (∀ k s v, (∃ d, (4 : ℝ) < |v d|) → f k s v = 0) ∧
        ∀ v : Jet → ℝ,
          ‖((∏ o : Output, R o.1.2.val.1) : ℂ) *
              (allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width v : ℂ) -
            ∑ k, c k * ∏ t, f k t (oneCubeNormalizedSites grid (fun a => R a.1) v t)‖ ≤ ε := by
  intro Q C
  obtain ⟨χ, hone, z, hz, c, f, hc, hf, hLf, hs, herr⟩ :=
    exists_allocatedSlicedIdeal_supported_site_expansion B U basis S O hO hB lower width
      ha hδ hP haP hδP hprincipal hw hl 2 (by norm_num) hε (by norm_num only [NNReal.coe_ofNat] ; linarith) hεP
  refine ⟨z, hz, c, f, hc, hf, ?_, ?_, ?_⟩
  · convert hLf using 1; norm_num [Q, C]
  · simpa only [NNReal.coe_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hs
  · intro v
    have he := herr (oneCubeNormalizedSites grid (fun a => R a.1) v)
    have hd := allocatedSlicedPhysicalJetIdeal_normalized_coordinates B U basis S hR hB lower width v
    have hcut := allocatedSlicedPhysicalJetIdeal_cutoff B U basis S hR hB lower width hwidth
      ha hδ hprincipal hw hl χ hone v
    have hcC := congrArg Complex.ofReal hcut
    simp only [Complex.ofReal_mul, Complex.ofReal_prod] at hcC
    have hdC := congrArg Complex.ofReal hd
    simp only [Complex.ofReal_mul] at hdC
    rw [← hdC, mul_left_comm, hcC] at he
    simpa only [Complex.ofReal_prod] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "Output" => (Σ _e : Row, Unit)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin 1) (Fin.val j + 1))
local notation "BoundedJet" => (Σ a : {a // ¬grid a}, BoundedBooleanJet (Fin 1) (Fin.val (Sigma.fst (Subtype.val a)) + 1))

theorem exists_allocatedSlicedIdeal_bounded_site_expansion
    [∀ j, DecidableEq (I j)]
    (hR : ∀ j, 0 < R j)
    (O : ℕ) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε)
    (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let Q := slicedJointDensityLogBudget O m P + P
    let C : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    ∃ z : ℕ, (z : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) : ℝ) ≤
        Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (c : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (NNReal.mk (Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12)) (Real.exp_nonneg _) + C) (f k s)) ∧
        (∀ k s v, (∃ d, (4 : ℝ) < |v d|) → f k s v = 0) ∧
        ∀ v : AllocatedLongJetRows B U basis S jets,
          ‖((∏ o : BoundedJet, R o.1.val.1 : ℝ) : ℂ) *
              (allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width (allocatedOneCubeFullLongJets B U basis S v) : ℂ) -
            ∑ k, c k * ∏ t, f k t (allocatedIdealSiteCoordinates B U basis S v t)‖ ≤ ε := by
  intro Q C
  obtain ⟨z, hz, c, f, hc, hf, hLf, hs, herr⟩ :=
    exists_allocatedSlicedPhysical_supported_site_expansion B U basis S hR O hO hB lower width hwidth
      ha hδ hP haP hδP hprincipal hw hl hε hHP hεP
  have hcard : (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) : ℝ) ≤
      Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, pow_one, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hz _).trans_eq (Real.exp_nat_mul _ _).symm
  refine ⟨z, hz, hcard, c, f, hc, hf, hLf, hs, ?_⟩
  intro v
  have he := herr (allocatedOneCubeFullLongJets B U basis S v)
  have hprod : (∏ o : Output, R o.1.2.val.1) = ∏ o : BoundedJet, R o.1.val.1 := by
    exact (oneCube_endpoint_scale_product (fun a : {a // ¬grid a} => R a.val.1)).trans
      (oneCube_bounded_scale_product (fun a : {a // ¬grid a} => R a.val.1)
        (fun a => a.val.1.val + 1) (fun _ => Nat.le_add_left 1 _)).symm
  simp only [← Complex.ofReal_prod, hprod, allocatedOneCubeNormalizedSites_eq] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
local notation "grid" => allocatedGridAxis (I := I) U b S.value

theorem allocatedWholeMaskedCoveredProfile_measurable
    (w : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (f : ((Σ a : {a // ¬grid a}, O a.val.1) → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d w q f) := by
  apply allocatedCoveredProfileDensity_measurable B U b hR hσ S x
    (principalAxisRestrict grid w) (principalAxisRestrict (fun a => ¬grid a) w) rows hb o bW d
    (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  exact allocatedLongProfileDensity_measurable B U b S x rows q _ f hf

theorem allocatedWholeMaskedCoveredProfile_mean_measurable
    {A : Type*} [Fintype A] (p : FiniteProbabilityWeights A)
    (w : A → PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (f : ((Σ a : {a // ¬grid a}, O a.val.1) → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (fun y => (p.mean (fun a =>
      allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d (w a) q f y) : ℂ)) :=
  (p.mean_measurable _ (fun a =>
    allocatedWholeMaskedCoveredProfile_measurable B U b hR hσ S x rows hb o bW d (w a) q f hf)).complex_ofReal

end Erdos3.VectorPolynomial

end

section

namespace Erdos3
open scoped BigOperators Classical

def oneCubeRowsEquiv (rows : Finset (Finset (Fin 1))) (hrows : ∀ t, t ∈ rows) :
    Finset (Fin 1) ≃ rows where
  toFun t := ⟨t, hrows t⟩
  invFun t := t.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem realRowsSiteValue_oneCube (rows : Finset (Finset (Fin 1))) (hrows : ∀ t, t ∈ rows)
    (v : rows → ℝ) (t : Finset (Fin 1)) :
    realRowsSiteValue rows v t = v ⟨∅, hrows ∅⟩ + if (0 : Fin 1) ∈ t then v ⟨{0}, hrows {0}⟩ else 0 := by
  unfold realRowsSiteValue
  rw [← Fintype.sum_equiv (oneCubeRowsEquiv rows hrows)
    (fun s => v ⟨s,hrows s⟩ * (if s ⊆ t then 1 else 0))
    (fun s => v s * (if s.val ⊆ t then 1 else 0)) (fun _ => rfl)]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [huniv]
  by_cases ht : (0 : Fin 1) ∈ t <;> simp [ht]

theorem oneCube_rows_scale_product {D : Type*} [Fintype D] (R : D → ℝ)
    (rows : D → Finset (Finset (Fin 1))) (hrows : ∀ d t, t ∈ rows d) :
    (∏ o : (Σ d, ↥(rows d)), R o.1) = ∏ d, (R d)^2 := by
  have hc (d) : Fintype.card ↥(rows d) = 2 := by
    rw [← Fintype.card_congr (oneCubeRowsEquiv (rows d) (hrows d))]
    simp
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, hc]

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1))) (hrows : ∀ j t, t ∈ rowSets j)
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "jets" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

noncomputable def allocatedOneCubeRowFullJets (z : AllocatedLongJetRows B U basis S jets) : Jet → ℝ :=
  fun q => allocatedLongJetRealCoordinates B U basis S z ⟨q.1, ⟨q.2, hrows q.1.val.1 q.2⟩⟩

theorem allocatedOneCubeNormalizedSites_rows (z : AllocatedLongJetRows B U basis S jets) :
    oneCubeNormalizedSites grid (fun a => R a.1) (allocatedOneCubeRowFullJets B U basis S rowSets hrows z) =
      allocatedRowIdealCoordinates B U basis S rowSets z := by
  funext t a
  unfold allocatedRowIdealCoordinates
  rw [realRowsSiteValue_oneCube _ (hrows a.1)]
  by_cases ha : ¬grid a
  · rw [oneCubeNormalizedSites, dite_eq_left ha]
    by_cases ht : (0 : Fin 1) ∈ t
    · simp only [dite_eq_left ha, ite_eq_left ht, allocatedOneCubeRowFullJets, add_div]
    · simp only [dite_eq_left ha, ite_eq_right ht, allocatedOneCubeRowFullJets, add_zero]
  · simp only [oneCubeNormalizedSites, dite_eq_right ha, ite_self, zero_add]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "Output" => (Σ _e : Row, Unit)

variable (rowSets : Fin m → Finset (Finset (Fin 1))) (hrows : ∀ j t, t ∈ rowSets j)
local notation "jets" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "RowJet" => (Σ a : {a // ¬grid a}, {t : Finset (Fin 1) // t ∈ rowSets (Sigma.fst (Subtype.val a))})

theorem exists_allocatedSlicedIdeal_row_site_expansion
    [∀ j, DecidableEq (I j)]
    (hR : ∀ j, 0 < R j)
    (O : ℕ) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε)
    (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let Q := slicedJointDensityLogBudget O m P + P
    let C : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    ∃ z : ℕ, (z : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) : ℝ) ≤
        Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (c : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (NNReal.mk (Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12)) (Real.exp_nonneg _) + C) (f k s)) ∧
        (∀ k s v, (∃ d, (4 : ℝ) < |v d|) → f k s v = 0) ∧
        ∀ v : AllocatedLongJetRows B U basis S jets,
          ‖((∏ o : RowJet, R o.1.val.1 : ℝ) : ℂ) *
              (allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width (allocatedOneCubeRowFullJets B U basis S rowSets hrows v) : ℂ) -
            ∑ k, c k * ∏ t, f k t (allocatedRowIdealCoordinates B U basis S rowSets v t)‖ ≤ ε := by
  intro Q C
  obtain ⟨z, hz, c, f, hc, hf, hLf, hs, herr⟩ :=
    exists_allocatedSlicedPhysical_supported_site_expansion B U basis S hR O hO hB lower width hwidth
      ha hδ hP haP hδP hprincipal hw hl hε hHP hεP
  have hcard : (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) : ℝ) ≤
      Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, pow_one, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hz _).trans_eq (Real.exp_nat_mul _ _).symm
  refine ⟨z, hz, hcard, c, f, hc, hf, hLf, hs, ?_⟩
  intro v
  have he := herr (allocatedOneCubeRowFullJets B U basis S rowSets hrows v)
  have hprod : (∏ o : Output, R o.1.2.val.1) = ∏ o : RowJet, R o.1.val.1 := by
    exact (oneCube_endpoint_scale_product (fun a : {a // ¬grid a} => R a.val.1)).trans
      (oneCube_rows_scale_product (fun a : {a // ¬grid a} => R a.val.1)
        (fun a => rowSets a.val.1) (fun a => hrows a.val.1)).symm
  simp only [← Complex.ofReal_prod, hprod, allocatedOneCubeNormalizedSites_rows] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin 1)) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

variable (hrows : ∀ j t, t ∈ rowSets j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def allocatedSlicedRowIdeal
    (z : (Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) : ℝ :=
  allocatedSlicedPhysicalJetIdeal B U b S hR hB lower width
    (fun q => z ⟨q.1, ⟨q.2, hrows q.1.val.1 q.2⟩⟩)

include hperiod hM hm hR hC hchart hbudget in
theorem exists_allocated_global_masked_sliced_approximation
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hε : 0 < ε) (hHP : (4 : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let cutoffLip : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / 4
    let Q := slicedJointDensityLogBudget O m P + P
    let A := Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q)
    let maskCap := M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin k) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ A ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + cutoffLip) (f i s)) ∧
        (∀ i s v, (∃ j, (4 : ℝ) < |v j|) → f i s v = 0) ∧
        (∑ label : Finset (Fin 1) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ i,
          ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
          ‖inverseNormalizer‖ * ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ Fintype.card (Finset (Fin 1)) * maskCap * A) ∧
        (∀ label i s y,
          ‖allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s) y‖ ≤ 1) ∧
        (∀ label i s, Measurable (allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label (f i s))) ∧
        Measurable (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f) ∧
        ∀ y : EuclideanJetLayers U rowTypes,
          ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
              (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y -
            allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
            ‖inverseNormalizer‖ * maskCap * ε := by
  intro cutoffLip Q A maskCap
  obtain ⟨k, hk, hcard, a, f, ha', hf, hLf, hs, herr⟩ :=
    exists_allocatedSlicedIdeal_row_site_expansion B U b S rowSets hrows hR O hO hB lower width hwidth
      ha hδ hP haP hδP hprincipal hw hl hε hHP hεP
  refine ⟨k, hk, hcard, a, f, ha', hf, hLf, hs, ?_, ?_, ?_, ?_, ?_⟩
  · exact allocatedProductMaskedIdealCoefficient_bound B U b S rowSets x y₀ q d period hperiod hM hm a ha'
  · intro label i s y
    exact allocatedMaskedSiteChartFactor_norm B U b S o hb bW d r hr period label (f i s) (hf i s) y
  · intro label i s
    exact allocatedMaskedSiteChartFactor_measurable B U b S o hb bW d r hr period label (f i s) (hLf i s) (hf i s)
  · exact allocatedProductChartIdealApproximation_measurable B U b S rowSets x y₀ q d period r hr hb o bW a f hLf hf
  · intro y
    apply allocatedProductChartDensityApproximation_error B U b S rowSets x y₀ q d period r hr hb o bW
      hperiod hM hm hR C hC hchart hbudget a f
      (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) hε.le
    intro z
    exact herr z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1))) (hrows : ∀ j t, t ∈ rowSets j)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "rows" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "e" => (fun j => Equiv.symm (oneCubeRowsEquiv (rowSets j) (hrows j)))
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

theorem allocatedSlicedRowIdeal_measurable :
    Measurable (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) := by
  apply (allocatedSlicedPhysicalJetIdeal_measurable B U b S hR hB lower width).comp
  exact Measurable.of_eval (fun index => measurable_pi_apply _)

theorem allocatedWholeMaskedSlicedProfile_mean_measurable
    {A : Type*} [Fintype A] (p : FiniteProbabilityWeights A)
    (w : A → PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
    (q : ℕ) :
    Measurable (fun y => (p.mean (fun a => allocatedWholeMaskedCoveredProfile B U b hR hσ S x
      (fun j => (Subtype.val : rows j → Finset (Fin 1))) hb o bW d (w a) q
      (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y) : ℂ)) :=
  allocatedWholeMaskedCoveredProfile_mean_measurable B U b hR hσ S x
    (fun j => (Subtype.val : rows j → Finset (Fin 1))) hb o bW d p w q _
    (allocatedSlicedRowIdeal_measurable B U b hR S rowSets hrows hB lower width)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)] [∀ j, DecidableEq (I j)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable (hR : ∀ j, 0 < R j) (hrows : ∀ j t, t ∈ rowSets j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

omit [(index : Fin m) → DecidableEq (I index)] in
theorem allocatedSlicedRowIdeal_normalized_cap
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    {a δ P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (z : (Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ) :
    ‖((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
      (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width z : ℂ)‖ ≤
      Real.exp (slicedJointDensityLogBudget O m P) := by
  let Output := Σ _e : OneCubeActiveRow grid, Unit
  have hp : 0 < ∏ o : Output, R o.1.2.val.1 := Finset.prod_pos (fun o _ => hR _)
  have hprod : (∏ o : Output, R o.1.2.val.1) = ∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 :=
    (oneCube_endpoint_scale_product (fun a : {a // ¬grid a} => R a.val.1)).trans
      (oneCube_rows_scale_product (fun a : {a // ¬grid a} => R a.val.1)
        (fun a => rowSets a.val.1) (fun a => hrows a.val.1)).symm
  have hb := allocatedSlicedAveragedIdealDensity_uniform_bounds B U b S O hO hB lower width
    ha hδ hP haP hδP hprincipal hw hl
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, ← hprod]
  unfold allocatedSlicedRowIdeal allocatedSlicedPhysicalJetIdeal allocatedSlicedPhysicalEndpointIdeal
  rw [diagonalDensityTransport_eq, abs_of_pos hp, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  rw [abs_of_nonneg (hb.1 _).1]
  exact (hb.1 _).2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hperiod : ∀ j, integerScalarLattice {t : Finset (Fin 1) // t ∈ rowSets j} (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))).mulVecLin.range)
variable {M : ℝ} (hM : 1 ≤ M)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
  (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
  (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : {t : Finset (Fin 1) // t ∈ rowSets j} → Finset (Fin 1))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ M)

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset (Fin 1)) *
  (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4)

variable (hrows : ∀ j t, t ∈ rowSets j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

include hperiod hM hm hR hC hchart hbudget in

theorem allocatedSlicedProductPrefactor_cap
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    {a δ P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀
        (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y‖ ≤
      ‖inverseNormalizer‖ * (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) *
        Real.exp (slicedJointDensityLogBudget O m P) := by
  let aa : Empty → ℂ := fun i => i.elim
  let ff : Empty → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ := fun i => i.elim
  have herr (v : AllocatedLongJetRows B U b S rowTypes) :
      ‖((∏ q : (Σ a : {a // ¬grid a}, rowTypes a.val.1), R q.1.val.1 : ℝ) : ℂ) *
          (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width
            (allocatedLongJetRealCoordinates B U b S v) : ℂ) -
        ∑ k, aa k * ∏ s, ff k s (allocatedRowIdealCoordinates B U b S rowSets v s)‖ ≤
      Real.exp (slicedJointDensityLogBudget O m P) := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact allocatedSlicedRowIdeal_normalized_cap B U b S rowSets hR hrows hB lower width
      O hO ha hδ hP haP hδP hprincipal hw hl _
  have he := allocatedProductChartDensityApproximation_error B U b S rowSets x y₀ q d period r hr hb o bW
    hperiod hM hm hR C hC hchart hbudget aa ff
    (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width)
    (Real.exp_nonneg _) herr y
  simpa only [allocatedProductChartIdealApproximation, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.sum_const_zero, sub_zero] using he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedChartIdealModelBound
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

theorem allocatedProductChartIdealApproximation_norm_le {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (hf : ∀ k s v, ‖f k s v‖ ≤ 1) (y : EuclideanJetLayers U rowTypes) :
    ‖allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y‖ ≤
      ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
        ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k‖ := by
  unfold allocatedProductChartIdealApproximation
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro label _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, norm_prod]
  apply (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro s _
  exact allocatedMaskedSiteChartFactor_norm B U b S o hb bW d r hr period (label s) (f k s) (hf k s) _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSlicedOneCubeRowTransport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1))) (hrows : ∀ j t, t ∈ rowSets j)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "rows" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "e" => (fun j => Equiv.symm (oneCubeRowsEquiv (rowSets j) (hrows j)))
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

omit [∀ a, DecidableEq (B a)] in
theorem allocatedWholeMaskedSlicedProfile_oneCube_rows
    (w : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
    (q : ℕ) (y : EuclideanJetLayers U (fun _ => Finset (Fin 1))) :
    allocatedWholeMaskedCoveredProfile B U b hR hσ S x (fun j => (Subtype.val : rows j → Finset (Fin 1)))
      hb o bW d w q (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width)
        (euclideanJetRowsReindex e U y) =
      allocatedWholeMaskedCoveredProfile B U b hR hσ S x (fun _ => id) hb o bW d w q
        (allocatedSlicedPhysicalJetIdeal B U b S hR hB lower width) y :=
  allocatedWholeMaskedCoveredProfile_reindex_rows B U b hR hσ S x e (fun _ => id) hb o bW d w q _ y

variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, SigmaFinite (ν j)]

omit [∀ a, DecidableEq (B a)] in
theorem allocatedWholeMaskedSlicedProfile_oneCube_mean_integral
    {A : Type*} [Fintype A] (p : FiniteProbabilityWeights A)
    (w : A → PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U b S))
    (q : ℕ) (F : EuclideanJetLayers U rows → ℂ) :
    (∫ y, (p.mean (fun a => allocatedWholeMaskedCoveredProfile B U b hR hσ S x
      (fun j => (Subtype.val : rows j → Finset (Fin 1))) hb o bW d (w a) q
      (allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width) y) : ℂ) * F y
        ∂Measure.pi (fun j => Measure.pi (fun _ : rows j => ν j))) =
      ∫ y, (p.mean (fun a => allocatedWholeMaskedCoveredProfile B U b hR hσ S x (fun _ => id)
        hb o bW d (w a) q (allocatedSlicedPhysicalJetIdeal B U b S hR hB lower width) y) : ℂ) *
          F (euclideanJetRowsReindex e U y)
            ∂Measure.pi (fun j => Measure.pi (fun _ : Finset (Fin 1) => ν j)) :=
  allocatedWholeMaskedCoveredProfile_reindex_mean_integral B U b hR hσ S x e (fun _ => id)
    hb o bW d ν p w q _ F

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSlicedRowIdealSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

theorem allocatedSlicedPhysicalJetIdeal_coordinate_support
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (z : Jet → ℝ) (hz : allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z ≠ 0)
    (a₀ : {a // ¬grid a}) (t : Finset (Fin 1)) :
    |z ⟨a₀,t⟩| ≤ 4 * R a₀.val.1 := by
  let e := oneCubeJetEndpointEquiv {a // ¬grid a}
  let w : Output → ℝ := fun o => e z o / R o.1.2.val.1
  have hw0 : allocatedSlicedAveragedIdealDensity B U basis S hB lower width w ≠ 0 := by
    intro he
    apply hz
    unfold allocatedSlicedPhysicalJetIdeal allocatedSlicedPhysicalEndpointIdeal
    rw [diagonalDensityTransport_eq, oneCubeJointJetEndpoints_equiv]
    change |∏ o : Output, R o.1.2.val.1|⁻¹ * allocatedSlicedAveragedIdealDensity B U basis S hB lower width w = 0
    rw [he, mul_zero]
  have hw2 : ‖w‖ ≤ 2 := le_of_not_gt (fun h => hw0
    (allocatedSlicedAveragedIdealDensity_zero_off_ball B U basis S hB lower width hwidth ha hδ hprincipal hw hl w h))
  have hend (β : Bool) : |e z ⟨(β,a₀),()⟩| ≤ 2 * R a₀.val.1 := by
    have he := (norm_le_pi_norm w (⟨(β,a₀),()⟩ : Output)).trans hw2
    change ‖e z ⟨(β,a₀),()⟩ / R a₀.val.1‖ ≤ 2 at he
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hR _)] at he
    exact (div_le_iff₀ (hR _)).mp he
  have h₀ := hend false
  have h₁ := hend true
  simp only [e, oneCubeJetEndpointEquiv_apply, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
  fin_cases t
  · change |z ⟨a₀,∅⟩| ≤ _
    linarith only [h₀, hR a₀.val.1]
  · change |z ⟨a₀,{0}⟩| ≤ _
    have hsub : |z ⟨a₀,{0}⟩| ≤ |z ⟨a₀,∅⟩ + z ⟨a₀,{0}⟩| + |z ⟨a₀,∅⟩| := by
      have h := abs_sub_le (z ⟨a₀,∅⟩ + z ⟨a₀,{0}⟩) 0 (z ⟨a₀,∅⟩)
      simpa only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using h
    linarith only [h₀, h₁, hsub]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "gridRef" => allocatedFrozenJetReference B U b S O
local notation "longRef" => allocatedLongJetReference B U b S O
local notation "rawRef" => Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))
local notation "fg" => allocatedGridJetDensity B U b hR hσ S x u v rows

theorem allocatedFrozenProfile_mixed_integral
    (f : AllocatedLongJetRows B U b S O → ℝ) (hfm : Measurable f)
    (hf : Integrable f longRef)
    (φ : (∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) → ℂ)
    (hφ : Measurable φ) {C : ℝ} (hbound : ∀ z, ‖φ z‖ ≤ C) :
    (∫ a, ∫ z, (f z : ℂ) * φ (allocatedMixedJetReconstruct B U b S x u v rows a z)
      ∂longRef ∂allocatedFrozenCoefficientSource B U b hR hσ S) =
    ∫ z, ((fg ((split z).1) * f ((split z).2) : ℝ) : ℂ) * φ z ∂rawRef := by
  let ψ := fun p : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O =>
    (f p.2 : ℂ) * φ ((split).symm p)
  have hψ : Measurable ψ :=
    (Complex.measurable_ofReal.comp (hfm.comp measurable_snd)).mul
      (hφ.comp (split).symm.measurable)
  have hint : Measurable (fun g => ∫ z, ψ (g, z) ∂longRef) :=
    hψ.stronglyMeasurable.integral_prod_right'.measurable
  have hfg := (allocatedGridJetDensity_probability_data B U b S O hR hσ x u v rows).1
  have hprod : Integrable (fun p : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O =>
      ((fg p.1 * f p.2 : ℝ) : ℂ) * φ ((split).symm p)) ((gridRef).prod longRef) :=
    (hfg.mul_prod hf).ofReal.mul_bdd (hφ.comp (split).symm.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound _))
  calc
    _ = ∫ g, (fg g : ℂ) * (∫ z, ψ (g, z) ∂longRef) ∂gridRef := by
      change (∫ a, (fun g => ∫ z, ψ (g, z) ∂longRef)
        (allocatedFrozenJetMap B U b S x u v rows a)
        ∂allocatedFrozenCoefficientSource B U b hR hσ S) = _
      rw [← integral_map (allocatedFrozenJetMap_measurable B U b S x u v rows).aemeasurable
        hint.aestronglyMeasurable, allocatedGridJetDensity_law B U b S O hR hσ x u v rows,
        realDensityMeasure_integral_complex gridRef fg
          (allocatedGridJetDensity_measurable B U b hR hσ S x u v rows)
          (fun z => (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows z).1)]
    _ = ∫ g, ∫ z, ((fg g * f z : ℝ) : ℂ) * φ ((split).symm (g, z)) ∂longRef ∂gridRef := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun g => by
        calc
          _ = ∫ z, (fg g : ℂ) * ψ (g, z) ∂longRef :=
            (integral_const_mul (fg g : ℂ) (fun z => ψ (g, z))).symm
          _ = _ := integral_congr_ae (Filter.Eventually.of_forall
            (fun z => by simp only [ψ, Complex.ofReal_mul, mul_assoc])))
    _ = ∫ p, ((fg p.1 * f p.2 : ℝ) : ℂ) * φ ((split).symm p) ∂(gridRef).prod longRef :=
      (integral_prod _ hprod).symm
    _ = _ := by
      have he := coefficientJetAxisSplit_measurePreserving O I n grid
      have hh := he.integral_comp (split).measurableEmbedding
        (fun p => ((fg p.1 * f p.2 : ℝ) : ℂ) * φ ((split).symm p))
      simpa only [allocatedFrozenJetReference, allocatedLongJetReference,
        MeasurableEquiv.symm_apply_apply] using hh.symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "gridRef" => allocatedFrozenJetReference B U b S O
local notation "longRef" => allocatedLongJetReference B U b S O
local notation "mixedRef" => Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := O) (E := Q) (n := n) d
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)
local notation "fg" => allocatedGridJetDensity B U b hR hσ S x u v₀ rows
local notation "fd" => coefficientDeckJetDensity (B := Q) root dirs rows d
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)

omit [Fintype α] in
theorem allocatedCoveredDeck_density_test
    (F : EuclideanJetLayers U O → ℂ)
    (t : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    (∫ r, F (chart (t, coefficientDeckJetMap root dirs rows d r)) ∂(deck).toMeasure) =
      ∫ r, (fd r : ℂ) * F (chart (t, r))
        ∂(PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure := by
  have he := coefficientDeckJetDensity_integral
    (K := LayerSamplerVariables G I n B) (O := O) (B := Q)
    root dirs rows d (fun r => F (chart (t, r)))
  convert he using 1
  apply congrArg (fun p : PMF (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d) =>
    ∫ r, F (chart (t, coefficientDeckJetMap root dirs rows d r)) ∂p.toMeasure)
  exact congrArg (fun i : Fintype (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d) =>
    @PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d) i _)
      (Subsingleton.elim _ _)

omit [Fintype α] in
theorem allocatedCoveredProfile_raw_integral
    (f : AllocatedLongJetRows B U b S O → ℝ) (hfm : Measurable f)
    (hf : Integrable f longRef)
    (F : EuclideanJetLayers U O → ℂ) (hF : Measurable F)
    {C : ℝ} (hbound : ∀ z, ‖F z‖ ≤ C) :
    (∫ a, ∫ z, (f z : ℂ) *
      allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d (fun p => F p.2) a z
      ∂longRef ∂allocatedFrozenCoefficientSource B U b hR hσ S) =
    ∫ z, (allocatedGridlessWeightedKernel B U b S x u v₀ rows (Q := Q) d fg f z : ℂ) *
      F (chart z) ∂raw := by
  let φ := fun t : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ) =>
    ∫ r, F (chart (t, coefficientDeckJetMap root dirs rows d r)) ∂(deck).toMeasure
  have hchart : Measurable chart :=
    (coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := O) (B := Q) (n := n) U o d)
  have hφ : Measurable φ := finitePMF_integral_measurable deck _
    (fun r => hF.comp (hchart.comp (measurable_id.prodMk measurable_const)))
  have hφb : ∀ t, ‖φ t‖ ≤ C := fun t => finitePMF_integral_norm_le deck _ (fun r => hbound _)
  have hφeq (t) : φ t = ∫ r, (fd r : ℂ) * F (chart (t, r)) ∂(PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure := by
    exact allocatedCoveredDeck_density_test B U b S x u v₀ rows Q hb o bW d F t
  have hi := (allocatedGridlessWeightedKernel_mass_data B U b S x u v₀ rows (Q := Q) d fg f
    (allocatedGridJetDensity_probability_data B U b S O hR hσ x u v₀ rows).1 hf).1
  have hprod : Integrable (fun z : MixedCoveredJetSource I O Q n d =>
      (allocatedGridlessWeightedKernel B U b S x u v₀ rows (Q := Q) d fg f z : ℂ) *
        F (chart z)) raw :=
    hi.ofReal.mul_bdd (hF.comp hchart).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => hbound _))
  calc
    _ = ∫ t, ((fg ((split t).1) * f ((split t).2) : ℝ) : ℂ) * φ t ∂mixedRef :=
      allocatedFrozenProfile_mixed_integral B U b S O hR hσ x u v₀ rows f hfm hf φ hφ hφb
    _ = ∫ t, ∫ r,
        (allocatedGridlessWeightedKernel B U b S x u v₀ rows (Q := Q) d fg f (t, r) : ℂ) *
          F (chart (t, r)) ∂(PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure ∂mixedRef := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change ((fg ((split t).1) * f ((split t).2) : ℝ) : ℂ) * φ t = _
      rw [hφeq t]
      rw [← integral_const_mul (((fg ((split t).1) * f ((split t).2) : ℝ) : ℂ))]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun r => by
        simp only [allocatedGridlessWeightedKernel, Complex.ofReal_mul, mul_assoc])
    _ = _ := (integral_prod _ hprod).symm

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

omit [Fintype α] in
include hΩm hΩ in
theorem allocatedCoveredProfile_test_integral
    (f : AllocatedLongJetRows B U b S O → ℝ) (hfm : Measurable f)
    (hf : Integrable f longRef) (hf0 : ∀ z, 0 ≤ f z)
    (hfs : ∀ z ∉ mixedCoveredJetRegion (E := Q) U o b d Ω,
      allocatedGridlessWeightedKernel B U b S x u v₀ rows (Q := Q) d fg f z = 0)
    (F : EuclideanJetLayers U O → ℂ) (hF : Measurable F)
    {C : ℝ} (hbound : ∀ z, ‖F z‖ ≤ C) :
    (∫ a, ∫ z, (f z : ℂ) *
      allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d (fun p => F p.2) a z
      ∂longRef ∂allocatedFrozenCoefficientSource B U b hR hσ S) =
    ∫ y, (allocatedCoveredProfileDensity B U b hR hσ S x u v₀ rows hb o bW d Ω f y : ℂ) *
      F y ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)) := by
  rw [allocatedCoveredProfile_raw_integral B U b hR hσ S x u v₀ rows Q hb o bW d f hfm hf F hF hbound]
  have hm := allocatedGridlessWeightedKernel_measurable B U b S x u v₀ rows (Q := Q) d fg f
    (allocatedGridJetDensity_measurable B U b hR hσ S x u v₀ rows) hfm
  have h0 (z : MixedCoveredJetSource I O Q n d) :
      0 ≤ allocatedGridlessWeightedKernel B U b S x u v₀ rows (Q := Q) d fg f z :=
    mul_nonneg (mul_nonneg
      (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v₀ rows _).1 (hf0 _))
      (coefficientDeckJetDensity_nonneg root dirs rows d _)
  have he := mixedCoveredJet_normalized_complex_integral U o b hb bW d ν Ω hΩm hΩ _ hm h0 hfs F hF
  have hid : (fun z : MixedCoveredJetSource I O Q n d =>
      allocatedGridlessWeightedKernel B U b S x u v₀ rows (Q := Q) d fg f z /
        coveredJetArrayScale (O := O) U) =
      (fun z => allocatedCoveredFixedFactor B U b hR hσ S x u v₀ rows Q d z.1 z.2 * f ((split z.1).2)) := by
    funext z
    change fg ((split z.1).1) * f ((split z.1).2) * fd z.2 / coveredJetArrayScale (O := O) U =
      (fg ((split z.1).1) * fd z.2 / coveredJetArrayScale (O := O) U) * f ((split z.1).2)
    ring
  rw [hid] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "gridRef" => allocatedFrozenJetReference B U b S O
local notation "longRef" => allocatedLongJetReference B U b S O
local notation "mixedRef" => Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := O) (E := Q) (n := n) d
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)
local notation "fg" => allocatedGridJetDensity B U b hR hσ S x u v₀ rows
local notation "fd" => coefficientDeckJetDensity (B := Q) root dirs rows d
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)

theorem allocatedGridlessWeightedKernel_quarter_support
    (hσ1 : ∀ j, σ j ≤ 1)
    (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (f : AllocatedLongJetRows B U b S O → ℝ)
    (hs : ∀ z, f z ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
      |allocatedLongJetRealCoordinates B U b S z ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (z : MixedCoveredJetSource I O Q n d)
    (hz : allocatedGridlessWeightedKernel B U b S x u v₀ rows (Q := Q) d fg f z ≠ 0) :
    z ∈ mixedCoveredJetRegion (E := Q) U o b d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)) := by
  have hmul : fg ((split z.1).1) * f ((split z.1).2) ≠ 0 :=
    (mul_ne_zero_iff.mp hz).1
  have hg := (mul_ne_zero_iff.mp hmul).1
  have hl := hs _ (mul_ne_zero_iff.mp hmul).2
  have hr (j : Fin m) (t : O j) (i : I j) : |(z.1 j).1 i t| ≤ T j * R j :=
    hl ⟨⟨j, Sum.inl i⟩, by change ¬False; exact not_false⟩ t
  have hi (j : Fin m) (t : O j) (i : Fin (n j)) :
      |((z.1 j).2 i t : ℝ) / basisAxisScale (b j) i| ≤ T j * R j := by
    by_cases ha : grid ⟨j, Sum.inr i⟩
    · exact (allocatedGridJetDensity_scaled_support_bound B U b hR hσ S x u v₀ rows z.1 hg j
        (hσ1 j) i ha t).trans (mul_le_mul_of_nonneg_right (hsource j) (hR j).le)
    · exact hl ⟨⟨j, Sum.inr i⟩, ha⟩ t
  intro j _ t _
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  have hn : ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j t).1‖ ≤ 1 / 4 :=
    (mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j) (hC j)
      (mul_nonneg (hT j) (hR j).le) (hchart j) _ _ (hr j t) (hi j t)).trans (hbudget j)
  have hc : |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j t).1 i| ≤
      ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d z j t).1‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le
      (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d z j t).1) i
  exact hc.trans hn

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))
local notation "ideal" => allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
local notation "reference" => allocatedLongJetReference B U basis S jetRows

theorem allocatedSlicedCoveredProfile_test_integral
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hRbound : ∀ j, R j ≤ Real.exp P) (hInv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (modulus : ℕ)
    (residue : ∀ j, Matrix (Finset (Fin 1)) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {Cmask : ℝ} (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x (fun _ => id) j modulus (residue j) z ≤ Cmask)
    (hσ1 : ∀ j, σ j ≤ 1)
    (T : Fin m → ℝ) (hT : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (F : EuclideanJetLayers U jetRows → ℂ) (hF : Measurable F)
    {CF : ℝ} (hFb : ∀ z, ‖F z‖ ≤ CF) :
    let f := allocatedLongProfileDensity B U basis S x (fun _ => id) modulus residue ideal
    (∫ a₀, ∫ z, (f z : ℂ) * allocatedCoveredFixedTest B U basis S x u v₀ (fun _ => id)
      Q hb o bW d (fun p => F p.2) a₀ z ∂reference ∂allocatedFrozenCoefficientSource B U basis hR hσ S) =
      ∫ y, (allocatedCoveredProfileDensity B U basis hR hσ S x u v₀ (fun _ => id) hb o bW d
        (fun j (_ : Finset (Fin 1)) => standardLatticeClosedQuarterBox (J j)) f y : ℂ) * F y
          ∂Measure.pi (fun j => Measure.pi (fun _ : Finset (Fin 1) => ν j)) := by
  intro f
  have hfm : Measurable f := allocatedLongProfileDensity_measurable B U basis S x (fun _ => id)
    modulus residue ideal (allocatedSlicedPhysicalJetIdeal_measurable B U basis S hR hB lower width)
  have hfi : Integrable f reference := allocatedSlicedLongProfile_integrable B U basis S x hR hB lower width
    O hO hwidth ha hδ hP haP hδP hprincipal hw hl hRbound hInv modulus residue hCmask hmask
  have hf0 : ∀ z, 0 ≤ f z := allocatedLongProfileDensity_nonneg B U basis S x (fun _ => id)
    modulus residue ideal
      (allocatedSlicedPhysicalJetIdeal_probability B U basis S hR hB lower width ha hδ hprincipal hw hl).1
      (fun j z => (hmask j z).1)
  apply allocatedCoveredProfile_test_integral B U basis hR hσ S x u v₀ (fun _ => id) Q hb o bW d ν
    (fun j (_ : Finset (Fin 1)) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) f hfm hfi hf0 ?_ F hF hFb
  intro z hz
  by_contra hn
  apply hz
  apply allocatedGridlessWeightedKernel_quarter_support B U basis hR hσ S x u v₀ (fun _ => id) Q o d
    hσ1 T (fun j => le_trans (by norm_num) (hT j)) hsource C hC hchart hbudget f ?_ z hn
  intro w hwne a₀ t
  have hi := allocatedLongProfileDensity_ne_zero B U basis S x (fun _ => id) modulus residue ideal w hwne
  exact (allocatedSlicedPhysicalJetIdeal_coordinate_support B U basis S hR hB lower width
    hwidth ha hδ hprincipal hw hl _ hi a₀ t).trans
      (mul_le_mul_of_nonneg_right (hT _) (hR _).le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))
local notation "ideal" => allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
local notation "reference" => allocatedLongJetReference B U basis S jetRows

theorem allocatedSlicedCoveredProfile_mean_test_integral
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hRbound : ∀ j, R j ≤ Real.exp P) (hInv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (modulus : ℕ)
    (weights : FiniteProbabilityWeights (PrincipalAxisTuples (α := Fin 1)
      (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)))
    (residue : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
      (allocatedPrincipalSides B U basis S) → ∀ j, Matrix (Finset (Fin 1)) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {Cmask : ℝ} (hCmask : 1 ≤ Cmask)
    (hmask : ∀ u j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j modulus (residue u j) z ∧
      allocatedIntegerKernelMask B U basis S x (fun _ => id) j modulus (residue u j) z ≤ Cmask)
    (hσ1 : ∀ j, σ j ≤ 1)
    (T : Fin m → ℝ) (hT : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (F : EuclideanJetLayers U jetRows → ℂ) (hF : Measurable F)
    {CF : ℝ} (hFb : ∀ z, ‖F z‖ ≤ CF) :

    let f := fun u => allocatedLongProfileDensity B U basis S x (fun _ => id) modulus (residue u) ideal
    weights.complexMean (fun u => ∫ a₀, ∫ z, (f u z : ℂ) *
      allocatedCoveredFixedTest B U basis S x u v₀ (fun _ => id) Q hb o bW d
        (fun p => F p.2) a₀ z ∂reference ∂allocatedFrozenCoefficientSource B U basis hR hσ S) =
      ∫ y, (weights.mean (fun u => allocatedCoveredProfileDensity B U basis hR hσ S x u v₀ (fun _ => id)
        hb o bW d (fun j (_ : Finset (Fin 1)) => standardLatticeClosedQuarterBox (J j)) (f u) y) : ℂ) * F y
          ∂Measure.pi (fun j => Measure.pi (fun _ : Finset (Fin 1) => ν j)) := by
  intro f
  let profile := fun u => allocatedCoveredProfileDensity B U basis hR hσ S x u v₀ (fun _ => id)
    hb o bW d (fun j (_ : Finset (Fin 1)) => standardLatticeClosedQuarterBox (J j)) (f u)
  have hi u : Integrable (fun y => (profile u y : ℂ) * F y)
      (Measure.pi (fun j => Measure.pi (fun _ : Finset (Fin 1) => ν j))) := by
    have hfm : Measurable (f u) := allocatedLongProfileDensity_measurable B U basis S x (fun _ => id)
      modulus (residue u) ideal (allocatedSlicedPhysicalJetIdeal_measurable B U basis S hR hB lower width)
    have hfi : Integrable (f u) reference := allocatedSlicedLongProfile_integrable B U basis S x hR hB lower width
      O hO hwidth ha hδ hP haP hδP hprincipal hw hl hRbound hInv modulus (residue u) hCmask (hmask u)
    exact (allocatedCoveredProfileDensity_integrable B U basis hR hσ S x u v₀ (fun _ => id) hb o bW d
      (fun j (_ : Finset (Fin 1)) => standardLatticeClosedQuarterBox (J j))
      (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) ν (f u) hfm hfi).ofReal.mul_bdd
        hF.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
  calc
    _ = weights.complexMean (fun u => ∫ y, (profile u y : ℂ) * F y
        ∂Measure.pi (fun j => Measure.pi (fun _ : Finset (Fin 1) => ν j))) := by
      apply congrArg weights.complexMean
      funext u
      exact allocatedSlicedCoveredProfile_test_integral B U basis S x u hR hB lower width hσ v₀ Q hb o bW d ν
        O hO hwidth ha hδ hP haP hδP hprincipal hw hl hRbound hInv modulus (residue u) hCmask (hmask u)
        hσ1 T hT hsource C hC hchart hbudget F hF hFb
    _ = ∫ y, weights.complexMean (fun u => (profile u y : ℂ) * F y)
        ∂Measure.pi (fun j => Measure.pi (fun _ : Finset (Fin 1) => ν j)) :=
      (weights.integral_complexMean _ _ hi).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => weights.complexMean_ofReal_mul _ _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)] [∀ j, DecidableEq (I j)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin 1)))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin 1)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable (hR : ∀ j, 0 < R j) (hrows : ∀ j t, t ∈ rowSets j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

omit [∀ index, DecidableEq (I index)] in
theorem allocatedSlicedRowIdeal_coordinate_support
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (z : (Σ a : {a // ¬grid a}, rowTypes a.val.1) → ℝ)
    (hz : allocatedSlicedRowIdeal B U b S rowSets hR hrows hB lower width z ≠ 0)
    (a₀ : {a // ¬grid a}) (t : rowTypes a₀.val.1) :
    |z ⟨a₀,t⟩| ≤ 4 * R a₀.val.1 :=
  allocatedSlicedPhysicalJetIdeal_coordinate_support B U b S hR hB lower width hwidth ha hδ
    hprincipal hw hl (fun q => z ⟨q.1, ⟨q.2, hrows q.1.val.1 q.2⟩⟩) hz a₀ t.val

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedFiniteModelComparison
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory

theorem uniform_complex_approximation_test {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X → ℂ) (hf : Integrable f μ) (hg : Measurable g)
    {ε : ℝ} (he : ∀ x, ‖f x - g x‖ ≤ ε)
    (φ : X → ℂ) (hφ : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    Integrable g μ ∧
      ‖(∫ x, f x * φ x ∂μ) - ∫ x, g x * φ x ∂μ‖ ≤ ε := by
  have hd : Integrable (fun x => f x - g x) μ :=
    Integrable.of_bound (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) ε
      (Filter.Eventually.of_forall he)
  have hgi : Integrable g μ :=
    (hf.sub hd).congr (Filter.Eventually.of_forall (fun x => sub_sub_cancel (f x) (g x)))
  refine ⟨hgi, ?_⟩
  have hfiφ := hf.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hgiφ := hgi.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  rw [← integral_sub hfiφ hgiφ]
  have hp (x) : ‖f x * φ x - g x * φ x‖ ≤ ε := by
    rw [← sub_mul, norm_mul]
    exact ((mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans_eq (mul_one _)).trans (he x)
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all μ hp)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

omit [∀ index, DecidableEq (I index)] [∀ axis, DecidableEq (B axis)] [Fintype α] in
theorem allocatedWholeMaskedCoveredProfile_join
    (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U b S))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U b S))
    (q : ℕ) (f : ((Σ a : {a // ¬grid a}, O a.val.1) → ℝ) → ℝ) :
    allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
      (principalAxisJoin grid u v) q f =
    allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter
      (allocatedLongProfileDensity B U b S x rows q
        (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) q) f) := by
  simp only [allocatedWholeMaskedCoveredProfile, principalAxisRestrict_join_left,
    principalAxisRestrict_join_right]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : AllocatedFrozenCoefficients B U basis S × EuclideanJetLayers U (fun _ : Fin m => Finset (Fin 1)) → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := Fin 1) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedSlicedCoveredExpectation B U basis hR hσ S x Q hb o bW d F
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedWholeCovered_point_comparison
    (u : GridTuples)
    (hucube : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun a => (u j a : ℤ)))
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card (Fin 1) + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant (Fin 1) * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (selection : Fin 1 ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hσ1 : ∀ j, σ j ≤ 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B (Fin 1) jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (Finset (Fin 1)) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) id).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ≤ Cmask)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
    let law := containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize
    let outputResidue := fun (u : GridTuples) j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    ‖(∫ p, law.complexMean (fun v =>
        F (Prod.fst ((allocatedCoefficientSplit B U basis S) (Prod.fst p)),
          euclideanCoefficientJetMap U (wholeRoot (principalAxisJoin grid u v)) (wholeDirs (principalAxisJoin grid u v)) (fun _ => id)
            (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) (Prod.fst p) (Prod.snd p))))
        ∂(Measure.prod source (PMF.toMeasure deck))) - ∫ a₀, ∫ z,
      (allocatedLongProfileDensity B U basis S x (fun _ => id) modulus (outputResidue u) ideal z : ℂ) *
        allocatedCoveredFixedTest B U basis S x u v₀ (fun _ => id) Q hb o bW d F a₀ z
      ∂reference ∂frozenSource‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P) + 1)^
        Fintype.card (Σ _ : LayerSamplerAxis I n, Finset (Fin 1)) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * (bound : ℝ) + εcoef)^Fintype.card {a // ¬grid a}) +
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (modulus : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro lower width ideal law outputResidue radius Ki select
  have hc := allocatedSlicedOriginalCovered_ideal_comparison B U basis hR hσ S x u s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d F
  have hc := hc step H c hstep hH hδ hsubset hdense modulus hm residue hsize hsmall hε hmesh
  have hc := hc N O hN hO hB hx hucube ha hδone hη hprincipal A hTransition hσsmall haP hδP selection hgood hσ1 (e := e) (εcoef := εcoef)
  have hc := hc he hεcoef hεe hlarge hperiod
  have hc := hc v₀ hv₀ (mesh := mesh) (Cmask := Cmask)
  have hc := hc hmesh0 hmesh1 hscaleMesh hCmask (hmask u) hF hFbound
  exact hc

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : AllocatedFrozenCoefficients B U basis S × EuclideanJetLayers U (fun _ : Fin m => Finset (Fin 1)) → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := Fin 1) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedSlicedCoveredExpectation B U basis hR hσ S x Q hb o bW d F
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedWholeCovered_ideal_comparison
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card (Fin 1) + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant (Fin 1) * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (selection : Fin 1 ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hσ1 : ∀ j, σ j ≤ 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B (Fin 1) jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (Finset (Fin 1)) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) id).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ≤ Cmask)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
    let _ := containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize
    let outputResidue := fun (u : GridTuples) j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    ‖actual - FiniteProbabilityWeights.complexMean gridLaw (fun u => ∫ a₀, ∫ z,
      (allocatedLongProfileDensity B U basis S x (fun _ => id) modulus (outputResidue u) ideal z : ℂ) *
        allocatedCoveredFixedTest B U basis S x u v₀ (fun _ => id) Q hb o bW d F a₀ z
      ∂reference ∂frozenSource)‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P) + 1)^
        Fintype.card (Σ _ : LayerSamplerAxis I n, Finset (Fin 1)) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * (bound : ℝ) + εcoef)^Fintype.card {a // ¬grid a}) +
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (modulus : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro lower width ideal law outputResidue radius Ki select
  let f := fun (p : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
      CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
      (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U basis S)) =>
    F (((allocatedCoefficientSplit B U basis S) p.1).1,
      euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) (fun _ => id)
        (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2))
  have hf (y) : Integrable (fun p => f p y) ((source).prod (deck).toMeasure) :=
    allocatedSlicedCoveredIntegrand_integrable B U basis hR hσ S x Q hb o bW d F y hF hFbound
  apply containedSupportedProgressionLaw_integral_comparison B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
    ((source).prod (deck).toMeasure) f hf
  intro u hu
  have hucube := containedSupportedProgressionAxisLaw_cube_support B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid u hu
  have heq := containedSupportedProgressionAxisLaw_eq_of_size B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus hm r₀ hcell
    (fun a => ¬grid a) hsize
  rw [heq]
  exact allocatedSlicedWholeCovered_point_comparison B U basis hR hσ S x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d F H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ u hucube
    hstep hH hδ hdense hm hsize hsmall hε hmesh N O hN hO hB hx
    ha hδone hη hprincipal A hTransition hσsmall haP hδP selection hgood hσ1
    he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask hF hFbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : EuclideanJetLayers U (fun _ : Fin m => Finset (Fin 1)) → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := Fin 1) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedSlicedCoveredExpectation B U basis hR hσ S x Q hb o bW d (F ∘ Prod.snd)
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedWholeCovered_profile_comparison
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card (Fin 1) + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant (Fin 1) * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (selection : Fin 1 ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hσ1 : ∀ j, σ j ≤ 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B (Fin 1) jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (Finset (Fin 1)) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) id).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ≤ Cmask)
    (T : Fin m → ℝ) (hT : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
    let _ := containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize
    let _ := fun (u : GridTuples) j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    ‖actual - (∫ y, ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile
        B U basis hR hσ S x (fun _ => id) hb o bW d (principalAxisJoin grid u v₀) modulus ideal y) : ℂ) * F y
      ∂Measure.pi (fun j => Measure.pi (fun _ : Finset (Fin 1) => ν j)))‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P) + 1)^
        Fintype.card (Σ _ : LayerSamplerAxis I n, Finset (Fin 1)) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * (bound : ℝ) + εcoef)^Fintype.card {a // ¬grid a}) +
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (modulus : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro lower width ideal law outputResidue radius Ki select
  have hg (a) (p) := progression_slice_endpoint_geometry (c ⟨a,p⟩)
    (positiveLengths _) (hstep _) (hH _) hδ (hsubset _) (hdense _)
  have hw (a) (p) : |lower a p| + |width a p| ≤ 1 := (hg a p).2.2.1
  have hl (a) (p) : 0 ≤ lower a p := (hg a p).1
  have hwδ (a) (p) : δ / 2 ≤ width a p := (hg a p).2.1
  have ht := allocatedSlicedCoveredProfile_mean_test_integral B U basis S x hR hB lower width hσ v₀ Q hb o bW d ν
    O hO hw ha (half_pos hδ) hP haP hδP hprincipal hwδ hl hRP hRi modulus gridLaw outputResidue
    hCmask hmask hσ1 T hT hsource C hC hchart hbudget F hF hFbound
  have h := allocatedSlicedWholeCovered_ideal_comparison B U basis hR hσ S x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d (fun p => F p.2)
    H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell hstep hH hδ hdense hm hsize hsmall hε hmesh
    N O hN hO hB hx ha hδone hη hprincipal A hTransition hσsmall haP hδP selection hgood hσ1
    he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask
    (hF.comp measurable_snd) (fun p => hFbound p.2)
  change ‖actual - (gridLaw).complexMean (fun u => ∫ a₀, ∫ z,
    (allocatedLongProfileDensity B U basis S x (fun _ => id) modulus (outputResidue u) ideal z : ℂ) *
      allocatedCoveredFixedTest B U basis S x u v₀ (fun _ => id) Q hb o bW d (fun p => F p.2) a₀ z
        ∂reference ∂frozenSource)‖ ≤ _ at h
  rw [ht] at h
  simpa only [allocatedWholeMaskedCoveredProfile_join] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

theorem allocatedFiniteSourceModel_integrable
    (μ : Measure (EuclideanJetLayers U rowTypes)) [IsProbabilityMeasure μ]
    {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    {L : ℝ≥0} (hLf : ∀ k s, LipschitzWith L (f k s)) (hf : ∀ k s v, ‖f k s v‖ ≤ 1)
    (e : {a // grid a} → ScalarSiteExpansion (Finset α))
    {Nt V Cc Hs : {a // grid a} → ℝ} {Lg : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a)) :
    Integrable (fun y =>
      allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
        allocatedFullGridChartModel B U b S rowSets d hb o bW e y) μ := by
  let model := fun y =>
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
      allocatedFullGridChartModel B U b S rowSets d hb o bW e y
  have hm : Measurable model :=
    (allocatedProductChartIdealApproximation_measurable B U b S rowSets x y₀ q d period r hr hb o bW a f hLf hf).mul
      (allocatedFullGridChartModel_measurable B U b S rowSets d hb o bW e)
  let Csum := ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
    ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k‖
  have hmBound (y) : ‖model y‖ ≤ Csum * ∏ a, Cc a := by
    dsimp only [model]
    rw [norm_mul]
    exact mul_le_mul
      (allocatedProductChartIdealApproximation_norm_le B U b S rowSets x y₀ q d period r hr hb o bW a f hf y)
      (allocatedFullGridChartModel_norm_le B U b S rowSets d hb o bW e he y)
      (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  have hmi : Integrable model μ := Integrable.of_bound hm.aestronglyMeasurable
    (Csum * ∏ a, Cc a) (Filter.Eventually.of_forall hmBound)
  exact hmi

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

theorem allocatedFiniteSourceModel_test_error
    (μ : Measure (EuclideanJetLayers U rowTypes)) [IsProbabilityMeasure μ]
    {K : Type*} [Fintype K]
    (a : K → ℂ) (f : K → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    {L : ℝ≥0} (hLf : ∀ k s, LipschitzWith L (f k s)) (hf : ∀ k s v, ‖f k s v‖ ≤ 1)
    (e : {a // grid a} → ScalarSiteExpansion (Finset α))
    {Nt V Cc Hs : {a // grid a} → ℝ} {Lg : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a))
    (source : EuclideanJetLayers U rowTypes → ℂ) (hsource : Measurable source)
    {ε : ℝ}
    (herr : ∀ y, ‖source y -
      allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
        allocatedFullGridChartModel B U b S rowSets d hb o bW e y‖ ≤ ε)
    (φ : EuclideanJetLayers U rowTypes → ℂ) (hφ : Measurable φ) (hφb : ∀ y, ‖φ y‖ ≤ 1) :
    Integrable source μ ∧
      ‖(∫ y, source y * φ y ∂μ) - ∫ y,
        (allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
          allocatedFullGridChartModel B U b S rowSets d hb o bW e y) * φ y ∂μ‖ ≤ ε := by
  let model := fun y =>
    allocatedProductChartIdealApproximation B U b S rowSets x y₀ q d period r hr hb o bW a f y *
      allocatedFullGridChartModel B U b S rowSets d hb o bW e y
  have hm : Measurable model :=
    (allocatedProductChartIdealApproximation_measurable B U b S rowSets x y₀ q d period r hr hb o bW a f hLf hf).mul
      (allocatedFullGridChartModel_measurable B U b S rowSets d hb o bW e)
  let Csum := ∑ label : Finset α → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)), ∑ k,
    ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label k‖
  have hmBound (y) : ‖model y‖ ≤ Csum * ∏ a, Cc a := by
    dsimp only [model]
    rw [norm_mul]
    exact mul_le_mul
      (allocatedProductChartIdealApproximation_norm_le B U b S rowSets x y₀ q d period r hr hb o bW a f hf y)
      (allocatedFullGridChartModel_norm_le B U b S rowSets d hb o bW e he y)
      (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  have hmi : Integrable model μ := Integrable.of_bound hm.aestronglyMeasurable
    (Csum * ∏ a, Cc a) (Filter.Eventually.of_forall hmBound)
  obtain ⟨hs, ht⟩ := uniform_complex_approximation_test μ model source hmi hsource
    (fun y => by simpa only [norm_sub_rev] using herr y) φ hφ hφb
  exact ⟨hs, by simpa only [norm_sub_rev] using ht⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (rowSets : Fin m → Finset (Finset (Fin 1))) (hrows : ∀ j t, t ∈ rowSets j)
local notation "selectedRows" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rowEquiv" => (fun j => Equiv.symm (oneCubeRowsEquiv (rowSets j) (hrows j)))
variable (F : EuclideanJetLayers U (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j}) → ℂ)
local notation "fullTest" => (fun y => F (euclideanJetRowsReindex rowEquiv U y))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := Fin 1) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedSlicedCoveredExpectation B U basis hR hσ S x Q hb o bW d (fullTest ∘ Prod.snd)
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedWholeCovered_selected_profile_comparison
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card (Fin 1) + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant (Fin 1) * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (selection : Fin 1 ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hσ1 : ∀ j, σ j ≤ 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B (Fin 1) jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (Finset (Fin 1)) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) id).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ≤ Cmask)
    (T : Fin m → ℝ) (hT : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedRowIdeal B U basis S rowSets hR hrows hB lower width
    let _ := containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize
    let _ := fun (u : GridTuples) j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    ‖actual - (∫ y, ((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile
        B U basis hR hσ S x (fun j => (Subtype.val : selectedRows j → Finset (Fin 1))) hb o bW d (principalAxisJoin grid u v₀) modulus ideal y) : ℂ) * F y
      ∂Measure.pi (fun j => Measure.pi (fun _ : selectedRows j => ν j)))‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P) + 1)^
        Fintype.card (Σ _ : LayerSamplerAxis I n, Finset (Fin 1)) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * (bound : ℝ) + εcoef)^Fintype.card {a // ¬grid a}) +
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (modulus : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro lower width ideal law outputResidue radius Ki select
  have ht := allocatedWholeMaskedSlicedProfile_oneCube_mean_integral B U basis hR hσ S rowSets hrows x
    hb o bW d hB lower width ν gridLaw (fun u => principalAxisJoin grid u v₀) modulus F
  have hc := allocatedSlicedWholeCovered_profile_comparison B U basis hR hσ S x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d fullTest
    H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell ν hstep hH hδ hdense hm hsize hsmall hε hmesh
    N O hN hO hB hx ha hδone hη hprincipal A hTransition hσsmall haP hδP selection hgood hσ1
    he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask
    T hT hsource C hC hchart hbudget
    (hF.comp (euclideanJetRowsReindex rowEquiv U).measurable) (fun y => hFbound _)

  exact (congrArg (fun z : ℂ => ‖actual - z‖) ht).trans_le hc

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (rowSets : Fin m → Finset (Finset (Fin 1))) (hrows : ∀ j t, t ∈ rowSets j)
local notation "selectedRows" => (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j})
local notation "rowEquiv" => (fun j => Equiv.symm (oneCubeRowsEquiv (rowSets j) (hrows j)))
variable (F : EuclideanJetLayers U (fun j : Fin m => {t : Finset (Fin 1) // t ∈ rowSets j}) → ℂ)
local notation "fullTest" => (fun y => F (euclideanJetRowsReindex rowEquiv U y))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := Fin 1) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => allocatedSlicedCoveredExpectation B U basis hR hσ S x Q hb o bW d (fullTest ∘ Prod.snd)
  H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedWholeCovered_finite_model_comparison
    (hstep : ∀ j : Tuple, 0 < step j) (hH : ∀ j : Tuple, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ j : Tuple, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (hm : 0 < modulus)
    (hsize : ∀ j : Tuple, (Fintype.card (Fin 1) + 1) * modulus ≤ H j)
    (hsmall : ∀ j : Tuple, scalarCubeGridBoundaryConstant (Fin 1) * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j : Tuple, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (selection : Fin 1 ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hσ1 : ∀ j, σ j ≤ 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B (Fin 1) jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (Finset (Fin 1)) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) id).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ (u : GridTuples) j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ≤ Cmask)
    (T : Fin m → ℝ) (hT : ∀ j, 4 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card (Fin 1) * ((Fintype.card (Fin 1) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedRowIdeal B U basis S rowSets hR hrows hB lower width
    let _ := containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j : Tuple => hH₀ (embed j)) hsubset modulus hm residue hsize
    let _ := fun (u : GridTuples) j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    ∀ (period : ℕ) [NeZero period] (r : ℝ≥0) (hr : 0 < r)
      (u₀ : GridTuples) {Kmodel : Type*} [Fintype Kmodel]
      (am : Kmodel → ℂ) (fm : Kmodel → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ)
      {Lm : ℝ≥0} (_ : ∀ k t, LipschitzWith Lm (fm k t))
      (_ : ∀ k t z, ‖fm k t z‖ ≤ 1)
      (eg : {a // grid a} → ScalarSiteExpansion (Finset (Fin 1)))
      {Nt V Cc Hs : {a // grid a} → ℝ} {Lg : ℝ≥0}
      (_ : ∀ a, (eg a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a))
      {εmodel : ℝ},
      (∀ y : EuclideanJetLayers U selectedRows,
        ‖((gridLaw).mean (fun u => allocatedWholeMaskedCoveredProfile
        B U basis hR hσ S x (fun j => (Subtype.val : selectedRows j → Finset (Fin 1))) hb o bW d
          (principalAxisJoin grid u v₀) modulus ideal y) : ℂ) - (allocatedProductChartIdealApproximation B U basis S rowSets x
          (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm y *
        allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y)‖ ≤ εmodel) →
      ‖actual - ∫ y, (allocatedProductChartIdealApproximation B U basis S rowSets x
          (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW am fm y *
        allocatedFullGridChartModel B U basis S rowSets d hb o bW eg y) * F y
        ∂Measure.pi (fun j => Measure.pi (fun _ : selectedRows j => ν j))‖ ≤
      (     (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P) + 1)^
        Fintype.card (Σ _ : LayerSamplerAxis I n, Finset (Fin 1)) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * (bound : ℝ) + εcoef)^Fintype.card {a // ¬grid a}) +
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (modulus : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh))) + εmodel := by
  intro lower width ideal law outputResidue radius Ki select period hperiodNZ r hr u₀ Kmodel hKmodel
    am fm Lm hLm hfm eg Nt V Cc Hs Lg heg εmodel happrox
  have hc := allocatedSlicedWholeCovered_selected_profile_comparison B U basis hR hσ S x s hA hMk hi
    hP hMkP hRP hRi hσi hcount Q hb o bW d rowSets hrows F
    H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell ν hstep hH hδ hdense hm hsize hsmall hε hmesh
    N O hN hO hB hx ha hδone hη hprincipal A hTransition hσsmall haP hδP selection hgood hσ1
    he hεcoef hεe hlarge hperiod v₀ hv₀ hmesh0 hmesh1 hscaleMesh hCmask hmask
    T hT hsource C hC hchart hbudget hF hFbound
  have hs := allocatedWholeMaskedSlicedProfile_mean_measurable B U basis hR hσ S rowSets hrows
    x hb o bW d hB lower width gridLaw (fun u => principalAxisJoin grid u v₀) modulus
  have ht := allocatedFiniteSourceModel_test_error B U basis S rowSets x
    (principalAxisJoin grid u₀ v₀) modulus d period r hr hb o bW
    (Measure.pi (fun j => Measure.pi (fun _ : selectedRows j => ν j))) am fm hLm hfm eg heg
    _ hs happrox F hF hFbound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hc ht.2)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineProfileMeanTransport
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped NNReal

theorem activeScaledSlicedIdeal_coordinate_support
    {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P]
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
    (R : (Σ d, O d) → ℝ) (hR : ∀ q, 0 < R q) {degree : ℕ} (hd : ∀ d, h d ≤ degree)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (hw : ∀ i, |center i| + |width i| ≤ 1)
    (v : (Σ d, O d) → ℝ)
    (hv : diagonalImageDensity R (activeAveragedSlicedProfileIdeal (G := G) (B := B)
      Z h P sets ρ center width) v ≠ 0) (q : Σ d, O d) :
    |v q| ≤ (partitionedIdealRadius α degree + 1) * R q := by
  have hn : ‖fun q => v q / R q‖ ≤ partitionedIdealRadius α degree + 1 := by
    by_contra hh
    apply hv
    unfold diagonalImageDensity
    rw [activeAveragedSlicedProfileIdeal_zero_outside (G := G) (B := B) Z h P sets
      hd ρ hρ hρ1 center width hw _ (lt_of_not_ge hh), mul_zero]
  have hc := (norm_le_pi_norm (fun q => v q / R q) q).trans hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hR q)] at hc
  exact (div_le_iff₀ (hR q)).mp hc

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

include hR in
 theorem allocatedAffineIdeal_profile_integrable
    {P : ℝ} (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hρone : ρ ≤ 1)
    (center width : input → ℝ) (hw : ∀ i, |center i| + |width i| ≤ 1)
    (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {Cmask : ℝ} (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ Cmask) :
    Integrable (allocatedLongProfileDensity B U basis S x rows modulus residue
      (diagonalImageDensity (fun o : output => R o.1.val.1)
        (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
          (layerSamplerDegree I n) grid (fun a => rows a.val.1) ρ center width)))
      (allocatedLongJetReference B U basis S O) := by
  have hRI (o : output) : |(R o.1.val.1)⁻¹| ≤ Real.exp P := by
    rw [abs_of_pos (inv_pos.mpr (hR o.1.val.1))]
    exact hRi _
  have hb := activeScaledSlicedIdeal_bounds (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => rows a.val.1) (fun o : output => R o.1.val.1)
    (C := ⟨Real.exp P, Real.exp_nonneg _⟩)
    hRI
    ρ hρ center width
  apply allocatedLongProfileDensity_integrable B U basis S x rows modulus residue
    _ hb.2.continuous.measurable
    (T := Real.exp P * (partitionedIdealRadius α m + 1))
    (mul_nonneg (Real.exp_nonneg _) (by have := partitionedIdealRadius_nonneg α m; linarith))
    ?_ hCmask (by positivity) hb.1 hmask
  exact activeScaledSlicedIdeal_zero_outside (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => rows a.val.1) (fun o : output => R o.1.val.1)
    (fun o => (hR o.1.val.1).ne') (Real.exp_nonneg P)
    (fun o => by simpa only [abs_of_pos (hR o.1.val.1)] using hRP o.1.val.1)
    (fun a => Nat.succ_le_of_lt a.1.isLt) ρ hρ hρone center width hw

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Jet" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
variable (hR : ∀ j, 0 < R j)
variable (ρ : ℝ≥0)
variable (center width : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "jetRows" => O
local notation "ideal" => diagonalImageDensity (fun q : Jet => R (Sigma.fst (Subtype.val (Sigma.fst q))))
  (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => rows (Sigma.fst (Subtype.val a))) ρ center width)
local notation "reference" => allocatedLongJetReference B U basis S jetRows

omit [∀ a, DecidableEq (B a)] in
theorem allocatedAffineCoveredProfile_test_integral
    [∀ a, DecidableEq (B a)]
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw : ∀ i, |center i| + |width i| ≤ 1)
    {P : ℝ}
    (hRbound : ∀ j, R j ≤ Real.exp P) (hInv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {Cmask : ℝ} (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ Cmask)
    (hσ1 : ∀ j, σ j ≤ 1)
    (T : Fin m → ℝ) (hT : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (F : EuclideanJetLayers U jetRows → ℂ) (hF : Measurable F)
    {CF : ℝ} (hFb : ∀ z, ‖F z‖ ≤ CF) :
    let f := allocatedLongProfileDensity B U basis S x rows modulus residue ideal
    (∫ a₀, ∫ z, (f z : ℂ) * allocatedCoveredFixedTest B U basis S x u v₀ rows
      Q hb o bW d (fun p => F p.2) a₀ z ∂reference ∂allocatedFrozenCoefficientSource B U basis hR hσ S) =
      ∫ y, (allocatedCoveredProfileDensity B U basis hR hσ S x u v₀ rows hb o bW d
        (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)) f y : ℂ) * F y
          ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)) := by
  intro f
  have hIm : Measurable ideal := diagonalImageDensity_measurable
    (fun q : Jet => R q.1.val.1) (fun q => (hR q.1.val.1).ne')
    (activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) (G × Option α)
      (layerSamplerDegree I n) grid (fun a => rows a.val.1) ρ hρ center width).2.1.continuous.measurable
  have hfm : Measurable f := allocatedLongProfileDensity_measurable B U basis S x rows
    modulus residue ideal hIm
  have hfi : Integrable f reference := allocatedAffineIdeal_profile_integrable B U basis hR S x rows
    hRbound hInv ρ hρ hρ1 center width hw modulus residue hCmask hmask
  have hf0 : ∀ z, 0 ≤ f z := allocatedLongProfileDensity_nonneg B U basis S x rows
    modulus residue ideal
      (diagonalImageDensity_nonneg _ (fun v => (activeAveragedSlicedProfileIdeal_spec
        (G := G) (B := B) (G × Option α) (layerSamplerDegree I n) grid
        (fun a => rows a.val.1) ρ hρ center width).1 v |>.1))
      (fun j z => (hmask j z).1)
  apply allocatedCoveredProfile_test_integral B U basis hR hσ S x u v₀ rows Q hb o bW d ν
    (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) f hfm hfi hf0 ?_ F hF hFb
  intro z hz
  by_contra hn
  apply hz
  apply allocatedGridlessWeightedKernel_quarter_support B U basis hR hσ S x u v₀ rows Q o d
    hσ1 T (fun j => (by have := partitionedIdealRadius_nonneg α m; have := hT j; linarith : 0 ≤ T j)) hsource C hC hchart hbudget f ?_ z hn
  intro w hwne a₀ t
  have hi := allocatedLongProfileDensity_ne_zero B U basis S x rows modulus residue ideal w hwne
  exact (activeScaledSlicedIdeal_coordinate_support (G := G) (Z := G × Option α) (B := B)
    (layerSamplerDegree I n) grid (fun a => rows a.val.1) (fun q : Jet => R q.1.val.1)
    (fun q => hR q.1.val.1) (fun a => Nat.succ_le_of_lt a.1.isLt)
    ρ hρ hρ1 center width hw _ hi ⟨a₀, t⟩).trans
      (mul_le_mul_of_nonneg_right (hT _) (hR _).le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Jet" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
variable (hR : ∀ j, 0 < R j)
variable (ρ : ℝ≥0)
variable (center width : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a) → ℝ)

variable (hσ : ∀ j, 0 < σ j)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "jetRows" => O
local notation "ideal" => diagonalImageDensity (fun q : Jet => R (Sigma.fst (Subtype.val (Sigma.fst q))))
  (activeAveragedSlicedProfileIdeal (G := G) (B := B) (G × Option α)
    (layerSamplerDegree I n) grid (fun a => rows (Sigma.fst (Subtype.val a))) ρ center width)
local notation "reference" => allocatedLongJetReference B U basis S jetRows

theorem allocatedAffineCoveredProfile_mean_test_integral
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw : ∀ i, |center i| + |width i| ≤ 1)
    {P : ℝ}
    (hRbound : ∀ j, R j ≤ Real.exp P) (hInv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (modulus : ℕ)
    (weights : FiniteProbabilityWeights (PrincipalAxisTuples (α := α)
      (allocatedGridAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)))
    (residue : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
      (allocatedPrincipalSides B U basis S) → ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {Cmask : ℝ} (hCmask : 1 ≤ Cmask)
    (hmask : ∀ u j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue u j) z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus (residue u j) z ≤ Cmask)
    (hσ1 : ∀ j, σ j ≤ 1)
    (T : Fin m → ℝ) (hT : ∀ j, partitionedIdealRadius α m + 1 ≤ T j)
    (hsource : ∀ j, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)) ≤ 1 / 4)
    (F : EuclideanJetLayers U jetRows → ℂ) (hF : Measurable F)
    {CF : ℝ} (hFb : ∀ z, ‖F z‖ ≤ CF) :

    let f := fun u => allocatedLongProfileDensity B U basis S x rows modulus (residue u) ideal
    weights.complexMean (fun u => ∫ a₀, ∫ z, (f u z : ℂ) *
      allocatedCoveredFixedTest B U basis S x u v₀ rows Q hb o bW d
        (fun p => F p.2) a₀ z ∂reference ∂allocatedFrozenCoefficientSource B U basis hR hσ S) =
      ∫ y, (weights.mean (fun u => allocatedCoveredProfileDensity B U basis hR hσ S x u v₀ rows
        hb o bW d (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)) (f u) y) : ℂ) * F y
          ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)) := by
  intro f
  let profile := fun u => allocatedCoveredProfileDensity B U basis hR hσ S x u v₀ rows
    hb o bW d (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)) (f u)
  have hi u : Integrable (fun y => (profile u y : ℂ) * F y)
      (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) := by
    have hIm : Measurable ideal := diagonalImageDensity_measurable
      (fun q : Jet => R q.1.val.1) (fun q => (hR q.1.val.1).ne')
      (activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) (G × Option α)
        (layerSamplerDegree I n) grid (fun a => rows a.val.1) ρ hρ center width).2.1.continuous.measurable
    have hfm : Measurable (f u) := allocatedLongProfileDensity_measurable B U basis S x rows
      modulus (residue u) ideal hIm
    have hfi : Integrable (f u) reference := allocatedAffineIdeal_profile_integrable B U basis hR S x rows
      hRbound hInv ρ hρ hρ1 center width hw modulus (residue u) hCmask (hmask u)
    exact (allocatedCoveredProfileDensity_integrable B U basis hR hσ S x u v₀ rows hb o bW d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
      (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) ν (f u) hfm hfi).ofReal.mul_bdd
        hF.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
  calc
    _ = weights.complexMean (fun u => ∫ y, (profile u y : ℂ) * F y
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) := by
      apply congrArg weights.complexMean
      funext u
      exact allocatedAffineCoveredProfile_test_integral B U basis S rows x u hR ρ center width hσ v₀ Q hb o bW d ν
        hρ hρ1 hw hRbound hInv modulus (residue u) hCmask (hmask u)
        hσ1 T hT hsource C hC hchart hbudget F hF hFb
    _ = ∫ y, weights.complexMean (fun u => (profile u y : ℂ) * F y)
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)) :=
      (weights.integral_complexMean _ _ hi).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => weights.complexMean_ofReal_mul _ _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PreparedDeterminingCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m : ℕ}

abbrev DeterminingIndex (_L : RankPreparationFamily X J m) (E : Fin m → Type) :=
  Sigma E

abbrev PreparedCoordinate (L : RankPreparationFamily X J m) :=
  (u : Fin m) × (L u).Coord

variable (L : RankPreparationFamily X J m) (E : Fin m → Type)

def determiningWeight (a : L.DeterminingIndex E) : ℕ := a.1.val + 1

theorem determiningWeight_pos (a : L.DeterminingIndex E) :
    1 ≤ L.determiningWeight E a := Nat.le_add_left 1 _

theorem determiningWeight_le (a : L.DeterminingIndex E) :
    L.determiningWeight E a ≤ m := Nat.succ_le_of_lt a.1.isLt

variable {E} [∀ u, Fintype (E u)]
variable [∀ u, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (L u).Coord) (euclideanSubspace (L u).space))]
variable (bW : ∀ u, Basis (E u) ℤ
  (latticeSection (standardEuclideanLattice (L u).Coord) (euclideanSubspace (L u).space)))
variable (hmem : ∀ u α, coefficients (L u).poly α ∈ (L u).space)

noncomputable def determiningPolynomial (a : L.DeterminingIndex E) : MvPolynomial X ℝ :=
  integralBasisPolynomialCoordinates (L a.1).space
    ((L a.1).integralCoordinateBasis (bW a.1)) (L a.1).poly (hmem a.1) a.2

noncomputable def determiningMatrix
    (r : L.PreparedCoordinate) (a : L.DeterminingIndex E) : ℤ :=
  if h : a.1 = r.1 then (L r.1).integralCoordinateMatrix (bW r.1) r.2 (h ▸ a.2)
  else 0

omit [∀ u, Fintype (E u)] in
theorem determiningMatrix_same (u : Fin m) (i : (L u).Coord) (e : E u) :
    L.determiningMatrix bW ⟨u, i⟩ ⟨u, e⟩ =
      (L u).integralCoordinateMatrix (bW u) i e := by
  simp [determiningMatrix]

omit [∀ u, Fintype (E u)] in
theorem determiningMatrix_weight (r : L.PreparedCoordinate) (a : L.DeterminingIndex E)
    (hne : L.determiningMatrix bW r a ≠ 0) :
    L.determiningWeight E a = r.1.val + 1 := by
  classical
  by_cases h : a.1 = r.1
  · simp only [determiningWeight, h]
  · simp [determiningMatrix, h] at hne

omit [∀ u, Fintype (E u)] in
theorem determiningPolynomial_degree
    (hdegree : ∀ u, DegreeLE (fun _ => 1) (u.val + 1) (L u).poly)
    (a : L.DeterminingIndex E) :
    (L.determiningPolynomial bW hmem a).totalDegree ≤ L.determiningWeight E a :=
  integralBasisPolynomialCoordinates_totalDegree _ _ _ _ (hdegree a.1) a.2

theorem determiningPolynomial_reconstruction (x : X → ℝ) (r : L.PreparedCoordinate) :
    eval x (L r.1).poly r.2 = ∑ a : L.DeterminingIndex E,
      (L.determiningMatrix bW r a : ℝ) *
        MvPolynomial.eval x (L.determiningPolynomial bW hmem a) := by
  classical
  rw [Fintype.sum_sigma]
  have heq (u : Fin m) :
      (∑ e : E u, (L.determiningMatrix bW r ⟨u, e⟩ : ℝ) *
        MvPolynomial.eval x (L.determiningPolynomial bW hmem ⟨u, e⟩)) =
      if h : u = r.1 then
        ∑ e : E r.1, ((L r.1).integralCoordinateMatrix (bW r.1) r.2 e : ℝ) *
          MvPolynomial.eval x (L.determiningPolynomial bW hmem ⟨r.1, e⟩)
      else 0 := by
    by_cases h : u = r.1
    · subst u
      simp [determiningMatrix]
    · simp [determiningMatrix, h]
  simp_rw [heq]
  rw [Fintype.sum_dite_eq']
  exact eval_integralBasisPolynomialCoordinates (L r.1).space
    ((L r.1).integralCoordinateBasis (bW r.1))
    ((L r.1).integralCoordinateMatrix (bW r.1))
    ((L r.1).integralCoordinateMatrix_cast (bW r.1))
    (L r.1).poly (hmem r.1) x r.2

end Erdos3.RankPreparationFamily

end

end OAI
end

