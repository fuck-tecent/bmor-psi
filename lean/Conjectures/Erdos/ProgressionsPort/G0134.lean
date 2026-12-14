import Conjectures.Erdos.ProgressionsPort.G0118
import Conjectures.Erdos.ProgressionsPort.G0130
import Conjectures.Erdos.ProgressionsPort.G0131

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSiteSamplingBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedSourceSamplingBudget (m dim A : ℕ) (P E l F : ℝ) : ℝ :=
  1 + P + E + l + F + allocatedJetFourierBudget m dim A P +
    tupleSideLogEnvelope P (E + 2) l + (P + 1) * P

theorem allocatedSourceSamplingBudget_bounds (m dim A : ℕ) {P E l F : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hl : 0 ≤ l) (hF : 0 ≤ F) :
    let Q := allocatedSourceSamplingBudget m dim A P E l F
    1 ≤ Q ∧ P ≤ Q ∧ E + 1 ≤ Q ∧ l ≤ Q ∧ F ≤ Q ∧
      allocatedJetFourierBudget m dim A P ≤ Q ∧ (P + 1) * P ≤ Q ∧
      tupleWidthLogEnvelope P (E + 2) ≤ Q ∧ tupleSideLogEnvelope P (E + 2) l ≤ Q := by
  have hjet := allocatedJetFourierBudget_nonneg m dim A hP
  obtain ⟨_, hwidth, hlate, hside⟩ := tupleLogEnvelopes_nonneg hP (by linarith : 0 ≤ E + 2) hl
  have hwidthSide : tupleWidthLogEnvelope P (E + 2) ≤ tupleSideLogEnvelope P (E + 2) l := by
    unfold tupleSideLogEnvelope
    linarith
  have hprod : 0 ≤ (P + 1) * P := by positivity
  dsimp only [allocatedSourceSamplingBudget]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

theorem allocatedSourceSamplingBudget_spatial (m A : ℕ)
    (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {dim : ℕ} (s : Fin dim ↪ G)
    {p P E l F : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) (hF : 0 ≤ F)
    (hpP : p ≤ P) (hq : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ P)
    (hvars : (Fintype.card (G ⊕ N) : ℝ) ≤ P) (hX : (Fintype.card X : ℝ) ≤ P) :
    let Q := allocatedSourceSamplingBudget m dim A P E l F
    normalizedTupleWidthLog N s p (E + 2) ≤ Q ∧
      normalizedTupleSideLog X N s p (E + 2) l ≤ Q ∧
      (Fintype.card (Option (G ⊕ N) × X) : ℝ) ≤ Q := by
  have hP := hp.trans hpP
  have hG : (Fintype.card G : ℝ) ≤ P := by
    simp only [Fintype.card_sum, Nat.cast_add] at hvars
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card N)]
  have hN : (Fintype.card N : ℝ) ≤ P := by
    simp only [Fintype.card_sum, Nat.cast_add] at hvars
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G)]
  obtain ⟨hw, hs⟩ := normalizedTuple_log_envelopes_of_le X N s hp (by linarith : 0 ≤ E + 2)
    hl hpP hq hG hN hX
  obtain ⟨_, _, _, _, _, _, hprod, hwQ, hsQ⟩ := allocatedSourceSamplingBudget_bounds m dim A hP hE hl hF
  refine ⟨hw.trans hwQ, hs.trans hsQ, ?_⟩
  apply le_trans ?_ hprod
  simp only [Fintype.card_prod, Fintype.card_option, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul (add_le_add hvars le_rfl) hX (Nat.cast_nonneg _) (by linarith)

theorem allocatedSourceSamplingBudget_cutoffs (m dim A : ℕ) {P E l F : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hl : 0 ≤ l) (hF : 0 ≤ F)
    (T Kproj Kideal : ℕ) (hT : 1 ≤ T) (hKproj : 1 ≤ Kproj) (hKideal : 1 ≤ Kideal) :
    let Q := allocatedSourceSamplingBudget m dim A P E l F
    let K := max T (max Kproj Kideal)
    Q ≤ (Q + K) ^ K ∧ (Q + T) ^ T ≤ (Q + K) ^ K ∧
      (Q + Kproj) ^ Kproj ≤ (Q + K) ^ K ∧ (F + Kideal) ^ Kideal ≤ (Q + K) ^ K := by
  intro Q K
  have hb := allocatedSourceSamplingBudget_bounds m dim A hP hE hl hF
  have hQ : 0 ≤ Q := (by norm_num : (0 : ℝ) ≤ 1).trans hb.1
  have hTK : T ≤ K := le_max_left _ _
  have hPK : Kproj ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hIK : Kideal ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := hT.trans hTK
  refine ⟨?_, shifted_power_self_mono hQ hT hTK, shifted_power_self_mono hQ hKproj hPK, ?_⟩
  · have h := shifted_power_self_mono hQ (le_refl 1) hK
    simp only [Nat.cast_one, pow_one] at h
    linarith
  · apply (pow_le_pow_left₀ (by positivity) (add_le_add hb.2.2.2.2.1 le_rfl) Kideal).trans
    exact shifted_power_self_mono hQ hKideal hIK

theorem exists_allocatedSourceSamplingBudget_bound (m dim A : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {P E l F : ℝ}, 0 ≤ P → 0 ≤ E → 0 ≤ l → 0 ≤ F →
      allocatedSourceSamplingBudget m dim A P E l F ≤ (P + E + l + F + a) ^ a := by
  obtain ⟨b, _, hjet⟩ := exists_allocatedJetFourierBudget_bound m dim A
  let poly : Polynomial ℕ := 1 + Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b +
    tupleSideLogEnvelope Polynomial.X (Polynomial.X + 2) Polynomial.X + (Polynomial.X + 1) * Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P E l F hP hE hl hF
  let R := P + E + l + F
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hPR : P ≤ R := by dsimp [R]; linarith
  have hER : E + 2 ≤ R + 2 := by dsimp [R]; linarith
  have hlR : l ≤ R := by dsimp [R]; linarith
  have hjetR : allocatedJetFourierBudget m dim A P ≤ (R + b) ^ b :=
    (hjet P hP).trans (pow_le_pow_left₀ (by positivity) (add_le_add hPR le_rfl) b)
  have hside := tupleSideLogEnvelope_mono hP (by linarith : 0 ≤ E + 2) hl hPR hER hlR
  have hprod : (P + 1) * P ≤ (R + 1) * R := by gcongr
  have hQ : allocatedSourceSamplingBudget m dim A P E l F ≤
      1 + R + (R + b) ^ b + tupleSideLogEnvelope R (R + 2) R + (R + 1) * R := by
    dsimp only [allocatedSourceSamplingBudget, R] at *
    linarith
  apply hQ.trans
  simpa [poly, R, tupleSideLogEnvelope, tupleLateLogEnvelope, tupleWidthLogEnvelope,
    tupleEarlyLogEnvelope, spatialTupleToleranceLog, spatialDiscretizationEnvelope,
    spatialMeshEnvelope, spatialLipschitzCostEnvelope, spatialLipschitzEnvelope,
    spatialDisplacementEnvelope, spatialFixedProfileEnvelope, anisotropicSpatialCapLog,
    coefficientErrorVolumeLog, Polynomial.eval₂_pow] using hbound R hR

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def allocatedSiteApproximationInput {A : Type*} [Semiring A]
    (m dim : ℕ) (D P E e : A) : A :=
  e + siteReferenceErrorLog m D P (E + 1) + ((m : A) + 2) * (dim : A) + 3

theorem allocatedSiteApproximationInput_bounds (m dim : ℕ) {D P E e : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E) (he : 0 ≤ e) :
    let p := allocatedSiteApproximationInput m dim D P E e
    0 ≤ p ∧ e ≤ p ∧ siteReferenceErrorLog m D P (E + 1) ≤ p ∧
      ((m : ℝ) + 2) * dim + 3 ≤ p := by
  have hmass := siteReferenceMassLog_nonneg m hD hP
  have herror : 0 ≤ siteReferenceErrorLog m D P (E + 1) := by
    unfold siteReferenceErrorLog
    linarith
  have hbox : 0 ≤ ((m : ℝ) + 2) * dim := by positivity
  dsimp only [allocatedSiteApproximationInput]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem allocatedProfileFourierOutput_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ allocatedProfileFourierOutput P := by
  have hlog := allocatedProfileErrorLog_nonneg hP
  dsimp only [allocatedProfileFourierOutput, allocatedProfileFourierInput]
  positivity

theorem allocatedSourceSamplingBudget_fourier_mono (m dim A : ℕ) (P E l : ℝ)
    {F H : ℝ} (hFH : F ≤ H) :
    allocatedSourceSamplingBudget m dim A P E l F ≤
      allocatedSourceSamplingBudget m dim A P E l H := by
  unfold allocatedSourceSamplingBudget
  linarith

theorem allocatedSourceSamplingBudget_site_cutoffs (m dim A : ℕ) {P E l F H : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hl : 0 ≤ l) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (T Kproj Kideal Kbuf : ℕ) (hT : 1 ≤ T) (hKbuf : 1 ≤ Kbuf) :
    let Q₀ := allocatedSourceSamplingBudget m dim A P (E + 1) l F
    let Q := allocatedSourceSamplingBudget m dim A P (E + 1) l (F + H)
    let K₀ := max T (max Kproj Kideal)
    let K := max Kbuf K₀
    (Q₀ + K₀) ^ K₀ ≤ (Q + K) ^ K ∧ Q ≤ (Q + K) ^ K ∧
      (Q + Kbuf) ^ Kbuf ≤ (Q + K) ^ K := by
  intro Q₀ Q K₀ K
  have hE1 : 0 ≤ E + 1 := by linarith
  have hQ₀ := (allocatedSourceSamplingBudget_bounds m dim A hP hE1 hl hF).1
  have hQ : 0 ≤ Q := zero_le_one.trans
    (allocatedSourceSamplingBudget_bounds m dim A hP hE1 hl (add_nonneg hF hH)).1
  have hmono : Q₀ ≤ Q := allocatedSourceSamplingBudget_fourier_mono m dim A P (E + 1) l
    (le_add_of_nonneg_right hH)
  have hK₀ : 1 ≤ K₀ := hT.trans (le_max_left _ _)
  have hK : 1 ≤ K := hKbuf.trans (le_max_left _ _)
  refine ⟨?_, ?_, shifted_power_self_mono hQ hKbuf (le_max_left _ _)⟩
  · exact (pow_le_pow_left₀ (by positivity) (add_le_add hmono le_rfl) K₀).trans
      (shifted_power_self_mono hQ hK₀ (le_max_right _ _))
  · have h := shifted_power_self_mono hQ (le_refl 1) hK
    simp only [Nat.cast_one, pow_one] at h
    linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSourceNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)

structure AllocatedSourceNumerics (P : ℝ) : Prop where
  nonneg : 0 ≤ P
  degree : (m : ℝ) ≤ P
  variable_count : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P
  length : (S.value : ℝ) ≤ Real.exp P
  radius_inv : ∀ j, (R j)⁻¹ ≤ Real.exp P
  width_inv : ∀ j, (σ j)⁻¹ ≤ Real.exp P
  coefficients : ∀ j : Fin m,
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P
  real_axes : ∀ j, (Fintype.card (I j) : ℝ) ≤ P
  integer_axes : ∀ j, (n j : ℝ) ≤ P
  ambient_axes : ∀ j, (Fintype.card (J j) : ℝ) ≤ P
  profile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P
  chart : ∀ j, (C j : ℝ) ≤ Real.exp P
  covolume : ∀ j, (V j : ℝ) ≤ Real.exp P
  root : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ Real.exp P

theorem AllocatedSourceNumerics.late_bounds {P : ℝ}
    (h : AllocatedSourceNumerics B U b S C V P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) :
    let W := allocatedPhysicalRootBudget B U b S (fun _ => 0)
    let l := allocatedSpatialLateLog (G := G) B P P
    let C₀ := 1 + (S.value : ℝ) + W
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    0 ≤ W ∧ 0 ≤ l ∧ P ≤ l ∧ 1 ≤ C₀ ∧ (S.value : ℝ) ≤ C₀ ∧ W ≤ C₀ ∧
      C₀ ≤ Real.exp l ∧ cap ≤ Real.exp l ∧
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ Real.exp l ∧
      W ≤ Real.exp l ∧ (probabilityProfileLipschitz : ℝ) ≤ Real.exp l := by
  have hW := allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
  exact ⟨hW, allocatedSpatialLateInputBounds B U b S C V h.nonneg le_rfl
    h.degree h.variable_count hR hσ h.radius_inv h.width_inv h.coefficients h.real_axes
    h.integer_axes h.ambient_axes h.profile h.length h.chart h.covolume hW h.root⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uX

def AllocatedSourceNarrowNormalization (m Knorm : ℕ) : Prop :=
  ∀ {G : Type uG} [Fintype G] [DecidableEq G]
    {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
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
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    {dim : ℕ} (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    {Psp Pbase E l F : ℝ} (A : ℕ)
    (_hnum : AllocatedSourceNumerics B U b S C V Pbase)
    (_hP : 0 ≤ Psp) (_hE : 0 ≤ E) (_hPbase : Psp ≤ Pbase)
    (_hm : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdim : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hG : (Fintype.card G : ℝ) ≤ Psp) (_hl : Pbase ≤ l) (_hF : 0 ≤ F)
    {X : Type uX} [Fintype X] [DecidableEq X] (_hX : (Fintype.card X : ℝ) ≤ Psp)
    (selection : Fin dim ↪ G) {M : ℕ} (_hM : 0 < M) (_hMP : (M : ℝ) ≤ Real.exp Psp)
    (q : X → ℕ) (_hq : ∀ t, 0 < q t) (_hqP : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let W := allocatedPhysicalRootBudget B U b S (fun _ => 0)
    let ξ := normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection M Psp (E + 2)
    let Q := allocatedSourceSamplingBudget m dim A Pbase E l F
    ∀ {τ : ℝ}, 0 < τ → 1 / τ ≤ Real.exp Pbase →
    ∀ (N : X → ℕ), (∀ t, Real.exp ((Q + Knorm) ^ Knorm) ≤ (N t : ℝ)) →
    ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
    (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
    ∀ (hmem : ∀ j e, coefficients (poly j) e ∈ U j) {rank : ℝ},
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j)) →
    Real.exp ((Q + Knorm) ^ Knorm) ≤ rank →
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q)),
    cells.Nonempty →
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∃ _hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells widths z,
    ∀ (bases : Finset (X → ℤ)), bases.Nonempty →
    let Z := selectedJointDensityMass bases q cells widths
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem)
    |Z - 1| ≤ Real.exp (-Q) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2

theorem exists_allocatedSourceNarrowNormalization (m : ℕ) :
    ∃ Knorm : ℕ, 2 ≤ Knorm ∧ AllocatedSourceNarrowNormalization.{uG,uI,uB,uJ,uX} m Knorm := by
  obtain ⟨Knorm, hKnorm, hnorm⟩ := exists_allocated_narrow_normalization m
  refine ⟨Knorm, hKnorm, ?_⟩
  unfold AllocatedSourceNarrowNormalization
  intro G _ _ I _ n B _ J _ U b R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart dim hsmall
    Psp Pbase E l F A hnum hP hE hPbase hm hdim hG hl hF
    X _ _ hX selection M hM hMP q hq hqP W ξ Q τ hτ hτP
    N hsize poly hpoly hmem rank hrank hRank cells hcells widths
  have hl0 : 0 ≤ l := hnum.nonneg.trans hl
  obtain ⟨hQ1, hBaseQ, _, _, _, _, _, _, _⟩ :=
    allocatedSourceSamplingBudget_bounds m dim A hnum.nonneg hE hl0 hF
  have hQ : 0 ≤ Q := zero_le_one.trans hQ1
  have hPspQ : Psp ≤ Q := hPbase.trans hBaseQ
  have hqdim : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ Pbase := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using
      hdim.trans hPbase
  obtain ⟨hwidthQ, _, hdimQ⟩ := allocatedSourceSamplingBudget_spatial m A X
    (PrincipalTupleIndex B (layerSamplerDegree I n)) selection hP hE hl0 hF hPbase hqdim
    hnum.variable_count (hX.trans hPbase)
  obtain ⟨hξ, hξ1, hξlog, _⟩ := normalizedTupleSpatialChoices
    (N := PrincipalTupleIndex B (layerSamplerDegree I n)) (X := X) (m := m)
    selection hM hP (show 0 ≤ E + 2 by linarith) hm hdim hG hX hMP
  have hexp := Real.exp_le_exp.mpr hBaseQ
  have hsmallDensity := allocatedPhysicalChartRadius_density_small B (Fin dim) Cinv R
    hCinv (fun j => (hR j).le) hsmall
  obtain ⟨_, hmass, _, hglobal⟩ := hnorm B U b S hb o μ ν hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmallDensity hQ
    (hnum.degree.trans hBaseQ) (hnum.variable_count.trans hBaseQ) (hX.trans hPspQ) hdimQ
    (fun j => (hnum.radius_inv j).trans hexp) (fun j => (hnum.width_inv j).trans hexp)
    (fun j => (hnum.coefficients j).trans hBaseQ) (fun j => (hnum.real_axes j).trans hBaseQ)
    (fun j => (hnum.integer_axes j).trans hBaseQ) (fun j => (hnum.ambient_axes j).trans hBaseQ)
    (hnum.profile.trans hexp) (hnum.length.trans hexp)
    (fun j => (hnum.chart j).trans hexp) (fun j => (hnum.covolume j).trans hexp)
    poly hpoly hmem q hq (fun t => (hqP t).trans (Real.exp_le_exp.mpr hPspQ))
    (allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)) (hnum.root.trans hexp)
    hτ (by simpa only [one_div] using hτP.trans hexp)
    hξ hξ1 (hξlog.trans (Real.exp_le_exp.mpr hwidthQ))
    N hsize hrank hRank cells hcells
  exact ⟨hmass, hglobal⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedIdealSourceBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

def allocatedIdealSourceBudget {A : Type*} [Semiring A]
    (m : ℕ) (D p e w E : A) : A :=
  1 + 2 * D + p + allocatedIdealScaleLog m D p e w E

theorem allocatedIdealSourceBudget_bounds (m : ℕ) {D p e w E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    let P := allocatedIdealSourceBudget m D p e w E
    1 ≤ P ∧ D ≤ P ∧ p ≤ P ∧ allocatedIdealScaleLog m D p e w E ≤ P ∧
      2 * D + allocatedIdealScaleLog m D p e w E ≤ P := by
  have h := allocatedIdealScaleInput_bounds m hD hp he hw hE
  have hL := h.2.1.trans h.2.2.2.2.2
  dsimp only [allocatedIdealSourceBudget]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_allocatedIdealSourceBudget_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {D p e w E : ℝ},
      0 ≤ D → 0 ≤ p → 0 ≤ e → 0 ≤ w → 0 ≤ E →
      allocatedIdealSourceBudget m D p e w E ≤ (D + p + e + w + E + a) ^ a := by
  obtain ⟨b, _, hb⟩ := exists_allocatedIdealScaleLog_bound m
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget
    (1 + 3 * Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b)
  refine ⟨a, ha, ?_⟩
  intro D p e w E hD hp he hw hE
  have hscale := hb hD hp he hw hE
  have hbound : 1 + 3 * (D + p + e + w + E) + (D + p + e + w + E + b) ^ b ≤
      (D + p + e + w + E + a) ^ a := by
    simpa [Polynomial.eval₂_pow] using hpoly (D + p + e + w + E) (by positivity)
  unfold allocatedIdealSourceBudget
  linarith

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]

include o in
theorem allocatedIdealSource_numerics {D p e w E : ℝ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p)
    (C V : Fin m → ℝ≥0) (hC : ∀ j, (C j : ℝ) ≤ Real.exp p)
    (hV : ∀ j, (V j : ℝ) ≤ Real.exp p) :
    AllocatedSourceNumerics B U b (allocatedIdealScale (G := G) B U b hR hσ D p e w E)
      C V (allocatedIdealSourceBudget m D p e w E) := by
  let S := allocatedIdealScale (G := G) B U b hR hσ D p e w E
  let L := allocatedIdealScaleLog m D p e w E
  let P := allocatedIdealSourceBudget m D p e w E
  obtain ⟨hP1, hDP, hpP, hLP, hrootP⟩ :=
    allocatedIdealSourceBudget_bounds m hdim.nonneg hp he hw hE
  have hP : 0 ≤ P := (by norm_num : (0 : ℝ) ≤ 1).trans hP1
  have hS : (S.value : ℝ) ≤ Real.exp L :=
    allocatedIdealScale_upper B U b hR hσ hdim hp he hw hE hRi hσi
  have hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ 2 * D := by
    change (Fintype.card (G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ 2 * D
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith [hdim.kernel_variables, hdim.tuples]
  have hI (j : Fin m) : (Fintype.card (I j) : ℝ) ≤ D := by
    have hi : Function.Injective (fun i : I j => (⟨j, Sum.inl i⟩ : LayerSamplerAxis I n)) := by
      intro a b hab
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Sum.inl.injEq] using hab
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hi)).trans hdim.axes
  have hL0 : 0 ≤ L := by
    have h := allocatedIdealScaleInput_bounds m hdim.nonneg hp he hw hE
    exact h.2.1.trans h.2.2.2.2.2
  have hvarsP : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P := by
    exact hvars.trans (by dsimp [P, allocatedIdealSourceBudget]; linarith)
  have hroot : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ Real.exp P := by
    simp only [allocatedPhysicalRootBudget, Int.cast_zero, abs_zero, Finset.sum_const_zero, zero_add]
    calc
      _ ≤ Real.exp (2 * D) * Real.exp L := mul_le_mul
        (hvars.trans (by linarith [Real.add_one_le_exp (2 * D)])) hS
        (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * D + L) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hrootP
  have hExp := Real.exp_le_exp.mpr hpP
  exact {
    nonneg := hP
    degree := hdim.degree.trans hDP
    variable_count := hvarsP
    length := hS.trans (Real.exp_le_exp.mpr hLP)
    radius_inv := fun j => (hRi j).trans hExp
    width_inv := fun j => (hσi j).trans hExp
    coefficients := fun j => (hdim.coefficients j).trans hDP
    real_axes := fun j => (hI j).trans hDP
    integer_axes := fun j => (hdim.integer_axes B j).trans hDP
    ambient_axes := fun j => (Nat.cast_le.mpr (allocatedAmbientDimension_le_axes U b o j)).trans
      (hdim.axes.trans hDP)
    profile := (hdim.profile.trans hDP).trans (by linarith [Real.add_one_le_exp P])
    chart := fun j => (hC j).trans hExp
    covolume := fun j => (hV j).trans hExp
    root := hroot }

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedIdealDensitySourceFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def AllocatedIdealDensitySourceFamilyAt (m dim A T K : ℕ) : Prop :=
    ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {D p e w E : ℝ}
    (_hdim : AllocatedComparisonDimensions (G := G) B (Fin dim)
      (fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) D)
    (_hp : 0 ≤ p) (_he : 0 ≤ e) (_hw : 0 ≤ w) (_hE : 0 ≤ E)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p),
    let S := allocatedIdealScale (G := G) B U b hR hσ D p e w E
    let P := allocatedIdealSourceBudget m D p e w E
    (S.value : ℝ) ≤ Real.exp (allocatedIdealScaleLog m D p e w E) ∧
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp p) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp p)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin dim) (j.val + 1) => ν j))
    AllocatedSourceNumerics B U b S C V P ∧
    ∃ g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
        EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) → ℝ,
      (∀ y, Continuous (g y)) ∧ (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧ (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))) =
            realDensityMeasure ξ (g y)) ∧
      (∀ y, physicalDensityProjection.{_, _, uX, 0} U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U b S x y) d density (g y)) ∧
        AllocatedOriginalSourceProjectionAt.{uX} B U b hR hσ S x hb o d g P K ∧
        ∀ y,
        (∀ {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m dim A P
        ∃ (Index : Type) (inst : Fintype Index), let _ := inst
        ∃ (frequency : Index → ∀ j, (Fin dim →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin dim) U,
            ‖(g y (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) ∧
        ∀ {X : Type uX} [Fintype X] [DecidableEq X]
          {Pmass : ℝ} (_hQ : allocatedJetFourierBudget m dim A P ≤ Pmass)
          (_hX : (Fintype.card X : ℝ) ≤ Pmass)
          (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
          (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
          (hm : ∀ j e, coefficients (p j) e ∈ U j)
          (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
          {Rrank W τ ξ₀ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : ξ₀ ≤ 1) (_hρ : 0 < ρ)
          (_hτP : 1 / τ ≤ Real.exp Pmass) (_hstride : ∀ t, (stride t : ℝ) ≤ Real.exp Pmass)
          (_hsize : ∀ t, Real.exp ((Pmass + T) ^ T) ≤ (N t : ℝ))
          (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
          (_hRank : Real.exp ((Pmass + T) ^ T) ≤ Rrank)
          (_hspatial : ∀ t, 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ₀ * τ) * (N t : ℝ))
          (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
          (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
            (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
          (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
          (base : X → ℤ)
          (residue : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride),
          let H := trimmedSpatialRootScale τ N stride
          (∑ v ∈ spatialWindow H 4, g y (physicalCubeEuclideanSample U d p hm
              (physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
                (allocatedPhysicalCubeDirections B U b S x y₀) base
                (boundedColumnResidueRepresentative stride residue) stride v))) ≤
            (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
              (∏ t, ∏ _i : Unit ⊕ Fin dim, H t)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_ideal_density_source_family (m dim : ℕ) :
    ∃ A T K : ℕ, 2 ≤ A ∧ 2 ≤ T ∧ 2 ≤ K ∧ AllocatedIdealDensitySourceFamilyAt.{uX} m dim A T K := by
  obtain ⟨A, T, K, hA, hT, hK, hfamily⟩ := exists_allocated_density_source_family.{uX} m dim
  refine ⟨A, T, K, hA, hT, hK, ?_⟩
  unfold AllocatedIdealDensitySourceFamilyAt
  intro G _ _ I _ _ n B _ _ J _ U b R σ hR hσ D p e w E hdim hp he hw hE hRi hσi S P
  obtain ⟨hP1, hDP, _hpP, hLP, _hrootP⟩ :=
    allocatedIdealSourceBudget_bounds m hdim.nonneg hp he hw hE
  have hP : 0 ≤ P := (by norm_num : (0 : ℝ) ≤ 1).trans hP1
  have hS : (S.value : ℝ) ≤ Real.exp (allocatedIdealScaleLog m D p e w E) :=
    allocatedIdealScale_upper B U b hR hσ hdim hp he hw hE hRi hσi
  refine ⟨hS, ?_⟩
  intro x M hperiod
  obtain ⟨d, hd, hdb, hfamily⟩ := hfamily B U b S x hP (hdim.kernel_variables.trans hDP)
    (hS.trans (Real.exp_le_exp.mpr hLP)) hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ _ hb o C V hC hV hCp hVp hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap cover ξ
  have hnum : AllocatedSourceNumerics B U b S C V P :=
    allocatedIdealSource_numerics B U b o hdim hp he hw hE hR hσ hRi hσi C V hCp hVp
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hproject, hdata⟩ :=
    hfamily hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨hnum, g, hgc, hgb, hgi, hgm, hglaw, hproject, ?_⟩
  exact hdata hnum.degree hnum.variable_count hnum.radius_inv hnum.width_inv hnum.coefficients
    hnum.real_axes hnum.integer_axes hnum.ambient_axes hnum.profile hnum.chart hnum.covolume

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedRecentering
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S))
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type*}
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)
variable (href : ∀ u r, principalResidueLabel (residueRefinedPeriod modulus q) (reference u r) = r)
variable (Q : ℝ≥0) (hQ : 1 ≤ Q) (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
  pivotFullImage
    (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
    (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
variable (hmesh : 0 < mesh) {ε : ℝ} (hε : 0 ≤ ε) (hmargin : (3 + 2 * mesh) + 2 * ε ≤ 4)
variable (hsize : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ ε * trimmedSpatialRootScale τ N q t)
variable (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "shiftError" => Fintype.card X *
  ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (8 * mesh + ε)) *
  (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X

include hq hN hτ href hQ hratio hbudget hperiod hmesh hε hmargin hsize htest in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedTranslatedProfileTerm_recenter_error_at
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple)
    (hwhole : principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) =
      principalResidueLabel refined y) :
    ‖allocatedTranslatedProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q reference wholeReference x hM selection hx N hW mesh base cells point test profile y -
      allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile y‖ ≤
      shiftError * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile y := by
  let H := trimmedSpatialRootScale τ N q
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t)
    (trimmedSpatialSlopeScale W τ N q t) S.value i
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let K := allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh (principalResidueLabel modulus y)
  let recons := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base (principalResidueLabel refined y)
  let shift := fun a : cells => allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a.val
  have hH (t) : 0 < H t := (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1
  have hA : 0 < A := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hH t)
      (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).2 (Nat.cast_pos.mpr S.positive) i))
  have hE : 0 ≤ shiftError := by
    have hκ : 0 ≤ 1 / (M : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg M)
    have hLip := anisotropicSpatialDensityLip_nonneg selection hκ
    have hCap := anisotropicSpatialDensityCap_nonneg selection hκ
    positivity
  have hcell (a : cells) :
      ‖(∑ v ∈ (window).image (fun w => w + shift a), (K (v - shift a) / (A : ℂ)) *
          test (recons a.val v) * profile y (point (recons a.val v))) -
        ∑ v ∈ window, (K v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v))‖ ≤
      (shiftError * (∑ v ∈ window, ‖profile y (point (recons a.val v))‖)) / A := by
    have hnormalized := allocatedResidueReferenceShift_normalized_at B U b S X modulus q reference wholeReference x
      hq href H hH hε hsize y hwhole a.val
    have hlattice := (allocatedResidueReferenceShift_spec_at B U b S X modulus q reference wholeReference x
      hq href base y hwhole a.val).1
    have hs : shift a ∈ spatialWindow H (2 * ε) := by
      apply spatialWindow_of_coordinate_bound H (fun t => (hH t).le) hε (shift a)
      intro t i
      have h := (norm_le_pi_norm _ i).trans (hnormalized t)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hH t)] at h
      simpa only [mul_comm] using (div_le_iff₀ (hH t)).mp h
    have hglobal := allocatedResidueSpatialKernel_shift_global B U b S x X hM selection hx modulus H hW mesh
      Q hQ hratio hbudget hperiod hH hmesh hε hmargin (principalResidueLabel modulus y)
      (shift a) hlattice hnormalized
    have hsupp := allocatedResidueSpatialKernel_zero_outside B U b S x X hM selection hx modulus H hW mesh
      hbudget hH hmesh (principalResidueLabel modulus y)
    have hraw := spatialWeight_shifted_window_error H (fun t => (hH t).le) K
      (fun v => test (recons a.val v) * profile y (point (recons a.val v)))
      (by positivity : 0 ≤ 2 * ε) hmargin hsupp (shift a) hs hglobal
    have hmass : (∑ v ∈ window, ‖test (recons a.val v) * profile y (point (recons a.val v))‖) ≤
        ∑ v ∈ window, ‖profile y (point (recons a.val v))‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (htest _) (norm_nonneg _)).trans_eq (one_mul _)
    have hd := div_le_div_of_nonneg_right (hraw.trans (mul_le_mul_of_nonneg_left hmass hE)) hA.le
    simpa only [div_mul_eq_mul_div, ← Finset.sum_div, ← sub_div, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hA.le, mul_assoc] using hd
  change ‖(∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ (window).image (fun w => w + shift a), (K (v - shift a) / (A : ℂ)) *
        test (recons a.val v) * profile y (point (recons a.val v))) -
    (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ window, (K v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v)))‖ ≤
    shiftError * ∑ a : cells, selectedResidueCellWeight q cells V a *
      ((∑ v ∈ window, ‖profile y (point (recons a.val v))‖) / A)
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a : cells, selectedResidueCellWeight q cells V a *
        ((shiftError * (∑ v ∈ window, ‖profile y (point (recons a.val v))‖)) / A) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (selectedResidueCellWeight_nonneg q cells V a)]
      exact mul_le_mul_of_nonneg_left (hcell a) (selectedResidueCellWeight_nonneg q cells V a)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

include hq hN hτ href hQ hratio hbudget hperiod hmesh hε hmargin hsize htest in
theorem allocatedResidueWeightedReference_recenter_error_support
    (hwhole : ∀ y : fullTuple, (whole).weight y ≠ 0 →
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) =
        principalResidueLabel refined y)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (Z : ℝ) (hZ : 0 < Z) :
    ‖(whole).complexMean
        (allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
          B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile) / (Z : ℂ) -
      (whole).complexMean
        (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)‖ ≤
      shiftError * (whole).mean
        (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x N base cells point profile) / Z := by
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  apply div_le_div_of_nonneg_right _ hZ.le
  have h := (whole).norm_complexMean_sub_le
    (allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile)
    (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile)
    (fun y => shiftError * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile y)
    (fun y hy => by
      have hwy := hwhole y hy
      rw [allocatedResidueWeightedProfileTerm_translate_at B U b S X modulus q reference wholeReference x
        hM selection hx N hW mesh base cells point test hq href profile y hwy]
      apply allocatedTranslatedProfileTerm_recenter_error_at <;> assumption)
  simpa only [FiniteProbabilityWeights.mean_const_mul] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.NormalizedTwistSingleSiteFourierHaar
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

noncomputable def ambientIntegerCharacter {J : Type*} [Fintype J] (frequency : J → ℤ)
    (x : J → UnitAddCircle) : ℂ :=
  ∏ j, CircleFourier.character (frequency j • x j)

theorem ambientIntegerCharacter_norm {J : Type*} [Fintype J]
    (frequency : J → ℤ) (x : J → UnitAddCircle) :
    ‖ambientIntegerCharacter frequency x‖ = 1 := by
  simp [ambientIntegerCharacter, norm_prod, CircleFourier.norm_character]

theorem ambientIntegerCharacter_lipschitz {J : Type*} [Fintype J]
    (frequency : J → ℤ) (C : ℝ≥0) (hC : ∀ j, |(frequency j : ℝ)| ≤ C) :
    LipschitzWith (Fintype.card J * (CircleFourier.characterLipConstant * C))
      (ambientIntegerCharacter frequency) := by
  have hcoord (j : J) : LipschitzWith C (fun x : J → UnitAddCircle => frequency j • x j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← smul_sub]
    apply (norm_zsmul_le (frequency j) (x j - y j)).trans
    apply mul_le_mul
    · simpa only [Int.norm_eq_abs] using hC j
    · simpa only [dist_eq_norm] using dist_le_pi_dist x y j
    · exact norm_nonneg _
    · exact C.coe_nonneg
  have h := (bounded_lipschitz_fintype_prod
    (fun j (x : J → UnitAddCircle) => CircleFourier.character (frequency j • x j))
    (B := 1) le_rfl (fun j => CircleFourier.character_lipschitz.comp (hcoord j))
    (fun j x => (CircleFourier.norm_character _).le)).2
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [one_pow, mul_one, ambientIntegerCharacter] using h.dist_le_mul x y

theorem ambientIntegerCharacter_reconstruction {J S : Type*} [Fintype J] [Fintype S]
    (frequency : J → ℤ) (A : Matrix J S ℤ) (x : S → UnitAddCircle) :
    ambientIntegerCharacter frequency (fun j => ∑ s, A j s • x s) =
      ambientIntegerCharacter (fun s => ∑ j, frequency j * A j s) x := by
  simp only [ambientIntegerCharacter, Finset.smul_sum, Finset.sum_smul,
    ← mul_smul, CircleFourier.character_fintype_sum]
  exact Finset.prod_comm

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal

noncomputable def ambientFourierSum {J F : Type*} [Fintype J] [Fintype F]
    (frequency : F → J → ℤ) (coeff : F → ℂ) (x : J → UnitAddCircle) : ℂ :=
  ∑ a, coeff a * ambientIntegerCharacter (frequency a) x

theorem ambientFourierSum_norm_le {J F : Type*} [Fintype J] [Fintype F]
    (frequency : F → J → ℤ) (coeff : F → ℂ) {B : ℝ}
    (hcoeff : (∑ a, ‖coeff a‖) ≤ B) (x : J → UnitAddCircle) :
    ‖ambientFourierSum frequency coeff x‖ ≤ B := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul, ambientIntegerCharacter_norm, mul_one] using hcoeff

theorem ambientFourierSum_lipschitz {J F : Type*} [Fintype J] [Fintype F]
    (frequency : F → J → ℤ) (coeff : F → ℂ) (C B : ℝ≥0)
    (hfreq : ∀ a j, |(frequency a j : ℝ)| ≤ C)
    (hcoeff : (∑ a, ‖coeff a‖) ≤ B) :
    LipschitzWith (B * (Fintype.card J * (CircleFourier.characterLipConstant * C)))
      (ambientFourierSum frequency coeff) := by
  let L : ℝ≥0 := Fintype.card J * (CircleFourier.characterLipConstant * C)
  have hL (a) := ambientIntegerCharacter_lipschitz (frequency a) C (hfreq a)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (ambientFourierSum frequency coeff x) (ambientFourierSum frequency coeff y) ≤
    (B * L : ℝ≥0) * dist x y
  simp only [dist_eq_norm, ambientFourierSum, ← Finset.sum_sub_distrib, ← mul_sub, NNReal.coe_mul]
  calc
    _ ≤ ∑ a, ‖coeff a * (ambientIntegerCharacter (frequency a) x -
        ambientIntegerCharacter (frequency a) y)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖coeff a‖ * ((L : ℝ) * ‖x - y‖) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [dist_eq_norm] using (hL a).dist_le_mul x y
    _ = (∑ a, ‖coeff a‖) * ((L : ℝ) * ‖x - y‖) := (Finset.sum_mul _ _ _).symm
    _ ≤ (B : ℝ) * ((L : ℝ) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg L.coe_nonneg (norm_nonneg _))
    _ = _ := (mul_assoc _ _ _).symm

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

variable {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : F → ℂ)

noncomputable def coefficientFourierAmbient : (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ :=
  ambientFourierSum (fun a t => frequency a t.1.1 t.1.2.val t.2) coeff

theorem coefficientFourierAmbient_eq (z : CoefficientTorus (K := K) U) :
    coefficientFourierAmbient frequency coeff (coefficientAmbientTorus U z) =
      coefficientTorusFourierSum U frequency coeff z := by
  unfold coefficientFourierAmbient ambientFourierSum coefficientTorusFourierSum
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [ambientIntegerCharacter, coefficientAmbientTorus_character]
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) z
  simp only [coefficientTorusCharacter_mk, coefficientArrayFunctional,
    LinearMap.coe_mk, AddHom.coe_mk, coefficientSlotFrequency_apply]

theorem coefficientFourierAmbient_norm_le {C : ℝ} (hc : (∑ a, ‖coeff a‖) ≤ C)
    (z : CoefficientAmbientIndex K J → UnitAddCircle) :
    ‖coefficientFourierAmbient frequency coeff z‖ ≤ C :=
  ambientFourierSum_norm_le _ coeff hc z

theorem coefficientFourierAmbient_lipschitz (L C : ℝ≥0)
    (hfreq : ∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L)
    (hc : (∑ a, ‖coeff a‖) ≤ C) :
    LipschitzWith (C * (Fintype.card (CoefficientAmbientIndex K J) *
      (CircleFourier.characterLipConstant * L))) (coefficientFourierAmbient frequency coeff) :=
  ambientFourierSum_lipschitz _ coeff L C (fun a t => hfreq a t.1.1 t.1.2.val t.1.2.property t.2) hc

theorem exists_mean_coefficient_ambient_approximation
    {Y : Type*} [Fintype Y] (law : FiniteProbabilityWeights Y)
    (g : Y → CoefficientTorus (K := K) U → ℝ) (C L : ℝ≥0) {δ : ℝ}
    (h : ∀ y, ∃ (F : Type) (inst : Fintype F), let _ := inst
      ∃ (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : F → ℂ),
        (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) ∧
        (∑ a, ‖coeff a‖) ≤ C ∧
        ∀ z, ‖(g y z : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) :
    ∃ f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ,
      LipschitzWith (C * (Fintype.card (CoefficientAmbientIndex K J) *
        (CircleFourier.characterLipConstant * L))) f ∧
      (∀ z, ‖f z‖ ≤ C) ∧
      ∀ z, ‖(law.mean (fun y => g y z) : ℂ) - f (coefficientAmbientTorus U z)‖ ≤ δ := by
  obtain ⟨F, inst, frequency, coeff, hfreq, hc, happ⟩ :=
    exists_coefficientFourierMixture U law g h
  let _ := inst
  refine ⟨coefficientFourierAmbient frequency coeff,
    coefficientFourierAmbient_lipschitz frequency coeff L C hfreq hc,
    coefficientFourierAmbient_norm_le frequency coeff hc, ?_⟩
  intro z
  rw [coefficientFourierAmbient_eq]
  exact happ z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))

noncomputable def booleanSiteAmbientFrequency
    (frequency : JetAmbientIndex jets J → ℤ) (s : Finset α) :
    JetAmbientIndex (fun _ : Fin m => Unit) J → ℤ := fun a =>
  ∑ r : jets a.1, frequency ⟨a.1, r, a.2.2⟩ * booleanJetExtractionMatrix Subtype.val r s

omit [∀ j, Fintype (J j)] in
theorem booleanSiteAmbientFrequency_bound
    (frequency : JetAmbientIndex jets J → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a, |(frequency a : ℝ)| ≤ C)
    (s : Finset α) (a : JetAmbientIndex (fun _ : Fin m => Unit) J) :
    |(booleanSiteAmbientFrequency frequency s a : ℝ)| ≤ Fintype.card (jets a.1) * C := by
  simp only [booleanSiteAmbientFrequency, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ r : jets a.1, |(frequency ⟨a.1, r, a.2.2⟩ : ℝ) *
        (booleanJetExtractionMatrix Subtype.val r s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : jets a.1, C := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul]
      exact (mul_le_mul (hf _) (booleanJetExtractionMatrix_abs_le_one Subtype.val r s)
        (abs_nonneg _) hC).trans_eq (mul_one C)
    _ = _ := by simp

theorem ambientJetCharacter_site_factorization
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (frequency : JetAmbientIndex jets J → ℤ) (y : EuclideanJetLayers U jets) :
    ambientIntegerCharacter frequency (coveredJetAmbientTorus U d y) =
      ∏ s : Finset α, ambientIntegerCharacter (booleanSiteAmbientFrequency frequency s)
        (coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s)) := by
  let term := fun (s : Finset α) (j : Fin m) (i : J j) =>
    CircleFourier.character (booleanSiteAmbientFrequency frequency s ⟨j, (), i⟩ •
      coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s) ⟨j, (), i⟩)
  have hrow (j : Fin m) (i : J j) :
      (∏ r : jets j, CircleFourier.character
        (frequency ⟨j, r, i⟩ • coveredJetAmbientTorus U d y ⟨j, r, i⟩)) =
      ∏ s : Finset α, term s j i := by
    simpa only [ambientIntegerCharacter, booleanSiteAmbientFrequency, term,
      coveredJetAmbientTorus_booleanInverse] using
      ambientIntegerCharacter_reconstruction (fun r : jets j => frequency ⟨j, r, i⟩)
        (booleanJetExtractionMatrix Subtype.val)
        (fun s => coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s) ⟨j, (), i⟩)
  simp only [ambientIntegerCharacter, Fintype.prod_sigma, Fintype.prod_prod_type,
    Fintype.prod_unique]
  change (∏ j, ∏ r : jets j, ∏ i : J j, CircleFourier.character
      (frequency ⟨j, r, i⟩ • coveredJetAmbientTorus U d y ⟨j, r, i⟩)) =
    ∏ s : Finset α, ∏ j, ∏ i : J j, term s j i
  calc
    _ = ∏ j, ∏ i : J j, ∏ r : jets j, CircleFourier.character
        (frequency ⟨j, r, i⟩ • coveredJetAmbientTorus U d y ⟨j, r, i⟩) :=
      Finset.prod_congr rfl (fun _ _ => Finset.prod_comm)
    _ = ∏ j, ∏ i : J j, ∏ s : Finset α, term s j i := by
      simp_rw [hrow]
    _ = ∏ j, ∏ s : Finset α, ∏ i : J j, term s j i :=
      Finset.prod_congr rfl (fun _ _ => Finset.prod_comm)
    _ = _ := Finset.prod_comm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "siteIndex" => JetAmbientIndex (fun _ : Fin m => Unit) J

noncomputable def booleanCharacterSiteFactor
    (frequency : JetAmbientIndex jets J → ℤ)
    (g : Finset α → (siteIndex → UnitAddCircle) → ℂ)
    (s : Finset α) (z : siteIndex → UnitAddCircle) : ℂ :=
  ambientIntegerCharacter (booleanSiteAmbientFrequency frequency s) z * g s z

theorem booleanCharacterSiteFactor_norm
    (frequency : JetAmbientIndex jets J → ℤ)
    (g : Finset α → (siteIndex → UnitAddCircle) → ℂ)
    (hg : ∀ s z, ‖g s z‖ ≤ 1) (s : Finset α) (z : siteIndex → UnitAddCircle) :
    ‖booleanCharacterSiteFactor frequency g s z‖ ≤ 1 := by
  simpa only [booleanCharacterSiteFactor, norm_mul, ambientIntegerCharacter_norm, one_mul] using hg s z

theorem booleanCharacterSiteFactor_lipschitz
    (frequency : JetAmbientIndex jets J → ℤ)
    (g : Finset α → (siteIndex → UnitAddCircle) → ℂ)
    (L C D : ℝ≥0) (hf : ∀ a, |(frequency a : ℝ)| ≤ C)
    (hD : ∀ j, (Fintype.card (jets j) : ℝ) ≤ D)
    (hg : ∀ s, LipschitzWith L (g s)) (hunit : ∀ s z, ‖g s z‖ ≤ 1)
    (s : Finset α) :
    LipschitzWith (L + Fintype.card siteIndex * (CircleFourier.characterLipConstant * (D * C)))
      (booleanCharacterSiteFactor frequency g s) := by
  have hfreq (a : siteIndex) : |(booleanSiteAmbientFrequency frequency s a : ℝ)| ≤ (D * C : ℝ≥0) :=
    (booleanSiteAmbientFrequency_bound frequency C.coe_nonneg hf s a).trans
      (mul_le_mul_of_nonneg_right (hD a.1) C.coe_nonneg)
  have hchar := ambientIntegerCharacter_lipschitz (booleanSiteAmbientFrequency frequency s) (D * C) hfreq
  have h := lipschitz_mul_of_bounds (ambientIntegerCharacter (booleanSiteAmbientFrequency frequency s)) (g s)
      (Bf := 1) (Bg := 1) hchar (hg s)
      (fun z => (ambientIntegerCharacter_norm _ z).le) (hunit s)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [one_mul, booleanCharacterSiteFactor] using h.dist_le_mul x y

theorem booleanCharacterSiteFactor_product
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (frequency : JetAmbientIndex jets J → ℤ)
    (g : Finset α → (siteIndex → UnitAddCircle) → ℂ) (y : EuclideanJetLayers U jets) :
    ambientIntegerCharacter frequency (coveredJetAmbientTorus U d y) *
      (∏ s, g s (coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s))) =
      ∏ s, booleanCharacterSiteFactor frequency g s
        (coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s)) := by
  rw [ambientJetCharacter_site_factorization]
  simp only [booleanCharacterSiteFactor, Finset.prod_mul_distrib]

theorem booleanCharacterSiteFactor_expansion {F : Type*} [Fintype F]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
    (frequency : F → JetAmbientIndex jets J → ℤ) (c : F → ℂ)
    (g : Finset α → (siteIndex → UnitAddCircle) → ℂ) (R : ℂ) (y : EuclideanJetLayers U jets) :
    (∑ a, c a * ambientIntegerCharacter (frequency a) (coveredJetAmbientTorus U d y) * R) *
      (∏ s, g s (coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s))) =
      ∑ a, c a * (R * ∏ s, booleanCharacterSiteFactor (frequency a) g s
        (coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s))) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← booleanCharacterSiteFactor_product U d (frequency a) g y]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

private noncomputable def singleSiteEuclideanRow {D : Type*} [Fintype D]
    (U : Submodule ℝ (D → ℝ)) (a : D → ℤ) : euclideanSubspace U →ₗ[ℝ] ℝ :=
  (integerRowLinear a).comp (U.subtype.comp
    ((LinearMap.proj ()).comp (euclideanSubspaceArrayEquiv U).toLinearMap))

private theorem singleSiteEuclideanRow_apply {D : Type*} [Fintype D]
    (U : Submodule ℝ (D → ℝ)) (a : D → ℤ) (x : euclideanSubspace U) :
    singleSiteEuclideanRow U a x = ∑ i, (a i : ℝ) * x.val i := by
  change integerRowLinear a (fun i => x.val i) = _
  exact integerRowLinear_apply a _

private theorem singleSiteEuclideanRow_integral {D : Type*} [Fintype D]
    (U : Submodule ℝ (D → ℝ)) (a : D → ℤ) (x : euclideanSubspace U)
    (hx : x ∈ (latticeSection (standardEuclideanLattice D)
      (euclideanSubspace U)).toAddSubgroup) :
    ∃ n : ℤ, singleSiteEuclideanRow U a x = n := by
  have h := (euclideanSubspaceArrayEquiv_mem_lattice U x).mpr hx
  choose z hz using fun i => h () i
  refine ⟨∑ i, a i * z i, ?_⟩
  rw [singleSiteEuclideanRow_apply]
  simp only [euclideanSubspaceArrayEquiv_apply] at hz
  simp only [hz, Int.cast_sum, Int.cast_mul]

private theorem singleSiteEuclideanRow_eq_zero {D : Type*} [Fintype D]
    (U : Submodule ℝ (D → ℝ)) (a : D → ℤ) :
    singleSiteEuclideanRow U a = 0 ↔ U ≤ LinearMap.ker (integerRowLinear a) := by
  constructor
  · intro h x hx
    have he := LinearMap.congr_fun h
      ((euclideanSubspaceArrayEquiv U).symm (fun _ => ⟨x, hx⟩))
    change integerRowLinear a
      ((euclideanSubspaceArrayEquiv U
        ((euclideanSubspaceArrayEquiv U).symm (fun _ => ⟨x, hx⟩))) ()).val = 0 at he
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    exact he
  · intro h
    ext x
    exact h ((euclideanSubspaceArrayEquiv U x ()).property)

private theorem singleSiteEuclideanRow_character {D : Type*} [Fintype D]
    (U : Submodule ℝ (D → ℝ)) (a : D → ℤ)
    (y : euclideanSubspace U ⧸
      (latticeSection (standardEuclideanLattice D) (euclideanSubspace U)).toAddSubgroup) :
    (∏ i, CircleFourier.character
      (a i • subspaceAmbientTorus U (euclideanSubspaceTorusEquiv U y) i)) =
      quotientLinearCharacter _ (singleSiteEuclideanRow U a)
        (singleSiteEuclideanRow_integral U a) y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  rw [euclideanSubspaceTorusEquiv_mk, quotientLinearCharacter_mk,
    singleSiteEuclideanRow_apply, character_real_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [subspaceAmbientTorus_mk, euclideanSubspaceArrayEquiv_apply,
    ← AddCircle.coe_zsmul, zsmul_eq_mul]

theorem singleSiteHaar_ambientIntegerCharacter_integral
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j))
        (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (a : (Σ j, J j) → ℤ) :
    (∫ y, ambientIntegerCharacter a
      (fun i => coveredJetAmbientTorus U 1 y ⟨i.1, (), i.2⟩)
      ∂Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) =
      if ∀ j, U j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩))
      then 1 else 0 := by
  have he (y : EuclideanJetLayers U (fun _ => Unit)) :
      ambientIntegerCharacter a
        (fun i => coveredJetAmbientTorus U 1 y ⟨i.1, (), i.2⟩) =
      ∏ j, ∏ u : Unit, quotientLinearCharacter _
        (singleSiteEuclideanRow (U j) (fun i => a ⟨j, i⟩))
        (singleSiteEuclideanRow_integral (U j) (fun i => a ⟨j, i⟩)) (y j u) := by
    simp only [ambientIntegerCharacter, Fintype.prod_sigma, Fintype.prod_unique,
      coveredJetAmbientTorus, quotientIntegerCover, nsmulAddMonoidHom_apply, one_nsmul]
    apply Finset.prod_congr rfl
    intro j _
    exact singleSiteEuclideanRow_character (U j) (fun i => a ⟨j, i⟩) (y j ())
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun j (v : Unit → _) =>
    ∏ u : Unit, quotientLinearCharacter _
      (singleSiteEuclideanRow (U j) (fun i => a ⟨j, i⟩))
      (singleSiteEuclideanRow_integral (U j) (fun i => a ⟨j, i⟩)) (v u))]
  simp_rw [integral_fintype_prod_eq_prod]
  simp_rw [quotientLinearCharacter_integral, singleSiteEuclideanRow_eq_zero]
  simp only [Fintype.prod_unique]
  split_ifs with h
  · simp only [h, ite_true, Finset.prod_const_one]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem singleSiteHaar_ambientIntegerCharacter_integrable
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j))
        (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, IsProbabilityMeasure (ν j)]
    (a : (Σ j, J j) → ℤ) :
    Integrable (fun y => ambientIntegerCharacter a
      (fun i => coveredJetAmbientTorus U 1 y ⟨i.1, (), i.2⟩))
      (Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) := by
  have : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : Unit => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure
      (Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) :=
    Measure.pi.instIsProbabilityMeasure _
  apply Integrable.of_bound _ 1
    (ae_of_all _ (fun _ => (ambientIntegerCharacter_norm a _).le))
  apply Continuous.aestronglyMeasurable
  let C : ℝ≥0 := ⟨∑ i, |(a i : ℝ)|, Finset.sum_nonneg (fun i _ => abs_nonneg _)⟩
  have hc : Continuous (ambientIntegerCharacter a) :=
    (ambientIntegerCharacter_lipschitz a C (fun i =>
      Finset.single_le_sum (fun j _ => abs_nonneg (a j : ℝ)) (Finset.mem_univ i))).continuous
  apply hc.comp
  apply continuous_pi
  intro i
  exact (continuous_apply (⟨i.1, (), i.2⟩ : JetAmbientIndex (fun _ : Fin m => Unit) J)).comp
    (coveredJetAmbientTorus_continuous (O := fun _ : Fin m => Unit) U 1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedTwistSliceVariationPairCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {A K X : Type*} [Fintype A] [Fintype K] [DecidableEq K] [Fintype X]
variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

omit [Fintype K] [DecidableEq K] in
theorem modulus_product_bound
    (W : A → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    {v : ℝ} (hv : periodCap ≤ Real.exp v) :
    ((∏ a, (W a).modulus : ℕ) : ℝ) ≤ Real.exp (Fintype.card A * v) := by
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _a : A, Real.exp v :=
      Finset.prod_le_prod₀ (fun a _ => Nat.cast_nonneg _) (fun a _ => (W a).modulus_bound.trans hv)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

theorem exists_common_local_parameter_freezing [IsEmpty (Σ j, J j)]
    (W : A → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (P : K → ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hperiod : ((∏ a, (W a).modulus : ℕ) : ℝ) ≤ Real.exp p)
    (hP : ∀ k, Real.exp (3 * p + 16) ≤ (P k : ℝ)) :
    ∃ Q : ∀ k, FiniteProgressionPartition (P k),
      (∀ k c, (Q k).step c = ∏ a, (W a).modulus) ∧
      (∀ k c, 0 < (Q k).length c) ∧
      (∀ k c, (P k : ℝ) * Real.exp (-(3 * p + 16)) ≤ (Q k).length c) ∧
      (Fintype.card (∀ k, (Q k).Label) : ℝ) ≤
        Real.exp (Fintype.card K * (3 * p + 16)) ∧
      ∀ (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (frame : A → Option K × X → ℤ) (C : A → K → ℝ),
        (∀ a k, 0 ≤ C a k) →
        (∀ a k x, |(frame a (some k, x) : ℝ) / N x| * P k ≤ C a k) →
        ∃ coefficient : A → (∀ k, (Q k).Label) → ℂ,
          (∀ a c, ‖coefficient a c‖ ≤ 1) ∧
          ∀ a c (t : ∀ k, Fin ((Q k).length (c k))),
            ‖(W a).eval N poly (integerPhysicalSite
              (fun k => (((Q k).point (c k) (t k)).val : ℤ)) (frame a)) -
              coefficient a c‖ ≤
            (L : ℝ) * (Real.exp (-(2 * p)) / 4) * ∑ k, C a k := by
  let q := ∏ a, (W a).modulus
  have hq : 0 < q := Finset.prod_pos (fun a _ => (W a).modulus_pos)
  obtain ⟨Q, hstep, hlength, hlower, hnear, _, _, hcard⟩ :=
    exists_normalizedTwist_parameter_partition P q p hp hq hperiod hP
  refine ⟨Q, hstep, hlength, hlower, hcard, ?_⟩
  intro N poly frame C hC hslope
  let coefficient := fun a (c : ∀ k, (Q k).Label) =>
    (W a).eval N poly (integerPhysicalSite (fun k => ((Q k).start (c k) : ℤ)) (frame a))
  refine ⟨coefficient, fun a c => (W a).norm_eval_le N poly _, ?_⟩
  intro a c t
  have hqzero : (q : ZMod (W a).modulus) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
  apply eval_local_parameter_freezing (W a) N P
    (fun k => Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hP k)))
    poly (frame a) _ _ (C a) (hC a) (by positivity) (hslope a)
  · intro k
    simpa only [Int.cast_natCast] using hnear k (c k) (t k)
  · intro k
    simp only [FiniteProgressionPartition.point_val, hstep, Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, hqzero, zero_mul, add_zero]

theorem exists_common_local_parameter_cells_with_correlation [IsEmpty (Σ j, J j)]
    (W : A → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (P : K → ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hperiod : ((∏ a, (W a).modulus : ℕ) : ℝ) ≤ Real.exp p)
    (hP : ∀ k, Real.exp (3 * p + 16) ≤ (P k : ℝ)) :
    ∃ Q : ∀ k, FiniteProgressionPartition (P k),
      (∀ k c, (Q k).step c = ∏ a, (W a).modulus) ∧
      (∀ k c, 0 < (Q k).length c) ∧
      (∀ k c, (P k : ℝ) * Real.exp (-(3 * p + 16)) ≤ (Q k).length c) ∧
      (Fintype.card (∀ k, (Q k).Label) : ℝ) ≤
        Real.exp (Fintype.card K * (3 * p + 16)) ∧
      ∀ (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (frame : A → Option K × X → ℤ) (C : A → K → ℝ),
        (∀ a k, 0 ≤ C a k) →
        (∀ a k x, |(frame a (some k, x) : ℝ) / N x| * P k ≤ C a k) →
        ∀ (a : A) (μ : FiniteProbabilityWeights (∀ k, Fin (P k)))
          (signal : (∀ k, Fin (P k)) → ℂ) (δ : ℝ),
          0 < δ → (∀ t, ‖signal t‖ ≤ 1) →
          δ ≤ ‖μ.complexMean (fun t => star ((W a).eval N poly
            (integerPhysicalSite (fun k => ((t k).val : ℤ)) (frame a))) * signal t)‖ →
          ∃ (c : ∀ k, (Q k).Label)
            (hc : 0 < μ.mass (Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c))),
            δ / (2 * Fintype.card (∀ k, (Q k).Label)) ≤
              μ.mass (Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c)) ∧
            δ / 2 - (L : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, C a k) ≤
              ‖(μ.condition (Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c))
                hc).complexMean signal‖ := by
  obtain ⟨Q, hstep, hlength, hlower, hcard, hfreeze⟩ :=
    exists_common_local_parameter_freezing W P p hp hperiod hP
  refine ⟨Q, hstep, hlength, hlower, hcard, ?_⟩
  intro N poly frame C hC hslope a μ signal δ hδ hsignal hbias
  obtain ⟨coefficient, hcoefficient, herr⟩ := hfreeze N poly frame C hC hslope
  let label := BoxProgressionPartition.cell Q
  let twist := fun t : ∀ k, Fin (P k) =>
    (W a).eval N poly (integerPhysicalSite (fun k => ((t k).val : ℤ)) (frame a))
  let : Nonempty (∀ k, (Q k).Label) := ⟨fun k => (Q k).cell
    ⟨0, Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hP k))⟩⟩
  obtain ⟨c, hc, hmass, hb⟩ := μ.exists_large_correlating_fiber label
    (fun t => star (twist t) * signal t) hδ (fun t => by
      rw [norm_mul, norm_star]
      exact (mul_le_mul ((W a).norm_eval_le N poly _) (hsignal t)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) hbias
  refine ⟨c, hc, hmass, ?_⟩
  let ν := μ.condition (Finset.univ.filter (fun t => label t = c)) hc
  apply correlation_after_freezing ν twist signal (coefficient a c)
    (hcoefficient a c) hsignal ?_ hb
  intro t ht
  have htc : label t = c := by
    by_contra hn
    exact ht (by simp only [ν, FiniteProbabilityWeights.condition,
      Finset.mem_filter, Finset.mem_univ, true_and, hn, ite_false, zero_div])
  have he := herr a (label t) (fun k => (Q k).offset (t k))
  simpa only [label, BoxProgressionPartition.cell, FiniteProgressionPartition.point_cell_offset,
    htc] using he

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_untwisted_subrectangle_of_fullSliceLaw
    {A K X : Type*} [Fintype A] [Fintype K] [DecidableEq K] [Fintype X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)] [IsEmpty (Σ j, J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (W : A → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    {P : K → ℕ} {q : ℕ} (S : ResidueBoxSlice P q) (hq : 0 < q)
    (hlen : ∀ k, 0 < S.length k) {cost p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ k, Real.exp (-cost) * (P k : ℝ) ≤ S.length k)
    (hP : ∀ k, Real.exp (cost + (3 * p + 16)) ≤ (P k : ℝ))
    (hperiod : ((∏ a, (W a).modulus : ℕ) : ℝ) ≤ Real.exp p)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (frame : A → Option K × X → ℤ) (C : A → K → ℝ)
    (hC : ∀ a k, 0 ≤ C a k)
    (hslope : ∀ a k x, |(frame a (some k, x) : ℝ) / N x| * P k ≤ C a k)
    (a : A) (signal : integerBox P → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsignal : ∀ t, ‖signal t‖ ≤ 1)
    (hbias : δ ≤ ‖(S.fullSliceLaw hlen).complexMean (fun t =>
      star ((W a).eval N poly (integerPhysicalSite t.val (frame a))) * signal t)‖) :
    ∃ T : ResidueBoxSlice P (q * ∏ a, (W a).modulus),
      0 < q * ∏ a, (W a).modulus ∧
      (∀ k, 0 < T.length k) ∧
      (∀ k, Real.exp (-(cost + (3 * p + 16))) * (P k : ℝ) ≤ T.length k) ∧
      δ / 2 - 2 * (L : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, C a k) ≤
        ‖𝔼 t : (∀ k, Fin (T.length k)), signal (T.fullSlicePointInIntegerBox t)‖ := by
  have hSL : ∀ k, Real.exp (3 * p + 16) ≤ (S.length k : ℝ) :=
    fun k => S.length_large_of_cost hS hP k
  have htwo : ∀ k, 2 ≤ S.length k := by
    intro k
    have he := Real.add_one_le_exp (3 * p + 16)
    have hh := hSL k
    have : (2 : ℝ) ≤ S.length k := by linarith
    exact_mod_cast this
  let : ∀ k, Nonempty (Fin (S.length k)) := fun k => ⟨⟨0, hlen k⟩⟩
  obtain ⟨Q, hstep, hlength, hlower, hcard, hlocal⟩ :=
    exists_common_local_parameter_cells_with_correlation W S.length p hp hperiod hSL
  let newframe := fun a => S.pullbackIntegerFrame (frame a)
  have hnew : ∀ a k x,
      |(newframe a (some k, x) : ℝ) / N x| * S.length k ≤ 2 * C a k :=
    fun a k x => S.pullback_normalized_slope_bound htwo (frame a) N (C a) (hslope a) k x
  have hsite (a : A) (u : ∀ k, Fin (S.length k)) :
      integerPhysicalSite (fun k => ((u k).val : ℤ)) (newframe a) =
        integerPhysicalSite (S.fullSlicePointInIntegerBox u).val (frame a) := by
    rw [ResidueBoxSlice.integerPhysicalSite_pullback]
    congr 1
  let μ := FiniteProbabilityWeights.uniform (∀ k, Fin (S.length k))
  have hbound : δ ≤ ‖μ.complexMean (fun u => star ((W a).eval N poly
      (integerPhysicalSite (fun k => ((u k).val : ℤ)) (newframe a))) *
        signal (S.fullSlicePointInIntegerBox u))‖ := by
    rw [S.fullSliceLaw_complexMean] at hbias
    simpa only [μ, FiniteProbabilityWeights.uniform_complexMean, hsite] using hbias
  obtain ⟨c, hc, hmass, hcorr⟩ := hlocal N poly newframe (fun a k => 2 * C a k)
    (fun a k => mul_nonneg (by norm_num) (hC a k)) hnew a μ
    (fun u => signal (S.fullSlicePointInIntegerBox u)) δ hδ
    (fun u => hsignal _) hbound
  let T₀ := ResidueBoxSlice.parameterCell Q hstep c
  let T := S.composeSlice T₀
  have heval (u : ∀ k, Fin ((Q k).length (c k))) :
      T.fullSlicePointInIntegerBox u =
        S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c u) := by
    apply Subtype.ext
    funext k
    change ((S.start k + q * (Q k).start (c k) +
      (q * ∏ a, (W a).modulus) * (u k).val : ℕ) : ℤ) =
        ((S.start k + q * ((Q k).point (c k) (u k)).val : ℕ) : ℤ)
    rw [FiniteProgressionPartition.point_val, hstep]
    push_cast
    ring
  refine ⟨T, mul_pos hq (Finset.prod_pos (fun a _ => (W a).modulus_pos)),
    fun k => hlength k (c k), ?_, ?_⟩
  · intro k
    exact S.composeSlice_length_lower T₀ hS (fun k => hlower k (c k)) k
  · have hmean : (μ.condition
        (Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c)) hc).complexMean
          (fun u => signal (S.fullSlicePointInIntegerBox u)) =
        𝔼 u, signal (S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c u)) := by
      rw [FiniteProbabilityWeights.uniform_condition_complexMean]
      have hset : Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c) =
          partitionCell (BoxProgressionPartition.cell Q) c := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_partitionCell]
      rw [hset, BoxProgressionPartition.expect_cell_complex]
    rw [hmean] at hcorr
    have hexpect : (𝔼 t : (∀ k, Fin (T.length k)), signal (T.fullSlicePointInIntegerBox t)) =
        𝔼 u : (∀ k, Fin ((Q k).length (c k))),
          signal (S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c u)) := by
      change (𝔼 t : (∀ k, Fin ((Q k).length (c k))), signal (T.fullSlicePointInIntegerBox t)) = _
      apply Finset.expect_congr rfl
      intro t _
      rw [heval]
    rw [hexpect]
    have herror : (L : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, 2 * C a k) =
        2 * (L : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, C a k) := by
      rw [← Finset.mul_sum]
      ring
    rw [herror] at hcorr
    exact hcorr

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {A K X : Type*} [Fintype A] [Fintype K] [DecidableEq K] [Fintype X]
variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem exists_trimmed_local_parameter_cells_with_correlation [IsEmpty (Σ j, J j)]
    (W : A → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (P : K → ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hperiod : ((∏ a, (W a).modulus : ℕ) : ℝ) ≤ Real.exp p)
    (hP : ∀ k, Real.exp (3 * p + 16) ≤ (P k : ℝ)) :
    ∃ Q : ∀ k, FiniteProgressionPartition (P k),
      (∀ k c, (Q k).step c = ∏ a, (W a).modulus) ∧
      (∀ k c, 0 < (Q k).length c) ∧
      (∀ k c, (P k : ℝ) * Real.exp (-(3 * p + 16)) ≤ (Q k).length c) ∧
      (Fintype.card (∀ k, (Q k).Label) : ℝ) ≤
        Real.exp (Fintype.card K * (3 * p + 16)) ∧
      ∀ (N : X → ℕ), (∀ x, 0 < N x) →
        ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (B τ : ℝ),
        0 ≤ B → 0 ≤ τ → (∑ k, (P k : ℝ)) ≤ B →
        ∀ (z : A → rectangularWeightIndices 0 (trimmedSpatialWidths (K := K) B τ N) 1)
          (a : A) (μ : FiniteProbabilityWeights (∀ k, Fin (P k)))
          (signal : (∀ k, Fin (P k)) → ℂ) (δ : ℝ),
          0 < δ → (∀ t, ‖signal t‖ ≤ 1) →
          δ ≤ ‖μ.complexMean (fun t => star ((W a).eval N poly
            (centeredIntegerPhysicalSite (fun k => ((t k).val : ℤ)) N (z a).val)) * signal t)‖ →
          ∃ (c : ∀ k, (Q k).Label)
            (hc : 0 < μ.mass (Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c))),
            δ / (2 * Fintype.card (∀ k, (Q k).Label)) ≤
              μ.mass (Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c)) ∧
            δ / 2 - (L : ℝ) * Real.exp (-(2 * p)) * τ / 32 ≤
              ‖(μ.condition (Finset.univ.filter (fun t => BoxProgressionPartition.cell Q t = c))
                hc).complexMean signal‖ := by
  obtain ⟨Q, hstep, hlength, hlower, hcard, hfreeze⟩ :=
    exists_common_local_parameter_cells_with_correlation W P p hp hperiod hP
  refine ⟨Q, hstep, hlength, hlower, hcard, ?_⟩
  intro N hN poly B τ hB hτ hPB z a μ signal δ hδ hsignal hbias
  let frame := fun a => baseArrayJoin (fun k : K × X => (z a).val (some k.1, k.2))
    (fun x => integerBoxCenter N x + (z a).val (none, x))
  have heval (a : A) (u : K → ℤ) : integerPhysicalSite u (frame a) =
      centeredIntegerPhysicalSite u N (z a).val := by
    funext x
    simp only [frame, integerPhysicalSite, baseArrayJoin, centeredIntegerPhysicalSite, Pi.add_apply]
    ring
  let C : A → K → ℝ := fun _ k => τ * (P k : ℝ) / (8 * (1 + B))
  have hC : ∀ a k, 0 ≤ C a k := by intro a k; dsimp only [C]; positivity
  have hslope : ∀ a k x, |(frame a (some k, x) : ℝ) / N x| * P k ≤ C a k :=
    fun a k x => trimmedSpatial_normalized_parameter_slope P N hN hB hτ (z a) k x
  have hsum : (∑ k, C a k) ≤ τ / 8 := by
    have hb : 0 < 8 * (1 + B) := by positivity
    calc
      _ = τ * (∑ k, (P k : ℝ)) / (8 * (1 + B)) := by
        simp only [C, ← Finset.sum_div, Finset.mul_sum]
      _ ≤ τ * B / (8 * (1 + B)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPB hτ) hb.le
      _ ≤ τ / 8 := by
        apply (div_le_iff₀ hb).mpr
        nlinarith
  obtain ⟨c, hc, hmass, hcorr⟩ := hfreeze N poly frame C hC hslope a μ signal δ hδ hsignal
    (by simpa only [heval] using hbias)
  refine ⟨c, hc, hmass, ?_⟩
  have herr : (L : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, C a k) ≤
      (L : ℝ) * Real.exp (-(2 * p)) * τ / 32 := by
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  linarith

omit [Fintype A] [Fintype K] [DecidableEq K] [Fintype X] [∀ j, Fintype (J j)] in

theorem trimmed_local_freezing_error_le_quarter {p δ τ : ℝ}
    (hδ : 0 < δ) (hL : (L : ℝ) ≤ Real.exp p) (hδinv : δ⁻¹ ≤ Real.exp p)
    (hτ : 0 ≤ τ) (hτone : τ ≤ 1) :
    (L : ℝ) * Real.exp (-(2 * p)) * τ / 32 ≤ δ / 4 := by
  have he : Real.exp (-p) ≤ δ := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos p) hδ).mpr hδinv
  have hprod : (L : ℝ) * Real.exp (-(2 * p)) * τ ≤ δ := by
    calc
      _ ≤ Real.exp p * Real.exp (-(2 * p)) * 1 := by gcongr
      _ = Real.exp (-p) := by rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ δ := he
  linarith

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3

open scoped BigOperators Classical TensorProduct NNReal

namespace ResidueBoxSlice

theorem fin_mean_eq_translated_zero {K : Type*} [Fintype K] [DecidableEq K]
    {P : K → ℕ} {q : ℕ} (T : ResidueBoxSlice P q) (f : (K → ℤ) → ℂ) :
    (𝔼 t : (∀ k, Fin (T.length k)), f (T.fullSlicePointInIntegerBox t).val) =
      𝔼 x ∈ translatedIntegerBox (0 : K → ℤ) T.length,
        f (fun k => (q : ℤ) * x k + T.start k) := by
  have hzero : translatedIntegerBox (0 : K → ℤ) T.length = integerBox T.length := by
    ext x
    simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
  rw [hzero, integerBox_expect_eq_fin]
  apply Finset.expect_congr rfl
  intro t _
  congr 1
  funext k
  simp only [fullSlicePointInIntegerBox, point, Nat.cast_add, Nat.cast_mul, add_comm]

end ResidueBoxSlice

namespace VectorPolynomial.NormalizedPolynomialTwist

open BooleanCubeKernel

theorem exists_niltest_pair_correlation_subrectangle
    {A K X : Type*} [Fintype A] [Fintype K] [DecidableEq K] [Fintype X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)] [IsEmpty (Σ j, J j)]
    {periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (twists : A → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    {P : K → ℕ} {q : ℕ} (S : ResidueBoxSlice P q) (hq : 0 < q)
    (hlen : ∀ k, 0 < S.length k) {cost p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ k, Real.exp (-cost) * (P k : ℝ) ≤ S.length k)
    (hP : ∀ k, Real.exp (cost + (3 * p + 16)) ≤ (P k : ℝ))
    (hperiod : ((∏ a, (twists a).modulus : ℕ) : ℝ) ≤ Real.exp p)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (frame : A → Option K × X → ℤ) (C : A → K → ℝ)
    (hC : ∀ a k, 0 ≤ C a k)
    (hslope : ∀ a k x, |(frame a (some k, x) : ℝ) / N x| * P k ≤ C a k)
    {LG MG : Type*} [LieRing LG] [LieAlgebra ℚ LG] [LieRing MG] [LieAlgebra ℚ MG]
    {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
    {D : RationalFilteredNilmanifold LG s d} {E : RationalFilteredNilmanifold MG s e}
    (V : D.Niltest (fun _ : K => 1)) (Wlocal : E.Niltest (fun _ : K => 1))
    {pLocal : ℝ} (hV : V.ComplexityLE pLocal) (hW : Wlocal.normBound ≤ 1)
    (a : A) {δ : ℝ} (hδ : 0 < δ)
    (hbias : δ ≤ ‖(S.fullSliceLaw hlen).complexMean (fun t =>
      star ((twists a).eval N poly (integerPhysicalSite t.val (frame a))) *
        (V.eval t.val * Wlocal.eval t.val))‖) :
    ∃ T : ResidueBoxSlice P (q * ∏ a, (twists a).modulus),
      0 < q * ∏ a, (twists a).modulus ∧
      (∀ k, 0 < T.length k) ∧
      (∀ k, Real.exp (-(cost + (3 * p + 16))) * (P k : ℝ) ≤ T.length k) ∧
      δ / 2 - Real.exp pLocal *
          (2 * (Lip : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, C a k)) ≤
        ‖𝔼 x ∈ translatedIntegerBox (0 : K → ℤ) T.length,
          V.eval (fun k => ((q * ∏ a, (twists a).modulus : ℕ) : ℤ) * x k + T.start k) *
          Wlocal.eval (fun k => ((q * ∏ a, (twists a).modulus : ℕ) : ℤ) * x k + T.start k)‖ := by
  let signal : integerBox P → ℂ := fun t =>
    (Real.exp (-pLocal) : ℂ) * (V.eval t.val * Wlocal.eval t.val)
  have hsignal : ∀ t, ‖signal t‖ ≤ 1 := by
    intro t
    have hpartner : ‖Wlocal.eval t.val‖ ≤ 1 :=
      (Wlocal.norm_eval_le _).trans (by exact_mod_cast hW)
    have hprod : ‖V.eval t.val * Wlocal.eval t.val‖ ≤ Real.exp pLocal := by
      rw [norm_mul]
      exact (mul_le_mul (V.eval_budget hV _) hpartner (norm_nonneg _)
        (Real.exp_nonneg _)).trans_eq (mul_one _)
    dsimp only [signal]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-pLocal) * Real.exp pLocal :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hscaled : Real.exp (-pLocal) * δ ≤ ‖(S.fullSliceLaw hlen).complexMean
      (fun t => star ((twists a).eval N poly (integerPhysicalSite t.val (frame a))) * signal t)‖ := by
    have heq : (S.fullSliceLaw hlen).complexMean
        (fun t => star ((twists a).eval N poly (integerPhysicalSite t.val (frame a))) * signal t) =
        (Real.exp (-pLocal) : ℂ) * (S.fullSliceLaw hlen).complexMean (fun t =>
          star ((twists a).eval N poly (integerPhysicalSite t.val (frame a))) *
            (V.eval t.val * Wlocal.eval t.val)) := by
      rw [← FiniteProbabilityWeights.complexMean_mul_left]
      congr 1
      funext t
      dsimp only [signal]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left hbias (Real.exp_nonneg _)
  obtain ⟨T, hTq, hTlen, hTlength, hc⟩ := exists_untwisted_subrectangle_of_fullSliceLaw
    twists S hq hlen hp hS hP hperiod N poly frame C hC hslope a signal
    (mul_pos (Real.exp_pos _) hδ) hsignal hscaled
  have hmean : ‖𝔼 t : (∀ k, Fin (T.length k)), signal (T.fullSlicePointInIntegerBox t)‖ =
      Real.exp (-pLocal) *
        ‖𝔼 t : (∀ k, Fin (T.length k)),
          V.eval (T.fullSlicePointInIntegerBox t).val * Wlocal.eval (T.fullSlicePointInIntegerBox t).val‖ := by
    simp only [signal, ← Finset.mul_expect, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [hmean] at hc
  have he : Real.exp pLocal * Real.exp (-pLocal) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrestore := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg pLocal)
  have hlhs : Real.exp pLocal * (Real.exp (-pLocal) * δ / 2 -
      2 * (Lip : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, C a k)) =
      δ / 2 - Real.exp pLocal *
        (2 * (Lip : ℝ) * (Real.exp (-(2 * p)) / 4) * (∑ k, C a k)) := by
    rw [mul_sub, ← mul_div_assoc, ← mul_assoc, he, one_mul]
  have hcancel (x : ℝ) : Real.exp pLocal * (Real.exp (-pLocal) * x) = x := by
    rw [← mul_assoc, he, one_mul]
  rw [hlhs, hcancel] at hrestore
  refine ⟨T, hTq, hTlen, hTlength, ?_⟩
  rwa [T.fin_mean_eq_translated_zero (fun x => V.eval x * Wlocal.eval x)] at hrestore

end VectorPolynomial.NormalizedPolynomialTwist
end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

namespace ResidueBoxSlice

theorem fullSlicePoint_normalized_distance_le
    {K : Type*} [Fintype K] [DecidableEq K] {P : K → ℕ} {q : ℕ}
    (S : ResidueBoxSlice P q) (htwo : ∀ k, 2 ≤ S.length k)
    (u v : ∀ k, Fin (S.length k)) {η : ℝ}
    (hnear : ∀ k, |((u k).val : ℝ) / S.length k -
      ((v k).val : ℝ) / S.length k| ≤ η) (k : K) :
    |((S.fullSlicePointInIntegerBox u).val k : ℝ) / P k -
      ((S.fullSlicePointInIntegerBox v).val k : ℝ) / P k| ≤ 2 * η := by
  have htwoK := htwo k
  have hlen : (0 : ℝ) < S.length k := by exact_mod_cast (by omega : 0 < S.length k)
  have hP : (0 : ℝ) < P k := by
    have h := S.inside k 0 (by omega)
    exact_mod_cast (show 0 < P k by omega)
  have hspan : (q : ℝ) * S.length k ≤ 2 * (P k : ℝ) := by
    exact_mod_cast S.stride_mul_length_le_twice k (htwo k)
  have hfac : (q : ℝ) * S.length k / P k ≤ 2 := (div_le_iff₀ hP).mpr hspan
  have hfac0 : 0 ≤ (q : ℝ) * S.length k / P k := by positivity
  have heq : ((S.fullSlicePointInIntegerBox u).val k : ℝ) / P k -
      ((S.fullSlicePointInIntegerBox v).val k : ℝ) / P k =
      ((q : ℝ) * S.length k / P k) *
        (((u k).val : ℝ) / S.length k - ((v k).val : ℝ) / S.length k) := by
    simp only [fullSlicePointInIntegerBox, point, Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  rw [heq, abs_mul, abs_of_nonneg hfac0]
  exact mul_le_mul hfac (hnear k) (abs_nonneg _) (by norm_num)

end ResidueBoxSlice

namespace VectorPolynomial.NormalizedPolynomialTwist

theorem exists_untwisted_subrectangle_of_fullSliceLaw_of_variation
    {K : Type*} [Fintype K] [DecidableEq K]
    {P : K → ℕ} {q : ℕ} (S : ResidueBoxSlice P q) (hq : 0 < q)
    (hlen : ∀ k, 0 < S.length k) {cost p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ k, Real.exp (-cost) * (P k : ℝ) ≤ S.length k)
    (hP : ∀ k, Real.exp (cost + (3 * p + 16)) ≤ (P k : ℝ))
    {M : ℕ} (hM : 0 < M) (hMexp : (M : ℝ) ≤ Real.exp p)
    (twist : integerBox P → ℂ) (htwist : ∀ t, ‖twist t‖ ≤ 1)
    {ε : ℝ}
    (hvariation : ∀ u v : integerBox P,
      (∀ k, (u.val k : ZMod M) = (v.val k : ZMod M)) →
      (∀ k, |(u.val k : ℝ) / P k - (v.val k : ℝ) / P k| ≤
        2 * (Real.exp (-(2 * p)) / 4)) → ‖twist u - twist v‖ ≤ ε)
    (signal : integerBox P → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsignal : ∀ t, ‖signal t‖ ≤ 1)
    (hbias : δ ≤ ‖(S.fullSliceLaw hlen).complexMean
      (fun t => star (twist t) * signal t)‖) :
    ∃ T : ResidueBoxSlice P (q * M),
      0 < q * M ∧ (∀ k, 0 < T.length k) ∧
      (∀ k, Real.exp (-(cost + (3 * p + 16))) * (P k : ℝ) ≤ T.length k) ∧
      δ / 2 - ε ≤
        ‖𝔼 t : (∀ k, Fin (T.length k)), signal (T.fullSlicePointInIntegerBox t)‖ := by
  have hSL : ∀ k, Real.exp (3 * p + 16) ≤ (S.length k : ℝ) :=
    fun k => S.length_large_of_cost hS hP k
  have htwo : ∀ k, 2 ≤ S.length k := by
    intro k
    have he := Real.add_one_le_exp (3 * p + 16)
    have hh := hSL k
    have : (2 : ℝ) ≤ S.length k := by linarith
    exact_mod_cast this
  let : ∀ k, Nonempty (Fin (S.length k)) := fun k => ⟨⟨0, hlen k⟩⟩
  obtain ⟨Q, hstep, hlength, hlower, _, hnear, _, _⟩ :=
    exists_normalizedTwist_parameter_partition S.length M p hp hM hMexp hSL
  let label := BoxProgressionPartition.cell Q
  let base := fun (c : ∀ k, (Q k).Label) =>
    BoxProgressionPartition.point Q c (fun k => ⟨0, hlength k (c k)⟩)
  let coefficient := fun c => twist (S.fullSlicePointInIntegerBox (base c))
  have herr (c : ∀ k, (Q k).Label) (t : ∀ k, Fin ((Q k).length (c k))) :
      ‖twist (S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c t)) -
        coefficient c‖ ≤ ε := by
    apply hvariation
    · intro k
      simp only [ResidueBoxSlice.fullSlicePointInIntegerBox, ResidueBoxSlice.point,
        BoxProgressionPartition.point, FiniteProgressionPartition.point_val, hstep, base,
        Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Nat.cast_zero,
        zero_mul, add_zero]
    · exact S.fullSlicePoint_normalized_distance_le htwo _ _
        (fun k => hnear k (c k) (t k) ⟨0, hlength k (c k)⟩)
  let μ := FiniteProbabilityWeights.uniform (∀ k, Fin (S.length k))
  let pulledTwist := fun u => twist (S.fullSlicePointInIntegerBox u)
  let pulledSignal := fun u => signal (S.fullSlicePointInIntegerBox u)
  have hbound : δ ≤ ‖μ.complexMean (fun u => star (pulledTwist u) * pulledSignal u)‖ := by
    rw [S.fullSliceLaw_complexMean] at hbias
    simpa only [μ, pulledTwist, pulledSignal, FiniteProbabilityWeights.uniform_complexMean] using hbias
  let : Nonempty (∀ k, (Q k).Label) := ⟨fun k => (Q k).cell ⟨0, hlen k⟩⟩
  obtain ⟨c, hc, _, hb⟩ := μ.exists_large_correlating_fiber label
    (fun t => star (pulledTwist t) * pulledSignal t) hδ (fun t => by
      rw [norm_mul, norm_star]
      exact (mul_le_mul (htwist _) (hsignal _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)) hbound
  let ν := μ.condition (Finset.univ.filter (fun t => label t = c)) hc
  have hcorr : δ / 2 - ε ≤ ‖ν.complexMean pulledSignal‖ := by
    apply correlation_after_freezing ν pulledTwist pulledSignal (coefficient c)
      (htwist _) (fun t => hsignal _) ?_ hb
    intro t ht
    have htc : label t = c := by
      by_contra hn
      exact ht (by simp only [ν, FiniteProbabilityWeights.condition,
        Finset.mem_filter, Finset.mem_univ, true_and, hn, ite_false, zero_div])
    have he := herr (label t) (fun k => (Q k).offset (t k))
    have hpoint : BoxProgressionPartition.point Q (label t)
        (fun k => (Q k).offset (t k)) = t := by
      funext k
      exact (Q k).point_cell_offset (t k)
    rw [hpoint, htc] at he
    exact he
  let T₀ := ResidueBoxSlice.parameterCell Q hstep c
  let T := S.composeSlice T₀
  have heval (u : ∀ k, Fin ((Q k).length (c k))) :
      T.fullSlicePointInIntegerBox u =
        S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c u) := by
    apply Subtype.ext
    funext k
    change ((S.start k + q * (Q k).start (c k) +
      (q * M) * (u k).val : ℕ) : ℤ) =
        ((S.start k + q * ((Q k).point (c k) (u k)).val : ℕ) : ℤ)
    rw [FiniteProgressionPartition.point_val, hstep]
    push_cast
    ring
  refine ⟨T, mul_pos hq hM, fun k => hlength k (c k), ?_, ?_⟩
  · exact fun k => S.composeSlice_length_lower T₀ hS (fun k => hlower k (c k)) k
  · have hmean : ν.complexMean pulledSignal =
        𝔼 u, signal (S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c u)) := by
      dsimp only [ν, μ, pulledSignal]
      rw [FiniteProbabilityWeights.uniform_condition_complexMean]
      have hset : Finset.univ.filter (fun t => label t = c) =
          partitionCell (BoxProgressionPartition.cell Q) c := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_partitionCell, label]
      rw [hset, BoxProgressionPartition.expect_cell_complex]
    rw [hmean] at hcorr
    have hexpect : (𝔼 t : (∀ k, Fin (T.length k)), signal (T.fullSlicePointInIntegerBox t)) =
        𝔼 u : (∀ k, Fin ((Q k).length (c k))),
          signal (S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c u)) := by
      change (𝔼 t : (∀ k, Fin ((Q k).length (c k))), signal (T.fullSlicePointInIntegerBox t)) = _
      apply Finset.expect_congr rfl
      intro t _
      rw [heval]
    rwa [hexpect]

end VectorPolynomial.NormalizedPolynomialTwist
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical TensorProduct NNReal

namespace VectorPolynomial.NormalizedPolynomialTwist

open BooleanCubeKernel

theorem exists_niltest_pair_correlation_subrectangle_of_variation
    {K : Type*} [Fintype K] [DecidableEq K]
    {P : K → ℕ} {q : ℕ} (S : ResidueBoxSlice P q) (hq : 0 < q)
    (hlen : ∀ k, 0 < S.length k) {cost p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ k, Real.exp (-cost) * (P k : ℝ) ≤ S.length k)
    (hP : ∀ k, Real.exp (cost + (3 * p + 16)) ≤ (P k : ℝ))
    {M : ℕ} (hM : 0 < M) (hMexp : (M : ℝ) ≤ Real.exp p)
    (twist : integerBox P → ℂ) (htwist : ∀ t, ‖twist t‖ ≤ 1)
    {ε : ℝ}
    (hvariation : ∀ u v : integerBox P,
      (∀ k, (u.val k : ZMod M) = (v.val k : ZMod M)) →
      (∀ k, |(u.val k : ℝ) / P k - (v.val k : ℝ) / P k| ≤
        2 * (Real.exp (-(2 * p)) / 4)) → ‖twist u - twist v‖ ≤ ε)
    {LG MG : Type*} [LieRing LG] [LieAlgebra ℚ LG] [LieRing MG] [LieAlgebra ℚ MG]
    {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    [TopologicalSpace (ℝ ⊗[ℚ] MG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] MG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] MG)] [T2Space (ℝ ⊗[ℚ] MG)]
    {D : RationalFilteredNilmanifold LG s d} {E : RationalFilteredNilmanifold MG s e}
    (V : D.Niltest (fun _ : K => 1)) (Wlocal : E.Niltest (fun _ : K => 1))
    {pLocal : ℝ} (hV : V.ComplexityLE pLocal) (hW : Wlocal.normBound ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hbias : δ ≤ ‖(S.fullSliceLaw hlen).complexMean (fun t =>
      star (twist t) *
        (V.eval t.val * Wlocal.eval t.val))‖) :
    ∃ T : ResidueBoxSlice P (q * M),
      0 < q * M ∧
      (∀ k, 0 < T.length k) ∧
      (∀ k, Real.exp (-(cost + (3 * p + 16))) * (P k : ℝ) ≤ T.length k) ∧
      δ / 2 - Real.exp pLocal *
          ε ≤
        ‖𝔼 x ∈ translatedIntegerBox (0 : K → ℤ) T.length,
          V.eval (fun k => ((q * M : ℕ) : ℤ) * x k + T.start k) *
          Wlocal.eval (fun k => ((q * M : ℕ) : ℤ) * x k + T.start k)‖ := by
  let signal : integerBox P → ℂ := fun t =>
    (Real.exp (-pLocal) : ℂ) * (V.eval t.val * Wlocal.eval t.val)
  have hsignal : ∀ t, ‖signal t‖ ≤ 1 := by
    intro t
    have hpartner : ‖Wlocal.eval t.val‖ ≤ 1 :=
      (Wlocal.norm_eval_le _).trans (by exact_mod_cast hW)
    have hprod : ‖V.eval t.val * Wlocal.eval t.val‖ ≤ Real.exp pLocal := by
      rw [norm_mul]
      exact (mul_le_mul (V.eval_budget hV _) hpartner (norm_nonneg _)
        (Real.exp_nonneg _)).trans_eq (mul_one _)
    dsimp only [signal]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-pLocal) * Real.exp pLocal :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hscaled : Real.exp (-pLocal) * δ ≤ ‖(S.fullSliceLaw hlen).complexMean
      (fun t => star (twist t) * signal t)‖ := by
    have heq : (S.fullSliceLaw hlen).complexMean
        (fun t => star (twist t) * signal t) =
        (Real.exp (-pLocal) : ℂ) * (S.fullSliceLaw hlen).complexMean (fun t =>
          star (twist t) *
            (V.eval t.val * Wlocal.eval t.val)) := by
      rw [← FiniteProbabilityWeights.complexMean_mul_left]
      congr 1
      funext t
      dsimp only [signal]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left hbias (Real.exp_nonneg _)
  obtain ⟨T, hTq, hTlen, hTlength, hc⟩ := exists_untwisted_subrectangle_of_fullSliceLaw_of_variation
    S hq hlen hp hS hP hM hMexp twist htwist hvariation signal
    (mul_pos (Real.exp_pos _) hδ) hsignal hscaled
  have hmean : ‖𝔼 t : (∀ k, Fin (T.length k)), signal (T.fullSlicePointInIntegerBox t)‖ =
      Real.exp (-pLocal) *
        ‖𝔼 t : (∀ k, Fin (T.length k)),
          V.eval (T.fullSlicePointInIntegerBox t).val * Wlocal.eval (T.fullSlicePointInIntegerBox t).val‖ := by
    simp only [signal, ← Finset.mul_expect, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [hmean] at hc
  have he : Real.exp pLocal * Real.exp (-pLocal) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrestore := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg pLocal)
  have hlhs : Real.exp pLocal * (Real.exp (-pLocal) * δ / 2 -
      ε) =
      δ / 2 - Real.exp pLocal *
        ε := by
    rw [mul_sub, ← mul_div_assoc, ← mul_assoc, he, one_mul]
  have hcancel (x : ℝ) : Real.exp pLocal * (Real.exp (-pLocal) * x) = x := by
    rw [← mul_assoc, he, one_mul]
  rw [hlhs, hcancel] at hrestore
  refine ⟨T, hTq, hTlen, hTlength, ?_⟩
  rwa [T.fin_mean_eq_translated_zero (fun x => V.eval x * Wlocal.eval x)] at hrestore

end VectorPolynomial.NormalizedPolynomialTwist
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeTwistedSliceBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem nativeTwistedSlice_freezing_error {p L mass : ℝ}
    (hp : 0 ≤ p) (_hL : 0 ≤ L) (hLp : L ≤ Real.exp p)
    (hmass : 0 ≤ mass) (hmass1 : mass ≤ 1) :
    Real.exp p * (2 * L * (Real.exp (-(2 * (2 * p + 2))) / 4) * mass) ≤
      Real.exp (-p) / 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp 4
    linarith
  have hsmall : 2 * Real.exp (-4) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos 4)).mpr (by simpa using h2)
  calc
    _ ≤ Real.exp p * (2 * Real.exp p * (Real.exp (-(2 * (2 * p + 2))) / 4) * 1) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLp (by norm_num)) (by positivity)
      · exact hmass1
      · exact hmass
      · positivity
    _ = 2 * Real.exp (-4) * Real.exp (-2 * p) / 4 := by
      rw [mul_one]
      have he : Real.exp p * Real.exp p * Real.exp (-(2 * (2 * p + 2))) =
          Real.exp (-4) * Real.exp (-2 * p) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = 2 * (Real.exp p * Real.exp p * Real.exp (-(2 * (2 * p + 2)))) / 4 := by ring
        _ = _ := by rw [he]; ring
    _ ≤ Real.exp (-p) / 4 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc
        _ ≤ 1 * Real.exp (-2 * p) := mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)
        _ ≤ Real.exp (-p) := by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)

theorem nativeTwistedSlice_bias_precision (p : ℝ) :
    Real.exp (-(p + 2)) ≤ Real.exp (-p) / 4 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; norm_num at this ⊢; exact this
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 2
    norm_num only [pow_two, mul_comm, ← Real.exp_add] at h
    exact h
  rw [show -(p + 2) = -p - 2 by ring, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) hfour

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PhysicalRowsCoveredL1Sampling
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_physical_jet_covered_l1_sampling (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option (Fin dim)) I stride)) (_hG : G.Nonempty)
    (V : Option (Fin dim) × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Lg Cf Cg : ℝ≥0) (_hf : LipschitzWith Lf f) (_hg : LipschitzWith Lg g)
    (_hfb : ∀ y, ‖f y‖ ≤ Cf) (_hgb : ∀ y, ‖g y‖ ≤ Cg)
    {η Q : ℝ} (_hη : 0 < η) (_hQ : 0 ≤ Q)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Q)
    (_hLQ : (((Lf + Lg) * ∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Q) (_hηQ : η⁻¹ ≤ Real.exp Q)
    (_hfreqP : Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P)
    (_hcoeffP : Real.exp (2 * Q * (2 * Q + 2) ^ 4) * (Cf + Cg : ℝ≥0) ≤ Real.exp P)
    {E : ℝ} (_hmass : (∫ y, ‖f (coveredJetAmbientTorus U 1 y) -
      g (coveredJetAmbientTorus U 1 y)‖
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ E),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
      selectedResidueDensityMass stride G V (fun z =>
        ‖f (coveredJetAmbientTorus U 1
          (physicalCubeRowSample U q rows p _hm (standardPhysicalCubeOutput z))) -
          g (coveredJetAmbientTorus U 1
            (physicalCubeRowSample U q rows p _hm (standardPhysicalCubeOutput z)))‖) ≤ E + 2 * η + ε := by
  obtain ⟨A, hA, hsample⟩ := exists_coefficient_ambient_l1_sampling m
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows P hP hn hd U _ _ _ μ _ _ ν _ _ p hp hm q hq hqP stride hs R S ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb η Q hη hQ hdim hLQ hηQ hfreqP hcoeffP E hmass
  let jet := coefficientAmbientRowsJet (J := J) rows
  let Ljet : ℝ≥0 := ∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0)
  have hjet : LipschitzWith Ljet jet := coefficientAmbientRowsJet_lipschitz rows
  have hhaar : (∫ x, ‖f (jet (coefficientAmbientTorus U x)) -
      g (jet (coefficientAmbientTorus U x))‖ ∂μ) ≤ E := by
    let error := fun y => ‖f (coveredJetAmbientTorus U 1 y) - g (coveredJetAmbientTorus U 1 y)‖
    let rowJet := euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin dim) (Fin dim) ℤ) rows
    have hperiod : integerScalarLattice (Fin dim) (1 : ℤ) ≤
        (1 : Matrix (Fin dim) (Fin dim) ℤ).mulVecLin.range := by
      intro v _
      exact ⟨v, by simp⟩
    have hp := euclideanCoefficientJetMap_measurePreserving U (fun _ => 0)
      (1 : Matrix (Fin dim) (Fin dim) ℤ) 1 one_ne_zero hperiod rows hinj hrows μ ν
    have he : AEStronglyMeasurable error (Measure.map rowJet μ) := by
      rw [hp.map_eq]
      exact (((hf.continuous.comp (coveredJetAmbientTorus_continuous U 1)).sub
        (hg.continuous.comp (coveredJetAmbientTorus_continuous U 1))).norm).aestronglyMeasurable
    have hi := (integral_map hp.measurable.aemeasurable he).symm
    rw [hp.map_eq] at hi
    simp only [jet, coefficientAmbientRowsJet_eq]
    exact hi.trans_le hmass
  have hLip : (((Lf * Ljet + Lg * Ljet : ℝ≥0) : ℝ)) ≤ Real.exp Q := by
    simpa only [add_mul] using hLQ
  obtain ⟨hZ, he⟩ := hsample hP hn hd U μ p hp hm q hq hqP stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    (fun z => f (jet z)) (fun z => g (jet z)) (Lf * Ljet) (Lg * Ljet) Cf Cg
    (hf.comp hjet) (hg.comp hjet) (fun z => hfb _) (fun z => hgb _)
    hη hQ hdim hLip hηQ hfreqP hcoeffP hhaar
  refine ⟨hZ, ?_⟩
  have hid (z : Option (Fin dim) × I → ℤ) :
      jet (coefficientAmbientTorus U (affineCoefficientCoverSample U p hm q
        (fun k j => (z (k,j) : ℝ)))) =
      coveredJetAmbientTorus U 1
        (physicalCubeRowSample U q rows p hm (standardPhysicalCubeOutput z)) :=
    (coefficientAmbientRowsJet_eq rows U _).trans
      (congrArg (coveredJetAmbientTorus U 1) (by
        have he : standardPhysicalCubeFrame (standardPhysicalCubeOutput z) = z := by
          funext t
          rcases t with ⟨k, x⟩
          cases k <;> rfl
        simpa only [he] using
          coefficientCoverSample_physicalRows U q p hp hm rows (standardPhysicalCubeOutput z)))
  simpa only [hid] using he

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalRowsCoveredL1Perturbation
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_physical_jet_covered_l1_perturbation (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp P)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option (Fin dim)) I stride)) (_hG : G.Nonempty)
    (V : Option (Fin dim) × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Lg Cf Cg : ℝ≥0) (_hf : LipschitzWith Lf f) (_hg : LipschitzWith Lg g)
    (_hfb : ∀ y, ‖f y‖ ≤ Cf) (_hgb : ∀ y, ‖g y‖ ≤ Cg)
    {η Q : ℝ} (_hη : 0 < η) (_hQ : 0 ≤ Q)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Q)
    (_hLQ : (((Lf + Lg) * ∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Q) (_hηQ : η⁻¹ ≤ Real.exp Q)
    (_hfreqP : Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P)
    (_hcoeffP : Real.exp (2 * Q * (2 * Q + 2) ^ 4) * (Cf + Cg : ℝ≥0) ≤ Real.exp P)
    (ideal : EuclideanJetLayers U O → ℂ) (_hi : Measurable ideal)
    {δ : ℝ} (_happrox : ∀ y, ‖ideal y - g (coveredJetAmbientTorus U 1 y)‖ ≤ δ)
    {E : ℝ} (_hmass : (∫ y, ‖f (coveredJetAmbientTorus U 1 y) - ideal y‖
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ E),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
      selectedResidueDensityMass stride G V (fun z =>
        ‖f (coveredJetAmbientTorus U 1
          (physicalCubeRowSample U q rows p _hm (standardPhysicalCubeOutput z))) -
          ideal (physicalCubeRowSample U q rows p _hm (standardPhysicalCubeOutput z))‖) ≤ E + 2 * δ + (2 * η + ε) := by
  obtain ⟨A, hA, hsample⟩ := exists_physical_jet_covered_l1_sampling m dim
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows P hP hn hd U _ _ _ μ _ _ ν _ _ p hp hm q hq hqP stride hs R S ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb η Q hη hQ hdim hLQ hηQ hfreqP hcoeffP ideal hi δ happ E hmass
  let ξ := Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
  let actual := fun y => f (coveredJetAmbientTorus U 1 y)
  let surrogate := fun y => g (coveredJetAmbientTorus U 1 y)
  obtain ⟨hZ, he⟩ := hsample rows hinj hrows hP hn hd U μ ν p hp hm q hq hqP stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR G hG V hV hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb hη hQ hdim hLQ hηQ hfreqP hcoeffP
    (E := ∫ y, ‖actual y - surrogate y‖ ∂ξ) le_rfl
  refine ⟨hZ, ?_⟩
  exact selectedResidueDensityMass_l1_surrogate ξ stride G V hV hZ
    (fun z => physicalCubeRowSample U q rows p hm (standardPhysicalCubeOutput z))
    actual ideal surrogate
    (hf.continuous.comp (coveredJetAmbientTorus_continuous U 1)).measurable hi
    (hg.continuous.comp (coveredJetAmbientTorus_continuous U 1)).measurable
    (fun y => hfb _) (fun y => hgb _) happ hmass
    (he.trans_eq (by ring))

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PhysicalRowsBudgetedL1Perturbation
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_physical_jet_l1_perturbation_budgeted (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {T : ℝ} (_hP : 0 ≤ T) (_hn : (Fintype.card I : ℝ) ≤ T)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ T)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp T)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp T) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp T) (_hεP : 1 / ε ≤ Real.exp T)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((T + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((T + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option (Fin dim)) I stride)) (_hG : G.Nonempty)
    (V : Option (Fin dim) × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Lg Cf Cg : ℝ≥0) (_hf : LipschitzWith Lf f) (_hg : LipschitzWith Lg g)
    (_hfb : ∀ y, ‖f y‖ ≤ Cf) (_hgb : ∀ y, ‖g y‖ ≤ Cg)
    {η : ℝ} (_hη : 0 < η)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ T)
    (_hLf : (Lf : ℝ) ≤ Real.exp T) (_hLg : (Lg : ℝ) ≤ Real.exp T)
    (_hCf : (Cf : ℝ) ≤ Real.exp T) (_hCg : (Cg : ℝ) ≤ Real.exp T)
    (_hjet : (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) ≤ Real.exp T)
    (_hηT : η⁻¹ ≤ Real.exp T)
    (ideal : EuclideanJetLayers U O → ℂ) (_hi : Measurable ideal)
    {δ : ℝ} (_happrox : ∀ y, ‖ideal y - g (coveredJetAmbientTorus U 1 y)‖ ≤ δ)
    {E : ℝ} (_hmass : (∫ y, ‖f (coveredJetAmbientTorus U 1 y) - ideal y‖
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ E),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
      selectedResidueDensityMass stride G V (fun z =>
        ‖f (coveredJetAmbientTorus U 1
          (physicalCubeRowSample U q rows p _hm (standardPhysicalCubeOutput z))) -
          ideal (physicalCubeRowSample U q rows p _hm (standardPhysicalCubeOutput z))‖) ≤ E + 2 * δ + (2 * η + ε) := by
  obtain ⟨A₀, hA₀, hsample⟩ := exists_physical_jet_covered_l1_perturbation m dim
  obtain ⟨A, hA, hthreshold⟩ := exists_ambientL1SamplingThreshold_bound A₀
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows T hT hn hd U _ _ _ μ _ _ ν _ _ p hp hm q hq hqT stride hs R S ρ ε
    hS hST hρ hε hρT hεT hstride H hsize hrank hR G hG V hV hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb η hη hdim hLf hLg hCf hCg hjet hηT ideal hi δ happ E hmass
  obtain ⟨hQ, hTQ, hTP, hLip, hηQ, hfreq, hcoeff⟩ :=
    ambientL1SamplingBudget_bounds hT hLf hLg hCf hCg hjet hηT
  have heTP := Real.exp_le_exp.mpr hTP
  have hlarge := Real.exp_le_exp.mpr (hthreshold T hT)
  exact hsample rows hinj hrows (hT.trans hTP) (hn.trans hTP) (hd.trans hTP) U μ ν p hp hm
    q hq (hqT.trans heTP) stride hs hS (hST.trans heTP) hρ hε
    (hρT.trans heTP) (hεT.trans heTP) hstride H (fun i => hlarge.trans (hsize i)) hrank
    (hlarge.trans hR) G hG V hV hwidth f g Lf Lg Cf Cg hf hg hfb hgb
    hη hQ (hdim.trans hTQ) hLip hηQ hfreq hcoeff ideal hi happ hmass

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRowsAmbientProjectedFamilyMultiple
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_mean_coefficient_unit_expansion
    {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {Y : Type*} [Fintype Y] (law : FiniteProbabilityWeights Y)
    (g : Y → CoefficientTorus (K := K) U → ℝ) (C L : ℝ≥0) {δ : ℝ}
    (h : ∀ y, ∃ (F : Type) (inst : Fintype F), let _ := inst
      ∃ (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : F → ℂ),
        (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) ∧
        (∑ a, ‖coeff a‖) ≤ C ∧
        ∀ z, ‖(g y z : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) :
    ∃ (F : Type) (inst : Fintype F), let _ := inst
      ∃ (coeff : F → ℂ) (factor : F → (CoefficientAmbientIndex K J → UnitAddCircle) → ℂ),
        (∑ a, ‖coeff a‖) ≤ C ∧
        (∀ a, LipschitzWith (Fintype.card (CoefficientAmbientIndex K J) *
          (CircleFourier.characterLipConstant * L)) (factor a)) ∧
        (∀ a z, ‖factor a z‖ ≤ 1) ∧
        ∀ z, ‖(law.mean (fun y => g y z) : ℂ) -
          ∑ a, coeff a * factor a (coefficientAmbientTorus U z)‖ ≤ δ := by
  obtain ⟨F, inst, freq, coeff, hf, hc, happ⟩ := exists_coefficientFourierMixture U law g h
  let _ := inst
  let factor := fun a => ambientIntegerCharacter (fun t : CoefficientAmbientIndex K J =>
    freq a t.1.1 t.1.2.val t.2)
  refine ⟨F, inst, coeff, factor, hc, ?_, ?_, ?_⟩
  · intro a
    exact ambientIntegerCharacter_lipschitz _ L (fun t => hf a t.1.1 t.1.2.val t.1.2.property t.2)
  · intro a z
    exact (ambientIntegerCharacter_norm _ z).le
  · intro z
    have he := coefficientFourierAmbient_eq U freq coeff z
    change (∑ a, coeff a * factor a (coefficientAmbientTorus U z)) = _ at he
    rw [he]
    exact happ z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {Y : Type*} [Fintype Y] (law : FiniteProbabilityWeights Y)
local notation "Row" => (fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (Fin.val j + 1)})
variable (g : Y → EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)

noncomputable def physicalRowsProjectedMean (law : FiniteProbabilityWeights Y) (g : Y → EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ) (y : EuclideanJetLayers U Row) : ℂ :=
  law.complexMean (fun a => (g a (physicalRowsToStandard U y) : ℂ))

theorem physicalRowsProjectedMean_measurable (hg : ∀ a, Measurable (g a)) :
    Measurable (physicalRowsProjectedMean U law g) := by
  unfold physicalRowsProjectedMean FiniteProbabilityWeights.complexMean
  exact Finset.measurable_sum Finset.univ (fun a _ =>
    ((hg a).comp (physicalRowsToStandard_continuous U).measurable).complex_ofReal.const_mul _)

theorem physicalRowsProjectedMean_norm_le {C : ℝ} (hg : ∀ a y, |g a y| ≤ C)
    (y : EuclideanJetLayers U Row) : ‖physicalRowsProjectedMean U law g y‖ ≤ C := by
  apply (law.norm_complexMean_le_mean_norm _).trans
  apply (law.mean_mono (fun a => ?_)).trans_eq (law.mean_const C)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hg a (physicalRowsToStandard U y)

theorem physicalRowsProjectedMean_sample {X : Type*}
    (d : ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j ex, coefficients (p j) ex ∈ U j) (v : X → (Unit ⊕ Fin q) → ℤ) :
    physicalRowsProjectedMean U law g
      (physicalCubeRowSample U d (fun j => (Subtype.val : Row j → Finset (Fin q))) p hm v) =
      law.complexMean (fun a => (g a (physicalCubeEuclideanSample U d p hm v) : ℂ)) := by
  unfold physicalRowsProjectedMean
  rw [physicalRowsToStandard_sample U d p hp hm]

theorem exists_physicalRowsProjectedMean_unit_expansion (C L : ℝ≥0) {δ : ℝ}
    (h : ∀ y, ∃ (F : Type) (inst : Fintype F), let _ := inst
      ∃ (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (coeff : F → ℂ),
        (∀ a j ex, ex.degree ≤ j.val + 1 → ∀ t, |(frequency a j ex t : ℝ)| ≤ L) ∧
        (∑ a, ‖coeff a‖) ≤ C ∧
        ∀ z, ‖(g y (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) :
    ∃ (F : Type) (inst : Fintype F), let _ := inst
      ∃ (coeff : F → ℂ) (factor : F → (CoefficientAmbientIndex (Fin q) J → UnitAddCircle) → ℂ),
        (∑ a, ‖coeff a‖) ≤ C ∧
        (∀ a, LipschitzWith (Fintype.card (CoefficientAmbientIndex (Fin q) J) *
          (CircleFourier.characterLipConstant * L)) (factor a)) ∧
        (∀ a z, ‖factor a z‖ ≤ 1) ∧
        ∀ z, ‖physicalRowsProjectedMean U law g
          (euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ)
            (fun j => (Subtype.val : Row j → Finset (Fin q))) z) -
          ∑ a, coeff a * factor a (coefficientAmbientTorus U z)‖ ≤ δ := by
  obtain ⟨F, inst, coeff, factor, hc, hf, hfb, happ⟩ :=
    exists_mean_coefficient_unit_expansion U law (fun y z => g y (standardPhysicalJetMap U z)) C L h
  let _ := inst
  refine ⟨F, inst, coeff, factor, hc, hf, hfb, ?_⟩
  intro z
  unfold physicalRowsProjectedMean
  rw [physicalRowsToStandard_coefficient, FiniteProbabilityWeights.complexMean_ofReal]
  exact happ z

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open VectorPolynomial
open scoped Classical BigOperators NNReal

attribute [local irreducible] boundedBooleanJetRows

variable {m dim : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
local notation "Row" => (fun j : Fin m =>
  {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (Fin.val j + 1)})
noncomputable local instance (priority := 2000) physicalRowsAmbientFintype (j : Fin m) : Fintype (Row j) :=
  Finset.Subtype.fintype (boundedBooleanJetRows (Fin dim) (j.val + 1))
local notation "Std" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))

noncomputable def physicalRowsAmbientToStandard
    (z : JetAmbientIndex Row J → UnitAddCircle) : JetAmbientIndex Std J → UnitAddCircle :=
  fun a => z ⟨a.1, (boundedBooleanJetRowsEquiv (Fin dim) (a.1.val + 1)).symm a.2.1, a.2.2⟩

theorem physicalRowsAmbientToStandard_lipschitz :
    LipschitzWith 1 (physicalRowsAmbientToStandard (m := m) (dim := dim) (J := J)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro a
  exact dist_le_pi_dist z w _

theorem physicalRowsAmbientToStandard_eq (U : ∀ j, Submodule ℝ (J j → ℝ))
    (y : EuclideanJetLayers U Row) :
    physicalRowsAmbientToStandard (coveredJetAmbientTorus U 1 y) =
      coveredJetAmbientTorus U 1 (physicalRowsToStandard U y) := rfl

theorem finiteProbability_ambient_mean
    {Y X A B : Type*} [Fintype Y] [PseudoEMetricSpace A] [PseudoEMetricSpace B]
    (law : FiniteProbabilityWeights Y) (g : Y → X → ℝ) (F : Y → B → ℝ)
    (r : A → B) (q : X → A) {L C : ℝ≥0}
    (hr : LipschitzWith 1 r) (hF : ∀ a, LipschitzWith L (F a))
    (hFb : ∀ a z, F a z ∈ Set.Icc (0 : ℝ) C)
    (hFv : ∀ a x, g a x = F a (r (q x))) :
    ∃ G : A → ℂ, LipschitzWith L G ∧ (∀ z, ‖G z‖ ≤ C) ∧
      ∀ x, law.complexMean (fun a => (g a x : ℂ)) = G (q x) := by
  let R := fun z : A => law.mean (fun a => F a (r z))
  have hR : LipschitzWith L R := by
    apply law.mean_lipschitz_uniform_emetric
    intro a
    simpa only [mul_one, Function.comp_def] using (hF a).comp hr
  have hRb (z : A) : R z ∈ Set.Icc (0 : ℝ) C :=
    ⟨law.mean_nonneg (fun a => (hFb a _).1),
      (law.mean_mono (fun a => (hFb a _).2)).trans_eq (law.mean_const _)⟩
  refine ⟨fun z => (R z : ℂ), ?_, ?_, ?_⟩
  · simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitzWith.comp hR
  · intro z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hRb z).1]
    exact (hRb z).2
  · intro x
    simp only [hFv, law.complexMean_ofReal]
    rfl

theorem exists_physicalRowsProjectedMean_ambient
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {Y : Type*} [Fintype Y] (law : FiniteProbabilityWeights Y)
    (g : Y → EuclideanJetLayers U Std → ℝ)
    (F : Y → (JetAmbientIndex Std J → UnitAddCircle) → ℝ)
    {L C : ℝ≥0} (hF : ∀ a, LipschitzWith L (F a))
    (hFb : ∀ a z, F a z ∈ Set.Icc (0 : ℝ) C)
    (hFv : ∀ a y, g a y = F a (coveredJetAmbientTorus U 1 y)) :
    ∃ G : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
      LipschitzWith L G ∧ (∀ z, ‖G z‖ ≤ C) ∧
      ∀ y, physicalRowsProjectedMean U law g y = G (coveredJetAmbientTorus U 1 y) := by
  have he (a : Y) (y : EuclideanJetLayers U Row) :
      g a (physicalRowsToStandard U y) =
        F a (physicalRowsAmbientToStandard (coveredJetAmbientTorus U 1 y)) :=
    (hFv a (physicalRowsToStandard U y)).trans
      (congrArg (F a) (physicalRowsAmbientToStandard_eq U y).symm)
  obtain ⟨G, hG, hGb, hGv⟩ := finiteProbability_ambient_mean
    (X := EuclideanJetLayers U Row)
    (A := JetAmbientIndex Row J → UnitAddCircle)
    (B := JetAmbientIndex Std J → UnitAddCircle)
    law (fun a (y : EuclideanJetLayers U Row) => g a (physicalRowsToStandard U y)) F
    (physicalRowsAmbientToStandard (m := m) (dim := dim) (J := J))
    (coveredJetAmbientTorus (O := Row) U 1)
    physicalRowsAmbientToStandard_lipschitz hF hFb he
  refine ⟨G, ?_, hGb, hGv⟩
  convert hG using 1
  congr 1
  exact Subsingleton.elim _ _

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_allocated_rows_ambient_projected_family (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + (q + 2 : ℕ) + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
    [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μrows : Measure (CoefficientTorus (K := Fin q) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)} => ν j))
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
      allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin q)) : ℝ≥0) *
      Real.toNNReal (Real.exp ((P + (q + 2 : ℕ) + A) ^ A))
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)
    let Row := fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)}
    let Tuple := PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S)
    ∃ g : Tuple → EuclideanJetLayers U Row → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S c x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : Row j → Finset (Fin q)))) = realDensityMeasure ξ (g y)) ∧
      (∀ y, physicalDensityProjection U (allocatedPhysicalCubeRoot B U b S c x y)
        (allocatedPhysicalCubeDirections B U b S x y) d density
        (fun z => g y ((physicalRowsStandardEquiv U).symm z))) ∧
      ∀ law : FiniteProbabilityWeights Tuple,
        ∃ F : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
          LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
          (∀ z, ‖F z‖ ≤ cap) ∧
          ∀ z, law.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z) := by
  obtain ⟨A, hA, hcover⟩ := exists_allocated_ambient_projected_density m q
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  obtain ⟨d, hd, hdb, hcover⟩ := hcover B U b S c x hP hG hc hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    _ _ _ μrows _ _ density cap cover ξ densityLip sectionLip reconstructionLip Row Tuple
  have hex (y : Tuple) := hcover y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  choose g F hgc hgb hgi hgm hglaw hprojection hFb hFl hvalue using hex
  let rowG := fun (y : Tuple) (z : EuclideanJetLayers U Row) => g y (physicalRowsToStandard U z)
  have hpres := physicalRowsToStandard_measurePreserving U μrows ν
  refine ⟨rowG, fun y => (hgc y).comp (physicalRowsToStandard_continuous U),
    fun y z => hgb y _, ?_, ?_, ?_, ?_⟩
  · intro y
    convert hpres.integrable_comp_of_integrable (hgi y) using 1
    congr! (transparency := .reducible)
    dsimp only [ξ]
    congr! (transparency := .reducible)
  · intro y
    exact physicalRows_projected_density_law U μrows ν _ _ _ (g y) (hglaw y)
  · intro y
    exact hprojection y
  · intro law
    obtain ⟨Fmean, hFm, hFmb, hFmv⟩ := exists_physicalRowsProjectedMean_ambient U law g F
      (C := allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m))
      hFl (by simpa only [NNReal.coe_pow] using hFb) hvalue
    refine ⟨Fmean, ?_, ?_, hFmv⟩
    · exact hFm
    · simpa only [NNReal.coe_pow] using hFmb

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_allocated_rows_ambient_projected_family_multiple (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∀ (period : ℕ), 0 < period → (period : ℝ) ≤ Real.exp P →
    ∃ d : ℕ, period ∣ d ∧ 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + (q + 2 : ℕ) + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
    [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μrows : Measure (CoefficientTorus (K := Fin q) U))
    [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)} => ν j))
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
      allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin q)) : ℝ≥0) *
      Real.toNNReal (Real.exp ((P + (q + 2 : ℕ) + A) ^ A))
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)
    let Row := fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)}
    let Tuple := PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S)
    ∃ g : Tuple → EuclideanJetLayers U Row → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧
      (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S c x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : Row j → Finset (Fin q)))) = realDensityMeasure ξ (g y)) ∧
      (∀ y, physicalDensityProjection U (allocatedPhysicalCubeRoot B U b S c x y)
        (allocatedPhysicalCubeDirections B U b S x y) d density
        (fun z => g y ((physicalRowsStandardEquiv U).symm z))) ∧
      (∀ y, ∃ F : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
        LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
        (∀ z, ‖F z‖ ≤ cap) ∧
        ∀ z, (g y z : ℂ) = F (coveredJetAmbientTorus U 1 z)) ∧
      ∀ law : FiniteProbabilityWeights Tuple,
        ∃ F : (JetAmbientIndex Row J → UnitAddCircle) → ℂ,
          LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
          (∀ z, ‖F z‖ ≤ cap) ∧
          ∀ z, law.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z) := by
  obtain ⟨A, hA, hcover⟩ := exists_allocated_ambient_projected_density_multiple m q
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod period hp hpP
  obtain ⟨d, hdiv, hd, hdb, hcover⟩ := hcover B U b S c x hP hG hc hL hperiod period hp hpP
  refine ⟨d, hdiv, hd, hdb, ?_⟩
  intro _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    _ _ _ μrows _ _ density cap cover ξ densityLip sectionLip reconstructionLip Row Tuple
  have hex (y : Tuple) := hcover y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  choose g F hgc hgb hgi hgm hglaw hprojection hFb hFl hvalue using hex
  let rowG := fun (y : Tuple) (z : EuclideanJetLayers U Row) => g y (physicalRowsToStandard U z)
  have hpres := physicalRowsToStandard_measurePreserving U μrows ν
  refine ⟨rowG, fun y => (hgc y).comp (physicalRowsToStandard_continuous U),
    fun y z => hgb y _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    convert hpres.integrable_comp_of_integrable (hgi y) using 1
    congr! (transparency := .reducible)
    dsimp only [ξ]
    congr! (transparency := .reducible)
  · intro y
    have he := hpres.integral_comp (physicalRowsStandardEquiv U).measurableEmbedding (g y)
    convert he.trans (hgm y) using 1
    congr! (transparency := .reducible)
  · intro y
    exact physicalRows_projected_density_law U μrows ν _ _ _ (g y) (hglaw y)
  · intro y
    exact hprojection y
  · intro y
    let pointLaw := FiniteProbabilityWeights.pointWeights y
    obtain ⟨Fmean, hFm, hFmb, hFmv⟩ := exists_physicalRowsProjectedMean_ambient U pointLaw g F
      (C := allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m))
      hFl (by simpa only [NNReal.coe_pow] using hFb) hvalue
    refine ⟨Fmean, hFm, ?_, ?_⟩
    · simpa only [NNReal.coe_pow] using hFmb
    · intro z
      simpa only [physicalRowsProjectedMean, pointLaw, FiniteProbabilityWeights.pointWeights_complexMean] using hFmv z
  · intro law
    obtain ⟨Fmean, hFm, hFmb, hFmv⟩ := exists_physicalRowsProjectedMean_ambient U law g F
      (C := allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m))
      hFl (by simpa only [NNReal.coe_pow] using hFb) hvalue
    refine ⟨Fmean, ?_, ?_, hFmv⟩
    · exact hFm
    · simpa only [NNReal.coe_pow] using hFmb

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedCanonicalProjectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

noncomputable def canonicalProjectionRowCost (m dim : ℕ) : ℕ :=
  Fintype.card (Finset (Fin dim)) *
    ∑ j : Fin m, Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1))

noncomputable def allocatedCanonicalProjectionLog (m dim : ℕ) (P coverLog : ℝ) : ℝ :=
  allocatedFourierLogBudget m P + coverLog + canonicalProjectionRowCost m dim

theorem exists_allocatedCanonicalProjection_budget (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P coverLog : ℝ, 0 ≤ P → 0 ≤ coverLog →
      allocatedCanonicalProjectionLog m dim P coverLog ≤ (P + coverLog + A) ^ A := by
  obtain ⟨a, ha, hfourier⟩ := exists_allocatedFourierLogBudget_bound m
  let polynomial : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C a) ^ a + Polynomial.X +
      Polynomial.C (canonicalProjectionRowCost m dim)
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget polynomial
  refine ⟨A, hA, ?_⟩
  intro P coverLog hP hcoverLog
  have hpow : (P + a) ^ a ≤ (P + coverLog + a) ^ a := by
    gcongr
    linarith only [hcoverLog]
  have hpoly := hbound (P + coverLog) (add_nonneg hP hcoverLog)
  have hle : allocatedCanonicalProjectionLog m dim P coverLog ≤
      (P + coverLog + a) ^ a + (P + coverLog) + canonicalProjectionRowCost m dim := by
    unfold allocatedCanonicalProjectionLog
    linarith only [hfourier P hP, hpow, hP]
  apply hle.trans
  simpa [polynomial, Polynomial.eval₂_pow] using hpoly

theorem exists_allocatedCanonicalProjection_composed_budget (m dim Acover : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ P : ℝ, 0 ≤ P →
      let coverLog := (P + (dim + 2 : ℕ) + Acover) ^ Acover
      let Aproj := Classical.choose (exists_allocatedCanonicalProjection_budget m dim)
      coverLog ≤ (P + C) ^ C ∧
        (P + coverLog + Aproj) ^ Aproj ≤ (P + C) ^ C := by
  let Aproj := Classical.choose (exists_allocatedCanonicalProjection_budget m dim)
  let coverPolynomial : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C (dim + 2) + Polynomial.C Acover) ^ Acover
  let densityPolynomial : Polynomial ℕ :=
    (Polynomial.X + coverPolynomial + Polynomial.C Aproj) ^ Aproj
  obtain ⟨C, hC, hbound⟩ :=
    exists_natPolynomial_eval_budget (coverPolynomial + densityPolynomial)
  refine ⟨C, hC, ?_⟩
  intro P hP coverLog Aprojection
  have hsum : coverLog + (P + coverLog + Aprojection) ^ Aprojection ≤ (P + C) ^ C := by
    simpa [coverPolynomial, densityPolynomial, Polynomial.eval₂_pow, coverLog,
      Aprojection, Aproj] using hbound P hP
  have hcover : 0 ≤ coverLog := by dsimp [coverLog]; positivity
  have hdensity : 0 ≤ (P + coverLog + Aprojection) ^ Aprojection := by positivity
  exact ⟨(le_add_of_nonneg_right hdensity).trans hsum,
    (le_add_of_nonneg_left hcover).trans hsum⟩

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)

theorem AllocatedSourceNumerics.canonical_projection_bounds
    {P : ℝ} (h : AllocatedSourceNumerics B U b S C V P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (dim : ℕ) {coverLog : ℝ} (hcoverLog : 0 ≤ coverLog) :
    let A := Classical.choose (exists_allocatedCanonicalProjection_budget m dim)
    let budget := (P + coverLog + A) ^ A
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let densityLip : ℝ≥0 := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
      allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip : ℝ≥0 := Fintype.card (Finset (Fin dim)) * Real.toNNReal (Real.exp coverLog)
    let reconstructionLip : ℝ≥0 :=
      ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) : ℝ≥0)
    cap ≤ Real.exp budget ∧
      ((densityLip * sectionLip * reconstructionLip : ℝ≥0) : ℝ) ≤ Real.exp budget := by
  intro A budget cap densityLip sectionLip reconstructionLip
  have hinput := allocatedCoefficient_fourier_input_budget (J := J) B R σ S.value S.positive C V
    h.nonneg h.degree h.variable_count hR hσ h.radius_inv h.width_inv h.coefficients
    h.real_axes h.integer_axes h.ambient_axes h.profile h.length h.chart h.covolume
  have hdensity : (densityLip : ℝ) ≤ Real.exp (allocatedFourierLogBudget m P) :=
    hinput.2.2.2
  have hpoly : allocatedCanonicalProjectionLog m dim P coverLog ≤ budget :=
    (Classical.choose_spec (exists_allocatedCanonicalProjection_budget m dim)).2 P coverLog
      h.nonneg hcoverLog
  have hfourier : allocatedFourierLogBudget m P ≤
      allocatedCanonicalProjectionLog m dim P coverLog := by
    unfold allocatedCanonicalProjectionLog
    exact (le_add_of_nonneg_right hcoverLog).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hrowCost : (canonicalProjectionRowCost m dim : ℝ) ≤
      Real.exp (canonicalProjectionRowCost m dim) := by
    linarith only [Real.add_one_le_exp (canonicalProjectionRowCost m dim : ℝ)]
  have hroweq : (sectionLip : ℝ) * reconstructionLip =
      Real.exp coverLog * (canonicalProjectionRowCost m dim : ℝ) := by
    simp only [sectionLip, reconstructionLip, canonicalProjectionRowCost,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sum, Real.coe_toNNReal,
      Real.exp_nonneg, Nat.cast_mul, Nat.cast_sum]
    ring
  refine ⟨hinput.2.2.1.trans (Real.exp_le_exp.mpr (hfourier.trans hpoly)), ?_⟩
  calc
    _ = (densityLip : ℝ) * ((sectionLip : ℝ) * reconstructionLip) := by
      simp only [NNReal.coe_mul, mul_assoc]
    _ = (densityLip : ℝ) * (Real.exp coverLog * (canonicalProjectionRowCost m dim : ℝ)) := by rw [hroweq]
    _ ≤ Real.exp (allocatedFourierLogBudget m P) *
        (Real.exp coverLog * Real.exp (canonicalProjectionRowCost m dim)) := by
      gcongr
    _ = Real.exp (allocatedCanonicalProjectionLog m dim P coverLog) := by
      simp only [allocatedCanonicalProjectionLog, Real.exp_add]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hpoly

end Erdos3.VectorPolynomial

end

end OAI
end

