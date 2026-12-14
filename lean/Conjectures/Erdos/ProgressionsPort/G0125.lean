import Conjectures.Erdos.ProgressionsPort.G0123

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFixedScaleJointMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_allocated_narrow_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let pa := fun (base : X → ℤ) j => translate (fun d => (base d : ℝ)) (p j)
    let hma := fun (base : X → ℤ) j => coefficients_translate_mem (U j) (fun d => (base d : ℝ)) (p j) (hm j)
    let density := fun base z => allocatedCoefficientDensity B U basis hb o hR hσ S
      (affineSampleCoefficientTorus U (pa base) (hma base) (fun k d => (z (k, d) : ℝ)))
    ∃ (_hwidths : ∀ z, 0 < widths z) (_hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
      (∀ base, |selectedResidueDensityMass stride T widths (density base) - 1| ≤
        3 * positiveProjectionAccuracy P) ∧
      ∀ (bases : Finset (X → ℤ)), bases.Nonempty →
        let Z := selectedJointDensityMass bases stride T widths density
        |Z - 1| ≤ Real.exp (-P) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2 := by
  obtain ⟨A₀, _, hmass⟩ := exists_affine_coefficient_density_mass m
  obtain ⟨b, _, hbnd⟩ := exists_positiveComparisonDataBudget_bound m 0
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C b) ^ b + 8 * Polynomial.X + 128 + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ hW hWP hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank T hT widths pa hma density
  have h2P : 0 ≤ 2 * P := mul_nonneg (by norm_num) hP
  have hP2P : P ≤ 2 * P := by linarith
  have hτξ : 0 < ξ * τ := mul_pos hξ hτ
  have hτξP : (ξ * τ)⁻¹ ≤ Real.exp (2 * P) := by
    rw [mul_inv_rev]
    calc
      τ⁻¹ * ξ⁻¹ ≤ Real.exp P * Real.exp P := by gcongr
      _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
  let Q := positiveComparisonDataBudget m 0 P + spatialSamplingBudget (2 * P)
  have hdata := positiveComparisonDataBudget_bounds m 0 hP
  have hdataQ : positiveComparisonDataBudget m 0 P ≤ Q :=
    le_add_of_nonneg_right (h2P.trans (le_spatialSamplingBudget h2P))
  have hspatialQ : spatialSamplingBudget (2 * P) ≤ Q := le_add_of_nonneg_left hdata.1
  have hPQ : P ≤ Q := hdata.2.1.trans hdataQ
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hExp := Real.exp_le_exp.mpr hPQ
  have hcut : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    have hbase : Q + (A₀ : ℝ) ≤ (P + b) ^ b + 8 * P + 128 + A₀ := by
      have h := hbnd P hP
      dsimp [Q, spatialSamplingBudget]
      linarith
    calc
      _ ≤ ((P + b) ^ b + 8 * P + 128 + A₀) ^ A₀ :=
        pow_le_pow_left₀ (add_nonneg hQ (Nat.cast_nonneg A₀)) hbase A₀
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hbudget P hP
  obtain ⟨_, F, inst, frequency, coeff, hfreq, hcoeff, happ⟩ :=
    exists_allocated_positive_fourier_data B U basis hb o S C V hC hV 0
      hR hσ hσ1 Cinv hCinv hchart hsmall hP hmSize hK hRP hσP hcount hI hn hJ hAP hLP hCP hVP
  let _ := inst
  have hspec := allocatedCoefficientDensity_spec B U basis hb o hR hσ S
    hσ1 Cinv hCinv hchart hsmall μ ν
  have hN (d) : 0 < N d := by exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hwidths := narrowTrimmedSpatialWidths_pos (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτ hξ N hN
  have hwidthLower (z : Option (LayerSamplerVariables G I n B) × X) :
      spatialWidthFraction (2 * P) (ξ * τ) * (N z.2 : ℝ) ≤ widths z :=
    (spatialWidthFraction_le_allocated_width h2P hW
      (hWP.trans (Real.exp_le_exp.mpr hP2P)) hτξ.le N z).trans
        (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)
  have hη : 0 < positiveProjectionAccuracy P := Real.exp_pos _
  have hηQ : 1 / positiveProjectionAccuracy P ≤ Real.exp Q := by
    simp only [one_div, positiveProjectionAccuracy, Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.mpr (hdata.2.2.1.trans hdataQ)
  have hlocal (base : X → ℤ) :
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z,
        |selectedResidueDensityMass stride T widths (density base) - 1| ≤
          3 * positiveProjectionAccuracy P := by
    have hpa (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (pa base j) :=
      degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
    have hranka (j) : HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (pa base j) :=
      (hasLayerSamplingRank_translate_iff _ _ _ _ _ _ (hp j)).mpr (hrank j)
    obtain ⟨hZ, hclose⟩ := hmass hQ (hX.trans hPQ) (hdim.trans hPQ) U μ
      (Real.exp_nonneg Q) le_rfl frequency
      (fun t j d hd i => (hfreq t j d hd i).trans (Real.exp_le_exp.mpr hdataQ))
      coeff (Real.exp_nonneg Q) le_rfl (hcoeff.trans (Real.exp_le_exp.mpr hdataQ))
      (pa base) hpa (hma base) stride hs (Real.exp_nonneg Q) le_rfl
      (spatialWidthFraction_pos (2 * P) hτξ) hη
      ((spatialWidthFraction_inv_le h2P hτξ hτξP).trans (Real.exp_le_exp.mpr hspatialQ)) hηQ
      (fun d => (hsP d).trans hExp) (fun d => (N d : ℝ))
      (fun d => (Real.exp_le_exp.mpr hcut).trans (hsize d)) hranka
      ((Real.exp_le_exp.mpr hcut).trans hRank) T hT widths hwidths
      hwidthLower
      (allocatedCoefficientDensity B U basis hb o hR hσ S) hspec.2.2.1 hspec.2.2.2.1 hη.le happ
    refine ⟨hZ, ?_⟩
    change |selectedResidueDensityMass stride T widths (density base) - 1| ≤
      2 * positiveProjectionAccuracy P + positiveProjectionAccuracy P at hclose
    linarith
  obtain ⟨hZ, _⟩ := hlocal 0
  have hclose (base) := (hlocal base).choose_spec
  exact ⟨hwidths, hZ, hclose, fun bases hbases =>
    selectedJointDensityMass_positive_accuracy bases hbases stride T widths density hP hclose⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

theorem narrowTrimmedSpatial_site_width {G J X : Type*}
    [Fintype G] [Fintype J] {W τ ξ : ℝ}
    (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (root : G ⊕ J → ℤ) (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) (i : X) :
    physicalSiteWidth root (narrowTrimmedSpatialWidths W τ ξ N) i ≤
      (spatialTrimMargin τ N i : ℝ) := by
  apply le_trans _ (spatialTrimMargin_fits hW hτ.le root hroot N i)
  unfold physicalSiteWidth
  exact add_le_add (narrowTrimmedSpatialWidths_le hW hτ hξ N hN _)
    (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (narrowTrimmedSpatialWidths_le hW hτ hξ N hN _) (abs_nonneg _)))

noncomputable def narrowPhysicalSiteMap {G J X T : Type*}
    [Fintype G] [Fintype J] [Fintype X] [DecidableEq X]
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ i, 0 < N i)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (root : T → G ⊕ J → ℤ) (hroot : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W) :
    (trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G) (J := J) W τ ξ N) 1) →
      T → integerBox N :=
  fun z t => ⟨jointIntegerPhysicalSite (root t) (z.1.val, z.2.val),
    jointIntegerPhysicalSite_mem_box (root t) N (spatialTrimMargin τ N) hmargin _
      (narrowTrimmedSpatial_site_width hW hτ hξ (root t) (hroot t) N hN) z⟩

theorem narrowPhysicalSiteMap_cast {G J X T : Type*}
    [Fintype G] [Fintype J] [Fintype X] [DecidableEq X]
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (N : X → ℕ) (hN : ∀ i, 0 < N i)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (root : T → G ⊕ J → ℤ) (hroot : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W)
    (z) (t) :
    (fun i => ((narrowPhysicalSiteMap hW hτ hξ N hN hmargin root hroot z t).val i : ℝ)) =
      (fun i => (z.1.val i : ℝ)) + physicalAffineSite (root t) z.2.val :=
  jointIntegerPhysicalSite_cast (root t) (z.1.val, z.2.val)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_narrow_oneSite_domination (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let pa := fun (base : X → ℤ) j => translate (fun d => (base d : ℝ)) (p j)
    let hma := fun (base : X → ℤ) j => coefficients_translate_mem (U j) (fun d => (base d : ℝ)) (p j) (hm j)
    let density := fun base z => allocatedCoefficientDensity B U basis hb o hR hσ S
      (affineSampleCoefficientTorus U (pa base) (hma base) (fun k d => (z (k, d) : ℝ)))
    ∃ (hwidths : ∀ z, 0 < widths z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∀ (base : X → ℤ) (root : LayerSamplerVariables G I n B → ℤ),
      (∀ k, |(root k : ℝ)| ≤ Real.exp P) →
    ∀ (φ : (X → ℝ) → ℝ), (∀ u, φ u ∈ Set.Icc (0 : ℝ) 1) →
      (∑' z, (selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal *
        (φ (fun i => (base i : ℝ) + physicalAffineSite root z i) * density base z)) ≤
      (∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) *
        (∑' z, (selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal *
          φ (fun i => (base i : ℝ) + physicalAffineSite root z i)) +
        3 * positiveProjectionAccuracy P := by
  obtain ⟨A₀, _, hcompare⟩ := exists_affine_oneSite_density_comparison m
  obtain ⟨b, _, hbnd⟩ := exists_positiveComparisonDataBudget_bound m 0
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C b) ^ b + 8 * Polynomial.X + 128 + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ hW hWP hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank T hT widths pa hma density
  have h2P : 0 ≤ 2 * P := mul_nonneg (by norm_num) hP
  have hP2P : P ≤ 2 * P := by linarith
  have hτξ : 0 < ξ * τ := mul_pos hξ hτ
  have hτξP : (ξ * τ)⁻¹ ≤ Real.exp (2 * P) := by
    rw [mul_inv_rev]
    calc
      τ⁻¹ * ξ⁻¹ ≤ Real.exp P * Real.exp P := by gcongr
      _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
  let Q := positiveComparisonDataBudget m 0 P + spatialSamplingBudget (2 * P)
  have hdata := positiveComparisonDataBudget_bounds m 0 hP
  have hdataQ : positiveComparisonDataBudget m 0 P ≤ Q :=
    le_add_of_nonneg_right (h2P.trans (le_spatialSamplingBudget h2P))
  have hspatialQ : spatialSamplingBudget (2 * P) ≤ Q := le_add_of_nonneg_left hdata.1
  have hPQ : P ≤ Q := hdata.2.1.trans hdataQ
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hExp := Real.exp_le_exp.mpr hPQ
  have hcut : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    have hbase : Q + (A₀ : ℝ) ≤ (P + b) ^ b + 8 * P + 128 + A₀ := by
      have h := hbnd P hP
      dsimp [Q, spatialSamplingBudget]
      linarith
    calc
      _ ≤ ((P + b) ^ b + 8 * P + 128 + A₀) ^ A₀ :=
        pow_le_pow_left₀ (add_nonneg hQ (Nat.cast_nonneg A₀)) hbase A₀
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hbudget P hP
  obtain ⟨_, F, inst, frequency, coeff, hfreq, hcoeff, happ⟩ :=
    exists_allocated_positive_fourier_data B U basis hb o S C V hC hV 0
      hR hσ hσ1 Cinv hCinv hchart hsmall hP hmSize hK hRP hσP hcount hI hn hJ hAP hLP hCP hVP
  let _ := inst
  have hN (d) : 0 < N d := by exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hwidths := narrowTrimmedSpatialWidths_pos (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτ hξ N hN
  have hwidthLower (z : Option (LayerSamplerVariables G I n B) × X) :
      spatialWidthFraction (2 * P) (ξ * τ) * (N z.2 : ℝ) ≤ widths z :=
    (spatialWidthFraction_le_allocated_width h2P hW
      (hWP.trans (Real.exp_le_exp.mpr hP2P)) hτξ.le N z).trans
        (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)
  have hη : 0 < positiveProjectionAccuracy P := Real.exp_pos _
  have hηQ : 1 / positiveProjectionAccuracy P ≤ Real.exp Q := by
    simp only [one_div, positiveProjectionAccuracy, Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.mpr (hdata.2.2.1.trans hdataQ)
  have hfiber (root : LayerSamplerVariables G I n B → ℤ) (y) :=
    allocatedCoefficientDensity_fiber_cap B U basis hb o hR hσ S (fun j => (V j : ℝ))
      (fun j => (V j).coe_nonneg) (fun j => (hV j).2) μ ν hσ1 Cinv hCinv hchart hsmall root y
  have hlocal (base : X → ℤ) (root : LayerSamplerVariables G I n B → ℤ)
      (hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
      (φ : (X → ℝ) → ℝ) (hφ : ∀ u, φ u ∈ Set.Icc (0 : ℝ) 1) :
      ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z,
      (∑' z, (selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal *
        (φ (fun i => (base i : ℝ) + physicalAffineSite root z i) * density base z)) ≤
      (∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) *
        (∑' z, (selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal *
          φ (fun i => (base i : ℝ) + physicalAffineSite root z i)) +
        3 * positiveProjectionAccuracy P := by
    have hpa (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (pa base j) :=
      degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
    have hranka (j) : HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (pa base j) :=
      (hasLayerSamplingRank_translate_iff _ _ _ _ _ _ (hp j)).mpr (hrank j)
    let ψ : (X → ℝ) → ℂ := fun v => (φ (fun i => (base i : ℝ) + v i) : ℂ)
    have hψ (v) : ‖ψ v‖ ≤ 1 := by
      dsimp only [ψ]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ _).1]
      exact (hφ _).2
    obtain ⟨hZ, he⟩ := hcompare hQ (hX.trans hPQ) (hdim.trans hPQ) U μ
      root (fun i => Fin.elim0 i) (Real.exp_nonneg Q) (Real.exp_nonneg Q) le_rfl le_rfl
      (fun s k => by
        have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
        simpa [affineSite, hs] using (hroot k).trans hExp)
      frequency (fun t j d hd i => (hfreq t j d hd i).trans (Real.exp_le_exp.mpr hdataQ))
      coeff (Real.exp_nonneg Q) le_rfl (hcoeff.trans (Real.exp_le_exp.mpr hdataQ))
      (pa base) hpa (hma base) stride hs (Real.exp_nonneg Q) le_rfl
      (spatialWidthFraction_pos (2 * P) hτξ) hη
      ((spatialWidthFraction_inv_le h2P hτξ hτξP).trans (Real.exp_le_exp.mpr hspatialQ)) hηQ
      (fun d => (hsP d).trans hExp) (fun d => (N d : ℝ))
      (fun d => (Real.exp_le_exp.mpr hcut).trans (hsize d)) hranka
      ((Real.exp_le_exp.mpr hcut).trans hRank)
      0 (by simp) (fun _ => ψ) (fun _ v => hψ v) T hT widths hwidths hwidthLower
      (allocatedCoefficientDensity B U basis hb o hR hσ S) (fun y => (hfiber root y).1)
      hη.le (fun y => by simpa only [norm_sub_rev] using happ y)
    simp only [layeredSiteWeight_physical, ψ] at he
    have hbound := selectedResidueSmoothPMF_test_le_of_complex stride T widths hwidths hZ
      (density base)
      (fun z => coefficientFiberAverage U μ root (allocatedCoefficientDensity B U basis hb o hR hσ S)
        (coefficientEvaluationTorus U root (affineSampleCoefficientTorus U (pa base) (hma base)
          (fun k i => (z (k, i) : ℝ)))))
      (fun z => φ (fun i => (base i : ℝ) + physicalAffineSite root z i))
      (fun z => (hfiber root _).2.2) (fun z => (hφ _).1) he
    refine ⟨hZ, hbound.trans_eq ?_⟩
    ring
  obtain ⟨hZ, _⟩ := hlocal 0 0 (by intro k; simpa using (Real.exp_nonneg P))
    (fun _ => 0) (fun _ => by simp)
  refine ⟨hwidths, hZ, ?_⟩
  intro base root hroot φ hφ
  exact (hlocal base root hroot φ hφ).choose_spec

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_allocated_fixed_scale_centered_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∃ (_hwidths : ∀ z, 0 < widths z) (_hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
      ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
        let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm center
        (∀ base, |selectedResidueDensityMass stride T widths (density base) - 1| ≤
          3 * positiveProjectionAccuracy P) ∧
        ∀ (bases : Finset (X → ℤ)), bases.Nonempty →
          let Z := selectedJointDensityMass bases stride T widths density
          |Z - 1| ≤ Real.exp (-P) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2 := by
  classical
  obtain ⟨A, hA, hnorm⟩ := exists_allocated_narrow_normalization m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ hW hWP hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank T hT widths
  obtain ⟨hwidths, hZ, _⟩ := hnorm B U basis S hb o μ ν hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP
    p hp hm stride hs hsP hW hWP hτ hτP hξ hξ1 hξP N hsize hrank hRank T hT
  refine ⟨hwidths, hZ, ?_⟩
  intro center
  obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
  let pc := fun j => subtractConstant (c j).val (p j)
  let hmc := fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)
  have hpc (j : Fin m) : DegreeLE (1 : X → ℕ) (j.val + 1) (pc j) :=
    (hp j).subtractConstant (c j).val
  have hrankc (j : Fin m) :
      HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (pc j) :=
    (hasLayerSamplingRank_subtractConstant_iff (Nat.zero_lt_succ _) _ _ (U j)
      (c j).val (p j)).mpr (hrank j)
  obtain ⟨_, _, hlocal, hjoint⟩ := hnorm B U basis S hb o μ ν hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP
    pc hpc hmc stride hs hsP hW hWP hτ hτP hξ hξ1 hξP N hsize hrankc hRank T hT
  change (∀ base, |selectedResidueDensityMass stride T widths
      (allocatedJointBaseDensity B U basis hb o hR hσ S X pc hmc base) - 1| ≤
        3 * positiveProjectionAccuracy P) at hlocal
  change ∀ bases : Finset (X → ℤ), bases.Nonempty →
    let Z := selectedJointDensityMass bases stride T widths
      (allocatedJointBaseDensity B U basis hb o hR hσ S X pc hmc)
    |Z - 1| ≤ Real.exp (-P) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2 at hjoint
  have hdensity := allocatedJointBaseDensity_subtractConstant_centered
    B U basis hb o hR hσ S p hm center c hc
  change allocatedJointBaseDensity B U basis hb o hR hσ S X pc hmc =
    allocatedCenteredJointDensity B U basis hb o hR hσ S p hm center at hdensity
  rw [hdensity] at hlocal hjoint
  exact ⟨hlocal, hjoint⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def AllocatedFixedScaleCenteredOneSiteStatement (m A : ℕ) : Prop :=
    ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let sample := fun (base : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) =>
      affineSampleCoefficientTorus U p hm (fun k i => (jointIntegerFrame (base,z) k i : ℝ))
    let D₀ := allocatedCoefficientDensity B U basis hb o hR hσ S
    ∃ (hwidths : ∀ z, 0 < widths z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∀ (base : X → ℤ) (root : LayerSamplerVariables G I n B → ℤ),
      (∀ k, |(root k : ℝ)| ≤ Real.exp P) →
    ∀ (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
      (φ : (X → ℝ) → ℂ), (∀ u, ‖φ u‖ ≤ 1) →
      let fiber := fun z => coefficientFiberAverage U μ root
        (fun x => D₀ (coefficientConstantCenter U center + x))
        (coefficientEvaluationTorus U root (sample base z))
      ‖(∑' z, ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
        (φ ((fun i => (base i : ℝ)) + physicalAffineSite root z) *
          (allocatedCenteredJointDensity B U basis hb o hR hσ S p hm center base z : ℂ))) -
        (∑' z, ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
          (φ ((fun i => (base i : ℝ)) + physicalAffineSite root z) * (fiber z : ℂ)))‖ ≤
        3 * positiveProjectionAccuracy P

theorem exists_allocated_fixedScale_centered_oneSite_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ AllocatedFixedScaleCenteredOneSiteStatement m A := by
  obtain ⟨A₀, _, hcompare⟩ := exists_affine_oneSite_density_comparison m
  obtain ⟨b, _, hbnd⟩ := exists_positiveComparisonDataBudget_bound m 0
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C b) ^ b + 8 * Polynomial.X + 128 + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ hW hWP hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank T hT widths sample D₀
  let pa := fun (base : X → ℤ) j => translate (fun d => (base d : ℝ)) (p j)
  let hma := fun (base : X → ℤ) j => coefficients_translate_mem (U j) (fun d => (base d : ℝ)) (p j) (hm j)
  have h2P : 0 ≤ 2 * P := mul_nonneg (by norm_num) hP
  have hP2P : P ≤ 2 * P := by linarith
  have hτξ : 0 < ξ * τ := mul_pos hξ hτ
  have hτξP : (ξ * τ)⁻¹ ≤ Real.exp (2 * P) := by
    rw [mul_inv_rev]
    calc
      τ⁻¹ * ξ⁻¹ ≤ Real.exp P * Real.exp P := by gcongr
      _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
  let Q := positiveComparisonDataBudget m 0 P + spatialSamplingBudget (2 * P)
  have hdata := positiveComparisonDataBudget_bounds m 0 hP
  have hdataQ : positiveComparisonDataBudget m 0 P ≤ Q :=
    le_add_of_nonneg_right (h2P.trans (le_spatialSamplingBudget h2P))
  have hspatialQ : spatialSamplingBudget (2 * P) ≤ Q := le_add_of_nonneg_left hdata.1
  have hPQ : P ≤ Q := hdata.2.1.trans hdataQ
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hExp := Real.exp_le_exp.mpr hPQ
  have hcut : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    have hbase : Q + (A₀ : ℝ) ≤ (P + b) ^ b + 8 * P + 128 + A₀ := by
      have h := hbnd P hP
      dsimp [Q, spatialSamplingBudget]
      linarith
    calc
      _ ≤ ((P + b) ^ b + 8 * P + 128 + A₀) ^ A₀ :=
        pow_le_pow_left₀ (add_nonneg hQ (Nat.cast_nonneg A₀)) hbase A₀
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hbudget P hP
  obtain ⟨_, F, inst, frequency, coeff, hfreq, hcoeff, happ⟩ :=
    exists_allocated_positive_fourier_data B U basis hb o S C V hC hV 0
      hR hσ hσ1 Cinv hCinv hchart hsmall hP hmSize hK hRP hσP hcount hI hn hJ hAP hLP hCP hVP
  let _ := inst
  have hN (d) : 0 < N d := by exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hwidths := narrowTrimmedSpatialWidths_pos (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτ hξ N hN
  have hwidthLower (z : Option (LayerSamplerVariables G I n B) × X) :
      spatialWidthFraction (2 * P) (ξ * τ) * (N z.2 : ℝ) ≤ widths z :=
    (spatialWidthFraction_le_allocated_width h2P hW
      (hWP.trans (Real.exp_le_exp.mpr hP2P)) hτξ.le N z).trans
        (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)
  have hη : 0 < positiveProjectionAccuracy P := Real.exp_pos _
  have hηQ : 1 / positiveProjectionAccuracy P ≤ Real.exp Q := by
    simp only [one_div, positiveProjectionAccuracy, Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.mpr (hdata.2.2.1.trans hdataQ)
  have hspec := allocatedCoefficientDensity_spec B U basis hb o hR hσ S
    hσ1 Cinv hCinv hchart hsmall μ ν
  have hcap := allocatedCoefficientDensity_bounds B U basis hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall
  have hbound (x) : ‖D₀ x‖ ≤
      (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hcap x).1]
    exact (hcap x).2
  have hlocal (base : X → ℤ) (root : LayerSamplerVariables G I n B → ℤ)
      (hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
      (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
      (φ : (X → ℝ) → ℂ) (hφ : ∀ u, ‖φ u‖ ≤ 1) :
      ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z,
        ‖(∑' z, ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
          (φ ((fun i => (base i : ℝ)) + physicalAffineSite root z) *
            (allocatedCenteredJointDensity B U basis hb o hR hσ S p hm center base z : ℂ))) -
          (∑' z, ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
            (φ ((fun i => (base i : ℝ)) + physicalAffineSite root z) *
              ((coefficientFiberAverage U μ root
                (fun x => D₀ (coefficientConstantCenter U center + x))
                (coefficientEvaluationTorus U root (sample base z)) : ℝ) : ℂ)))‖ ≤
          3 * positiveProjectionAccuracy P := by
    have hpa (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (pa base j) :=
      degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
    have hranka (j) : HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (pa base j) :=
      (hasLayerSamplingRank_translate_iff _ _ _ _ _ _ (hp j)).mpr (hrank j)
    let ψ : (X → ℝ) → ℂ := fun v => φ ((fun i => (base i : ℝ)) + v)
    have hψ (v) : ‖ψ v‖ ≤ 1 := hφ _
    obtain ⟨hZ, he⟩ := hcompare hQ (hX.trans hPQ) (hdim.trans hPQ) U μ
      root (fun i => Fin.elim0 i) (Real.exp_nonneg Q) (Real.exp_nonneg Q) le_rfl le_rfl
      (fun s k => by
        have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
        simpa only [affineSite, hs, Finset.sum_empty, add_zero] using (hroot k).trans hExp)
      frequency (fun t j d hd i => (hfreq t j d hd i).trans (Real.exp_le_exp.mpr hdataQ))
      (fun a => coeff a * coefficientTorusCharacter U (frequency a) (coefficientConstantCenter U center))
      (Real.exp_nonneg Q) le_rfl
      (by rw [coefficientFourier_translate_norm]; exact hcoeff.trans (Real.exp_le_exp.mpr hdataQ))
      (pa base) hpa (hma base) stride hs (Real.exp_nonneg Q) le_rfl
      (spatialWidthFraction_pos (2 * P) hτξ) hη
      ((spatialWidthFraction_inv_le h2P hτξ hτξP).trans (Real.exp_le_exp.mpr hspatialQ)) hηQ
      (fun d => (hsP d).trans hExp) (fun d => (N d : ℝ))
      (fun d => (Real.exp_le_exp.mpr hcut).trans (hsize d)) hranka
      ((Real.exp_le_exp.mpr hcut).trans hRank)
      0 (by simp) (fun _ => ψ) (fun _ v => hψ v) T hT widths hwidths hwidthLower
      (fun x => D₀ (coefficientConstantCenter U center + x))
      (bounded_coefficient_translate_fiber_integrable U μ D₀ hspec.1 hbound _ root)
      hη.le (fun x => by
        rw [norm_sub_rev]
        exact coefficientFourier_translate_approx U D₀ frequency coeff
          happ (coefficientConstantCenter U center) x)
    refine ⟨hZ, ?_⟩
    have hsample (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
        affineSampleCoefficientTorus U (pa base) (hma base) (fun k i => (z (k,i) : ℝ)) =
          sample base z := affineSampleCoefficientTorus_joint_frame U p hm base z
    simp only [layeredSiteWeight_physical, hsample] at he
    exact he.trans_eq (by ring)
  obtain ⟨hZ, _⟩ := hlocal 0 0 (by intro k; simpa using Real.exp_nonneg P) 0
    (fun _ => 0) (fun _ => by simp)
  refine ⟨hwidths, hZ, ?_⟩
  intro base root hroot center φ hφ
  exact (hlocal base root hroot center φ hφ).choose_spec

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def AllocatedFixedScaleJointMarginalStatement (m A : ℕ) : Prop :=
    ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P) (_hτhalf : τ ≤ 1 / 2)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm
    ∃ (_hN : ∀ i, 0 < N i) (hwidths : ∀ z, 0 < widths z)
      (hmargin : ∀ i, 2 * spatialTrimMargin τ N i < N i)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z)
      (hD : ∀ center, 0 < selectedJointDensityMass bases stride T widths (density center)),
      (∀ center,
        let Z := selectedJointDensityMass bases stride T widths (density center)
        |Z - 1| ≤ Real.exp (-P) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ Z⁻¹ ≤ 2) ∧
      ∀ (root : LayerSamplerVariables G I n B → ℤ),
        (∀ k, |(root k : ℝ)| ≤ Real.exp P) →
        (∑ k, |(root k : ℝ)|) ≤ W →
      ∀ φ : (X → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
        let f := fun center =>
          (selectedJointFiniteLaw bases (trimmedIntegerBox_nonempty N _ hmargin)
            stride T widths hwidths hmass (density center)
            (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center)
            (hD center)).complexMean
              (fun z => φ ((fun i => (z.1.val i : ℝ)) + physicalAffineSite root z.2.val))
        Integrable f μ ∧
          ‖(∫ center, f center ∂μ) - (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ)))‖ ≤
            12 * positiveProjectionAccuracy P + 2 * (Fintype.card X : ℝ) * τ

theorem exists_allocated_fixedScale_joint_marginal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ AllocatedFixedScaleJointMarginalStatement m A := by
  obtain ⟨A₁, _, hone⟩ := exists_allocated_fixedScale_centered_oneSite_comparison m
  obtain ⟨A₂, _, hnorm⟩ := exists_allocated_fixed_scale_centered_normalization m
  let A := max (max A₁ A₂) 256
  have hA : 256 ≤ A := le_max_right _ _
  have hA₁A : A₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂A : A₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨A, by omega, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density
  have hthreshold (a : ℕ) (ha : a ≤ A) :
      Real.exp ((P + a) ^ a) ≤ Real.exp ((P + A) ^ A) := by
    have hAr : (256 : ℝ) ≤ A := by exact_mod_cast hA
    have har : (a : ℝ) ≤ A := by exact_mod_cast ha
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [har] : P + (a : ℝ) ≤ P + A) a).trans
      (pow_le_pow_right₀ (by linarith only [hP, hAr] : (1 : ℝ) ≤ P + A) ha)
  obtain ⟨hwidths, hmass, hone⟩ := hone B U basis S hb o μ ν
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
    hW hWP hτ hτP hξ hξ1 hξP N
    (fun x => (hthreshold A₁ hA₁A).trans (hsize x)) hrank
    ((hthreshold A₁ hA₁A).trans hRank) T hT
  obtain ⟨_, _, hnorm⟩ := hnorm B U basis S hb o μ ν
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
    hW hWP hτ hτP hξ hξ1 hξP N
    (fun x => (hthreshold A₂ hA₂A).trans (hsize x)) hrank
    ((hthreshold A₂ hA₂A).trans hRank) T hT
  have hN (x) : 0 < N x := by exact_mod_cast (Real.exp_pos _).trans_le (hsize x)
  have hmarginSize (x) : 4 ≤ τ * (N x : ℝ) :=
    spatialTrimMargin_size_of_exp_size hP hτ hτP
      ((spatial_threshold_large hP hA).trans (hsize x))
  have hproper := spatialTrimMargin_proper hτhalf N hN hmarginSize
  have hbases : bases.Nonempty := trimmedIntegerBox_nonempty N _ hproper
  have hD (center) : 0 < selectedJointDensityMass bases stride T widths (density center) :=
    ((hnorm center).2 bases hbases).2.2.1
  have hlocal (center) (a) : 0 < selectedResidueDensityMass stride T widths (density center a) :=
    (positiveProjectionAccuracy_normalizer hP ((hnorm center).1 a)).2.2.1
  refine ⟨hN, hwidths, hproper, hmass, hD, ?_, ?_⟩
  · intro center
    have h := (hnorm center).2 bases hbases
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · intro root hroot hrootSum φ hφ
    have hfit := narrowTrimmedSpatial_site_width hW hτ hξ1 root hrootSum N hN
    have hmeas (a) (z) : Measurable (fun center => density center a z) :=
      allocatedCenteredJointDensity_measurable_center B U basis hb o hR hσ S p hm a z
    have hnonneg (center) (a) (z) : 0 ≤ density center a z :=
      allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center a z
    have hmix (a : X → ℤ) (ψ : (X → ℝ) → ℂ) (hψ : ∀ v, ‖ψ v‖ ≤ 1) :
        ‖(∫ center, ∑' z, ((selectedResidueDensityPMF stride T widths hwidths hmass (density center a)
            (hnonneg center a) (hlocal center a) z).toReal : ℂ) * ψ (physicalAffineSite root z) ∂μ) -
          ∑' z, ((selectedResidueSmoothPMF stride T widths hwidths hmass z).toReal : ℂ) *
            ψ (physicalAffineSite root z)‖ ≤ 6 * positiveProjectionAccuracy P := by
      exact allocatedFixedScale_center_mixture_compare B U basis hb o hR hσ S μ ν hσ1
        C V hC hV Cinv hCinv hchart hsmall p hm stride T widths hwidths hmass a root
        (fun center => hlocal center a) (fun center => (hnorm center).1 a)
        (fun center φ hφ => hone a root hroot center φ hφ) ψ hψ
    have h := fixedScaleJointMarginalTransfer μ root N (spatialTrimMargin τ N) hproper
      stride T widths hwidths hmass hfit density hmeas hnonneg hD hlocal
      (fun center a => (hnorm center).1 a) hmix φ hφ
    refine ⟨h.1, h.2.trans ?_⟩
    have hboundary := spatialTrimMargin_error_bound N hN hmarginSize
    nlinarith only [hboundary]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedNarrowPathMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_narrow_path_marginal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hτhalf : τ ≤ 1 / 2) (_hτdim : (Fintype.card X : ℝ) * τ ≤ 1 / 2)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let density := allocatedJointBaseDensity B U basis hb o hR hσ S X p hm
    let Z := selectedJointDensityMass bases stride T widths density
    ∃ (hN : ∀ x, 0 < N x) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∃ hnormalizer : |Z - 1| ≤ Real.exp (-P) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2,
    ∃ hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x,
    ∀ {Sites : Type*} [Fintype Sites] [Nonempty Sites]
      (root : Sites → LayerSamplerVariables G I n B → ℤ)
      (_hroot : ∀ t k, |(root t k : ℝ)| ≤ Real.exp P)
      (hrootSum : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W),
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        ((allocatedOriginalPathLaw B U basis hb o hR hσ S X p hm N hN _hW _hτ _hξ
          stride T hmass bases hbases hnormalizer.2.2.1).siteLaw
          (narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) _hW _hτ _hξ1 N hN hmargin root hrootSum))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) ≤
          6 * positiveProjectionAccuracy P := by
  obtain ⟨A₁, hA₁, hone⟩ := exists_allocated_narrow_oneSite_domination m
  obtain ⟨A₂, hA₂, hnorm⟩ := exists_allocated_narrow_normalization m
  let A := max (max A₁ A₂) 256
  have hA : 256 ≤ A := le_max_right _ _
  have hA₁A : A₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂A : A₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨A, by omega, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density Z
  have hthreshold (a : ℕ) (ha : a ≤ A) :
      Real.exp ((P + a) ^ a) ≤ Real.exp ((P + A) ^ A) := by
    have hAr : (256 : ℝ) ≤ A := by exact_mod_cast hA
    have har : (a : ℝ) ≤ A := by exact_mod_cast ha
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (by positivity) (by linarith : P + (a : ℝ) ≤ P + A) a).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P + A) ha)
  obtain ⟨hwidths, hmass, hone⟩ := hone B U basis S hb o μ ν
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
    hW hWP hτ hτP hξ hξ1 hξP N
    (fun x => (hthreshold A₁ hA₁A).trans (hsize x)) hrank
    ((hthreshold A₁ hA₁A).trans hRank) T hT
  obtain ⟨_, _, _, hnorm⟩ := hnorm B U basis S hb o μ ν
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
    hW hWP hτ hτP hξ hξ1 hξP N
    (fun x => (hthreshold A₂ hA₂A).trans (hsize x)) hrank
    ((hthreshold A₂ hA₂A).trans hRank) T hT
  have hN (x) : 0 < N x := by exact_mod_cast (Real.exp_pos _).trans_le (hsize x)
  have hmarginSize (x) : 4 ≤ τ * (N x : ℝ) :=
    spatialTrimMargin_size_of_exp_size hP hτ hτP
      ((spatial_threshold_large hP hA).trans (hsize x))
  have hproper := spatialTrimMargin_proper hτhalf N hN hmarginSize
  have hbases : bases.Nonempty := trimmedIntegerBox_nonempty N _ hproper
  have hbox : (integerBox N).Nonempty := by
    let : ∀ x, NeZero (N x) := fun x => ⟨(hN x).ne'⟩
    exact integerBox_nonempty N
  have hnormalizer : |Z - 1| ≤ Real.exp (-P) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2 := hnorm bases hbases
  have hmargin (x) := (hproper x).le
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Sites _ _ root hroot hrootSum
  let : Nonempty (integerBox N) := hbox.to_subtype
  let e : integerBox N → X → ℝ := fun x i => (x.val i : ℝ)
  have he : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hc : (x.val i : ℝ) = (y.val i : ℝ) := congrFun hxy i
    exact_mod_cast hc
  have hloss : (∑ x, 2 * (spatialTrimMargin τ N x : ℝ) / N x) ≤ 1 / 2 := by
    have h := spatialTrimMargin_error_bound N hN hmarginSize
    linarith
  have hcard : (Fintype.card (integerBox N) : ℝ) / bases.card ≤ 2 := by
    simpa only [Fintype.card_coe] using trimmedIntegerBox_card_ratio_le_two N _ hproper hloss
  have hcap : 0 ≤ ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j) :=
    Finset.prod_nonneg (fun j _ => earlyConstantDensityCap_nonneg _ _ (hR j) (V j).coe_nonneg)
  have h := selectedJointFiniteLaw_site_excess bases hbases stride T widths hwidths hmass density
    (allocatedJointBaseDensity_nonneg B U basis hb o hR hσ S X p hm)
    hnormalizer.2.2.1 hnormalizer.2.1.1 e he root
    (narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτ hξ1 N hN hmargin root hrootSum)
    (fun z t => narrowPhysicalSiteMap_cast (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτ hξ1 N hN hmargin root hrootSum z t)
    hcard hcap (fun a t φ hφ => hone a (root t) (hroot t) φ hφ)
  exact h.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCenteredNarrowPrescribedMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_narrow_prescribed_marginal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    ∀ {Sites : Type*} [Fintype Sites] [Nonempty Sites]
      (root : Sites → LayerSamplerVariables G I n B → ℤ)
      (_hroot : ∀ t k, |(root t k : ℝ)| ≤ Real.exp P)
      (hrootSum : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W),
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        ((allocatedOriginalPathLaw B U basis hb o hR hσ S X p hm N hN _hW _hτ _hξ
          stride T hmass bases hbases hnormalizer.2.2.1).siteLaw
          (narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) _hW _hτ _hξ1 N hN hmargin root hrootSum))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) ≤
          6 * positiveProjectionAccuracy E := by
  obtain ⟨A, hA, hmarginal⟩ := exists_allocated_narrow_path_marginal m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density Z
  have hPP : P ≤ max P E := le_max_left _ _
  have hEP : E ≤ max P E := le_max_right _ _
  have hexp := Real.exp_le_exp.mpr hPP
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hsite⟩ :=
    hmarginal B U basis S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall
      (hP.trans hPP) (hmSize.trans hPP) (hK.trans hPP) (hX.trans hPP) (hdim.trans hPP)
      (fun j => (hRP j).trans hexp) (fun j => (hσP j).trans hexp)
      (fun j => (hcount j).trans hPP) (fun j => (hI j).trans hPP)
      (fun j => (hn j).trans hPP) (fun j => (hJ j).trans hPP)
      (hAP.trans hexp) (hLP.trans hexp) (fun j => (hCP j).trans hexp)
      (fun j => (hVP j).trans hexp) p hp hm stride hs (fun j => (hsP j).trans hexp)
      hW (hWP.trans hexp) hτ (hτP.trans hexp) hτhalf hτdim hξ hξ1 (hξP.trans hexp)
      N hsize hrank hRank T hT
  have hnormalizer' : |Z - 1| ≤ Real.exp (-E) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2 :=
    ⟨hnormalizer.1.trans (Real.exp_le_exp.mpr (neg_le_neg hEP)), hnormalizer.2⟩
  refine ⟨hN, hbases, hbox, hmass, hnormalizer', hmargin, ?_⟩
  intro Sites _ _ root hroot hrootSum
  have h := hsite root (fun t k => (hroot t k).trans hexp) hrootSum
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 6)
  unfold positiveProjectionAccuracy
  exact Real.exp_le_exp.mpr (by linarith)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem centeredFiniteMarginal_siteLaw_excessMass_le_of_uniform
    {C Ω T X : Type*} [MeasurableSpace C] [Fintype Ω]
    [Fintype T] [Nonempty T] [Fintype X]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun c => (law c).weight z))
    (physical : Ω → T → X)
    (reference : FiniteProbabilityWeights X) (cap ε : ℝ)
    (h : ∀ c, reference.excessMass ((law c).siteLaw physical) cap ≤ ε) :
    reference.excessMass ((centeredFiniteMarginal μ law hweight).siteLaw physical) cap ≤ ε := by
  rw [centeredFiniteMarginal_siteLaw]
  exact centeredFiniteMarginal_excessMass_le_of_uniform μ _ _ reference cap ε h

namespace VectorPolynomial

open Module Submodule

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem allocatedCenteredJointFiniteLaw_weight_measurable
    (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
    (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z)
    (hDcenter : ∀ center, 0 < selectedJointDensityMass bases stride cells W
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center))
    (z : bases × rectangularWeightIndices 0 W 1) :
    Measurable (fun center =>
      (selectedJointFiniteLaw bases hbases stride cells W hW hmass
        (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center)
        (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem center)
        (hDcenter center)).weight z) :=
  selectedJointFiniteLaw_weight_measurable bases hbases stride cells W hW hmass
    (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem)
    (allocatedCenteredJointDensity_measurable_center B U b hb o hR hσ S poly hmem)
    (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem) hDcenter z

end VectorPolynomial

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_narrow_normalized_approximation (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    ∀ {Sites : Type*} [Fintype Sites] [Nonempty Sites]
      (root : Sites → LayerSamplerVariables G I n B → ℤ)
      (_hroot : ∀ t k, |(root t k : ℝ)| ≤ Real.exp P)
      (hrootSum : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W),
      let pathLaw := allocatedOriginalPathLaw B U basis hb o hR hσ S X p hm N hN _hW _hτ _hξ
        stride T hmass bases hbases hnormalizer.2.2.1
      let physical := narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
        _hW _hτ _hξ1 N hN hmargin root hrootSum
      let Ctail := 4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)
      ∀ {Tests : (bases × rectangularWeightIndices 0 widths 1) → Type*}
        [∀ z, Nonempty (Tests z)]
        (slices : ∀ z, Tests z → Finset Sites) (tests : ∀ z, Tests z → Sites → ℂ)
        (w : X → ℕ) (degree : ℕ) {u pModel budget K : ℝ}
        (_hu : 0 ≤ u) (_hpModel : 0 ≤ pModel) (_hbudget : 0 ≤ budget)
        (_hKmodel : 0 ≤ K) (_hKp : K ≤ Real.exp pModel) (_hCtail : Ctail ≤ Real.exp pModel)
        (_hsizeModel : ∀ z j, (Fintype.card Sites : ℝ) / (slices z j).card ≤ K)
        (_htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
        {periodCap coverCap : ℝ} {lip : ℝ≥0},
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
  obtain ⟨A, hA, hmarginal⟩ := exists_allocated_narrow_prescribed_marginal m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density Z
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hsite⟩ :=
    hmarginal B U basis S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall
      hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
      hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize hrank hRank T hT
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Sites _ _ root hroot hrootSum pathLaw physical Ctail Tests _ slices tests
    w degree u pModel budget K hu hpModel hbudget hKmodel hKp hCtail hsizeModel htests
    periodCap coverCap lip htail hdetect input hinput
  let : ∀ i, NeZero (N i) := fun i => ⟨(hN i).ne'⟩
  have hCtail0 : 0 ≤ Ctail := by
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    exact Finset.prod_nonneg (fun j _ =>
      earlyConstantDensityCap_nonneg _ _ (hR j) (V j).coe_nonneg)
  exact exists_normalizedTwist_native_approximation_with_budget N p pathLaw physical
    (fun z t => jointIntegerPhysicalSite (root t) (z.1.val, z.2.val)) (fun _ _ => rfl)
    slices tests w degree hu hpModel hbudget hKmodel hCtail0 hKp hCtail hsizeModel htests
    hdetect htail (hsite root hroot hrootSum) input hinput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def AllocatedCenteredNarrowPrescribedMarginalStatement (m A : ℕ) : Prop :=
    ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm
    let Z := fun center => selectedJointDensityMass bases stride T widths (density center)
    ∃ (hN : ∀ x, 0 < N x) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z)
      (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x),
    ∃ hnormalizer : ∀ center, |Z center - 1| ≤ Real.exp (-E) ∧
      Z center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z center ∧ (Z center)⁻¹ ≤ 2,
    let law := fun center => selectedJointFiniteLaw bases hbases stride T widths
      (narrowTrimmedSpatialWidths_pos _hW _hτ _hξ N hN) hmass (density center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center)
      (hnormalizer center).2.2.1
    ∃ hweight : ∀ z, Measurable (fun center => (law center).weight z),
    ∀ {Sites : Type*} [Fintype Sites] [Nonempty Sites]
      (root : Sites → LayerSamplerVariables G I n B → ℤ)
      (_hroot : ∀ t k, |(root t k : ℝ)| ≤ Real.exp P)
      (hrootSum : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W),
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        ((centeredFiniteMarginal μ law hweight).siteLaw
          (narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
            _hW _hτ _hξ1 N hN hmargin root hrootSum))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) ≤
          6 * positiveProjectionAccuracy E

def AllocatedCenteredNarrowPrescribedMarginalPointwiseStatement (m A : ℕ) : Prop :=
    ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm
    let Z := fun center => selectedJointDensityMass bases stride T widths (density center)
    ∃ (hN : ∀ x, 0 < N x) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z)
      (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x),
    ∃ hnormalizer : ∀ center, |Z center - 1| ≤ Real.exp (-E) ∧
      Z center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z center ∧ (Z center)⁻¹ ≤ 2,
    let law := fun center => selectedJointFiniteLaw bases hbases stride T widths
      (narrowTrimmedSpatialWidths_pos _hW _hτ _hξ N hN) hmass (density center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center)
      (hnormalizer center).2.2.1
    ∀ {Sites : Type*} [Fintype Sites] [Nonempty Sites]
      (root : Sites → LayerSamplerVariables G I n B → ℤ)
      (_hroot : ∀ t k, |(root t k : ℝ)| ≤ Real.exp P)
      (hrootSum : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W),
      ∀ center,
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        ((law center).siteLaw
          (narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
            _hW _hτ _hξ1 N hN hmargin root hrootSum))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) ≤
          6 * positiveProjectionAccuracy E

def AllocatedCenteredNarrowPrescribedMarginalOneCenterStatement (m A : ℕ) : Prop :=
    ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hτhalf : τ ≤ 1 / 2) (_hτdim : (Fintype.card X : ℝ) * τ ≤ 1 / 2)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((max P E + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((max P E + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm center
    let Z := selectedJointDensityMass bases stride T widths density
    ∃ (hN : ∀ x, 0 < N x) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z)
      (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x),
    ∃ hnormalizer : |Z - 1| ≤ Real.exp (-E) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ (Z)⁻¹ ≤ 2,
    let law := selectedJointFiniteLaw bases hbases stride T widths
      (narrowTrimmedSpatialWidths_pos _hW _hτ _hξ N hN) hmass density
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center)
      hnormalizer.2.2.1
    ∀ {Sites : Type*} [Fintype Sites] [Nonempty Sites]
      (root : Sites → LayerSamplerVariables G I n B → ℤ)
      (_hroot : ∀ t k, |(root t k : ℝ)| ≤ Real.exp P)
      (hrootSum : ∀ t, (∑ k, |(root t k : ℝ)|) ≤ W),
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        (law.siteLaw
          (narrowPhysicalSiteMap (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
            _hW _hτ _hξ1 N hN hmargin root hrootSum))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) ≤
          6 * positiveProjectionAccuracy E

theorem exists_allocated_centered_narrow_prescribed_marginal_oneCenter (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ AllocatedCenteredNarrowPrescribedMarginalOneCenterStatement m A := by
  obtain ⟨A, hA, hmarginal⟩ := exists_allocated_narrow_prescribed_marginal m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT
    center widths bases density Z
  obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
  obtain ⟨hN, hbases, hbox, hmass, hnorm, hmargin, hsite⟩ :=
    hmarginal B U basis S hb o μ ν hR hσ hσ1 C V hC hV
      Cinv hCinv hchart hsmall hP hmSize hK hX hdim hRP hσP hcount hI hn hJ
      hAP hLP hCP hVP (fun j => subtractConstant (c j).val (p j))
      (fun j => (hp j).subtractConstant (c j).val)
      (fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j))
      stride hs hsP hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize
      (fun j => (hasLayerSamplingRank_subtractConstant_iff (Nat.succ_pos j.val)
        (fun d => (N d : ℝ)) rank (U j) (c j).val (p j)).mpr (hrank j)) hRank T hT
  have heq := allocatedJointBaseDensity_subtractConstant_centered B U basis hb o hR hσ
    S p hm center c hc
  have hnormalizer : |Z - 1| ≤ Real.exp (-E) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2 := by
    simpa only [heq] using hnorm
  refine ⟨hN, hbases, hbox, hmass, hmargin, hnormalizer, ?_⟩
  intro law Sites _ _ root hroot hrootSum
  have h := hsite root hroot hrootSum
  have hlaw := allocatedOriginalPathLaw_subtractConstant_eq_centered B U basis hb o hR hσ S
    p hm N hN hW hτ hξ stride T hmass bases hbases center c hc hnorm.2.2.1
    hnormalizer.2.2.1
  rw [hlaw] at h
  exact h

theorem exists_allocated_centered_narrow_prescribed_marginal_pointwise (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ AllocatedCenteredNarrowPrescribedMarginalPointwiseStatement m A := by
  obtain ⟨A, hA, hmarginal⟩ := exists_allocated_centered_narrow_prescribed_marginal_oneCenter m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density Z
  have hcenter := hmarginal B U basis S hb o μ ν hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall hP hmSize hK hX hdim hRP hσP hcount hI hn hJ
    hAP hLP hCP hVP p hp hm stride hs hsP hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP
    N hsize hrank hRank T hT
  obtain ⟨hN, hbases, hbox, hmass, hmargin, _, _⟩ := hcenter 0
  have hnormalizer (center) : |Z center - 1| ≤ Real.exp (-E) ∧
      Z center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z center ∧ (Z center)⁻¹ ≤ 2 := by
    obtain ⟨_, _, _, _, _, hn, _⟩ := hcenter center
    exact hn
  refine ⟨hN, hbases, hbox, hmass, hmargin, hnormalizer, ?_⟩
  intro law Sites _ _ root hroot hrootSum center
  obtain ⟨_, _, _, _, _, _, hsite⟩ := hcenter center
  exact hsite root hroot hrootSum

theorem exists_allocated_centered_narrow_prescribed_marginal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ AllocatedCenteredNarrowPrescribedMarginalStatement m A := by
  obtain ⟨A, hA, hmarginal⟩ := exists_allocated_centered_narrow_prescribed_marginal_pointwise m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density Z
  obtain ⟨hN, hbases, hbox, hmass, hmargin, hnormalizer, hsite⟩ :=
    hmarginal B U basis S hb o μ ν hR hσ hσ1 C V hC hV
      Cinv hCinv hchart hsmall hP hmSize hK hX hdim hRP hσP hcount hI hn hJ
      hAP hLP hCP hVP p hp hm stride hs hsP hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP
      N hsize hrank hRank T hT
  refine ⟨hN, hbases, hbox, hmass, hmargin, hnormalizer, ?_⟩
  intro law
  have hweight : ∀ z, Measurable (fun center => (law center).weight z) :=
    allocatedCenteredJointFiniteLaw_weight_measurable B U basis hb o hR hσ S p hm
      bases hbases stride T widths (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN)
      hmass (fun center => (hnormalizer center).2.2.1)
  refine ⟨hweight, ?_⟩
  intro Sites _ _ root hroot hrootSum
  exact centeredFiniteMarginal_siteLaw_excessMass_le_of_uniform μ law hweight _ _ _ _
    (hsite root hroot hrootSum)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalCandidateSamplerFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedExternalCandidateSides : LayerSamplerVariables G I n B → ℕ :=
  Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

noncomputable def allocatedExternalCandidateRootBudget : ℝ :=
  Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ)

theorem allocatedExternalCandidateRootBudget_eq :
    allocatedExternalCandidateRootBudget B U b S =
      allocatedPhysicalRootBudget B U b S (fun _ => 0) := by
  simp only [allocatedExternalCandidateRootBudget, allocatedPhysicalRootBudget,
    Int.cast_zero, abs_zero, Finset.sum_const_zero, zero_add]

theorem allocatedExternalCandidateRootBudget_nonneg :
    0 ≤ allocatedExternalCandidateRootBudget B U b S :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

noncomputable def allocatedExternalCandidateWidths (N : X → ℕ) (τ ξ : ℝ) :
    Option (LayerSamplerVariables G I n B) × X → ℝ :=
  narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedExternalCandidateRootBudget B U b S) τ ξ N

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)

structure AllocatedExternalCandidateSampler : Prop where
  size_pos : ∀ x, 0 < N x
  trim_pos : 0 < τ
  narrow_pos : 0 < ξ
  stride_pos : ∀ x, 0 < stride x
  bases_nonempty : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty
  smooth_mass_pos : 0 < ∑' z, selectedResidueSmoothWeight stride cells
    (allocatedExternalCandidateWidths B U b S N τ ξ) z
  center_mass_pos : 0 < selectedJointDensityMass (trimmedIntegerBox N (spatialTrimMargin τ N))
    stride cells (allocatedExternalCandidateWidths B U b S N τ ξ)
    (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)

namespace AllocatedExternalCandidateSampler

variable {B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

noncomputable abbrev sides (_A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
    N poly hm τ ξ stride cells center) : LayerSamplerVariables G I n B → ℕ :=
  allocatedExternalCandidateSides B U b S

noncomputable abbrev widths (_A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
    N poly hm τ ξ stride cells center) : Option (LayerSamplerVariables G I n B) × X → ℝ :=
  allocatedExternalCandidateWidths B U b S N τ ξ

noncomputable abbrev bases (_A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
    N poly hm τ ξ stride cells center) : Finset (X → ℤ) :=
  trimmedIntegerBox N (spatialTrimMargin τ N)

abbrev Path (_A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
    N poly hm τ ξ stride cells center) : Type _ :=
  trimmedIntegerBox N (spatialTrimMargin τ N) ×
    rectangularWeightIndices 0 (allocatedExternalCandidateWidths B U b S N τ ξ) 1

abbrev Site (_A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
    N poly hm τ ξ stride cells center) : Type _ :=
  integerBox (allocatedExternalCandidateSides B U b S)

include A in
theorem widths_pos (i) : 0 < allocatedExternalCandidateWidths B U b S N τ ξ i :=
  narrowTrimmedSpatialWidths_pos (allocatedExternalCandidateRootBudget_nonneg B U b S)
    A.trim_pos A.narrow_pos N A.size_pos i

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

noncomputable def law : FiniteProbabilityWeights A.Path :=
  selectedJointFiniteLaw (trimmedIntegerBox N (spatialTrimMargin τ N)) A.bases_nonempty
    stride cells (allocatedExternalCandidateWidths B U b S N τ ξ) A.widths_pos A.smooth_mass_pos
    (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)
    (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm center) A.center_mass_pos

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
def physical (z : A.Path) (site : A.Site) : X → ℤ :=
  jointIntegerPhysicalSite site.val (z.1.val, z.2.val)

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
@[simp] theorem physical_eq (z : A.Path) (site : A.Site) :
    A.physical z site = jointIntegerPhysicalSite site.val (z.1.val, z.2.val) := rfl

theorem law_support (z : A.Path) (hz : 0 < A.law.weight z) :
    columnResiduePattern stride z.2.val ∈ cells ∧
    0 < allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center z.1.val z.2.val :=
  selectedJointFiniteLaw_support (trimmedIntegerBox N (spatialTrimMargin τ N)) A.bases_nonempty
    stride cells (allocatedExternalCandidateWidths B U b S N τ ξ) A.widths_pos A.smooth_mass_pos
    (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)
    (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm center) A.center_mass_pos z hz

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

abbrev AllocatedExternalCandidateSamplerFamily : Prop :=
  ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
    AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center

namespace AllocatedExternalCandidateSamplerFamily

variable {B U b S hb o hR hσ N poly hm τ ξ stride cells}
    (A : AllocatedExternalCandidateSamplerFamily B U b S hb o hR hσ N poly hm τ ξ stride cells)

abbrev Path := (A 0).Path

abbrev Site := (A 0).Site

def physical (z : A.Path) (site : A.Site) : X → ℤ :=
  (A 0).physical z site

theorem physical_eq_center
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (z : A.Path) (site : A.Site) :
    A.physical z site = (A center).physical z site := rfl

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

noncomputable def law (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    FiniteProbabilityWeights A.Path :=
  (A center).law

theorem law_eq_center
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    A.law center = (A center).law := rfl

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem weight_measurable (z : A.Path) :
    Measurable (fun center => (A.law center).weight z) :=
  allocatedCenteredJointFiniteLaw_weight_measurable B U b hb o hR hσ S poly hm
    (trimmedIntegerBox N (spatialTrimMargin τ N)) (A 0).bases_nonempty
    stride cells (allocatedExternalCandidateWidths B U b S N τ ξ)
    (A 0).widths_pos (A 0).smooth_mass_pos (fun center => (A center).center_mass_pos) z

noncomputable def averagedLaw
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [IsProbabilityMeasure μ] : FiniteProbabilityWeights A.Path :=
  centeredFiniteMarginal μ A.law A.weight_measurable

theorem averagedLaw_weight
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [IsProbabilityMeasure μ] (z : A.Path) :
    (A.averagedLaw μ).weight z = ∫ center, (A.law center).weight z ∂μ := rfl

theorem averagedLaw_mean
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [IsProbabilityMeasure μ] (f : A.Path → ℝ) :
    (A.averagedLaw μ).mean f = ∫ center, (A.law center).mean f ∂μ :=
  centeredFiniteMarginal_mean μ A.law A.weight_measurable f

end AllocatedExternalCandidateSamplerFamily

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedZeroLayerLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin 0 → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin 0 → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)

omit [Fintype X] in

@[simp] theorem allocatedCenteredJointDensity_zero_layers
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center a z = 1 := by
  simp only [allocatedCenteredJointDensity, allocatedCoefficientDensity,
    canonicalCoefficientDensity, Finset.univ_eq_empty, Finset.prod_empty]

variable (N : X → ℕ) (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

theorem allocatedCenteredJointDensityMass_zero_layers
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hwidth : ∀ z, 0 < allocatedExternalCandidateWidths B U b S N τ ξ z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (allocatedExternalCandidateWidths B U b S N τ ξ) z) :
    selectedJointDensityMass (trimmedIntegerBox N (spatialTrimMargin τ N)) stride cells
      (allocatedExternalCandidateWidths B U b S N τ ξ)
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center) = 1 := by
  rw [← selectedJointReference_densityMass _ hbase _ _ _ hwidth hZ]
  simp only [allocatedCenteredJointDensity_zero_layers, FiniteProbabilityWeights.mean_const]

theorem allocatedExternalCandidateSampler_zero_layers
    (hN : ∀ x, 0 < N x) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hstride : ∀ x, 0 < stride x)
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (allocatedExternalCandidateWidths B U b S N τ ξ) z) :
    AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center := by
  refine ⟨hN, hτ, hξ, hstride, hbase, hZ, ?_⟩
  rw [allocatedCenteredJointDensityMass_zero_layers B U b S hb o hR hσ poly hm
    center N τ ξ stride cells hbase
    (narrowTrimmedSpatialWidths_pos (allocatedExternalCandidateRootBudget_nonneg B U b S)
      hτ hξ N hN) hZ]
  norm_num

variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem AllocatedExternalCandidateSampler.law_zero_layers
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
      N poly hm τ ξ stride cells center) :
    A.law = selectedJointReference (trimmedIntegerBox N (spatialTrimMargin τ N))
      A.bases_nonempty stride cells (allocatedExternalCandidateWidths B U b S N τ ξ)
      A.widths_pos A.smooth_mass_pos := by
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro z
  rw [AllocatedExternalCandidateSampler.law, selectedJointFiniteLaw,
    FiniteProbabilityWeights.reweightPositive_weight]
  simp only [allocatedCenteredJointDensity_zero_layers, FiniteProbabilityWeights.mean_const,
    mul_one, div_one]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CanonicalEmptyLayerGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem selectedJointReference_collision {K I : Type*} [Fintype K] [Fintype I]
    (A : Finset (I → ℤ)) (hA : A.Nonempty) (r s : K → ℤ)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z) :
    (selectedJointReference A hA modulus T W hW hZ).mean
      (fun z => if jointIntegerPhysicalSite r (z.1.val,z.2.val) =
        jointIntegerPhysicalSite s (z.1.val,z.2.val) then 1 else 0) =
    (selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerPhysicalSite r z.val = integerPhysicalSite s z.val then 1 else 0) := by
  simp only [selectedJointReference, FiniteProbabilityWeights.mean_prod,
    jointIntegerPhysicalSite, add_right_inj]
  exact (FiniteProbabilityWeights.uniformFinset A hA).mean_const
    ((selectedResidueFiniteLaw modulus T W hW hZ).mean
      (fun z => if integerPhysicalSite r z.val = integerPhysicalSite s z.val then 1 else 0))

theorem selectedJointFiniteLaw_noninjectivity_le {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (A : Finset (I → ℤ)) (hA : A.Nonempty)
    (site : S → K → ℤ) (hsite : Function.Injective site) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i))
    (D : (I → ℤ) → (Option K × I → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
    (hD : 0 < selectedJointDensityMass A modulus T W D)
    (hlower : 1/2 ≤ selectedJointDensityMass A modulus T W D)
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ a z, D a z ≤ M) :
    (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).mean
      (fun z => noninjectivityIndicator (fun s => jointIntegerPhysicalSite (site s) (z.1.val,z.2.val))) ≤
        2*M*((Fintype.card S : ℝ)^2*(2*(modulus i : ℝ)/L)) := by
  rw [selectedJointFiniteLaw]
  apply FiniteProbabilityWeights.reweightPositive_noninjectivity_le
    (selectedJointReference A hA modulus T W hW hZ)
    (fun z s => jointIntegerPhysicalSite (site s) (z.1.val,z.2.val))
    (fun z => D z.1.val z.2.val) (fun z => hD0 z.1.val z.2.val)
    (by rw [selectedJointReference_densityMass]; exact hD) hM (fun z => hcap z.1.val z.2.val)
  · rwa [selectedJointReference_densityMass]
  · positivity
  · intro s t hst
    rw [selectedJointReference_collision]
    exact selectedResidue_distinct_collision_le (site s) (site t) (fun h => hst (hsite h)) i
      modulus hmodulus T hT W hW hZ hscale hL hwidth

theorem selectedJointFiniteLaw_collision_small {K X S : Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (A : Finset (X → ℤ)) (hA : A.Nonempty)
    (m : ℕ) (site : S → K → ℤ) (hsite : Function.Injective site) (i : X)
    {P δ : ℝ} (hP : 0 ≤ P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    (hK : (Fintype.card K : ℝ) ≤ P) (hbound : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P)
    (modulus : X → ℕ) (hmodulus : ∀ i, 0 < modulus i) (hmodP : (modulus i : ℝ) ≤ Real.exp P)
    (T : Finset (ColumnResiduePattern (Option K) X modulus)) (hT : T.Nonempty)
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {ρ N : ℝ} (hρ : 0 < ρ) (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P))
    (hN : Real.exp (selectedCollisionLog m P) ≤ N) (hwidth : ∀ k, ρ*N ≤ W (some k,i))
    (D : (X → ℤ) → (Option K × X → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
    (hD : 0 < selectedJointDensityMass A modulus T W D)
    (hlower : 1/2 ≤ selectedJointDensityMass A modulus T W D)
    (hcap : ∀ a z, D a z ≤ Real.exp (selectedDensityLog m P)) :
    (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).mean
      (fun z => noninjectivityIndicator (fun s => jointIntegerPhysicalSite (site s) (z.1.val,z.2.val))) ≤ δ := by
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hcollision := selectedJointFiniteLaw_noninjectivity_le A hA site hsite i
    modulus hmodulus T hT W hW hZ hscale (mul_pos hρ hN0) hwidth D hD0 hD hlower
    (Real.exp_pos _).le hcap
  exact hcollision.trans (collision_error_of_exp_size m (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hρ hδ (integerSites_card_le_exp site hsite hP hK hbound)
    hmodP hρP hδP hN)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem selectedJointReference_trimmed_complex_compare {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (R i : ℝ))
    (f : (I → ℤ) → ℂ) (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1) :
    ‖(selectedJointReference (trimmedIntegerBox N R) (trimmedIntegerBox_nonempty N R hR)
      modulus T W hW hZ).complexMean
        (fun z => f (jointIntegerPhysicalSite root (z.1.val, z.2.val))) -
      𝔼 x ∈ integerBox N, f x‖ ≤ 2 * ∑ i, 2 * (R i : ℝ) / N i := by
  rw [selectedJointReference, FiniteProbabilityWeights.complexMean_prod]
  have he (a : I → ℤ) := selectedResidueFiniteLaw_complexMean modulus T W hW hZ
    (fun z => f (a + integerPhysicalSite root z))
  simp only [jointIntegerPhysicalSite, he]
  rw [FiniteProbabilityWeights.uniformFinset_complexMean (trimmedIntegerBox N R)
    (trimmedIntegerBox_nonempty N R hR) (fun a =>
      ∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ) *
        f (a + integerPhysicalSite root z))]
  exact selectedResidue_trimmed_reference_compare root N R hR modulus T W hW hZ hwidth f hf

theorem selectedJointReference_trimmed_compare {K I : Type*}
    [Fintype K] [Fintype I] [DecidableEq I]
    (root : K → ℤ) (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (R i : ℝ))
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, |f x| ≤ 1) :
    |(selectedJointReference (trimmedIntegerBox N R) (trimmedIntegerBox_nonempty N R hR)
      modulus T W hW hZ).mean
        (fun z => f (jointIntegerPhysicalSite root (z.1.val, z.2.val))) -
      𝔼 x ∈ integerBox N, f x| ≤ 2 * ∑ i, 2 * (R i : ℝ) / N i := by
  have h := selectedJointReference_trimmed_complex_compare root N R hR modulus T W hW hZ
    hwidth (fun x => (f x : ℂ)) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf)
  have hr := (Complex.abs_re_le_norm _).trans h
  simpa only [Complex.sub_re, FiniteProbabilityWeights.complexMean_re,
    Complex.ofReal_re, Finset.expect, Complex.smul_re, Complex.re_sum] using hr

theorem selectedJointReference_noninjectivity_le {K I S : Type*}
    [Fintype K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (A : Finset (I → ℤ)) (hA : A.Nonempty)
    (site : S → K → ℤ) (hsite : Function.Injective site) (i : I)
    (modulus : I → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (T : Finset (ColumnResiduePattern (Option K) I modulus)) (hT : T.Nonempty)
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k, i)) :
    (selectedJointReference A hA modulus T W hW hZ).mean
      (fun z => noninjectivityIndicator
        (fun s => jointIntegerPhysicalSite (site s) (z.1.val, z.2.val))) ≤
      (Fintype.card S : ℝ)^2 * (2 * (modulus i : ℝ) / L) := by
  apply FiniteProbabilityWeights.noninjectivity_le _ _ (by positivity)
  intro s t hst
  rw [selectedJointReference_collision]
  exact selectedResidue_distinct_collision_le (site s) (site t) (fun h => hst (hsite h)) i
    modulus hmodulus T hT W hW hZ hscale hL hwidth

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open scoped BigOperators Classical

attribute [local irreducible] selectedJointReference selectedResidueFiniteLaw

theorem zero_slot_score_mean_lower_bound {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} (B : PolynomialPatch X s 0) (N : X → ℕ)
    (hN : (integerBox N).Nonempty) (f : (X → ℤ) → ℝ) {a σ : ℝ}
    (hσ : 0 < σ)
    (hscore : σ ≤ 𝔼 x ∈ integerBox N,
      (f x - a) * B.value (fun i => (x i : ℝ))) :
    a + σ ≤ 𝔼 x ∈ integerBox N, f x := by
  have hc := B.value_mem_Icc (fun _ => 0)
  simp only [PolynomialPatch.value_rank_zero] at hc hscore
  rw [← Finset.expect_mul, Finset.expect_sub_distrib, Finset.expect_const hN] at hscore
  have hpos : 0 ≤ (𝔼 x ∈ integerBox N, f x) - a := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hc.1
    linarith
  have hle := mul_le_mul_of_nonneg_left hc.2 hpos
  linarith

private theorem productive_finite_samples {Ω S Y : Type*}
    [Fintype Ω] [Fintype S] [Nonempty S]
    (law : FiniteProbabilityWeights Ω) (image : Ω → S → Y)
    (f : Y → ℝ) {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (hf : ∀ y, f y ≤ 1)
    (hmarginal : ∀ r, a + 7 * σ / 8 ≤ law.mean (fun z => f (image z r)))
    (hcollision : law.mean (fun z => noninjectivityIndicator (image z)) ≤ σ / 16) :
    ∃ productive : Finset Ω, σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (image z)) ∧
      ∀ z ∈ productive, a + σ / 2 ≤ 𝔼 r : S, f (image z r) := by
  let score := fun z => 𝔼 r : S, (f (image z r) - a)
  let bad := Finset.univ.filter (fun z => ¬Function.Injective (image z))
  have hscore (z) : score z ≤ 1 := by
    dsimp only [score]
    apply Finset.expect_le Finset.univ_nonempty
    intro r _
    linarith [hf (image z r)]
  have hbad : law.mass bad ≤ σ / 16 := by
    have he : law.mass bad = law.mean (fun z => noninjectivityIndicator (image z)) := by
      rw [← law.mean_indicator]
      congr 1
      funext z
      by_cases hz : Function.Injective (image z) <;> simp [bad, hz, noninjectivityIndicator]
    rw [he]
    exact hcollision
  have hmeanScore : 7 * σ / 8 ≤ law.mean score := by
    have he := law.mean_comm (FiniteProbabilityWeights.uniform S)
      (fun z r => f (image z r) - a)
    simp only [FiniteProbabilityWeights.uniform_mean] at he
    change law.mean score = _ at he
    rw [he]
    apply Finset.le_expect Finset.univ_nonempty
    intro r _
    rw [law.mean_sub, law.mean_const]
    linarith [hmarginal r]
  let productive := Finset.univ.filter (fun z => z ∉ bad ∧ σ / 2 ≤ score z)
  refine ⟨productive, ?_, ?_, ?_⟩
  · have h := law.productive_mass_lower_bound score bad (a := σ / 2)
      (by positivity) hscore
    change _ ≤ law.mass productive at h
    linarith
  · intro z hz
    have h := (Finset.mem_filter.mp hz).2.1
    simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using h
  · intro z hz
    have h := (Finset.mem_filter.mp hz).2.2
    simp only [score, Finset.expect_sub_distrib, Fintype.expect_const] at h
    linarith

namespace BooleanCubeKernel

theorem exists_unconditioned_productive_family
    {K X S : Type*} [Fintype K] [Fintype X] [DecidableEq X]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (N R : X → ℕ) (hR : ∀ i, 2 * R i < N i)
    (site : S → K → ℤ) (hsite : Function.Injective site) (i : X)
    (modulus : X → ℕ) (hmodulus : ∀ j, 0 < modulus j)
    (T : Finset (ColumnResiduePattern (Option K) X modulus)) (hT : T.Nonempty)
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {L a σ : ℝ} (hL : 0 < L) (hwidth : ∀ k, L ≤ W (some k,i))
    (hfit : ∀ r j, physicalSiteWidth (site r) W j ≤ (R j : ℝ))
    (ha : 0 ≤ a) (hσ : 0 < σ)
    (hboundary : 2 * (∑ j, 2 * (R j : ℝ) / N j) ≤ σ / 8)
    (hcollision : (Fintype.card S : ℝ)^2 * (2 * (modulus i : ℝ) / L) ≤ σ / 16)
    (f : (X → ℤ) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x) :
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z,
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) modulus T W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective
        (fun r => jointIntegerPhysicalSite (site r) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive, a + σ / 2 ≤
        𝔼 r : S, f (jointIntegerPhysicalSite (site r) (z.1.val,z.2.val))) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ r,
        jointIntegerPhysicalSite (site r) (z.1.val,z.2.val) ∈ integerBox N := by
  obtain ⟨hZ, _⟩ := exists_selectedResidue_physical_cap (0 : K → ℤ)
    modulus hmodulus T hT W hW hscale
  refine ⟨hZ, ?_⟩
  intro law
  let image := fun (z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) r =>
    jointIntegerPhysicalSite (site r) (z.1.val,z.2.val)
  have hmarginal (r : S) : a + 7 * σ / 8 ≤ law.mean (fun z => f (image z r)) := by
    have h := selectedJointReference_trimmed_compare (site r) N R hR modulus T W hW hZ
      (hfit r) f (fun x _ => abs_le.mpr ⟨by linarith [(hf x).1], (hf x).2⟩)
    have hlo := (abs_le.mp h).1
    change -_ ≤ law.mean (fun z => f (image z r)) - _ at hlo
    linarith
  have hbad := selectedJointReference_noninjectivity_le (trimmedIntegerBox N R)
    (trimmedIntegerBox_nonempty N R hR) site hsite i modulus hmodulus T hT W hW hZ
    hscale hL hwidth
  obtain ⟨productive, hmass, hinj, hlocal⟩ := productive_finite_samples law image f ha hσ
    (fun x => (hf x).2) hmarginal (hbad.trans hcollision)
  refine ⟨productive, hmass, hinj, hlocal, ?_⟩
  intro z r
  exact jointIntegerPhysicalSite_mem_box (site r) N R (fun j => (hR j).le) W (hfit r) z

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def unconditionedResidueSiteBound {K : Type*} [Fintype K] (P : K → ℕ) : ℝ :=
  ∑ k, (P k : ℝ)

noncomputable def unconditionedCollisionWidth {K : Type*} [Fintype K] [DecidableEq K]
    (P : K → ℕ) [∀ k, NeZero (P k)] (σ : ℝ) : ℝ :=
  32 * (Fintype.card (∀ k, ZMod (P k)) : ℝ) ^ 2 / σ

theorem residueBoxIntegerPoint_sum_abs_le {K : Type*} [Fintype K]
    (P : K → ℕ) [∀ k, NeZero (P k)] (u : ∀ k, ZMod (P k)) :
    (∑ k, |(residueBoxIntegerPoint P u k : ℝ)|) ≤ unconditionedResidueSiteBound P := by
  apply Finset.sum_le_sum
  intro k _
  change |((u k).val : ℝ)| ≤ (P k : ℝ)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt (u k)).le

theorem unconditionedCollisionWidth_pos {K : Type*} [Fintype K] [DecidableEq K]
    (P : K → ℕ) [∀ k, NeZero (P k)] {σ : ℝ} (hσ : 0 < σ) :
    0 < unconditionedCollisionWidth P σ := by
  have hc : 0 < (Fintype.card (∀ k, ZMod (P k)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ∀ k, ZMod (P k))
  unfold unconditionedCollisionWidth
  positivity

theorem unconditionedCollisionWidth_collision {K : Type*} [Fintype K] [DecidableEq K]
    (P : K → ℕ) [∀ k, NeZero (P k)] {σ : ℝ} (hσ : 0 < σ) :
    (Fintype.card (∀ k, ZMod (P k)) : ℝ) ^ 2 * (2 / unconditionedCollisionWidth P σ) = σ / 16 := by
  have hc : (Fintype.card (∀ k, ZMod (P k)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ∀ k, ZMod (P k))
  unfold unconditionedCollisionWidth
  field_simp
  ring

namespace BooleanCubeKernel

theorem exists_concrete_unconditioned_productive_family
    {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (P : K → ℕ) [∀ k, NeZero (P k)] (i : X)
    {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (N : X → ℕ)
    (hN : ∀ j, unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := K) (unconditionedResidueSiteBound P) τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive, a + σ / 2 ≤ 𝔼 u : ∀ k, ZMod (P k),
        f (jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N := by
  let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
  let W := trimmedSpatialWidths (K := K) (unconditionedResidueSiteBound P) τ N
  let R := spatialTrimMargin τ N
  have hB : 0 ≤ unconditionedResidueSiteBound P := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  obtain ⟨_, _, hW, hscale, hwidth, hR, hboundary⟩ :=
    unconditionedSpatialWidthBudget (K := K) hB hσ hσ1 N hN
  have hτ : 0 < τ := (unconditionedSpatialTrimFraction_bounds (Fintype.card X) hσ hσ1).1
  have hsite : Function.Injective (residueBoxIntegerPoint P) := by
    intro u v he
    funext k
    apply ZMod.val_injective
    have hk := congrFun he k
    change ((u k).val : ℤ) = ((v k).val : ℤ) at hk
    exact_mod_cast hk
  have hfit (u : ∀ k, ZMod (P k)) (j : X) : physicalSiteWidth (residueBoxIntegerPoint P u) W j ≤ (R j : ℝ) :=
    spatialTrimMargin_fits hB hτ.le (residueBoxIntegerPoint P u)
      (residueBoxIntegerPoint_sum_abs_le P u) N j
  obtain ⟨hZ, productive, hmass, hinj, hlocal, hinside⟩ :=
    exists_unconditioned_productive_family N R hR (residueBoxIntegerPoint P) hsite i
      (fun _ : X => 1) (fun _ => by decide) {0} (Finset.singleton_nonempty _) W hW hscale
      (unconditionedCollisionWidth_pos P hσ) (fun k => hwidth (some k, i)) hfit ha hσ hboundary
      (by simpa only [Nat.cast_one, mul_one] using (unconditionedCollisionWidth_collision P hσ).le)
      f hf hmean
  exact ⟨hW, hR, hZ, productive, hmass, hinj, hlocal, hinside⟩

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem relativeBoxInput_expect {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (f : (X → ℤ) → ℝ) :
    (𝔼 x ∈ integerBox N, relativeBoxInput N f x) = (𝔼 x ∈ integerBox N, f x) := by
  apply Finset.expect_congr rfl
  intro x hx
  exact relativeBoxInput_eq N f (by simpa using hx)

theorem relativePatch_zeroStage_mean_lower_bound
    {X : Type*} [Fintype X] [DecidableEq X] {s d : ℕ}
    (N : X → ℕ) (hN : ∀ i, 0 < N i) (f : (X → ℤ) → ℝ)
    (patch : PolynomialPatch X s d) {a surplus : ℝ}
    (hsurplus : 0 < surplus)
    (hstage : relativePatchDistinctWeights patch ≤ 0)
    (hscore : surplus ≤ relativePatchBoxScore N f a patch) :
    d = 0 ∧ a + surplus ≤ (𝔼 x ∈ integerBox N, relativeBoxInput N f x) := by
  have hd : d = 0 := (relativePatchDistinctWeights_eq_zero_iff patch).mp (Nat.eq_zero_of_le_zero hstage)
  refine ⟨hd, ?_⟩
  subst d
  rw [relativeBoxInput_expect]
  have hbox : (integerBox N).Nonempty := by
    refine ⟨fun _ => 0, (mem_integerBox N _).mpr ?_⟩
    intro i
    exact ⟨le_refl _, by exact_mod_cast hN i⟩
  exact zero_slot_score_mean_lower_bound patch N hbox f hsurplus hscore

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem unconditioned_base_impossibility
    {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (P : K → ℕ) [∀ j, NeZero (P j)] (i : X) {k s : ℕ} (hk : 2 ≤ k)
    {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (hN : ∀ j, unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction (Fintype.card X) σ)
      (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree (Function.support f) k)
    (B : PolynomialPatch X s 0)
    (hscore : σ ≤ 𝔼 x ∈ integerBox N,
      (f x - a) * B.value (fun j => (x j : ℝ)))
    (habsolute : ∀ g : (∀ j, ZMod (P j)) → ℝ,
      (∀ u, g u ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree (residueBoxIntegerPoint P '' Function.support g) k →
      a ≤ (𝔼 u, g u) → False) : False := by
  have hmean := zero_slot_score_mean_lower_bound B N hbox f hσ hscore
  have hσ1 : σ ≤ 1 := by
    have hcap : (𝔼 x ∈ integerBox N, f x) ≤ 1 :=
      Finset.expect_le hbox (fun x _ => (hf x).2)
    linarith
  obtain ⟨hW, hR, hZ, productive, hmass, hinj, hlocal, _⟩ :=
    BooleanCubeKernel.exists_concrete_unconditioned_productive_family P i ha hσ hσ1
      N hN f hf hmean
  have hne : productive.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hmass
    linarith)
  obtain ⟨z, hz⟩ := hne
  apply habsolute
    (fun u => f (BooleanCubeKernel.jointIntegerPhysicalSite (residueBoxIntegerPoint P u)
      (z.1.val,z.2.val))) (fun _ => hf _)
    (BooleanCubeKernel.joint_residue_sample_progression_free f hfree hk P
      (z.1.val,z.2.val) (hinj z hz))
  exact (by linarith : a ≤ a + σ / 2).trans (hlocal z hz)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {G X : Type*} {I J : Fin 0 → Type*} {n : Fin 0 → ℕ}
    (B : LayerSamplerAxis I n → Type*)

def zeroLayerVariablesEquiv : LayerSamplerVariables G I n B ≃ G where
  toFun := fun k => match k with
    | .inl g => g
    | .inr a => Fin.elim0 a.1.1
  invFun := Sum.inl
  left_inv := by
    intro k
    cases k with
    | inl g => rfl
    | inr a => exact Fin.elim0 a.1.1
  right_inv := fun _ => rfl

@[simp] theorem zeroLayerVariablesEquiv_inl (g : G) :
    zeroLayerVariablesEquiv B (Sum.inl g) = g := rfl

@[simp] theorem zeroLayerVariablesEquiv_symm (g : G) :
    (zeroLayerVariablesEquiv B).symm g = Sum.inl g := rfl

variable [Fintype G] [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin 0 → ℝ}

def zeroLayerSamplerScale (S : ℕ) (hS : 0 < S) :
    LayerSamplerScale (G := G) B U b R σ where
  value := S
  positive := hS
  width := fun j => Fin.elim0 j
  gap := fun j => Fin.elim0 j

theorem zeroLayerVariables_card :
    Fintype.card (LayerSamplerVariables G I n B) = Fintype.card G :=
  Fintype.card_congr (zeroLayerVariablesEquiv B)

variable (S : LayerSamplerScale (G := G) B U b R σ)

@[simp] theorem allocatedExternalCandidateSides_zero_layers
    (k : LayerSamplerVariables G I n B) :
    allocatedExternalCandidateSides B U b S k = S.value := by
  cases k with
  | inl g => rfl
  | inr a => exact Fin.elim0 a.1.1

theorem allocatedExternalCandidateSides_zero_layers_fun :
    allocatedExternalCandidateSides B U b S =
      fun _ : LayerSamplerVariables G I n B => S.value :=
  funext (allocatedExternalCandidateSides_zero_layers B U b S)

theorem allocatedExternalCandidateRootBudget_zero_layers :
    allocatedExternalCandidateRootBudget B U b S =
      (Fintype.card G : ℝ) * S.value := by
  unfold allocatedExternalCandidateRootBudget
  rw [zeroLayerVariables_card]

theorem allocatedExternalCandidateWidths_zero_layers
    (N : X → ℕ) (τ ξ : ℝ) :
    allocatedExternalCandidateWidths B U b S N τ ξ =
      trimmedSpatialWidths (K := LayerSamplerVariables G I n B)
        ((Fintype.card G : ℝ) * S.value) τ N := by
  funext z
  rw [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_zero_layers]
  rcases z with ⟨_ | k, x⟩
  · rfl
  · cases k with
    | inl g => rfl
    | inr a => exact Fin.elim0 a.1.1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I J : Fin m → Type*} {n : Fin m → ℕ}
    [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (Fin (n j))]
    (B : LayerSamplerAxis I n → Type*)

def emptyLayerVariablesEquiv : LayerSamplerVariables G I n B ≃ G where
  toFun := fun k => match k with
    | .inl g => g
    | .inr a => Sum.elim isEmptyElim isEmptyElim a.1.2
  invFun := Sum.inl
  left_inv := by
    intro k
    cases k with
    | inl g => rfl
    | inr a => exact Sum.elim isEmptyElim isEmptyElim a.1.2
  right_inv := fun _ => rfl

@[simp] theorem emptyLayerVariablesEquiv_inl (g : G) :
    emptyLayerVariablesEquiv B (Sum.inl g) = g := rfl

@[simp] theorem emptyLayerVariablesEquiv_symm (g : G) :
    (emptyLayerVariablesEquiv B).symm g = Sum.inl g := rfl

variable [Fintype G] [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}

theorem emptyLayerVariables_card :
    Fintype.card (LayerSamplerVariables G I n B) = Fintype.card G :=
  Fintype.card_congr (emptyLayerVariablesEquiv B)

variable (S : LayerSamplerScale (G := G) B U b R σ)

@[simp] theorem allocatedExternalCandidateSides_empty_layers
    (k : LayerSamplerVariables G I n B) :
    allocatedExternalCandidateSides B U b S k = S.value := by
  cases k with
  | inl g => rfl
  | inr a => exact Sum.elim isEmptyElim isEmptyElim a.1.2

theorem allocatedExternalCandidateSides_empty_layers_fun :
    allocatedExternalCandidateSides B U b S =
      fun _ : LayerSamplerVariables G I n B => S.value :=
  funext (allocatedExternalCandidateSides_empty_layers B U b S)

theorem allocatedExternalCandidateRootBudget_empty_layers :
    allocatedExternalCandidateRootBudget B U b S =
      (Fintype.card G : ℝ) * S.value := by
  unfold allocatedExternalCandidateRootBudget
  rw [emptyLayerVariables_card]

theorem allocatedExternalCandidateWidths_empty_layers
    (N : X → ℕ) (τ ξ : ℝ) :
    allocatedExternalCandidateWidths B U b S N τ ξ =
      trimmedSpatialWidths (K := LayerSamplerVariables G I n B)
        ((Fintype.card G : ℝ) * S.value) τ N := by
  funext z
  rw [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_empty_layers]
  rcases z with ⟨_ | k, x⟩
  · rfl
  · cases k with
    | inl g => rfl
    | inr a => exact Sum.elim isEmptyElim isEmptyElim a.1.2

theorem allocatedExternalCandidateWidths_empty_layers_narrowing
    (N : X → ℕ) (τ ξ ξ' : ℝ) :
    allocatedExternalCandidateWidths B U b S N τ ξ =
      allocatedExternalCandidateWidths B U b S N τ ξ' := by
  rw [allocatedExternalCandidateWidths_empty_layers,
    allocatedExternalCandidateWidths_empty_layers]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {G X : Type*} [Fintype G]
    {I J : Fin 0 → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin 0 → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedExternalCandidateSides_sum_zero_layers :
    unconditionedResidueSiteBound (allocatedExternalCandidateSides B U b S) =
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) * S.value := by
  simp only [unconditionedResidueSiteBound, allocatedExternalCandidateSides_zero_layers,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem allocatedExternalCandidateWidths_eq_scalar_zero_layers
    (N : X → ℕ) (τ ξ : ℝ) :
    allocatedExternalCandidateWidths B U b S N τ ξ =
      trimmedSpatialWidths (K := LayerSamplerVariables G I n B)
        (unconditionedResidueSiteBound (allocatedExternalCandidateSides B U b S)) τ N := by
  rw [allocatedExternalCandidateSides_sum_zero_layers, zeroLayerVariables_card,
    allocatedExternalCandidateWidths_zero_layers]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def scalarNativeDimension (s : ℕ) : ℕ := (s + 1) * (s + 3)

theorem scalarNativeDimension_pos (s : ℕ) : 0 < scalarNativeDimension s := by
  unfold scalarNativeDimension
  positivity

theorem scalarNativeDimension_capacity {r s : ℕ} (hrs : r ≤ s) :
    (r + 1) * (r + 3) ≤ scalarNativeDimension s := by
  exact Nat.mul_le_mul (Nat.add_le_add_right hrs 1) (Nat.add_le_add_right hrs 3)

theorem scalarNativeDimension_selection_bound {r s : ℕ} (hrs : r ≤ s) :
    r + 1 ≤ scalarNativeDimension s := by
  exact (Nat.le_mul_of_pos_right (r + 1) (by omega : 0 < r + 3)).trans
    (scalarNativeDimension_capacity hrs)

def scalarNativeSelection {r s : ℕ} (hrs : r ≤ s) :
    Fin (r + 1) ↪ Fin (scalarNativeDimension s) where
  toFun a := ⟨a.val, a.isLt.trans_le (scalarNativeDimension_selection_bound hrs)⟩
  inj' := by
    intro a b hab
    exact Fin.ext (congrArg (fun z : Fin (scalarNativeDimension s) => z.val) hab)

@[simp] theorem scalarNativeSelection_val {r s : ℕ} (hrs : r ≤ s) (a : Fin (r + 1)) :
    (scalarNativeSelection hrs a).val = a.val := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.CanonicalEmptyLayerGeometry

open Module Submodule

abbrev I (q : ℕ) (_ : Fin q) : Type := PEmpty
abbrev J (q : ℕ) (_ : Fin q) : Type := PEmpty
abbrev Q (q : ℕ) (_ : Fin q) : Type := PEmpty
abbrev n (q : ℕ) (_ : Fin q) : ℕ := 0

abbrev B (q : ℕ) (_ : LayerSamplerAxis (I q) (n q)) : Type := PEmpty

noncomputable def U (q : ℕ) (j : Fin q) : Submodule ℝ (J q j → ℝ) := ⊥

noncomputable def b (q : ℕ) (j : Fin q) :
    Basis (Fin (n q j)) ℝ (euclideanSubspace (U q j))ᗮ :=
  Basis.empty _

theorem hb (q : ℕ) (j : Fin q) :
    span ℤ (Set.range (b q j)) = projectedIntegerLattice (euclideanSubspace (U q j)) :=
  Subsingleton.elim _ _

noncomputable def o (q : ℕ) (j : Fin q) :
    OrthonormalBasis (I q j) ℝ (euclideanSubspace (U q j)) :=
  (Basis.empty _).toOrthonormalBasis ⟨fun i => isEmptyElim i,
    fun i => isEmptyElim i⟩

noncomputable def bW (q : ℕ) (j : Fin q) :
    Basis (Q q j) ℤ
      (latticeSection (standardEuclideanLattice (J q j)) (euclideanSubspace (U q j))) :=
  Basis.empty _

instance lattice_full (q : ℕ) (j : Fin q) :
    IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J q j)) (euclideanSubspace (U q j))) := by
  constructor
  exact Subsingleton.elim _ _

noncomputable def poly (q : ℕ) (X : Type*) (j : Fin q) :
    VectorPolynomial X ℝ (J q j → ℝ) := 0

theorem poly_mem (q : ℕ) (X : Type*) (j : Fin q) (α : X →₀ ℕ) :
    coefficients (poly q X j) α ∈ U q j := by
  have hzero : coefficients (poly q X j) α = 0 := Subsingleton.elim _ _
  rw [hzero]
  exact Submodule.zero_mem _

theorem poly_degree (q : ℕ) (X : Type*) (j : Fin q) :
    DegreeLE (fun _ => 1) (j.val + 1) (poly q X j) := by
  intro α _
  exact Subsingleton.elim _ _

end Erdos3.VectorPolynomial.CanonicalEmptyLayerGeometry

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedScalarStructuralBasePower
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal ContDiff

noncomputable def normalizedSiteCutoffBound : ℝ≥0 :=
  Classical.choose exists_smooth_scalar_cutoff

theorem normalizedSiteCutoffBound_one_le : 1 ≤ normalizedSiteCutoffBound :=
  (Classical.choose_spec exists_smooth_scalar_cutoff).1

theorem exists_normalized_site_cutoff {D : Type*} [Fintype D]
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ χ : (D → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) ∧
      (∀ v, (∀ d, |v d| ≤ (r : ℝ)) → χ v = 1) ∧
      (∀ v, χ v ≠ 0 → ∀ d, |v d| ≤ 2 * (r : ℝ)) ∧
      LipschitzWith (Fintype.card D * normalizedSiteCutoffBound / (2 * r)) χ := by
  obtain ⟨χ, hsmooth, hχ, hone, hzero, hLip⟩ :=
    (Classical.choose_spec exists_smooth_scalar_cutoff).2
  have hr2 : 0 < 2 * (r : ℝ) := by positivity
  refine ⟨coordinateBoxCutoff χ (2 * (r : ℝ)),
    contDiff_coordinateBoxCutoff χ hsmooth _,
    hasCompactSupport_coordinateBoxCutoff χ hzero hr2,
    coordinateBoxCutoff_range χ hχ _, ?_, ?_, ?_⟩
  · intro v hv
    apply coordinateBoxCutoff_eq_one χ hone hr2
    intro d
    have he : 2 * (r : ℝ) / 2 = r := by ring
    rw [he]
    exact hv d
  · intro v hv d
    by_contra! hd
    apply hv
    apply coordinateBoxCutoff_eq_zero χ hzero hr2
    refine ⟨d, ?_⟩
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    linarith
  · simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
      lipschitz_coordinateBoxCutoff χ normalizedSiteCutoffBound (2 * r) (by positivity) hχ hLip

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_normalized_active_ideal_site_approximation
    {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α) (δ : ℝ≥0) (hδ : 0 < δ)
    (radius : ℝ≥0) (hradius : 0 < radius) {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (radius : ℝ) ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let C : ℝ≥0 := Fintype.card D * normalizedSiteCutoffBound / (2 * radius)
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
    ∃ χ : (D → ℝ) → ℝ, (∀ v, (∀ d, |v d| ≤ (radius : ℝ)) → χ v = 1) ∧
      ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
        (Fintype.card (Finset α × D → Fin k) : ℝ) ≤
          Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8)) ∧
        ∃ (a : (Finset α × D → Fin k) → ℂ) (f : (Finset α × D → Fin k) → Finset α → (D → ℝ) → ℂ),
          (∑ i, ‖a i‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8) + Q) ∧
          (∀ i s v, ‖f i s v‖ ≤ 1) ∧
          (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩ + C) (f i s)) ∧
          (∀ i s v, (∃ d, 2 * (radius : ℝ) < |v d|) → f i s v = 0) ∧
          ∀ v : Finset α → D → ℝ,
            ‖(∏ s, (χ (v s) : ℂ)) * (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
                (booleanSiteJets sets (fun s d => v s d.val)) : ℂ) -
              ∑ i, a i * ∏ s, f i s (v s)‖ ≤ ε := by
  intro C Q
  obtain ⟨χ, _hsmooth, _hcompact, hχ, hone, hsupport, hLip⟩ := exists_normalized_site_cutoff (D := D) radius hradius
  have hχC : LipschitzWith C (fun v => (χ v : ℂ)) := by
    simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitzWith.comp hLip
  obtain ⟨k, hk, a, f, ha, hf, hLf, hfsupport, herr⟩ :=
    exists_supported_buffered_active_ideal_site_approximation (G := G) (Z := Z) (B := B) (O := O)
      h P sets δ hδ (mul_pos (by norm_num : (0 : ℝ) < 2) hradius) hε hp hbox hεp hδp
      (fun (_ : Finset α) (v : D → ℝ) => v) (fun _ v => (χ v : ℂ))
      (fun _ => LipschitzWith.id) (fun _ => hχC)
      (fun _ v => by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ v).1] using (hχ v).2)
      (fun _ v hv d => hsupport v (by exact_mod_cast hv) d)
  have hcard : (Fintype.card (Finset α × D → Fin k) : ℝ) ≤
      Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp (4 * Q + 8)) ^ (Fintype.card (Finset α) * Fintype.card D) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
      _ = _ := (Real.exp_nat_mul _ _).symm
  refine ⟨χ, hone, k, hk, hcard, a, f, ha, hf, ?_, ?_, herr⟩
  · intro i s
    let L : ℝ≥0 := ⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩
    have h : LipschitzWith (L * 1 + C) (f i s) := hLf i s
    simpa only [mul_one] using h
  · intro i s v hv
    apply hfsupport
    have hzero : χ v = 0 := by
      by_contra hn
      obtain ⟨d, hd⟩ := hv
      exact (not_lt_of_ge (hsupport v hn d)) hd
    simp only [hzero, Complex.ofReal_zero]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_normalized_active_sliced_ideal_site_approximation
    {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (δ : ℝ≥0) (hδ : 0 < δ)
    (radius : ℝ≥0) (hradius : 0 < radius) {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : 2 * (radius : ℝ) ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let C : ℝ≥0 := Fintype.card D * normalizedSiteCutoffBound / (2 * radius)
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
    ∃ χ : (D → ℝ) → ℝ, (∀ v, (∀ d, |v d| ≤ (radius : ℝ)) → χ v = 1) ∧
      ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
        (Fintype.card (Finset α × D → Fin k) : ℝ) ≤
          Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8)) ∧
        ∃ (a : (Finset α × D → Fin k) → ℂ) (f : (Finset α × D → Fin k) → Finset α → (D → ℝ) → ℂ),
          (∑ i, ‖a i‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8) + Q) ∧
          (∀ i s v, ‖f i s v‖ ≤ 1) ∧
          (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩ + C) (f i s)) ∧
          (∀ i s v, (∃ d, 2 * (radius : ℝ) < |v d|) → f i s v = 0) ∧
          ∀ v : Finset α → D → ℝ,
            ‖(∏ s, (χ (v s) : ℂ)) * (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets δ center width
                (booleanSiteJets sets (fun s d => v s d.val)) : ℂ) -
              ∑ i, a i * ∏ s, f i s (v s)‖ ≤ ε := by
  intro C Q
  obtain ⟨χ, _hsmooth, _hcompact, hχ, hone, hsupport, hLip⟩ := exists_normalized_site_cutoff (D := D) radius hradius
  have hχC : LipschitzWith C (fun v => (χ v : ℂ)) := by
    simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitzWith.comp hLip
  obtain ⟨k, hk, a, f, ha, hf, hLf, hfsupport, herr⟩ :=
    exists_supported_buffered_active_sliced_ideal_site_approximation (G := G) (Z := Z) (B := B) (O := O)
      h P sets center width δ hδ (mul_pos (by norm_num : (0 : ℝ) < 2) hradius) hε hp hbox hεp hδp
      (fun (_ : Finset α) (v : D → ℝ) => v) (fun _ v => (χ v : ℂ))
      (fun _ => LipschitzWith.id) (fun _ => hχC)
      (fun _ v => by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ v).1] using (hχ v).2)
      (fun _ v hv d => hsupport v (by exact_mod_cast hv) d)
  have hcard : (Fintype.card (Finset α × D → Fin k) : ℝ) ≤
      Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ (Real.exp (4 * Q + 8)) ^ (Fintype.card (Finset α) * Fintype.card D) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk _
      _ = _ := (Real.exp_nat_mul _ _).symm
  refine ⟨χ, hone, k, hk, hcard, a, f, ha, hf, ?_, ?_, herr⟩
  · intro i s
    let L : ℝ≥0 := ⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩
    have h : LipschitzWith (L * 1 + C) (f i s) := hLf i s
    simpa only [mul_one] using h
  · intro i s v hv
    apply hfsupport
    have hzero : χ v = 0 := by
      by_contra hn
      obtain ⟨d, hd⟩ := hv
      exact (not_lt_of_ge (hsupport v hn d)) hd
    simp only [hzero, Complex.ofReal_zero]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal ContDiff

noncomputable def idealSiteBuffer (α : Type*) [Fintype α] (degree : ℕ)
    (D : Type*) [Fintype D] : (D → ℝ) → ℝ :=
  Classical.choose (exists_normalized_site_cutoff (D := D)
    ⟨idealSiteEnvelopeRadius α degree, (idealSiteEnvelopeRadius_pos α degree).le⟩
    (idealSiteEnvelopeRadius_pos α degree))

theorem idealSiteBuffer_spec (α : Type*) [Fintype α] (degree : ℕ)
    (D : Type*) [Fintype D] :
    ContDiff ℝ ∞ (idealSiteBuffer α degree D) ∧
      HasCompactSupport (idealSiteBuffer α degree D) ∧
      (∀ v, 0 ≤ idealSiteBuffer α degree D v ∧ idealSiteBuffer α degree D v ≤ 1) ∧
      (∀ v, (∀ q, |v q| ≤ idealSiteEnvelopeRadius α degree) → idealSiteBuffer α degree D v = 1) ∧
      (∀ v, idealSiteBuffer α degree D v ≠ 0 → ∀ q, |v q| ≤ 2 * idealSiteEnvelopeRadius α degree) ∧
      LipschitzWith (Fintype.card D * normalizedSiteCutoffBound /
        (2 * ⟨idealSiteEnvelopeRadius α degree, (idealSiteEnvelopeRadius_pos α degree).le⟩))
        (idealSiteBuffer α degree D) :=
  Classical.choose_spec (exists_normalized_site_cutoff (D := D)
    ⟨idealSiteEnvelopeRadius α degree, (idealSiteEnvelopeRadius_pos α degree).le⟩
    (idealSiteEnvelopeRadius_pos α degree))

theorem idealSiteBuffer_volume_le_exp (α : Type*) [Fintype α] (degree N : ℕ) :
    (4 * idealSiteEnvelopeRadius α degree + 1) ^ N ≤
      Real.exp ((N : ℝ) * (((degree : ℝ) + 3) * Fintype.card α + 6)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ N ≤ Real.exp (N : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ N := pow_le_pow_left₀ (by norm_num) htwo N
      _ = _ := by rw [← Real.exp_nat_mul]; simp only [mul_one]
  calc
    _ ≤ (2 * (2 * idealSiteEnvelopeRadius α degree + 1)) ^ N :=
      pow_le_pow_left₀ (by linarith [idealSiteEnvelopeRadius_pos α degree]) (by linarith) N
    _ = 2 ^ N * (2 * idealSiteEnvelopeRadius α degree + 1) ^ N := by rw [mul_pow]
    _ ≤ Real.exp (N : ℝ) *
        Real.exp ((N : ℝ) * (((degree : ℝ) + 3) * Fintype.card α + 5)) :=
      mul_le_mul hp (idealSiteEnvelopeRadius_volume_le_exp α degree N)
        (pow_nonneg (by linarith [idealSiteEnvelopeRadius_pos α degree]) _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem idealSiteEnvelopeRadius_one_le (α : Type*) [Fintype α] (degree : ℕ) :
    1 ≤ idealSiteEnvelopeRadius α degree := by
  have hp : (1 : ℝ) ≤ 2 ^ Fintype.card α := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) (Fintype.card α)
  have hr := partitionedIdealRadius_nonneg α degree
  have hb : 1 ≤ idealSiteBoxRadius α degree := by
    unfold idealSiteBoxRadius
    simpa only [one_mul] using mul_le_mul hp (show 1 ≤ partitionedIdealRadius α degree + 1 by linarith)
      zero_le_one (zero_le_one.trans hp)
  unfold idealSiteEnvelopeRadius
  simpa only [one_mul] using mul_le_mul hp (show 1 ≤ 2 * idealSiteBoxRadius α degree by linarith)
    zero_le_one (zero_le_one.trans hp)

theorem idealSiteBuffer_lip_le_exp (α : Type*) [Fintype α] (degree : ℕ)
    (E : Type*) [Fintype E] {D : ℝ} (hE : (Fintype.card E : ℝ) ≤ D) :
    (Fintype.card E * normalizedSiteCutoffBound /
      (2 * ⟨idealSiteEnvelopeRadius α degree, (idealSiteEnvelopeRadius_pos α degree).le⟩) : ℝ≥0) ≤
        Real.exp (D + (normalizedSiteCutoffBound : ℝ)) := by
  have hden : 1 ≤ 2 * idealSiteEnvelopeRadius α degree := by
    linarith [idealSiteEnvelopeRadius_one_le α degree]
  have hc : (Fintype.card E : ℝ) ≤ Real.exp D :=
    hE.trans (by linarith [Real.add_one_le_exp D])
  have hA : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp (normalizedSiteCutoffBound : ℝ) := by
    linarith [Real.add_one_le_exp (normalizedSiteCutoffBound : ℝ)]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
  calc
    _ ≤ (Fintype.card E : ℝ) * normalizedSiteCutoffBound := div_le_self (by positivity) hden
    _ ≤ Real.exp D * Real.exp (normalizedSiteCutoffBound : ℝ) :=
      mul_le_mul hc hA normalizedSiteCutoffBound.coe_nonneg (Real.exp_pos D).le
    _ = _ := (Real.exp_add _ _).symm

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedScalarStructuralBasePower (s : ℕ) :
    ∃ baseMin : ℕ, 1 ≤ baseMin ∧
      ∀ basePower : ℕ, baseMin ≤ basePower → ∀ p : ℝ, 2 ≤ p →
        let B := (p + 2) ^ basePower
        (scalarNativeDimension s : ℝ) ≤ B ∧
          (probabilityProfileLipschitz : ℝ) ≤ Real.exp B ∧
          (normalizedSiteCutoffBound : ℝ) ≤ Real.exp B ∧ p ≤ B := by
  let profileCeil := ⌈(probabilityProfileLipschitz : ℝ)⌉₊
  let cutoffCeil := ⌈(normalizedSiteCutoffBound : ℝ)⌉₊
  let baseMin := scalarNativeDimension s + profileCeil + cutoffCeil + 1
  refine ⟨baseMin, by dsimp [baseMin]; omega, ?_⟩
  intro basePower hbasePower p hp
  dsimp only
  have hdim : scalarNativeDimension s ≤ basePower := by
    dsimp [baseMin] at hbasePower
    omega
  have hprofile : profileCeil ≤ basePower := by
    dsimp [baseMin] at hbasePower
    omega
  have hcutoff : cutoffCeil ≤ basePower := by
    dsimp [baseMin] at hbasePower
    omega
  have hone : 1 ≤ basePower := by
    dsimp [baseMin] at hbasePower
    omega
  have hpower : (basePower : ℝ) ≤ (p + 2) ^ basePower := by
    calc
      (basePower : ℝ) ≤ (2 : ℝ) ^ basePower := by
        exact_mod_cast (show basePower < 2 ^ basePower from Nat.lt_two_pow_self).le
      _ ≤ (p + 2) ^ basePower :=
        pow_le_pow_left₀ (by norm_num) (by linarith) basePower
  have hexp : (p + 2) ^ basePower ≤ Real.exp ((p + 2) ^ basePower) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  refine ⟨(Nat.cast_le.mpr hdim).trans hpower, ?_, ?_,
    le_power_budget (by linarith) hone⟩
  · exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hprofile).trans (hpower.trans hexp))
  · exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hcutoff).trans (hpower.trans hexp))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSiteBufferLog
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

theorem allocatedIdealSiteCutoff_mul (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ a, |v a| ≤ idealSiteBoxRadius α m) → χ v = 1)
    (z : AllocatedLongJetRows B U b S jets) :
    (∏ s : Finset α, χ (allocatedIdealSiteCoordinates B U b S z s)) *
      physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) =
      physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) := by
  by_cases hz : physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
      (fun a => (Subtype.val : jets a.val.1 → Finset α))
      (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) = 0
  · rw [hz, mul_zero]
  · have hprod : (∏ s : Finset α, χ (allocatedIdealSiteCoordinates B U b S z s)) = 1 := by
      apply Finset.prod_eq_one
      intro s _
      apply hone
      intro a
      exact allocatedIdealSiteCoordinates_bound_of_ne_zero B U b S hR δ hδ hδ1 z hz s a
    rw [hprod, one_mul]

theorem allocatedIdealSiteCutoff_complex_mul (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ a, |v a| ≤ idealSiteBoxRadius α m) → χ v = 1)
    (z : AllocatedLongJetRows B U b S jets) :
    (∏ s : Finset α, (χ (allocatedIdealSiteCoordinates B U b S z s) : ℂ)) *
      (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) =
      (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) := by
  exact_mod_cast allocatedIdealSiteCutoff_mul B U b S hR δ hδ hδ1 χ hone z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

noncomputable def allocatedIdealSiteEnvelope (z : AllocatedLongJetRows B U b S jets) : ℝ :=
  if ∀ s a, |allocatedIdealSiteCoordinates B U b S z s a| ≤ 2 * idealSiteBoxRadius α m then
    (∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1)⁻¹
  else 0

theorem allocatedIdealSiteEnvelope_nonneg (hR : ∀ j, 0 < R j)
    (z : AllocatedLongJetRows B U b S jets) : 0 ≤ allocatedIdealSiteEnvelope B U b S z := by
  unfold allocatedIdealSiteEnvelope
  split_ifs
  · exact inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le))
  · exact le_rfl

theorem allocatedIdealNormalizedJets_bound_of_sites
    (z : AllocatedLongJetRows B U b S jets) {C : ℝ} (hC : 0 ≤ C)
    (hsites : ∀ s a, |allocatedIdealSiteCoordinates B U b S z s a| ≤ C) :
    ‖fun q : (Σ a : {a // ¬grid a}, jets a.val.1) =>
        allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1‖ ≤ (2 : ℝ)^Fintype.card α * C := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro q
  rw [Real.norm_eq_abs]
  have h := booleanCoefficient_abs_le (fun s => allocatedIdealSiteCoordinates B U b S z s q.1.val)
    q.2.val (fun s _ => hsites s q.1.val)
  rw [allocatedIdealSiteCoordinates_jet] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.card_le_univ q.2.val)) hC)

theorem allocatedIdealSiteApproximation_envelope {T : Type*} [Fintype T]
    (hR : ∀ j, 0 < R j) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (c : T → ℂ) (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) (ε : ℝ)
    (hsupport : ∀ i s v, (∃ a, 2 * idealSiteBoxRadius α m < |v a|) → f i s v = 0)
    (he : ∀ z : AllocatedLongJetRows B U b S jets,
      ‖(physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α))
          (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
        (∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) /
          ((∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1 : ℝ) : ℂ)‖ ≤
        ε / (∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1))
    (z : AllocatedLongJetRows B U b S jets) :
    ‖(physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
      (∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) /
        ((∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1 : ℝ) : ℂ)‖ ≤
      ε * allocatedIdealSiteEnvelope B U b S z := by
  by_cases hb : ∀ s a, |allocatedIdealSiteCoordinates B U b S z s a| ≤ 2 * idealSiteBoxRadius α m
  · simpa only [allocatedIdealSiteEnvelope, ite_eq_left hb, div_eq_mul_inv] using he z
  · obtain ⟨s, a, ha⟩ : ∃ s a, 2 * idealSiteBoxRadius α m < |allocatedIdealSiteCoordinates B U b S z s a| := by
      simpa only [not_forall, not_le] using hb
    have hlarge : idealSiteBoxRadius α m < |allocatedIdealSiteCoordinates B U b S z s a| := by
      have hr := idealSiteBoxRadius_pos α m
      linarith
    have hi := allocatedIdealSiteCoordinates_zero_outside B U b S hR δ hδ hδ1 z s a hlarge
    have hsum : (∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hprod : (∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) (hsupport i s _ ⟨a, ha⟩)
      rw [hprod, mul_zero]
    rw [hi, Complex.ofReal_zero, hsum, zero_div, sub_self, norm_zero,
      allocatedIdealSiteEnvelope, ite_eq_right hb, mul_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

theorem allocatedIdealSiteApproximation_error {T : Type*} [Fintype T]
    (hR : ∀ j, 0 < R j) (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ a, |v a| ≤ idealSiteBoxRadius α m) → χ v = 1)
    (a : T → ℂ) (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) (ε : ℝ)
    (herr : ∀ v : Finset α → LayerSamplerAxis I n → ℝ,
      ‖(∏ s, (χ (v s) : ℂ)) * (activeAveragedProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ
          (booleanSiteJets (fun a : {a // ¬grid a} => (Subtype.val : jets a.val.1 → Finset α))
            (fun s d => v s d.val)) : ℂ) - ∑ i, a i * ∏ s, f i s (v s)‖ ≤ ε)
    (z : AllocatedLongJetRows B U b S jets) :
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
    ‖(volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
      ∑ i, a i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)‖ ≤ ε ∧
    ‖(physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α))
        (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
      (∑ i, a i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / (volume : ℂ)‖ ≤ ε / volume := by
  intro volume
  have hdensity := congrArg Complex.ofReal (allocatedIdealSiteCoordinates_density B U b S hR δ z)
  simp only [Complex.ofReal_mul] at hdensity
  have hcutoff := allocatedIdealSiteCutoff_complex_mul B U b S hR δ hδ hδ1 χ hone z
  have hpoint := herr (allocatedIdealSiteCoordinates B U b S z)
  rw [← hdensity] at hpoint
  have hproduct : (∏ s : Finset α, (χ (allocatedIdealSiteCoordinates B U b S z s) : ℂ)) *
      ((volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α)) (fun a => R a.1) (fun a => hR a.1) δ
        (allocatedLongJetRealCoordinates B U b S z) : ℂ)) =
      (volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
        (fun a => (Subtype.val : jets a.val.1 → Finset α)) (fun a => R a.1) (fun a => hR a.1) δ
        (allocatedLongJetRealCoordinates B U b S z) : ℂ) := by
    rw [mul_left_comm, hcutoff]
  rw [hproduct] at hpoint
  refine ⟨hpoint, ?_⟩
  have hvolume : 0 < volume := Finset.prod_pos (fun q _ => hR q.1.val.1)
  have hvolumeC : (volume : ℂ) ≠ 0 := by exact_mod_cast hvolume.ne'
  calc
    _ = ‖((volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α)) (fun a => R a.1) (fun a => hR a.1) δ
          (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
        ∑ i, a i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / (volume : ℂ)‖ := by
      congr 1
      field_simp [hvolumeC]
    _ = _ := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvolume]
    _ ≤ _ := div_le_div_of_nonneg_right hpoint hvolume.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

theorem allocatedIdealSiteCoordinates_measurable :
    Measurable (allocatedIdealSiteCoordinates (α := α) B U b S) := by
  unfold allocatedIdealSiteCoordinates
  apply (realSitesFromBoundedJets_lipschitz (α := α)
    (fun a : LayerSamplerAxis I n => (a.1 : ℕ) + 1)).continuous.measurable.comp
  apply Measurable.of_eval
  intro q
  by_cases ha : ¬grid q.1
  · simpa only [dite_eq_left ha, Function.comp_def] using
      ((measurable_pi_apply ⟨⟨q.1, ha⟩, q.2⟩).comp
        (allocatedLongJetRealCoordinates_measurable B U b S (O := jets))).div_const (R q.1.1)
  · simpa only [dite_eq_right ha] using
      (measurable_const : Measurable (fun _ : AllocatedLongJetRows B U b S jets => (0 : ℝ)))

theorem allocatedIdealSiteSupport_measurable :
    MeasurableSet {z : AllocatedLongJetRows B U b S jets |
      ∀ s a, |allocatedIdealSiteCoordinates B U b S z s a| ≤ 2 * idealSiteBoxRadius α m} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro s
  apply MeasurableSet.iInter
  intro a
  exact measurableSet_le
    (((measurable_pi_apply a).comp ((measurable_pi_apply s).comp
      (allocatedIdealSiteCoordinates_measurable B U b S))).abs) measurable_const

theorem allocatedIdealSiteEnvelope_measurable :
    Measurable (allocatedIdealSiteEnvelope (α := α) B U b S) := by
  unfold allocatedIdealSiteEnvelope
  exact Measurable.ite (allocatedIdealSiteSupport_measurable B U b S) measurable_const measurable_const

theorem allocatedIdealSiteEnvelope_le_box (hR : ∀ j, 0 < R j)
    (z : AllocatedLongJetRows B U b S jets) :
    allocatedIdealSiteEnvelope B U b S z ≤
      (allocatedPhysicalLongJetBox B U b S jets
        ((2 : ℝ) ^ Fintype.card α * (2 * idealSiteBoxRadius α m))).indicator
          (fun _ => (∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1)⁻¹) z := by
  have hr : 0 ≤ 2 * idealSiteBoxRadius α m := (mul_pos (by norm_num) (idealSiteBoxRadius_pos α m)).le
  have hv : 0 ≤ (∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le))
  by_cases hs : ∀ s a, |allocatedIdealSiteCoordinates B U b S z s a| ≤ 2 * idealSiteBoxRadius α m
  · have hz := allocatedPhysicalLongJetBox_of_normalizedCoordinates B U b S jets hR
      (mul_nonneg (by positivity) hr) z
      (allocatedIdealNormalizedJets_bound_of_sites B U b S z hr hs)
    simp only [allocatedIdealSiteEnvelope, ite_eq_left hs, Set.indicator_of_mem hz, le_refl]
  · simp only [allocatedIdealSiteEnvelope, ite_eq_right hs]
    exact Set.indicator_nonneg (fun _ _ => hv) z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_ideal_site_approximation (hR : ∀ j, 0 < R j)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (hbox : ((m : ℝ) + 2) * Fintype.card α + 3 ≤ p)
    (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let radius : ℝ≥0 := ⟨idealSiteBoxRadius α m, (idealSiteBoxRadius_pos α m).le⟩
    let C : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * radius)
    let Q := idealSiteLogBudget (Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)) (Fintype.card α) p
    let volume : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
    ∃ k : ℕ, (k : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
        Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × LayerSamplerAxis I n → Fin k) → ℂ)
        (f : (Finset α × LayerSamplerAxis I n → Fin k) → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ i, ‖a i‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ i s v, ‖f i s v‖ ≤ 1) ∧
        (∀ i s, LipschitzWith (⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ + C) (f i s)) ∧
        (∀ i s v, (∃ d, 2 * idealSiteBoxRadius α m < |v d|) → f i s v = 0) ∧
        ∀ z : AllocatedLongJetRows B U b S jets,
          ‖(volume : ℂ) * (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
              (fun a => (Subtype.val : jets a.val.1 → Finset α))
              (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
            ∑ i, a i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)‖ ≤ ε ∧
          ‖(physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer grid
              (fun a => (Subtype.val : jets a.val.1 → Finset α))
              (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
            (∑ i, a i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / (volume : ℂ)‖ ≤ ε / volume := by
  intro radius C Q volume
  have hbound : 2 * (radius : ℝ) ≤ Real.exp p :=
    (idealSiteBoxRadius_buffer_le_exp α m).trans (Real.exp_le_exp.mpr hbox)
  obtain ⟨χ, hone, k, hk, hcard, a, f, ha, hf, hLf, hfsupport, herr⟩ :=
    exists_normalized_active_ideal_site_approximation (G := G) (Z := G × Option α) (B := B)
      (O := fun a : LayerSamplerAxis I n => jets a.1)
      hLayer grid (fun a => (Subtype.val : jets a.val.1 → Finset α)) δ hδ
      radius (idealSiteBoxRadius_pos α m) hε hp hbound hεp hδp
  let alternateUniverse : Finset (Finset α × LayerSamplerAxis I n → Fin k) :=
    @Finset.univ _ (@Pi.instFintype (Finset α × LayerSamplerAxis I n) (fun _ => Fin k)
      (@instDecidableEqProd (Finset α) (LayerSamplerAxis I n) inferInstance
        (fun a b => Classical.propDecidable (a = b)))
      inferInstance (fun _ => Fin.fintype k))
  have huniv : (Finset.univ : Finset (Finset α × LayerSamplerAxis I n → Fin k)) =
      alternateUniverse := by
    ext i
    simp only [alternateUniverse, Finset.mem_univ]
  have hcard' : (Fintype.card (Finset α × LayerSamplerAxis I n → Fin k) : ℝ) ≤
      Real.exp ((Fintype.card (Finset α) * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8)) := by
    simpa only [Q, Fintype.card_eq_nat_card] using hcard
  refine ⟨k, hk, hcard', a, f, ?_, hf, ?_, hfsupport, ?_⟩
  · calc
      (∑ i, ‖a i‖) = alternateUniverse.sum (fun i => ‖a i‖) := by rw [huniv]
      _ ≤ _ := ha
  · simpa only [Q] using hLf
  · intro z
    refine allocatedIdealSiteApproximation_error B U b S hR δ hδ hδ1 χ hone a f ε ?_ z
    intro v
    rw [huniv]
    exact herr v

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "invVolume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))⁻¹
local notation "radius" => idealSiteEnvelopeRadius α m

noncomputable def allocatedSiteBuffer (v : output → ℝ) : ℝ :=
  invVolume * idealSiteBuffer α m output (fun q => v q / R q.1.val.1)

noncomputable def allocatedSiteBufferLip (M : ℝ≥0) : ℝ≥0 :=
  ‖invVolume‖₊ * ((Fintype.card output * normalizedSiteCutoffBound /
    (2 * ⟨radius, (idealSiteEnvelopeRadius_pos α m).le⟩)) * M)

theorem allocatedSiteBuffer_range (hR : ∀ j, 0 < R j) (v : output → ℝ) :
    0 ≤ allocatedSiteBuffer B U b S v ∧ allocatedSiteBuffer B U b S v ≤ invVolume := by
  have hJ : 0 ≤ invVolume := inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le))
  have hχ := (idealSiteBuffer_spec α m output).2.2.1 (fun q => v q / R q.1.val.1)
  exact ⟨mul_nonneg hJ hχ.1, mul_le_of_le_one_right hJ hχ.2⟩

theorem allocatedSiteBuffer_abs_le (hR : ∀ j, 0 < R j) (v : output → ℝ) :
    |allocatedSiteBuffer B U b S v| ≤ ‖invVolume‖₊ := by
  have hJ : 0 ≤ invVolume := inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => (hR q.1.val.1).le))
  simpa only [abs_of_nonneg (allocatedSiteBuffer_range B U b S hR v).1,
    coe_nnnorm, Real.norm_of_nonneg hJ] using (allocatedSiteBuffer_range B U b S hR v).2

theorem allocatedSiteBuffer_measurable :
    Measurable (allocatedSiteBuffer (α := α) B U b S) := by
  have hs : Measurable (fun v : output → ℝ => fun q => v q / R q.1.val.1) :=
    Measurable.of_eval (fun coordinate => (measurable_pi_apply coordinate).div_const _)
  exact measurable_const.mul (((idealSiteBuffer_spec α m output).1.continuous.measurable).comp hs)

theorem allocatedSiteBuffer_lipschitz (hR : ∀ j, 0 < R j) (M : ℝ≥0)
    (hInv : ∀ j, (R j)⁻¹ ≤ M) :
    LipschitzWith (allocatedSiteBufferLip (α := α) B U b S M) (allocatedSiteBuffer (α := α) B U b S) := by
  have hs : LipschitzWith M (fun v : output → ℝ => fun q => v q / R q.1.val.1) := by
    have hc := coordinateScale_lipschitz (fun q : output => (R q.1.val.1)⁻¹)
      (fun q => (abs_of_pos (inv_pos.mpr (hR q.1.val.1))).le.trans (hInv q.1.val.1))
    simpa only [div_eq_mul_inv, mul_comm] using hc
  have hi := ((idealSiteBuffer_spec α m output).2.2.2.2.2).comp hs
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [Real.dist_eq, allocatedSiteBuffer, ← mul_sub, abs_mul]
  simpa only [allocatedSiteBufferLip, Function.comp_def, Real.dist_eq, NNReal.coe_mul,
    coe_nnnorm, Real.norm_eq_abs, mul_assoc] using
    mul_le_mul_of_nonneg_left (hi.dist_le_mul v w) (abs_nonneg invVolume)

theorem allocatedSiteBuffer_support (v : output → ℝ) (hv : allocatedSiteBuffer B U b S v ≠ 0) :
    ‖fun q : output => v q / R q.1.val.1‖ ≤ 2 * radius := by
  have hχ : idealSiteBuffer α m output (fun q => v q / R q.1.val.1) ≠ 0 :=
    (mul_ne_zero_iff.mp hv).2
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (idealSiteEnvelopeRadius_pos α m).le)).mpr
  intro q
  simpa only [Real.norm_eq_abs] using (idealSiteBuffer_spec α m output).2.2.2.2.1 _ hχ q

variable [DecidableEq α]

theorem allocatedIdealSiteEnvelope_le_buffer (hR : ∀ j, 0 < R j)
    (z : AllocatedLongJetRows B U b S jets) :
    allocatedIdealSiteEnvelope B U b S z ≤
      allocatedSiteBuffer B U b S (allocatedLongJetRealCoordinates B U b S z) := by
  by_cases hs : ∀ s a, |allocatedIdealSiteCoordinates B U b S z s a| ≤ 2 * idealSiteBoxRadius α m
  · have hnorm := allocatedIdealNormalizedJets_bound_of_sites B U b S z
      (mul_nonneg (by norm_num) (idealSiteBoxRadius_pos α m).le) hs
    have hχ : idealSiteBuffer α m output
        (fun q => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1) = 1 := by
      apply (idealSiteBuffer_spec α m output).2.2.2.1
      intro q
      simpa only [Real.norm_eq_abs, idealSiteEnvelopeRadius] using
        (norm_le_pi_norm (fun q : output => allocatedLongJetRealCoordinates B U b S z q / R q.1.val.1) q).trans hnorm
    simp only [allocatedIdealSiteEnvelope, ite_eq_left hs, allocatedSiteBuffer, hχ, mul_one, le_refl]
  · rw [allocatedIdealSiteEnvelope, ite_eq_right hs]
    exact (allocatedSiteBuffer_range B U b S hR _).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "invVolume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))⁻¹

theorem allocatedSiteBuffer_cap_le_exp {D p : ℝ} (hp : 0 ≤ p)
    (hcard : (Fintype.card output : ℝ) ≤ D)
    (hR : ∀ j, 0 ≤ R j) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) :
    (‖invVolume‖₊ : ℝ) ≤ Real.exp (D * p) :=
  (inverseProduct_norm_le_exp (fun q : output => R q.1.val.1)
    (fun q => hR q.1.val.1) (fun q => hRi q.1.val.1)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard hp))

theorem allocatedSiteBuffer_lip_le_exp {D p : ℝ} (hp : 0 ≤ p)
    (hcard : (Fintype.card output : ℝ) ≤ D)
    (hR : ∀ j, 0 ≤ R j) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) :
    (allocatedSiteBufferLip (α := α) B U b S ⟨Real.exp p, (Real.exp_pos p).le⟩ : ℝ) ≤
      Real.exp (D * p + D + (normalizedSiteCutoffBound : ℝ) + p) := by
  have hc := allocatedSiteBuffer_cap_le_exp (α := α) B U b S hp hcard hR hRi
  let radiusNN : ℝ≥0 := ⟨idealSiteEnvelopeRadius α m, (idealSiteEnvelopeRadius_pos α m).le⟩
  let cut : ℝ≥0 := Fintype.card output * normalizedSiteCutoffBound / (2 * radiusNN)
  have hl : (cut : ℝ) ≤ Real.exp (D + (normalizedSiteCutoffBound : ℝ)) :=
    idealSiteBuffer_lip_le_exp α m output hcard
  change (‖invVolume‖₊ : ℝ) * ((cut : ℝ) * Real.exp p) ≤ _
  calc
    _ ≤ Real.exp (D * p) * (Real.exp (D + (normalizedSiteCutoffBound : ℝ)) * Real.exp p) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedLongIntegralMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "reference" => allocatedLongJetReference B U b S O
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := O) a)

noncomputable def allocatedLongProfileDensity (f : (output → ℝ) → ℝ)
    (z : AllocatedLongJetRows B U b S O) : ℝ :=
  (∏ a, allocatedLongJetMask B U b S x rows modulus residue a (z a)) *
    f (allocatedLongJetRealCoordinates B U b S z) / scale

theorem allocatedLongProfileDensity_measurable (f : (output → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (allocatedLongProfileDensity B U b S x rows modulus residue f) := by
  have hm : Measurable (fun z : AllocatedLongJetRows B U b S O =>
      ∏ a, allocatedLongJetMask B U b S x rows modulus residue a (z a)) :=
    Finset.measurable_prod _ (fun a _ =>
      (allocatedLongJetMask_measurable B U b S x rows modulus residue a).comp (measurable_pi_apply a))
  exact (hm.mul (hf.comp (allocatedLongJetRealCoordinates_measurable B U b S))).div_const _

theorem allocatedLongProfileDensity_nonneg
    (f : (output → ℝ) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z)
    (z : AllocatedLongJetRows B U b S O) :
    0 ≤ allocatedLongProfileDensity B U b S x rows modulus residue f z := by
  apply div_nonneg (mul_nonneg ?_ (hf _))
    (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U b S a).le))
  apply Finset.prod_nonneg
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact zero_le_one
  · exact hm j _

theorem allocatedLongProfileDensity_ne_zero
    (f : (output → ℝ) → ℝ) (z : AllocatedLongJetRows B U b S O)
    (hz : allocatedLongProfileDensity B U b S x rows modulus residue f z ≠ 0) :
    f (allocatedLongJetRealCoordinates B U b S z) ≠ 0 := by
  intro he
  apply hz
  simp only [allocatedLongProfileDensity, he, mul_zero, zero_div]

theorem allocatedLongProfileDensity_integrable
    (f : (output → ℝ) → ℝ) (hf : Measurable f)
    {T C Cf : ℝ} (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
    (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hb : ∀ v, |f v| ≤ Cf)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ C) :
    Integrable (allocatedLongProfileDensity B U b S x rows modulus residue f) reference :=
  (allocatedLongMaskedProfile_integrable B U b S x rows modulus residue
    f hf hT hs hC hCf hb hm).div_const _

theorem allocatedLongProfileDensity_proxy [Fintype α] [∀ j, DecidableEq (O j)]
    (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U b S))
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (z : AllocatedLongJetRows B U b S O) :
    allocatedLongProfileDensity B U b S x rows modulus residue
      (allocatedContinuousLongJetProxy B U b S x u rows s hA) z =
      allocatedLongJetProxy B U b S x u rows s hA modulus residue z / scale := by
  rw [allocatedLongJetProxy_continuous]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "reference" => allocatedLongJetReference B U b S O
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := O) a)

theorem allocatedLongProfileDensity_integral_abs_bound
    (f : (output → ℝ) → ℝ) (hf : Measurable f)
    {T C Cf : ℝ} (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
    (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hb : ∀ v, |f v| ≤ Cf)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ C) :
    (∫ z, |allocatedLongProfileDensity B U b S x rows modulus residue f z| ∂reference) ≤
      (C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
        (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
  let A : ℝ := C ^ Fintype.card (LayerSamplerAxis I n) * Cf
  let box := allocatedLongJetBox B U b S O T
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) hCf
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have hbox : MeasurableSet box := allocatedLongJetBox_measurable B U b S O T
  have hi := allocatedLongProfileDensity_integrable B U b S x rows modulus residue
    f hf hT hs hC hCf hb hm
  have hmajor : Integrable (box.indicator (fun _ : AllocatedLongJetRows B U b S O => A / scale)) reference :=
    (integrableOn_const (allocatedLongJetBox_measure_lt_top B U b S O T).ne).integrable_indicator hbox
  have hbound (z : AllocatedLongJetRows B U b S O) :
      |allocatedLongProfileDensity B U b S x rows modulus residue f z| ≤
        box.indicator (fun _ => A / scale) z := by
    by_cases hz : z ∈ box
    · rw [Set.indicator_of_mem hz, allocatedLongProfileDensity, abs_div, abs_of_pos hscale, abs_mul]
      apply div_le_div_of_nonneg_right _ hscale.le
      exact (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right
          (allocatedLongJetMask_product_bound B U b S x rows modulus residue hC hm z) hCf)
    · rw [Set.indicator_of_notMem hz, allocatedLongProfileDensity,
        allocatedLongProfile_zero_off_box B U b S f hT hs z hz, mul_zero, zero_div, abs_zero]
  calc
    _ ≤ ∫ z, box.indicator (fun _ => A / scale) z ∂reference := integral_mono hi.abs hmajor hbound
    _ = (A / scale) * (reference).real box := by
      rw [integral_indicator hbox, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (A / scale) * ((2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) * scale) :=
      mul_le_mul_of_nonneg_left (allocatedLongJetBox_measure_bound B U b S O hT) (div_nonneg hA hscale.le)
    _ = _ := by dsimp only [A]; field_simp [hscale.ne']

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "invVolume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))⁻¹
local notation "radius" => idealSiteEnvelopeRadius α m

local notation "volume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)
local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset α))

variable (x : G → IntegerScalarCubeBox α S.value) (modulus : ℕ)

noncomputable def allocatedSiteTermDensity
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (z : AllocatedLongJetRows B U b S jets) : ℂ :=
  ((∏ a, allocatedLongJetMask B U b S x jetRows modulus residue a (z a) : ℝ) : ℂ) *
    ((∏ s, f s (allocatedIdealSiteCoordinates B U b S z s)) / ((volume : ℝ) : ℂ)) / ((scale : ℝ) : ℂ)

theorem allocatedSiteTermDensity_sum
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {T : Type*} [Fintype T] (c : T → ℂ)
    (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (z : AllocatedLongJetRows B U b S jets) :
    (∑ i, c i * allocatedSiteTermDensity B U b S x modulus residue (f i) z) =
      ((∏ a, allocatedLongJetMask B U b S x jetRows modulus residue a (z a) : ℝ) : ℂ) *
        ((∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / ((volume : ℝ) : ℂ)) / ((scale : ℝ) : ℂ) := by
  simp only [allocatedSiteTermDensity, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem allocatedSiteTermDensity_error
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (hR : ∀ j, 0 < R j) (ideal : (output → ℝ) → ℝ)
    {T : Type*} [Fintype T] (c : T → ℂ)
    (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ z : AllocatedLongJetRows B U b S jets,
      ‖(ideal (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
        (∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / ((volume : ℝ) : ℂ)‖ ≤
        ε * allocatedIdealSiteEnvelope B U b S z)
    (z : AllocatedLongJetRows B U b S jets) :
    ‖(allocatedLongProfileDensity B U b S x jetRows modulus residue ideal z : ℂ) -
      ∑ i, c i * allocatedSiteTermDensity B U b S x modulus residue (f i) z‖ ≤
      ε * |allocatedLongProfileDensity B U b S x jetRows modulus residue
        (allocatedSiteBuffer B U b S) z| := by
  let mask : ℝ := ∏ a, allocatedLongJetMask B U b S x jetRows modulus residue a (z a)
  have hfactor : (allocatedLongProfileDensity B U b S x jetRows modulus residue ideal z : ℂ) -
      ∑ i, c i * allocatedSiteTermDensity B U b S x modulus residue (f i) z =
      ((mask : ℂ) / ((scale : ℝ) : ℂ)) *
        ((ideal (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
          (∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / ((volume : ℝ) : ℂ)) := by
    rw [allocatedSiteTermDensity_sum]
    simp only [allocatedLongProfileDensity, Complex.ofReal_div, Complex.ofReal_mul, mask]
    ring
  rw [hfactor, norm_mul, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (|mask| / |scale|) * (ε * allocatedIdealSiteEnvelope B U b S z) :=
      mul_le_mul_of_nonneg_left (he z) (div_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (|mask| / |scale|) *
        (ε * allocatedSiteBuffer B U b S (allocatedLongJetRealCoordinates B U b S z)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (allocatedIdealSiteEnvelope_le_buffer B U b S hR z) hε)
        (div_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      simp only [allocatedLongProfileDensity, abs_div, abs_mul,
        abs_of_nonneg (allocatedSiteBuffer_range B U b S hR _).1, mask]
      ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

theorem allocatedUnmaskedLongProfile_probability_mass
    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, O a.val.1) → ℝ) → ℝ)
    (K Ro : ℝ≥0) (hf : LipschitzWith K f) (hf0 : ∀ v, 0 ≤ f v)
    (hfi : Integrable f) (hmass : (∫ v, f v) = 1)
    (hs : ∀ v, (Ro : ℝ) < ‖v‖ → f v = 0) {Cf : ℝ} (hfb : ∀ v, |f v| ≤ Cf)
    {mesh : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (herror : mixedOutputGridAllowance (allocatedLongIntegerSelect B U b S (O := O)) Ro K * mesh ≤ 1) :
    Integrable (allocatedUnmaskedLongProfileDensity B U b S f) (allocatedLongJetReference B U b S O) ∧
      (∫ z, |allocatedUnmaskedLongProfileDensity B U b S f z| ∂allocatedLongJetReference B U b S O) ≤ 2 := by
  have hi := allocatedUnmaskedLongProfileDensity_integrable B U b S f hf.continuous.measurable
    Ro.coe_nonneg hs hfb
  have hfg : Integrable (fun v => f v - (0 : ℝ)) := by simpa only [sub_zero] using hfi
  have hint : (∫ v, |f v - (0 : ℝ)|) ≤ 1 := by
    simp only [sub_zero, abs_of_nonneg (hf0 _)]
    exact hmass.le
  have hbound := allocatedUnmaskedLongProfile_l1 B U b S f (fun _ => 0) Ro
    hf (LipschitzWith.const 0) hs (fun _ _ => rfl) hfb (fun _ => (show |(0 : ℝ)| ≤ 0 by norm_num))
    hfg hint hmesh0 hmesh1 hmesh
  have hscale : 0 < ∏ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
      allocatedLongJetOutputScale B U b S (O := O) a :=
    Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have heq : (fun z => allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - 0|) z) =
      (fun z => |allocatedUnmaskedLongProfileDensity B U b S f z|) := by
    funext z
    simp only [allocatedUnmaskedLongProfileDensity, sub_zero, abs_div, abs_of_pos hscale]
  rw [heq] at hbound
  refine ⟨hi, hbound.trans ?_⟩
  simp only [NNReal.coe_zero, add_zero]
  have h := herror
  dsimp only [mixedOutputGridAllowance] at h
  nlinarith only [h]

variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

theorem allocatedLongProfileDensity_integral_mass
    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, O a.val.1) → ℝ) → ℝ)
    (hf : Measurable f)
    (hi : Integrable (allocatedUnmaskedLongProfileDensity B U b S f) (allocatedLongJetReference B U b S O))
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ C) :
    Integrable (allocatedLongProfileDensity B U b S x rows modulus residue f) (allocatedLongJetReference B U b S O) ∧
      (∫ z, |allocatedLongProfileDensity B U b S x rows modulus residue f z| ∂allocatedLongJetReference B U b S O) ≤
        C ^ Fintype.card (LayerSamplerAxis I n) *
          (∫ z, |allocatedUnmaskedLongProfileDensity B U b S f z| ∂allocatedLongJetReference B U b S O) := by
  have hpoint (z : AllocatedLongJetRows B U b S O) :
      |allocatedLongProfileDensity B U b S x rows modulus residue f z| ≤
        C ^ Fintype.card (LayerSamplerAxis I n) * |allocatedUnmaskedLongProfileDensity B U b S f z| := by
    rw [allocatedLongProfileDensity, allocatedUnmaskedLongProfileDensity, mul_div_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (allocatedLongJetMask_product_bound B U b S x rows modulus residue hC hm z) (abs_nonneg _)
  have hmajor := hi.abs.const_mul (C ^ Fintype.card (LayerSamplerAxis I n))
  have him : Integrable (allocatedLongProfileDensity B U b S x rows modulus residue f)
      (allocatedLongJetReference B U b S O) := by
    apply hmajor.mono' (allocatedLongProfileDensity_measurable B U b S x rows modulus residue f hf).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hpoint z)
  refine ⟨him, (integral_mono him.abs hmajor hpoint).trans_eq ?_⟩
  exact integral_const_mul _ _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCoveredSiteExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d Ω

include hΩ in
omit [∀ j, Fintype (O j)] in
theorem mixedCoveredJet_restrictedDensity_eq (f : MixedCoveredJetSource I O E n d → ℝ) :
    restrictedChartDensity chart region 1 f =
      restrictedChartDensity (coveredJetChart U b hb bW d) (coveredJetSourceRegion U b d Ω) 1
        (fun z => f ((mixedCoveredJetEquiv U o d).symm z)) := by
  symm
  apply restrictedChartDensity_eq_of_values chart region
    (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)
  · intro z hz
    rw [mixedCoveredJetChart, restrictedChartDensity_apply _ _ _ _
      (coveredJetChart_injOn U b hb bW d Ω hΩ) hz, one_mul]
    exact congrArg f ((mixedCoveredJetEquiv U o d).symm_apply_apply z)
  · intro y hy
    apply restrictedChartDensity_zero
    rwa [← mixedCoveredJetChart_image U o b hb bW d Ω]

include hΩm hΩ in
theorem mixedCoveredJet_restrictedDensity_measurable
    (f : MixedCoveredJetSource I O E n d → ℝ) (hf : Measurable f) :
    Measurable (restrictedChartDensity chart region 1 f) := by
  rw [mixedCoveredJet_restrictedDensity_eq U o b hb bW d Ω hΩ]
  exact restrictedChartDensity_measurable _ (coveredJetChart_embedding U b hb bW d Ω hΩm hΩ)
    1 _ (hf.comp (mixedCoveredJetEquiv U o d).symm.measurable)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d Ω

include hΩ

omit [∀ j, Fintype (O j)] in
theorem mixedCoveredJet_restrictedComplexDensity_eq (f : MixedCoveredJetSource I O E n d → ℂ) :
    restrictedComplexChartDensity chart region 1 f =
      restrictedComplexChartDensity (coveredJetChart U b hb bW d) (coveredJetSourceRegion U b d Ω) 1
        (fun z => f ((mixedCoveredJetEquiv U o d).symm z)) := by
  funext y
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [restrictedComplexChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) hz]
    change _ = restrictedComplexChartDensity (coveredJetChart U b hb bW d)
      (coveredJetSourceRegion U b d Ω) 1 _
      (coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d z))
    rw [restrictedComplexChartDensity_apply _ _ _ _
      (coveredJetChart_injOn U b hb bW d Ω hΩ) hz]
    exact congrArg (fun w => (1 : ℂ) * f w) ((mixedCoveredJetEquiv U o d).symm_apply_apply z).symm
  · rw [restrictedComplexChartDensity_zero _ _ _ _ hy]
    symm
    apply restrictedComplexChartDensity_zero
    rwa [← mixedCoveredJetChart_image U o b hb bW d Ω]

theorem mixedCoveredJet_restrictedComplexDensity_measurable
    (hΩm : ∀ j t, MeasurableSet (Ω j t))
    (f : MixedCoveredJetSource I O E n d → ℂ) (hf : Measurable f) :
    Measurable (restrictedComplexChartDensity chart region 1 f) := by
  rw [mixedCoveredJet_restrictedComplexDensity_eq U o b hb bW d Ω hΩ]
  exact restrictedComplexChartDensity_measurable _ _
    (coveredJetChart_embedding U b hb bW d Ω hΩm hΩ) 1 _
    (hf.comp (mixedCoveredJetEquiv U o d).symm.measurable)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d Ω
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) d

include hΩm hΩ in
theorem mixedCoveredJet_normalized_complex_integral
    (f : MixedCoveredJetSource I O E n d → ℝ) (hfm : Measurable f)
    (hf0 : ∀ z, 0 ≤ f z) (hfs : ∀ z ∉ region, f z = 0)
    (φ : EuclideanJetLayers U O → ℂ) (hφ : Measurable φ) :
    (∫ z, (f z : ℂ) * φ (chart z) ∂raw) =
      ∫ y, (restrictedChartDensity chart region 1
        (fun z => f z / coveredJetArrayScale (O := O) U) y : ℂ) * φ y ∂haar := by
  let ρ := restrictedChartDensity chart region 1
    (fun z => f z / coveredJetArrayScale (O := O) U)
  have hρm : Measurable ρ :=
    mixedCoveredJet_restrictedDensity_measurable U o b hb bW d Ω hΩm hΩ _ (hfm.div_const _)
  have hρ0 : ∀ y, 0 ≤ ρ y := by
    intro y
    by_cases hy : y ∈ chart '' region
    · obtain ⟨z, hz, rfl⟩ := hy
      dsimp only [ρ]
      rw [restrictedChartDensity_apply _ _ _ _
        (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) hz, one_mul]
      exact div_nonneg (hf0 z) (coveredJetArrayScale_pos U).le
    · exact (restrictedChartDensity_zero chart region 1 _ hy).ge
  have hi : Set.indicator region f = f := by
    funext z
    by_cases hz : z ∈ region
    · exact Set.indicator_of_mem hz f
    · rw [Set.indicator_of_notMem hz, hfs z hz]
  have hlaw := mixedCoveredJet_normalized_density_law U o b hb bW d ν Ω hΩm hΩ f
  rw [hi] at hlaw
  have hchart : Measurable chart :=
    (coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := O) (B := E) (n := n) U o d)
  rw [← realDensityMeasure_integral_complex raw f hfm hf0,
    ← integral_map hchart.aemeasurable hφ.aestronglyMeasurable, hlaw]
  exact realDensityMeasure_integral_complex haar ρ hρm hρ0 φ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory _root_.Set _root_.OAI.Set
open scoped Classical

theorem restrictedComplexChartDensity_weighted_integral_of_map
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (q : X → Y) (hq : Measurable q) (S : Set X) (hS : MeasurableSet S)
    (hinj : Set.InjOn q S) (himage : MeasurableSet (q '' S))
    (μ : Measure X) (ν : Measure Y)
    (hmap : Measure.map q (μ.restrict S) = ν.restrict (q '' S))
    (f : X → ℂ) (test : Y → ℂ)
    (hm : Measurable (fun y => restrictedComplexChartDensity q S 1 f y * test y)) :
    (∫ y, restrictedComplexChartDensity q S 1 f y * test y ∂ν) =
      ∫ x in S, f x * test (q x) ∂μ := by
  let F := fun y => restrictedComplexChartDensity q S 1 f y * test y
  have hind : (q '' S).indicator F = F := by
    funext y
    by_cases hy : y ∈ q '' S
    · exact indicator_of_mem hy F
    · simp only [indicator_of_notMem hy, F,
        restrictedComplexChartDensity_zero q S 1 f hy, zero_mul]
  calc
    _ = ∫ y in q '' S, F y ∂ν := by rw [← integral_indicator himage, hind]
    _ = ∫ x in S, F (q x) ∂μ := by
      rw [← hmap, integral_map_of_stronglyMeasurable hq hm.stronglyMeasurable]
    _ = _ := by
      apply setIntegral_congr_fun hS
      intro x hx
      simp only [F, restrictedComplexChartDensity_apply q S 1 f hinj hx,
        Complex.ofReal_one, one_mul]

namespace VectorPolynomial

open Module Submodule

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d Ω
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) d

include hΩm hΩ

theorem mixedCoveredJet_reference_map :
    Measure.map chart ((coveredJetArrayReference U d).restrict region) =
      (haar).restrict (chart '' region) := by
  let e := mixedCoveredJetEquiv (O := O) (B := E) (n := n) U o d
  have hp := mixedCoveredJetEquiv_measurePreserving (O := O) (B := E) (n := n) U o d
  have he : Measure.map e ((coveredJetArrayReference U d).restrict region) =
      (coveredJetReference U d).restrict (coveredJetSourceRegion U b d Ω) := by
    rw [← hp.map_eq, e.restrict_map]
    rfl
  change Measure.map (coveredJetChart U b hb bW d ∘ e) _ = _
  rw [← Measure.map_map (coveredJetChart_continuous (O := O) U b hb bW d).measurable
    e.measurable, he, coveredJetChart_reference_map U b hb bW d ν Ω hΩm hΩ,
    mixedCoveredJetChart_image U o b hb bW d Ω]

theorem mixedCoveredJet_weighted_complex_integral
    (f : MixedCoveredJetSource I O E n d → ℂ) (hf : Measurable f)
    (test : EuclideanJetLayers U O → ℂ) (htest : Measurable test) :
    (∫ y, restrictedComplexChartDensity chart region 1 f y * test y ∂haar) =
      (coveredJetArrayScale (O := O) U : ℂ) *
        ∫ z in region, f z * test (chart z) ∂raw := by
  have hq : Measurable chart :=
    (coveredJetChart_continuous (O := O) U b hb bW d).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := O) (B := E) (n := n) U o d)
  have hS : MeasurableSet region :=
    (coveredJetSourceRegion_measurable U b d Ω hΩm).preimage
      (mixedCoveredJetCoordinates_measurable (O := O) (B := E) (n := n) U o d)
  have himage : MeasurableSet (chart '' region) := by
    rw [mixedCoveredJetChart_image U o b hb bW d Ω]
    have h := (coveredJetChart_embedding U b hb bW d Ω hΩm hΩ).measurableSet_range
    have he : Set.range (fun x : coveredJetSourceRegion U b d Ω =>
        coveredJetChart U b hb bW d x.val) =
        coveredJetChart U b hb bW d '' coveredJetSourceRegion U b d Ω := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rwa [he] at h
  rw [restrictedComplexChartDensity_weighted_integral_of_map chart hq region hS
    (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) himage
    (coveredJetArrayReference U d) haar
    (mixedCoveredJet_reference_map U o b hb bW d ν Ω hΩm hΩ) f test
    ((mixedCoveredJet_restrictedComplexDensity_measurable U o b hb bW d Ω hΩ hΩm f hf).mul htest)]
  rw [coveredJetArrayReference_eq_real_smul, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (coveredJetArrayScale_pos (O := O) U).le]
  rfl

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

theorem allocatedGridJetDensity_measurable :
    Measurable (allocatedGridJetDensity B U b hR hσ S x u v rows) := by
  have hr (a : {a // grid a}) : Measurable (allocatedGridJetFactor B U b hR hσ S x u v rows a) := by
    rcases a with ⟨⟨j, i | i⟩, ha⟩
    · exact False.elim ha
    · change Measurable (fun z : O j → ℤ =>
        (integerMatrixImagePMF (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
          (allocatedLayerIntegerPMFs B U b hR hσ S j i) z).toReal)
      exact measurable_of_countable _
  exact Finset.measurable_prod _ (fun a _ => (hr a).comp (measurable_pi_apply a))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d Ω

noncomputable def allocatedCoveredProfileDensity (f : AllocatedLongJetRows B U b S O → ℝ) :
    EuclideanJetLayers U O → ℝ :=
  restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Q n d =>
    allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 * f ((split z.1).2))

variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "profile" => allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d Ω

include hΩ in
omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCoveredProfileDensity_sub (f g : AllocatedLongJetRows B U b S O → ℝ) :
    (fun y => profile f y - profile g y) = profile (fun z => f z - g z) := by
  unfold allocatedCoveredProfileDensity
  rw [restrictedChartDensity_sub _ _ (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)]
  congr 1
  funext z
  exact (mul_sub _ _ _).symm

include hΩm hΩ in
omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCoveredProfileDensity_measurable
    (f : AllocatedLongJetRows B U b S O → ℝ) (hf : Measurable f) : Measurable (profile f) := by
  apply mixedCoveredJet_restrictedDensity_measurable U o b hb bW d Ω hΩm hΩ
  have hs : Measurable (fun z : MixedCoveredJetSource I O Q n d => split z.1) :=
    (split).measurable.comp measurable_fst
  have hd : Measurable (coefficientDeckJetDensity root dirs rows d : (∀ j, O j → Q j → ZMod d) → ℝ) :=
    measurable_of_finite _
  change Measurable (fun z : MixedCoveredJetSource I O Q n d =>
    (allocatedGridJetDensity B U b hR hσ S x u v rows ((split z.1).1) *
      coefficientDeckJetDensity root dirs rows d z.2 / coveredJetArrayScale (O := O) U) * f ((split z.1).2))
  exact (((allocatedGridJetDensity_measurable B U b hR hσ S x u v rows).comp
    (measurable_fst.comp hs)).mul (hd.comp measurable_snd)).div_const _ |>.mul (hf.comp (measurable_snd.comp hs))

variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "reference" => allocatedLongJetReference B U b S O

include hΩm hΩ in
theorem allocatedCoveredProfileDensity_lintegral_abs
    (f : AllocatedLongJetRows B U b S O → ℝ) (hf : Integrable f reference) :
    (∫⁻ y, ENNReal.ofReal |profile f y| ∂haar) ≤ ENNReal.ofReal (∫ z, |f z| ∂reference) := by
  let μf := allocatedFrozenJetReference B U b S O
  let μd := (PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure
  let μraw := (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod μd
  let fg := allocatedGridJetDensity B U b hR hσ S x u v rows
  let fd : (∀ j, O j → Q j → ZMod d) → ℝ := coefficientDeckJetDensity root dirs rows d
  let e := MeasurableEquiv.prodCongr split (MeasurableEquiv.refl (∀ j, O j → Q j → ZMod d))
  let F := fun z : (AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O) ×
      (∀ j, O j → Q j → ZMod d) => fg z.1.1 * |f z.1.2| * fd z.2
  have hfg : Integrable fg μf ∧ (∫ z, fg z ∂μf) = 1 :=
    allocatedGridJetDensity_probability_data B U b S O hR hσ x u v rows
  have hfg0 (z) : 0 ≤ fg z := (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows z).1
  let : IsProbabilityMeasure (realDensityMeasure μd fd) := coefficientDeckJetDensity_probability _ _ rows d
  have hfd := boundedDensity_mass μd fd (measurable_of_finite _) (coefficientDeckJetDensity_nonneg _ _ rows d)
    (coefficientDeckJetDensity_le_card _ _ rows d)
  have hFi : Integrable F ((μf.prod reference).prod μd) := (hfg.1.mul_prod hf.abs).mul_prod hfd.1
  have hF0 (z) : 0 ≤ F z := mul_nonneg (mul_nonneg (hfg0 _) (abs_nonneg _))
    (coefficientDeckJetDensity_nonneg _ _ rows d _)
  have hFm : (∫ z, F z ∂(μf.prod reference).prod μd) = ∫ z, |f z| ∂reference := by
    dsimp only [F]
    rw [integral_prod_mul (μ := μf.prod reference) (ν := μd)
      (fun z : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O => fg z.1 * |f z.2|) fd,
      integral_prod_mul (μ := μf) (ν := reference) fg (fun z => |f z|), hfg.2, hfd.2, one_mul, mul_one]
  have he : MeasurePreserving e μraw ((μf.prod reference).prod μd) :=
    (coefficientJetAxisSplit_measurePreserving O I n grid).prod (MeasurePreserving.id μd)
  have hident : (fun z : MixedCoveredJetSource I O Q n d =>
      |allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 * f ((split z.1).2)|) =
      (fun z => F (e z) / coveredJetArrayScale (O := O) U) := by
    funext z
    change |(fg ((split z.1).1) * fd z.2 / coveredJetArrayScale (O := O) U) * f ((split z.1).2)| =
      (fg ((split z.1).1) * |f ((split z.1).2)| * fd z.2) / coveredJetArrayScale (O := O) U
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (hfg0 _),
      abs_of_nonneg (coefficientDeckJetDensity_nonneg _ _ rows d _), abs_of_pos (coveredJetArrayScale_pos U)]
    ring
  have ha := restrictedChartDensity_abs chart region
    (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)
    (fun z : MixedCoveredJetSource I O Q n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 * f ((split z.1).2))
  calc
    _ = ∫⁻ y, ENNReal.ofReal (restrictedChartDensity chart region 1
        (fun z => F (e z) / coveredJetArrayScale (O := O) U) y) ∂haar := by
      apply lintegral_congr
      intro y
      change ENNReal.ofReal |restrictedChartDensity chart region 1 _ y| = _
      rw [congrFun ha y, hident]
    _ = ∫⁻ z in region, ENNReal.ofReal (F (e z)) ∂μraw :=
      mixedCoveredJet_normalized_lintegral U o b hb bW d ν Ω hΩm hΩ (fun z => F (e z))
    _ ≤ ∫⁻ z, ENNReal.ofReal (F (e z)) ∂μraw := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z, ENNReal.ofReal (F z) ∂(μf.prod reference).prod μd :=
      he.lintegral_comp_emb e.measurableEmbedding (fun z => ENNReal.ofReal (F z))
    _ = ENNReal.ofReal (∫ z, |f z| ∂reference) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0), hFm]

include hΩm hΩ in
theorem allocatedCoveredProfileDensity_integrable
    (f : AllocatedLongJetRows B U b S O → ℝ) (hfm : Measurable f) (hf : Integrable f reference) :
    Integrable (profile f) haar := by
  refine ⟨(allocatedCoveredProfileDensity_measurable B U b hR hσ S x u v rows hb o bW d Ω hΩm hΩ f hfm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using
    (allocatedCoveredProfileDensity_lintegral_abs B U b hR hσ S x u v rows hb o bW d Ω hΩm hΩ ν f hf).trans_lt
      ENNReal.ofReal_lt_top

include hΩm hΩ in
theorem allocatedCoveredProfileDensity_integral_abs
    (f : AllocatedLongJetRows B U b S O → ℝ) (hfm : Measurable f) (hf : Integrable f reference) :
    (∫ y, |profile f y| ∂haar) ≤ ∫ z, |f z| ∂reference := by
  have hi := allocatedCoveredProfileDensity_integrable B U b hR hσ S x u v rows hb o bW d Ω hΩm hΩ ν f hfm hf
  have h := allocatedCoveredProfileDensity_lintegral_abs B U b hR hσ S x u v rows hb o bW d Ω hΩm hΩ ν f hf
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (Filter.Eventually.of_forall (fun y => abs_nonneg (profile f y)))] at h
  have hleft : 0 ≤ ∫ y, |profile f y| ∂haar := integral_nonneg (fun y => abs_nonneg _)
  have hright : 0 ≤ ∫ z, |f z| ∂reference := integral_nonneg (fun z => abs_nonneg _)
  simpa only [ENNReal.toReal_ofReal hleft, ENNReal.toReal_ofReal hright] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

include hΩm hΩ in
theorem allocatedCoveredProfileDensity_l1
    (f g : AllocatedLongJetRows B U b S O → ℝ) (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f reference) (hg : Integrable g reference) :
    (∫ y, |profile f y - profile g y| ∂haar) ≤ ∫ z, |f z - g z| ∂reference := by
  have h := allocatedCoveredProfileDensity_integral_abs B U b hR hσ S x u v rows hb o bW d Ω hΩm hΩ ν
    (fun z => f z - g z) (hfm.sub hgm) (hf.sub hg)
  rw [← allocatedCoveredProfileDensity_sub B U b hR hσ S x u v rows hb o bW d Ω hΩ] at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d Ω

noncomputable def allocatedCoveredComplexProfileDensity
    (f : AllocatedLongJetRows B U b S O → ℂ) : EuclideanJetLayers U O → ℂ :=
  restrictedComplexChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Q n d =>
    (allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 : ℂ) * f ((split z.1).2))

variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

include hΩ in
omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCoveredComplexProfileDensity_real
    (f : AllocatedLongJetRows B U b S O → ℝ) (y : EuclideanJetLayers U O) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d Ω (fun z => (f z : ℂ)) y =
      (allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d Ω f y : ℂ) := by
  unfold allocatedCoveredComplexProfileDensity allocatedCoveredProfileDensity
  simp only [← Complex.ofReal_mul]
  exact restrictedComplexChartDensity_real chart region 1
    (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) _ y

include hΩ in
omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCoveredComplexProfileDensity_sum {T : Type*} [Fintype T]
    (a : T → ℂ) (f : T → AllocatedLongJetRows B U b S O → ℂ) (y : EuclideanJetLayers U O) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d Ω
      (fun z => ∑ i, a i * f i z) y =
      ∑ i, a i * allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d Ω (f i) y := by
  unfold allocatedCoveredComplexProfileDensity
  have hfun : (fun z : MixedCoveredJetSource I O Q n d =>
      (allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 : ℂ) *
        ∑ i, a i * f i ((split z.1).2)) =
      fun z => ∑ i, a i * ((allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 : ℂ) *
        f i ((split z.1).2)) := by
    funext z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfun]
  exact restrictedComplexChartDensity_sum chart region 1
    (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) a _ y

include hΩ in
theorem allocatedCoveredComplexProfileDensity_pointwise_error
    (f g : AllocatedLongJetRows B U b S O → ℂ)
    (envelope : AllocatedLongJetRows B U b S O → ℝ) (ε : ℝ)
    (he : ∀ z, ‖f z - g z‖ ≤ ε * envelope z) (y : EuclideanJetLayers U O) :
    ‖allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d Ω f y -
      allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d Ω g y‖ ≤
      ε * allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d Ω envelope y := by
  unfold allocatedCoveredComplexProfileDensity allocatedCoveredProfileDensity
  have h := restrictedComplexChartDensity_pointwise_error chart region 1
    (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)
    (fun z : MixedCoveredJetSource I O Q n d =>
      (allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 : ℂ) * f ((split z.1).2))
    (fun z : MixedCoveredJetSource I O Q n d =>
      (allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 : ℂ) * g ((split z.1).2))
    (fun z : MixedCoveredJetSource I O Q n d =>
      allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 * envelope ((split z.1).2)) ε
    (fun z _ => ?_) y
  · simpa only [abs_one] using h
  · have hnonneg := allocatedCoveredFixedFactor_nonneg B U b hR hσ S x u v rows Q d z.1 z.2
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact (mul_le_mul_of_nonneg_left (he _) hnonneg).trans_eq (by ring)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d Ω
local notation "profile" => allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d Ω

include hΩ in
theorem allocatedCoveredProfileDensity_abs_mono
    (f g : AllocatedLongJetRows B U b S O → ℝ) (hfg : ∀ z, |f z| ≤ |g z|)
    (y : EuclideanJetLayers U O) : |profile f y| ≤ |profile g y| := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    simp only [allocatedCoveredProfileDensity,
      restrictedChartDensity_apply _ _ _ _ (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) hz,
      one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hfg _) (abs_nonneg _)
  · simp only [allocatedCoveredProfileDensity, restrictedChartDensity_zero _ _ _ _ hy, abs_zero, le_refl]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d Ω

variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "profile" => allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d Ω

include hΩ in
omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCoveredProfileDensity_zero (y : EuclideanJetLayers U O) :
    profile (fun _ => 0) y = 0 := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    simp only [allocatedCoveredProfileDensity,
      restrictedChartDensity_apply _ _ _ _ (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) hz,
      mul_zero]
  · exact restrictedChartDensity_zero _ _ _ _ hy

include hΩ in
theorem allocatedCoveredProfileDensity_abs (f : AllocatedLongJetRows B U b S O → ℝ)
    (y : EuclideanJetLayers U O) :
    |profile f y| = profile (fun z => |f z|) y := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    simp only [allocatedCoveredProfileDensity,
      restrictedChartDensity_apply _ _ _ _ (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ) hz,
      one_mul, abs_mul,
      abs_of_nonneg (allocatedCoveredFixedFactor_nonneg B U b hR hσ S x u v rows Q d z.1 z.2)]
  · simp only [allocatedCoveredProfileDensity, restrictedChartDensity_zero _ _ _ _ hy, abs_zero]

include hΩ in
theorem allocatedCoveredComplexProfileDensity_pointwise_abs_error
    (f g : AllocatedLongJetRows B U b S O → ℂ)
    (envelope : AllocatedLongJetRows B U b S O → ℝ) (ε : ℝ)
    (he : ∀ z, ‖f z - g z‖ ≤ ε * |envelope z|) (y : EuclideanJetLayers U O) :
    ‖allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d Ω f y -
      allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d Ω g y‖ ≤
      ε * |profile envelope y| := by
  have h := allocatedCoveredComplexProfileDensity_pointwise_error B U b hR hσ S x u v rows hb o bW d Ω hΩ
    f g (fun z => |envelope z|) ε he y
  rw [← allocatedCoveredProfileDensity_abs B U b hR hσ S x u v rows hb o bW d Ω hΩ envelope y] at h
  exact h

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "volume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))
local notation "region" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))
local notation "realProfile" => allocatedCoveredProfileDensity B U b hR hσ S x u v jetRows hb o bW d region
local notation "complexProfile" => allocatedCoveredComplexProfileDensity B U b hR hσ S x u v jetRows hb o bW d region

variable (modulus : ℕ)

theorem allocatedCoveredSiteTermDensity_error
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (ideal : (output → ℝ) → ℝ)
    {T : Type*} [Fintype T] (c : T → ℂ)
    (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ z : AllocatedLongJetRows B U b S jets,
      ‖(ideal (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
        (∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / ((volume : ℝ) : ℂ)‖ ≤
        ε * allocatedIdealSiteEnvelope B U b S z)
    (y : EuclideanJetLayers U jets) :
    ‖(realProfile (allocatedLongProfileDensity B U b S x jetRows modulus residue ideal) y : ℂ) -
      ∑ i, c i * complexProfile (allocatedSiteTermDensity B U b S x modulus residue (f i)) y‖ ≤
      ε * |realProfile (allocatedLongProfileDensity B U b S x jetRows modulus residue
        (allocatedSiteBuffer B U b S)) y| := by
  have h := allocatedCoveredComplexProfileDensity_pointwise_abs_error B U b hR hσ S x u v jetRows hb o bW d
    region (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    (fun z => (allocatedLongProfileDensity B U b S x jetRows modulus residue ideal z : ℂ))
    (fun z => ∑ i, c i * allocatedSiteTermDensity B U b S x modulus residue (f i) z)
    (allocatedLongProfileDensity B U b S x jetRows modulus residue (allocatedSiteBuffer B U b S)) ε
    (allocatedSiteTermDensity_error B U b S x modulus residue hR ideal c f hε he) y
  rw [allocatedCoveredComplexProfileDensity_real B U b hR hσ S x u v jetRows hb o bW d region
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)),
    allocatedCoveredComplexProfileDensity_sum B U b hR hσ S x u v jetRows hb o bW d region
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))] at h
  exact h

theorem allocatedCoveredIdealSiteApproximation_error
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {T : Type*} [Fintype T] (c : T → ℂ)
    (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hsupport : ∀ i s w, (∃ a, 2 * idealSiteBoxRadius α m < |w a|) → f i s w = 0)
    (he : ∀ z : AllocatedLongJetRows B U b S jets,
      ‖(physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) (layerSamplerDegree I n) grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α))
          (fun a => R a.1) (fun a => hR a.1) δ (allocatedLongJetRealCoordinates B U b S z) : ℂ) -
        (∑ i, c i * ∏ s, f i s (allocatedIdealSiteCoordinates B U b S z s)) / ((volume : ℝ) : ℂ)‖ ≤
        ε / volume)
    (y : EuclideanJetLayers U jets) :
    ‖(realProfile (allocatedLongProfileDensity B U b S x jetRows modulus residue
        (physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) (layerSamplerDegree I n) grid
          (fun a => (Subtype.val : jets a.val.1 → Finset α))
          (fun a => R a.1) (fun a => hR a.1) δ)) y : ℂ) -
      ∑ i, c i * complexProfile (allocatedSiteTermDensity B U b S x modulus residue (f i)) y‖ ≤
      ε * |realProfile (allocatedLongProfileDensity B U b S x jetRows modulus residue
        (allocatedSiteBuffer B U b S)) y| := by
  exact allocatedCoveredSiteTermDensity_error B U b hR hσ S x u v hb o bW d modulus residue _ c f hε
    (allocatedIdealSiteApproximation_envelope B U b S hR δ hδ hδ1 c f ε hsupport he) y

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProfileErrorMajorant
noncomputable section
namespace OAI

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
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

noncomputable def allocatedProfileMajorantRawDensity (A : ℝ≥0) (f g : (output → ℝ) → ℝ)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) : ℝ :=
  allocatedGridJetDensity B U b hR hσ S x u v rows (fun a => coefficientJetAxisEquiv O I n z a.val) *
    ((A : ℝ) * |f (allocatedLongJetRealCoordinates B U b S (fun a => coefficientJetAxisEquiv O I n z a.val)) -
      g (allocatedLongJetRealCoordinates B U b S (fun a => coefficientJetAxisEquiv O I n z a.val))| / scale) *
    smallBoxCutoff (mixedJetAmbientPoint U b o z)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem allocatedProfileErrorAmbientKernel_point (A : ℝ≥0) (f g : (output → ℝ) → ℝ)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    allocatedProfileErrorAmbientKernel B U b S o hR hσ x u v rows A f g (mixedJetAmbientPoint U b o z) =
      allocatedProfileMajorantRawDensity B U b S o hR hσ x u v rows A f g z /
        coveredJetArrayScale (O := O) U := by
  rw [allocatedProfileErrorAmbientKernel, allocatedErrorAmbientKernel_mixed_point,
    allocatedLongAmbientCoordinates_point]
  unfold allocatedMajorantRawDensity allocatedProfileMajorantRawDensity
  simp only [NNReal.coe_one, one_mul]
  ring

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeSmallBox (J j))
local notation "quarter" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))

theorem allocatedProfileErrorMajorant_chart (A : ℝ≥0) (f g : (output → ℝ) → ℝ) :
    allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d =
      restrictedChartDensity chart region 1 (fun z =>
        allocatedProfileMajorantRawDensity B U b S o hR hσ x u v rows A f g z.1 /
          coveredJetArrayScale (O := O) U) := by
  apply restrictedChartDensity_eq_of_values chart region
    (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Subset.rfl))
  · intro z hz
    change allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g
      (coveredJetAmbientTorus U d (chart z)) = _
    rw [coveredJetAmbientTorus_chart, allocatedProfileErrorTorusKernel,
      smallBoxTorusKernel_local _ (allocatedProfileErrorAmbientKernel_support B U b S o hR hσ x u v rows A f g)]
    · exact allocatedProfileErrorAmbientKernel_point B U b S o hR hσ x u v rows A f g z.1
    · intro a
      exact (hz a.1 (mem_univ _) a.2.1 (mem_univ _)).1 a.2.2
  · intro y hy
    by_contra h
    obtain ⟨z, hz, hzn⟩ := smallBoxTorusKernel_recover
      (allocatedProfileErrorAmbientKernel B U b S o hR hσ x u v rows A f g)
      (coveredJetAmbientTorus U d y) h
    exact hy (coveredJetAmbientTorus_smallBox_mem_chart U b hb o bW d y z hz
      (allocatedProfileErrorAmbientKernel_support B U b S o hR hσ x u v rows A f g z hzn))

include hb bW in
theorem allocatedProfileErrorMajorant_nonneg (A : ℝ≥0) (f g : (output → ℝ) → ℝ)
    (y : EuclideanJetLayers U O) :
    0 ≤ allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d y := by
  rw [allocatedProfileErrorMajorant_chart B U b S o hR hσ x u v rows hb bW d]
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [restrictedChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o b hb bW d _ (fun _ _ => Subset.rfl)) hz, one_mul]
    apply div_nonneg _ (coveredJetArrayScale_pos U).le
    unfold allocatedProfileMajorantRawDensity
    exact mul_nonneg (mul_nonneg (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows _).1
      (div_nonneg (mul_nonneg A.coe_nonneg (abs_nonneg _))
        (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U b S a).le))))
      (smallBoxCutoff_range _).1
  · rw [restrictedChartDensity_zero _ _ _ _ hy]

theorem allocatedProfileDifference_le_majorant
    (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (A : ℝ≥0)
    (hA : ∀ (z : AllocatedLongJetRows B U b S O) (r : ∀ j, O j → Q j → ZMod d),
      |∏ a, allocatedLongJetMask B U b S x rows modulus residue a (z a)| *
        coefficientDeckJetDensity root dirs rows d r ≤ A)
    (f g : (output → ℝ) → ℝ) (y : EuclideanJetLayers U O) :
    |allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x rows modulus residue f) y -
      allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x rows modulus residue g) y| ≤
      allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d y := by
  by_cases hy : y ∈ chart '' quarter
  · obtain ⟨z, hz, rfl⟩ := hy
    have hquarter : ∀ a, |mixedJetAmbientPoint U b o z.1 a| ≤ 1 / 4 := by
      intro a
      exact (hz a.1 (mem_univ _) a.2.1 (mem_univ _)).1 a.2.2
    have hinj := mixedCoveredJetChart_injOn (O := O) U o b hb bW d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    simp only [allocatedCoveredProfileDensity, restrictedChartDensity_apply _ _ 1 _ hinj hz, one_mul]
    change _ ≤ allocatedProfileErrorTorusKernel B U b S o hR hσ x u v rows A f g
      (coveredJetAmbientTorus U d (chart z))
    rw [coveredJetAmbientTorus_chart, allocatedProfileErrorTorusKernel,
      smallBoxTorusKernel_local _ (allocatedProfileErrorAmbientKernel_support B U b S o hR hσ x u v rows A f g)
        _ (fun a => lt_of_le_of_lt (hquarter a) (by norm_num)),
      allocatedProfileErrorAmbientKernel_point, allocatedProfileMajorantRawDensity,
      smallBoxCutoff_one _ hquarter, mul_one]
    have hs : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
    have hc := coveredJetArrayScale_pos (O := O) U
    have hfac := allocatedCoveredFixedFactor_nonneg B U b hR hσ S x u v rows Q d z.1 z.2
    unfold allocatedLongProfileDensity
    rw [← mul_sub, ← sub_div, ← mul_sub, abs_mul, abs_div, abs_mul,
      abs_of_nonneg hfac, abs_of_pos hs]
    calc
      _ = allocatedGridJetDensity B U b hR hσ S x u v rows
            (fun a => coefficientJetAxisEquiv O I n z.1 a.val) *
          ((|∏ a, allocatedLongJetMask B U b S x rows modulus residue a
              (coefficientJetAxisEquiv O I n z.1 a.val)| * coefficientDeckJetDensity root dirs rows d z.2) *
            |f (allocatedLongJetRealCoordinates B U b S (fun a => coefficientJetAxisEquiv O I n z.1 a.val)) -
              g (allocatedLongJetRealCoordinates B U b S (fun a => coefficientJetAxisEquiv O I n z.1 a.val))| / scale) /
          coveredJetArrayScale (O := O) U := by
        unfold allocatedCoveredFixedFactor
        rw [show ((coefficientJetAxisSplit O I n grid) z.1).2 =
          (fun a : {a // ¬grid a} => coefficientJetAxisEquiv O I n z.1 a.val) from rfl]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hA _ _) (abs_nonneg _)) hs.le)
          (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows _).1) hc.le
  · simp only [allocatedCoveredProfileDensity, restrictedChartDensity_zero _ _ 1 _ hy, sub_self, abs_zero]
    exact allocatedProfileErrorMajorant_nonneg B U b S o hR hσ x u v rows hb bW d A f g y

theorem allocatedProfileDifference_le_period_majorant
    (period : ℕ) [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (C : ℝ≥0) (hC : 1 ≤ (C : ℝ))
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ C)
    (f g : (output → ℝ) → ℝ) (y : EuclideanJetLayers U O) :
    |allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x rows modulus residue f) y -
      allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x rows modulus residue g) y| ≤
      allocatedProfileErrorMajorant B U b S o hR hσ x u v rows
        (Real.toNNReal (coefficientDeckPeriodCap O Q period) * C ^ Fintype.card (LayerSamplerAxis I n))
        f g d y := by
  apply allocatedProfileDifference_le_majorant B U b S o hR hσ x u v rows hb bW d modulus residue _ ?_ f g y
  intro z r
  have hp (j) : integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).mulVecLin.range := by
    rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j]
    exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u v rows j)
  have hd := coefficientDeckJetDensity_period_bound root dirs rows d period hp r
  have hmask := allocatedLongJetMask_product_bound B U b S x rows modulus residue hC hm z
  simp only [NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg O Q period)]
  exact (mul_le_mul hmask hd (coefficientDeckJetDensity_nonneg root dirs rows d r)
    (pow_nonneg C.coe_nonneg _)).trans_eq (mul_comm _ _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedProfileErrorSampledMass
noncomputable section
namespace OAI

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
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)
local notation "region" => mixedCoveredJetRegion (O := O) (E := Q) U o b d
  (fun j _ => standardLatticeSmallBox (J j))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "reference" => allocatedLongJetReference B U b S O

include hb bW

theorem allocatedProfileErrorMajorant_lintegral_mass (A : ℝ≥0) (f g : (output → ℝ) → ℝ)
    (hi : Integrable (allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|)) reference) :
    (∫⁻ y, ENNReal.ofReal (allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d y) ∂haar) ≤
      ENNReal.ofReal ((A : ℝ) * ∫ z,
        allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|) z ∂reference) := by
  let μf := allocatedFrozenJetReference B U b S O
  let μd := (PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure
  let μraw := (Measure.pi (fun j => mixedArrayReference (I j) (Fin (n j)) (O j))).prod μd
  let fg := allocatedGridJetDensity B U b hR hσ S x u v rows
  let k := fun z => (A : ℝ) * allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|) z
  let e := MeasurableEquiv.prodCongr split (MeasurableEquiv.refl (∀ j, O j → Q j → ZMod d))
  let F := fun z : (AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O) ×
      (∀ j, O j → Q j → ZMod d) => fg z.1.1 * k z.1.2 * (1 : ℝ)
  have hfg : Integrable fg μf ∧ (∫ z, fg z ∂μf) = 1 :=
    allocatedGridJetDensity_probability_data B U b S O hR hσ x u v rows
  have hfg0 (z) : 0 ≤ fg z := (allocatedGridJetDensity_mem_Icc B U b hR hσ S x u v rows z).1
  have hk0 (z) : 0 ≤ k z := mul_nonneg A.coe_nonneg
    (div_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U b S a).le)))
  have hki : Integrable k reference := hi.const_mul A
  have hFi : Integrable F ((μf.prod reference).prod μd) := (hfg.1.mul_prod hki).mul_prod (integrable_const 1)
  have hF0 (z) : 0 ≤ F z := mul_nonneg (mul_nonneg (hfg0 _) (hk0 _)) zero_le_one
  have hone : (∫ _ : (∀ j, O j → Q j → ZMod d), (1 : ℝ) ∂μd) = 1 := by simp
  have hFm : (∫ z, F z ∂(μf.prod reference).prod μd) = (A : ℝ) * ∫ z,
      allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|) z ∂reference := by
    dsimp only [F]
    rw [integral_prod_mul (μ := μf.prod reference) (ν := μd)
      (fun z : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O => fg z.1 * k z.2)
      (fun _ : (∀ j, O j → Q j → ZMod d) => (1 : ℝ)),
      hone, integral_prod_mul (μ := μf) (ν := reference) fg k, hfg.2, one_mul, mul_one]
    exact integral_const_mul _ _
  have he : MeasurePreserving e μraw ((μf.prod reference).prod μd) :=
    (coefficientJetAxisSplit_measurePreserving O I n grid).prod (MeasurePreserving.id μd)
  rw [allocatedProfileErrorMajorant_chart B U b S o hR hσ x u v rows hb bW d]
  rw [mixedCoveredJet_normalized_lintegral U o b hb bW d ν _
    (fun j _ => (standardLatticeSmallBox_isOpen (J j)).measurableSet) (fun _ _ => Subset.rfl)]
  calc
    _ ≤ ∫⁻ z in region, ENNReal.ofReal (F (e z)) ∂μraw := by
      apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      change fg ((split z.1).1) * ((A : ℝ) *
          |f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) -
            g (allocatedLongJetRealCoordinates B U b S ((split z.1).2))| / scale) *
          smallBoxCutoff (mixedJetAmbientPoint U b o z.1) ≤
        fg ((split z.1).1) * k ((split z.1).2) * 1
      calc
        _ = fg ((split z.1).1) * k ((split z.1).2) *
            smallBoxCutoff (mixedJetAmbientPoint U b o z.1) := by
          dsimp only [k, allocatedUnmaskedLongProfileDensity]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (smallBoxCutoff_range _).2
          (mul_nonneg (hfg0 _) (hk0 _))
    _ ≤ ∫⁻ z, ENNReal.ofReal (F (e z)) ∂μraw := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z, ENNReal.ofReal (F z) ∂(μf.prod reference).prod μd :=
      he.lintegral_comp_emb e.measurableEmbedding (fun z => ENNReal.ofReal (F z))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0), hFm]

theorem allocatedProfileErrorMajorant_integrable_mass (A : ℝ≥0) (f g : (output → ℝ) → ℝ)
    (hi : Integrable (allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|)) reference)
    {Cf Cg Kf Kg : ℝ≥0} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfb : ∀ z, |f z| ≤ Cf) (hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    Integrable (allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d) haar ∧
    (∫ y, allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d y ∂haar) ≤
      (A : ℝ) * ∫ z, allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|) z ∂reference := by
  let majorant := allocatedProfileErrorMajorant B U b S o hR hσ x u v rows A f g d
  have hp := allocatedProfileErrorTorusKernel_bounds B U b S o hR hσ x u v rows A f g hf hg hfb hgb C V hC hV
  have hm0 (y) : 0 ≤ majorant y := (hp.1 (coveredJetAmbientTorus U d y)).1
  have hmc : Continuous majorant := hp.2.continuous.comp (coveredJetAmbientTorus_continuous U d)
  have hmi : Integrable majorant haar := by
    apply (integrable_const (allocatedProfileErrorCap B U b S (O := O) A Cf Cg V : ℝ)).mono'
      hmc.measurable.aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_of_nonneg (hm0 y)]
    exact (hp.1 (coveredJetAmbientTorus U d y)).2
  refine ⟨hmi, ?_⟩
  have hmass := allocatedProfileErrorMajorant_lintegral_mass B U b S o hR hσ x u v rows hb bW d ν A f g hi
  change (∫⁻ y, ENNReal.ofReal (majorant y) ∂haar) ≤ _ at hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hmi (Filter.Eventually.of_forall hm0)] at hmass
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hmass
  exact mul_nonneg A.coe_nonneg (integral_nonneg (fun z => div_nonneg (abs_nonneg _)
    (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U b S a).le))))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_profile_error_sampled_mass (m q : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d]
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin q)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin q) × X → ℝ) (_hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR₀ : ∀ j, 0 < R₀ j) (hσ : ∀ j, 0 < σ j)
    {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
      (allocatedPrincipalSides B U b S))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
      (allocatedPrincipalSides B U b S))
    (rows : ∀ j : Fin m, BoundedBooleanJet (Fin q) (j.val + 1) → Finset α)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (_hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (_bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (A : ℝ≥0)
    (f g : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
      BoundedBooleanJet (Fin q) ((Sigma.fst (Subtype.val a)).val + 1)) → ℝ) → ℝ)
    {Cf Cg Kf Kg : ℝ≥0} (_hf : LipschitzWith Kf f) (_hg : LipschitzWith Kg g)
    (_hfb : ∀ z, |f z| ≤ Cf) (_hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ L : ℝ} (_hδ : 0 < δ) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J) : ℝ) ≤ L)
    (_hδL : δ⁻¹ ≤ Real.exp L),
    let O := fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)
    (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedProfileErrorCap B U b S (O := O) A Cf Cg V ≤ Real.exp P →
    Integrable (allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|))
      (allocatedLongJetReference B U b S O) →
    ∀ M : ℝ,
    (A : ℝ) * (∫ z, allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|) z
      ∂allocatedLongJetReference B U b S O) ≤ M →
    let majorant := allocatedProfileErrorMajorant B U b S o hR₀ hσ x u v rows A f g d
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => majorant (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε ∧
      ∀ error : EuclideanJetLayers U O → ℝ, (∀ y, error y ≤ majorant y) →
      selectedResidueDensityMass stride cells W
        (fun z => error (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε := by
  obtain ⟨K, hK, htest⟩ := exists_physical_jet_integral_comparison m q
  refine ⟨K, hK, ?_⟩
  intro X _ _ J _ P hP hn hdim U _ _ _ μ _ _ ν _ _ p hp hm d _ stride hs R S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth
    G _ I _ n B _ b R₀ σ S o hR₀ hσ α _ x u v rows _ hb Q _ bW
    A f g Cf Cg Kf Kg hf hg hfb hgb C V hC hV δ L hδ hL hamb hδL O
    hLip hfreqP hcoeffP hi M hM majorant
  obtain ⟨F, inst, frequency, c, _hcard, hfreq, hsum, happrox⟩ :=
    exists_allocated_profile_error_standard_fourier B U b S o hR₀ hσ x u v rows 1 A f g
      hf hg hfb hgb C V hC hV hδ hL hamb hLip hδL
  let _ : Fintype F := inst
  simp only [Nat.cast_one, mul_one] at hfreq
  let majorant₁ := allocatedProfileErrorMajorant B U b S o hR₀ hσ x u v rows A f g 1
  have hmass := allocatedProfileErrorMajorant_integrable_mass B U b S o hR₀ hσ x u v rows
    hb bW 1 ν A f g hi hf hg hfb hgb C V hC hV
  obtain ⟨hZ, hclose⟩ := htest hP hn hdim U μ ν (by positivity) hfreqP frequency hfreq c
    (by positivity) hcoeffP hsum p hp hm 1 Nat.zero_lt_one (by simpa only [Nat.cast_one] using Real.one_le_exp hP) stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth majorant₁ hmass.1 hδ.le happrox
  have hbound : selectedResidueDensityMass stride cells W
      (fun z => majorant (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε := by
    have he := (abs_le.mp hclose).2
    have hm' : (∫ y, majorant₁ y ∂(Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))) ≤ M :=
      hmass.2.trans hM
    dsimp only [majorant]
    simp_rw [allocatedProfileErrorMajorant_sample B U b S o hR₀ hσ x u v rows A f g d p hm]
    change selectedResidueDensityMass stride cells W
      (fun z => majorant₁ (physicalCubeEuclideanSample U 1 p hm (standardPhysicalCubeOutput z))) ≤ _
    linarith
  refine ⟨hZ, hbound, ?_⟩
  intro error herr
  exact (selectedResidueDensityMass_mono stride cells W hW hZ (fun z => herr _)).trans hbound

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedWeightedProfileError
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_weighted_profile_error (m q : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {Ksp : Type*} [Fintype Ksp]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d]
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ N x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) N R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (root : Ksp → ℤ) (D : Matrix (Fin q) Ksp ℤ) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option Ksp) X stride))
    (W₀ : Option Ksp × X → ℝ) (_hW₀ : ∀ z, 0 < W₀ z)
    (_hZ₀ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W₀ z)
    (H T : X → ℝ) (_hH : ∀ x, 0 < H x) (_hT : ∀ x, 0 < T x)
    {Wsp Lsp : ℝ} (_hLsp : 0 < Lsp) (_hsc : ∀ x, H x = (1 + Wsp) * T x)
    (_hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
    (_hwidth : ∀ x, ρ * N x ≤ 20 * (stride x : ℝ) * H x)
    (_hprofile : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
    (ψ : (X → (Unit ⊕ Fin q) → ℤ) → ℂ) {Cψ : ℝ} (_hCψ : 0 ≤ Cψ)
    (_hψ : ∀ w ∈ spatialWindow H 4, ‖ψ w‖ ≤ Cψ)
    (test : (X → (Unit ⊕ Fin q) → ℤ) → ℂ) (_htest : ∀ w, ‖test w‖ ≤ 1)
    {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR₀ : ∀ j, 0 < R₀ j) (hσ : ∀ j, 0 < σ j)
    {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
      (allocatedPrincipalSides B U b S))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
      (allocatedPrincipalSides B U b S))
    (rows : ∀ j : Fin m, BoundedBooleanJet (Fin q) (j.val + 1) → Finset α)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (period : ℕ) [NeZero period]
    (_hperiod : ∀ j, integerScalarLattice (BoundedBooleanJet (Fin q) (j.val + 1)) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (modulus : ℕ)
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet (Fin q) (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (Cm : ℝ≥0) (_hCm : 1 ≤ (Cm : ℝ))
    (_hmasks : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ Cm)
    (f g : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
      BoundedBooleanJet (Fin q) ((Sigma.fst (Subtype.val a)).val + 1)) → ℝ) → ℝ)
    {Cf Cg Kf Kg : ℝ≥0} (_hf : LipschitzWith Kf f) (_hg : LipschitzWith Kg g)
    (_hfb : ∀ z, |f z| ≤ Cf) (_hgb : ∀ z, |g z| ≤ Cg)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ L : ℝ} (_hδ : 0 < δ) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J) : ℝ) ≤ L)
    (_hδL : δ⁻¹ ≤ Real.exp L),
    let O := fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q period) * Cm ^ Fintype.card (LayerSamplerAxis I n)
    (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedProfileErrorCap B U b S (O := O) A Cf Cg V ≤ Real.exp P →
    Integrable (allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|))
      (allocatedLongJetReference B U b S O) →
    ∀ M : ℝ,
    (A : ℝ) * (∫ z, allocatedUnmaskedLongProfileDensity B U b S (fun v => |f v - g v|) z
      ∂allocatedLongJetReference B U b S O) ≤ M →
    let covered := fun profile => allocatedCoveredProfileDensity B U b hR₀ hσ S x u v rows hb o bW d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
      (allocatedLongProfileDensity B U b S x rows modulus residue profile)
    let error := fun y => |covered f y - covered g y|
    let volumeFactor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) *
      (((1 + Wsp) / Lsp) ^ q) ^ Fintype.card X
    let scale := ∏ x, ∏ i, physicalSpatialOutputScale (Fin q) (H x) (T x) Lsp i
    let window := spatialWindow H 4
    let reconstruct := fun a : cells => physicalResidueReconstruction root D base
      (boundedColumnResidueRepresentative stride a.val) stride
    (∑ t : cells × window,
      ‖(selectedResidueCellWeight stride cells W₀ t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val)‖ *
          error (physicalCubeEuclideanSample U d p hm (reconstruct t.1 t.2.val))) ≤
      Cψ * (volumeFactor * (M + 2 * δ + ε)) := by
  obtain ⟨K, hK, hsample⟩ := exists_allocated_profile_error_sampled_mass m q
  refine ⟨K, hK, ?_⟩
  intro X _ _ Ksp _ J _ P hP hn hdim U _ _ _ μ _ _ ν _ _ p hp hm d _ stride hs R S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize hrank hR root D base cells W₀ hW₀ hZ₀
    H T hH hT Wsp Lsp hLsp hsc hrows hwidth hprofile ψ Cψ hCψ hψ test htest
    G _ I _ n B _ b R₀ σ S o hR₀ hσ α _ x u v rows _ hb Q _ bW period _ hperiod
    modulus residue Cm hCm hmasks f g Cf Cg Kf Kg hf hg hfb hgb C V hC hV δ L hδ hL hamb hδL
    O A hLip hfreqP hcoeffP hi M hMass covered error volumeFactor scale window reconstruct
  let majorant := allocatedProfileErrorMajorant B U b S o hR₀ hσ x u v rows A f g d
  let p₀ := fun j => translate (fun x => (base x : ℝ)) (p j)
  have hp₀ (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (p₀ j) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
  have hm₀ (j e) : coefficients (p₀ j) e ∈ U j :=
    coefficients_translate_mem (U j) (fun x => (base x : ℝ)) (p j) (hm j) e
  have hrank₀ (j) : HasLayerSamplingRank (j.val + 1) N R (U j) (p₀ j) :=
    (hasLayerSamplingRank_translate_iff _ _ N R (U j) (p j) (hp j)).mpr (hrank j)
  let V₁ := referenceJetEnvelopeWidths (q := q) stride H
  have hV₁ := referenceJetEnvelopeWidths_pos (q := q) stride hs H hH
  have hg0 (y) : 0 ≤ majorant y :=
    ((allocatedProfileErrorTorusKernel_bounds B U b S o hR₀ hσ x u v rows A f g hf hg hfb hgb C V hC hV).1
      (coveredJetAmbientTorus U d y)).1
  have hscale : 0 < scale := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin q) (hH x) (hT x) hLsp i))
  have hmass (a : cells) :
      (∑ w ∈ window, majorant (physicalCubeEuclideanSample U d p hm (reconstruct a w))) ≤
        (volumeFactor * (M + 2 * δ + ε)) * scale := by
    let r := boundedColumnResidueRepresentative stride a.val
    let target := columnResiduePattern stride
      (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 r))
    obtain ⟨hZ, hmean, _⟩ := hsample hP hn hdim U μ ν p₀ hp₀ hm₀ d stride hs
      hS hSP hρ hε hρP hεP hstride N hsize hrank₀ hR
      {target} (Finset.singleton_nonempty _) V₁ hV₁ (fun z => hwidth z.2)
      B b S o hR₀ hσ x u v rows hb bW A f g hf hg hfb hgb C V hC hV hδ hL hamb hδL
      hLip hfreqP hcoeffP hi M hMass
    let sampleTest := fun w => majorant (physicalCubeEuclideanSample U d p₀ hm₀ w)
    have hraw := physicalReconstruction_sum_le_sampled_mass stride hs root D a.val
      H hH hrows hprofile sampleTest (fun _ => hg0 _) hZ
    have hvol : ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
        (∏ i, residueProfileWidth stride V₁ i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) = volumeFactor * scale :=
      referenceJetEnvelope_anisotropic_volume stride hs H T hLsp.ne' hsc
    have hvol0 : 0 ≤ (3 / 2 : ℝ) ^ Fintype.card (Option (Fin q) × X) *
        (∏ i, residueProfileWidth stride V₁ i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X) := by
      exact div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
        (Finset.prod_nonneg (fun i _ => (residueProfileWidth_pos stride V₁ hs hV₁ i).le)))
        (pow_pos smoothProbabilityProfile_pos_zero _).le
    have hfinal := hraw.trans (mul_le_mul_of_nonneg_left hmean hvol0)
    rw [hvol] at hfinal
    dsimp only [sampleTest, p₀] at hfinal
    simp_rw [physicalCubeEuclideanSample_translate U d p hm base,
      ← physicalResidueReconstruction_translate root D base] at hfinal
    change (∑ w ∈ window, majorant (physicalCubeEuclideanSample U d p hm (reconstruct a w))) ≤
      (volumeFactor * scale) * (M + 2 * δ + ε) at hfinal
    exact hfinal.trans_eq (by ring)
  have hdom (y) : error y ≤ majorant y :=
    allocatedProfileDifference_le_period_majorant B U b S o hR₀ hσ x u v rows hb bW d
      period hperiod modulus residue Cm hCm hmasks f g y
  calc
    _ ≤ ∑ t : cells × window,
        ‖(selectedResidueCellWeight stride cells W₀ t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
          test (reconstruct t.1 t.2.val)‖ *
            majorant (physicalCubeEuclideanSample U d p hm (reconstruct t.1 t.2.val)) :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hdom _) (norm_nonneg _))
    _ ≤ _ := selectedResidue_coefficient_tail_of_window_mass stride cells W₀ hW₀ hZ₀ window ψ
      (fun a w => test (reconstruct a w))
      (fun a w => majorant (physicalCubeEuclideanSample U d p hm (reconstruct a w)))
      hscale hCψ hψ (fun a w => htest _) (fun a w => hg0 _) hmass

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedSiteBufferFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators NNReal

def allocatedSiteBufferInput {A : Type*} [Semiring A] (m : ℕ) (D p g s c : A) : A :=
  D + p + g + (layerTailDegree m + 1 : ℕ) * s + D * p + (D * p + D + c + p) + 4

theorem allocatedSiteBufferInput_bounds (m : ℕ) {D p g s c : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hg : 0 ≤ g) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    let T := allocatedSiteBufferInput m D p g s c
    0 ≤ T ∧ D ≤ T ∧ p ≤ T ∧ g ≤ T ∧ (layerTailDegree m + 1 : ℕ) * s ≤ T ∧
      D * p ≤ T ∧ D * p + D + c + p ≤ T ∧ 4 ≤ T := by
  have hprod : 0 ≤ D * p := mul_nonneg hD hp
  have hscale : 0 ≤ (layerTailDegree m + 1 : ℕ) * s := mul_nonneg (Nat.cast_nonneg _) hs
  dsimp only [allocatedSiteBufferInput]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "invVolume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))⁻¹

theorem allocatedSiteBuffer_fourier_budget {D p g s : ℝ}
    (h : AllocatedComparisonDimensions (G := G) B α jets D)
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hs : 0 ≤ s)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D)
    (hR : ∀ j, 0 ≤ R j) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    (A : ℝ≥0) (hA : (A : ℝ) ≤ Real.exp g)
    (hS : (S.value : ℝ) ≤ Real.exp s)
    (C V : Fin m → ℝ≥0) (hC : ∀ j, (C j : ℝ) ≤ Real.exp p) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p) :
    let cap : ℝ≥0 := ‖invVolume‖₊
    let lip := allocatedSiteBufferLip (α := α) B U b S ⟨Real.exp p, (Real.exp_pos p).le⟩
    let T := allocatedSiteBufferInput m D p g s (normalizedSiteCutoffBound : ℝ)
    let L := allocatedProfileFourierInput T
    let Q := allocatedProfileFourierOutput T
    0 ≤ L ∧ 4 ≤ Q ∧ p ≤ Q ∧ D ≤ Q ∧ (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ L ∧
      (1 / 4 : ℝ)⁻¹ ≤ Real.exp L ∧
      (allocatedProfileErrorLip B U b S (O := jets) A cap 0 lip 0 C V : ℝ) ≤ Real.exp L ∧
      Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp Q ∧
      Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedProfileErrorCap B U b S (O := jets) A cap 0 V ≤ Real.exp Q := by
  dsimp only
  obtain ⟨hT, hDT, hpT, hgT, hsT, hcapT, hlipT, h4T⟩ :=
    allocatedSiteBufferInput_bounds m h.nonneg hp hg hs normalizedSiteCutoffBound.coe_nonneg
  have hcap := allocatedSiteBuffer_cap_le_exp (α := α) B U b S hp (h.active_outputs B _) hR hRi
  have hlip := allocatedSiteBuffer_lip_le_exp (α := α) B U b S hp (h.active_outputs B _) hR hRi
  have hscale : (S.value : ℝ) ^ (layerTailDegree m + 1) ≤
      Real.exp (allocatedSiteBufferInput m D p g s (normalizedSiteCutoffBound : ℝ)) := by
    calc
      _ ≤ (Real.exp s) ^ (layerTailDegree m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hS _
      _ = Real.exp ((layerTailDegree m + 1 : ℕ) * s) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsT
  have hquarter : (1 / 4 : ℝ)⁻¹ ≤
      Real.exp (allocatedSiteBufferInput m D p g s (normalizedSiteCutoffBound : ℝ)) := by
    norm_num
    linarith [Real.add_one_le_exp (allocatedSiteBufferInput m D p g s (normalizedSiteCutoffBound : ℝ))]
  obtain ⟨hL, hTQ, hamb, hδ, hLip, hfreq, hcoeff⟩ :=
    allocatedProfileError_fourier_budget (O := jets) B U b S A ‖invVolume‖₊ 0
      (allocatedSiteBufferLip (α := α) B U b S ⟨Real.exp p, (Real.exp_pos p).le⟩) 0 C V hT
      (h.degree.trans hDT) (h.axes.trans hDT) (h.outputs.trans hDT)
      (fun j => (h.rows j).trans hDT) (fun j => (hJ j).trans hDT)
      (hA.trans (Real.exp_le_exp.mpr hgT)) hscale
      (fun j => (hC j).trans (Real.exp_le_exp.mpr hpT))
      (fun j => (hV j).trans (Real.exp_le_exp.mpr hpT))
      (hcap.trans (Real.exp_le_exp.mpr hcapT)) (by exact (Real.exp_pos _).le)
      (hlip.trans (Real.exp_le_exp.mpr hlipT)) (by exact (Real.exp_pos _).le) hquarter
  exact ⟨hL, h4T.trans hTQ, hpT.trans hTQ, hDT.trans hTQ, hamb, hδ, hLip, hfreq, hcoeff⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedSiteEnvelopeMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

local notation "radius" => idealSiteEnvelopeRadius α m
local notation "reference" => allocatedLongJetReference B U b S jets
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)

theorem allocatedIdealSiteEnvelope_integrable (hR : ∀ j, 0 < R j) :
    Integrable (allocatedIdealSiteEnvelope (α := α) B U b S) reference := by
  let box := allocatedPhysicalLongJetBox B U b S jets radius
  let Jv : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
  have hg : Integrable (box.indicator (fun _ => Jv⁻¹)) reference :=
    (integrableOn_const (allocatedPhysicalLongJetBox_measure_lt_top B U b S jets radius).ne).integrable_indicator
      (allocatedPhysicalLongJetBox_measurable B U b S jets radius)
  apply hg.mono' (allocatedIdealSiteEnvelope_measurable B U b S).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (allocatedIdealSiteEnvelope_nonneg B U b S hR z)]
  exact allocatedIdealSiteEnvelope_le_box B U b S hR z

theorem allocatedIdealSiteEnvelope_integral_le (hR : ∀ j, 0 < R j)
    (hσ1 : ∀ j, σ j ≤ 1) :
    (∫ z, allocatedIdealSiteEnvelope (α := α) B U b S z ∂reference) ≤
      (2 * radius + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) * scale := by
  let box := allocatedPhysicalLongJetBox B U b S jets radius
  let Jv : ℝ := ∏ q : (Σ a : {a // ¬grid a}, jets a.val.1), R q.1.val.1
  have hJv : 0 < Jv := Finset.prod_pos (fun q _ => hR q.1.val.1)
  have hbox := allocatedPhysicalLongJetBox_measurable B U b S jets radius
  have hg : Integrable (box.indicator (fun _ => Jv⁻¹)) reference :=
    (integrableOn_const (allocatedPhysicalLongJetBox_measure_lt_top B U b S jets radius).ne).integrable_indicator hbox
  have hrad : 0 ≤ radius := (idealSiteEnvelopeRadius_pos α m).le
  calc
    _ ≤ ∫ z, box.indicator (fun _ => Jv⁻¹) z ∂reference :=
      integral_mono (allocatedIdealSiteEnvelope_integrable B U b S hR) hg
        (allocatedIdealSiteEnvelope_le_box B U b S hR)
    _ = Jv⁻¹ * (reference).real box := by
      rw [integral_indicator hbox, setIntegral_const, smul_eq_mul]
      ring
    _ ≤ Jv⁻¹ * ((2 * radius + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) * Jv * scale) :=
      mul_le_mul_of_nonneg_left
        (allocatedPhysicalLongJetBox_measure_bound B U b S jets hR hσ1 hrad) (inv_nonneg.mpr hJv.le)
    _ = _ := by field_simp [hJv.ne']

theorem allocatedIdealSiteEnvelope_normalized_integral_le (hR : ∀ j, 0 < R j)
    (hσ1 : ∀ j, σ j ≤ 1) :
    (∫ z, allocatedIdealSiteEnvelope (α := α) B U b S z / scale ∂reference) ≤
      (2 * radius + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) := by
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  rw [integral_div]
  exact (div_le_iff₀ hscale).mpr (allocatedIdealSiteEnvelope_integral_le B U b S hR hσ1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MixedCoveredAbsoluteMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical

variable {m : ℕ} {I O J E : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d Ω
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := O) (E := E) (n := n) d

include hΩm hΩ

theorem mixedCoveredJet_normalized_lintegral_abs
    (f : MixedCoveredJetSource I O E n d → ℝ) :
    (∫⁻ y, ENNReal.ofReal |restrictedChartDensity chart region 1
      (fun z => f z / coveredJetArrayScale (O := O) U) y| ∂haar) =
      ∫⁻ z in region, ENNReal.ofReal |f z| ∂raw := by
  have ha := restrictedChartDensity_abs chart region
    (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)
    (fun z => f z / coveredJetArrayScale (O := O) U)
  simp_rw [abs_div, abs_of_pos (coveredJetArrayScale_pos U)] at ha
  calc
    _ = ∫⁻ y, ENNReal.ofReal (restrictedChartDensity chart region 1
        (fun z => |f z| / coveredJetArrayScale (O := O) U) y) ∂haar :=
      lintegral_congr (fun y => congrArg ENNReal.ofReal (congrFun ha y))
    _ = _ := mixedCoveredJet_normalized_lintegral U o b hb bW d ν Ω hΩm hΩ (fun z => |f z|)

theorem mixedCoveredJet_normalized_lintegral_abs_le
    (f : MixedCoveredJetSource I O E n d → ℝ) :
    (∫⁻ y, ENNReal.ofReal |restrictedChartDensity chart region 1
      (fun z => f z / coveredJetArrayScale (O := O) U) y| ∂haar) ≤
      ∫⁻ z, ENNReal.ofReal |f z| ∂raw := by
  rw [mixedCoveredJet_normalized_lintegral_abs U o b hb bW d ν Ω hΩm hΩ]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem mixedCoveredJet_normalized_integrable
    (f : MixedCoveredJetSource I O E n d → ℝ) (hfm : Measurable f) (hfi : Integrable f raw) :
    Integrable (restrictedChartDensity chart region 1
      (fun z => f z / coveredJetArrayScale (O := O) U)) haar := by
  refine ⟨(mixedCoveredJet_restrictedDensity_measurable U o b hb bW d Ω hΩm hΩ _
    (hfm.div_const _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hf : (∫⁻ z, ENNReal.ofReal |f z| ∂raw) < ⊤ := by
    simpa only [Real.norm_eq_abs] using ((hasFiniteIntegral_iff_norm f).mp hfi.hasFiniteIntegral)
  simpa only [Real.norm_eq_abs] using
    (mixedCoveredJet_normalized_lintegral_abs_le U o b hb bW d ν Ω hΩm hΩ f).trans_lt hf

theorem mixedCoveredJet_normalized_integral_abs_le
    (f : MixedCoveredJetSource I O E n d → ℝ) (hfm : Measurable f) (hfi : Integrable f raw) :
    (∫ y, |restrictedChartDensity chart region 1
      (fun z => f z / coveredJetArrayScale (O := O) U) y| ∂haar) ≤ ∫ z, |f z| ∂raw := by
  have hi := mixedCoveredJet_normalized_integrable U o b hb bW d ν Ω hΩm hΩ f hfm hfi
  have he := mixedCoveredJet_normalized_lintegral_abs_le U o b hb bW d ν Ω hΩm hΩ f
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ (fun _ => abs_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hfi.abs (ae_of_all _ (fun _ => abs_nonneg _))] at he
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => abs_nonneg _))).mp he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedCoordinateCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal ContDiff

noncomputable def normalizedCoordinateCutoff (D : Type*) [Fintype D]
    (r : ℝ≥0) (hr : 0 < r) : (D → ℝ) → ℝ :=
  Classical.choose (exists_normalized_site_cutoff (D := D) r hr)

theorem normalizedCoordinateCutoff_spec (D : Type*) [Fintype D]
    (r : ℝ≥0) (hr : 0 < r) :
    ContDiff ℝ ∞ (normalizedCoordinateCutoff D r hr) ∧
      HasCompactSupport (normalizedCoordinateCutoff D r hr) ∧
      (∀ v, 0 ≤ normalizedCoordinateCutoff D r hr v ∧ normalizedCoordinateCutoff D r hr v ≤ 1) ∧
      (∀ v, (∀ d, |v d| ≤ (r : ℝ)) → normalizedCoordinateCutoff D r hr v = 1) ∧
      (∀ v, normalizedCoordinateCutoff D r hr v ≠ 0 → ∀ d, |v d| ≤ 2 * (r : ℝ)) ∧
      LipschitzWith (Fintype.card D * normalizedSiteCutoffBound / (2 * r))
        (normalizedCoordinateCutoff D r hr) :=
  Classical.choose_spec (exists_normalized_site_cutoff (D := D) r hr)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSiteTermSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedSiteJetSize (α : Type*) [Fintype α] (j : Fin m) : ℝ :=
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
    ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) + idealSiteEnvelopeRadius α m

theorem allocatedSiteJetSize_nonneg (α : Type*) [Fintype α] (j : Fin m) :
    0 ≤ allocatedSiteJetSize (G := G) B α j := by
  have h := (idealSiteEnvelopeRadius_pos α m).le
  unfold allocatedSiteJetSize
  positivity

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "rows" => (fun j : Fin m => (Subtype.val : jets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit jets I n grid

theorem allocatedSiteBox_mixed_coordinate_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (z : ∀ j, (I j → jets j → ℝ) × (Fin (n j) → jets j → ℤ))
    (hz : allocatedGridJetDensity B U b hR hσ S x u v rows
      (fun a => coefficientJetAxisEquiv jets I n z a.val) ≠ 0)
    (hsites : ∀ s a, |allocatedIdealSiteCoordinates B U b S (split z).2 s a| ≤ 2 * idealSiteBoxRadius α m)
    (j : Fin m) (r : jets j) :
    (∀ i, |(z j).1 i r| ≤ allocatedSiteJetSize (G := G) B α j * R j) ∧
      (∀ i, |((z j).2 i r : ℝ) / basisAxisScale (b j) i| ≤ allocatedSiteJetSize (G := G) B α j * R j) := by
  have hnorm := allocatedIdealNormalizedJets_bound_of_sites B U b S (split z).2
    (mul_nonneg (by norm_num) (idealSiteBoxRadius_pos α m).le) hsites
  have hactive (a : {a // ¬grid a}) (t : jets a.val.1) :
      |allocatedLongJetRealCoordinates B U b S (split z).2 ⟨a, t⟩| ≤
        idealSiteEnvelopeRadius α m * R a.val.1 := by
    have h := (norm_le_pi_norm (fun q : (Σ a : {a // ¬grid a}, jets a.val.1) =>
      allocatedLongJetRealCoordinates B U b S (split z).2 q / R q.1.val.1) ⟨a, t⟩).trans hnorm
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hR a.val.1)] at h
    exact (div_le_iff₀ (hR a.val.1)).mp h
  have hlong : idealSiteEnvelopeRadius α m ≤ allocatedSiteJetSize (G := G) B α j := by
    unfold allocatedSiteJetSize
    exact le_add_of_nonneg_left (by positivity)
  constructor
  · intro i
    exact (hactive ⟨⟨j, Sum.inl i⟩, by change ¬False; exact not_false⟩ r).trans
      (mul_le_mul_of_nonneg_right hlong (hR j).le)
  · intro i
    by_cases hg : grid ⟨j, Sum.inr i⟩
    · have h := allocatedGridJetDensity_scaled_support_bound B U b hR hσ S x u v rows z hz j (hσ1 j) i hg r
      apply h.trans
      apply mul_le_mul_of_nonneg_right _ (hR j).le
      exact le_add_of_nonneg_right (idealSiteEnvelopeRadius_pos α m).le
    · exact (hactive ⟨⟨j, Sum.inr i⟩, hg⟩ r).trans
        (mul_le_mul_of_nonneg_right hlong (hR j).le)

theorem allocatedSiteBox_mixed_point_bound (hσ1 : ∀ j, σ j ≤ 1)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} (d : ℕ) (z : MixedCoveredJetSource I jets Q n d)
    (hz : allocatedGridJetDensity B U b hR hσ S x u v rows
      (fun a => coefficientJetAxisEquiv jets I n z.1 a.val) ≠ 0)
    (hsites : ∀ s a, |allocatedIdealSiteCoordinates B U b S (split z.1).2 s a| ≤ 2 * idealSiteBoxRadius α m)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ C j * ‖w‖)
    (j : Fin m) (r : jets j) :
    ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j) (mixedCoveredJetCoordinates U o d z j r).1‖ ≤
      C j * (((Fintype.card (I j) : ℝ) + 1) * (allocatedSiteJetSize (G := G) B α j * R j)) := by
  obtain ⟨hr, hi⟩ := allocatedSiteBox_mixed_coordinate_bounds B U b hR hσ S x u v hσ1 z.1 hz hsites j r
  exact mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j) (hC j)
    (mul_nonneg (allocatedSiteJetSize_nonneg B α j) (hR j).le) (hchart j)
    (fun i => (z.1 j).1 i r) (fun i => ((z.1 j).2 i r : ℝ) / basisAxisScale (b j) i) hr hi

end Erdos3.VectorPolynomial

end

end OAI
end

