import Conjectures.Erdos.ProgressionsPort.G0165

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.AllocatedFullBoxPositiveLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
universe uX uG uI uB uJ
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_fullBox_positive_law (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X : Type uX} {G : Type uG} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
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
    ∃ (_hN : ∀ x, 0 < N x) (_hbases : bases.Nonempty) (_hbox : (integerBox N).Nonempty)
      (_hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∃ _hnormalizer : |Z - 1| ≤ Real.exp (-E) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2,
    ∀ x, 2 * spatialTrimMargin τ N x ≤ N x := by
  obtain ⟨A, hA, hpositive⟩ :=
    exists_allocated_narrow_prescribed_marginal.{uX,uG,uI,uB,uJ,0} m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density Z
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, _⟩ :=
    hpositive B U basis S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall
      hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
      hW hWP hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize hrank hRank T hT
  exact ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin⟩

theorem allocated_fullBox_positive_law_at_model_budget (m : ℕ) :
    let A := Classical.choose (exists_allocated_fullBox_normalized_approximation.{uX,uG,uI,uB,uJ,0} m)
    ∀ {X : Type uX} {G : Type uG} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type uJ} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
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
    (_hRootBudget : allocatedPhysicalRootBudget B U basis S (fun _ => 0) ≤ W)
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
    ∃ (_hN : ∀ x, 0 < N x) (_hbases : bases.Nonempty) (_hbox : (integerBox N).Nonempty)
      (_hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∃ _hnormalizer : |Z - 1| ≤ Real.exp (-E) ∧
      Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2,
    ∀ x, 2 * spatialTrimMargin τ N x ≤ N x := by
  intro A X G _ _ _ _ I _ _ n B _ _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P E hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hRootBudget hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize rank hrank hRank T hT
    widths bases density Z
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, _⟩ :=
    (Classical.choose_spec
      (exists_allocated_fullBox_normalized_approximation.{uX,uG,uI,uB,uJ,0} m)).2
      B U basis S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall
      hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP
      hW hWP hRootBudget hτ hτP hτhalf hτdim hξ hξ1 hξP N hsize hrank hRank T hT
  exact ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCommonFrozenSymbolFactors
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped Classical

variable {I ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

theorem realSymbolFactorization_freeze
    (keep : I → Prop) (fixed : {i // ¬keep i} → ℝ)
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : I => 1)).Group)
    (E P R : F.RealPolynomialSymbolGroup (fun _ : I => 1))
    (hfactor : E * P * R = F.realPolynomialSymbolHom b ω hF (fun _ : I => 1) g)
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra b ω hF (fun _ : I => 1) U))
    (T : I → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (hE : F.SymbolSlowBound b ω hF (fun _ : I => 1) T M E)
    (q : ℕ) (hR : F.SymbolRationalGrid b ω hF (fun _ : I => 1) q R) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fun _ : I => 1)
      (fun _ : {i // keep i} => 1) (frozenCoordinate keep 0)
      (frozenCoordinate_zero_homogeneous keep)
    pull E * pull P * pull R = F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : I => 1) (fun _ : {i // keep i} => 1)
        (frozenCoordinate keep fixed) (frozenCoordinate_support keep fixed) g) ∧
    (pull P).coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i // keep i} => 1) U) ∧
    F.SymbolSlowBound b ω hF (fun _ : {i // keep i} => 1) (fun i => T i.val) M (pull E) ∧
    F.SymbolRationalGrid b ω hF (fun _ : {i // keep i} => 1) q (pull R) := by
  intro pull
  have hsymbolZero := F.realPolynomialSymbolHom_homogeneousChart b ω hF
    (fun _ : I => 1) (fun _ : {i // keep i} => 1) (frozenCoordinate keep 0)
    (frozenCoordinate_zero_homogeneous keep) g
    (F.weightedAdaptedRealChartHom (fun _ : I => 1) (fun _ : {i // keep i} => 1)
      (frozenCoordinate keep 0) (frozenCoordinate_support keep 0) g)
    (F.weightedAdaptedRealChartHom_coord _ _ _ _ g)
  have hfiber : F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : I => 1) (fun _ : {i // keep i} => 1)
        (frozenCoordinate keep 0) (frozenCoordinate_support keep 0) g) =
      F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : I => 1) (fun _ : {i // keep i} => 1)
        (frozenCoordinate keep fixed) (frozenCoordinate_support keep fixed) g) := by
    simpa only [freezePolynomial, aeval_X] using
      F.realPolynomialSymbolHom_frozenChart_independent b ω hF (fun _ : I => 1)
        (fun i => X i) (fun i => weightedSupportLE_X (R := ℝ) (fun _ : I => 1) i)
        keep 0 fixed g
  refine ⟨?_, F.realSymbolHomogeneousPullback_mem_pointwise b ω hF _ _ _ _ U P hP,
    F.symbolSlowBound_freeze_zero b ω hF keep T hT hM E hE, ?_⟩
  · calc
      _ = pull (E * P * R) := by rw [map_mul, map_mul]
      _ = pull (F.realPolynomialSymbolHom b ω hF (fun _ : I => 1) g) := congrArg pull hfactor
      _ = _ := hsymbolZero.symm.trans hfiber
  · apply F.symbolRationalGrid_homogeneousPullback_integral b ω hF
      (fun _ : I => 1) (fun _ : {i // keep i} => 1) (frozenCoordinate keep 0)
      (frozenCoordinate_zero_homogeneous keep) ?_ q R hR
    intro i
    have hcast : MvPolynomial.map (Int.castRingHom ℝ)
        (frozenCoordinate keep (0 : {i // ¬keep i} → ℤ) i) =
        frozenCoordinate keep (0 : {i // ¬keep i} → ℝ) i := by
      by_cases hi : keep i <;> simp [frozenCoordinate, hi]
    exact hcast ▸ realPolynomialCoefficientGrid_intCast
      (frozenCoordinate keep (0 : {i // ¬keep i} → ℤ) i)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom symbolPointwiseSubalgebra realificationLieSubalgebra

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable {m : ℕ} {G X : Type*} [Fintype G] {I J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U btag R σ)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem HasCommonRefilteredOrbitFactors.allocatedFrozenSymbolFactors
    (c : ∀ j, U j) (origin : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (q : ℝ) (l : ℕ) (fast : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group)
    (h : F.HasCommonRefilteredOrbitFactors b ω hF (layerSamplerBox B U btag S) q l fast
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : LayerSamplerVariables G I n B => 1)
        (integerSampledRealChart
          (allocatedRecoveredIntegerFullChart B U btag otag poly hm c origin v sample))
        (allocatedRecoveredIntegerFullChart_support B U btag otag poly hm c origin v sample) g)) :
    ∃ El Pl Rl : F.RealPolynomialSymbolGroup (fun _ : {i // keep i} => 1),
      El * Pl * Rl = F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
        (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fun _ : {i // keep i} => 1)
          (integerSampledRealChart
            (allocatedFrozenIntegerFullChart B U btag otag poly hm c origin v sample keep fixed))
          (allocatedFrozenIntegerFullChart_support B U btag otag poly hm c origin v sample keep fixed) g) ∧
      Pl.coord ∈ realificationLieSubalgebra
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i // keep i} => 1) fast) ∧
      F.SymbolSlowBound b ω hF (fun _ : {i // keep i} => 1)
        (fun i => ((Sum.elim (fun _ : G => S.value)
          (allocatedPrincipalSides B U btag S) i.val : ℕ) : ℝ)) (Real.exp q) El ∧
      F.SymbolRationalGrid b ω hF (fun _ : {i // keep i} => 1) l Rl := by
  let gLocal := F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
    (fun _ : LayerSamplerVariables G I n B => 1)
    (integerSampledRealChart
      (allocatedRecoveredIntegerFullChart B U btag otag poly hm c origin v sample))
    (allocatedRecoveredIntegerFullChart_support B U btag otag poly hm c origin v sample) g
  obtain ⟨E, P, Rl, hfactor, hP, hE, hRl⟩ :=
    h.symbolFactors F b ω hF (layerSamplerBox B U btag S) q l fast gLocal
  have hfrozen := F.realSymbolFactorization_freeze b ω hF keep (fun i => (fixed i : ℝ)) fast
    gLocal E P Rl hfactor hP (layerSamplerBox B U btag S)
    (fun i => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U btag S i))
    (Real.exp_nonneg q) hE l hRl
  dsimp only at hfrozen
  obtain ⟨hproduct, hmiddle, hslow, hgrid⟩ := hfrozen
  let pull := F.realSymbolHomogeneousPullbackHom b ω hF
    (fun _ : LayerSamplerVariables G I n B => 1) (fun _ : {i // keep i} => 1)
    (frozenCoordinate keep 0) (frozenCoordinate_zero_homogeneous keep)
  refine ⟨pull E, pull P, pull Rl, ?_, hmiddle, ?_, hgrid⟩
  · rw [F.weightedAdaptedRealChartHom_allocatedFrozenIntegerFullChart B U btag otag poly hm
      c origin v sample keep fixed g]
    exact hproduct
  · simpa only [allocatedParameterBox_side_eq] using hslow

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CertifiedFullChartRecoveredTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem canonicalCoefficientSample_floor_coeff_sum
    (sample : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o sample = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (j : Fin m) (d : BoundedCoefficientExponent K (j.val + 1)) :
    (fun i => mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) (sample j) d i) +
      (fun i => (((coefficientIntegerFloorPolynomial U b o sample c j i).coeff d.val : ℤ) : ℝ)) =
      (c ⟨j, d⟩).val := by
  funext i
  have h := congrArg (fun polynomial : MvPolynomial K ℝ => polynomial.coeff d.val)
    (canonicalCoefficientSample_floor_polynomial_remainder U b hb o sample c hc j i).1
  simp only [coefficientRowPolynomial, monomialArrayPolynomial_coeff _ Subtype.val_injective,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    mixedLiftPolynomial_coeff _ _ _ _ Subtype.val_injective, coeff_map,
    Int.coe_castRingHom] at h
  exact h.symm

theorem canonicalCoefficientSample_floor_coeff_separate
    (sample : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o sample = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (j : Fin m) (d : BoundedCoefficientExponent K (j.val + 1))
    {T : Type*} (Q : (J j → ℝ) →ₗ[ℝ] (T → ℝ))
    (hQU : U j ≤ LinearMap.ker Q) {D : ℝ} (hD : 0 < D)
    (hgrid : ∀ z : J j → ℤ, ∀ t, ∃ a : ℤ, D * Q (fun i => (z i : ℝ)) t = a)
    (hsmall : ∀ t, |Q (fun i => mixedLiftCoefficient (euclideanSubspace (U j))
      (b j) (o j) (sample j) d i) t| < 1 / D) :
    Q (fun i => (((coefficientIntegerFloorPolynomial U b o sample c j i).coeff d.val : ℤ) : ℝ)) = 0 := by
  apply (separate_kernel Q _ _ hD ?_ (hgrid _) hsmall).2
  rw [canonicalCoefficientSample_floor_coeff_sum U b hb o sample c hc j d]
  exact hQU (c ⟨j, d⟩).property

end Erdos3.VectorPolynomial

namespace Erdos3

theorem monomialScale_mapDomain_embedding {A B : Type*}
    (f : A ↪ B) (T : B → ℝ) (α : A →₀ ℕ) :
    monomialScale T (α.mapDomain f) = monomialScale (fun i => T (f i)) α := by
  exact Finsupp.prod_mapDomain_index_inj f.injective

end Erdos3

namespace Erdos3.VectorPolynomial
open Module Submodule _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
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

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_long_coeff
    (hσ1 : ∀ j, σ j ≤ 1)
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (j : Fin m) {T Long : Type*}
    (keep : Long ↪ LayerSamplerVariables G I n B)
    (Q : (J j → ℝ) →ₗ[ℝ] (T → ℝ)) (hQU : U j ≤ LinearMap.ker Q)
    {C CQ D H : ℝ} (hC : 0 ≤ C) (hCQ : 0 ≤ CQ) (hD : 0 < D) (hH : 1 ≤ H)
    (hchart : ∀ x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C * ‖x‖)
    (hQ : ∀ x t, |Q x t| ≤ CQ * ‖x‖)
    (hgrid : ∀ z : J j → ℤ, ∀ t, ∃ a : ℤ, D * Q (fun i => (z i : ℝ)) t = a)
    (hlong : ∀ i, H ≤ layerSamplerBox B U b S (keep i))
    (hthreshold : CQ * (C * (((Fintype.card (I j) : ℝ) + 1) * R j)) * D < H)
    (α : Long →₀ ℕ) (hα : α ≠ 0) (hdegree : α.degree ≤ j.val + 1) :
    Q (fun i => (((allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample
      (Sum.inr ⟨j, i⟩)).coeff (α.mapDomain keep) : ℤ) : ℝ)) = 0 := by
  let frame : Option (LayerSamplerVariables G I n B) → X → ℝ :=
    fun k z => (jointIntegerFrame (a, v) k z : ℝ)
  let d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) :=
    ⟨α.mapDomain keep, by simpa only [Finsupp.degree_mapDomain] using hdegree⟩
  have hc : canonicalCoefficientSample U b hb o sample =
      QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (centeredAffineCoefficientArray U poly hm c frame) :=
    h.2.1.trans (affineSampleCoefficientTorus_subtractConstant U poly hm c frame)
  change Q (fun i => (((coefficientIntegerFloorPolynomial U b o sample
    (centeredAffineCoefficientArray U poly hm c frame) j i).coeff d.val : ℤ) : ℝ)) = 0
  apply canonicalCoefficientSample_floor_coeff_separate U b hb o sample _ hc j d Q hQU hD hgrid
  let M : ℝ := C * (((Fintype.card (I j) : ℝ) + 1) * R j)
  let scale : ℝ := monomialScale (layerSamplerBox B U b S) d.val
  have hscale : 0 < scale := monomialScale_pos _
    (fun i => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S i)) d.val
  have hM : 0 ≤ M := mul_nonneg hC (mul_nonneg (by positivity) (hR j).le)
  have hnorm : ‖fun i => mixedLiftCoefficient (euclideanSubspace (U j))
      (b j) (o j) (sample j) d i‖ ≤ M / scale := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hM hscale.le)).mpr
    intro i
    simpa only [Real.norm_eq_abs] using
      allocatedLayerLiftCoefficient_radius_bound B U b hR hσ S hσ1 o j hC hchart
        (sample j) (h.2.2.1 j).2 d i
  have hscaleH : H ≤ scale := by
    change H ≤ monomialScale (layerSamplerBox B U b S) (α.mapDomain keep)
    rw [monomialScale_mapDomain_embedding]
    exact le_monomialScale_of_ne_zero _ hH hlong hα
  intro t
  calc
    _ ≤ CQ * ‖fun i => mixedLiftCoefficient (euclideanSubspace (U j))
        (b j) (o j) (sample j) d i‖ := hQ _ t
    _ ≤ CQ * (M / scale) := mul_le_mul_of_nonneg_left hnorm hCQ
    _ = (CQ * M) / scale := (mul_div_assoc CQ M scale).symm
    _ < 1 / D := (div_lt_div_iff₀ hscale hD).mpr (by
      simpa only [one_mul] using hthreshold.trans_le hscaleH)

theorem allocatedRecoveredIntegerFullChart_tag_degree
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (j : Fin m) (i : J j) :
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample
      (Sum.inr ⟨j, i⟩)).totalDegree ≤ j.val + 1 :=
  coefficientIntegerFloorPolynomial_degree U b o sample _ j i

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_frozen_top_range
    (hσ1 : ∀ j, σ j ≤ 1)
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (j : Fin m) {T : Type*}
    (keep : LayerSamplerVariables G I n B → Prop)
    (Q : (J j → ℝ) →ₗ[ℝ] (T → ℝ)) (hQU : U j ≤ LinearMap.ker Q)
    (Ktarget : Submodule ℝ (J j → ℝ)) (hker : LinearMap.ker Q ≤ Ktarget)
    {C CQ D H : ℝ} (hC : 0 ≤ C) (hCQ : 0 ≤ CQ) (hD : 0 < D) (hH : 1 ≤ H)
    (hchart : ∀ x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C * ‖x‖)
    (hQ : ∀ x t, |Q x t| ≤ CQ * ‖x‖)
    (hgrid : ∀ z : J j → ℤ, ∀ t, ∃ a : ℤ, D * Q (fun i => (z i : ℝ)) t = a)
    (hlong : ∀ i, keep i → H ≤ layerSamplerBox B U b S i)
    (hthreshold : CQ * (C * (((Fintype.card (I j) : ℝ) + 1) * R j)) * D < H)
    (fixed : {i // ¬ keep i} → ℤ) (x : {i // keep i} → ℝ) :
    (fun i => MvPolynomial.eval x (homogeneousComponent (j.val + 1)
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed
        (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample
          (Sum.inr ⟨j, i⟩)))))) ∈ Ktarget := by
  apply longChart_frozen_top_eval_mem
    (fun i => allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample
      (Sum.inr ⟨j, i⟩)) keep fixed (j.val + 1)
    (allocatedRecoveredIntegerFullChart_tag_degree B U b o poly hm c a v sample j)
  intro α hdegree
  apply hker
  apply h.integerFullChart_long_coeff B U b hb o S hR hσ poly hm hσ1 c a v sample read j
    ⟨Subtype.val, Subtype.val_injective⟩ Q hQU hC hCQ hD hH hchart hQ hgrid
    (fun i => hlong i.val i.property) hthreshold α _ hdegree.le
  intro hz
  simp [hz] at hdegree

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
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

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_certified_frozen_top_range
    (hσ1 : ∀ j, σ j ≤ 1)
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) {Bstage p M H : ℝ} {blocks : ℕ}
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ K Bstage blocks)
    (hretained : ∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ U j) → t ∈ K)
    (hp : 0 ≤ p) (hBp : Bstage ≤ p) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hM : 0 ≤ M) (hcap : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ M)
    (keep : LayerSamplerVariables G I n B → Prop) (hH : 1 ≤ H)
    (hlong : ∀ i, keep i → H ≤ layerSamplerBox B U b S i)
    (hthreshold : Real.exp ((p + 2) ^ 9) ^ 2 * M < H)
    (fixed : {i // ¬ keep i} → ℤ) (x : {i // keep i} → ℝ) :
    (fun i => MvPolynomial.eval x (homogeneousComponent (fullTaggedVariableWeight J i)
      (integerSampledRealChart
        (fun z => freezePolynomial keep fixed
          (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)) i))) ∈ K := by
  obtain ⟨cs, _, hbudget, hK⟩ := hcertificate
  rw [hK]
  refine ⟨Set.mem_univ _, ?_⟩
  intro constraint hc
  have hspan : U constraint.tag ≤
      span ℝ (Set.range (fun q i => (constraint.generators q i : ℝ))) := by
    apply constraint.retained_le_span U hretained
    intro point hpoint
    rw [hK] at hpoint
    exact hpoint.2 constraint hc
  obtain ⟨d, _, Q, hker, hQ, D, hD, hDbound, hgrid⟩ :=
    exists_rationalTaggedSpanProjection constraint.generators hp (hJ constraint.tag)
      ((hbudget constraint hc).1.trans hBp)
      (fun q i => ((hbudget constraint hc).2 q i).trans hBp)
  have hQU : U constraint.tag ≤ LinearMap.ker Q := by
    rw [hker]
    exact hspan
  have hgrid' : ∀ z : J constraint.tag → ℤ, ∀ t,
      ∃ a : ℤ, (D : ℝ) * Q (fun i => (z i : ℝ)) t = a := by
    intro z t
    obtain ⟨w, hw⟩ := hgrid z
    exact ⟨w t, (hw t).symm⟩
  have hnumeric : Real.exp ((p + 2) ^ 9) *
      (C constraint.tag * (((Fintype.card (I constraint.tag) : ℝ) + 1) * R constraint.tag)) *
        (D : ℝ) < H := by
    have hE := Real.exp_nonneg ((p + 2) ^ 9)
    calc
      _ ≤ Real.exp ((p + 2) ^ 9) * M * (D : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcap constraint.tag) hE)
          (Nat.cast_nonneg D)
      _ ≤ Real.exp ((p + 2) ^ 9) * M * Real.exp ((p + 2) ^ 9) :=
        mul_le_mul_of_nonneg_left hDbound (mul_nonneg hE hM)
      _ = Real.exp ((p + 2) ^ 9) ^ 2 * M := by ring
      _ < H := hthreshold
  exact h.integerFullChart_frozen_top_range B U b hb o S hR hσ poly hm hσ1 c a v sample read
    constraint.tag keep Q hQU _ (le_of_eq hker) (hC constraint.tag)
    (Real.exp_nonneg _) (by exact_mod_cast hD) hH (hchart constraint.tag) hQ hgrid'
    hlong hnumeric fixed x

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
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

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFrozenFullChart_certified_top_range
    (hσ1 : ∀ j, σ j ≤ 1)
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) {Bstage p M H : ℝ} {blocks : ℕ}
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ K Bstage blocks)
    (hretained : ∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ U j) → t ∈ K)
    (hp : 0 ≤ p) (hBp : Bstage ≤ p) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hM : 0 ≤ M) (hcap : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ M)
    (keep : LayerSamplerVariables G I n B → Prop) (hH : 1 ≤ H)
    (hlong : ∀ i, keep i → H ≤ layerSamplerBox B U b S i)
    (hthreshold : Real.exp ((p + 2) ^ 9) ^ 2 * M < H)
    (fixed : {i // ¬ keep i} → ℤ) (x : {i // keep i} → ℝ) :
    (fun i => MvPolynomial.eval x (homogeneousComponent (fullTaggedVariableWeight J i)
      (integerSampledRealChart
        (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) i))) ∈ K := by
  exact h.integerFullChart_certified_frozen_top_range B U b hb o S hR hσ poly hm
    hσ1 c a v sample read K hcertificate hretained hp hBp hJ C hC hchart hM hcap
    keep hH hlong hthreshold fixed x

end Erdos3.VectorPolynomial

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
  {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
  {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (Utag j))ᗮ)
  (hbtag : ∀ j, Submodule.span ℤ (Set.range (btag j)) =
    projectedIntegerLattice (euclideanSubspace (Utag j)))
  (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (Utag j)))
  {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B Utag btag R σ)
  (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hm : ∀ j d, coefficients (poly j) d ∈ Utag j)
  {fast : Submodule ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
  {lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {N : X → ℕ} {Bphase Bcertificate p M H : ℝ}

theorem allocatedRecovered_terminal_mem_fast_of_certificate
    (history : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift
      Z Set.univ Utag poly N Bphase s)
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ history.K Bcertificate
      (s * (Fintype.card η * m)))
    (hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
    (hσ1 : ∀ j, σ j ≤ 1)
    (c : ∀ j, Utag j) (origin : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hrecovered : AllocatedCenteredFramedRecoveredSampleAt B Utag btag hbtag otag
      S hR hσ poly hm c origin v sample read)
    (hp : 0 ≤ p) (hBp : Bcertificate ≤ p) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (Utag j)) (btag j)).symm x‖ ≤ C j * ‖x‖)
    (hM : 0 ≤ M) (hcap : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ M)
    (keep : LayerSamplerVariables G I n B → Prop) (hH : 1 ≤ H)
    (hlong : ∀ i, keep i → H ≤ layerSamplerBox B Utag btag S i)
    (hthreshold : Real.exp ((p + 2) ^ 9) ^ 2 * M < H)
    (fixed : {i // ¬keep i} → ℤ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g = Z) :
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
  apply history.allocatedFrozen_terminal_mem_fast B Utag btag otag poly hm hfast
    c origin v sample keep fixed g hZ
  intro u
  exact hrecovered.integerFrozenFullChart_certified_top_range B Utag btag hbtag otag
    S hR hσ poly hm hσ1 c origin v sample read history.K hcertificate
    (fun t ht => history.retained t (Set.mem_univ _) ht) hp hBp hJ C hC hchart hM hcap
    keep hH hlong hthreshold fixed u

theorem allocatedRecovered_terminal_mem_symbolPointwiseSubalgebra_of_certificate
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    {basisW : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ W.toSubmodule))}
    {liftW : (F.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] F.AssociatedGraded}
    (history : CertifiedFullChartFiniteHistory F b ω hF J W.toSubmodule basisW liftW
      Z Set.univ Utag poly N Bphase s)
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ history.K Bcertificate
      (s * (Fintype.card η * m)))
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (hσ1 : ∀ j, σ j ≤ 1)
    (c : ∀ j, Utag j) (origin : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hrecovered : AllocatedCenteredFramedRecoveredSampleAt B Utag btag hbtag otag
      S hR hσ poly hm c origin v sample read)
    (hp : 0 ≤ p) (hBp : Bcertificate ≤ p) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (Utag j)) (btag j)).symm x‖ ≤ C j * ‖x‖)
    (hM : 0 ≤ M) (hcap : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ M)
    (keep : LayerSamplerVariables G I n B → Prop) (hH : 1 ≤ H)
    (hlong : ∀ i, keep i → H ≤ layerSamplerBox B Utag btag S i)
    (hthreshold : Real.exp ((p + 2) ^ 9) ^ 2 * M < H)
    (fixed : {i // ¬keep i} → ℤ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g = Z) :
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
  exact history.allocatedRecovered_terminal_mem_fast_of_certificate B Utag btag hbtag otag S hR hσ
    poly hm hcertificate hW hσ1 c origin v sample read hrecovered hp hBp hJ C hC hchart hM hcap
    keep hH hlong hthreshold fixed g hZ

theorem StageBounds.allocatedRecovered_terminal_mem_symbolPointwiseSubalgebra
    {cap cumulative : ℕ → ℝ}
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    {basisW : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ W.toSubmodule))}
    {liftW : (F.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] F.AssociatedGraded}
    (history : CertifiedFullChartFiniteHistory F b ω hF J W.toSubmodule basisW liftW
      Z Set.univ Utag poly N Bphase s)
    (hstage : StageBounds cap cumulative history)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (hσ1 : ∀ j, σ j ≤ 1)
    (c : ∀ j, Utag j) (origin : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hrecovered : AllocatedCenteredFramedRecoveredSampleAt B Utag btag hbtag otag
      S hR hσ poly hm c origin v sample read)
    (hp : 0 ≤ p) (hBp : cumulative s ≤ p) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (Utag j)) (btag j)).symm x‖ ≤ C j * ‖x‖)
    (hM : 0 ≤ M) (hcap : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ M)
    (keep : LayerSamplerVariables G I n B → Prop) (hH : 1 ≤ H)
    (hlong : ∀ i, keep i → H ≤ layerSamplerBox B Utag btag S i)
    (hthreshold : Real.exp ((p + 2) ^ 9) ^ 2 * M < H)
    (fixed : {i // ¬keep i} → ℤ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g = Z) :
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
  exact history.allocatedRecovered_terminal_mem_symbolPointwiseSubalgebra_of_certificate
    B Utag btag hbtag otag S hR hσ poly hm W hstage.certificate hW hσ1
    c origin v sample read hrecovered hp hBp hJ C hC hchart hM hcap
    keep hH hlong hthreshold fixed g hZ

end CertifiedFullChartFiniteHistory
end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSamplerRelativeInduction
noncomputable section
namespace OAI

section

namespace Erdos3

def finiteSplitPoint_linearPart {K : Type*} (keep : K → Prop) [DecidablePred keep] :
    ({k // keep k} → ℤ) →+ (K → ℤ) where
  toFun x := finiteSplitPoint keep x 0
  map_zero' := by
    funext k
    by_cases hk : keep k <;> simp [finiteSplitPoint, hk]
  map_add' x y := by
    funext k
    by_cases hk : keep k <;> simp [finiteSplitPoint, hk]

theorem finiteSplitPoint_affine {K : Type*} (keep : K → Prop) [DecidablePred keep]
    (fixed : {k // ¬keep k} → ℤ) (x : {k // keep k} → ℤ) :
    finiteSplitPoint keep 0 fixed + finiteSplitPoint_linearPart keep x =
      finiteSplitPoint keep x fixed := by
  funext k
  by_cases hk : keep k <;> simp [finiteSplitPoint_linearPart, finiteSplitPoint, hk]

theorem finiteSplitPoint_injective {K : Type*} (keep : K → Prop) [DecidablePred keep]
    (fixed : {k // ¬keep k} → ℤ) :
    Function.Injective (fun x => finiteSplitPoint keep x fixed) := by
  intro x y hxy
  funext k
  simpa only [finiteSplitPoint_fixed] using congrFun hxy k

theorem IntegerVectorAPFree.coordinateFiber_preimage {K : Type*} {k : ℕ}
    {A : Set (K → ℤ)} (hA : IntegerVectorAPFree A k) (hk : 2 ≤ k)
    (keep : K → Prop) [DecidablePred keep] (fixed : {i // ¬keep i} → ℤ)
    (domain : Set ({i // keep i} → ℤ)) :
    IntegerVectorAPFree (domain ∩ (fun x => finiteSplitPoint keep x fixed) ⁻¹' A) k := by
  have h := hA.affine_preimage hk (finiteSplitPoint_linearPart keep)
    (finiteSplitPoint keep 0 fixed) domain (by
      simpa only [finiteSplitPoint_affine] using (finiteSplitPoint_injective keep fixed).injOn (s := domain))
  simpa only [finiteSplitPoint_affine] using h

end Erdos3

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "Vars" => LayerSamplerVariables G I n B
local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

omit [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in

theorem allocatedSampler_shortAxis_retained_card_pos [Nonempty G]
    (H : ℕ) (hH : H ≤ S.value) :
    0 < Fintype.card {k : Vars // H ≤ sides k} := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨Sum.inl (Classical.arbitrary G), hH⟩⟩

omit [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in

theorem allocatedSampler_shortAxis_fixed_log_cost (H : ℕ) :
    (∑ k : {k : Vars // ¬H ≤ sides k}, Real.log (sides k : ℝ)) ≤
      (Fintype.card Vars : ℝ) * Real.log ((max H 1 : ℕ) : ℝ) := by
  have hlog : 0 ≤ Real.log ((max H 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_max_right H 1)
  have hpoint (k : {k : Vars // ¬H ≤ sides k}) :
      Real.log (sides k : ℝ) ≤ Real.log ((max H 1 : ℕ) : ℝ) := by
    have hpos : 0 < sides k := by
      rcases k.val with g | a
      · exact S.positive
      · exact allocatedPrincipalSides_pos B U b S a
    apply Real.log_le_log (Nat.cast_pos.mpr hpos)
    exact_mod_cast (Nat.lt_of_not_ge k.property).le.trans (le_max_left H 1)
  calc
    _ ≤ ∑ _k : {k : Vars // ¬H ≤ sides k}, Real.log ((max H 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (Fintype.card {k : Vars // ¬H ≤ sides k} : ℝ) * Real.log ((max H 1 : ℕ) : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _)) hlog

theorem allocatedSampler_shortAxis_split_mem (H : ℕ)
    (fixed : {k : Vars // ¬H ≤ sides k} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < sides k)
    (x : {k : Vars // H ≤ sides k} → ℤ)
    (hx : x ∈ integerBox (fun k : {k : Vars // H ≤ sides k} => sides k)) :
    finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed ∈ integerBox sides := by
  apply (mem_integerBox sides _).mpr
  intro k
  by_cases hk : H ≤ sides k
  · simpa only [finiteSplitPoint, dite_eq_left hk] using
      (mem_integerBox _ x).mp hx ⟨k, hk⟩
  · simpa only [finiteSplitPoint, dite_eq_right hk] using hfixed ⟨k, hk⟩

theorem exists_allocatedSampler_shortAxis_fiber [Nonempty G]
    {s d : ℕ} (A : PolynomialPatch Vars s d) (H : ℕ) (hH : H ≤ S.value)
    (score : (Vars → ℤ) → ℝ) {a : ℝ}
    (hscore : a ≤ 𝔼 x ∈ integerBox sides, score x * A.value (fun k => (x k : ℝ))) :
    0 < Fintype.card {k : Vars // H ≤ sides k} ∧
      (∀ k : {k : Vars // H ≤ sides k}, H ≤ sides k) ∧
      ∃ fixed : {k : Vars // ¬H ≤ sides k} → ℤ,
        (∀ k, 0 ≤ fixed k ∧ fixed k < sides k) ∧
        (A.coordinateFiber (fun k : Vars => H ≤ sides k) fixed).kernel.lip = A.kernel.lip ∧
        (A.coordinateFiber (fun k : Vars => H ≤ sides k) fixed).weight = A.weight ∧
        (∀ x : {k : Vars // H ≤ sides k} → ℤ,
          (A.coordinateFiber (fun k : Vars => H ≤ sides k) fixed).value (fun k => (x k : ℝ)) =
            A.value (fun k => ((finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed k : ℤ) : ℝ))) ∧
        a ≤ 𝔼 x ∈ integerBox (fun k : {k : Vars // H ≤ sides k} => sides k),
          score (finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed) *
            (A.coordinateFiber (fun k : Vars => H ≤ sides k) fixed).value (fun k => (x k : ℝ)) := by
  refine ⟨allocatedSampler_shortAxis_retained_card_pos B U b S H hH, fun k => k.property, ?_⟩
  have hpos (k : Vars) : 0 < sides k := by
    cases k with
    | inl g => exact S.positive
    | inr k => exact allocatedPrincipalSides_pos B U b S k
  obtain ⟨fixed, hfixed, hmean⟩ := A.exists_coordinate_fiber_score sides hpos
    (fun k : Vars => H ≤ sides k) score hscore
  refine ⟨fixed, hfixed, rfl, rfl, ?_, ?_⟩
  · intro x
    rw [A.coordinateFiber_value]
    congr 1
    funext k
    by_cases hk : H ≤ sides k <;> simp only [finiteSplitPoint, hk, dite_true, dite_false]
  · convert hmean using 1
    apply Finset.expect_congr
    · ext x
      simp only [mem_integerBox]
    · intro x _
      congr 1
      apply congrArg score
      funext k
      by_cases hk : H ≤ sides k <;> simp only [finiteSplitPoint, hk, dite_true, dite_false]

theorem allocatedSampler_shortAxis_support_progression_free {k : ℕ}
    (f : (Vars → ℤ) → ℝ)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox sides ∧ f x ≠ 0} k)
    (hk : 2 ≤ k) (H : ℕ) (fixed : {i : Vars // ¬H ≤ sides i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < sides i) :
    IntegerVectorAPFree
      {x | x ∈ integerBox (fun i : {i : Vars // H ≤ sides i} => sides i) ∧
        f (finiteSplitPoint (fun i : Vars => H ≤ sides i) x fixed) ≠ 0} k := by
  have hfiber := hfree.coordinateFiber_preimage hk (fun i : Vars => H ≤ sides i) fixed
    (integerBox (fun i : {i : Vars // H ≤ sides i} => sides i) : Set _)
  apply hfiber.mono
  intro x hx
  exact ⟨hx.1, allocatedSampler_shortAxis_split_mem B U b S H fixed hfixed x hx.1, hx.2⟩

theorem allocatedSampler_shortAxis_progression_free {X : Type*} {k : ℕ}
    {A : Set (X → ℤ)} (hA : IntegerVectorAPFree A k) (hk : 2 ≤ k)
    (z : (X → ℤ) × (Option Vars × X → ℤ))
    (hinj : Set.InjOn (fun x => BooleanCubeKernel.jointIntegerPhysicalSite x z)
      (integerBox sides : Set (Vars → ℤ)))
    (H : ℕ) (fixed : {i : Vars // ¬H ≤ sides i} → ℤ)
    (hfixed : ∀ i, 0 ≤ fixed i ∧ fixed i < sides i) :
    IntegerVectorAPFree
      ((integerBox (fun i : {i : Vars // H ≤ sides i} => sides i) : Set _) ∩
        (fun x => BooleanCubeKernel.jointIntegerPhysicalSite
          (finiteSplitPoint (fun i : Vars => H ≤ sides i) x fixed) z) ⁻¹' A) k := by
  have hfull := BooleanCubeKernel.joint_sample_progression_free hA hk z
    (integerBox sides : Set (Vars → ℤ)) hinj
  have hfiber := hfull.coordinateFiber_preimage hk (fun i : Vars => H ≤ sides i) fixed
    (integerBox (fun i : {i : Vars // H ≤ sides i} => sides i) : Set _)
  apply hfiber.mono
  intro x hx
  exact ⟨hx.1, allocatedSampler_shortAxis_split_mem B U b S H fixed hfixed x hx.1, hx.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
local notation "Vars" => LayerSamplerVariables G I n B
local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

theorem exists_allocatedSampler_relative_induction
    {s n₀ stage d₀ d : ℕ} {τ : ℝ} {cutoff cost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage τ cutoff cost)
    {p pchild a Λ : ℝ} (hp : 2 ≤ p) (hpp : p ≤ pchild)
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hDim : (Fintype.card Vars : ℝ) ≤ pchild)
    (H : ℕ) (hH : H ≤ S.value) (hHcut : Real.exp (cutoff pchild) ≤ H)
    (f : (Vars → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox sides, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox sides ∧ f x ≠ 0} (s+2))
    (A : PolynomialPatch Vars s d)
    (hA : relativePatchComplexity A ≤ pchild)
    (hstage : relativePatchDistinctWeights A ≤ stage)
    (hscore : Real.exp (-pchild) ≤ relativePatchBoxScore sides f a A) :
    ∃ fixed : {k : Vars // ¬H ≤ sides k} → ℤ,
      (∀ k, 0 ≤ fixed k ∧ fixed k < sides k) ∧
      RelativePatchSliceConclusion s
        (fun k : {k : Vars // H ≤ sides k} => sides k)
        (fun x => f (finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed))
        ((1-τ) ^ (stage+1) * Λ) (d₀+s*d) (cost pchild) := by
  obtain ⟨hpos, _, fixed, hfixed, _, _, _, hmean⟩ :=
    exists_allocatedSampler_shortAxis_fiber B U b S A H hH (fun x => f x-a) hscore
  let : Nonempty {k : Vars // H ≤ sides k} := Fintype.card_pos_iff.mp hpos
  have hcard : (Fintype.card {k : Vars // H ≤ sides k} : ℝ) ≤ pchild :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hDim
  refine ⟨fixed, hfixed, ?_⟩
  apply ih pchild a Λ d₀ (hp.trans hpp)
    ((Real.exp_le_exp.mpr (neg_le_neg hpp)).trans ha) haΛ hΛ
    (habsolute.mono hpp) {k : Vars // H ≤ sides k} hcard
    (fun k => sides k) (fun k => hHcut.trans (Nat.cast_le.mpr k.property))
    (fun x => f (finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed))
    (fun x hx => hf _ (allocatedSampler_shortAxis_split_mem B U b S H fixed hfixed x hx))
    (allocatedSampler_shortAxis_support_progression_free B U b S f hfree (by omega) H fixed hfixed)
    d (A.coordinateFiber (fun k : Vars => H ≤ sides k) fixed)
  · simpa only [relativePatchComplexity_coordinateFiber] using hA
  · simpa only [relativePatchDistinctWeights_coordinateFiber] using hstage
  · exact hmean

end Erdos3.VectorPolynomial

end

end OAI
end

