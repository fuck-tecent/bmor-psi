import Conjectures.Erdos.ProgressionsPort.G0119

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.JoinedPairQuotientRefiltration
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.NilpotentLieFiltration

open Module
open RationalFilteredNilmanifold

section ControlledWitness

variable {σ ι V : Type*} [LieRing V] [LieAlgebra ℚ V] {s : ℕ}
  (H : NilpotentLieFiltration V s) (b : Basis ι ℚ V) (ω : ι → ℕ)
  (hH : ∀ k, H.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))

def ControlledSymbolFactorizationAtFast (η : V →ₗ[ℚ] ℚ) (side : σ → ℝ)
    (X : H.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ)
    (U : LieSubalgebra ℚ H.AssociatedGraded) : Prop :=
  ∃ (m : ℕ) (E P R : H.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (v : ι → H.AssociatedGraded),
    0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ E * P * R = X ∧
    H.SymbolSlowBound b ω hH (fun _ => 1) side (Real.exp p) E ∧
    H.SymbolRationalGrid b ω hH (fun _ => 1) m R ∧
    Submodule.span ℚ (Set.range v) = U.toSubmodule ∧
    BasisGradedSubmodule (H.associatedGradedBasis b ω hH) ω U.toSubmodule ∧
    (∀ i j, rationalLogHeight ((H.associatedGradedBasis b ω hH).repr (v i) j) ≤ p) ∧
    (∀ x ∈ U, basisGradeProjection (H.associatedGradedBasis b ω hH) ω s x = x →
      H.gradedFrequency b ω hH η x = 0) ∧
    P.coord ∈ realificationLieSubalgebra (H.symbolPointwiseSubalgebra b ω hH (fun _ => 1) U)

theorem ControlledSymbolFactorization.exists_fastWitness
    {η : V →ₗ[ℚ] ℚ} {side : σ → ℝ}
    {X : H.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p : ℝ}
    (h : H.ControlledSymbolFactorization b ω hH η side X p) :
    ∃ U, H.ControlledSymbolFactorizationAtFast b ω hH η side X p U := by
  obtain ⟨m, E, P, R, U, v, hdata⟩ := h
  exact ⟨U, m, E, P, R, v, hdata⟩

theorem ControlledSymbolFactorizationAtFast.graded_top_frequency
    {η : V →ₗ[ℚ] ℚ} {side : σ → ℝ}
    {X : H.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p : ℝ}
    {U : LieSubalgebra ℚ H.AssociatedGraded}
    (h : H.ControlledSymbolFactorizationAtFast b ω hH η side X p U) :
    ∀ x ∈ U, basisGradeProjection (H.associatedGradedBasis b ω hH) ω s x = x →
      H.gradedFrequency b ω hH η x = 0 := by
  obtain ⟨m, E, P, R, v, hm, hmp, heq, hE, hR, hv, hgraded, hheight, hzero, hP⟩ := h
  exact hzero

end ControlledWitness

section GradedIntersection

variable {V J : Type*} {P : J → Type*} [LieRing V] [LieAlgebra ℚ V]
  [∀ j, LieRing (P j)] [∀ j, LieAlgebra ℚ (P j)] {s : ℕ}
  (H : NilpotentLieFiltration V s) (G : ∀ j, NilpotentLieFiltration (P j) s)
  (φ : ∀ j, V →ₗ⁅ℚ⁆ P j)
  (hφ : ∀ j k, ∀ x ∈ H.layer k, φ j x ∈ (G j).layer k)

noncomputable def joinedGradedPairFast
    (U : ∀ j, LieSubalgebra ℚ (G j).AssociatedGraded) (js : List J) :
    LieSubalgebra ℚ H.AssociatedGraded :=
  ⨅ j : {j // j ∈ js}, (U j.val).comap (H.associatedGradedMap (G j.val) (φ j.val) (hφ j.val))

theorem joinedGradedPairFast_refiltered_mem
    (U : ∀ j, LieSubalgebra ℚ (G j).AssociatedGraded) (js : List J)
    (k : ℕ) (x : V) (hx : x ∈ H.gradedRefiltrationLayer
      (H.joinedGradedPairFast G φ hφ U js) k) (j : J) (hj : j ∈ js) :
    φ j x ∈ (G j).gradedRefiltrationLayer (U j) k := by
  obtain ⟨hxH, hxU⟩ := (H.mem_gradedRefiltrationLayer _ k x).mp hx
  have hpiece : H.associatedGradedMap (G j) (φ j) (hφ j)
      (H.associatedGradedPieceMap k ⟨x, hxH⟩) ∈ U j :=
    (iInf_le (fun a : {j // j ∈ js} =>
      (U a.val).comap (H.associatedGradedMap (G a.val) (φ a.val) (hφ a.val))) ⟨j, hj⟩) hxU
  apply ((G j).mem_gradedRefiltrationLayer (U j) k (φ j x)).mpr
  refine ⟨hφ j k x hxH, ?_⟩
  simpa only [H.associatedGradedMap_piece] using hpiece

theorem joinedGradedPairFast_top_frequency
    {ι : J → Type*} (b : ∀ j, Basis (ι j) ℚ (P j)) (ω : ∀ j, ι j → ℕ)
    (hG : ∀ j k, (G j).layer k = Submodule.span ℚ (b j '' {i | k ≤ ω j i}))
    (U : ∀ j, LieSubalgebra ℚ (G j).AssociatedGraded) (js : List J)
    (η : ∀ j, P j →ₗ[ℚ] ℚ)
    (hzero : ∀ j ∈ js, ∀ a ∈ U j,
      basisGradeProjection ((G j).associatedGradedBasis (b j) (ω j) (hG j)) (ω j) s a = a →
      (G j).gradedFrequency (b j) (ω j) (hG j) (η j) a = 0)
    (x : V) (hx : x ∈ H.gradedRefiltrationLayer
      (H.joinedGradedPairFast G φ hφ U js) s) (j : J) (hj : j ∈ js) :
    η j (φ j x) = 0 :=
  (G j).frequency_zero_on_refiltered_top (b j) (ω j) (hG j) (U j) (η j) (hzero j hj)
    (φ j x) (H.joinedGradedPairFast_refiltered_mem G φ hφ U js s x hx j hj)

end GradedIntersection

section PairConstraints

variable {L W : Type u} {J Y : Type*} {M : J → Type u}
  [LieRing L] [LieAlgebra ℚ L] [LieRing W] [LieAlgebra ℚ W]
  [LieRing Y] [LieAlgebra ℚ Y]
  [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {s : ℕ}
  (F : NilpotentLieFiltration L s) (H : NilpotentLieFiltration (L × W) s)
  (G : ∀ j, NilpotentLieFiltration (PairAlgebra L (M j)) s)
  (ρ : ∀ j, W →ₗ⁅ℚ⁆ M j)
  (hproj : ∀ j k, ∀ x ∈ H.layer k, joinedPairProjection (ρ j) x ∈ (G j).layer k)
  {ι : J → Type*} (b : ∀ j, Basis (ι j) ℚ (PairAlgebra L (M j)))
  (ω : ∀ j, ι j → ℕ)
  (hG : ∀ j k, (G j).layer k = Submodule.span ℚ (b j '' {i | k ≤ ω j i}))
  (U : ∀ j, LieSubalgebra ℚ (G j).AssociatedGraded) (js : List J)
  (eta : J → L →ₗ[ℚ] ℚ) (theta : ∀ j, M j →ₗ[ℚ] ℚ)
  (hzero : ∀ j ∈ js, ∀ a ∈ U j,
    basisGradeProjection ((G j).associatedGradedBasis (b j) (ω j) (hG j)) (ω j) s a = a →
    (G j).gradedFrequency (b j) (ω j) (hG j) (pairFrequency (eta j) (theta j)) a = 0)
  (hfst : ∀ x ∈ H.layer s, x.1 ∈ F.layer s)

include b ω hG hzero hfst

theorem joinedPairFastTop_le :
    H.gradedRefiltrationLayer
      (H.joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js) s ≤
      F.joinedFrequencyTop eta js (fun j => (theta j).comp (ρ j).toLinearMap) := by
  intro x hx
  apply (F.mem_joinedFrequencyTop eta js _ x).mpr
  refine ⟨hfst x (H.gradedRefiltrationLayer_le _ s hx), ?_⟩
  intro j hj
  have hz := H.joinedGradedPairFast_top_frequency G
    (fun j => joinedPairProjection (ρ j)) hproj b ω hG U js
    (fun j => pairFrequency (eta j) (theta j)) hzero x hx j hj
  simpa only [pairFrequency_joinedPairProjection, LinearMap.comp_apply,
    LieHom.coe_toLinearMap] using hz

theorem joinedPairFastTop_quotient_le (π : L →ₗ⁅ℚ⁆ Y) :
    (H.gradedRefiltrationLayer
      (H.joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js) s).map
      (F.pivotProductQuotientMap π eta js).toLinearMap ≤
      F.joinedFrequencyQuotientTop π eta js (fun j => (theta j).comp (ρ j).toLinearMap) := by
  exact Submodule.map_mono (F.joinedPairFastTop_le H G ρ hproj b ω hG U js eta theta hzero hfst)

theorem joinedPairFastTop_quotient_kernel_eq_zero (π : L →ₗ⁅ℚ⁆ Y)
    (x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W)
    (hx : x ∈ (H.gradedRefiltrationLayer
      (H.joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js) s).map
      (F.pivotProductQuotientMap π eta js).toLinearMap)
    (hkernel : F.pivotProductMarkedMap π eta js x = 0) : x = 0 :=
  F.joinedFrequencyQuotientTop_kernel_eq_zero π eta js
    (fun j => (theta j).comp (ρ j).toLinearMap) x
    (F.joinedPairFastTop_quotient_le H G ρ hproj b ω hG U js eta theta hzero hfst π hx) hkernel

end PairConstraints

section ActualFactorizations

theorem exists_joinedPairFastTop_of_controlled_factorizations
    {L W : Type u} {J Y σ : Type*} {M : J → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing W] [LieAlgebra ℚ W]
    [LieRing Y] [LieAlgebra ℚ Y]
    [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {s : ℕ}
    (F : NilpotentLieFiltration L s) (H : NilpotentLieFiltration (L × W) s)
    (G : ∀ j, NilpotentLieFiltration (PairAlgebra L (M j)) s)
    (ρ : ∀ j, W →ₗ⁅ℚ⁆ M j)
    (hproj : ∀ j k, ∀ x ∈ H.layer k, joinedPairProjection (ρ j) x ∈ (G j).layer k)
    {ι : J → Type*} (b : ∀ j, Basis (ι j) ℚ (PairAlgebra L (M j)))
    (ω : ∀ j, ι j → ℕ)
    (hG : ∀ j k, (G j).layer k = Submodule.span ℚ (b j '' {i | k ≤ ω j i}))
    (js : List J) (eta : J → L →ₗ[ℚ] ℚ) (theta : ∀ j, M j →ₗ[ℚ] ℚ)
    (side : σ → ℝ) (X : ∀ j, (G j).RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ)
    (hfactor : ∀ j, (G j).ControlledSymbolFactorization (b j) (ω j) (hG j)
      (pairFrequency (eta j) (theta j)) side (X j) p)
    (hfst : ∀ x ∈ H.layer s, x.1 ∈ F.layer s) (π : L →ₗ⁅ℚ⁆ Y) :
    ∃ U : ∀ j, LieSubalgebra ℚ (G j).AssociatedGraded,
      (∀ j, (G j).ControlledSymbolFactorizationAtFast (b j) (ω j) (hG j)
        (pairFrequency (eta j) (theta j)) side (X j) p (U j)) ∧
      (H.gradedRefiltrationLayer
        (H.joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js) s).map
        (F.pivotProductQuotientMap π eta js).toLinearMap ≤
        F.joinedFrequencyQuotientTop π eta js (fun j => (theta j).comp (ρ j).toLinearMap) ∧
      ∀ x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W,
        x ∈ (H.gradedRefiltrationLayer
          (H.joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js) s).map
          (F.pivotProductQuotientMap π eta js).toLinearMap →
        F.pivotProductMarkedMap π eta js x = 0 → x = 0 := by
  choose U hU using fun j => (hfactor j).exists_fastWitness (G j) (b j) (ω j) (hG j)
  have hzero (j : J) (_hj : j ∈ js) :=
    (hU j).graded_top_frequency (G j) (b j) (ω j) (hG j)
  exact ⟨U, hU,
    F.joinedPairFastTop_quotient_le H G ρ hproj b ω hG U js eta theta hzero hfst π,
    F.joinedPairFastTop_quotient_kernel_eq_zero H G ρ hproj b ω hG U js eta theta hzero hfst π⟩

end ActualFactorizations

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module RationalFilteredNilmanifold

section GradedIntersection

variable {V J κ : Type*} {P : J → Type*} [LieRing V] [LieAlgebra ℚ V]
  [∀ j, LieRing (P j)] [∀ j, LieAlgebra ℚ (P j)] {s : ℕ}
  (H : NilpotentLieFiltration V s) (G : ∀ j, NilpotentLieFiltration (P j) s)
  (e : Basis κ ℚ V) (μ : κ → ℕ)
  (hH : ∀ k, H.layer k = Submodule.span ℚ (e '' {i | k ≤ μ i}))
  (φ : ∀ j, V →ₗ⁅ℚ⁆ P j)
  (hφ : ∀ j k, ∀ x ∈ H.layer k, φ j x ∈ (G j).layer k)
  {ι : J → Type*} (b : ∀ j, Basis (ι j) ℚ (P j)) (ω : ∀ j, ι j → ℕ)
  (hG : ∀ j k, (G j).layer k = Submodule.span ℚ (b j '' {i | k ≤ ω j i}))
  (U : ∀ j, LieSubalgebra ℚ (G j).AssociatedGraded) (js : List J)

theorem joinedGradedPairFast_graded
    (hU : ∀ j ∈ js, BasisGradedSubmodule
      ((G j).associatedGradedBasis (b j) (ω j) (hG j)) (ω j) (U j).toSubmodule) :
    BasisGradedSubmodule (H.associatedGradedBasis e μ hH) μ
      (H.joinedGradedPairFast G φ hφ U js).toSubmodule := by
  intro k x hx
  change basisGradeProjection (H.associatedGradedBasis e μ hH) μ k x ∈
    H.joinedGradedPairFast G φ hφ U js
  apply (lieSubalgebra_mem_iInf _ _).mpr
  intro j
  have hxj := (iInf_le (fun a : {j // j ∈ js} =>
    (U a.val).comap (H.associatedGradedMap (G a.val) (φ a.val) (hφ a.val))) j) hx
  exact H.associatedGradedMap_comap_graded (G j.val) e μ hH
    (b j.val) (ω j.val) (hG j.val) (φ j.val) (hφ j.val) (U j.val)
    (hU j.val j.property) k x hxj

end GradedIntersection

section ActualPivotQuotient

variable {L W : Type u} {J Y κ κQ : Type*} {M : J → Type u}
  [LieRing L] [LieAlgebra ℚ L] [LieRing W] [LieAlgebra ℚ W]
  [LieRing Y] [LieAlgebra ℚ Y]
  [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {s : ℕ}
  (F : NilpotentLieFiltration L s) (P : NilpotentLieFiltration W s)
  (G : ∀ j, NilpotentLieFiltration (PairAlgebra L (M j)) s)
  (ρ : ∀ j, W →ₗ⁅ℚ⁆ M j)
  (hproj : ∀ j k, ∀ x ∈ (F.prod P).layer k,
    joinedPairProjection (ρ j) x ∈ (G j).layer k)
  (e : Basis κ ℚ (L × W)) (μ : κ → ℕ)
  (hH : ∀ k, (F.prod P).layer k = Submodule.span ℚ (e '' {i | k ≤ μ i}))
  {ι : J → Type*} (b : ∀ j, Basis (ι j) ℚ (PairAlgebra L (M j)))
  (ω : ∀ j, ι j → ℕ)
  (hG : ∀ j k, (G j).layer k = Submodule.span ℚ (b j '' {i | k ≤ ω j i}))
  (U : ∀ j, LieSubalgebra ℚ (G j).AssociatedGraded) (js : List J)
  (hU : ∀ j ∈ js, BasisGradedSubmodule
    ((G j).associatedGradedBasis (b j) (ω j) (hG j)) (ω j) (U j).toSubmodule)
  (eta : J → L →ₗ[ℚ] ℚ) (theta : ∀ j, M j →ₗ[ℚ] ℚ)
  (π : L →ₗ⁅ℚ⁆ Y)
  (q : Basis κQ ℚ ((L ⧸ F.pivotAnnihilatorIdeal π eta js) × W)) (ν : κQ → ℕ)
  (hQ : ∀ k, (F.pivotProductQuotientFiltration π eta js P).layer k =
    Submodule.span ℚ (q '' {i | k ≤ ν i}))

noncomputable def joinedPairQuotientFast :
    LieSubalgebra ℚ (F.pivotProductQuotientFiltration π eta js P).AssociatedGraded :=
  ((F.prod P).joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js).map
    ((F.prod P).associatedGradedMap (F.pivotProductQuotientFiltration π eta js P)
      (F.pivotProductQuotientMap π eta js)
      (F.pivotProductQuotientMap_mem_layer π eta js P))

include e μ hH b ω hG hU q ν hQ in

theorem joinedPairQuotientFast_layer_eq (k : ℕ) :
    (F.pivotProductQuotientFiltration π eta js P).gradedRefiltrationLayer
      (F.joinedPairQuotientFast P G ρ hproj U js eta π) k =
    ((F.prod P).gradedRefiltrationLayer
      ((F.prod P).joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js) k).map
      (F.pivotProductQuotientMap π eta js).toLinearMap := by
  symm
  exact (F.prod P).gradedRefiltrationLayer_map
    (F.pivotProductQuotientFiltration π eta js P) e μ hH q ν hQ
    (F.pivotProductQuotientMap π eta js) (F.pivotProductQuotientMap_mem_layer π eta js P)
    _ ((F.prod P).joinedGradedPairFast_graded G e μ hH
      (fun j => joinedPairProjection (ρ j)) hproj b ω hG U js hU)
    (F.pivotProductQuotientMap_layer_surjective π eta js P) k

include e μ hH b ω hG hU q ν hQ in
theorem joinedPairQuotientFast_graded :
    BasisGradedSubmodule
      ((F.pivotProductQuotientFiltration π eta js P).associatedGradedBasis q ν hQ) ν
      (F.joinedPairQuotientFast P G ρ hproj U js eta π).toSubmodule :=
  (F.prod P).associatedGradedMap_image_graded
    (F.pivotProductQuotientFiltration π eta js P) e μ hH q ν hQ
    (F.pivotProductQuotientMap π eta js) (F.pivotProductQuotientMap_mem_layer π eta js P)
    _ ((F.prod P).joinedGradedPairFast_graded G e μ hH
      (fun j => joinedPairProjection (ρ j)) hproj b ω hG U js hU)

include e μ hH b ω hG hU q ν hQ in

theorem joinedPairQuotientFast_layer_surjective
    (k : ℕ)
    (y : (F.pivotProductQuotientFiltration π eta js P).gradedRefiltrationSubalgebra
      (F.joinedPairQuotientFast P G ρ hproj U js eta π))
    (hy : y ∈ ((F.pivotProductQuotientFiltration π eta js P).gradedRefiltration
      (F.joinedPairQuotientFast P G ρ hproj U js eta π)).layer k) :
    ∃ x ∈ ((F.prod P).gradedRefiltration
      ((F.prod P).joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js)).layer k,
      (F.prod P).gradedRefiltrationMap (F.pivotProductQuotientFiltration π eta js P)
        (F.pivotProductQuotientMap π eta js) (F.pivotProductQuotientMap_mem_layer π eta js P)
        ((F.prod P).joinedGradedPairFast G (fun j => joinedPairProjection (ρ j)) hproj U js) x = y :=
  (F.prod P).gradedRefiltrationMap_layer_surjective
    (F.pivotProductQuotientFiltration π eta js P) e μ hH q ν hQ
    (F.pivotProductQuotientMap π eta js) (F.pivotProductQuotientMap_mem_layer π eta js P)
    _ ((F.prod P).joinedGradedPairFast_graded G e μ hH
      (fun j => joinedPairProjection (ρ j)) hproj b ω hG U js hU)
    (F.pivotProductQuotientMap_layer_surjective π eta js P) k y hy

include e μ hH b ω hG hU q ν hQ in

theorem joinedPairQuotientFast_top_le
    (hzero : ∀ j ∈ js, ∀ a ∈ U j,
      basisGradeProjection ((G j).associatedGradedBasis (b j) (ω j) (hG j)) (ω j) s a = a →
      (G j).gradedFrequency (b j) (ω j) (hG j) (pairFrequency (eta j) (theta j)) a = 0) :
    (F.pivotProductQuotientFiltration π eta js P).gradedRefiltrationLayer
      (F.joinedPairQuotientFast P G ρ hproj U js eta π) s ≤
      F.joinedFrequencyQuotientTop π eta js (fun j => (theta j).comp (ρ j).toLinearMap) := by
  rw [F.joinedPairQuotientFast_layer_eq P G ρ hproj e μ hH b ω hG U js hU eta π q ν hQ s]
  exact F.joinedPairFastTop_quotient_le (F.prod P) G ρ hproj b ω hG U js eta theta hzero
    (fun _ hx => hx.1) π

include e μ hH b ω hG hU q ν hQ in

theorem joinedPairQuotientFast_top_kernel_eq_zero
    (hzero : ∀ j ∈ js, ∀ a ∈ U j,
      basisGradeProjection ((G j).associatedGradedBasis (b j) (ω j) (hG j)) (ω j) s a = a →
      (G j).gradedFrequency (b j) (ω j) (hG j) (pairFrequency (eta j) (theta j)) a = 0)
    (x : (L ⧸ F.pivotAnnihilatorIdeal π eta js) × W)
    (hx : x ∈ (F.pivotProductQuotientFiltration π eta js P).gradedRefiltrationLayer
      (F.joinedPairQuotientFast P G ρ hproj U js eta π) s)
    (hkernel : F.pivotProductMarkedMap π eta js x = 0) : x = 0 :=
  F.joinedFrequencyQuotientTop_kernel_eq_zero π eta js
    (fun j => (theta j).comp (ρ j).toLinearMap) x
    (F.joinedPairQuotientFast_top_le P G ρ hproj e μ hH b ω hG U js hU eta theta π q ν hQ hzero hx)
    hkernel

end ActualPivotQuotient

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativePairAffineCellStepDrop
noncomputable section
namespace OAI

universe u

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial
open scoped TensorProduct BigOperators

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold M s e)
    {σ τ ι : Type*}

theorem pairOrbit_substitute_log {w : σ → ℕ} {v : τ → ℕ}
    (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w)
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) :
    (pairOrbit D E
      (D.filtration.realification.polynomialOrbitSubstitute f hf p)
      (E.filtration.realification.polynomialOrbitSubstitute f hf q)).log =
      VectorPolynomial.substitute f (pairOrbit D E p q).log := by
  simp only [pairOrbit, NilpotentLieFiltration.piRealOrbit,
    NilpotentLieFiltration.PolynomialOrbit.log, NilpotentLieFiltration.polynomialOrbitOfLog, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> exact VectorPolynomial.map_substitute f _ _

theorem pairOrbitSymbol_scalarAffine_substitute
    (p : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (q : E.filtration.realification.PolynomialOrbit (fun _ : σ => 1))
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (r : ℚ) (shift : σ → ℚ) :
    pairOrbitSymbol D E
      (D.filtration.realification.polynomialOrbitSubstitute
        (scalarAffinePolynomial r shift) (scalarAffinePolynomial_support r shift) p)
      (E.filtration.realification.polynomialOrbitSubstitute
        (scalarAffinePolynomial r shift) (scalarAffinePolynomial_support r shift) q) b ω hF =
      (pi (pairModels D E)).filtration.realPolynomialSymbolDilationHom (fun _ => 1) r
        (pairOrbitSymbol D E p q b ω hF) := by
  apply NilpotentLieBCHGroup.ext
  change (pi (pairModels D E)).filtration.realSymbolOfPolynomial b ω hF (fun _ => 1)
      (pairOrbit D E _ _).log =
    (pi (pairModels D E)).filtration.realPolynomialSymbolDilation (fun _ => 1) r
      ((pi (pairModels D E)).filtration.realSymbolOfPolynomial b ω hF (fun _ => 1)
        (pairOrbit D E p q).log)
  rw [pairOrbit_substitute_log, VectorPolynomial.substitute_scalarAffinePolynomial]
  apply NilpotentLieFiltration.realSymbolOfPolynomial_affine
  · exact fun _ => Nat.zero_lt_one
  · exact (pairOrbit D E p q).adapted

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]

theorem pairOrbitSymbol_scalarAffinePullback
    (V : D.Niltest (fun _ : σ => 1)) (W : E.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (r : ℚ) (shift : σ → ℚ) :
    pairOrbitSymbol D E (V.scalarAffinePullback r shift).orbit
      (W.scalarAffinePullback r shift).orbit b ω hF =
      (pi (pairModels D E)).filtration.realPolynomialSymbolDilationHom (fun _ => 1) r
        (pairOrbitSymbol D E V.orbit W.orbit b ω hF) :=
  pairOrbitSymbol_scalarAffine_substitute D E V.orbit W.orbit b ω hF r shift

theorem pairOrbitSymbol_scalarAffinePullback_inverse_stride
    (V : D.Niltest (fun _ : σ => 1)) (W : E.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (Q : ℕ) (hQ : 0 < Q) (shift : σ → ℚ) :
    (pi (pairModels D E)).filtration.realPolynomialSymbolDilationHom (fun _ => 1) ((Q : ℚ)⁻¹)
      (pairOrbitSymbol D E (V.scalarAffinePullback Q shift).orbit
        (W.scalarAffinePullback Q shift).orbit b ω hF) =
      pairOrbitSymbol D E V.orbit W.orbit b ω hF := by
  rw [pairOrbitSymbol_scalarAffinePullback]
  apply NilpotentLieBCHGroup.ext
  simp only [NilpotentLieFiltration.realPolynomialSymbolDilationHom_coord,
    ← NilpotentLieFiltration.realPolynomialSymbolDilation_mul,
    inv_mul_cancel₀ (show (Q : ℚ) ≠ 0 by exact_mod_cast hQ.ne'),
    NilpotentLieFiltration.realPolynomialSymbolDilation_one]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem ControlledSymbolFactorizationAtFast.dilate_ratio
    {η : L →ₗ[ℚ] ℚ} {S T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p q r : ℝ}
    {U : LieSubalgebra ℚ F.AssociatedGraded}
    (h : F.ControlledSymbolFactorizationAtFast b ω hF η S X p U)
    (a : ℤ) (d : ℕ) (ha : a ≠ 0) (hd : 0 < d)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hdr : (d : ℝ) ≤ Real.exp r)
    (hphysical : ∀ i, Real.exp (-q) * (|(((a : ℚ) / d : ℚ) : ℝ)| * T i) ≤ S i) :
    F.ControlledSymbolFactorizationAtFast b ω hF η T
      (F.realPolynomialSymbolDilationHom (fun _ => 1) ((a : ℚ) / d) X)
      (p + (s : ℝ) * (q + r)) U := by
  obtain ⟨m, E, P, R, v, hm, hmp, hprod, hE, hR, hv, hgraded, hh, hzero, hP⟩ := h
  have hf : F.SymbolFactorizationIn b ω hF S X p m U :=
    ⟨E, P, R, hprod, hE, hR, hP⟩
  have hcost : p + (s : ℝ) * q ≤ p + (s : ℝ) * (q + r) := by
    have := mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) hr
    nlinarith
  have hp : p ≤ p + (s : ℝ) * (q + r) := le_add_of_nonneg_right (by positivity)
  obtain ⟨E', P', R', hprod', hE', hR', hP'⟩ :=
    (SymbolFactorizationIn.dilate_ratio F b ω hF hf a d ha hd hS hT hq hphysical).mono
      F b ω hF hcost hT
  refine ⟨m * d ^ s, E', P', R', v, Nat.mul_pos hm (pow_pos hd _), ?_, hprod',
    hE', hR', hv, hgraded, (fun i j => (hh i j).trans hp), hzero, hP'⟩
  calc
    ((m * d ^ s : ℕ) : ℝ) = (m : ℝ) * (d : ℝ) ^ s := by push_cast; rfl
    _ ≤ Real.exp p * (Real.exp r) ^ s :=
      mul_le_mul hmp (pow_le_pow_left₀ (Nat.cast_nonneg d) hdr s)
        (by positivity) (Real.exp_pos p).le
    _ = Real.exp (p + (s : ℝ) * r) := by rw [← Real.exp_nat_mul, Real.exp_add]
    _ ≤ Real.exp (p + (s : ℝ) * (q + r)) := by
      apply Real.exp_le_exp.mpr
      have := mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) hq
      nlinarith

theorem ControlledSymbolFactorization.dilate_ratio
    {η : L →ₗ[ℚ] ℚ} {S T : σ → ℝ}
    {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)} {p q r : ℝ}
    (h : F.ControlledSymbolFactorization b ω hF η S X p)
    (a : ℤ) (d : ℕ) (ha : a ≠ 0) (hd : 0 < d)
    (hS : ∀ i, 0 < S i) (hT : ∀ i, 0 < T i) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hdr : (d : ℝ) ≤ Real.exp r)
    (hphysical : ∀ i, Real.exp (-q) * (|(((a : ℚ) / d : ℚ) : ℝ)| * T i) ≤ S i) :
    F.ControlledSymbolFactorization b ω hF η T
      (F.realPolynomialSymbolDilationHom (fun _ => 1) ((a : ℚ) / d) X)
      (p + (s : ℝ) * (q + r)) := by
  obtain ⟨U, hU⟩ := h.exists_fastWitness F b ω hF
  obtain ⟨m, E, P, R, v, hdata⟩ :=
    hU.dilate_ratio F b ω hF a d ha hd hS hT hq hr hdr hphysical
  exact ⟨m, E, P, R, U, v, hdata⟩

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem scalarAffineCell_controlled_factorization_to_original
    (T : D.Niltest (fun _ : σ => 1))
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (Q : ℕ) (hQ : 0 < Q) (shift : σ → ℚ)
    {η : L →ₗ[ℚ] ℚ} {S H : σ → ℝ} {p q r : ℝ}
    (h : D.filtration.ControlledSymbolFactorization b ω hF η S
      ((T.scalarAffinePullback Q shift).symbol b ω hF) p)
    (hS : ∀ i, 0 < S i) (hH : ∀ i, 0 < H i) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hQr : (Q : ℝ) ≤ Real.exp r)
    (hphysical : ∀ i, Real.exp (-q) * (H i / (Q : ℝ)) ≤ S i) :
    D.filtration.ControlledSymbolFactorization b ω hF η H (T.symbol b ω hF)
      (p + (s : ℝ) * (q + r)) := by
  have hQreal : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hratio (i : σ) :
      Real.exp (-q) * (|(((1 : ℚ) / Q : ℚ) : ℝ)| * H i) ≤ S i := by
    convert hphysical i using 1
    push_cast
    rw [abs_div, abs_one, abs_of_pos hQreal]
    ring
  have hf := h.dilate_ratio D.filtration b ω hF 1 Q (by norm_num) hQ hS hH hq hr hQr hratio
  rw [Int.cast_one, one_div,
    T.scalarAffinePullback_symbol_inverse_stride b ω hF Q hQ shift] at hf
  exact hf

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_native_pair_affine_cell_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (V : D.Niltest (fun _ : σ => 1)) (W : E.Niltest (fun _ : σ => 1))
      {p q r : ℝ} (_hp : 2 ≤ p) (_hq : 0 ≤ q) (_hr : 0 ≤ r)
      (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p)
      (Q : ℕ) (_hQ : 0 < Q) (_hQr : (Q : ℝ) ≤ Real.exp r) (shift : σ → ℤ)
      (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ)
      (_hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
      (_hθheight : ∀ i, rationalLogHeight (θ (E.basis i)) ≤ p)
      (_hη : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        V.observable (z • x) = CircleFourier.character
          ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x)
      (_hθ : ∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
        W.observable (z • x) = CircleFourier.character
          ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x)
      (origin : σ → ℤ) (lengths : σ → ℕ) (H : σ → ℝ)
      (_hlen : ∀ i, 0 < lengths i) (_hH : ∀ i, 0 < H i)
      (_hσ : (Fintype.card σ : ℝ) ≤ p)
      (_hlarge : ∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ))
      (_hphysical : ∀ i, Real.exp (-q) * (H i / (Q : ℝ)) ≤ lengths i)
      (_hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths,
        V.eval (fun i => (Q : ℤ) * x i + shift i) *
          W.eval (fun i => (Q : ℤ) * x i + shift i)‖),
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra L M))) ℚ (PairAlgebra L M))
        (ω : Fin (finrank ℚ (PairAlgebra L M)) → ℕ)
        (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (b '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
          (pairFrequency η θ) H (pairOrbitSymbol D E V.orbit W.orbit b ω hF)
          ((p + C) ^ C + (s : ℝ) * (q + r)) := by
  obtain ⟨C, hC, hstep⟩ := exists_native_pair_positive_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro σ _ _ L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W p q r hp hq hr hV hW
    Q hQ hQr shift η θ hηheight hθheight hη hθ origin lengths H hlen hH hσ hlarge hphysical hbias
  let V' := V.scalarAffinePullback (Q : ℚ) (fun i => (shift i : ℚ))
  let W' := W.scalarAffinePullback (Q : ℚ) (fun i => (shift i : ℚ))
  have hV' : V'.ComplexityLE p := hV
  have hW' : W'.ComplexityLE p := hW
  obtain ⟨b, ω, hF, hb, hfactor⟩ := hstep D E V' W' hp hV' hW'
  have hevalV (x : σ → ℤ) : V'.eval x =
      V.eval (fun i => (Q : ℤ) * x i + shift i) := by
    exact_mod_cast V.scalarAffinePullback_eval_integer (Q : ℤ) shift x
  have hevalW (x : σ → ℤ) : W'.eval x =
      W.eval (fun i => (Q : ℤ) * x i + shift i) := by
    exact_mod_cast W.scalarAffinePullback_eval_integer (Q : ℤ) shift x
  have hc := hfactor η θ hηheight hθheight hη hθ origin lengths hlen hσ hlarge
    (by simpa only [hevalV, hevalW] using hbias)
  have hQreal : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hratio (i : σ) :
      Real.exp (-q) * (|(((1 : ℚ) / Q : ℚ) : ℝ)| * H i) ≤ (lengths i : ℝ) := by
    convert hphysical i using 1
    push_cast
    rw [abs_div, abs_one, abs_of_pos hQreal]
    ring
  have hf := hc.dilate_ratio (pi (pairModels D E)).filtration b ω hF 1 Q
    (by norm_num) hQ (fun i => by exact_mod_cast hlen i) hH hq hr hQr hratio
  refine ⟨b, ω, hF, hb, ?_⟩

  simpa only [Int.cast_one, one_div, V', W',
    pairOrbitSymbol_scalarAffinePullback_inverse_stride D E V W b ω hF Q hQ
      (fun i => (shift i : ℚ))] using hf

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ControlledProjectionUniformBudget
noncomputable section
namespace OAI

universe u

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem realificationLieSubalgebra_comap {L M : Type*}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    (U : LieSubalgebra ℚ M) (φ : L →ₗ⁅ℚ⁆ M) :
    realificationLieSubalgebra (U.comap φ) =
      (realificationLieSubalgebra U).comap (realificationLieHom φ) := by
  apply LieSubalgebra.toSubmodule_injective
  exact realification_comap U.toSubmodule φ.toLinearMap

namespace NilpotentLieFiltration

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (f : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

noncomputable def realSymbolProjection (w : σ → ℕ) :
    F.RealPolynomialSymbolGroup w →* G.RealPolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (hM := G.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (F.filteredPolynomialSymbolMap G φ hφ w)

theorem exists_symbolFactorizationIn_projection_pullback
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hrows : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω ⊕
      SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ p)
    (hcols : ((Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) *
      Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (U : LieSubalgebra ℚ G.AssociatedGraded)
    (hfactor : G.SymbolFactorizationIn f ν hG T
      (F.realSymbolProjection G φ hφ (fun _ => 1) X) p l U) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (((p + 2) ^ 10 + 2) ^ 36) ∧ l ∣ m ∧
      F.SymbolFactorizationIn e ω hF T X (((p + 2) ^ 10 + 2) ^ 18 + p) m
        (U.comap (F.associatedGradedMap G φ hφ)) := by
  classical
  let w : σ → ℕ := fun _ => 1
  let B := F.polynomialSymbolBasis e ω hF w
  let C := G.polynomialSymbolBasis f ν hG w
  let ψ := F.filteredPolynomialSymbolMap G φ hφ w
  have hψ : Function.Surjective ψ :=
    F.filteredPolynomialSymbolMap_surjective G φ hφ w hsurj
  have himage : (⊤ : LieSubalgebra ℚ (F.PolynomialSymbol w)).map ψ = ⊤ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨x, rfl⟩ := hψ y
      exact ⟨x, trivial, rfl⟩
  have hb : ∀ j i, RationalHeightLE (B.repr (B j) i) H := by
    intro j i
    simp only [Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact rationalHeightLE_one hH
    · exact rationalHeightLE_zero hH
  obtain ⟨S, m, hm, hmp, hlm, hsolve, hslow, hgrid⟩ :=
    NilpotentLieBCHGroup.exists_controlled_fast_lift
      (F.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (G.polynomialSymbol_lowerCentralSeries_eq_bot w) B C
      (fun z => z.val.1) (fun z => z.val.1) ⊤ B B.span_eq
      (fun _ _ _ => trivial) ψ
      (fun i j hij => F.filteredPolynomialSymbolMap_monomial_blocks
        G e ω hF f ν hG φ hφ w j i hij)
      hH hl hb
      (fun i j => F.filteredPolynomialSymbolMap_basis_height
        G e ω hF f ν hG φ hφ w hH hentries j i)
      hp hrows hcols hHp hlp
  simp only [Basis.equivFun_apply] at hslow hgrid
  let lift := NilpotentLieBCHGroup.realLinearCoordinateLift
    (hL := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
    (hM := G.polynomialSymbol_lowerCentralSeries_eq_bot w) S
  have hright (g : G.RealPolynomialSymbolGroup w) :
      F.realSymbolProjection G φ hφ w (lift g) = g := by
    apply (hsolve g ?_).2
    change g.coord ∈ ((⊤ : LieSubalgebra ℚ (F.PolynomialSymbol w)).map ψ).toSubmodule.baseChange ℝ
    rw [himage]
    simp
  obtain ⟨E, P, R, hprod, hE, hR, hP⟩ := hfactor
  dsimp only [SymbolSlowBound, SymbolRationalGrid] at hE hR
  let middle := (lift E)⁻¹ * X * (lift R)⁻¹
  have hmiddle : F.realSymbolProjection G φ hφ w middle = P := by
    dsimp only [middle]
    rw [map_mul, map_mul, map_inv, map_inv, hright, hright, ← hprod]
    group
  refine ⟨m, hm, hmp, hlm, lift E, middle, lift R, ?_, ?_, ?_, ?_⟩
  · dsimp only [middle]; group
  · have h := hslow (monomialScale T) (monomialScale_pos T hT)
      (Real.exp p) (Real.exp_pos p).le E (by with_reducible exact hE)
    simp only [← Real.exp_add] at h
    dsimp only [SymbolSlowBound]
    with_reducible exact h
  · have h := hgrid R (by with_reducible exact hR)
    dsimp only [SymbolRationalGrid]
    with_reducible exact h
  · rw [← F.symbolPointwiseSubalgebra_comap G e ω hF f ν hG φ hφ w U,
      realificationLieSubalgebra_comap]
    change (F.realSymbolProjection G φ hφ w middle).coord ∈
      realificationLieSubalgebra (G.symbolPointwiseSubalgebra f ν hG w U)
    rw [hmiddle]
    with_reducible exact hP

end NilpotentLieFiltration
end Erdos3

end

section

universe v

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

variable {ι : Type v} {L₀ : Type u} {L : ι → Type u}
  [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]

def optionPairProjection (j : ι) :
    (∀ i : Option ι, optionLieSpace L₀ L i) →ₗ⁅ℚ⁆ PairAlgebra L₀ (L j) :=
  liePiMap (fun b => by
    cases b
    · exact liePiEval (some j)
    · exact liePiEval none)

@[simp] theorem optionPairProjection_true (j : ι)
    (x : ∀ i : Option ι, optionLieSpace L₀ L i) :
    optionPairProjection j x true = x none := rfl

@[simp] theorem optionPairProjection_false (j : ι)
    (x : ∀ i : Option ι, optionLieSpace L₀ L i) :
    optionPairProjection j x false = x (some j) := rfl

@[simp] theorem pairFrequency_optionPairProjection (j : ι)
    (η : L₀ →ₗ[ℚ] ℚ) (θ : L j →ₗ[ℚ] ℚ)
    (x : ∀ i : Option ι, optionLieSpace L₀ L i) :
    pairFrequency η θ (optionPairProjection j x) = η (x none) + θ (x (some j)) := by
  rw [pairFrequency_apply, optionPairProjection_true, optionPairProjection_false]

@[simp] theorem realification_optionPairProjection_true (j : ι)
    (x : ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i)) :
    realificationLieHom (liePiEval true) (realificationLieHom (optionPairProjection j) x) =
      realificationLieHom (liePiEval none) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]; rfl

@[simp] theorem realification_optionPairProjection_false (j : ι)
    (x : ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i)) :
    realificationLieHom (liePiEval false) (realificationLieHom (optionPairProjection j) x) =
      realificationLieHom (liePiEval (some j)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]; rfl

variable [Fintype ι] {s d₀ : ℕ} {d : ι → ℕ}
  (D₀ : RationalFilteredNilmanifold L₀ s d₀)
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (j : ι)

theorem optionPairProjection_layers (k : ℕ)
    (x : ∀ i : Option ι, optionLieSpace L₀ L i)
    (hx : x ∈ (optionProduct D₀ D).filtration.layer k) :
    optionPairProjection j x ∈ (pi (pairModels D₀ (D j))).filtration.layer k := by
  apply (mem_pi_layer (fun b => (pairModels D₀ (D j) b).filtration) k _).mpr
  intro b
  cases b
  · exact (mem_pi_layer (fun i => (optionFactors D₀ D i).filtration) k x).mp hx (some j)
  · exact (mem_pi_layer (fun i => (optionFactors D₀ D i).filtration) k x).mp hx none

theorem optionPairProjection_layer_surjective (k : ℕ) (x : PairAlgebra L₀ (L j))
    (hx : x ∈ (pi (pairModels D₀ (D j))).filtration.layer k) :
    ∃ y ∈ (optionProduct D₀ D).filtration.layer k, optionPairProjection j y = x := by
  classical
  let y : ∀ i : Option ι, optionLieSpace L₀ L i
    | none => x true
    | some i => Pi.single (M := L) j (x false) i
  refine ⟨y, ?_, ?_⟩
  · apply (mem_pi_layer (fun i => (optionFactors D₀ D i).filtration) k y).mpr
    intro i
    cases i with
    | none =>
      exact (mem_pi_layer (fun b => (pairModels D₀ (D j) b).filtration) k x).mp hx true
    | some i =>
      by_cases hij : i = j
      · subst i
        change Pi.single (M := L) j (x false) j ∈ (D j).filtration.layer k
        erw [Pi.single_eq_same]
        exact (mem_pi_layer (fun b => (pairModels D₀ (D j) b).filtration) k x).mp hx false
      · change Pi.single (M := L) j (x false) i ∈ (D i).filtration.layer k
        erw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  · funext b
    cases b
    · exact Pi.single_eq_same (M := L) j (x false)
    · rfl

theorem optionPairProjection_piRealOrbit_log {σ : Type*} {w : σ → ℕ}
    (g : ∀ i, (optionFactors D₀ D i).filtration.realification.PolynomialOrbit w) :
    VectorPolynomial.map
      ((realificationLieHom (optionPairProjection j)).toLinearMap.restrictScalars ℚ)
      (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g).log =
        (pairOrbit D₀ (D j) (g none) (g (some j))).log := by
  apply coefficients.injective
  ext α
  rw [coefficients_map]
  apply ((Pi.basis (fun b => (pairModels D₀ (D j) b).basis)).baseChange ℝ).repr.injective
  ext ⟨b, k⟩
  rw [realification_pi_basis_repr, realification_pi_basis_repr]
  change ((pairModels D₀ (D j) b).basis.baseChange ℝ).repr
    (realificationLieHom (liePiEval b) (realificationLieHom (optionPairProjection j)
      (coefficients (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g).log α))) k =
    ((pairModels D₀ (D j) b).basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval b)
        (coefficients (pairOrbit D₀ (D j) (g none) (g (some j))).log α)) k
  have hpair := piRealOrbit_coefficient (fun b => (pairModels D₀ (D j) b).filtration)
    (fun b => by cases b; exact g (some j); exact g none) α b
  change realificationLieHom (liePiEval b)
    (coefficients (pairOrbit D₀ (D j) (g none) (g (some j))).log α) = _ at hpair
  rw [hpair]
  cases b
  · rw [realification_optionPairProjection_false]
    exact congrArg (fun x => ((D j).basis.baseChange ℝ).repr x k)
      (piRealOrbit_coefficient (fun i => (optionFactors D₀ D i).filtration) g α (some j))
  · rw [realification_optionPairProjection_true]
    exact congrArg (fun x => (D₀.basis.baseChange ℝ).repr x k)
      (piRealOrbit_coefficient (fun i => (optionFactors D₀ D i).filtration) g α none)

variable {α β σ : Type*}
  (e : Basis α ℚ (∀ i : Option ι, optionLieSpace L₀ L i)) (ω : α → ℕ)
  (hF : ∀ k, (optionProduct D₀ D).filtration.layer k =
    Submodule.span ℚ (e '' {i | k ≤ ω i}))
  (b : Basis β ℚ (PairAlgebra L₀ (L j))) (ν : β → ℕ)
  (hG : ∀ k, (pi (pairModels D₀ (D j))).filtration.layer k =
    Submodule.span ℚ (b '' {i | k ≤ ν i}))

theorem optionPairProjection_jointOrbitSymbol {w : σ → ℕ}
    (g : ∀ i, (optionFactors D₀ D i).filtration.realification.PolynomialOrbit w) :
    (optionProduct D₀ D).filtration.realSymbolProjection
      (pi (pairModels D₀ (D j))).filtration
      (optionPairProjection j) (optionPairProjection_layers D₀ D j) w
      ((optionProduct D₀ D).filtration.realPolynomialSymbolHom e ω hF w
        ⟨⟨(piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g).log,
          (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g).property⟩⟩) =
      pairOrbitSymbol D₀ (D j) (g none) (g (some j)) b ν hG := by
  apply NilpotentLieBCHGroup.ext
  have h := (optionProduct D₀ D).filtration.realFilteredPolynomialSymbolMap_polynomial
    (pi (pairModels D₀ (D j))).filtration
    (optionPairProjection j) (optionPairProjection_layers D₀ D j)
    e ω hF b ν hG w
    ⟨(piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g).log,
      (piRealOrbit (fun i => (optionFactors D₀ D i).filtration) g).property⟩
  change _ = (pi (pairModels D₀ (D j))).filtration.realSymbolOfPolynomial b ν hG w
    (pairOrbit D₀ (D j) (g none) (g (some j))).log
  exact h.trans (congrArg
    ((pi (pairModels D₀ (D j))).filtration.realSymbolOfPolynomial b ν hG w)
    (optionPairProjection_piRealOrbit_log D₀ D j g))

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {J : Type*} [Fintype J] {L : Type u} {M : J → Type u}
  [LieRing L] [LieAlgebra ℚ L] [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
  {s d₀ : ℕ} {d : J → ℕ}
  (D : RationalFilteredNilmanifold L s d₀)
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (d j))

theorem optionPairProjection_native_logHeight (j : J)
    (x : ∀ i : Option J, optionLieSpace L M i) {p : ℝ}
    (hx : ∀ k, rationalLogHeight ((optionProduct D E).basis.repr x k) ≤ p) :
    ∀ k, rationalLogHeight ((pi (pairModels D (E j))).basis.repr
      (optionPairProjection j x) k) ≤ p := by
  intro k
  rw [productFinBasis_repr]
  generalize hz : (Fintype.equivFin (Σ b : Bool, Fin (Bool.rec (d j) d₀ b))).symm k = z
  rcases z with ⟨b, i⟩
  cases b
  · change rationalLogHeight ((E j).basis.repr (x (some j)) i) ≤ p
    exact (congrArg rationalLogHeight
      (productFinBasis_repr_component (optionFactors D E) x (some j) i)).le.trans (hx _)
  · change rationalLogHeight (D.basis.repr (x none) i) ≤ p
    exact (congrArg rationalLogHeight
      (productFinBasis_repr_component (optionFactors D E) x none i)).le.trans (hx _)

theorem optionPairProjection_adapted_logHeight {α β : Type*}
    (j : J) (e : Basis α ℚ (∀ i : Option J, optionLieSpace L M i))
    (b : Basis β ℚ (PairAlgebra L (M j))) {p : ℝ} (hp : 0 ≤ p)
    (hdim : (Fintype.card (Σ i : Bool, Fin (Bool.rec (d j) d₀ i)) : ℝ) ≤ p)
    (he : ∀ i k, rationalLogHeight ((optionProduct D E).basis.repr (e i) k) ≤ p)
    (hb : ∀ i k, rationalLogHeight (b.repr ((pi (pairModels D (E j))).basis i) k) ≤ p) :
    ∀ i k, rationalLogHeight (b.repr (optionPairProjection j (e i)) k) ≤ (p + 3) ^ 4 := by
  intro i k
  have hp' : 0 ≤ p + 1 := by linarith
  have hcoord := rational_basis_coordinates_logHeight (pi (pairModels D (E j))).basis b
    hp' (by simpa only [Fintype.card_fin] using hdim.trans (show p ≤ p + 1 by linarith))
    (ceil_exp_le_exp_add_one hp)
    (fun i k => rationalHeightLE_ceil_exp (hb i k)) (optionPairProjection j (e i))
    (fun k => (optionPairProjection_native_logHeight D E j (e i) (he i) k).trans
      (by linarith)) k
  convert hcoord using 1
  ring

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

noncomputable def controlledProjectionBudget (p : ℝ) : ℝ :=
  (((p + 2) ^ 10 + 2) ^ 36) + (((p + 2) ^ 10 + 2) ^ 18 + p) +
    (preimageBasisBudget p + 1)

variable {σ ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    (f : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem controlledSymbolFactorizationAtFast_projection_pullback
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hrows : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω ⊕
      SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ p)
    (hcols : ((Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) *
      Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (η : M →ₗ[ℚ] ℚ) (U : LieSubalgebra ℚ G.AssociatedGraded)
    (hfactor : G.ControlledSymbolFactorizationAtFast f ν hG η T
      (F.realSymbolProjection G φ hφ (fun _ => 1) X) p U) :
    F.ControlledSymbolFactorizationAtFast e ω hF (η.comp φ.toLinearMap) T X
      (controlledProjectionBudget p) (U.comap (F.associatedGradedMap G φ hφ)) := by
  obtain ⟨l, E, P, R, v, hl, hlp, hprod, hE, hR, hv, hgraded, hvH, hzero, hP⟩ := hfactor
  obtain ⟨m, hm, hmp, _, hsplit⟩ :=
    F.exists_symbolFactorizationIn_projection_pullback G e ω hF f ν hG φ hφ
      hsurj hH hl hentries hp hrows hcols hHp hlp T hT X U
      ⟨E, P, R, hprod, hE, hR, hP⟩
  obtain ⟨u, hu, huH⟩ := F.exists_associatedGradedMap_comap_bounded_spanning
    G e ω hF f ν hG φ hφ U v hv hp hι hκ hvH
    (fun i j => rationalLogHeight_le_of_height (hentries j i) hHp)
  have hbase : 0 ≤ preimageBasisBudget p := preimageBasisBudget_nonneg hp
  have hq : 0 ≤ ((p + 2) ^ 10 + 2) := by positivity
  have hden : ((p + 2) ^ 10 + 2) ^ 36 ≤ controlledProjectionBudget p := by
    unfold controlledProjectionBudget
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hslow : ((p + 2) ^ 10 + 2) ^ 18 + p ≤ controlledProjectionBudget p := by
    unfold controlledProjectionBudget
    have := pow_nonneg hq 36
    linarith
  have hheight : preimageBasisBudget p + 1 ≤ controlledProjectionBudget p := by
    unfold controlledProjectionBudget
    have := pow_nonneg hq 36
    have := pow_nonneg hq 18
    linarith
  obtain ⟨A, B, C, hABC, hA, hC, hB⟩ := hsplit.mono F e ω hF hslow hT
  exact ⟨m, A, B, C, u, hm, hmp.trans (Real.exp_le_exp.mpr hden),
    hABC, hA, hC, hu,
    F.associatedGradedMap_comap_graded G e ω hF f ν hG φ hφ U hgraded,
    fun i j => (huH i j).trans hheight,
    F.gradedFrequency_comap_top_zero G e ω hF f ν hG φ hφ η U hzero, hB⟩

theorem controlledSymbolFactorization_projection_pullback
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hrows : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω ⊕
      SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ p)
    (hcols : ((Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) *
      Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℕ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)) (η : M →ₗ[ℚ] ℚ)
    (hfactor : G.ControlledSymbolFactorization f ν hG η T
      (F.realSymbolProjection G φ hφ (fun _ => 1) X) p) :
    F.ControlledSymbolFactorization e ω hF (η.comp φ.toLinearMap) T X
      (controlledProjectionBudget p) := by
  obtain ⟨U, hU⟩ := hfactor.exists_fastWitness G f ν hG
  obtain ⟨m, E, P, R, v, hdata⟩ :=
    F.controlledSymbolFactorizationAtFast_projection_pullback G e ω hF f ν hG φ hφ
      hsurj hH hentries hp hι hκ hrows hcols hHp T hT X η U hU
  exact ⟨m, E, P, R, _, v, hdata⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

theorem controlledProjectionBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ controlledProjectionBudget p := by
  have := preimageBasisBudget_nonneg hp
  unfold controlledProjectionBudget
  positivity

theorem le_controlledProjectionBudget {p : ℝ} (hp : 0 ≤ p) :
    p ≤ controlledProjectionBudget p := by
  have hpre := preimageBasisBudget_nonneg hp
  have hq : 0 ≤ ((p + 2) ^ 10 + 2) := by positivity
  have h36 := pow_nonneg hq 36
  have h18 := pow_nonneg hq 18
  unfold controlledProjectionBudget
  linarith

theorem exists_controlledProjectionBudget_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → controlledProjectionBudget p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ :=
    Polynomial.X + (Polynomial.X + (Polynomial.X + 3) ^ 7 + 2) ^ 4 + 1
  let P : Polynomial ℕ :=
    ((Polynomial.X + 2) ^ 10 + 2) ^ 36 +
      (((Polynomial.X + 2) ^ 10 + 2) ^ 18 + Polynomial.X) +
      ((Q + Q * ((Q + 2) ^ 7 + Q)) + 1)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [P, Q, controlledProjectionBudget, preimageBasisBudget, sparseGeneratorBudget,
    Polynomial.eval₂_pow] using hbound p hp

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

def controlledProjectionDimensionInput (s : ℕ) (p : ℝ) : ℝ :=
  2 * ((p + (s + 2)) ^ (s + 2)) ^ 2 + p + 1

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

theorem ControlledSymbolFactorizationAtFast.mono {η : L →ₗ[ℚ] ℚ}
    {T : σ → ℝ} {X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)}
    {p q : ℝ} {U : LieSubalgebra ℚ F.AssociatedGraded}
    (h : F.ControlledSymbolFactorizationAtFast e ω hF η T X p U)
    (hpq : p ≤ q) (hT : ∀ i, 0 < T i) :
    F.ControlledSymbolFactorizationAtFast e ω hF η T X q U := by
  obtain ⟨m, E, P, R, v, hm, hmp, hprod, hE, hR, hv, hgraded, hheight, hzero, hP⟩ := h
  exact ⟨m, E, P, R, v, hm, hmp.trans (Real.exp_le_exp.mpr hpq), hprod,
    F.symbolSlowBound_mono e ω hF _ T hT (Real.exp_le_exp.mpr hpq) E hE,
    hR, hv, hgraded, fun i j => (hheight i j).trans hpq, hzero, hP⟩

variable {κ M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (G : NilpotentLieFiltration M s)
    (f : Basis κ ℚ M) (ν : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (f '' {i | j ≤ ν i}))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem controlledSymbolFactorizationAtFast_projection_of_dimensions
    [Fintype σ] [Fintype ι] [Fintype κ]
    (hsurj : ∀ j, ∀ y ∈ G.layer j, ∃ x ∈ F.layer j, φ x = y)
    {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p) (hσ : (Fintype.card σ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    (η : M →ₗ[ℚ] ℚ) (U : LieSubalgebra ℚ G.AssociatedGraded)
    (hfactor : G.ControlledSymbolFactorizationAtFast f ν hG η T
      (F.realSymbolProjection G φ hφ (fun _ => 1) X) p U) :
    F.ControlledSymbolFactorizationAtFast e ω hF (η.comp φ.toLinearMap) T X
      (controlledProjectionBudget (controlledProjectionDimensionInput s p))
      (U.comap (F.associatedGradedMap G φ hφ)) := by
  let :=  symbolBasisIndexFintype (fun _ : σ => 1) ω s (fun _ => Nat.zero_lt_one)
    (F.adaptedBasis_weight_le_step e ω hF)
  let :=  symbolBasisIndexFintype (fun _ : σ => 1) ν s (fun _ => Nat.zero_lt_one)
    (G.adaptedBasis_weight_le_step f ν hG)
  let q : ℝ := (p + (s + 2)) ^ (s + 2)
  let r : ℝ := controlledProjectionDimensionInput s p
  have hpR : p ≤ r := by
    change p ≤ 2 * q ^ 2 + p + 1
    nlinarith [sq_nonneg q]
  have hR : 0 ≤ r := hp.trans hpR
  have hq : 1 ≤ q := by
    apply one_le_pow₀
    have := Nat.cast_nonneg (α := ℝ) s
    linarith
  have hsource : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le _ _ s (fun _ => Nat.zero_lt_one)
      (F.adaptedBasis_weight_le_step e ω hF))).trans
      (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have htarget : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le _ _ s (fun _ => Nat.zero_lt_one)
      (G.adaptedBasis_weight_le_step f ν hG))).trans
      (symbol_dimension_bound_le_power s (Fintype.card κ) (Fintype.card σ) hp hκ hσ)
  have hrows : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω ⊕
      SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ r := by
    simp only [Fintype.card_sum, Nat.cast_add]
    change _ ≤ 2 * q ^ 2 + p + 1
    nlinarith
  have hcols : ((Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) *
      Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) : ℕ) : ℝ) ≤ r := by
    rw [Nat.cast_mul]
    have hnonneg := Nat.cast_nonneg (α := ℝ)
      (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω))
    have hsquare := mul_self_le_mul_self hnonneg hsource
    change _ ≤ 2 * q ^ 2 + p + 1
    nlinarith
  exact F.controlledSymbolFactorizationAtFast_projection_pullback G e ω hF f ν hG φ hφ
    hsurj hH hentries hR (hι.trans hpR) (hκ.trans hpR) hrows hcols
    (hHp.trans (Real.exp_le_exp.mpr hpR)) T hT X η U
    (hfactor.mono G f ν hG hpR hT)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

theorem le_controlledProjectionDimensionInput (s : ℕ) (p : ℝ) :
    p ≤ controlledProjectionDimensionInput s p := by
  unfold controlledProjectionDimensionInput
  nlinarith [sq_nonneg ((p + (s + 2)) ^ (s + 2))]

theorem controlledProjectionDimensionInput_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ controlledProjectionDimensionInput s p :=
  hp.trans (le_controlledProjectionDimensionInput s p)

theorem exists_controlledProjectionUniformBudget_power (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      controlledProjectionBudget (controlledProjectionDimensionInput s p) ≤ (p + C) ^ C := by
  obtain ⟨a, _, ha⟩ := exists_controlledProjectionBudget_power
  let P : Polynomial ℕ :=
    (2 * ((Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2)) ^ 2 +
      Polynomial.X + 1 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  apply (ha _ (controlledProjectionDimensionInput_nonneg s hp)).trans
  simpa [P, controlledProjectionDimensionInput, Polynomial.eval₂_pow] using hbound p hp

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeOptionPivotQuotientStrong
noncomputable section
namespace OAI

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {J : Type v} {L : Type u} {M : J → Type u} {Y : Type*}
  [LieRing L] [LieAlgebra ℚ L] [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
  [LieRing Y] [LieAlgebra ℚ Y] {s d₀ : ℕ} {d : J → ℕ}
  (D : RationalFilteredNilmanifold L s d₀)
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (d j))
  (π : L →ₗ⁅ℚ⁆ Y) (eta : J → L →ₗ[ℚ] ℚ) (js : List J)

noncomputable def optionPivotProductQuotientMap :
    (∀ i : Option J, optionLieSpace L M i) →ₗ⁅ℚ⁆
      (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) × (∀ j, M j) :=
  ((lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js)).comp
    (liePiEval none)).prod (liePiMap (fun j => liePiEval (some j)))

@[simp] theorem optionPivotProductQuotientMap_fst
    (x : ∀ i : Option J, optionLieSpace L M i) :
    (optionPivotProductQuotientMap D π eta js x).1 =
      lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js) (x none) := rfl

@[simp] theorem optionPivotProductQuotientMap_snd
    (x : ∀ i : Option J, optionLieSpace L M i) (j : J) :
    (optionPivotProductQuotientMap D π eta js x).2 j = x (some j) := rfl

variable [Fintype J]

theorem optionPivotProductQuotientMap_mem_layer (k : ℕ)
    (x : ∀ i : Option J, optionLieSpace L M i)
    (hx : x ∈ (optionProduct D E).filtration.layer k) :
    optionPivotProductQuotientMap D π eta js x ∈
      (D.filtration.pivotProductQuotientFiltration π eta js
        (NilpotentLieFiltration.pi (fun j => (E j).filtration))).layer k := by
  have hcoord := (mem_pi_layer (fun i => (optionFactors D E i).filtration) k x).mp hx
  refine ⟨⟨x none, hcoord none, rfl⟩, ?_⟩
  exact (mem_pi_layer (fun j => (E j).filtration) k _).mpr (fun j => hcoord (some j))

theorem optionPivotProductQuotientMap_layer_surjective (k : ℕ)
    (y : (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) × (∀ j, M j))
    (hy : y ∈ (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))).layer k) :
    ∃ x ∈ (optionProduct D E).filtration.layer k,
      optionPivotProductQuotientMap D π eta js x = y := by
  obtain ⟨x₀, hx₀, hxy₀⟩ := hy.1
  let x : ∀ i : Option J, optionLieSpace L M i
    | none => x₀
    | some j => y.2 j
  refine ⟨x, ?_, Prod.ext hxy₀ rfl⟩
  apply (mem_pi_layer (fun i => (optionFactors D E i).filtration) k x).mpr
  intro i
  cases i with
  | none => exact hx₀
  | some j => exact (mem_pi_layer (fun j => (E j).filtration) k y.2).mp hy.2 j

variable (U : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)

noncomputable def optionCommonPivotQuotientFast :
    LieSubalgebra ℚ (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))).AssociatedGraded :=
  U.map ((optionProduct D E).filtration.associatedGradedMap
    (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration)))
    (optionPivotProductQuotientMap D π eta js)
    (optionPivotProductQuotientMap_mem_layer D E π eta js))

variable (theta : ∀ j, M j →ₗ[ℚ] ℚ)
  (hzero : ∀ j x, x ∈ (optionProduct D E).filtration.realGradedRefiltrationLayer U s →
    realifyFunctional ((pairFrequency (eta j) (theta j)).comp
      (optionPairProjection j).toLinearMap) x = 0)

include hzero in

theorem optionCommonFastTop_quotient_le :
    ((optionProduct D E).filtration.gradedRefiltrationLayer U s).map
      (optionPivotProductQuotientMap D π eta js).toLinearMap ≤
      D.filtration.joinedFrequencyQuotientTop π eta js
        (fun j => (theta j).comp (LinearMap.proj j)) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(x none, fun j => x (some j)), ?_, rfl⟩
  apply (D.filtration.mem_joinedFrequencyTop eta js _ _).mpr
  refine ⟨?_, ?_⟩
  · exact (mem_pi_layer (fun i => (optionFactors D E i).filtration) s x).mp
      ((optionProduct D E).filtration.gradedRefiltrationLayer_le U s hx) none
  · intro j _
    change eta j (x none) + theta j (x (some j)) = 0
    have hz := (optionProduct D E).filtration.frequency_zero_on_refilteredLayer_of_real
      U ((pairFrequency (eta j) (theta j)).comp (optionPairProjection j).toLinearMap)
      s (hzero j) x hx
    simpa only [LinearMap.comp_apply, LieHom.coe_toLinearMap, pairFrequency_apply,
      optionPairProjection_true, optionPairProjection_false, LinearMap.proj_apply] using hz

variable {κ κQ : Type*}
  (e : Basis κ ℚ (∀ i : Option J, optionLieSpace L M i)) (μ : κ → ℕ)
  (hH : ∀ k, (optionProduct D E).filtration.layer k =
    Submodule.span ℚ (e '' {i | k ≤ μ i}))
  (q : Basis κQ ℚ ((L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) × (∀ j, M j)))
  (ν : κQ → ℕ)
  (hQ : ∀ k, (D.filtration.pivotProductQuotientFiltration π eta js
    (NilpotentLieFiltration.pi (fun j => (E j).filtration))).layer k =
      Submodule.span ℚ (q '' {i | k ≤ ν i}))
  (hU : BasisGradedSubmodule ((optionProduct D E).filtration.associatedGradedBasis e μ hH)
    μ U.toSubmodule)

include e μ hH q ν hQ hU in

theorem optionCommonPivotQuotientFast_layer_eq (k : ℕ) :
    (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))).gradedRefiltrationLayer
        (optionCommonPivotQuotientFast D E π eta js U) k =
    ((optionProduct D E).filtration.gradedRefiltrationLayer U k).map
      (optionPivotProductQuotientMap D π eta js).toLinearMap := by
  symm
  exact (optionProduct D E).filtration.gradedRefiltrationLayer_map
    (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))) e μ hH q ν hQ
    (optionPivotProductQuotientMap D π eta js)
    (optionPivotProductQuotientMap_mem_layer D E π eta js)
    U hU (optionPivotProductQuotientMap_layer_surjective D E π eta js) k

include e μ hH q ν hQ hU in
theorem optionCommonPivotQuotientFast_graded :
    BasisGradedSubmodule
      ((D.filtration.pivotProductQuotientFiltration π eta js
        (NilpotentLieFiltration.pi (fun j => (E j).filtration))).associatedGradedBasis q ν hQ) ν
      (optionCommonPivotQuotientFast D E π eta js U).toSubmodule :=
  (optionProduct D E).filtration.associatedGradedMap_image_graded
    (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))) e μ hH q ν hQ
    (optionPivotProductQuotientMap D π eta js)
    (optionPivotProductQuotientMap_mem_layer D E π eta js) U hU

include hzero e μ hH q ν hQ hU in
theorem optionCommonPivotQuotientFast_top_le :
    (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))).gradedRefiltrationLayer
        (optionCommonPivotQuotientFast D E π eta js U) s ≤
      D.filtration.joinedFrequencyQuotientTop π eta js
        (fun j => (theta j).comp (LinearMap.proj j)) := by
  rw [optionCommonPivotQuotientFast_layer_eq D E π eta js U e μ hH q ν hQ hU s]
  exact optionCommonFastTop_quotient_le D E π eta js U theta hzero

include hzero e μ hH q ν hQ hU in

theorem optionCommonPivotQuotientFast_top_kernel_eq_zero
    (x : (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) × (∀ j, M j))
    (hx : x ∈ (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))).gradedRefiltrationLayer
        (optionCommonPivotQuotientFast D E π eta js U) s)
    (hkernel : D.filtration.pivotProductMarkedMap π eta js x = 0) : x = 0 :=
  D.filtration.joinedFrequencyQuotientTop_kernel_eq_zero π eta js
    (fun j => (theta j).comp (LinearMap.proj j)) x
    (optionCommonPivotQuotientFast_top_le D E π eta js U theta hzero e μ hH q ν hQ hU hx)
    hkernel

include hzero e μ hH q ν hQ hU in

theorem optionCommonPivotQuotientFast_graded_top_kernel
    (G : NilpotentLieFiltration (Y × (∀ j, M j)) s)
    (hmarked : ∀ k, ∀ x ∈ (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))).layer k,
      D.filtration.pivotProductMarkedMap π eta js x ∈ G.layer k) :
    ∀ a ∈ optionCommonPivotQuotientFast D E π eta js U,
      basisGradeProjection
        ((D.filtration.pivotProductQuotientFiltration π eta js
          (NilpotentLieFiltration.pi (fun j => (E j).filtration))).associatedGradedBasis q ν hQ)
        ν s a = a →
      (D.filtration.pivotProductQuotientFiltration π eta js
        (NilpotentLieFiltration.pi (fun j => (E j).filtration))).associatedGradedMap G
        (D.filtration.pivotProductMarkedMap π eta js) hmarked a = 0 → a = 0 :=
  D.filtration.joinedFrequency_graded_refiltered_top_kernel π eta js
    (fun j => (theta j).comp (LinearMap.proj j))
    (D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))) G q ν hQ hmarked
    (optionCommonPivotQuotientFast D E π eta js U)
    (optionCommonPivotQuotientFast_top_le D E π eta js U theta hzero e μ hH q ν hQ hU)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {J : Type v} [Fintype J] {L : Type u} {M : J → Type u} {Y : Type*}
  [LieRing L] [LieAlgebra ℚ L] [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
  [LieRing Y] [LieAlgebra ℚ Y] {s d₀ : ℕ} {d : J → ℕ}
  (D : RationalFilteredNilmanifold L s d₀)
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (d j))
  (π : L →ₗ⁅ℚ⁆ Y) (eta : J → L →ₗ[ℚ] ℚ) (js : List J)
  {σ κ κQ : Type*} [Fintype σ] [Fintype κ] [Fintype κQ]
  (e : Basis κ ℚ (∀ i : Option J, optionLieSpace L M i)) (μ : κ → ℕ)
  (hF : ∀ k, (optionProduct D E).filtration.layer k =
    Submodule.span ℚ (e '' {i | k ≤ μ i}))
  (q : Basis κQ ℚ ((L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) × (∀ j, M j)))
  (ν : κQ → ℕ)
  (hQ : ∀ k, (D.filtration.pivotProductQuotientFiltration π eta js
    (NilpotentLieFiltration.pi (fun j => (E j).filtration))).layer k =
      Submodule.span ℚ (q '' {i | k ≤ ν i}))

theorem exists_optionCommonPivotQuotient_family_symbol_factors
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) μ)]
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ν)]
    {height l : ℕ} (hheight : 1 ≤ height) (hl : 0 < l)
    (hentries : ∀ i j,
      RationalHeightLE (q.repr (optionPivotProductQuotientMap D π eta js (e j)) i) height)
    {p : ℝ} (hp : 0 ≤ p)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) μ) : ℝ) ≤ p)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ν) : ℝ) ≤ p)
    (hheightp : (height : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (U : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)
    (hU : BasisGradedSubmodule ((optionProduct D E).filtration.associatedGradedBasis e μ hF)
      μ U.toSubmodule)
    (theta : ∀ j, M j →ₗ[ℚ] ℚ)
    (hzero : ∀ j x, x ∈ (optionProduct D E).filtration.realGradedRefiltrationLayer U s →
      realifyFunctional ((pairFrequency (eta j) (theta j)).comp
        (optionPairProjection j).toLinearMap) x = 0)
    {Ω : Type*} (H : Finset Ω) (side : σ → ℝ) (hside : ∀ i, 0 < side i) (r : ℝ)
    (g : Ω → ((optionProduct D E).filtration.realification.adaptedPolynomialFiltration
      (fun _ : σ => 1)).Group)
    (hfactor : ∀ a ∈ H, (optionProduct D E).filtration.HasCommonRefilteredOrbitFactors
      e μ hF side r l U (g a)) :
    let Q := D.filtration.pivotProductQuotientFiltration π eta js
      (NilpotentLieFiltration.pi (fun j => (E j).filtration))
    let W := optionCommonPivotQuotientFast D E π eta js U
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ m ∧
      (∀ a ∈ H, ∃ El Pl Rl : Q.RealPolynomialSymbolGroup (fun _ : σ => 1),
        El * Pl * Rl = Q.realPolynomialSymbolHom q ν hQ (fun _ => 1)
          ((optionProduct D E).filtration.realPolynomialGroupMap Q
            (optionPivotProductQuotientMap D π eta js)
            (optionPivotProductQuotientMap_mem_layer D E π eta js)
            (fun _ => 1) (g a)) ∧
        Pl.coord ∈ realificationLieSubalgebra
          (Q.symbolPointwiseSubalgebra q ν hQ (fun _ => 1) W) ∧
        Q.SymbolSlowBound q ν hQ (fun _ => 1) side (Real.exp ((p + 2) ^ 3 + r)) El ∧
        Q.SymbolRationalGrid q ν hQ (fun _ => 1) m Rl) ∧
      BasisGradedSubmodule (Q.associatedGradedBasis q ν hQ) ν W.toSubmodule ∧
      (∀ x ∈ Q.gradedRefiltrationLayer W s,
        D.filtration.pivotProductMarkedMap π eta js x = 0 → x = 0) ∧
      (∀ (G : NilpotentLieFiltration (Y × (∀ j, M j)) s)
        (hmarked : ∀ k, ∀ x ∈ Q.layer k,
          D.filtration.pivotProductMarkedMap π eta js x ∈ G.layer k),
        ∀ a ∈ W, basisGradeProjection (Q.associatedGradedBasis q ν hQ) ν s a = a →
          Q.associatedGradedMap G (D.filtration.pivotProductMarkedMap π eta js) hmarked a = 0 →
          a = 0) := by
  dsimp only
  obtain ⟨m, hm, hmp, hlm, hproject⟩ :=
    (optionProduct D E).filtration.exists_common_refiltered_marked_symbol_factors
      (D.filtration.pivotProductQuotientFiltration π eta js
        (NilpotentLieFiltration.pi (fun j => (E j).filtration)))
      e μ hF q ν hQ (optionPivotProductQuotientMap D π eta js)
      (optionPivotProductQuotientMap_mem_layer D E π eta js)
      hheight hl hentries hp hsource htarget hheightp hlp
  refine ⟨m, hm, hmp, hlm, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact hproject side hside r U (g a) (hfactor a ha)
  · exact optionCommonPivotQuotientFast_graded D E π eta js U e μ hF q ν hQ hU
  · exact optionCommonPivotQuotientFast_top_kernel_eq_zero
      D E π eta js U theta hzero e μ hF q ν hQ hU
  · intro G hmarked
    exact optionCommonPivotQuotientFast_graded_top_kernel
      D E π eta js U theta hzero e μ hF q ν hQ hU G hmarked

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {J : Type v} [Fintype J] {L Y : Type u} {M : J → Type u}
  [LieRing L] [LieAlgebra ℚ L] [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
  [LieRing Y] [LieAlgebra ℚ Y] {s d₀ : ℕ} {d : J → ℕ}
  (D : RationalFilteredNilmanifold L s d₀)
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (d j))
  (π : L →ₗ⁅ℚ⁆ Y) (eta : J → L →ₗ[ℚ] ℚ) (js : List J)
  (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal π eta js, π x = 0)
  (U : LieSubalgebra ℚ (optionProduct D E).filtration.AssociatedGraded)
  (theta : ∀ j, M j →ₗ[ℚ] ℚ)
  (hzero : ∀ j x, x ∈ (optionProduct D E).filtration.realGradedRefiltrationLayer U s →
    realifyFunctional ((pairFrequency (eta j) (theta j)).comp
      (optionPairProjection j).toLinearMap) x = 0)

include hzero in

theorem optionNativeCommonFastTop_quotient_kernel_eq_zero
    (y : ∀ i : Option J,
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) M i)
    (hy : y ∈ ((optionProduct D E).filtration.gradedRefiltrationLayer U s).map
      (optionMarkedLieMap (L := M)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js))).toLinearMap)
    (hmark : optionMarkedLieMap (L := M)
      (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker) y = 0) :
    y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hπ : π (x none) = 0 := congrFun hmark none
  have hpartner (j : J) : x (some j) = 0 := congrFun hmark (some j)
  have hmem : x none ∈ D.filtration.pivotAnnihilatorIdeal π eta js := by
    apply (D.filtration.mem_pivotAnnihilatorIdeal π eta js (x none)).mpr
    refine ⟨?_, hπ, ?_⟩
    · exact (mem_pi_layer (fun i => (optionFactors D E i).filtration) s x).mp
        ((optionProduct D E).filtration.gradedRefiltrationLayer_le U s hx) none
    · intro j _
      have hz := (optionProduct D E).filtration.frequency_zero_on_refilteredLayer_of_real
        U ((pairFrequency (eta j) (theta j)).comp (optionPairProjection j).toLinearMap)
        s (hzero j) x hx
      simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, pairFrequency_apply,
        optionPairProjection_true, optionPairProjection_false] at hz
      have hp : (x (some j) : M j) = (0 : M j) := hpartner j
      rw [hp, map_zero, add_zero] at hz
      exact hz
  funext i
  cases i with
  | none => exact (lieQuotientMap_eq_zero
      (D.filtration.pivotAnnihilatorIdeal π eta js) (x none)).mpr hmem
  | some j => exact hpartner j

variable {dQ : ℕ}
  (Q : RationalFilteredNilmanifold
    (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) s dQ)
  (hQ : Q.filtration = D.filtration.pivotQuotientFiltration π eta js)
  {κ κQ : Type*}
  (e : Basis κ ℚ (∀ i : Option J, optionLieSpace L M i)) (μ : κ → ℕ)
  (hSource : ∀ k, (optionProduct D E).filtration.layer k =
    Submodule.span ℚ (e '' {i | k ≤ μ i}))
  (c : Basis κQ ℚ (∀ i : Option J,
    optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) M i))
  (ν : κQ → ℕ)
  (hTarget : ∀ k, (optionProduct Q E).filtration.layer k =
    Submodule.span ℚ (c '' {i | k ≤ ν i}))
  (hU : BasisGradedSubmodule
    ((optionProduct D E).filtration.associatedGradedBasis e μ hSource) μ U.toSubmodule)

include hzero e μ hSource c ν hTarget hU in

theorem optionNativeCommonPivotQuotientFast_top_kernel_eq_zero
    (y : ∀ i : Option J,
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) M i)
    (hy : y ∈ (optionProduct Q E).filtration.gradedRefiltrationLayer
      (optionNativeCommonPivotQuotientFast D E π eta js Q hQ U) s)
    (hmark : optionMarkedLieMap (L := M)
      (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker) y = 0) :
    y = 0 := by
  rw [optionNativeCommonPivotQuotientFast_layer_eq
    D E π eta js Q hQ U e μ hSource c ν hTarget hU s] at hy
  exact optionNativeCommonFastTop_quotient_kernel_eq_zero
    D E π eta js hker U theta hzero y hy hmark

include hzero e μ hSource c ν hTarget hU in

theorem optionNativeCommonPivotQuotientFast_graded_top_kernel
    (G : NilpotentLieFiltration (∀ i : Option J, optionLieSpace Y M i) s)
    (hmarked : ∀ k, ∀ y ∈ (optionProduct Q E).filtration.layer k,
      optionMarkedLieMap (L := M)
        (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker) y ∈
          G.layer k) :
    ∀ a ∈ optionNativeCommonPivotQuotientFast D E π eta js Q hQ U,
      basisGradeProjection
        ((optionProduct Q E).filtration.associatedGradedBasis c ν hTarget) ν s a = a →
      (optionProduct Q E).filtration.associatedGradedMap G
        (optionMarkedLieMap (L := M)
          (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker))
        hmarked a = 0 → a = 0 := by
  apply ((optionProduct Q E).filtration.graded_top_kernel_iff_refiltered_top_kernel
    G c ν hTarget
    (optionMarkedLieMap (L := M)
      (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker))
    hmarked (optionNativeCommonPivotQuotientFast D E π eta js Q hQ U)).mpr
  exact optionNativeCommonPivotQuotientFast_top_kernel_eq_zero
    D E π eta js hker U theta hzero Q hQ e μ hSource c ν hTarget hU

include hQ in

theorem optionNativePivotQuotientMarkedMap_mem_layer
    (G₀ : NilpotentLieFiltration Y s)
    (hπ : ∀ k, ∀ x ∈ D.filtration.layer k, π x ∈ G₀.layer k)
    (k : ℕ) (y : ∀ i : Option J,
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) M i)
    (hy : y ∈ (optionProduct Q E).filtration.layer k) :
    optionMarkedLieMap (L := M)
      (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker) y ∈
      (NilpotentLieFiltration.pi (optionFiltrations G₀ (fun j => (E j).filtration))).layer k := by
  have hcoord := (mem_pi_layer (fun i => (optionFactors Q E i).filtration) k y).mp hy
  apply (mem_pi_layer (optionFiltrations G₀ (fun j => (E j).filtration)) k _).mpr
  intro i
  cases i with
  | none =>
    have hy₀ : y none ∈ Q.filtration.layer k := hcoord none
    rw [hQ] at hy₀
    obtain ⟨x, hx, hxy⟩ := hy₀
    change quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker
      (y none) ∈ G₀.layer k
    rw [← hxy]
    exact hπ k x hx
  | some j => exact hcoord (some j)

include hzero e μ hSource c ν hTarget hU in

theorem optionNativeCommonPivotQuotientFast_graded_top_kernel_option
    (G₀ : NilpotentLieFiltration Y s)
    (hπ : ∀ k, ∀ x ∈ D.filtration.layer k, π x ∈ G₀.layer k) :
    ∀ a ∈ optionNativeCommonPivotQuotientFast D E π eta js Q hQ U,
      basisGradeProjection
        ((optionProduct Q E).filtration.associatedGradedBasis c ν hTarget) ν s a = a →
      (optionProduct Q E).filtration.associatedGradedMap
        (NilpotentLieFiltration.pi (optionFiltrations G₀ (fun j => (E j).filtration)))
        (optionMarkedLieMap (L := M)
          (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker))
        (optionNativePivotQuotientMarkedMap_mem_layer D E π eta js hker Q hQ G₀ hπ)
        a = 0 → a = 0 :=
  optionNativeCommonPivotQuotientFast_graded_top_kernel
    D E π eta js hker U theta hzero Q hQ e μ hSource c ν hTarget hU
    (NilpotentLieFiltration.pi (optionFiltrations G₀ (fun j => (E j).filtration)))
    (optionNativePivotQuotientMarkedMap_mem_layer D E π eta js hker Q hQ G₀ hπ)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieFiltration
open scoped TensorProduct

variable {J : Type v} [Fintype J] {L Y : Type u} {M : J → Type u}
  [LieRing L] [LieAlgebra ℚ L] [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]
  [LieRing Y] [LieAlgebra ℚ Y] {s d₀ dQ : ℕ} {d : J → ℕ}
  (D : RationalFilteredNilmanifold L s d₀)
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (d j))
  (π : L →ₗ⁅ℚ⁆ Y) (eta : J → L →ₗ[ℚ] ℚ) (js : List J)
  (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal π eta js, π x = 0)
  (Q : RationalFilteredNilmanifold
    (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) s dQ)
  (hQ : Q.filtration = D.filtration.pivotQuotientFiltration π eta js)
  (Fmark : NilpotentLieFiltration Y s)
  (hstrong : ∀ k, ∀ y ∈ Fmark.layer k, ∃ x ∈ D.filtration.layer k, π x = y)

include hQ hstrong in

theorem optionNativePivotQuotientMarkedMap_layer_surjective
    (k : ℕ) (y : ∀ i : Option J, optionLieSpace Y M i)
    (hy : y ∈ (NilpotentLieFiltration.pi
      (optionFiltrations Fmark (fun j => (E j).filtration))).layer k) :
    ∃ x ∈ (optionProduct Q E).filtration.layer k,
      optionMarkedLieMap (L := M)
        (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker) x = y := by
  have hcoord := (mem_pi_layer (optionFiltrations Fmark (fun j => (E j).filtration)) k y).mp hy
  obtain ⟨x₀, hx₀, hxy₀⟩ := hstrong k (y none) (hcoord none)
  let x : ∀ i : Option J,
      optionLieSpace (L ⧸ D.filtration.pivotAnnihilatorIdeal π eta js) M i
    | none => lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js) x₀
    | some j => y (some j)
  refine ⟨x, ?_, ?_⟩
  · apply (mem_pi_layer (fun i => (optionFactors Q E i).filtration) k x).mpr
    intro i
    cases i with
    | none =>
      change lieQuotientMap (D.filtration.pivotAnnihilatorIdeal π eta js) x₀ ∈
        Q.filtration.layer k
      rw [hQ]
      exact ⟨x₀, hx₀, rfl⟩
    | some j => exact hcoord (some j)
  · funext i
    cases i with
    | none => exact hxy₀
    | some j => rfl

include E hQ hstrong in

theorem optionNativePivotQuotientMarkedMap_surjective :
    Function.Surjective (optionMarkedLieMap (L := M)
      (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker)) := by
  intro y
  obtain ⟨x, _, hxy⟩ := optionNativePivotQuotientMarkedMap_layer_surjective
    D E π eta js hker Q hQ Fmark hstrong 1 y (by
      rw [(NilpotentLieFiltration.pi
        (optionFiltrations Fmark (fun j => (E j).filtration))).one_eq_top]
      exact Submodule.mem_top)
  exact ⟨x, hxy⟩

include hQ hstrong in

theorem optionNativePivotQuotientMarkedMap_layer_map
    (hπ : ∀ k, ∀ x ∈ D.filtration.layer k, π x ∈ Fmark.layer k) (k : ℕ) :
    ((optionProduct Q E).filtration.layer k).map
      (optionMarkedLieMap (L := M)
        (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker)).toLinearMap =
      (NilpotentLieFiltration.pi
        (optionFiltrations Fmark (fun j => (E j).filtration))).layer k := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact optionNativePivotQuotientMarkedMap_mem_layer D E π eta js hker Q hQ Fmark hπ k x hx
  · intro y hy
    exact optionNativePivotQuotientMarkedMap_layer_surjective
      D E π eta js hker Q hQ Fmark hstrong k y hy

include hQ hstrong in

theorem optionNativePivotQuotientMarkedMap_real_layer_surjective
    (hπ : ∀ k, ∀ x ∈ D.filtration.layer k, π x ∈ Fmark.layer k)
    (k : ℕ) (y : ℝ ⊗[ℚ] (∀ i : Option J, optionLieSpace Y M i))
    (hy : y ∈ (NilpotentLieFiltration.pi
      (optionFiltrations Fmark (fun j => (E j).filtration))).realification.layer k) :
    ∃ x ∈ (optionProduct Q E).filtration.realification.layer k,
      realificationLieHom (optionMarkedLieMap (L := M)
        (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker)) x = y :=
  (optionProduct Q E).filtration.realificationLieHom_layer_surjective
    (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => (E j).filtration)))
    (optionMarkedLieMap (L := M)
      (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal π eta js) π hker))
    (optionNativePivotQuotientMarkedMap_mem_layer D E π eta js hker Q hQ Fmark hπ)
    (optionNativePivotQuotientMarkedMap_layer_surjective D E π eta js hker Q hQ Fmark hstrong)
    k y hy

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

