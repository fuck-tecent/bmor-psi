import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0050
import Conjectures.Erdos.ProgressionsPort.G0094
import Conjectures.Erdos.ProgressionsPort.G0122

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.
-- Adapted from OpenAI Math and ProgressionsPort, Apache-2.0.

section
namespace OAI.Erdos3.RationalFilteredNilmanifold
universe u v
open Module NilpotentLieBCHGroup
open scoped Matrix
theorem exists_intrinsic_source_cover :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {s t d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup D.filtration.Group,
        Λ ≤ D.lattice ∧ (Λ.subgroupOf D.lattice).Characteristic ∧
        (Λ.subgroupOf D.lattice).Normal ∧ (Λ.subgroupOf D.lattice).FiniteIndex ∧
        (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          (D.withLattice Λ N hN hin hout).GeometryComplexityLE ((p + C) ^ C) ∧
          Λ ≤ E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ) := by
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 2) ^ 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + 2 * R ^ 2 + (R + 2) ^ 2)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ s t d e D E φ p hp hD hE hφ
  classical
  let A := LinearMap.toMatrix D.basis E.basis φ.toLinearMap
  have hAb : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp 1
      (by simpa only [Fintype.card_fin] using hE.1)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    have h := ((rationalLogHeight_le_iff _ p).mp (hφ i j)).2
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact h.trans (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  let N₀ := E.grid * matrixDenominator A
  let Λ₀ := E.lattice.comap (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ)
  have hN₀ : 0 < N₀ := Nat.mul_pos E.grid_pos (matrixDenominator_pos A)
  have hgrid : scaledIntegerGrid N₀ ⊆ bchSubgroupCoordinates D.basis Λ₀ := by
    rw [bchSubgroupCoordinates_comap_ofSteps
      (hL := D.filtration.lowerCentralSeries_eq_bot) D.basis E.basis φ E.lattice]
    intro x hx
    exact E.inner_grid (matrix_mulVec_fine_grid A E.grid hx)
  let r := p + (p + 2) ^ 3
  have hpr : p ≤ r := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hr : 0 ≤ r := hp.trans hpr
  have hN₀b : (N₀ : ℝ) ≤ Real.exp r := by
    rw [show (N₀ : ℝ) = (E.grid : ℝ) * matrixDenominator A by exact Nat.cast_mul _ _]
    exact (mul_le_mul hE.2.1 hAb (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hNb, hin, hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice Λ₀
      D.grid N₀ D.grid_pos hN₀ D.inner_grid D.outer_grid hgrid hr
      (by simpa only [Fintype.card_fin] using hD.1.trans hpr)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpr)) hN₀b
  have htotal : r + 2 * r ^ 2 + (r + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by nlinarith [sq_nonneg r, sq_nonneg (r + 2)]
  have hiC : 2 * r ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg (r + 2)]
  have hgC : (r + 2) ^ 2 ≤ (p + C) ^ C := by nlinarith [sq_nonneg r]
  exact ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hiC),
    N, hN, hin, hout,
    D.withLattice_geometry Λ N hN hin hout hD (hpr.trans hrC)
      (hNb.trans (Real.exp_le_exp.mpr hgC)), htarget⟩
end OAI.Erdos3.RationalFilteredNilmanifold

namespace OAI.Erdos3.RationalFilteredNilmanifold
universe u v
open Module NilpotentLieBCHGroup
open scoped Matrix
theorem exists_intrinsic_degree_rank_structure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ R : D.DegreeRankStructure s, R.filtration = D.filtration.canonicalDegreeRank ∧
        R.ComplexityLE ((p + C) ^ C) := by
  obtain ⟨a, _, hbasis⟩ := exists_canonical_rank_basis_budget s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hcost : p + (p + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hex : ∀ i j : Fin (s + 1),
      ∃ b : Basis (Fin (finrank ℚ (D.filtration.rankLayer i.val j.val))) ℚ
          (D.filtration.rankLayer i.val j.val),
        ∀ k l, rationalLogHeight (D.basis.repr (b k : L) l) ≤ (p + a) ^ a := by
    intro i j
    obtain ⟨b, _, hb⟩ := hbasis D hp hD i.val j.val (Nat.le_of_lt_succ i.isLt)
    exact ⟨b, hb⟩
  choose b hb using hex
  let R : D.DegreeRankStructure s := {
    filtration := D.filtration.canonicalDegreeRank
    associated := D.filtration.canonicalDegreeRank_associatedDegree_eq
    basis := b }
  refine ⟨R, rfl, hD.mono D (by linarith), ?_⟩
  intro i j k l
  exact (hb i j k l).trans (by linarith)
end OAI.Erdos3.RationalFilteredNilmanifold

namespace OAI.Erdos3
universe u v
open Module NilpotentLieBCHGroup
theorem exists_intrinsic_free_evaluation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X L : Type*) [Fintype X] [LieRing L] [LieAlgebra ℚ L]
      (r d : ℕ) (hr : r ≤ s) (D : RationalFilteredNilmanifold L s d)
      (R : D.DegreeRankStructure r) (w : X → ℕ) (hw : ∀ x, 0 < w x)
      (f : X → L) (hf : ∀ x, f x ∈ R.filtration.layer (w x) 0)
      (p : ℝ), 0 ≤ p → (Fintype.card X : ℝ) ≤ p → R.ComplexityLE p →
      (∀ x i, rationalLogHeight (D.basis.repr (f x) i) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (FreeDegreeRankLieAlgebra X s r w hw) s
          (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw)),
        ∃ Q : E.DegreeRankStructure r,
          Q.filtration = FreeDegreeRankLieAlgebra.filtration X s r w hw hr ∧
          Q.ComplexityLE ((p + C) ^ C) ∧ IsCentralLieBasis E.basis ∧
          Nonempty (FreeCoordinateFrame E.basis ((p + C) ^ C)) ∧
          (∀ i j, rationalLogHeight (D.basis.repr
            (FreeDegreeRankLieAlgebra.lift R.filtration w hw f hf (E.basis j)) i) ≤ (p + C) ^ C) ∧
          E.lattice ≤ D.lattice.comap (mapOfSteps
            (hL := E.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot)
            (FreeDegreeRankLieAlgebra.lift R.filtration w hw f hf)) := by
  obtain ⟨a, _, hfree⟩ := exists_free_degree_rank_nilmanifold s
  obtain ⟨c, _, hcover⟩ := RationalFilteredNilmanifold.exists_intrinsic_source_cover
  let B₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let Q₀ := Polynomial.X + B₀
  let V₀ := ((Q₀ + 3) ^ (6 * s + 2) + Q₀ + 2) ^ 4
  let P₀ := Q₀ + V₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + (P₀ + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro X L _ _ _ r d hr D R w hw f hf p hp hX hR hfH
  let B := (p + a) ^ a
  let q := p + B
  let v := ((q + 3) ^ (6 * s + 2) + q + 2) ^ 4
  let P := q + v
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpq : p ≤ q := le_add_of_nonneg_right hB
  have hBq : B ≤ q := le_add_of_nonneg_left hp
  have hq : 0 ≤ q := hp.trans hpq
  have hqP : q ≤ P := le_add_of_nonneg_right (by dsimp only [v]; positivity)
  have hvP : v ≤ P := le_add_of_nonneg_left hq
  have hP : 0 ≤ P := hq.trans hqP
  have hsum : P + (P + c) ^ c ≤ (p + C) ^ C := by
    simpa [B₀, Q₀, V₀, P₀, B, q, v, P, Polynomial.eval₂_pow] using hbudget p hp
  have hPC : P ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (P + c) ^ c)).trans hsum
  have hcoverC : (P + c) ^ c ≤ (p + C) ^ C := (le_add_of_nonneg_left hP).trans hsum
  have hBC : B ≤ (p + C) ^ C := hBq.trans (hqP.trans hPC)
  obtain ⟨E₀, Q, hQ, hQcomplex, hcentral, _, _, htree, e, he, hdim, S, hS, hSH⟩ :=
    hfree X r hr w hw 1 (by decide) p hp hX
      (by simpa only [Nat.cast_one, Real.exp_zero] using Real.exp_le_exp.mpr hp)
  let φ := FreeDegreeRankLieAlgebra.lift R.filtration w hw f hf
  have hφ (i j) : rationalLogHeight (D.basis.repr (φ (E₀.basis j)) i) ≤ v := by
    have h := FreeDegreeRankLieAlgebra.lift_basis_matrix_logHeight R.filtration w hw f hf e he
      E₀.basis D.basis S hS hq (hdim.trans hBq)
      (by simpa only [Fintype.card_fin] using hR.1.1.trans hpq)
      (fun i j => (hSH i j).trans hBq)
      (fun i j k => (hR.1.2.2.1 i j k).trans hpq)
      (fun x i => (hfH x i).trans hpq) i j
    rw [LinearMap.toMatrix_apply] at h
    exact h
  obtain ⟨Λ, _, _, _, _, _, N, hN, hin, hout, hgeom, hmap⟩ :=
    hcover E₀ D φ hP (hQcomplex.1.mono E₀ (hBq.trans hqP))
      (hR.1.mono D (hpq.trans hqP)) (fun i j => (hφ i j).trans hvP)
  refine ⟨E₀.withLattice Λ N hN hin hout, Q.withLattice Λ N hN hin hout, hQ, ?_,
    hcentral, ⟨{
      tree_height := fun x hx i => (htree x hx i).trans hBC
      sourceBasis := e
      sourceBasis_trees := he
      sourceDimension := hdim.trans hBC
      sectionMatrix := S
      section_right_inverse := hS
      section_height := fun i j => (hSH i j).trans hBC
    }⟩, fun i j => (hφ i j).trans (hvP.trans hPC), hmap⟩
  exact Q.withLattice_complexity Λ N hN hin hout hQcomplex hBC
    (hgeom.mono _ hcoverC)
end OAI.Erdos3

namespace OAI.Erdos3.SubspaceFreeLift
universe u v


open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d e : ℕ}
  (D : RationalFilteredNilmanifold L s d) (T : D.DegreeRankStructure r)
  (S : Fin s → Submodule ℚ L)
  (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
  (hS : ∀ j, S j ≤ T.filtration.layer (j.val + 1) 0)
  (E : RationalFilteredNilmanifold (Algebra S r) s e) (Q : E.DegreeRankStructure r)
  (hQ : Q.filtration = filtration S T.filtration.rank_le_degree)

include Q hQ

theorem exists_intrinsic_polynomialOrbit
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (hcoeff : ∀ j : Fin s, coefficients g.log (Finsupp.single () (j.val + 1)) ∈
      (S j).baseChange ℝ) :
    ∃ u : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ j : Fin s, coefficients u.log (Finsupp.single () (j.val + 1)) ∈
        (generatorSpan S r j).baseChange ℝ) ∧
      VectorPolynomial.map
        ((realificationLieHom (evaluation S B T.filtration hS)).toLinearMap.restrictScalars ℚ)
        u.log = g.log ∧
      ∀ x : Unit → ℤ, realificationMap
        (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (evaluation S B T.filtration hS)
        (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u) =
          D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x g := by
  let hD := congrArg NilpotentLieFiltration.realification T.associated.symm
  let g' := D.filtration.realification.orbitEquivOfEq hD (fun _ : Unit => 1) g
  have hg' : T.filtration.associatedDegree.realification.polynomialOrbitEval
      (fun _ : Unit => 1) 0 g' = 1 :=
    (D.filtration.realification.orbitEquivOfEq_eval hD _ g 0).trans hg
  have hlog' : g'.log = g.log := D.filtration.realification.orbitEquivOfEq_log hD _ g
  obtain ⟨u, hu0, huc, humap, hueval⟩ := exists_polynomialOrbit S B T.filtration hS g' hg'
    (fun j => by rw [hlog']; exact hcoeff j)
  let G := (filtration S T.filtration.rank_le_degree).associatedDegree.realification
  have hE : G = E.filtration.realification :=
    congrArg NilpotentLieFiltration.realification
      ((congrArg DegreeRankLieFiltration.associatedDegree hQ).symm.trans Q.associated)
  let u' := G.orbitEquivOfEq hE (fun _ : Unit => 1) u
  have hulog : u'.log = u.log := G.orbitEquivOfEq_log hE _ u
  have hueq (x : Unit → ℤ) :
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u' =
        G.polynomialOrbitEval (fun _ : Unit => 1) x u := G.orbitEquivOfEq_eval hE _ u x
  refine ⟨u', (hueq 0).trans hu0, ?_, ?_, ?_⟩
  · simpa only [hulog] using huc
  · exact (congrArg _ hulog).trans (humap.trans hlog')
  · intro x
    rw [hueq]
    exact (hueval x).trans (D.filtration.realification.orbitEquivOfEq_eval hD _ g x)
end OAI.Erdos3.SubspaceFreeLift

namespace OAI.Erdos3
universe u v
open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators
theorem exists_intrinsic_pair_vertical_step_drop (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (V : D.Niltest (fun _ : σ => 1)) (W : E.Niltest (fun _ : σ => 1))
      {p : ℝ} (_hp : 2 ≤ p) (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p),
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra L M))) ℚ (PairAlgebra L M))
        (ω : Fin (finrank ℚ (PairAlgebra L M)) → ℕ)
        (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (b '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        ∀ (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ),
          (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
            V.observable (z • x) = CircleFourier.character
              ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x) →
          (∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
            W.observable (z • x) = CircleFourier.character
              ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x) →
          ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
          (Fintype.card σ : ℝ) ≤ p →
          (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
          Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, V.eval x * W.eval x‖ →
          (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
            (pairFrequency η θ) (fun i => (lengths i : ℝ))
            (pairOrbitSymbol D E V.orbit W.orbit b ω hF) ((p + C) ^ C) := by
  obtain ⟨C, hC, hstep⟩ := exists_finite_product_vertical_step_drop s hs
  refine ⟨C, hC, ?_⟩
  intro σ _ _ L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W p hp hV hW
  let models := pairModels D E
  let tests := pairTests D E V W
  let : FiniteDimensional ℚ (PairAlgebra L M) :=
    (productFinBasis models).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PairAlgebra L M)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra L M) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] PairAlgebra L M) :=
    realification_moduleTopology_t2 (productFinBasis models)
  have hp0 : 0 ≤ p := by linarith
  have hcard : (Fintype.card Bool : ℝ) ≤ p := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp
  have htests : ∀ i, (tests i).ComplexityLE p := pairTests_complexity D E V W hV hW
  obtain ⟨b, ω, hF, hb, hconstruct⟩ := hstep models tests hp0 hcard htests
  refine ⟨b, ω, hF, hb, ?_⟩
  intro η θ hη hθ origin lengths hlengths hσ hlarge hbias
  have hvert : ∀ i z, z ∈ (models i).filtration.realification.subgroup s → ∀ x,
      (tests i).observable (z • x) = CircleFourier.character
        ((realifyFunctional (pairFrequencies η θ i) z.coord : ℝ) : CircleFourier.Circle) *
          (tests i).observable x := by
    intro i
    cases i
    · exact hθ
    · exact hη
  have hbias' : Real.exp (-p) ≤
      ‖𝔼 x ∈ translatedIntegerBox origin lengths, ∏ i, (tests i).eval x‖ := by
    have heval (x : σ → ℤ) : (∏ i, (tests i).eval x) = V.eval x * W.eval x := by
      rw [Fintype.prod_bool]
      rfl
    simp_rw [heval]
    exact hbias
  exact hconstruct (pairFrequencies η θ) hvert origin lengths hlengths hσ hlarge hbias'
end OAI.Erdos3

namespace OAI.Erdos3
universe u v
open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators
theorem exists_intrinsic_pair_positive_step_drop (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (V : D.Niltest (fun _ : σ => 1)) (W : E.Niltest (fun _ : σ => 1))
      {p : ℝ} (_hp : 2 ≤ p) (_hV : V.ComplexityLE p) (_hW : W.ComplexityLE p),
      ∃ (b : Basis (Fin (finrank ℚ (PairAlgebra L M))) ℚ (PairAlgebra L M))
        (ω : Fin (finrank ℚ (PairAlgebra L M)) → ℕ)
        (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
          Submodule.span ℚ (b '' {i | k ≤ ω i})),
        (∀ i j, rationalLogHeight ((pi (pairModels D E)).basis.repr (b i) j) ≤ (p + C) ^ C) ∧
        ∀ (η : L →ₗ[ℚ] ℚ) (θ : M →ₗ[ℚ] ℚ),
          (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
          (∀ i, rationalLogHeight (θ (E.basis i)) ≤ p) →
          (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
            V.observable (z • x) = CircleFourier.character
              ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * V.observable x) →
          (∀ z, z ∈ E.filtration.realification.subgroup s → ∀ x,
            W.observable (z • x) = CircleFourier.character
              ((realifyFunctional θ z.coord : ℝ) : CircleFourier.Circle) * W.observable x) →
          ∀ (origin : σ → ℤ) (lengths : σ → ℕ), (∀ i, 0 < lengths i) →
          (Fintype.card σ : ℝ) ≤ p →
          (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
          Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, V.eval x * W.eval x‖ →
          (pi (pairModels D E)).filtration.ControlledSymbolFactorization b ω hF
            (pairFrequency η θ) (fun i => (lengths i : ℝ))
            (pairOrbitSymbol D E V.orbit W.orbit b ω hF) ((p + C) ^ C) := by
  by_cases hs2 : 2 ≤ s
  · obtain ⟨C, hC, hstep⟩ := exists_intrinsic_pair_vertical_step_drop s hs2
    refine ⟨C, hC, ?_⟩
    intro σ _ _ L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W p hp hV hW
    obtain ⟨b, ω, hF, hb, hconstruct⟩ := hstep D E V W hp hV hW
    exact ⟨b, ω, hF, hb, fun η θ _ _ => hconstruct η θ⟩
  · have hs1 : s = 1 := by omega
    subst s
    let X : Polynomial ℕ := Polynomial.X
    let Q := (X + 2) ^ 2 + X + (X + (X ^ 2 + X + 3) ^ 2) + X ^ 2 + 4
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + 2) ^ 4)
    refine ⟨C, hC, ?_⟩
    intro σ _ _ L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E V W p hp hV hW
    let models := pairModels D E
    let N := pi models
    let : FiniteDimensional ℚ (PairAlgebra L M) :=
      (productFinBasis models).finiteDimensional_of_finite
    let := moduleTopology ℝ (ℝ ⊗[ℚ] PairAlgebra L M)
    let : IsTopologicalAddGroup (ℝ ⊗[ℚ] PairAlgebra L M) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    let : T2Space (ℝ ⊗[ℚ] PairAlgebra L M) :=
      realification_moduleTopology_t2 (productFinBasis models)
    have hp0 : 0 ≤ p := by linarith
    have hpq : p ≤ productNiltestBudget p := by
      have hr := productObservableLipBudget_nonneg hp0
      unfold productNiltestBudget
      nlinarith [sq_nonneg (p + 2), sq_nonneg p]
    have hq : 0 ≤ productNiltestBudget p := hp0.trans hpq
    have hcost : (productNiltestBudget p + 2) ^ 4 ≤ (p + C) ^ C := by
      simpa [X, Q, productNiltestBudget, productObservableLipBudget, Polynomial.eval₂_pow]
        using hbudget p hp0
    have hnonneg : 0 ≤ (p + C) ^ C := by positivity
    have hdim : finrank ℚ (PairAlgebra L M) =
        Fintype.card (Σ i : Bool, Fin (Bool.rec e d i)) := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis N.basis
    rw [hdim]
    let ω : Fin (Fintype.card (Σ i : Bool, Fin (Bool.rec e d i))) → ℕ := fun _ => 1
    have hF : ∀ k, N.filtration.layer k =
        Submodule.span ℚ (N.basis '' {i | k ≤ ω i}) :=
      N.filtration.stepOne_basis_layers N.basis
    refine ⟨N.basis, ω, hF, ?_, ?_⟩
    · intro i j
      rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simpa [rationalLogHeight] using hnonneg
    · intro η θ hηheight hθheight hη hθ origin lengths hlengths _hσ _hlarge hbias
      let T := pairNiltest D E V W hp hV hW
      have hT : T.ComplexityLE (productNiltestBudget p) :=
        pairNiltest_complexity D E V W hp hV hW
      have hfreq : ∀ i, rationalLogHeight (pairFrequency η θ (N.basis i)) ≤
          productNiltestBudget p :=
        fun i => (pairFrequency_logHeight D E η θ hηheight hθheight i).trans hpq
      have hvert : ∀ z, z ∈ N.filtration.realification.subgroup 1 → ∀ x,
          T.observable (z • x) = CircleFourier.character
            ((realifyFunctional (pairFrequency η θ) z.coord : ℝ) : CircleFourier.Circle) *
              T.observable x := by
        apply piNiltest_vertical (pairModels D E) (pairTests D E V W)
          (pairFrequencies η θ)
        intro i
        cases i
        · exact hθ
        · exact hη
      have hbias' : Real.exp (-productNiltestBudget p) ≤
          ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖ := by
        simp_rw [show ∀ x, T.eval x = V.eval x * W.eval x from
          pairNiltest_eval D E V W hp hV hW]
        exact (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hbias
      have hf := N.stepOne_controlled_symbol_factorization ω hF T (pairFrequency η θ)
        hq hT hfreq hvert origin lengths hlengths hbias'
      have hf' := NilpotentLieFiltration.ControlledSymbolFactorization.mono
        N.filtration N.basis ω hF hf hcost (fun i => by exact_mod_cast hlengths i)
      exact hf'
end OAI.Erdos3

namespace OAI.Erdos3
universe u v
open Module RationalFilteredNilmanifold
open scoped TensorProduct BigOperators
theorem exists_intrinsic_pair_affine_cell_step_drop (s : ℕ) (hs : 1 ≤ s) :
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
  obtain ⟨C, hC, hstep⟩ := exists_intrinsic_pair_positive_step_drop s hs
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
end OAI.Erdos3

end
