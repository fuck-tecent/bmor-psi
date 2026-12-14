import Conjectures.Erdos.ProgressionsPort.G0173
import Conjectures.Erdos.ProgressionsPort.G0174

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateAdaptedOptionQuotientFactors
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t u : ℕ}
    (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L)
    (hI : F.layer (t + 1) ≤ I.toSubmodule)
    (π : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ I, π x = 0) {w : σ → ℕ}

theorem realQuotientPolynomialOrbit_mark
    (g : F.realification.PolynomialOrbit w) :
    map ((realificationLieHom (quotientInducedMark I π hker)).toLinearMap.restrictScalars ℚ)
      (F.realQuotientPolynomialOrbit I hI g).log =
      map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log := by
  change map ((realificationLieHom (quotientInducedMark I π hker)).toLinearMap.restrictScalars ℚ)
    (map ((realificationLieHom (lieQuotientMap I)).toLinearMap.restrictScalars ℚ) g.log) = _
  apply coefficients.injective
  ext a
  simp only [coefficients_map]
  exact quotientInducedMark_real_mk I π hker (coefficients g.log a)

theorem exists_marked_quotient_orbit_lift
    (q : (F.quotientLie I hI).realification.PolynomialOrbit w) :
    ∃ g : F.realification.PolynomialOrbit w,
      F.realQuotientPolynomialOrbit I hI g = q ∧
      map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log =
        map ((realificationLieHom (quotientInducedMark I π hker)).toLinearMap.restrictScalars ℚ)
          q.log := by
  obtain ⟨g, hg⟩ := F.realQuotientPolynomialOrbit_surjective I hI q
  refine ⟨g, hg, ?_⟩
  rw [← hg]
  exact (F.realQuotientPolynomialOrbit_mark I hI π hker g).symm

theorem exists_prescribed_marked_quotient_orbit_lift
    (G : NilpotentLieFiltration M u)
    (q : (F.quotientLie I hI).realification.PolynomialOrbit w)
    (marked : G.realification.PolynomialOrbit w)
    (hmarked : map
      ((realificationLieHom (quotientInducedMark I π hker)).toLinearMap.restrictScalars ℚ)
      q.log = marked.log) :
    ∃ g : F.realification.PolynomialOrbit w,
      F.realQuotientPolynomialOrbit I hI g = q ∧
      map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log = marked.log ∧
      (∀ z : σ → ℝ, F.realQuotientStepHom I hI
        (F.realification.polynomialOrbitRealEval w z g) =
          (F.quotientLie I hI).realification.polynomialOrbitRealEval w z q) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) π
          (F.realification.polynomialOrbitRealEval w z g) =
            G.realification.polynomialOrbitRealEval w z marked := by
  obtain ⟨g, hq, hm⟩ := F.exists_marked_quotient_orbit_lift I hI π hker q
  have hformal := hm.trans hmarked
  refine ⟨g, hq, hformal, ?_, ?_⟩
  · intro z
    rw [← hq]
    exact (F.realQuotientPolynomialOrbit_realEval I hI g z).symm
  · intro z
    apply NilpotentLieBCHGroup.ext
    change realificationLieHom π (eval₂ z g.log) = eval₂ z marked.log
    rw [← hformal]
    exact (eval₂_map (realificationLieHom π).toLinearMap z g.log).symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d n : ℕ}
  (D : RationalFilteredNilmanifold L s d) (I : LieIdeal ℚ L)
  (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
  (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
  (hQ : Q.filtration = D.filtration.quotientLie I hI) {w : σ → ℕ}

noncomputable def quotientOrbit (g : D.filtration.realification.PolynomialOrbit w) :
    Q.filtration.realification.PolynomialOrbit w :=
  let q := D.filtration.realQuotientPolynomialOrbit I hI g
  polynomialOrbitOfLog q.log (by rw [hQ]; exact q.adapted)

@[simp] theorem quotientOrbit_log (g : D.filtration.realification.PolynomialOrbit w) :
    (D.quotientOrbit I hI Q hQ g).log =
      VectorPolynomial.map (realLieHomToRat (realificationLieHom (lieQuotientMap I))).toLinearMap
        g.log := rfl

theorem quotientOrbit_surjective :
    Function.Surjective (D.quotientOrbit I hI Q hQ (w := w)) := by
  intro q
  let q₀ : (D.filtration.quotientLie I hI).realification.PolynomialOrbit w :=
    polynomialOrbitOfLog q.log (by rw [← hQ]; exact q.adapted)
  obtain ⟨g, hg⟩ := D.filtration.realQuotientPolynomialOrbit_surjective I hI q₀
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact congrArg (fun p => p.log) hg

theorem quotientOrbit_eval (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    Q.filtration.realification.polynomialOrbitEval w x (D.quotientOrbit I hI Q hQ g) =
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)
        (D.filtration.realification.polynomialOrbitEval w x g) := by
  exact D.filtration.realQuotientPolynomialOrbit_eval I hI g x

theorem quotientOrbit_realEval (g : D.filtration.realification.PolynomialOrbit w) (z : σ → ℝ) :
    Q.filtration.realification.polynomialOrbitRealEval w z (D.quotientOrbit I hI Q hQ g) =
      realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)
        (D.filtration.realification.polynomialOrbitRealEval w z g) := by
  exact D.filtration.realQuotientPolynomialOrbit_realEval I hI g z

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

variable {L M σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t u d n : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (I : LieIdeal ℚ L) (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
    (hQ : Q.filtration = D.filtration.quotientLie I hI)
    (π : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ I, π x = 0) {w : σ → ℕ}

theorem quotientOrbit_mark (g : D.filtration.realification.PolynomialOrbit w) :
    map ((realificationLieHom (quotientInducedMark I π hker)).toLinearMap.restrictScalars ℚ)
      (D.quotientOrbit I hI Q hQ g).log =
      map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log := by
  rw [D.quotientOrbit_log I hI Q hQ]
  apply coefficients.injective
  ext a
  simp only [coefficients_map]
  exact quotientInducedMark_real_mk I π hker (coefficients g.log a)

theorem exists_prescribed_marked_quotientOrbit_lift
    (G : NilpotentLieFiltration M u)
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : G.realification.PolynomialOrbit w)
    (hmarked : map
      ((realificationLieHom (quotientInducedMark I π hker)).toLinearMap.restrictScalars ℚ)
      q.log = marked.log) :
    ∃ g : D.filtration.realification.PolynomialOrbit w,
      D.quotientOrbit I hI Q hQ g = q ∧
      map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log = marked.log ∧
      (∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)
        (D.filtration.realification.polynomialOrbitRealEval w z g) =
          Q.filtration.realification.polynomialOrbitRealEval w z q) ∧
      ∀ z : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) π
          (D.filtration.realification.polynomialOrbitRealEval w z g) =
            G.realification.polynomialOrbitRealEval w z marked := by
  obtain ⟨g, hq⟩ := D.quotientOrbit_surjective I hI Q hQ q
  have hformal : map ((realificationLieHom π).toLinearMap.restrictScalars ℚ) g.log =
      marked.log := by
    rw [← D.quotientOrbit_mark I hI Q hQ π hker g, hq]
    exact hmarked
  refine ⟨g, hq, hformal, ?_, ?_⟩
  · intro z
    rw [← hq]
    exact (D.quotientOrbit_realEval I hI Q hQ g z).symm
  · intro z
    apply NilpotentLieBCHGroup.ext
    change realificationLieHom π (eval₂ z g.log) = eval₂ z marked.log
    rw [← hformal]
    exact (eval₂_map (realificationLieHom π).toLinearMap z g.log).symm

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct

variable {L M σ X Ω J : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] [Fintype Ω] [Fintype J]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s t u d n : ℕ} (D : RationalFilteredNilmanifold L s d)
  (I : LieIdeal ℚ L) (hI : D.filtration.layer (t + 1) ≤ I.toSubmodule)
  (Q : RationalFilteredNilmanifold (L ⧸ I) t n)
  (hQ : Q.filtration = D.filtration.quotientLie I hI)

include hQ in

theorem exists_external_marked_quotient_restoration
    (G : NilpotentLieFiltration M u) (φ : L →ₗ⁅ℚ⁆ M)
    (hker : ∀ x ∈ I, φ x = 0) (htop : I.toSubmodule ≤ D.filtration.layer s)
    {w : σ → ℕ} (tests : X → D.Niltest w)
    (htests : ∀ x, (tests x).UnitIntervalValued)
    (quotientObservable : X → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup), quotientObservable x (QuotientGroup.mk
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I) g)) =
      ((tests x).kernelProjection I.toSubmodule htop).observable (QuotientGroup.mk g))
    (q : Q.filtration.realification.PolynomialOrbit w)
    (marked : G.realification.PolynomialOrbit w)
    (hmark : map ((realificationLieHom (quotientInducedMark I φ hker)).toLinearMap.restrictScalars ℚ)
      q.log = marked.log)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → J → σ → ℤ) (weight : X → ℂ)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hweight : ∀ a ∈ H, ∀ j, ‖weight (physical a j)‖ ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
      quotientObservable (physical a j) (QuotientGroup.mk
        (Q.filtration.realification.polynomialOrbitEval w (point a j) q)))).re) :
    ∃ restored : D.filtration.realification.PolynomialOrbit w,
      map (realLieHomToRat (realificationLieHom φ)).toLinearMap restored.log = marked.log ∧
      (∀ x, ((tests x).withOrbit restored).observable = (tests x).observable ∧
        ((tests x).withOrbit restored).UnitIntervalValued ∧
        ∀ p, ((tests x).withOrbit restored).ComplexityLE p ↔ (tests x).ComplexityLE p) ∧
      ∃ H' : Finset Ω, H' ⊆ H ∧ 0 < outer.mass H' ∧
        δ / (2 * B) * outer.mass H ≤ outer.mass H' ∧
        ∀ a ∈ H', δ / 2 ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
          ((tests (physical a j)).withOrbit restored).eval (point a j))).re := by
  obtain ⟨g, hg, hm, _, _⟩ :=
    D.exists_prescribed_marked_quotientOrbit_lift I hI Q hQ φ hker G q marked hmark
  have hpoint (x : X) (z : σ → ℤ) :
      quotientObservable x (QuotientGroup.mk
        (Q.filtration.realification.polynomialOrbitEval w z q)) =
      (((tests x).kernelProjection I.toSubmodule htop).withOrbit g).eval z := by
    rw [← hg, D.quotientOrbit_eval I hI Q hQ]
    exact hrecovery x _
  have hs : ∀ a ∈ H, δ ≤ ((localLaw a).complexMean (fun j => weight (physical a j) *
      (((tests (physical a j)).kernelProjection I.toSubmodule htop).withOrbit g).eval
        (point a j))).re := by
    intro a ha
    simpa only [hpoint] using hscore a ha
  have hkernel : I.toSubmodule ≤ LinearMap.ker φ.toLinearMap := fun x hx => hker x hx
  obtain ⟨restored, hmarked, z, hz, hzmem, hzmap, htests', H', hsub, hpos, hmass, hfinal⟩ :=
    Niltest.exists_external_kernelProjection_prescribed_marked_orbit tests htests G φ
      I.toSubmodule htop hkernel g marked hm outer H hH localLaw physical point
      (fun a j => weight (physical a j)) hB hδ hweight hs
  refine ⟨restored, hmarked, ?_, H', hsub, hpos, hmass, hfinal⟩
  intro x
  exact ⟨(htests' x).1, (htests' x).2.2.2.1, (htests' x).2.2.2.2⟩

end Erdos3.RationalFilteredNilmanifold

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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t dQ : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (ideal : LieIdeal ℚ L) (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := Deck) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)

def lieQuotient :
    AllocatedExternalLocalCandidate C Q Fmark (quotientInducedMark ideal φ hker) marked where
  orbit := D.quotientOrbit ideal hI Q hQ candidate.orbit
  mark_on_slice u hu := by
    rw [D.quotientOrbit_eval ideal hI Q hQ]
    have hcompose :
        realificationMap (hnil := Q.filtration.lowerCentralSeries_eq_bot)
          (hM := Fmark.lowerCentralSeries_eq_bot) (quotientInducedMark ideal φ hker)
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal)
            (D.filtration.realification.polynomialOrbitEval _ u candidate.orbit)) =
        realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Fmark.lowerCentralSeries_eq_bot) φ
          (D.filtration.realification.polynomialOrbitEval _ u candidate.orbit) := by
      apply NilpotentLieBCHGroup.ext
      exact quotientInducedMark_real_mk ideal φ hker _
    exact hcompose.trans (candidate.mark_on_slice u hu)

@[simp] theorem lieQuotient_orbit :
    (candidate.lieQuotient ideal hI Q hQ hker).orbit =
      D.quotientOrbit ideal hI Q hQ candidate.orbit := rfl

theorem lieQuotient_value (u : C.Variables → ℤ) :
    (candidate.lieQuotient ideal hI Q hQ hker).value u =
      (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal)
        (D.filtration.realification.polynomialOrbitEval _ u candidate.orbit)) : Q.Space) := by
  unfold value
  rw [lieQuotient_orbit, D.quotientOrbit_eval ideal hI Q hQ]

theorem lieQuotient_score_eq
    (observable : (X → ℤ) → D.Space → ℂ) (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        observable x (QuotientGroup.mk g))
    (weight : (X → ℤ) → ℂ) :
    (candidate.lieQuotient ideal hI Q hQ hker).score descended weight =
      candidate.score observable weight := by
  unfold score
  simp only [value, lieQuotient_orbit, D.quotientOrbit_eval, hrecovery]

end AllocatedExternalLocalCandidate

namespace AllocatedExternalCandidateProblem

variable {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked
      observable weight cost massThreshold scoreThreshold)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        observable x (QuotientGroup.mk g))

def lieQuotientProblem :
    AllocatedExternalCandidateProblem (E := Deck) A Q Fmark
      (quotientInducedMark ideal φ hker) marked
      descended weight cost massThreshold scoreThreshold where
  productive := P.productive
  mass := P.mass
  chart := P.chart
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side := P.frozen_side
  candidate z := (P.candidate z).lieQuotient ideal hI Q hQ hker
  score z := by
    rw [(P.candidate z).lieQuotient_score_eq ideal hI Q hQ hker
      observable descended hrecovery weight]
    exact P.score z

@[simp] theorem lieQuotientProblem_productive :
    (P.lieQuotientProblem ideal hI Q hQ hker descended hrecovery).productive = P.productive := rfl

theorem lieQuotientProblem_ambientScore
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) (points : Finset ((P.chart z).Variables → ℤ)) :
    (P.lieQuotientProblem ideal hI Q hQ hker descended hrecovery).ambientScore
      (D.quotientOrbit ideal hI Q hQ ambient) z points = P.ambientScore ambient z points := by
  unfold ambientScore
  simp only [lieQuotientProblem, D.quotientOrbit_eval, hrecovery]

theorem conclusion_of_lieQuotient
    {outputCost outputMass outputScore : ℝ}
    (lower : (P.lieQuotientProblem ideal hI Q hQ hker descended hrecovery).Conclusion
      outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  obtain ⟨ambient, hquotient, hmark, _, _⟩ :=
    D.exists_prescribed_marked_quotientOrbit_lift ideal hI Q hQ φ hker
      Fmark lower.ambient marked lower.marked
  refine ⟨{
    ambient := ambient
    marked := hmark
    retained := lower.retained
    subset := lower.subset
    mass := lower.mass
    step := lower.step
    step_pos := lower.step_pos
    slice := lower.slice
    dense := lower.dense
    inside := lower.inside
    score := ?_
  }⟩
  intro z
  have he := P.lieQuotientProblem_ambientScore ideal hI Q hQ hker descended hrecovery
    ambient ⟨z.val, lower.subset z.property⟩ (lower.slice z).integerPoints
  rw [hquotient] at he
  exact (lower.score z).trans_eq he

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d dQ : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (ideal : LieIdeal ℚ L) (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)

include hQ in

theorem quotientMap_mem_layer (j : ℕ) (x : L) (hx : x ∈ D.filtration.layer j) :
    lieQuotientMap ideal x ∈ Q.filtration.layer j := by
  rw [hQ]
  exact D.filtration.quotientLie_mem ideal hI hx

theorem quotientOrbit_polynomialCoordinates {σ : Type*} (w : σ → ℕ)
    (g : D.filtration.realification.PolynomialOrbit w) :
    Q.filtration.realification.polynomialOrbitCoordinates w (D.quotientOrbit ideal hI Q hQ g) =
      D.filtration.realPolynomialGroupMap Q.filtration (lieQuotientMap ideal)
        (D.quotientMap_mem_layer ideal hI Q hQ) w
        (D.filtration.realification.polynomialOrbitCoordinates w g) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  rw [polynomialOrbitCoordinates_log, D.quotientOrbit_log,
    D.filtration.realPolynomialGroupMap_log, polynomialOrbitCoordinates_log]
  rfl

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t dQ : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (ideal : LieIdeal ℚ L) (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)

namespace AllocatedExternalCandidateProblem

variable {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked
      observable weight cost massThreshold scoreThreshold)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        observable x (QuotientGroup.mk g))

theorem exists_withKeep_lieQuotientProblem_common_factors
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {α : Type*} [Fintype α] (e : Basis α ℚ L) (ω : α → ℕ)
    (hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (e '' {i | k ≤ ω i}))
    (ν : Fin dQ → ℕ)
    (hG : ∀ k, Q.filtration.layer k = Submodule.span ℚ (Q.basis '' {i | k ≤ ν i}))
    {H : ℕ} (hentries : ∀ i j, RationalHeightLE (Q.basis.repr (lieQuotientMap ideal (e j)) i) H)
    {pProj q : ℝ} (hpProj : 0 ≤ pProj)
    (hsource : (Fintype.card α : ℝ) ≤ pProj) (htarget : (dQ : ℝ) ≤ pProj)
    (hH : (H : ℝ) ≤ Real.exp pProj)
    (den : ℕ) (hden : 0 < den) (hdenBound : (den : ℝ) ≤ Real.exp pProj)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hfactor : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors e ω hF
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) q den W
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ : {i // keep i} => 1)
          ((P.withKeep keep hkeep).candidate z).orbit)) :
    ∃ denQ : ℕ, 0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
      ∀ z : P.productive,
        Q.filtration.HasCommonRefilteredOrbitFactors Q.basis ν hG
          (fun i : {i // keep i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + q) denQ
          (W.map (D.filtration.associatedGradedMap Q.filtration (lieQuotientMap ideal)
            (D.quotientMap_mem_layer ideal hI Q hQ)))
          (Q.filtration.realification.polynomialOrbitCoordinates (fun _ : {i // keep i} => 1)
            (((P.withKeep keep hkeep).lieQuotientProblem ideal hI Q hQ hker
              descended hrecovery).candidate z).orbit) := by
  obtain ⟨denQ, hpositive, hbound, hdiv, htransport⟩ :=
    D.filtration.exists_common_refiltered_mapped_orbit_factors
      (σ := {i // keep i}) Q.filtration e ω hF Q.basis ν hG
      (lieQuotientMap ideal) (D.quotientMap_mem_layer ideal hI Q hQ)
      hentries hpProj hsource (by simpa only [Fintype.card_fin] using htarget)
      hH den hden hdenBound
  refine ⟨denQ, hpositive, hbound, hdiv, ?_⟩
  intro z
  change Q.filtration.HasCommonRefilteredOrbitFactors Q.basis ν hG
    (fun i : {i // keep i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + q) denQ
    (W.map (D.filtration.associatedGradedMap Q.filtration (lieQuotientMap ideal)
      (D.quotientMap_mem_layer ideal hI Q hQ)))
    (Q.filtration.realification.polynomialOrbitCoordinates (fun _ : {i // keep i} => 1)
      (D.quotientOrbit ideal hI Q hQ ((P.withKeep keep hkeep).candidate z).orbit))
  have ht := htransport _ (fun i => by exact_mod_cast A.sides_pos i.val) q W _ (hfactor z)
  exact Eq.mpr (congrArg
    (Q.filtration.HasCommonRefilteredOrbitFactors Q.basis ν hG
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + q) denQ
      (W.map (D.filtration.associatedGradedMap Q.filtration (lieQuotientMap ideal)
        (D.quotientMap_mem_layer ideal hI Q hQ))))
    (D.quotientOrbit_polynomialCoordinates ideal hI Q hQ
      (fun _ : {i // keep i} => 1) ((P.withKeep keep hkeep).candidate z).orbit)) ht

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieFiltration

variable {Pivot : Type v} [Fintype Pivot]
    {L : Type u} {P : Pivot → Type u}
    [LieRing L] [LieAlgebra ℚ L]
    [∀ j, LieRing (P j)] [∀ j, LieAlgebra ℚ (P j)]
    {s d dQ : ℕ} {dp : Pivot → ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (ideal : LieIdeal ℚ L) (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (partners : ∀ j, RationalFilteredNilmanifold (P j) s (dp j))

include hQ in

theorem optionQuotientMap_mem_layer (k : ℕ)
    (x : ∀ i : Option Pivot, optionLieSpace L P i)
    (hx : x ∈ (optionProduct D partners).filtration.layer k) :
    optionMarkedLieMap (lieQuotientMap ideal) x ∈
      (optionProduct Q partners).filtration.layer k := by
  apply (mem_pi_layer (fun i => (optionFactors Q partners i).filtration) k _).mpr
  intro i
  cases i with
  | none =>
    exact D.quotientMap_mem_layer ideal hI Q hQ k (x none)
      ((mem_pi_layer (fun i => (optionFactors D partners i).filtration) k x).mp hx none)
  | some i =>
    exact (mem_pi_layer (fun i => (optionFactors D partners i).filtration) k x).mp hx (some i)

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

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
    {cost : ℝ} {C : AllocatedExternalLocalChart (E := Deck) A cost}
    {Pivot : Type v} [Fintype Pivot]
    {L M : Type u} {P : Pivot → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [∀ j, LieRing (P j)] [∀ j, LieAlgebra ℚ (P j)]
    {s d dQ : ℕ} {dp : Pivot → ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (ideal : LieIdeal ℚ L) (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)
    (partners : ∀ j, RationalFilteredNilmanifold (P j) s (dp j))
    (partnerOrbit : ∀ j, (partners j).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

theorem optionJoint_lieQuotient_log :
    ((candidate.lieQuotient ideal hI Q hQ hker).optionJoint partners partnerOrbit).orbit.log =
      VectorPolynomial.map
        ((realificationLieHom (optionMarkedLieMap (L := P)
          (lieQuotientMap ideal))).toLinearMap.restrictScalars ℚ)
        (candidate.optionJoint partners partnerOrbit).orbit.log := by
  exact (optionMarkedLieMap_piRealOrbit_log D Q partners (lieQuotientMap ideal)
    (candidate.optionJointLocalOrbits partners partnerOrbit)
    ((candidate.lieQuotient ideal hI Q hQ hker).optionJointLocalOrbits partners partnerOrbit)
    (D.quotientOrbit_log ideal hI Q hQ candidate.orbit).symm (fun _ => rfl)).symm

attribute [local irreducible] NilpotentLieFiltration.realPolynomialGroupMap

theorem optionJoint_lieQuotient_polynomialCoordinates :
    (⟨⟨((candidate.lieQuotient ideal hI Q hQ hker).optionJoint partners partnerOrbit).orbit.log,
        ((candidate.lieQuotient ideal hI Q hQ hker).optionJoint partners partnerOrbit).orbit.property⟩⟩ :
      ((optionProduct Q partners).filtration.realification.adaptedPolynomialFiltration
        (fun _ : C.Variables => 1)).Group) =
      (optionProduct D partners).filtration.realPolynomialGroupMap
        (optionProduct Q partners).filtration
        (optionMarkedLieMap (L := P) (lieQuotientMap ideal))
        (D.optionQuotientMap_mem_layer ideal hI Q hQ partners)
        (fun _ : C.Variables => 1)
        ⟨⟨(candidate.optionJoint partners partnerOrbit).orbit.log,
          (candidate.optionJoint partners partnerOrbit).orbit.property⟩⟩ := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  rw [realPolynomialGroupMap_log]
  exact candidate.optionJoint_lieQuotient_log ideal hI Q hQ hker partners partnerOrbit

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

universe u v

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

noncomputable section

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

namespace AllocatedExternalCandidateProblem

variable {Pivot : Type v} [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    {s d : ℕ} {dp : Pivot → ℕ} {D : RationalFilteredNilmanifold LG s d}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (partners : ∀ j, RationalFilteredNilmanifold (MG j) s (dp j))
    (partnerOrbit : ∀ j, (partners j).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

variable (ideal : LieIdeal ℚ LG)
    (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    {dQ : ℕ} (Q : RationalFilteredNilmanifold (LG ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        observable x (QuotientGroup.mk g))

def optionQuotient :=
  (P.lieQuotientProblem ideal hI Q hQ hker descended hrecovery).optionJoint
    partners partnerOrbit

@[simp] theorem optionQuotient_productive :
    (P.optionQuotient partners partnerOrbit ideal hI Q hQ hker descended hrecovery).productive =
      P.productive := rfl

@[simp] theorem optionQuotient_chart (z : P.productive) :
    (P.optionQuotient partners partnerOrbit ideal hI Q hQ hker descended hrecovery).chart z =
      P.chart z := rfl

theorem conclusion_of_optionQuotient {outputCost outputMass outputScore : ℝ}
    (result : (P.optionQuotient partners partnerOrbit ideal hI Q hQ hker descended hrecovery).Conclusion
      outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) := by
  exact P.conclusion_of_lieQuotient ideal hI Q hQ hker descended hrecovery
    ((P.lieQuotientProblem ideal hI Q hQ hker descended hrecovery).conclusion_of_optionJoint
      partners partnerOrbit result)

theorem exists_withKeep_optionQuotient_common_factors
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {α κ γ : Type*} [Fintype α] [Fintype κ]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D partners).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))
    (c : Basis κ ℚ (∀ i : Option Pivot, optionLieSpace (LG ⧸ ideal) MG i)) (ν : κ → ℕ)
    (hG : ∀ k, (optionProduct Q partners).filtration.layer k =
      Submodule.span ℚ (c '' {i | k ≤ ν i}))
    {H : ℕ} (hentries : ∀ i j, RationalHeightLE
      (c.repr (optionMarkedLieMap (L := MG) (lieQuotientMap ideal) (e j)) i) H)
    {pProj q : ℝ} (hpProj : 0 ≤ pProj)
    (hsource : (Fintype.card α : ℝ) ≤ pProj)
    (htarget : (Fintype.card κ : ℝ) ≤ pProj)
    (hH : (H : ℝ) ≤ Real.exp pProj)
    (den : ℕ) (hden : 0 < den) (hdenBound : (den : ℝ) ≤ Real.exp pProj)
    (W : LieSubalgebra ℚ (optionProduct D partners).filtration.AssociatedGraded)
    (v : γ → (optionProduct D partners).filtration.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (hW : BasisGradedSubmodule
      ((optionProduct D partners).filtration.associatedGradedBasis e ω hF) ω W.toSubmodule)
    (hvH : ∀ a i, rationalLogHeight
      (((optionProduct D partners).filtration.associatedGradedBasis e ω hF).repr (v a) i) ≤ pProj)
    (hfactor : ∀ z : P.productive,
      (optionProduct D partners).filtration.HasCommonRefilteredOrbitFactors e ω hF
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) q den W
        ⟨⟨(((P.withKeep keep hkeep).optionJoint partners partnerOrbit).candidate z).orbit.log,
          (((P.withKeep keep hkeep).optionJoint partners partnerOrbit).candidate z).orbit.property⟩⟩) :
    let F₀ := (optionProduct D partners).filtration
    let FQ := (optionProduct Q partners).filtration
    let ψ := optionMarkedLieMap (L := MG) (lieQuotientMap ideal)
    let hψ := D.optionQuotientMap_mem_layer ideal hI Q hQ partners
    let V := W.map (F₀.associatedGradedMap FQ ψ hψ)
    let vQ := F₀.gradedImageSpanningFamily FQ ψ hψ v
    ∃ denQ : ℕ, 0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
      Submodule.span ℚ (Set.range vQ) = V.toSubmodule ∧
      BasisGradedSubmodule (FQ.associatedGradedBasis c ν hG) ν V.toSubmodule ∧
      (∀ a i, rationalLogHeight ((FQ.associatedGradedBasis c ν hG).repr (vQ a) i) ≤
        (pProj + 2) ^ 4) ∧
      ∀ z : P.productive,
        FQ.HasCommonRefilteredOrbitFactors c ν hG
          (fun i : {i // keep i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + q) denQ V
          ⟨⟨(((P.withKeep keep hkeep).optionQuotient partners partnerOrbit ideal hI Q hQ hker
              descended hrecovery).candidate z).orbit.log,
            (((P.withKeep keep hkeep).optionQuotient partners partnerOrbit ideal hI Q hQ hker
              descended hrecovery).candidate z).orbit.property⟩⟩ := by
  dsimp only
  obtain ⟨denQ, hpositive, hbound, hdiv, htransport⟩ :=
    (optionProduct D partners).filtration.exists_common_refiltered_mapped_orbit_factors
      (σ := {i // keep i}) (optionProduct Q partners).filtration e ω hF c ν hG
      (optionMarkedLieMap (L := MG) (lieQuotientMap ideal))
      (D.optionQuotientMap_mem_layer ideal hI Q hQ partners)
      hentries hpProj hsource htarget hH den hden hdenBound
  obtain ⟨hspan, hgraded, hheight⟩ :=
    (optionProduct D partners).filtration.gradedImage_bounded_spanning
      (optionProduct Q partners).filtration
      (optionMarkedLieMap (L := MG) (lieQuotientMap ideal))
      (D.optionQuotientMap_mem_layer ideal hI Q hQ partners)
      e ω hF c ν hG W v hv hW hpProj hsource hvH
      (fun i j => rationalLogHeight_le_of_height (hentries j i) hH)
  refine ⟨denQ, hpositive, hbound, hdiv, hspan, hgraded, hheight, ?_⟩
  intro z
  have ht := htransport _ (fun i => by exact_mod_cast A.sides_pos i.val) q W _ (hfactor z)
  have he := ((P.withKeep keep hkeep).candidate z).optionJoint_lieQuotient_polynomialCoordinates
    ideal hI Q hQ hker partners partnerOrbit
  exact Eq.mpr (congrArg
    ((optionProduct Q partners).filtration.HasCommonRefilteredOrbitFactors c ν hG
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + q) denQ
      (W.map ((optionProduct D partners).filtration.associatedGradedMap
        (optionProduct Q partners).filtration
        (optionMarkedLieMap (L := MG) (lieQuotientMap ideal))
        (D.optionQuotientMap_mem_layer ideal hI Q hQ partners)))) he) ht

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

end

section

universe u v

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

noncomputable section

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

namespace AllocatedExternalCandidateProblem

variable {Pivot : Type v} [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    {s d : ℕ} {dp : Pivot → ℕ} {D : RationalFilteredNilmanifold LG s d}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (partners : ∀ j, RationalFilteredNilmanifold (MG j) s (dp j))
    (partnerOrbit : ∀ j, (partners j).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

variable (ideal : LieIdeal ℚ LG)
    (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    {dQ : ℕ} (Q : RationalFilteredNilmanifold (LG ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap ideal) g)) =
        observable x (QuotientGroup.mk g))

variable (adapted : (optionProduct Q partners).AdaptedModelData)

def adaptedOptionQuotient :=
  (P.optionQuotient partners partnerOrbit ideal hI Q hQ hker descended hrecovery).adaptedRebase adapted

theorem conclusion_of_adaptedOptionQuotient {outputCost outputMass outputScore : ℝ}
    (result : (P.adaptedOptionQuotient partners partnerOrbit ideal hI Q hQ hker descended hrecovery
      adapted).Conclusion outputCost outputMass outputScore) :
    Nonempty (P.Conclusion outputCost outputMass outputScore) :=
  P.conclusion_of_optionQuotient partners partnerOrbit ideal hI Q hQ hker descended hrecovery
    ((P.optionQuotient partners partnerOrbit ideal hI Q hQ hker descended hrecovery).conclusion_of_adaptedRebase adapted result)

theorem exists_withKeep_adaptedOptionQuotient_common_factors
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {α γ : Type*} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG MG i)) (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D partners).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))
    {H : ℕ} (hentries : ∀ i j, RationalHeightLE
      (adapted.basis.repr (optionMarkedLieMap (L := MG) (lieQuotientMap ideal) (e j)) i) H)
    {pProj q : ℝ} (hpProj : 0 ≤ pProj)
    (hsource : (Fintype.card α : ℝ) ≤ pProj)
    (htarget : (finrank ℚ (∀ i : Option Pivot, optionLieSpace (LG ⧸ ideal) MG i) : ℝ) ≤ pProj)
    (hH : (H : ℝ) ≤ Real.exp pProj)
    (den : ℕ) (hden : 0 < den) (hdenBound : (den : ℝ) ≤ Real.exp pProj)
    (W : LieSubalgebra ℚ (optionProduct D partners).filtration.AssociatedGraded)
    (v : γ → (optionProduct D partners).filtration.AssociatedGraded)
    (hv : Submodule.span ℚ (Set.range v) = W.toSubmodule)
    (hW : BasisGradedSubmodule
      ((optionProduct D partners).filtration.associatedGradedBasis e ω hF) ω W.toSubmodule)
    (hvH : ∀ a i, rationalLogHeight
      (((optionProduct D partners).filtration.associatedGradedBasis e ω hF).repr (v a) i) ≤ pProj)
    (hfactor : ∀ z : P.productive,
      (optionProduct D partners).filtration.HasCommonRefilteredOrbitFactors e ω hF
        (fun i : {i // keep i} => (A.sides i.val : ℝ)) q den W
        ⟨⟨(((P.withKeep keep hkeep).optionJoint partners partnerOrbit).candidate z).orbit.log,
          (((P.withKeep keep hkeep).optionJoint partners partnerOrbit).candidate z).orbit.property⟩⟩) :
    let F₀ := (optionProduct D partners).filtration
    let FQ := adapted.model.filtration
    let ψ := optionMarkedLieMap (L := MG) (lieQuotientMap ideal)
    let hψ := D.optionQuotientMap_mem_layer ideal hI Q hQ partners
    let V := W.map (F₀.associatedGradedMap FQ ψ hψ)
    let vQ := F₀.gradedImageSpanningFamily FQ ψ hψ v
    ∃ denQ : ℕ, 0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
      Submodule.span ℚ (Set.range vQ) = V.toSubmodule ∧
      BasisGradedSubmodule (FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers) adapted.weight V.toSubmodule ∧
      (∀ a i, rationalLogHeight ((FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers).repr (vQ a) i) ≤
        (pProj + 2) ^ 4) ∧
      ∀ z : P.productive,
        FQ.HasCommonRefilteredOrbitFactors adapted.model.basis adapted.weight adapted.model_layers
          (fun i : {i // keep i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + q) denQ V
          ⟨⟨(((P.withKeep keep hkeep).adaptedOptionQuotient partners partnerOrbit ideal hI Q hQ hker
              descended hrecovery adapted).candidate z).orbit.log,
            (((P.withKeep keep hkeep).adaptedOptionQuotient partners partnerOrbit ideal hI Q hQ hker
              descended hrecovery adapted).candidate z).orbit.property⟩⟩ := by
  exact P.exists_withKeep_optionQuotient_common_factors partners partnerOrbit ideal hI Q hQ hker
    descended hrecovery keep hkeep e ω hF adapted.basis adapted.weight adapted.layers hentries
    hpProj hsource (by simpa only [Fintype.card_fin] using htarget) hH den hden hdenBound
    W v hv hW hvH hfactor

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankPreparationPaddedFreezingLifts
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial
open scoped BigOperators TensorProduct

variable {X J : Type} {m q : ℕ} (L : RankPreparationFamily X J m)

@[simp] theorem pad_polynomial [DecidableEq J] (hmq : m ≤ q) :
    (L.pad q).polynomial = L.polynomial := by
  apply L.pad_sum hmq (fun layer => map (coordinateCopySum layer.label) layer.poly)
  change map (coordinateCopySum (R := ℝ) (PEmpty.elim : PEmpty → J))
    (0 : VectorPolynomial X ℝ (PEmpty → ℝ)) = 0
  exact map_zero _

theorem pad_identity [Fintype J] [DecidableEq J] (hmq : m ≤ q)
    (P E : VectorPolynomial X ℝ (J → ℝ)) (ip : J → MvPolynomial X ℤ) (c : J → ℝ)
    (hP : P = L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E) :
    P = (L.pad q).polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + E := by
  simpa only [L.pad_polynomial hmq] using hP

noncomputable def padCoordInclusion (hmq : m ≤ q) :
    (Σ j, (L j).Coord) → Σ j, (L.pad q j).Coord := fun a =>
  ⟨a.1.castLE hmq, cast (congrArg RankPreparationLayer.Coord
    (L.pad_apply_castLE hmq a.1).symm) a.2⟩

private theorem padCoord_isLt (a : Σ j, (L.pad q j).Coord) : a.1.val < m := by
  rcases a with ⟨j, i⟩
  by_cases hj : j.val < m
  · exact hj
  · exact PEmpty.elim (cast (congrArg RankPreparationLayer.Coord
      (L.pad_apply_ge j (by omega))) i)

noncomputable def padCoordRestriction (a : Σ j, (L.pad q j).Coord) :
    Σ j, (L j).Coord :=
  ⟨⟨a.1.val, L.padCoord_isLt a⟩, cast (congrArg RankPreparationLayer.Coord
    (L.pad_apply_lt a.1 (L.padCoord_isLt a))) a.2⟩

@[simp] theorem padCoordRestriction_inclusion (hmq : m ≤ q)
    (a : Σ j, (L j).Coord) :
    L.padCoordRestriction (L.padCoordInclusion hmq a) = a := by
  rcases a with ⟨j, i⟩
  dsimp only [padCoordInclusion, padCoordRestriction]
  apply Sigma.ext
  · exact Fin.ext rfl
  exact (cast_heq _ _).trans (cast_heq _ _)

@[simp] theorem padCoordInclusion_restriction (hmq : m ≤ q)
    (a : Σ j, (L.pad q j).Coord) :
    L.padCoordInclusion hmq (L.padCoordRestriction a) = a := by
  rcases a with ⟨j, i⟩
  dsimp only [padCoordInclusion, padCoordRestriction]
  apply Sigma.ext
  · exact Fin.ext rfl
  exact (cast_heq _ _).trans (cast_heq _ _)

noncomputable def padCoordEquiv (hmq : m ≤ q) :
    (Σ j, (L.pad q j).Coord) ≃ Σ j, (L j).Coord where
  toFun := L.padCoordRestriction
  invFun := L.padCoordInclusion hmq
  left_inv := L.padCoordInclusion_restriction hmq
  right_inv := L.padCoordRestriction_inclusion hmq

private theorem label_cast {A B : RankPreparationLayer X J} (h : A = B)
    (i : A.Coord) : B.label (cast (congrArg RankPreparationLayer.Coord h) i) = A.label i := by
  cases h
  rfl

private theorem eval_cast {A B : RankPreparationLayer X J} (h : A = B)
    (x : X → ℝ) (i : A.Coord) :
    eval x B.poly (cast (congrArg RankPreparationLayer.Coord h) i) = eval x A.poly i := by
  cases h
  rfl

private theorem coefficients_cast {A B : RankPreparationLayer X J} (h : A = B)
    (α : X →₀ ℕ) (i : A.Coord) :
    coefficients B.poly α (cast (congrArg RankPreparationLayer.Coord h) i) =
      coefficients A.poly α i := by
  cases h
  rfl

@[simp] theorem padCoordInclusion_label (hmq : m ≤ q) (a : Σ j, (L j).Coord) :
    (L.pad q (L.padCoordInclusion hmq a).1).label (L.padCoordInclusion hmq a).2 =
      (L a.1).label a.2 :=
  label_cast (L.pad_apply_castLE hmq a.1).symm a.2

@[simp] theorem padCoordEquiv_index (hmq : m ≤ q) (a : Σ j, (L.pad q j).Coord) :
    ((L.padCoordEquiv hmq a).1 : ℕ) = a.1.val := rfl

@[simp] theorem padCoordEquiv_label (hmq : m ≤ q) (a : Σ j, (L.pad q j).Coord) :
    (L (L.padCoordEquiv hmq a).1).label (L.padCoordEquiv hmq a).2 =
      (L.pad q a.1).label a.2 := by
  have h := L.padCoordInclusion_label hmq (L.padCoordRestriction a)
  rw [L.padCoordInclusion_restriction hmq a] at h
  exact h.symm

@[simp] theorem padCoordInclusion_eval (hmq : m ≤ q) (x : X → ℝ)
    (a : Σ j, (L j).Coord) :
    eval x (L.pad q (L.padCoordInclusion hmq a).1).poly (L.padCoordInclusion hmq a).2 =
      eval x (L a.1).poly a.2 :=
  eval_cast (L.pad_apply_castLE hmq a.1).symm x a.2

@[simp] theorem padCoordEquiv_eval (hmq : m ≤ q) (x : X → ℝ)
    (a : Σ j, (L.pad q j).Coord) :
    eval x (L (L.padCoordEquiv hmq a).1).poly (L.padCoordEquiv hmq a).2 =
      eval x (L.pad q a.1).poly a.2 := by
  have h := L.padCoordInclusion_eval hmq x (L.padCoordRestriction a)
  rw [L.padCoordInclusion_restriction hmq a] at h
  exact h.symm

@[simp] theorem padCoordInclusion_coefficients (hmq : m ≤ q) (α : X →₀ ℕ)
    (a : Σ j, (L j).Coord) :
    coefficients (L.pad q (L.padCoordInclusion hmq a).1).poly α
        (L.padCoordInclusion hmq a).2 = coefficients (L a.1).poly α a.2 :=
  coefficients_cast (L.pad_apply_castLE hmq a.1).symm α a.2

@[simp] theorem padCoordEquiv_coefficients (hmq : m ≤ q) (α : X →₀ ℕ)
    (a : Σ j, (L.pad q j).Coord) :
    coefficients (L (L.padCoordEquiv hmq a).1).poly α (L.padCoordEquiv hmq a).2 =
      coefficients (L.pad q a.1).poly α a.2 := by
  have h := L.padCoordInclusion_coefficients hmq α (L.padCoordRestriction a)
  rw [L.padCoordInclusion_restriction hmq a] at h
  exact h.symm

theorem pad_coordinateCopySum {R : Type*} [CommRing R] [DecidableEq J]
    (hmq : m ≤ q) (v : (Σ j, (L j).Coord) → R) :
    coordinateCopySum (fun a : Σ j, (L.pad q j).Coord => (L.pad q a.1).label a.2)
        (fun a => v (L.padCoordEquiv hmq a)) =
      coordinateCopySum (fun a : Σ j, (L j).Coord => (L a.1).label a.2) v := by
  ext j
  apply Fintype.sum_equiv (L.padCoordEquiv hmq)
  intro a
  dsimp only
  simp only [L.padCoordEquiv_label]

theorem pad_coordinateCopySum_family {R : Type*} [CommRing R] [DecidableEq J]
    (hmq : m ≤ q) (v : ∀ j, (L j).Coord → R) :
    (∑ j, coordinateCopySum (L.pad q j).label
      (fun i => v (L.padCoordEquiv hmq ⟨j, i⟩).1 (L.padCoordEquiv hmq ⟨j, i⟩).2)) =
      ∑ j, coordinateCopySum (L j).label (v j) := by
  ext j
  simpa only [coordinateCopySum_apply, Fintype.sum_sigma, Finset.sum_apply] using
    congrFun (L.pad_coordinateCopySum hmq (fun a => v a.1 a.2)) j

theorem pad_integerRemainder [Fintype J] [DecidableEq J] (hmq : m ≤ q)
    (ip : J → MvPolynomial X ℤ) (β : ∀ j, (L j).Coord → MvPolynomial X ℤ) :
    (L.pad q).integerRemainder ip
      (fun j i => β (L.padCoordEquiv hmq ⟨j, i⟩).1 (L.padCoordEquiv hmq ⟨j, i⟩).2) =
        L.integerRemainder ip β := by
  unfold integerRemainder
  rw [L.pad_coordinateCopySum_family hmq β]

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial

variable {X J : Type} {m q : ℕ} (L : RankPreparationFamily X J m)

noncomputable def unpadCenter (hmq : m ≤ q)
    (c : ∀ j, (L.pad q j).Coord → ℝ) : ∀ j, (L j).Coord → ℝ := fun j i =>
  c ((L.padCoordEquiv hmq).symm ⟨j, i⟩).1 ((L.padCoordEquiv hmq).symm ⟨j, i⟩).2

@[simp] theorem unpadCenter_equiv (hmq : m ≤ q)
    (c : ∀ j, (L.pad q j).Coord → ℝ) (a : Σ j, (L.pad q j).Coord) :
    L.unpadCenter hmq c (L.padCoordEquiv hmq a).1 (L.padCoordEquiv hmq a).2 =
      c a.1 a.2 := by
  exact congrArg (fun b : Σ j, (L.pad q j).Coord => c b.1 b.2)
    ((L.padCoordEquiv hmq).symm_apply_apply a)

private theorem space_cast {K L' : RankPreparationLayer X J} (h : K = L')
    (v : K.Coord → ℝ) (hv : v ∈ K.space) :
    (fun i => v (cast (congrArg RankPreparationLayer.Coord h.symm) i)) ∈ L'.space := by
  subst L'
  exact hv

theorem unpadCenter_mem (hmq : m ≤ q) (c : ∀ j, (L.pad q j).Coord → ℝ)
    (hc : ∀ j, c j ∈ (L.pad q j).space) (j : Fin m) :
    L.unpadCenter hmq c j ∈ (L j).space := by
  exact space_cast (L.pad_apply_castLE hmq j) (c (j.castLE hmq)) (hc (j.castLE hmq))

noncomputable def padFullTaggedEquiv (hmq : m ≤ q) :
    (X ⊕ (Σ j, (L.pad q j).Coord)) ≃ (X ⊕ (Σ j, (L j).Coord)) :=
  (Equiv.refl X).sumCongr (L.padCoordEquiv hmq)

@[simp] theorem padFullTaggedEquiv_weight (hmq : m ≤ q)
    (a : X ⊕ (Σ j, (L.pad q j).Coord)) :
    fullTaggedVariableWeight (fun j => (L j).Coord) (L.padFullTaggedEquiv hmq a) =
      fullTaggedVariableWeight (fun j => (L.pad q j).Coord) a := by
  cases a with
  | inl x => rfl
  | inr a =>
    change (L.padCoordEquiv hmq a).1.val + 1 = a.1.val + 1
    rw [L.padCoordEquiv_index]

theorem pad_fullTaggedPhysicalIntegerPoint (hmq : m ≤ q)
    (c : ∀ j, (L.pad q j).Coord → ℝ) (x : X → ℤ)
    (a : X ⊕ (Σ j, (L.pad q j).Coord)) :
    fullTaggedPhysicalIntegerPoint (fun j => (L.pad q j).Coord)
        (fun j => (L.pad q j).poly) c x a =
      fullTaggedPhysicalIntegerPoint (fun j => (L j).Coord)
        (fun j => (L j).poly) (L.unpadCenter hmq c) x (L.padFullTaggedEquiv hmq a) := by
  cases a with
  | inl x => rfl
  | inr a =>
    change round (eval (fun i => (x i : ℝ)) (L.pad q a.1).poly a.2 - c a.1 a.2) =
      round (eval (fun i => (x i : ℝ)) (L (L.padCoordEquiv hmq a).1).poly
        (L.padCoordEquiv hmq a).2 -
        L.unpadCenter hmq c (L.padCoordEquiv hmq a).1 (L.padCoordEquiv hmq a).2)
    rw [L.padCoordEquiv_eval, L.unpadCenter_equiv]

theorem pad_fullTaggedPhysicalIntegerPoint_restrict (hmq : m ≤ q)
    (c : ∀ j, (L.pad q j).Coord → ℝ) (x : X → ℤ) :
    (fun a => fullTaggedPhysicalIntegerPoint (fun j => (L.pad q j).Coord)
      (fun j => (L.pad q j).poly) c x ((L.padFullTaggedEquiv hmq).symm a)) =
    fullTaggedPhysicalIntegerPoint (fun j => (L j).Coord)
      (fun j => (L j).poly) (L.unpadCenter hmq c) x := by
  funext a
  rw [L.pad_fullTaggedPhysicalIntegerPoint, Equiv.apply_symm_apply]

theorem pad_fullTagged_observer {E : Type*} (hmq : m ≤ q)
    (c : ∀ j, (L.pad q j).Coord → ℝ) (x : X → ℤ)
    (F : ((X ⊕ (Σ j, (L j).Coord)) → ℤ) → E) :
    F (fun a => fullTaggedPhysicalIntegerPoint (fun j => (L.pad q j).Coord)
      (fun j => (L.pad q j).poly) c x ((L.padFullTaggedEquiv hmq).symm a)) =
    F (fullTaggedPhysicalIntegerPoint (fun j => (L j).Coord)
      (fun j => (L j).poly) (L.unpadCenter hmq c) x) := by
  rw [L.pad_fullTaggedPhysicalIntegerPoint_restrict]

noncomputable def padLowTaggedEquiv (hmq : m ≤ q) (d : ℕ) :
    LowTaggedIndex (fun j => (L.pad q j).Coord) d ≃
      LowTaggedIndex (fun j => (L j).Coord) d :=
  (L.padCoordEquiv hmq).subtypeEquiv (fun a => by
    change a.1.val + 1 ≤ d ↔ (L.padCoordEquiv hmq a).1.val + 1 ≤ d
    rw [L.padCoordEquiv_index])

theorem pad_lowTagged_card (hmq : m ≤ q) (d : ℕ) :
    Fintype.card (LowTaggedIndex (fun j => (L.pad q j).Coord) d) =
      Fintype.card (LowTaggedIndex (fun j => (L j).Coord) d) :=
  Fintype.card_congr (L.padLowTaggedEquiv hmq d)

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial
open scoped BigOperators

variable {X J : Type} {Vars : Type*} {m q : ℕ}
    (L : RankPreparationFamily X J m)

noncomputable def unpadFreezingLifts (hmq : m ≤ q)
    (β : ∀ j, (L.pad q j).Coord → MvPolynomial Vars ℤ) :
    ∀ j, (L j).Coord → MvPolynomial Vars ℤ := fun j i =>
  β (L.padCoordInclusion hmq ⟨j, i⟩).1 (L.padCoordInclusion hmq ⟨j, i⟩).2

theorem unpadFreezingLifts_degree (hmq : m ≤ q)
    (β : ∀ j, (L.pad q j).Coord → MvPolynomial Vars ℤ)
    (hβ : ∀ j i, (β j i).totalDegree ≤ j.val + 1) :
    ∀ j i, (L.unpadFreezingLifts hmq β j i).totalDegree ≤ j.val + 1 := by
  intro j i
  exact hβ (L.padCoordInclusion hmq ⟨j, i⟩).1 (L.padCoordInclusion hmq ⟨j, i⟩).2

theorem unpadFreezingLifts_bound (hmq : m ≤ q)
    (β : ∀ j, (L.pad q j).Coord → MvPolynomial Vars ℤ)
    (c : ∀ j, (L.pad q j).Coord → ℝ)
    (point : (Vars → ℝ) → X → ℝ) (domain : Set (Vars → ℝ)) (ε : Fin q → ℝ)
    (hsmall : ∀ t ∈ domain, ∀ j i,
      |eval (point t) (L.pad q j).poly i - c j i -
        MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℝ) (β j i))| ≤ ε j) :
    ∀ t ∈ domain, ∀ j i,
      |eval (point t) (L j).poly i - L.unpadCenter hmq c j i -
        MvPolynomial.eval t
          (MvPolynomial.map (Int.castRingHom ℝ) (L.unpadFreezingLifts hmq β j i))| ≤
        ε (j.castLE hmq) := by
  intro t ht j i
  have h := hsmall t ht (L.padCoordInclusion hmq ⟨j, i⟩).1
    (L.padCoordInclusion hmq ⟨j, i⟩).2
  rw [L.padCoordInclusion_eval hmq (point t)] at h
  exact h

theorem exists_unpadded_freezing_lifts (hmq : m ≤ q)
    (β : ∀ j, (L.pad q j).Coord → MvPolynomial Vars ℤ)
    (hβ : ∀ j i, (β j i).totalDegree ≤ j.val + 1)
    (c : ∀ j, (L.pad q j).Coord → ℝ)
    (point : (Vars → ℝ) → X → ℝ) (domain : Set (Vars → ℝ)) (ε : Fin q → ℝ)
    (hsmall : ∀ t ∈ domain, ∀ j i,
      |eval (point t) (L.pad q j).poly i - c j i -
        MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℝ) (β j i))| ≤ ε j) :
    ∃ βold : ∀ j, (L j).Coord → MvPolynomial Vars ℤ,
      (∀ j i, (βold j i).totalDegree ≤ j.val + 1) ∧
      ∀ t ∈ domain, ∀ j i,
        |eval (point t) (L j).poly i - L.unpadCenter hmq c j i -
          MvPolynomial.eval t (MvPolynomial.map (Int.castRingHom ℝ) (βold j i))| ≤
          ε (j.castLE hmq) :=
  ⟨L.unpadFreezingLifts hmq β, L.unpadFreezingLifts_degree hmq β hβ,
    L.unpadFreezingLifts_bound hmq β c point domain ε hsmall⟩

theorem pad_coordinateWeighted_sum (hmq : m ≤ q) (ε : Fin q → ℝ) :
    (∑ j : Fin m, (Fintype.card (L j).Coord : ℝ) * ε (j.castLE hmq)) =
      ∑ j : Fin q, (Fintype.card (L.pad q j).Coord : ℝ) * ε j := by
  apply Fintype.sum_of_injective (Fin.castLE hmq)
    (fun i j hij => Fin.ext (congrArg (fun k : Fin q => k.val) hij))
  · intro j hj
    have hge : m ≤ j.val := by
      by_contra hnot
      have hlt : j.val < m := by omega
      exact hj ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
    rw [L.pad_apply_ge j hge]
    change (Fintype.card PEmpty : ℝ) * ε j = 0
    simp
  · intro j
    rw [L.pad_apply_castLE hmq j]

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalLocalCandidateOptionQuotientChart
noncomputable section
namespace OAI

section

universe u v

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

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
    {cost : ℝ} {C : AllocatedExternalLocalChart (E := Deck) A cost}
    {Pivot : Type v} [Fintype Pivot]
    {L M : Type u} {P : Pivot → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [∀ j, LieRing (P j)] [∀ j, LieAlgebra ℚ (P j)]
    {s d dQ : ℕ} {dp : Pivot → ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (ideal : LieIdeal ℚ L) (hI : D.filtration.layer (s + 1) ≤ ideal.toSubmodule)
    (Q : RationalFilteredNilmanifold (L ⧸ ideal) s dQ)
    (hQ : Q.filtration = D.filtration.quotientLie ideal hI)
    (hker : ∀ x ∈ ideal, φ x = 0)
    (partners : ∀ j, RationalFilteredNilmanifold (P j) s (dp j))
    (partnerOrbit : ∀ j, (partners j).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

attribute [local irreducible] NilpotentLieFiltration.realPolynomialGroupMap
    NilpotentLieFiltration.weightedAdaptedRealChartHom

theorem optionJoint_lieQuotient_chart_polynomialCoordinates
    {K : Type*} (β : C.Variables → MvPolynomial K ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : K => 1) 1) :
    (optionProduct Q partners).filtration.weightedAdaptedRealChartHom
      (fun _ : C.Variables => 1) (fun _ : K => 1) β hβ
      ((optionProduct Q partners).filtration.realification.polynomialOrbitCoordinates
        (fun _ : C.Variables => 1)
        ((candidate.lieQuotient ideal hI Q hQ hker).optionJoint partners partnerOrbit).orbit) =
      (optionProduct D partners).filtration.realPolynomialGroupMap
        (optionProduct Q partners).filtration
        (optionMarkedLieMap (L := P) (lieQuotientMap ideal))
        (D.optionQuotientMap_mem_layer ideal hI Q hQ partners)
        (fun _ : K => 1)
        ((optionProduct D partners).filtration.weightedAdaptedRealChartHom
          (fun _ : C.Variables => 1) (fun _ : K => 1) β hβ
          ((optionProduct D partners).filtration.realification.polynomialOrbitCoordinates
            (fun _ : C.Variables => 1) (candidate.optionJoint partners partnerOrbit).orbit)) := by
  calc
    _ = (optionProduct Q partners).filtration.weightedAdaptedRealChartHom
        (fun _ : C.Variables => 1) (fun _ : K => 1) β hβ
        ((optionProduct D partners).filtration.realPolynomialGroupMap
          (optionProduct Q partners).filtration
          (optionMarkedLieMap (L := P) (lieQuotientMap ideal))
          (D.optionQuotientMap_mem_layer ideal hI Q hQ partners)
          (fun _ : C.Variables => 1)
          ((optionProduct D partners).filtration.realification.polynomialOrbitCoordinates
            (fun _ : C.Variables => 1) (candidate.optionJoint partners partnerOrbit).orbit)) :=
      congrArg ((optionProduct Q partners).filtration.weightedAdaptedRealChartHom
        (fun _ : C.Variables => 1) (fun _ : K => 1) β hβ)
        (candidate.optionJoint_lieQuotient_polynomialCoordinates
          ideal hI Q hQ hker partners partnerOrbit)
    _ = _ := ((optionProduct D partners).filtration.realPolynomialGroupMap_weightedAdaptedRealChartHom
      (optionProduct Q partners).filtration
      (optionMarkedLieMap (L := P) (lieQuotientMap ideal))
      (D.optionQuotientMap_mem_layer ideal hI Q hQ partners)
      (fun _ : C.Variables => 1) (fun _ : K => 1) β hβ
      ((optionProduct D partners).filtration.realification.polynomialOrbitCoordinates
        (fun _ : C.Variables => 1) (candidate.optionJoint partners partnerOrbit).orbit)).symm

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPaddedRecoveredPreparedFreeze
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel
open scoped BigOperators TensorProduct Classical

variable {m q s D E : ℕ} {X G : Type} [Fintype X] [Fintype G]
variable (L : RankPreparationFamily X (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (Deck j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B

include hmq in
omit [Fintype X] [∀ j, Fintype (Deck j)] in

theorem exists_freeze_allocated_padded_recovered_sample
    {A : PolynomialPatch X s (D + E)} (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (c : ∀ j, U j) (a : X → ℤ) (v : Option Vars × X → ℤ)
    (sample : CoefficientSamplerArrays (K := Vars) I n)
    (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ)
    (hread : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      (fun j => (L.pad q j).poly) hm c a v sample read)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain)
    (parentDomain : Set (X → ℤ))
    (herr : ∀ x ∈ parentDomain, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    (hbudget : (D : ℝ) * (2 * ((∑ j, (Fintype.card (L.pad q j).Coord : ℝ) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j))) + δ)) < 1 / 12)
    (hscoreBudget : A.kernel.lip * ((D : ℝ) * (2 *
      ((∑ j, (Fintype.card (L.pad q j).Coord : ℝ) *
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
    (fun j => (L.pad q j).poly) hm hσ1 C hC hchart hp c a v sample read
  let ε : Fin q → ℝ := fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * R j)
  have hε : ∀ j, 0 ≤ ε j := by
    intro j
    exact mul_nonneg (hC j) (mul_nonneg (by positivity) (hR j).le)
  let domain : Set (Vars → ℝ) := Set.range (fun u k => (t u k : ℝ))
  obtain ⟨u₀, bref, href⟩ := A.exists_contributing_site_of_pos_score point score
    ((half_pos hgain).trans_le hscore')
  let : Nonempty Ω := ⟨u₀⟩
  let βold := L.unpadFreezingLifts hmq β
  have hβold : ∀ j i, (βold j i).totalDegree ≤ j.val + 1 :=
    L.unpadFreezingLifts_degree hmq β hβ
  let εold := fun j : Fin m => ε (j.castLE hmq)
  have hsum : (∑ j : Fin m, (Fintype.card (L j).Coord : ℝ) * εold j) =
      ∑ j : Fin q, (Fintype.card (L.pad q j).Coord : ℝ) * ε j :=
    L.pad_coordinateWeighted_sum hmq ε
  have hbudgetOld : (D : ℝ) * (2 *
      ((∑ j : Fin m, (Fintype.card (L j).Coord : ℝ) * εold j) + δ)) < 1 / 12 := by
    rw [hsum]
    exact hbudget
  have hsmallOld := L.unpadFreezingLifts_bound hmq β (fun j => (c j).val)
    (fun x v => (frame none v : ℝ) + ∑ k, (frame (some k) v : ℝ) * x k)
    domain ε (by
      rintro x ⟨u, rfl⟩
      exact hsmall _ (hbox u))
  obtain ⟨A', hLip, hweight, hclose⟩ := F.exists_freeze_prepared_affine L ip hip c₀ err
    hprepare frame βold hβold (L.unpadCenter hmq (fun j => (c j).val))
    εold (fun j => hε _) hδ domain
    (by rintro x ⟨u, rfl⟩; exact ⟨t u, rfl⟩)
    hsmallOld
    (by
      rintro x ⟨u, rfl⟩ i
      simpa only [frame, integerAffineMap, Int.cast_add, Int.cast_sum, Int.cast_mul] using
        herr _ (hinside u) i)
    (fun k => (t u₀ k : ℝ)) ⟨u₀, rfl⟩ bref href hbudgetOld
  rw [hsum] at hclose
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

-- OAI.Combinatorics.Progressions.Geometry.AllocatedPaddedParameterBoxEarlyFreeze
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel
open scoped BigOperators TensorProduct Classical

variable {m q s D E : ℕ} {X G : Type} [Fintype X] [Fintype G]
variable (L : RankPreparationFamily X (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (Deck j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

include hmq in
omit [∀ j, Fintype (Deck j)] in
theorem exists_freeze_allocated_padded_parameter_box
    {A : PolynomialPatch X s (D + E)} (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (c : ∀ j, U j) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n))
          (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := Vars) I n)
    (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ)
    (hread : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      (fun j => (L.pad q j).poly) hm c z.1.val z.2.val sample read)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain)
    (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    (hδbudget : δ ≤ gain / (128 * ((D : ℝ) + 1) * (A.kernel.lip + 1)))
    {Pearly : ℝ}
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (hinflation : ∀ j,
      (32 * ((D : ℝ) + 1) * (A.kernel.lip + 1) * ((q : ℝ) + 1) / gain) *
        (Fintype.card (L.pad q j).Coord : ℝ) * C j ≤ Real.exp Pearly)
    (score : integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) → ℝ) (hscoreBound : ∀ u, |score u| ≤ 1)
    (hscore : gain / 2 ≤ 𝔼 u, score u * A.value
      (fun x => (integerAffineMap (fun x k => jointIntegerFrame (z.1.val,z.2.val) (some k) x)
        (jointIntegerFrame (z.1.val,z.2.val) none) u.val x : ℝ))) :
    ∃ A' : PolynomialPatch Vars s E,
      A'.kernel.lip = A.kernel.lip ∧
      (∀ i, A'.weight i = A.weight (i.natAdd D)) ∧
      7 * gain / 16 ≤ 𝔼 u, score u * A'.value (fun k => (u.val k : ℝ)) := by
  classical
  have hLip : 0 ≤ (A.kernel.lip : ℝ) := NNReal.coe_nonneg _
  let C' : Fin q → ℝ := fun j =>
    (32 * ((D : ℝ) + 1) * (A.kernel.lip + 1) * ((q : ℝ) + 1) / gain) *
      (Fintype.card (L.pad q j).Coord : ℝ) * C j
  have hC' : ∀ j, 0 ≤ C' j := by
    intro j
    dsimp [C']
    exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) hgain.le)
      (Nat.cast_nonneg _)) (hC j)
  have hbud := preparedFreezingRadiusBudget_of_inflated_chart
    (fun j => Fintype.card (L.pad q j).Coord) (fun j => Fintype.card (I j)) C R
    hLip hgain hgain1 (hearly C' hC' hinflation) hδbudget
  have hbox : ∀ (u : integerBox sides) k,
      |(u.val k : ℝ)| ≤ layerSamplerBox B U b S k := by
    intro u k
    have hu := (mem_integerBox sides u.val).mp u.property k
    have h0 : (0 : ℝ) ≤ u.val k := by exact_mod_cast hu.1
    rw [abs_of_nonneg h0]
    have hk : layerSamplerBox B U b S k = (sides k : ℝ) := by cases k <;> rfl
    rw [hk]
    exact_mod_cast hu.2.le
  have hinside : ∀ u : integerBox sides,
      integerAffineMap (fun x k => jointIntegerFrame (z.1.val,z.2.val) (some k) x)
        (jointIntegerFrame (z.1.val,z.2.val) none) u.val ∈ (integerBox N : Set (X → ℤ)) := by
    intro u
    rw [integerAffineMap_jointIntegerFrame]
    exact narrow_jointIntegerPhysicalSite_mem_box
      (allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)) hτ hτhalf hξ1 u.val
      (allocatedParameterBox_root_bound B U b S u) N hN hsize z
  apply F.exists_freeze_allocated_padded_recovered_sample L hmq B U b hb o S hR hσ ip hip c₀ err
    hprepare hm hp hσ1 C hC hchart c z.1.val z.2.val sample read hread hδ hgain
    (integerBox N) herr _ _ Subtype.val hbox hinside score hscoreBound hscore
  · simpa only [mul_assoc] using hbud.1
  · simpa only [mul_assoc] using hbud.2

end Erdos3.PolynomialPatch.LowestLayerModel

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel
open scoped BigOperators TensorProduct Classical

variable {m q s D E : ℕ} {X G : Type} [Fintype X] [Fintype G]
variable (L : RankPreparationFamily X (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (Deck j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

include hmq in
omit [∀ j, Fintype (Deck j)] in
theorem exists_freeze_allocated_padded_parameter_box_of_early_bounds
    {A : PolynomialPatch X s (D + E)} (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (c : ∀ j, U j) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n))
          (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := Vars) I n)
    (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ)
    (hread : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      (fun j => (L.pad q j).poly) hm c z.1.val z.2.val sample read)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain)
    (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    {p Pearly : ℝ} (hp0 : 0 ≤ p)
    (hDlog : (D : ℝ) ≤ Real.exp p) (hqlog : (q : ℝ) ≤ Real.exp p)
    (hLlog : (A.kernel.lip : ℝ) ≤ Real.exp p)
    (hNlog : ∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ Real.exp p)
    (hClog : ∀ j, C j ≤ Real.exp p) (hgainlog : Real.exp (-p) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * p + 130)))
    (hPearly : 6 * p + 35 ≤ Pearly)
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (score : integerBox (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)) → ℝ) (hscoreBound : ∀ u, |score u| ≤ 1)
    (hscore : gain / 2 ≤ 𝔼 u, score u * A.value
      (fun x => (integerAffineMap (fun x k => jointIntegerFrame (z.1.val,z.2.val) (some k) x)
        (jointIntegerFrame (z.1.val,z.2.val) none) u.val x : ℝ))) :
    ∃ A' : PolynomialPatch Vars s E,
      A'.kernel.lip = A.kernel.lip ∧
      (∀ i, A'.weight i = A.weight (i.natAdd D)) ∧
      7 * gain / 16 ≤ 𝔼 u, score u * A'.value (fun k => (u.val k : ℝ)) := by
  have hδbudget := (preparedFreezingEarlyLogBudget (N := 0) (C := 0)
    hp0 (NNReal.coe_nonneg A.kernel.lip) le_rfl hDlog hqlog hLlog
    (by simpa only [Nat.cast_zero] using Real.exp_nonneg p) (Real.exp_nonneg p) hgainlog hδearly).2
  have hinflation : ∀ j,
      (32 * ((D : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) * ((q : ℝ) + 1) / gain) *
        (Fintype.card (L.pad q j).Coord : ℝ) * C j ≤ Real.exp Pearly := by
    intro j
    exact ((preparedFreezingEarlyLogBudget hp0 (NNReal.coe_nonneg A.kernel.lip)
      (hC j) hDlog hqlog hLlog (hNlog j) (hClog j) hgainlog hδearly).1).trans
      (Real.exp_le_exp.mpr hPearly)
  exact F.exists_freeze_allocated_padded_parameter_box L hmq B U b hb o S hR hσ ip hip c₀ err
    hprepare hm hp hσ1 C hC hchart c N hN hτ hτhalf hξ1 hsize z sample read hread
    hδ hgain hgain1 herr hδbudget hearly hinflation score hscoreBound hscore

end Erdos3.PolynomialPatch.LowestLayerModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedDilatedDeterminingSlots
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily
open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
variable {E : Fin m → Type} [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space))]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)))
variable (c : ∀ j, (L j).space)
variable (hmem : ∀ j α, coefficients (L j).poly α ∈ (L j).space)

noncomputable def dilatedCenteredDeterminingPolynomial (q : ℕ)
    (a : Fin (Fintype.card (Σ j, E j))) : MvPolynomial X ℝ :=
  (q : ℝ)⁻¹ • L.centeredDeterminingPolynomial bW c hmem a

noncomputable def dilatedSortedDeterminingMatrix (q : ℕ) {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) :
    Fin n → Fin (Fintype.card (Σ j, E j)) → ℤ :=
  dilatedIntegerMatrix q (L.sortedDeterminingMatrix bW e)

theorem dilatedCenteredDeterminingPolynomial_support (q : ℕ)
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (a : Fin (Fintype.card (Σ j, E j))) :
    L.dilatedCenteredDeterminingPolynomial bW c hmem q a ∈
      weightedSupportLE (fun _ : X => 1) (sortedLayerCoordinateWeight E a) :=
  (weightedSupportLE _ _).smul_mem _
    (L.centeredDeterminingPolynomial_support bW c hmem hdegree a)

@[simp] theorem dilatedCenteredDeterminingPolynomial_eval (q : ℕ)
    (x : X → ℝ) (a : Fin (Fintype.card (Σ j, E j))) :
    MvPolynomial.aeval x (L.dilatedCenteredDeterminingPolynomial bW c hmem q a) =
      MvPolynomial.aeval x (L.centeredDeterminingPolynomial bW c hmem a) / (q : ℝ) := by
  simp [dilatedCenteredDeterminingPolynomial, map_smul, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

theorem dilatedCenteredDeterminingPolynomial_reconstruction (q : ℕ) (hq : 0 < q)
    {n : ℕ} (e : Fin n ≃ L.PreparedCoordinate) (x : X → ℝ) (i : Fin n) :
    realIntegerMatrix (L.dilatedSortedDeterminingMatrix bW q e)
      (fun a => MvPolynomial.aeval x (L.dilatedCenteredDeterminingPolynomial bW c hmem q a)) i =
      eval x (L (e i).1).poly (e i).2 - (c (e i).1).val (e i).2 := by
  simp only [dilatedSortedDeterminingMatrix, dilatedCenteredDeterminingPolynomial_eval]
  rw [realIntegerMatrix_dilated_div q (L.sortedDeterminingMatrix bW e) hq]
  exact L.centeredDeterminingPolynomial_reconstruction bW c hmem e x i

theorem fullTaggedBufferedCoordinates_eq_dilatedCenteredDetermining (q : ℕ) (hq : 0 < q)
    {n : ℕ} (e : Fin n ≃ L.PreparedCoordinate) (x : X → ℤ) :
    fullTaggedBufferedCoordinates e (fun j => (L j).poly) (fun j => (c j).val) x =
      realIntegerMatrix (L.dilatedSortedDeterminingMatrix bW q e)
        (fun a => MvPolynomial.aeval (fun i => (x i : ℝ))
          (L.dilatedCenteredDeterminingPolynomial bW c hmem q a)) := by
  funext i
  exact (L.dilatedCenteredDeterminingPolynomial_reconstruction bW c hmem q hq e
    (fun i => (x i : ℝ)) i).symm

theorem dilatedSortedDeterminingMatrix_dvd (q : ℕ) {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n)
    (a : Fin (Fintype.card (Σ j, E j))) :
    (q : ℤ) ∣ L.dilatedSortedDeterminingMatrix bW q e i a :=
  ⟨L.sortedDeterminingMatrix bW e i a, rfl⟩

theorem dilatedSortedDeterminingMatrix_weight (q : ℕ) {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n)
    (a : Fin (Fintype.card (Σ j, E j)))
    (hne : L.dilatedSortedDeterminingMatrix bW q e i a ≠ 0) :
    sortedLayerCoordinateWeight E a ≤ (e i).1.val + 1 := by
  apply L.sortedDeterminingMatrix_weight bW e i a
  intro hzero
  apply hne
  simp [dilatedSortedDeterminingMatrix, dilatedIntegerMatrix, hzero]

theorem dilatedSortedDeterminingMatrix_row_abs_sum_le (q : ℕ) {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n) {K : ℝ}
    (hK : (∑ a, |(L.sortedDeterminingMatrix bW e i a : ℝ)|) ≤ K) :
    (∑ a, |(L.dilatedSortedDeterminingMatrix bW q e i a : ℝ)|) ≤ (q : ℝ) * K :=
  dilatedIntegerMatrix_row_abs_sum_le q (L.sortedDeterminingMatrix bW e) i hK

theorem dilatedSortedDeterminingMatrix_row_abs_sum_le_exp (q : ℕ) {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (i : Fin n) {a b : ℝ}
    (hq : (q : ℝ) ≤ Real.exp a)
    (hM : (∑ j, |(L.sortedDeterminingMatrix bW e i j : ℝ)|) ≤ Real.exp b) :
    (∑ j, |(L.dilatedSortedDeterminingMatrix bW q e i j : ℝ)|) ≤ Real.exp (a + b) := by
  calc
    _ ≤ (q : ℝ) * Real.exp b := L.dilatedSortedDeterminingMatrix_row_abs_sum_le bW q e i hM
    _ ≤ Real.exp a * Real.exp b := mul_le_mul_of_nonneg_right hq (Real.exp_nonneg b)
    _ = Real.exp (a + b) := (Real.exp_add a b).symm

noncomputable def dilatedCenteredDeterminingPatch (q : ℕ) {s : ℕ} (hm : m ≤ s)
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (Φ : PatchKernel (Fintype.card (Σ j, E j))) :
    PolynomialPatch X s (Fintype.card (Σ j, E j)) :=
  PolynomialPatch.ofCoordinates (sortedLayerCoordinateWeight E)
    (sortedLayerCoordinateWeight_pos E)
    (fun i => (sortedLayerCoordinateWeight_le E i).trans hm)
    (sortedLayerCoordinateWeight_mono E)
    (L.dilatedCenteredDeterminingPolynomial bW c hmem q)
    (L.dilatedCenteredDeterminingPolynomial_support bW c hmem q hdegree) Φ

@[simp] theorem dilatedCenteredDeterminingPatch_weight (q : ℕ) {s : ℕ} (hm : m ≤ s)
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (Φ : PatchKernel (Fintype.card (Σ j, E j))) :
    (L.dilatedCenteredDeterminingPatch bW c hmem q hm hdegree Φ).weight =
      sortedLayerCoordinateWeight E := rfl

@[simp] theorem dilatedCenteredDeterminingPatch_kernel (q : ℕ) {s : ℕ} (hm : m ≤ s)
    (hdegree : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly)
    (Φ : PatchKernel (Fintype.card (Σ j, E j))) :
    (L.dilatedCenteredDeterminingPatch bW c hmem q hm hdegree Φ).kernel = Φ := rfl

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PreparedDeterminingMatrixColumns
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial
open scoped BigOperators

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)
variable {E : Fin m → Type} [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space))]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (L j).space)))

theorem determiningMatrix_column_mem (j : Fin m) (a : L.DeterminingIndex E) :
    (standardEuclideanPoint (L j).Coord (fun i => L.determiningMatrix bW ⟨j,i⟩ a)).val ∈
      euclideanSubspace (L j).space := by
  classical
  rcases a with ⟨u,a⟩
  by_cases h : u = j
  · subst u
    change (fun i => (L.determiningMatrix bW ⟨j,i⟩ ⟨j,a⟩ : ℝ)) ∈ (L j).space
    have heq : (fun i => (L.determiningMatrix bW ⟨j,i⟩ ⟨j,a⟩ : ℝ)) =
        ((L j).integralCoordinateBasis (bW j) a).val := by
      funext i
      rw [L.determiningMatrix_same bW, ← (L j).integralCoordinateMatrix_cast (bW j)]
    rw [heq]
    exact ((L j).integralCoordinateBasis (bW j) a).property
  · have heq : (fun i => L.determiningMatrix bW ⟨j,i⟩ ⟨u,a⟩) = 0 := by
      funext i
      simp [determiningMatrix, h]
    rw [heq]
    have hz : (standardEuclideanPoint (L j).Coord 0).val = 0 := by
      ext i
      simp [standardEuclideanPoint_apply]
    rw [hz]
    exact (euclideanSubspace (L j).space).zero_mem

theorem sortedDeterminingMatrix_column_mem {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (j : Fin m)
    (a : Fin (Fintype.card (Σ j, E j))) :
    (standardEuclideanPoint (L j).Coord
      (fun i => L.sortedDeterminingMatrix bW e (e.symm ⟨j,i⟩) a)).val ∈
      euclideanSubspace (L j).space := by
  simpa only [sortedDeterminingMatrix, Equiv.apply_symm_apply] using
    L.determiningMatrix_column_mem bW j (sortedLayerCoordinateEquiv E a)

theorem dilatedSortedDeterminingMatrix_column_mem (q : ℕ) {n : ℕ}
    (e : Fin n ≃ L.PreparedCoordinate) (j : Fin m)
    (a : Fin (Fintype.card (Σ j, E j))) :
    (standardEuclideanPoint (L j).Coord
      (fun i => L.dilatedSortedDeterminingMatrix bW q e (e.symm ⟨j,i⟩) a)).val ∈
      euclideanSubspace (L j).space := by
  have h := (euclideanSubspace (L j).space).smul_mem (q : ℝ)
    (L.sortedDeterminingMatrix_column_mem bW e j a)
  have heq : (standardEuclideanPoint (L j).Coord
      (fun i => L.dilatedSortedDeterminingMatrix bW q e (e.symm ⟨j,i⟩) a)).val =
      (q : ℝ) • (standardEuclideanPoint (L j).Coord
        (fun i => L.sortedDeterminingMatrix bW e (e.symm ⟨j,i⟩) a)).val := by
    ext i
    simp only [standardEuclideanPoint_apply, dilatedSortedDeterminingMatrix,
      dilatedIntegerMatrix, Int.cast_mul, Int.cast_natCast, PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  exact h

end Erdos3.RankPreparationFamily

end

end OAI
end

