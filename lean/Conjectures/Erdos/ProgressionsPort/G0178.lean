import Conjectures.Erdos.ProgressionsPort.G0166
import Conjectures.Erdos.ProgressionsPort.G0173
import Conjectures.Erdos.ProgressionsPort.G0174

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalRetainedResidual
noncomputable section
namespace OAI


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

namespace AllocatedExternalLocalCandidate

variable {A} {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    {w : V → ℕ} (reference : D.Niltest w)

noncomputable def sliceTest : D.Niltest (fun _ : C.Variables => 1) :=
  (reference.withOrbit candidate.orbit).scalarAffinePullback
    (C.step : ℚ) (fun i => (C.slice.start i : ℚ))

@[simp] theorem sliceTest_normBound :
    (candidate.sliceTest reference).normBound = reference.normBound := rfl

@[simp] theorem sliceTest_lipBound :
    (candidate.sliceTest reference).lipBound = reference.lipBound := rfl

@[simp] theorem sliceTest_observable :
    (candidate.sliceTest reference).observable = reference.observable := rfl

@[simp] theorem sliceTest_complexity (p : ℝ) :
    (candidate.sliceTest reference).ComplexityLE p ↔ reference.ComplexityLE p := Iff.rfl

theorem sliceTest_eval (j : C.Variables → ℤ) :
    (candidate.sliceTest reference).eval j =
      reference.observable (candidate.value
        (commonStridePoint (fun i => (C.slice.start i : ℤ)) C.step j)) := by
  have h := (reference.withOrbit candidate.orbit).scalarAffinePullback_eval_integer
    (C.step : ℤ) (fun i => (C.slice.start i : ℤ)) j
  have hpoint : (fun i => (C.step : ℤ) * j i + (C.slice.start i : ℤ)) =
      commonStridePoint (fun i => (C.slice.start i : ℤ)) C.step j := by
    funext i
    exact add_comm _ _
  rw [hpoint] at h
  simpa only [sliceTest, Int.cast_natCast, RationalFilteredNilmanifold.Niltest.withOrbit_eval,
    value] using h

theorem sliceTest_eval_on_slice (u : C.Variables → ℤ) (hu : u ∈ C.slice.integerPoints) :
    (candidate.sliceTest reference).eval
      (commonStrideIndex (fun i => (C.slice.start i : ℤ)) C.step u) =
      reference.observable (candidate.value u) := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
  rw [C.slice_index, candidate.sliceTest_eval, ← C.slice.integerPoint_eq]

theorem sliceTest_correlation (signal : (X → ℤ) → ℂ) :
    (𝔼 u ∈ C.slice.integerPoints, signal (C.physical u) *
      star ((candidate.sliceTest reference).eval
        (commonStrideIndex (fun i => (C.slice.start i : ℤ)) C.step u))) =
    𝔼 u ∈ C.slice.integerPoints, signal (C.physical u) *
      star (reference.observable (candidate.value u)) := by
  apply Finset.expect_congr rfl
  intro u hu
  rw [candidate.sliceTest_eval_on_slice reference u hu]

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial


namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalLocalCandidate

variable {A} {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    {w : V → ℕ} (reference : D.Niltest w)

local instance candidateVariableDecidableEq : DecidableEq C.Variables := Subtype.instDecidableEq

noncomputable def normalizedSlicePacket {p : ℝ} (hreference : reference.ComplexityLE p) :
    LocalMajorSliceTest D (fun i : C.Variables => A.sides i.val) cost p where
  stride := C.step
  stride_pos := C.step_pos
  slice := C.slice
  dense := by
    have he : candidateVariableDecidableEq (C := C) = Classical.decEq C.Variables :=
      Subsingleton.elim _ _
    rw [he]
    exact C.dense
  test := (candidate.sliceTest reference).conjugate.expNormalize p
  norm := by
    exact_mod_cast ((candidate.sliceTest reference).conjugate.expNormalize_norm hreference)
  complexity := (candidate.sliceTest reference).conjugate.expNormalize_complexity hreference

theorem normalizedSlicePacket_weight {p : ℝ} (hreference : reference.ComplexityLE p)
    (u : C.Variables → ℤ) (hu : u ∈ C.slice.integerPoints) :
    (candidate.normalizedSlicePacket reference hreference).weight u =
      (Real.exp (-p) : ℂ) * reference.observable (candidate.value u) := by
  have he : candidateVariableDecidableEq (C := C) = Classical.decEq C.Variables :=
    Subsingleton.elim _ _
  have hu' : u ∈ @ResidueBoxSlice.integerPoints C.Variables _ _ _ (Classical.decEq _) C.slice := by
    rw [← he]
    exact hu
  change star (((candidate.sliceTest reference).conjugate.expNormalize p).eval
    (commonStrideIndex (fun i => (C.slice.start i : ℤ)) C.step u)) = _
  rw [RationalFilteredNilmanifold.Niltest.expNormalize_eval,
    RationalFilteredNilmanifold.Niltest.eval_conjugate,
    candidate.sliceTest_eval_on_slice reference u hu', star_mul, star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

end AllocatedExternalLocalCandidate

namespace AllocatedExternalLocalChart
variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

noncomputable def fixedNatural (i : LayerSamplerVariables G I n B) : ℕ :=
  if hi : C.keep i then 0 else (C.fixed ⟨i, hi⟩).toNat

theorem fixedNatural_lt (i : LayerSamplerVariables G I n B) (hi : ¬C.keep i) :
    C.fixedNatural i < A.sides i := by
  simp only [fixedNatural, dite_eq_right hi]
  have h := C.fixed_in_box ⟨i, hi⟩
  have he : ((C.fixed ⟨i, hi⟩).toNat : ℤ) = C.fixed ⟨i, hi⟩ :=
    Int.toNat_of_nonneg h.1
  exact_mod_cast (show ((C.fixed ⟨i, hi⟩).toNat : ℤ) < (A.sides i : ℤ) by
    rw [he]
    exact h.2)

theorem frozenLongExtension_fixedNatural (u : C.Variables → ℤ) :
    frozenLongExtension C.keep C.fixedNatural u = C.parameter u := by
  funext i
  by_cases hi : C.keep i
  · simp only [frozenLongExtension, AllocatedExternalLocalChart.parameter,
      finiteSplitPoint, dite_eq_left hi]
  · simp only [frozenLongExtension, AllocatedExternalLocalChart.parameter,
      finiteSplitPoint, fixedNatural, dite_eq_right hi]
    exact Int.toNat_of_nonneg (C.fixed_in_box ⟨i, hi⟩).1

end AllocatedExternalLocalChart

namespace AllocatedExternalLocalCandidate

variable {A} {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    {w : V → ℕ} (reference : D.Niltest w)

attribute [local instance] candidateVariableDecidableEq

noncomputable def admissibleFullPacket {p : ℝ} (hreference : reference.ComplexityLE p)
    (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost) :
    LocalMajorSliceTest D A.sides cost p where
  stride := C.step
  stride_pos := C.step_pos
  slice := C.slice.freezeShort C.keep C.fixedNatural C.fixedNatural_lt
  dense := by
    have h := (candidate.normalizedSlicePacket reference hreference).slice.freezeShort_dense
      C.keep C.fixedNatural C.fixedNatural_lt C.step_pos
      (candidate.normalizedSlicePacket reference hreference).dense
      (Real.one_le_exp hcost) (fun i hi => hshort ⟨i, hi⟩)
    simpa only [Real.log_exp, max_self, normalizedSlicePacket] using h
  test := (candidate.normalizedSlicePacket reference hreference).test.liftLong C.keep
  norm := (candidate.normalizedSlicePacket reference hreference).norm
  complexity := (candidate.normalizedSlicePacket reference hreference).complexity

theorem admissibleFullPacket_expect {p : ℝ} (hreference : reference.ComplexityLE p)
    (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (signal : (LayerSamplerVariables G I n B → ℤ) → ℂ) :
    (𝔼 site ∈ (candidate.admissibleFullPacket reference hreference hcost hshort).slice.subtypeSites,
      signal site.val * (candidate.admissibleFullPacket reference hreference hcost hshort).weight site.val) =
      (Real.exp (-p) : ℂ) * C.localLaw.complexMean
        (fun site => signal site.val * reference.observable (candidate.siteValue site)) := by
  let short := candidate.normalizedSlicePacket reference hreference
  let full := short.freezeShort C.keep C.fixedNatural C.fixedNatural_lt
    (Real.one_le_exp hcost) (fun i hi => hshort ⟨i, hi⟩)
  have hmean := short.expect_freezeShort C.keep C.fixedNatural C.fixedNatural_lt
    (Real.one_le_exp hcost) (fun i hi => hshort ⟨i, hi⟩) signal
  have hleft :
      (𝔼 site ∈ (candidate.admissibleFullPacket reference hreference hcost hshort).slice.subtypeSites,
        signal site.val * (candidate.admissibleFullPacket reference hreference hcost hshort).weight site.val) =
      𝔼 u ∈ C.slice.integerPoints,
        signal (C.parameter u) * short.weight u := by
    rw [(candidate.admissibleFullPacket reference hreference hcost hshort).slice.expect_subtypeSites
      (fun x => signal x * (candidate.admissibleFullPacket reference hreference hcost hshort).weight x)]
    simpa only [admissibleFullPacket, full, short, Real.log_exp, max_self,
      C.frozenLongExtension_fixedNatural, normalizedSlicePacket,
      LocalMajorSliceTest.freezeShort, LocalMajorSliceTest.weight] using hmean
  rw [hleft]
  change _ = (Real.exp (-p) : ℂ) * C.localLaw.complexMean
    (fun site => signal site.val * reference.observable (candidate.value (C.retainedParameter site.val)))
  rw [C.localLaw_complexMean_parameter
    (fun x => signal x * reference.observable (candidate.value (C.retainedParameter x)))]
  rw [Finset.mul_expect]
  have he : candidateVariableDecidableEq (C := C) = Classical.decEq C.Variables :=
    Subsingleton.elim _ _
  have hpoints := congrArg
    (fun dec : DecidableEq C.Variables =>
      @ResidueBoxSlice.integerPoints C.Variables _ _ _ dec C.slice) he
  rw [hpoints]
  apply Finset.expect_congr rfl
  intro u hu
  have hu' : u ∈ C.slice.integerPoints := by
    rw [hpoints]
    exact hu
  rw [candidate.normalizedSlicePacket_weight reference hreference u hu']
  change signal (C.parameter u) * ((Real.exp (-p) : ℂ) * reference.observable (candidate.value u)) =
    (Real.exp (-p) : ℂ) * (signal (C.parameter u) *
      reference.observable (candidate.value (C.retainedParameter (C.parameter u))))
  rw [C.retainedParameter_parameter]
  ring

theorem admissibleFullPacket_site_expect {p : ℝ} (hreference : reference.ComplexityLE p)
    (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (err : A.Site → ℂ) :
    (𝔼 site ∈ (candidate.admissibleFullPacket reference hreference hcost hshort).slice.subtypeSites,
      err site * (candidate.admissibleFullPacket reference hreference hcost hshort).weight site.val) =
      (Real.exp (-p) : ℂ) * C.localLaw.complexMean
        (fun site => err site * reference.observable (candidate.siteValue site)) := by
  let signal : (LayerSamplerVariables G I n B → ℤ) → ℂ :=
    Function.extend Subtype.val err (fun _ => 0)
  have heval (site : A.Site) : signal site.val = err site :=
    Subtype.val_injective.extend_apply _ _ site
  have h := candidate.admissibleFullPacket_expect reference hreference hcost hshort signal
  simpa only [heval] using h

theorem localLaw_residual_le_of_uniform {p ε : ℝ} (hreference : reference.ComplexityLE p)
    (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (err : A.Site → ℂ)
    (hUniform : ∀ packet : LocalMajorSliceTest D A.sides cost p,
      ‖𝔼 site ∈ packet.slice.subtypeSites, err site * packet.weight site.val‖ ≤ ε) :
    ‖C.localLaw.complexMean
      (fun site => err site * reference.observable (candidate.siteValue site))‖ ≤
        Real.exp p * ε := by
  have h := hUniform (candidate.admissibleFullPacket reference hreference hcost hshort)
  rw [candidate.admissibleFullPacket_site_expect reference hreference hcost hshort err,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-p))] at h
  calc
    _ = Real.exp p * (Real.exp (-p) * ‖C.localLaw.complexMean
        (fun site => err site * reference.observable (candidate.siteValue site))‖) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp p * ε := mul_le_mul_of_nonneg_left h (Real.exp_nonneg p)

theorem localLaw_residual_le_exp_of_uniform {p Eres : ℝ}
    (hreference : reference.ComplexityLE p) (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (err : A.Site → ℂ)
    (hUniform : ∀ packet : LocalMajorSliceTest D A.sides cost p,
      ‖𝔼 site ∈ packet.slice.subtypeSites, err site * packet.weight site.val‖ ≤
        Real.exp (-Eres)) :
    ‖C.localLaw.complexMean
      (fun site => err site * reference.observable (candidate.siteValue site))‖ ≤
        Real.exp (p - Eres) := by
  simpa only [← Real.exp_add, sub_eq_add_neg] using
    candidate.localLaw_residual_le_of_uniform reference hreference hcost hshort err hUniform

theorem localLaw_residual_le_exp_of_uniform_budget
    {p Eres sliceBudget testBudget : ℝ}
    (hreference : reference.ComplexityLE p) (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : p ≤ testBudget)
    (err : A.Site → ℂ)
    (hUniform : ∀ packet : LocalMajorSliceTest D A.sides sliceBudget testBudget,
      ‖𝔼 site ∈ packet.slice.subtypeSites, err site * packet.weight site.val‖ ≤
        Real.exp (-Eres)) :
    ‖C.localLaw.complexMean
      (fun site => err site * reference.observable (candidate.siteValue site))‖ ≤
        Real.exp (p - Eres) := by
  apply candidate.localLaw_residual_le_exp_of_uniform reference hreference hcost hshort err
  intro packet
  exact hUniform (packet.mono hSliceBudget hTestBudget)

end AllocatedExternalLocalCandidate
end
end Erdos3.VectorPolynomial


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

noncomputable def fullFixed (i : LayerSamplerVariables G I n B) : ℕ :=
  if hi : C.keep i then 0 else (C.fixed ⟨i, hi⟩).toNat

theorem fullFixed_lt (i : LayerSamplerVariables G I n B) (hi : ¬C.keep i) :
    C.fullFixed i < A.sides i := by
  rw [fullFixed, dite_eq_right hi]
  exact Int.toNat_lt (C.fixed_in_box ⟨i, hi⟩).1 |>.mpr (C.fixed_in_box ⟨i, hi⟩).2

theorem frozenLongExtension_eq (u : C.Variables → ℤ) :
    frozenLongExtension C.keep C.fullFixed u = C.parameter u := by
  funext i
  by_cases hi : C.keep i
  · simp only [frozenLongExtension, AllocatedExternalLocalChart.parameter,
      finiteSplitPoint, dite_eq_left hi]
  · simp only [frozenLongExtension, AllocatedExternalLocalChart.parameter,
      finiteSplitPoint, fullFixed, dite_eq_right hi,
      Int.toNat_of_nonneg (C.fixed_in_box ⟨i, hi⟩).1]

end AllocatedExternalLocalChart

namespace AllocatedExternalLocalCandidate
variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    {w : V → ℕ} (reference : D.Niltest w)
    {budget : ℝ} (hnorm : (reference.normBound : ℝ) ≤ 1)
    (hcomplex : reference.ComplexityLE budget)

noncomputable local instance : DecidableEq C.Variables :=
  @Subtype.instDecidableEq (LayerSamplerVariables G I n B) C.keep inferInstance

noncomputable def retainedSliceTest : LocalMajorSliceTest D
    (fun i : C.Variables => A.sides i.val) cost budget where
  stride := C.step
  stride_pos := C.step_pos
  slice := C.slice
  dense := by
    convert C.dense using 1
    exact congrArg (fun d : DecidableEq C.Variables =>
      @ResidueBoxSlice.integerPoints C.Variables
        (fun i => A.sides i.val) C.step inferInstance d C.slice) (Subsingleton.elim _ _)
  test := candidate.sliceTest reference
  norm := hnorm
  complexity := hcomplex

noncomputable def fullSliceTest (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost) :
    LocalMajorSliceTest D A.sides cost budget := by
  let T := LocalMajorSliceTest.freezeShort (D := D) (cost := cost) (budget := budget)
    C.keep (candidate.retainedSliceTest reference hnorm hcomplex)
    C.fullFixed C.fullFixed_lt (Real.one_le_exp hcost)
    (fun i hi => hshort ⟨i, hi⟩)
  exact { T with dense := by simpa only [Real.log_exp, max_self] using T.dense }

theorem fullSliceTest_correlation (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (signal : (X → ℤ) → ℂ) :
    (𝔼 x ∈ (candidate.fullSliceTest reference hnorm hcomplex hcost hshort).slice.integerPoints,
      signal (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)) *
        (candidate.fullSliceTest reference hnorm hcomplex hcost hshort).weight x) =
    𝔼 u ∈ C.slice.integerPoints, signal (C.physical u) *
      star (reference.observable (candidate.value u)) := by
  change (𝔼 x ∈ ((candidate.retainedSliceTest reference hnorm hcomplex).freezeShort
    C.keep C.fullFixed C.fullFixed_lt (Real.one_le_exp hcost)
    (fun i hi => hshort ⟨i, hi⟩)).slice.integerPoints,
    signal (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)) *
      ((candidate.retainedSliceTest reference hnorm hcomplex).freezeShort
        C.keep C.fullFixed C.fullFixed_lt (Real.one_le_exp hcost)
        (fun i hi => hshort ⟨i, hi⟩)).weight x) = _
  rw [LocalMajorSliceTest.expect_freezeShort]
  simp only [C.frozenLongExtension_eq]
  dsimp only [retainedSliceTest, LocalMajorSliceTest.weight]
  have hpoints : C.slice.integerPoints =
      @ResidueBoxSlice.integerPoints C.Variables
        (fun coordinate => A.sides coordinate.val) C.step inferInstance
        (fun left right => Classical.propDecidable (left = right)) C.slice :=
    congrArg (fun decidableEq : DecidableEq C.Variables =>
      @ResidueBoxSlice.integerPoints C.Variables
        (fun coordinate => A.sides coordinate.val) C.step inferInstance decidableEq C.slice)
      (Subsingleton.elim _ _)
  rw [hpoints]
  exact candidate.sliceTest_correlation reference signal

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial


namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

noncomputable section

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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

local instance chartNativeVariableDecidableEq : DecidableEq C.Variables := Subtype.instDecidableEq

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}

def nativeSlicePacket (V : D.Niltest (fun _ : C.Variables => 1))
    {p : ℝ} (hV : (V.normBound : ℝ) ≤ 1) (hcomplex : V.ComplexityLE p) :
    LocalMajorSliceTest D (fun i : C.Variables => A.sides i.val) cost p where
  stride := C.step
  stride_pos := C.step_pos
  slice := C.slice
  dense := by
    have he : chartNativeVariableDecidableEq (C := C) = Classical.decEq C.Variables :=
      Subsingleton.elim _ _
    rw [he]
    exact C.dense
  test := V
  norm := hV
  complexity := hcomplex

theorem localLaw_residual_le_of_universal_niltest
    (V : D.Niltest (fun _ : C.Variables => 1))
    {p ε sliceBudget testBudget : ℝ}
    (hV : (V.normBound : ℝ) ≤ 1) (hcomplex : V.ComplexityLE p)
    (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : p ≤ testBudget)
    (err : A.Site → ℂ)
    (hUniform : ∀ packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget,
      ‖𝔼 site ∈ packet.slice.subtypeSites, err site * packet.weight site.val‖ ≤ ε) :
    ‖C.localLaw.complexMean (fun site => err site * star (V.eval
      (commonStrideIndex (fun i => (C.slice.start i : ℤ)) C.step
        (C.retainedParameter site.val))))‖ ≤ ε := by
  let packet := C.nativeSlicePacket V hV hcomplex
  let full := packet.freezeShort C.keep C.fixedNatural C.fixedNatural_lt
    (Real.one_le_exp hcost) (fun i hi => hshort ⟨i, hi⟩)
  have hcostFull : max cost (Real.log (Real.exp cost)) ≤ sliceBudget := by
    simpa only [Real.log_exp, max_self] using hSliceBudget
  have h := hUniform (UniversalLocalMajorSliceTest.ofLocalMajorSliceTest
    (full.mono hcostFull hTestBudget))
  change ‖𝔼 site ∈ full.slice.subtypeSites, err site * full.weight site.val‖ ≤ ε at h
  let signal : (LayerSamplerVariables G I n B → ℤ) → ℂ :=
    Function.extend Subtype.val err (fun _ => 0)
  have heval (site : A.Site) : signal site.val = err site :=
    Subtype.val_injective.extend_apply _ _ site
  have hmean := packet.expect_freezeShort C.keep C.fixedNatural C.fixedNatural_lt
    (Real.one_le_exp hcost) (fun i hi => hshort ⟨i, hi⟩) signal
  have hleft : (𝔼 site ∈ full.slice.subtypeSites, err site * full.weight site.val) =
      𝔼 u ∈ C.slice.integerPoints, signal (C.parameter u) * packet.weight u := by
    rw [← show (𝔼 site ∈ full.slice.subtypeSites, signal site.val * full.weight site.val) =
      (𝔼 site ∈ full.slice.subtypeSites, err site * full.weight site.val) by simp only [heval]]
    rw [full.slice.expect_subtypeSites (fun x => signal x * full.weight x)]
    simpa only [full, packet, nativeSlicePacket, C.frozenLongExtension_fixedNatural] using hmean
  rw [hleft] at h
  have hlaw := C.localLaw_complexMean_parameter (fun x => signal x * star (V.eval
    (commonStrideIndex (fun i => (C.slice.start i : ℤ)) C.step (C.retainedParameter x))))
  simp only [C.retainedParameter_parameter] at hlaw
  change ‖𝔼 u ∈ C.slice.integerPoints, signal (C.parameter u) * star (V.eval
    (commonStrideIndex (fun i => (C.slice.start i : ℤ)) C.step u))‖ ≤ ε at h
  have he : chartNativeVariableDecidableEq (C := C) = Classical.decEq C.Variables :=
    Subsingleton.elim _ _
  have hpoints := congrArg
    (fun dec : DecidableEq C.Variables =>
      @ResidueBoxSlice.integerPoints C.Variables _ _ _ dec C.slice) he
  rw [hpoints] at h
  rw [← hlaw] at h
  simpa only [heval] using h

end AllocatedExternalLocalChart
end
end Erdos3.VectorPolynomial


namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

noncomputable section

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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

namespace AllocatedExternalLocalCandidate

variable {A} {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L : Type} {M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    {w : V → ℕ} (reference : D.Niltest w)

theorem localLaw_residual_le_exp_of_universal_native_budget
    {p Eres sliceBudget testBudget : ℝ}
    (hreference : reference.ComplexityLE p) (hcost : 0 ≤ cost)
    (hshort : ∀ i : {i // ¬C.keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : p ≤ testBudget)
    (err : A.Site → ℂ)
    (hUniform : ∀ packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget,
      ‖𝔼 site ∈ packet.slice.subtypeSites, err site * packet.weight site.val‖ ≤
        Real.exp (-Eres)) :
    ‖C.localLaw.complexMean
      (fun site => err site * reference.observable (candidate.siteValue site))‖ ≤
        Real.exp (p - Eres) := by
  apply candidate.localLaw_residual_le_exp_of_uniform_budget reference hreference hcost hshort
    hSliceBudget hTestBudget err
  intro packet
  exact hUniform (UniversalLocalMajorSliceTest.ofLocalMajorSliceTest packet)

end AllocatedExternalLocalCandidate
end
end Erdos3.VectorPolynomial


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

namespace AllocatedExternalCandidateProblem

variable {A} {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}

namespace Conclusion

variable (out : P.Conclusion outputCost outputMass outputScore)
    {sliceBudget testBudget : ℝ}
    (hbudget : 0 ≤ sliceBudget) (hcost : outputCost ≤ sliceBudget)
    (htest : 2 ≤ testBudget)
    (hshort : ∀ z : out.retained, ∀ i : {i // ¬(P.chart ⟨z.val, out.subset z.property⟩).keep i},
      (A.sides i.val : ℝ) ≤ Real.exp sliceBudget)

noncomputable def retainedResidualPacket (z : out.retained) :
    LocalMajorSliceTest (RationalTorus.trivialNilmanifold 0) A.sides sliceBudget testBudget where
  stride := out.step z
  stride_pos := out.step_pos z
  slice := (out.slice z).freezeShort (P.chart ⟨z.val, out.subset z.property⟩).keep
    (P.chart ⟨z.val, out.subset z.property⟩).fixedNatural
    (P.chart ⟨z.val, out.subset z.property⟩).fixedNatural_lt
  dense := by
    let C := P.chart ⟨z.val, out.subset z.property⟩
    have he : Classical.decEq C.Variables = Subtype.instDecidableEq :=
      Subsingleton.elim _ _
    have hd : @IsDenseCommonStrideBox C.Variables _ Subtype.instDecidableEq
        (fun i => A.sides i.val) outputCost
        (@ResidueBoxSlice.integerPoints C.Variables _ _ _ Subtype.instDecidableEq (out.slice z)) := by
      rw [← he]
      exact out.dense z
    have h : IsDenseCommonStrideBox A.sides (max outputCost (Real.log (Real.exp sliceBudget)))
        ((out.slice z).freezeShort C.keep C.fixedNatural C.fixedNatural_lt).integerPoints := by
      exact (out.slice z).freezeShort_dense C.keep C.fixedNatural C.fixedNatural_lt
        (out.step_pos z) hd (Real.one_le_exp hbudget) (fun i hi => hshort z ⟨i, hi⟩)
    simpa only [Real.log_exp, max_eq_right hcost] using h
  test := RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold 0) _ 1
  norm := by change ‖(1 : ℂ)‖ ≤ 1; exact le_of_eq norm_one
  complexity := RationalTorus.trivialNilmanifold_const_one_complexity 0 _ htest

@[simp] theorem retainedResidualPacket_weight (z : out.retained)
    (x : LayerSamplerVariables G I n B → ℤ) :
    (out.retainedResidualPacket hbudget hcost htest hshort z).weight x = 1 := by
  simp [LocalMajorSliceTest.weight, retainedResidualPacket]

theorem retainedResidualPacket_expect (z : out.retained) (err : A.Site → ℂ) :
    (𝔼 site ∈ (out.retainedResidualPacket hbudget hcost htest hshort z).slice.subtypeSites,
      err site) = (out.siteLaw z).complexMean err := by
  let C := P.chart ⟨z.val, out.subset z.property⟩
  have he : (Subtype.instDecidableEq : DecidableEq C.Variables) = Classical.decEq _ :=
    Subsingleton.elim _ _
  let signal : (LayerSamplerVariables G I n B → ℤ) → ℂ :=
    Function.extend Subtype.val err (fun _ => 0)
  have heval (site : A.Site) : signal site.val = err site :=
    Subtype.val_injective.extend_apply _ _ site
  have hleft :
      (𝔼 site ∈ (out.retainedResidualPacket hbudget hcost htest hshort z).slice.subtypeSites,
        signal site.val) =
      𝔼 u ∈ (out.slice z).integerPoints, signal (C.parameter u) := by
    rw [ResidueBoxSlice.expect_subtypeSites]
    change (𝔼 x ∈ ((out.slice z).freezeShort C.keep C.fixedNatural C.fixedNatural_lt).integerPoints,
      signal x) = _
    rw [ResidueBoxSlice.expect_freezeShort]
    simp only [C.frozenLongExtension_fixedNatural]
    congr 1
    exact congrArg (fun dec : DecidableEq C.Variables =>
      @ResidueBoxSlice.integerPoints C.Variables _ _ _ dec (out.slice z)) he
  have hright := C.retainedLaw_complexMean_parameter (out.slice z).integerPoints
    (out.dense z).nonempty (out.slice z).integerPoints_subset_integerBox signal
  have hright' : (out.siteLaw z).complexMean (fun site => signal site.val) =
      𝔼 u ∈ (out.slice z).integerPoints, signal (C.parameter u) := by
    change (C.retainedLaw (out.slice z).integerPoints (out.dense z).nonempty
      (out.slice z).integerPoints_subset_integerBox).complexMean _ = _
    exact hright
  simpa only [heval] using hleft.trans hright'.symm

noncomputable def residualPacket (z : A.Path) :
    LocalMajorSliceTest (RationalTorus.trivialNilmanifold 0) A.sides sliceBudget testBudget :=
  if hz : z ∈ out.retained then out.retainedResidualPacket hbudget hcost htest hshort ⟨z, hz⟩
  else LocalMajorSliceTest.full A.sides A.sides_pos sliceBudget testBudget hbudget
    (RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold 0) _ 1)
    (by simp [RationalFilteredNilmanifold.Niltest.const])
    (RationalTorus.trivialNilmanifold_const_one_complexity 0 _ htest)

@[simp] theorem residualPacket_weight (z : A.Path)
    (x : LayerSamplerVariables G I n B → ℤ) :
    (out.residualPacket hbudget hcost htest hshort z).weight x = 1 := by
  unfold residualPacket
  split_ifs
  · exact out.retainedResidualPacket_weight hbudget hcost htest hshort _ x
  · simp [LocalMajorSliceTest.weight, LocalMajorSliceTest.full]

@[simp] theorem residualPacket_retained (z : out.retained) :
    out.residualPacket hbudget hcost htest hshort z.val =
      out.retainedResidualPacket hbudget hcost htest hshort z := by
  simp only [residualPacket, dite_eq_left z.property]

theorem retained_residual_mean_le_sampledSliceSeminorm
    {Ω : Type*} (physical : A.Path → A.Site → Ω) (err : Ω → ℂ) :
    A.law.mean (fun z => if hz : z ∈ out.retained then
      ‖(out.siteLaw ⟨z, hz⟩).complexMean (fun t => err (physical z t))‖ else 0) ≤
    sampledSliceSeminorm A.law physical
      (fun z (_ : Unit) => (out.residualPacket hbudget hcost htest hshort z).slice.subtypeSites)
      (fun z (_ : Unit) t => (out.residualPacket hbudget hcost htest hshort z).weight t.val) err := by
  classical
  let : Nonempty A.Site := ⟨⟨fun _ => 0,
    (mem_integerBox A.sides _).mpr (fun i => ⟨le_rfl, by exact_mod_cast A.sides_pos i⟩)⟩⟩
  let packet := out.residualPacket hbudget hcost htest hshort
  have hnonempty (z : A.Path) : (packet z).slice.subtypeSites.Nonempty :=
    (packet z).slice.subtypeSites_nonempty_of_integerPoints (packet z).dense.nonempty
  have hsize (z : A.Path) : (Fintype.card A.Site : ℝ) / (packet z).slice.subtypeSites.card ≤
      Fintype.card A.Site := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hnonempty z).card_pos)).mpr
    have hcard : (1 : ℝ) ≤ (packet z).slice.subtypeSites.card := by
      exact_mod_cast (hnonempty z).card_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A.Site)]
  rw [sampledSliceSeminorm_apply A.law physical _ _ (fun z _ => hnonempty z)
    (fun z _ => hsize z) (fun z _ t => (packet z).weight_norm t.val)]
  simp only [packet, residualPacket_weight, mul_one, ciSup_unique]
  apply A.law.mean_mono
  intro z
  split_ifs with hz
  · rw [out.residualPacket_retained hbudget hcost htest hshort ⟨z, hz⟩,
      out.retainedResidualPacket_expect hbudget hcost htest hshort]
  · exact norm_nonneg _

end Conclusion
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedExternalCandidateAllSiteLaw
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

omit [Fintype X] in

theorem allocatedExternalCandidateWidths_eq (N : X → ℕ) (τ ξ : ℝ) :
    allocatedExternalCandidateWidths B U b S N τ ξ =
      narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N := by
  rw [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq]

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)

namespace AllocatedExternalCandidateSampler

variable {B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

theorem law_eq_selectedJointFiniteLaw
    (hbases : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hW : ∀ z, 0 < allocatedExternalCandidateWidths B U b S N τ ξ z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (allocatedExternalCandidateWidths B U b S N τ ξ) z)
    (hcenter : 0 < selectedJointDensityMass (trimmedIntegerBox N (spatialTrimMargin τ N))
      stride cells (allocatedExternalCandidateWidths B U b S N τ ξ)
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)) :
    A.law = selectedJointFiniteLaw (trimmedIntegerBox N (spatialTrimMargin τ N)) hbases
      stride cells (allocatedExternalCandidateWidths B U b S N τ ξ) hW hmass
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center)
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm center) hcenter := rfl

end AllocatedExternalCandidateSampler

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSamplerFamily

variable (A : AllocatedExternalCandidateSamplerFamily B U b S hb o hR hσ N poly hm τ ξ stride cells)

private theorem law_heq_of_parameters
    (V : (Option (LayerSamplerVariables G I n B) × X → ℝ)) (bases : Finset (X → ℤ))
    (hV : (allocatedExternalCandidateWidths B U b S N τ ξ) = V) (hBases : (A 0).bases = bases)
    (hbases : bases.Nonempty) (hwidth : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (hcenter : ∀ center : (CoefficientTorus (K := LayerSamplerVariables G I n B) U), 0 < selectedJointDensityMass bases stride cells V ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center)) :
    HEq A.law (fun center => selectedJointFiniteLaw bases hbases stride cells V hwidth hmass
      ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center) ((allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) center) (hcenter center)) := by
  subst V
  subst bases
  rfl

private theorem good_of_parameters
    (Good : ∀ (V : (Option (LayerSamplerVariables G I n B) × X → ℝ)) (bases : Finset (X → ℤ)),
      ((CoefficientTorus (K := LayerSamplerVariables G I n B) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 V 1)) → Prop)
    (V : (Option (LayerSamplerVariables G I n B) × X → ℝ)) (bases : Finset (X → ℤ))
    (hV : (allocatedExternalCandidateWidths B U b S N τ ξ) = V) (hBases : (A 0).bases = bases)
    (hbases : bases.Nonempty) (hwidth : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (hcenter : ∀ center : (CoefficientTorus (K := LayerSamplerVariables G I n B) U), 0 < selectedJointDensityMass bases stride cells V ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center))
    (hGood : Good V bases (fun center => selectedJointFiniteLaw bases hbases stride cells V hwidth hmass
      ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center) ((allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) center) (hcenter center))) :
    Good (allocatedExternalCandidateWidths B U b S N τ ξ) (A 0).bases A.law := by
  subst V
  subst bases
  exact hGood

variable [sourceDecidableEq : DecidableEq X]

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in

theorem bases_eq_prepared : (A 0).bases = trimmedIntegerBox N (spatialTrimMargin τ N) := by
  change @trimmedIntegerBox X _ (Classical.decEq X) N (spatialTrimMargin τ N) = _
  rw [show Classical.decEq X = sourceDecidableEq from Subsingleton.elim _ _]

variable
    (hbases : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hwidth : ∀ z, 0 < (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) z)
    (hcenter : ∀ center : (CoefficientTorus (K := LayerSamplerVariables G I n B) U),
      0 < selectedJointDensityMass (trimmedIntegerBox N (spatialTrimMargin τ N))
        stride cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center))

theorem law_heq_prepared : HEq A.law (fun center => selectedJointFiniteLaw
  (trimmedIntegerBox N (spatialTrimMargin τ N)) hbases stride cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) hwidth hmass
  ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center) ((allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) center) (hcenter center)) :=
  A.law_heq_of_parameters _ _ (allocatedExternalCandidateWidths_eq B U b S N τ ξ)
    A.bases_eq_prepared hbases hwidth hmass hcenter

theorem good_of_prepared
    (Good : ∀ (V : (Option (LayerSamplerVariables G I n B) × X → ℝ)) (bases : Finset (X → ℤ)),
      ((CoefficientTorus (K := LayerSamplerVariables G I n B) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 V 1)) → Prop)
    (hGood : Good (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) (trimmedIntegerBox N (spatialTrimMargin τ N)) (fun center => selectedJointFiniteLaw
  (trimmedIntegerBox N (spatialTrimMargin τ N)) hbases stride cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) hwidth hmass
  ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center) ((allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) center) (hcenter center))) :
    Good (allocatedExternalCandidateWidths B U b S N τ ξ) (A 0).bases A.law :=
  A.good_of_parameters Good _ _ (allocatedExternalCandidateWidths_eq B U b S N τ ξ)
    A.bases_eq_prepared hbases hwidth hmass hcenter hGood

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem measurable_good_of_prepared
    (Good : ∀ (V : (Option (LayerSamplerVariables G I n B) × X → ℝ)) (bases : Finset (X → ℤ)),
      ((CoefficientTorus (K := LayerSamplerVariables G I n B) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 V 1)) → Prop)
    (hweight : ∀ z, Measurable (fun center => ((fun center => selectedJointFiniteLaw
  (trimmedIntegerBox N (spatialTrimMargin τ N)) hbases stride cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) hwidth hmass
  ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center) ((allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) center) (hcenter center)) center).weight z))
    (hGood : Good (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) (trimmedIntegerBox N (spatialTrimMargin τ N)) (fun center => selectedJointFiniteLaw
  (trimmedIntegerBox N (spatialTrimMargin τ N)) hbases stride cells (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) hwidth hmass
  ((allocatedCenteredJointDensity B U b hb o hR hσ S poly hm) center) ((allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hm) center) (hcenter center))) :
    (∀ z, Measurable (fun center => (A.law center).weight z)) ∧
      Good (allocatedExternalCandidateWidths B U b S N τ ξ) (A 0).bases A.law := by
  exact A.good_of_prepared hbases hwidth hmass hcenter
    (fun V bases law => (∀ z, Measurable (fun center => (law center).weight z)) ∧ Good V bases law)
    ⟨hweight, hGood⟩

end AllocatedExternalCandidateSamplerFamily
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

noncomputable def allocatedExternalConditionalExcessExponent (m : ℕ) : ℕ :=
  (exists_allocated_centered_narrow_prescribed_marginal_pointwise.{0,0,0,0,0,0} m).choose

theorem allocatedExternalConditionalExcessExponent_spec (m : ℕ) :
    2 ≤ allocatedExternalConditionalExcessExponent m ∧
      AllocatedCenteredNarrowPrescribedMarginalPointwiseStatement.{0,0,0,0,0,0}
        m (allocatedExternalConditionalExcessExponent m) :=
  (exists_allocated_centered_narrow_prescribed_marginal_pointwise.{0,0,0,0,0,0} m).choose_spec

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U basis R σ}
    {hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}

namespace AllocatedExternalCandidateSampler

variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    (A : AllocatedExternalCandidateSampler B U basis S hb o hR hσ N poly hm τ ξ stride cells center)

theorem site_nonempty : Nonempty A.Site :=
  (allocatedParameterBox_nonempty B U basis S).to_subtype

noncomputable def physicalBox (hξ1 : ξ ≤ 1)
    (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x) :
    A.Path → A.Site → integerBox N :=
  narrowPhysicalSiteMap (allocatedExternalCandidateRootBudget_nonneg B U basis S)
    A.trim_pos hξ1 N A.size_pos hmargin (fun t => t.val)
    (fun t => (allocatedParameterSite_sum_bound B U basis S t).trans_eq
      (allocatedExternalCandidateRootBudget_eq B U basis S).symm)

@[simp] theorem physicalBox_val (hξ1 : ξ ≤ 1)
    (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x) (z : A.Path) (t : A.Site) :
    (A.physicalBox hξ1 hmargin z t).val = A.physical z t := rfl

end AllocatedExternalCandidateSampler

namespace AllocatedExternalCandidateSamplerFamily

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]

theorem conditional_excess
    (A : AllocatedExternalCandidateSamplerFamily B U basis S hb o hR hσ N poly hm τ ξ stride cells)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hσ1 : ∀ j, σ j ≤ 1) (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P E : ℝ} (hP : 0 ≤ P) (hmSize : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hsP : ∀ x, (stride x : ℝ) ≤ Real.exp P)
    (hWP : allocatedExternalCandidateRootBudget B U basis S ≤ Real.exp P)
    (hτP : τ⁻¹ ≤ Real.exp P) (hτhalf : τ ≤ 1 / 2)
    (hτdim : (Fintype.card X : ℝ) * τ ≤ 1 / 2)
    (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp P)
    (hsize : ∀ x, Real.exp ((max P E + allocatedExternalConditionalExcessExponent m) ^
      allocatedExternalConditionalExcessExponent m) ≤ (N x : ℝ))
    {rank : ℝ}
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun x => (N x : ℝ)) rank (U j) (poly j))
    (hRank : Real.exp ((max P E + allocatedExternalConditionalExcessExponent m) ^
      allocatedExternalConditionalExcessExponent m) ≤ rank)
    (hCells : cells.Nonempty) :
    ∃ (hbox : (integerBox N).Nonempty)
      (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x),
      ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      letI : Nonempty (A center).Site := (A center).site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
        ((A center).law.siteLaw ((A center).physicalBox hξ1 hmargin))
        (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (V j)) ≤
          6 * positiveProjectionAccuracy E := by
  obtain ⟨hN, hbases, hbox, hmass, hmargin, hnormalizer, hsite⟩ :=
    (allocatedExternalConditionalExcessExponent_spec m).2 B U basis S hb o μ ν
      hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall hP hmSize hK hX hdim
      hRP hσP hcount hI hn hJ hAP hLP hCP hVP poly hp hm stride (A 0).stride_pos hsP
      (allocatedExternalCandidateRootBudget_nonneg B U basis S) hWP
      (A 0).trim_pos hτP hτhalf hτdim (A 0).narrow_pos hξ1 hξP N hsize hrank hRank cells hCells
  refine ⟨hbox, hmargin, ?_⟩
  intro center
  let : Nonempty (A center).Site := (A center).site_nonempty
  exact hsite (fun t : (A center).Site => t.val)
    (fun t k => (allocatedParameterSite_bound B U basis S t k).trans hLP)
    (fun t => (allocatedParameterSite_sum_bound B U basis S t).trans_eq
      (allocatedExternalCandidateRootBudget_eq B U basis S).symm) center

end AllocatedExternalCandidateSamplerFamily

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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

namespace AllocatedExternalCandidateProblem

variable {A} {L M : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}

namespace Conclusion

variable (out : P.Conclusion outputCost outputMass outputScore)

local instance : Nonempty A.Site := A.site_nonempty

noncomputable def allSiteLaw (z : A.Path) : FiniteProbabilityWeights A.Site :=
  if hz : z ∈ out.retained then out.siteLaw ⟨z, hz⟩
  else FiniteProbabilityWeights.uniform A.Site

@[simp] theorem allSiteLaw_retained (z : out.retained) :
    out.allSiteLaw z.val = out.siteLaw z := by
  simp only [allSiteLaw, dite_eq_left z.property]

@[simp] theorem allSiteLaw_of_mem (z : A.Path) (hz : z ∈ out.retained) :
    out.allSiteLaw z = out.siteLaw ⟨z, hz⟩ := by
  exact out.allSiteLaw_retained ⟨z, hz⟩

theorem allSiteLaw_restricted_residual_eq
    {Ω : Type} (physical : A.Path → A.Site → Ω) (err : Ω → ℂ) :
    A.law.mean (fun z => if z ∈ out.retained then
      ‖(out.allSiteLaw z).complexMean (fun t => err (physical z t))‖ else 0) =
    A.law.mean (fun z => if hz : z ∈ out.retained then
      ‖(out.siteLaw ⟨z, hz⟩).complexMean (fun t => err (physical z t))‖ else 0) := by
  apply congrArg A.law.mean
  funext z
  by_cases hz : z ∈ out.retained
  · simp only [ite_eq_left hz, dite_eq_left hz, out.allSiteLaw_of_mem z hz]
  · simp only [ite_eq_right hz, dite_eq_right hz]

theorem allSiteLaw_productive_residual_le_retained
    {Ω : Type} (physical : A.Path → A.Site → Ω) (err : Ω → ℂ)
    (productive : Finset A.Path) (hproductive : productive ⊆ out.retained) :
    A.law.mean (fun z => if z ∈ productive then
      ‖(out.allSiteLaw z).complexMean (fun t => err (physical z t))‖ else 0) ≤
    A.law.mean (fun z => if hz : z ∈ out.retained then
      ‖(out.siteLaw ⟨z, hz⟩).complexMean (fun t => err (physical z t))‖ else 0) := by
  rw [← out.allSiteLaw_restricted_residual_eq physical err]
  apply A.law.mean_mono
  intro z
  by_cases hz : z ∈ productive
  · simp only [ite_eq_left hz, ite_eq_left (hproductive hz), le_refl]
  · simp only [ite_eq_right hz]
    split_ifs <;> positivity

theorem allSiteLaw_productive_residual_le
    {Ω : Type} (physical : A.Path → A.Site → Ω) (err : Ω → ℂ)
    (productive : Finset A.Path) (hproductive : productive ⊆ out.retained) {ε : ℝ}
    (hresidual : A.law.mean (fun z => if hz : z ∈ out.retained then
      ‖(out.siteLaw ⟨z, hz⟩).complexMean (fun t => err (physical z t))‖ else 0) ≤ ε) :
    A.law.mean (fun z => if z ∈ productive then
      ‖(out.allSiteLaw z).complexMean (fun t => err (physical z t))‖ else 0) ≤ ε :=
  (out.allSiteLaw_productive_residual_le_retained physical err productive hproductive).trans hresidual

end Conclusion
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedUniformDegreePrecisionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_preparedUniformDegreePowerBudget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {P D pRadius Qσ Pmin Qw pDetect : ℝ}
      {Ptail Prho Pk target Tmod : Fin (m + 1) → ℝ},
      0 ≤ P → D ∈ Set.Icc 0 P → pRadius ∈ Set.Icc 0 P →
      Qσ ∈ Set.Icc 0 P → Pmin ∈ Set.Icc 0 P → Qw ∈ Set.Icc 0 P →
      pDetect ∈ Set.Icc 0 P →
      (∀ s, Ptail s ∈ Set.Icc 0 P) → (∀ s, Prho s ∈ Set.Icc 0 P) →
      (∀ s, Pk s ∈ Set.Icc 0 P) → (∀ s, target s ∈ Set.Icc 0 P) →
      (∀ s, Tmod s ∈ Set.Icc 0 P) →
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let lengthLogs := fun s => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
        (target s) (pDetect + 2) (Tmod s)
      let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
      Pscale ∈ Set.Icc 0 ((P + C) ^ C) ∧
        (∑ s, lengthLogs s) ∈ Set.Icc 0 ((P + C) ^ C) ∧
        Pseed ∈ Set.Icc 0 ((P + C) ^ C) ∧
        allocatedWitnessScaleLog Pseed Qw ∈ Set.Icc 0 ((P + C) ^ C) := by
  obtain ⟨A, _, hA⟩ := exists_allocatedAffineScaleLog_bound m
  let X : Polynomial ℕ := Polynomial.X
  let pScale := Polynomial.C (m + 4) * X
  let pLength := (Polynomial.C (m + 10) * X + 2 + Polynomial.C A) ^ A
  let pInput := pScale + Polynomial.C (m + 1) * pLength + X + 1
  let pSeed := (1 + pInput ^ 2) * (5 * pInput + 49)
  let pWitness := (1 + pSeed ^ 2) * (5 * pSeed + 49) + pSeed ^ 2 * X
  let poly := pScale + pSeed + pWitness
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro P D pRadius Qσ Pmin Qw pDetect Ptail Prho Pk target Tmod
    hP hD hRadius hQσ hPmin hQw hDetect hTail hRho hPk hTarget hMod
    Pscale lengthLogs Pseed
  let scaleBound := ((m + 4 : ℕ) : ℝ) * P
  let lengthBound := (((m + 10 : ℕ) : ℝ) * P + 2 + A) ^ A
  let inputBound := scaleBound + ((m + 1 : ℕ) : ℝ) * lengthBound + P + 1
  let seedBound := allocatedScaleLog inputBound
  let witnessBound := allocatedWitnessScaleLog seedBound P
  have hTailSum : (∑ s, Ptail s) ≤ ((m + 1 : ℕ) : ℝ) * P := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Fin (m + 1)))) =>
        (hTail s).2)
  have hTailSum0 : 0 ≤ ∑ s, Ptail s := Finset.sum_nonneg (fun s _ => (hTail s).1)
  have hScale0 : 0 ≤ Pscale := add_nonneg (add_nonneg (add_nonneg hD.1 hRadius.1) hTailSum0) hQσ.1
  have hScale : Pscale ≤ scaleBound := by
    calc
      _ ≤ P + P + ((m + 1 : ℕ) : ℝ) * P + P :=
        add_le_add (add_le_add (add_le_add hD.2 hRadius.2) hTailSum) hQσ.2
      _ = _ := by dsimp only [scaleBound]; push_cast; ring
  have hF : 0 ≤ pDetect + 2 := by linarith only [hDetect.1]
  have hLogs0 (s) : 0 ≤ lengthLogs s :=
    (allocatedAffineLengthLog_bounds m hD.1 hScale0 (hRho s).1 (hPk s).1
      (hTarget s).1 hF (hMod s).1).2.2.1
  have hLengths (s) : lengthLogs s ≤ lengthBound := by
    have hInput0 : 0 ≤ D + Pscale + lengthLogs s + 1 := by
      linarith only [hD.1, hScale0, hLogs0 s]
    have hLengthInput : lengthLogs s ≤ D + Pscale + lengthLogs s + 1 := by
      linarith only [hD.1, hScale0]
    apply (hLengthInput.trans (le_allocatedScaleLog hInput0)).trans
    apply (hA D Pscale (Prho s) (Pk s) (target s) (pDetect + 2) (Tmod s)
      hD.1 hScale0 (hRho s).1 (hPk s).1 (hTarget s).1 hF (hMod s).1).trans
    apply pow_le_pow_left₀ (by
      have hA0 : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
      linarith only [hD.1, hScale0, (hRho s).1, (hPk s).1, (hTarget s).1,
        hF, (hMod s).1, hA0])
    calc
      _ ≤ P + scaleBound + P + P + P + (P + 2) + P + A := by
        linarith only [hD.2, hScale, (hRho s).2, (hPk s).2,
          (hTarget s).2, hDetect.2, (hMod s).2]
      _ = _ := by dsimp only [scaleBound]; push_cast; ring
  have hLengthSum0 : 0 ≤ ∑ s, lengthLogs s := Finset.sum_nonneg (fun s _ => hLogs0 s)
  have hLengthSum : (∑ s, lengthLogs s) ≤ ((m + 1 : ℕ) : ℝ) * lengthBound := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Fin (m + 1)))) => hLengths s)
  have hInput0 : 0 ≤ Pscale + ∑ s, lengthLogs s + Pmin + 1 := by
    linarith only [hScale0, hLengthSum0, hPmin.1]
  have hInput : Pscale + ∑ s, lengthLogs s + Pmin + 1 ≤ inputBound := by
    dsimp only [inputBound]
    linarith only [hScale, hLengthSum, hPmin.2]
  have hSeed0 : 0 ≤ Pseed := allocatedScaleLog_nonneg hInput0
  have hSeed : Pseed ≤ seedBound := by
    dsimp only [Pseed, seedBound, allocatedScaleLog]
    gcongr
  have hWitness0 : 0 ≤ allocatedWitnessScaleLog Pseed Qw :=
    add_nonneg (allocatedScaleLog_nonneg hSeed0) (mul_nonneg (sq_nonneg _) hQw.1)
  have hWitness : allocatedWitnessScaleLog Pseed Qw ≤ witnessBound := by
    have hs : allocatedScaleLog Pseed ≤ allocatedScaleLog seedBound := by
      unfold allocatedScaleLog
      gcongr
    exact add_le_add hs (mul_le_mul (pow_le_pow_left₀ hSeed0 hSeed 2)
      hQw.2 hQw.1 (sq_nonneg _))
  have hScaleBound0 : 0 ≤ scaleBound := mul_nonneg (Nat.cast_nonneg _) hP
  have hLengthBound0 : 0 ≤ lengthBound := by dsimp only [lengthBound]; positivity
  have hInputBound0 : 0 ≤ inputBound := by dsimp only [inputBound]; positivity
  have hSeedBound0 : 0 ≤ seedBound := allocatedScaleLog_nonneg hInputBound0
  have hWitnessBound0 : 0 ≤ witnessBound :=
    add_nonneg (allocatedScaleLog_nonneg hSeedBound0) (mul_nonneg (sq_nonneg _) hP)
  have hEnvelope : scaleBound + seedBound + witnessBound ≤ (P + C) ^ C := by
    simpa [poly, pScale, pLength, pInput, pSeed, pWitness, X, scaleBound, lengthBound,
      inputBound, seedBound, witnessBound, allocatedScaleLog, allocatedWitnessScaleLog,
      Polynomial.eval₂_pow] using hpoly P hP
  have hSumSeed : (∑ s, lengthLogs s) ≤ seedBound := by
    apply le_trans (b := inputBound) _ (le_allocatedScaleLog hInputBound0)
    dsimp only [inputBound]
    linarith only [hLengthSum, hScaleBound0, hP]
  exact ⟨⟨hScale0, by linarith only [hScale, hEnvelope, hSeedBound0, hWitnessBound0]⟩,
    ⟨hLengthSum0, by linarith only [hSumSeed, hEnvelope, hScaleBound0, hWitnessBound0]⟩,
    ⟨hSeed0, by linarith only [hSeed, hEnvelope, hScaleBound0, hWitnessBound0]⟩,
    ⟨hWitness0, by linarith only [hWitness, hEnvelope, hScaleBound0, hSeedBound0]⟩⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedUniformDegreeEarlyBudget
    (m : ℕ) (Cdetect : Fin (m + 1) → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {P Bstruct pnum pDetect aDetect Qstride : ℝ}
      (target : Fin (m + 1) → ℝ),
      0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      pDetect ∈ Set.Icc 0 P → aDetect ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → (∀ s, target s ∈ Set.Icc 0 P) →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let gainLog := fun s : Fin (m + 1) =>
        slicedDetectionGainLog s.val (Cdetect s) count pDetect pDetect aDetect
      let Pk := fun s : Fin (m + 1) =>
        scalarKernelLogarithmicBudget (Fin (s.val + 1)) G (gainLog s + pDetect + 4)
      let Tmod := fun s : Fin (m + 1) => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
      let E := fun s : Fin (m + 1) => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
      let Prho := fun s : Fin (m + 1) => 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect + 2) + 2
      let Ptail := fun s : Fin (m + 1) => affineProfileToleranceEnvelope m D
        (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect + 2)
      let budget := (P + C) ^ C
      P ≤ budget ∧ pRadius ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧
        ∀ s, gainLog s ∈ Set.Icc 0 budget ∧ Pk s ∈ Set.Icc 0 budget ∧
          Prho s ∈ Set.Icc 0 budget ∧ Ptail s ∈ Set.Icc 0 budget ∧
          Tmod s ∈ Set.Icc 0 budget := by
  let Cs := fun s : Fin (m + 1) =>
    Classical.choose (exists_primitiveCanonicalSliceEarlyScale_budget m s.val (Cdetect s))
  obtain ⟨A, _, hRadius⟩ := exists_allocatedCommonProductRadiusLog_bound m
  let X : Polynomial ℕ := Polynomial.X
  let poly := X + (2 * X + Polynomial.C A) ^ A +
    ∑ s : Fin (m + 1), (X + Polynomial.C (Cs s)) ^ (Cs s)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro G _ count nX P Bstruct pnum pDetect aDetect Qstride target
    hP hB hnum hp ha hQ htarget hcount hnX hG
    pRadius D gainLog Pk Tmod E Prho Ptail budget
  let piece := fun s : Fin (m + 1) => (P + Cs s) ^ Cs s
  have hpiece (s) : 0 ≤ piece s := by dsimp only [piece]; positivity
  have hradiusBound : 0 ≤ (2 * P + A) ^ A := by positivity
  have hsum0 : 0 ≤ ∑ s, piece s := Finset.sum_nonneg (fun s _ => hpiece s)
  have htotal : P + (2 * P + A) ^ A + ∑ s, piece s ≤ budget := by
    simpa [poly, X, piece, Polynomial.eval₂_pow, Polynomial.eval₂_finsetSum] using hbound P hP
  have hbase : P ≤ budget := by linarith only [htotal, hradiusBound, hsum0]
  have hradiusCap : (2 * P + A) ^ A ≤ budget := by linarith only [htotal, hP, hsum0]
  have hpieceCap (s) : piece s ≤ budget := by
    have hi : piece s ≤ ∑ i, piece i :=
      Finset.single_le_sum (fun i _ => hpiece i) (Finset.mem_univ s)
    linarith only [htotal, hi, hP, hradiusBound]
  have hradius : pRadius ∈ Set.Icc 0 budget := by
    refine ⟨(allocatedCommonProductRadius_bounds m hB.1 hB.1).1, ?_⟩
    apply (hRadius hB.1 hB.1).trans
    apply le_trans _ hradiusCap
    exact pow_le_pow_left₀ (by linarith only [hB.1, (show (0 : ℝ) ≤ A from Nat.cast_nonneg A)]) (by linarith only [hB.2]) A
  have hdata (s : Fin (m + 1)) :
      D ∈ Set.Icc 0 budget ∧ gainLog s ∈ Set.Icc 0 budget ∧
      Pk s ∈ Set.Icc 0 budget ∧ Prho s ∈ Set.Icc 0 budget ∧
      Ptail s ∈ Set.Icc 0 budget ∧ Tmod s ∈ Set.Icc 0 budget := by
    obtain ⟨_, hD, hg, hk, hρ, ht, hmod, _, _⟩ :=
      (Classical.choose_spec (exists_primitiveCanonicalSliceEarlyScale_budget m s.val (Cdetect s))).2
        (G := G) hP hnum hp hp ha (htarget s) hQ
        (show (0 : ℝ) ∈ Set.Icc 0 P from ⟨le_rfl, hP⟩) hcount hnX hG
    have lift {x : ℝ} (hx : x ∈ Set.Icc 0 (piece s)) : x ∈ Set.Icc 0 budget :=
      ⟨hx.1, hx.2.trans (hpieceCap s)⟩
    exact ⟨lift hD, lift hg, lift hk, lift hρ, lift ht, lift hmod⟩
  exact ⟨hbase, hradius, (hdata ⟨0, Nat.succ_pos m⟩).1, fun s => (hdata s).2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedUniformDegreeGeometryBudget
    (m : ℕ) (Cdetect : Fin (m + 1) → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {P Bstruct pnum pDetect aDetect Qstride Qσ Pmin Qw : ℝ}
      (target : Fin (m + 1) → ℝ),
      0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      pDetect ∈ Set.Icc 0 P → aDetect ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → (∀ s, target s ∈ Set.Icc 0 P) →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      Qσ ∈ Set.Icc 0 P → Pmin ∈ Set.Icc 0 P → Qw ∈ Set.Icc 0 P →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let gainLog := fun s : Fin (m + 1) =>
        slicedDetectionGainLog s.val (Cdetect s) count pDetect pDetect aDetect
      let Pk := fun s : Fin (m + 1) =>
        scalarKernelLogarithmicBudget (Fin (s.val + 1)) G (gainLog s + pDetect + 4)
      let Tmod := fun s : Fin (m + 1) => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
      let E := fun s : Fin (m + 1) => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
      let Prho := fun s : Fin (m + 1) => 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect + 2) + 2
      let Ptail := fun s : Fin (m + 1) => affineProfileToleranceEnvelope m D
        (D * (D + 1) + D * D + D + 1)
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect + 2)
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let lengthLogs := fun s => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
        (target s) (pDetect + 2) (Tmod s)
      let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
      let budget := (P + C) ^ C
      P ≤ budget ∧ pRadius ∈ Set.Icc 0 budget ∧ D ∈ Set.Icc 0 budget ∧
        (∀ s, gainLog s ∈ Set.Icc 0 budget ∧ Pk s ∈ Set.Icc 0 budget ∧
          Prho s ∈ Set.Icc 0 budget ∧ Ptail s ∈ Set.Icc 0 budget ∧
          Tmod s ∈ Set.Icc 0 budget) ∧
        Pscale ∈ Set.Icc 0 budget ∧ (∑ s, lengthLogs s) ∈ Set.Icc 0 budget ∧
        Pseed ∈ Set.Icc 0 budget ∧ allocatedWitnessScaleLog Pseed Qw ∈ Set.Icc 0 budget := by
  obtain ⟨A, _, hEarly⟩ := exists_preparedUniformDegreeEarlyBudget m Cdetect
  obtain ⟨L, _, hLate⟩ := exists_preparedUniformDegreePowerBudget m
  let X : Polynomial ℕ := Polynomial.X
  let earlyPoly := (X + Polynomial.C A) ^ A
  let latePoly := (earlyPoly + Polynomial.C L) ^ L
  obtain ⟨C, hC, hBound⟩ := exists_natPolynomial_eval_budget (earlyPoly + latePoly)
  refine ⟨C, hC, ?_⟩
  intro G _ count nX P Bstruct pnum pDetect aDetect Qstride Qσ Pmin Qw target
    hP hB hnum hp ha hQ htarget hcount hnX hG hQσ hPmin hQw
    pRadius D gainLog Pk Tmod E Prho Ptail Pscale lengthLogs Pseed budget
  let early := (P + A) ^ A
  let late := (early + L) ^ L
  have hEarly0 : 0 ≤ early := by dsimp only [early]; positivity
  have hLate0 : 0 ≤ late := by dsimp only [late]; positivity
  have hSum : early + late ≤ budget := by
    simpa [X, earlyPoly, latePoly, early, late, Polynomial.eval₂_pow] using hBound P hP
  have hEarlyCap : early ≤ budget := by linarith only [hSum, hLate0]
  have hLateCap : late ≤ budget := by linarith only [hSum, hEarly0]
  obtain ⟨hPEarly, hRadius, hD, hDegrees⟩ :=
    hEarly (G := G) target hP hB hnum hp ha hQ htarget hcount hnX hG
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 early :=
    ⟨hx.1, hx.2.trans hPEarly⟩
  obtain ⟨hScale, hLengths, hSeed, hWitness⟩ :=
    hLate hEarly0 hD hRadius (lift hQσ) (lift hPmin) (lift hQw) (lift hp)
      (fun s => (hDegrees s).2.2.2.1) (fun s => (hDegrees s).2.2.1)
      (fun s => (hDegrees s).2.1) (fun s => lift (htarget s))
      (fun s => (hDegrees s).2.2.2.2)
  have earlyLift {x : ℝ} (hx : x ∈ Set.Icc 0 early) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hEarlyCap⟩
  have lateLift {x : ℝ} (hx : x ∈ Set.Icc 0 late) : x ∈ Set.Icc 0 budget :=
    ⟨hx.1, hx.2.trans hLateCap⟩
  refine ⟨hPEarly.trans hEarlyCap, earlyLift hRadius, earlyLift hD, ?_,
    lateLift hScale, lateLift hLengths, lateLift hSeed, lateLift hWitness⟩
  intro s
  exact ⟨earlyLift (hDegrees s).1, earlyLift (hDegrees s).2.1,
    earlyLift (hDegrees s).2.2.1, earlyLift (hDegrees s).2.2.2.1,
    earlyLift (hDegrees s).2.2.2.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedUniformDegreePrecisionBudget
    (m : ℕ) (Cdetect : Fin (m + 1) → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {P pDetect aDetect Qstride : ℝ},
      0 ≤ P → pDetect ∈ Set.Icc 0 P → aDetect ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      let gainLog := fun s : Fin (m + 1) =>
        slicedDetectionGainLog s.val (Cdetect s) count pDetect pDetect aDetect
      let Pk := fun s : Fin (m + 1) =>
        scalarKernelLogarithmicBudget (Fin (s.val + 1)) G (gainLog s + pDetect + 4)
      let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + ∑ s, Pk s
      let target := fun s : Fin (m + 1) =>
        gainLog s + 40 + coefficientErrorSpatialLog Pphysical
      let budget := (P + C) ^ C
      P ≤ budget ∧ Pphysical ∈ Set.Icc 0 budget ∧
        ∀ s, gainLog s ∈ Set.Icc 0 budget ∧ Pk s ∈ Set.Icc 0 budget ∧
          target s ∈ Set.Icc 0 budget := by
  obtain ⟨A, _, hEarly⟩ := exists_preparedUniformDegreeEarlyBudget m Cdetect
  let X : Polynomial ℕ := Polynomial.X
  let earlyPoly := (X + Polynomial.C A) ^ A
  let physicalPoly := Polynomial.C (m + 2) + 3 * X + Polynomial.C (m + 1) * earlyPoly
  let precisionPoly := earlyPoly + 40 + coefficientErrorSpatialLog physicalPoly
  obtain ⟨C, hC, hBound⟩ :=
    exists_natPolynomial_eval_budget (earlyPoly + physicalPoly + precisionPoly)
  refine ⟨C, hC, ?_⟩
  intro G _ count nX P pDetect aDetect Qstride hP hp ha hQ hcount hnX hG
    gainLog Pk Pphysical target budget
  let early := (P + A) ^ A
  let physical : ℝ := ((m + 2 : ℕ) : ℝ) + 3 * P + ((m + 1 : ℕ) : ℝ) * early
  let precision := early + 40 + coefficientErrorSpatialLog physical
  have hearly0 : 0 ≤ early := by dsimp only [early]; positivity
  have hphysical0 : 0 ≤ physical := by dsimp only [physical]; positivity
  have hprecision0 : 0 ≤ precision := by
    have := coefficientErrorSpatialLog_nonneg hphysical0
    dsimp only [precision]
    positivity
  have htotal : early + physical + precision ≤ budget := by
    simpa [X, earlyPoly, physicalPoly, precisionPoly, early, physical, precision,
      coefficientErrorSpatialLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog,
      Polynomial.eval₂_pow] using hBound P hP
  have hearlyCap : early ≤ budget := by linarith only [htotal, hphysical0, hprecision0]
  have hphysicalCap : physical ≤ budget := by linarith only [htotal, hearly0, hprecision0]
  have hprecisionCap : precision ≤ budget := by linarith only [htotal, hearly0, hphysical0]
  have hzero : (0 : ℝ) ∈ Set.Icc 0 P := ⟨le_rfl, hP⟩
  obtain ⟨hPEarly, _, _, hDegrees⟩ :=
    hEarly (G := G) (fun _ => 0) hP hzero hzero hp ha hQ
      (fun _ => hzero) hcount hnX hG
  have hg (s) : gainLog s ∈ Set.Icc 0 early := (hDegrees s).1
  have hk (s) : Pk s ∈ Set.Icc 0 early := (hDegrees s).2.1
  have hsum0 : 0 ≤ ∑ s, Pk s := Finset.sum_nonneg (fun s _ => (hk s).1)
  have hsum : ∑ s, Pk s ≤ ((m + 1 : ℕ) : ℝ) * early := by
    calc
      _ ≤ ∑ _s : Fin (m + 1), early := Finset.sum_le_sum (fun s _ => (hk s).2)
      _ = _ := by simp
  have hactual0 : 0 ≤ Pphysical := by
    have hstride0 := hQ.1
    dsimp only [Pphysical]
    positivity
  have hactual : Pphysical ≤ physical := by
    dsimp only [Pphysical, physical]
    linarith only [hcount, hnX, hQ.2, hsum]
  have hspatial : coefficientErrorSpatialLog Pphysical ≤ coefficientErrorSpatialLog physical := by
    unfold coefficientErrorSpatialLog coefficientErrorVolumeLog anisotropicSpatialCapLog
    gcongr
  refine ⟨hPEarly.trans hearlyCap, ⟨hactual0, hactual.trans hphysicalCap⟩, ?_⟩
  intro s
  refine ⟨⟨(hg s).1, (hg s).2.trans hearlyCap⟩,
    ⟨(hk s).1, (hk s).2.trans hearlyCap⟩, ?_⟩
  constructor
  · have := (hg s).1
    have := coefficientErrorSpatialLog_nonneg hactual0
    dsimp only [target]
    positivity
  · apply le_trans _ hprecisionCap
    dsimp only [target, precision]
    linarith only [(hg s).2, hspatial]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateDenseSliceInput
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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
    {step : ℕ}
    (slice : ResidueBoxSlice (fun i : C.Variables => A.sides i.val) step)
    (hstep : 0 < step) (hlen : ∀ i, 0 < slice.length i)
    (hne : slice.integerPoints.Nonempty)

include hstep in
theorem retainedLaw_eq_fiberSliceLaw :
    C.retainedLaw slice.integerPoints hne slice.integerPoints_subset_integerBox =
      slice.fiberSliceLaw hlen C.fixed C.fixed_in_box := by
  classical
  have hm (f : (LayerSamplerVariables G I n B → ℤ) → ℂ) :
      (C.retainedLaw slice.integerPoints hne slice.integerPoints_subset_integerBox).complexMean
          (fun site => f site.val) =
        (slice.fiberSliceLaw hlen C.fixed C.fixed_in_box).complexMean
          (fun site => f site.val) := by
    rw [C.retainedLaw_complexMean_parameter, slice.expect_integerPoints hstep,
      slice.fiberSliceLaw_complexMean]
    congr 1
    · ext u
      simp
  have hw (site : A.Site) := congrArg Complex.re
    (hm (fun x => if x = site.val then 1 else 0))
  simp only [FiniteProbabilityWeights.complexMean_re, apply_ite, Complex.one_re,
    Complex.zero_re, Subtype.val_inj, FiniteProbabilityWeights.mean,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hw
  cases hp : C.retainedLaw slice.integerPoints hne slice.integerPoints_subset_integerBox
  cases hq : slice.fiberSliceLaw hlen C.fixed C.fixed_in_box
  simp only [hp, hq] at hw
  congr
  exact funext hw

end AllocatedExternalLocalChart

namespace AllocatedExternalCandidateProblem.Conclusion

variable {A} {L M : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}
    (out : P.Conclusion outputCost outputMass outputScore)

theorem siteLaw_eq_fiberSliceLaw (z : out.retained) :
    out.siteLaw z = (out.slice z).fiberSliceLaw
      ((out.slice z).length_pos_of_dense (out.dense z))
      (P.chart ⟨z.val, out.subset z.property⟩).fixed
      (P.chart ⟨z.val, out.subset z.property⟩).fixed_in_box := by
  classical
  exact (P.chart ⟨z.val, out.subset z.property⟩).retainedLaw_eq_fiberSliceLaw
    (out.slice z) (out.step_pos z) ((out.slice z).length_pos_of_dense (out.dense z))
    (out.dense z).nonempty

variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
    {Dmod : ℕ} {Selection : Type} [Fintype Selection]
    {selected : Selection → Σ j : Fin m, Fin (n j)} {δslice : ℝ}
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod selected τ δslice)
    (qnum : ActualFixedSpatialSlicedForecastNumerics s)
    (z : out.retained)
    (hkeep : ∀ k, (P.chart ⟨z.val, out.subset z.property⟩).keep k ↔
      qnum.Hchild ≤ A.sides k)
    (commonTuple : G → IntegerScalarCubeBox Empty S.value)
    (hkernel : Nonempty G)
    (hcutoff : qnum.Hchild ≤ S.value)
    (hlate : 2 ≤ Real.exp (-outputCost) * (S.value : ℝ))
    (hdensity : qnum.δ ≤ Real.exp (-outputCost))
    (hactive : δslice ≤ Real.exp (-outputCost) / 2)
    (hlog : outputCost + 1 ≤ qnum.v)
    (hprescribed : outputCost + 1 ≤ s.Ppres)
    (hstride : 2 * Real.exp outputCost ≤ qnum.Ptail)

noncomputable def denseSliceInput : ActualFixedSpatialDenseSliceInput s qnum := by
  classical
  exact
    { keep := (P.chart ⟨z.val, out.subset z.property⟩).keep
      keep_iff := hkeep
      step := out.step z
      step_pos := out.step_pos z
      box := out.slice z
      fixed := (P.chart ⟨z.val, out.subset z.property⟩).fixed
      fixed_inside := (P.chart ⟨z.val, out.subset z.property⟩).fixed_in_box
      commonTuple := commonTuple
      cost := outputCost
      dense := (out.slice z).length_lower_of_dense (out.step_pos z) (out.dense z)
      kernel_nonempty := hkernel
      cutoff_le := hcutoff
      late_floor := hlate
      density_le := hdensity
      active_width := hactive
      kernel_log := hlog
      prescribed_log := hprescribed
      stride_cap := hstride }

@[simp] theorem denseSliceInput_cost :
    (out.denseSliceInput s qnum z hkeep commonTuple hkernel hcutoff hlate hdensity
      hactive hlog hprescribed hstride).cost = outputCost := rfl

theorem denseSliceInput_fiberSliceLaw :
    let input := out.denseSliceInput s qnum z hkeep commonTuple hkernel hcutoff hlate
      hdensity hactive hlog hprescribed hstride
    input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside =
      out.siteLaw z := by
  classical
  exact (out.siteLaw_eq_fiberSliceLaw z).symm

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchTaggedBufferedScore
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
variable {σ τ : Type*} {s d : ℕ}

theorem symbolicShearPrefixSubstitution_weighted_degree (p : τ → ℕ) (w : Fin d → ℕ) (i : Fin d)
    (v : τ ⊕ Fin d) :
    symbolicShearPrefixSubstitution i v ∈
      weightedSupportLE (weightedPatchVariableWeight p w i) (Sum.elim p w v) := by
  classical
  cases v with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
      dsimp only [symbolicShearPrefixSubstitution, Sum.elim_inr]
      split_ifs with h
      · have hj : earlierSlot i ⟨j.val, h⟩ = j := Fin.ext rfl
        have hx := weightedSupportLE_X (R := ℝ)
          (weightedPatchVariableWeight p w i) (Sum.inr ⟨j.val, h⟩)
        change _ ∈ weightedSupportLE _ (w (earlierSlot i ⟨j.val, h⟩)) at hx
        rw [hj] at hx
        exact hx
      · exact Submodule.zero_mem _

namespace PolynomialPatch
variable (A : PolynomialPatch σ s d) (p : τ → ℕ)
  (f : MvPolynomial (τ ⊕ Fin d) ℝ →ₐ[ℝ] MvPolynomial (τ ⊕ Fin d) ℝ)

variable
  (hdegree : ∀ {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ},
    P ∈ weightedSupportLE (Sum.elim p A.weight) n →
    f P ∈ weightedSupportLE (Sum.elim p A.weight) n)

include hdegree in
theorem weightedSymbolicShearFullCenter_degree (i : Fin d) :
    A.symbolicShearFullCenter f i ∈
      weightedSupportLE (Sum.elim p A.weight) (A.weight i) := by
  apply (weightedSupportLE _ _).sub_mem (weightedSupportLE_X _ (Sum.inr i))
  apply hdegree
  apply polynomialHom_preserves_weightedDegree A.weight _ (rename Sum.inr) _
    (A.form.topResidualEquiv_degree (weightedSupportLE_X A.weight i))
  intro j
  rw [rename_X]
  exact weightedSupportLE_X _ (Sum.inr j)

noncomputable def weightedSymbolicShearForm : WeightedParameterSlots τ p d A.weight where
  center i := aeval (symbolicShearPrefixSubstitution i) (A.symbolicShearFullCenter f i)
  degree i := weightedSupportLE_aeval _ _ _
    (symbolicShearPrefixSubstitution_weighted_degree p A.weight i)
    (A.weightedSymbolicShearFullCenter_degree p f hdegree i)

noncomputable def weightedSymbolicShearPatch : WeightedParameterPatch τ p s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := A.weightedSymbolicShearForm p f hdegree
  kernel := A.kernel

variable (e : (τ → ℝ) → WeightedLoweringAut A.weight ℝ)
  (hspecialize : ∀ t P, patchParameterSpecialization t (f P) =
    (e t).val (patchParameterSpecialization t P))

include hspecialize in
theorem weightedSymbolicShearForm_slots (t : τ → ℝ) :
    (A.weightedSymbolicShearForm p f hdegree).slots t =
      A.form.shearTransformedSlots A.weight_mono (e t) := by
  classical
  apply TriangularSlots.ext
  intro x i
  let y : Fin d → ℝ := fun j => if j.val < i.val then x j else 0
  have hy : ∀ j : Fin d, j < i → y j = x j := by
    intro j hj
    exact ite_eq_left hj
  have heval :
      (fun v => aeval (Sum.elim t (fun j => x (earlierSlot i j)))
        (symbolicShearPrefixSubstitution i v)) = Sum.elim t y := by
    funext v
    cases v with
    | inl a => simp [symbolicShearPrefixSubstitution]
    | inr j =>
        dsimp only [symbolicShearPrefixSubstitution, Sum.elim_inr, y]
        split_ifs with h
        · exact aeval_X _ _
        · exact map_zero _
  change aeval (Sum.elim t (fun j => x (earlierSlot i j)))
    (aeval (symbolicShearPrefixSubstitution i) (A.symbolicShearFullCenter f i)) = _
  rw [MvPolynomial.comp_aeval_apply, heval,
    A.symbolicShearFullCenter_eval f e hspecialize]
  exact (A.form.shearTransformedSlots A.weight_mono (e t)).lower i y x hy

include hspecialize in
theorem weightedSymbolicShearPatch_value (t : τ → ℝ) :
    (A.weightedSymbolicShearPatch p f hdegree).value t =
      ∑' b : Fin d → ℤ, A.kernel.value
        (fun i => aeval (polynomialSubstitutionPoint (e t).val.toAlgHom
          (fun j => (b j : ℝ))) (A.form.topResidualEquiv (X i))) := by
  change ((A.weightedSymbolicShearForm p f hdegree).slots t).patchValue A.kernel = _
  rw [A.weightedSymbolicShearForm_slots p f hdegree e hspecialize]
  simp only [TriangularSlots.patchValue, PolynomialSlots.shearTransformedSlots_residual]

include hspecialize in
theorem weightedSymbolicShearPatch_value_eq_observable
    (g : (τ → ℝ) → (polynomialShearFiltration A.weight s A.weight_le).realification.Group)
    (he : ∀ t, e t = (polynomialShearRealAutEquiv A.weight s A.weight_le (g t))⁻¹)
    (t : τ → ℝ) :
    (A.weightedSymbolicShearPatch p f hdegree).value t =
      A.shearObservable (QuotientGroup.mk (g t)) := by
  rw [A.weightedSymbolicShearPatch_value p f hdegree e hspecialize]
  unfold shearObservable polynomialShearQuotientSum
  change _ = polynomialShearOrbitSum A.weight s A.weight_le A.shearKernel (g t)
  rw [he t]
  rfl

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {τ : Type*} (p : τ → ℕ) {d s : ℕ} {w : Fin d → ℕ}
variable [Fintype (PolynomialShearIndex w)]

noncomputable def weightedPolynomialShearOrbitSymbolicHom (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit p) :
    MvPolynomial (τ ⊕ Fin d) ℝ →ₐ[ℝ] MvPolynomial (τ ⊕ Fin d) ℝ :=
  polynomialShearExpHom (polynomialSymbolicShearDerivation w
    (weightedPolynomialShearOrbitParameterCoordinates s hw p g))

theorem weightedPolynomialShearOrbitSymbolicHom_degree (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit p)
    {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim p w) n) :
    weightedPolynomialShearOrbitSymbolicHom p hw g P ∈
      weightedSupportLE (Sum.elim p w) n :=
  polynomialSymbolicShearExp_weighted_degree p w _
    (weightedPolynomialShearOrbitParameterCoordinates_degree s hw p g) hP

theorem weightedPolynomialShearOrbitSymbolicHom_specialization (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit p)
    (t : τ → ℝ) (P : MvPolynomial (τ ⊕ Fin d) ℝ) :
    patchParameterSpecialization t (weightedPolynomialShearOrbitSymbolicHom p hw g P) =
      (polynomialShearRealAutEquiv w s hw
        ((polynomialShearFiltration w s hw).realification.polynomialOrbitRealEval
          p t g)).val (patchParameterSpecialization t P) :=
  weightedPolynomialShearOrbitSymbolicExp_specialization w s hw p g t P

theorem weightedPolynomialShearOrbitSymbolicHom_lower (hw : ∀ i, w i ≤ s)
    (g : (polynomialShearFiltration w s hw).realification.PolynomialOrbit p)
    {n : ℕ} {P : MvPolynomial (τ ⊕ Fin d) ℝ}
    (hP : P ∈ weightedSupportLE (Sum.elim (fun _ : τ => 0) w) n) :
    weightedPolynomialShearOrbitSymbolicHom p hw g P - P ∈
      weightedSupportLT (Sum.elim (fun _ : τ => 0) w) n :=
  polynomialShearExp_sub_lower _ hP

namespace PolynomialPatch
variable {σ : Type*} (A : PolynomialPatch σ s d)

noncomputable def ofWeightedShearOrbit
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      p) : WeightedParameterPatch τ p s d := by
  letI := polynomialShearIndexFintype A.weight (fun i => A.weight_pos i)
  exact A.weightedSymbolicShearPatch p (weightedPolynomialShearOrbitSymbolicHom p A.weight_le g⁻¹)
    (weightedPolynomialShearOrbitSymbolicHom_degree p A.weight_le g⁻¹)

@[simp] theorem ofWeightedShearOrbit_weight
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      p) : (A.ofWeightedShearOrbit p g).weight = A.weight := rfl

@[simp] theorem ofWeightedShearOrbit_kernel
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      p) : (A.ofWeightedShearOrbit p g).kernel = A.kernel := rfl

theorem ofWeightedShearOrbit_value_real
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      p) (t : τ → ℝ) :
    (A.ofWeightedShearOrbit p g).value t = A.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        p t g)) := by
  let _ := polynomialShearIndexFintype A.weight (fun i => A.weight_pos i)
  exact A.weightedSymbolicShearPatch_value_eq_observable p
    (weightedPolynomialShearOrbitSymbolicHom p A.weight_le g⁻¹)
    (weightedPolynomialShearOrbitSymbolicHom_degree p A.weight_le g⁻¹)
    (fun t => polynomialShearRealAutEquiv A.weight s A.weight_le
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
        p t g⁻¹))
    (weightedPolynomialShearOrbitSymbolicHom_specialization p A.weight_le g⁻¹)
    (fun t => (polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
      p t g)
    (fun t => by rw [map_inv, map_inv]) t

theorem ofWeightedShearOrbit_value_integer
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      p) (t : τ → ℤ) :
    (A.ofWeightedShearOrbit p g).value (fun i => (t i : ℝ)) = A.shearObservable (QuotientGroup.mk
      ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
        p t g)) := by
  rw [ofWeightedShearOrbit_value_real, NilpotentLieFiltration.polynomialOrbitRealEval_integer]

theorem exists_weighted_patch_of_shear_orbit
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit p) :
    ∃ B : WeightedParameterPatch τ p s d, B.weight = A.weight ∧ B.kernel = A.kernel ∧
      ∀ t : τ → ℤ, B.value (fun i => (t i : ℝ)) = A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          p t g)) :=
  ⟨A.ofWeightedShearOrbit p g, rfl, rfl, A.ofWeightedShearOrbit_value_integer p g⟩

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open VectorPolynomial

variable {X : Type*} {m n : ℕ} {J : Fin m → Type*}

noncomputable def taggedShearOrbitReindexChart (e : Fin n ≃ Sigma J) :
    X ⊕ Sigma J → MvPolynomial (X ⊕ Fin n) ℝ :=
  fun v => MvPolynomial.X (Sum.map id e.symm v)

theorem taggedShearOrbitReindexChart_degree (e : Fin n ≃ Sigma J)
    (v : X ⊕ Sigma J) :
    taggedShearOrbitReindexChart e v ∈
      weightedSupportLE (Sum.elim (fun _ : X => 1) (fun i => (e i).1.val + 1))
        (fullTaggedVariableWeight J v) := by
  have h := weightedSupportLE_X (R := ℝ)
    (Sum.elim (fun _ : X => 1) (fun i => (e i).1.val + 1)) (Sum.map id e.symm v)
  cases v with
  | inl x => exact h
  | inr a => simpa only [taggedShearOrbitReindexChart, Sum.map_inr, Sum.elim_inr,
      Equiv.apply_symm_apply] using h

namespace PolynomialPatch
variable {σ : Type*} {s d : ℕ} (A : PolynomialPatch σ s d)

noncomputable def ofTaggedWeightedShearOrbit (e : Fin n ≃ Sigma J)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) :
    WeightedParameterPatch (X ⊕ Fin n)
      (Sum.elim (fun _ => 1) (fun i => (e i).1.val + 1)) s d :=
  A.ofWeightedShearOrbit (Sum.elim (fun _ => 1) (fun i => (e i).1.val + 1))
    ((polynomialShearFiltration A.weight s A.weight_le).polynomialOrbitRealChart
      (fullTaggedVariableWeight J)
      (Sum.elim (fun _ => 1) (fun i => (e i).1.val + 1))
      (taggedShearOrbitReindexChart e) (taggedShearOrbitReindexChart_degree e) g)

@[simp] theorem ofTaggedWeightedShearOrbit_weight (e : Fin n ≃ Sigma J)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) :
    (A.ofTaggedWeightedShearOrbit e g).weight = A.weight := rfl

@[simp] theorem ofTaggedWeightedShearOrbit_kernel (e : Fin n ≃ Sigma J)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) :
    (A.ofTaggedWeightedShearOrbit e g).kernel = A.kernel := rfl

theorem ofTaggedWeightedShearOrbit_value_real (e : Fin n ≃ Sigma J)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) (x : X → ℝ) (b : Fin n → ℝ) :
    (A.ofTaggedWeightedShearOrbit e g).value (Sum.elim x b) =
      A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitRealEval
          (fullTaggedVariableWeight J) (Sum.elim x (fun a => b (e.symm a))) g)) := by
  rw [ofTaggedWeightedShearOrbit, ofWeightedShearOrbit_value_real,
    NilpotentLieFiltration.polynomialOrbitRealChart_realEval]
  have h : (fun i => MvPolynomial.eval (Sum.elim x b)
      (taggedShearOrbitReindexChart e i)) = Sum.elim x (fun a => b (e.symm a)) := by
    funext v
    cases v <;> simp [taggedShearOrbitReindexChart]
  rw [h]

theorem ofTaggedWeightedShearOrbit_value_integer (e : Fin n ≃ Sigma J)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)) (x : X → ℤ) (b : Fin n → ℤ) :
    (A.ofTaggedWeightedShearOrbit e g).value
        (Sum.elim (fun i => (x i : ℝ)) (fun i => (b i : ℝ))) =
      A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          (fullTaggedVariableWeight J) (Sum.elim x (fun a => b (e.symm a))) g)) := by
  rw [ofTaggedWeightedShearOrbit_value_real]
  have h : Sum.elim (fun i => (x i : ℝ)) (fun a => (b (e.symm a) : ℝ)) =
      fun v => ((Sum.elim x (fun a => b (e.symm a))) v : ℝ) := by
    funext v
    cases v <;> rfl
  rw [h, NilpotentLieFiltration.polynomialOrbitRealEval_integer]

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3.PolynomialPatch

open VectorPolynomial

variable {σ X : Type*} {s d m n : ℕ} {J : Fin m → Type*}
    (A : PolynomialPatch σ s d) (e : Fin n ≃ Σ j, J j)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (g : (polynomialShearFiltration A.weight s A.weight_le).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

theorem ofTaggedWeightedShearOrbit_value_nearest (x : X → ℤ) :
    (A.ofTaggedWeightedShearOrbit e g).value
      (Sum.elim (fun i => (x i : ℝ))
        (fun i => (nearestIntegerLift (fullTaggedBufferedCoordinates e poly c x) i : ℝ))) =
      A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          (fullTaggedVariableWeight J) (fullTaggedPhysicalIntegerPoint J poly c x) g)) := by
  rw [A.ofTaggedWeightedShearOrbit_value_integer,
    fullTaggedPhysicalIntegerPoint_eq_nearest e poly c x]

theorem ofTaggedWeightedShearOrbit_bufferedScalarScore
    (χ : PatchKernel n) (f : (X → ℤ) → ℝ) (lam : ℝ) (x : X → ℤ) :
    bufferedScalarScore χ (fullTaggedBufferedCoordinates e poly c)
      (fun x b => (A.ofTaggedWeightedShearOrbit e g).value
        (Sum.elim (fun i => (x i : ℝ)) (fun i => (b i : ℝ)))) f lam x =
      (f x - lam) * χ.value (fun i => fullTaggedBufferedCoordinates e poly c x i -
        (nearestIntegerLift (fullTaggedBufferedCoordinates e poly c x) i : ℝ)) *
      A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          (fullTaggedVariableWeight J) (fullTaggedPhysicalIntegerPoint J poly c x) g)) := by
  unfold bufferedScalarScore
  dsimp only
  rw [A.ofTaggedWeightedShearOrbit_value_nearest e poly c g]

theorem ofTaggedWeightedShearOrbit_bufferedMean_eq_score
    {Ω : Type*} [Fintype Ω] (law : FiniteProbabilityWeights Ω) (physical : Ω → X → ℤ)
    (χ : PatchKernel n) (f : (X → ℤ) → ℝ) (lam : ℝ) :
    law.mean (fun u => bufferedScalarScore χ (fullTaggedBufferedCoordinates e poly c)
      (fun x b => (A.ofTaggedWeightedShearOrbit e g).value
        (Sum.elim (fun i => (x i : ℝ)) (fun i => (b i : ℝ)))) f lam (physical u)) =
    (law.complexMean (fun u => ((f (physical u) - lam : ℝ) : ℂ) *
      ((χ.value (fun i => fullTaggedBufferedCoordinates e poly c (physical u) i -
        (nearestIntegerLift (fullTaggedBufferedCoordinates e poly c (physical u)) i : ℝ)) : ℝ) : ℂ) *
      ((A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          (fullTaggedVariableWeight J) (fullTaggedPhysicalIntegerPoint J poly c (physical u)) g)) : ℝ) : ℂ))).re := by
  simp only [A.ofTaggedWeightedShearOrbit_bufferedScalarScore e poly c g,
    ← Complex.ofReal_mul, law.complexMean_ofReal, Complex.ofReal_re]

theorem ofTaggedWeightedShearOrbit_plateauMean_eq_score
    {Ω : Type*} [Fintype Ω] (law : FiniteProbabilityWeights Ω) (physical : Ω → X → ℤ)
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    (hsmall : ∀ u, law.weight u ≠ 0 → ∀ i,
      |fullTaggedBufferedCoordinates e poly c (physical u) i -
        (nearestIntegerLift (fullTaggedBufferedCoordinates e poly c (physical u)) i : ℝ)| ≤ 1 / 8) :
    law.mean (fun u => bufferedScalarScore (majorPhasePlateauKernel n)
      (fullTaggedBufferedCoordinates e poly c)
      (fun x b => (A.ofTaggedWeightedShearOrbit e g).value
        (Sum.elim (fun i => (x i : ℝ)) (fun i => (b i : ℝ)))) f lam (physical u)) =
    (law.complexMean (fun u => ((f (physical u) - lam : ℝ) : ℂ) *
      ((A.shearObservable (QuotientGroup.mk
        ((polynomialShearFiltration A.weight s A.weight_le).realification.polynomialOrbitEval
          (fullTaggedVariableWeight J) (fullTaggedPhysicalIntegerPoint J poly c (physical u)) g)) : ℝ) : ℂ))).re := by
  rw [A.ofTaggedWeightedShearOrbit_bufferedMean_eq_score e poly c g]
  apply congrArg Complex.re
  apply law.complexMean_congr_support
  intro u hu
  rw [majorPhasePlateauKernel_one _ (hsmall u hu)]
  simp only [Complex.ofReal_one, mul_one]

end Erdos3.PolynomialPatch

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ActualFiberSlicedBoundedTwistPrecision
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => PrincipalTupleIndex B degree
local notation "ActiveInput" => PrincipalTupleIndex (fun a : Active => B (Subtype.val a))
  (fun a : Active => degree (Subtype.val a))

variable {keep : G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n) → Prop} [DecidablePred keep]
variable {q : ℕ}
variable (slice : ResidueBoxSlice
  (fun k : {k // keep k} => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val) q)
variable (hlen : ∀ k, 0 < slice.length k) (fixed : {k // ¬keep k} → ℤ)
variable (hfixed : ∀ k, 0 ≤ fixed k ∧
  fixed k < ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val : ℕ) : ℤ))
variable (hkernel : ∀ g, keep (Sum.inl g))

variable (hactive : ∀ j : PrincipalTupleIndex
  (fun a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis S.value a} => B a.val)
  (fun a => layerSamplerDegree I n a.val), keep (Sum.inr ⟨j.1.val, j.2⟩))

include hlen hfixed hactive in

theorem allocatedFiberActiveProgression_common_contained (j : ActiveInput) :
    integerProgressionSupport (slice.fiberParameterStart fixed (Sum.inr ⟨j.1.val, j.2⟩))
      (q : ℤ) (slice.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩)) ⊆
        Finset.Ico (0 : ℤ) (S.value : ℤ) := by
  simpa only [ResidueBoxSlice.fiberParameterStride, ite_eq_left (hactive j)] using
    allocatedFiberActiveProgression_contained B U basis S slice hlen fixed hfixed j

include hlen hfixed hactive in
theorem allocatedFiberActiveContainedProgression_eq_common
    (v : ∀ j : ActiveInput,
      IntegerScalarCubeBox Empty (slice.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩))) :
    allocatedActiveContainedProgression B U basis S
      (fun j : ActiveInput => ResidueBoxSlice.fiberParameterStride
        (keep := keep) (q := q) (Sum.inr ⟨j.1.val, j.2⟩))
      (fun j : ActiveInput => slice.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩))
      (fun j : ActiveInput => slice.fiberParameterStart fixed (Sum.inr ⟨j.1.val, j.2⟩))
      (allocatedFiberActiveProgression_contained B U basis S slice hlen fixed hfixed) v =
    allocatedActiveContainedProgression B U basis S (fun _ => q)
      (fun j : ActiveInput => slice.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩))
      (fun j : ActiveInput => slice.fiberParameterStart fixed (Sum.inr ⟨j.1.val, j.2⟩))
      (allocatedFiberActiveProgression_common_contained B U basis S slice hlen fixed hfixed hactive) v := by
  funext j a
  apply Subtype.ext
  simp only [allocatedActiveContainedProgression, ResidueBoxSlice.fiberParameterStride,
    ite_eq_left (hactive j)]

theorem allocatedFiberPhysicalRoot_eq_raw
    (z : integerBox (Sum.elim (fun _ : G => S.value) sides)) :
    allocatedPhysicalCubeRoot B U basis S (fun _ => 0)
      (kernelZeroTupleFromSumIntegerBox B degree (fun _ : G => S.value) sides z)
      (principalZeroTupleFromSumIntegerBox B degree (fun _ : G => S.value) sides z) = z.val := by
  funext k
  cases k <;> simp only [allocatedPhysicalCubeRoot, Sum.elim_inl, Sum.elim_inr,
    kernelZeroTupleFromSumIntegerBox, principalZeroTupleFromSumIntegerBox, zero_add]

variable {X : Type*} [Fintype X]
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (base : X → ℤ) (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (box : X → ℕ) (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hkernelLength : ∀ g, 2 ≤ slice.length ⟨Sum.inl g, hkernel g⟩)
variable (hactiveLength : ∀ j : PrincipalTupleIndex
  (fun a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis S.value a} => B a.val)
  (fun a => layerSamplerDegree I n a.val),
  2 ≤ slice.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩))

theorem allocatedFiberSliceLaw_native_complexMean :
    (slice.fiberSliceLaw hlen fixed hfixed).complexMean (fun z =>
      W.eval box nativePoly (fun a => base a + integerPhysicalSite z.val integerFrame a)) =
    allocatedSlicedNativeEvalMean B U basis S W base integerFrame box nativePoly
      (fun j => slice.fiberParameterLength (Sum.inr j))
      (fun j => ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q) (Sum.inr j))
      (fun j => slice.fiberParameterStart fixed (Sum.inr j))
      (slice.fiberPrincipalParameter_inside hlen fixed hfixed)
      (fun j => slice.fiberParameterLength_pos hlen (Sum.inr j))
      (fun g => slice.length ⟨Sum.inl g, hkernel g⟩) hkernelLength
      (fun g => (slice.start ⟨Sum.inl g, hkernel g⟩ : ℤ)) q
      (slice.fiberKernelProgression_contained hkernel)
      (fun j : ActiveInput => slice.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩))
      (fun j : ActiveInput => slice.fiberParameterStart fixed (Sum.inr ⟨j.1.val, j.2⟩))
      hactiveLength
      (allocatedFiberActiveProgression_common_contained B U basis S slice hlen fixed hfixed hactive) := by
  have he := allocatedFiberSliceLaw_sliced_source_complexMean B U basis S
    slice hlen fixed hfixed hkernel (fun x y => W.eval box nativePoly (fun a => base a +
      integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y) integerFrame a))
  simp only [allocatedFiberPhysicalRoot_eq_raw] at he
  unfold allocatedSlicedNativeEvalMean
  refine he.trans ?_
  apply FiniteProbabilityWeights.complexMean_congr_support
  intro u _
  apply FiniteProbabilityWeights.complexMean_congr_support
  intro x _
  apply FiniteProbabilityWeights.complexMean_congr_support
  intro v _
  have hy := allocatedFiberActiveContainedProgression_eq_common B U basis S
    slice hlen fixed hfixed hactive v
  exact congrArg (fun y => W.eval box nativePoly (fun a => base a + integerPhysicalSite
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0)
        (fun g => containedProgressionCubeMap Empty S.value
          (slice.length ⟨Sum.inl g, hkernel g⟩) q (slice.start ⟨Sum.inl g, hkernel g⟩)
          S.positive (slice.fiberKernelProgression_contained hkernel g) (x g)) y) integerFrame a))
    (congrArg (principalAxisJoin short u) hy)

section ActualChild

variable {Hcut : ℕ} (hHcut : Hcut ≤ S.value)
variable (child : ResidueBoxSlice
  (fun k : {k : LayerSamplerVariables G I n B //
    Hcut ≤ Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k} =>
      Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val) q)
variable (hq : 0 < q) {cost : ℝ} (hlarge : 2 * Real.exp cost ≤ (S.value : ℝ))
variable (hfraction : ∀ k, Real.exp (-cost) *
  ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val : ℕ) : ℝ) ≤
    child.length k)

include hHcut hq hlarge hfraction in
theorem allocatedChildFiber_active_length (j : ActiveInput) :
    2 ≤ child.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩) := by
  let k := allocatedChildNonshortCoordinate B U basis S hHcut j.1 j.2.1 j.2.2
  change 2 ≤ child.fiberParameterLength k.val
  rw [child.fiberParameterLength_of_keep _ k.property]
  exact (allocatedChildSlice_nonshort_geometry B U basis S hHcut child hq hlarge hfraction
    j.1 j.2.1 j.2.2).1

variable (hchildlen : ∀ k, 0 < child.length k)
variable (fixedChild : {k : LayerSamplerVariables G I n B //
  ¬Hcut ≤ Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k} → ℤ)
variable (hfixedChild : ∀ k, 0 ≤ fixedChild k ∧ fixedChild k <
  ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val : ℕ) : ℤ))

theorem allocatedChildFiberSliceLaw_native_complexMean :
    let hk := fun g => (allocatedChildKernelCoordinate B U basis S hHcut g).property
    let ha := fun j : ActiveInput =>
      (allocatedChildNonshortCoordinate B U basis S hHcut j.1 j.2.1 j.2.2).property
    (child.fiberSliceLaw hchildlen fixedChild hfixedChild).complexMean (fun z =>
      W.eval box nativePoly (fun a => base a + integerPhysicalSite z.val integerFrame a)) =
    allocatedSlicedNativeEvalMean B U basis S W base integerFrame box nativePoly
      (fun j => child.fiberParameterLength (Sum.inr j))
      (fun j => ResidueBoxSlice.fiberParameterStride
        (keep := fun k : LayerSamplerVariables G I n B =>
          Hcut ≤ Sum.elim (fun _ : G => S.value) sides k) (q := q) (Sum.inr j))
      (fun j => child.fiberParameterStart fixedChild (Sum.inr j))
      (child.fiberPrincipalParameter_inside hchildlen fixedChild hfixedChild)
      (fun j => child.fiberParameterLength_pos hchildlen (Sum.inr j))
      (fun g => child.length ⟨Sum.inl g, hk g⟩)
      (fun g => (allocatedChildSlice_kernel_geometry B U basis S hHcut child hq hlarge hfraction g).1)
      (fun g => (child.start ⟨Sum.inl g, hk g⟩ : ℤ)) q
      (child.fiberKernelProgression_contained hk)
      (fun j : ActiveInput => child.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩))
      (fun j : ActiveInput => child.fiberParameterStart fixedChild (Sum.inr ⟨j.1.val, j.2⟩))
      (allocatedChildFiber_active_length B U basis S hHcut child hq hlarge hfraction)
      (allocatedFiberActiveProgression_common_contained B U basis S child hchildlen
        fixedChild hfixedChild ha) := by
  intro hk ha
  exact allocatedFiberSliceLaw_native_complexMean B U basis S child hchildlen
    fixedChild hfixedChild hk ha W base integerFrame box nativePoly
    (fun g => (allocatedChildSlice_kernel_geometry B U basis S hHcut child hq hlarge hfraction g).1)
    (allocatedChildFiber_active_length B U basis S hHcut child hq hlarge hfraction)

end ActualChild
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel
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
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ δslice δbase PpresBase : ℝ}
variable {s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ δslice}
variable {qnum : ActualFixedSpatialSlicedForecastNumerics s}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv
  (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ)
  physicalN τ δbase s.P s.Pbad PpresBase)
variable (input : ActualFixedSpatialDenseSliceInput s qnum)
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))

omit [Fintype Tsp] in
theorem toDenseSliceMember_nativeMean :
    (path.toDenseSliceMember input).slice.nativeMean s W originalpoly =
      (input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => W.eval physicalN (path.physicalPolynomial originalpoly)
          (fun a => path.base a + integerPhysicalSite z.val path.noise a)) := by
  let member := path.toDenseSliceMember input
  have hactiveLength (j : PrincipalTupleIndex
      (fun a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)) :
      2 ≤ input.box.fiberParameterLength (Sum.inr ⟨j.1.val,j.2⟩) :=
    member.slice.activeLength_two s.hδslice j.1 j.2
  exact (allocatedFiberSliceLaw_native_complexMean B U b S input.box input.length_pos
    input.fixed input.fixed_inside input.kernel_kept (fun j => input.active_kept j.1 j.2)
    W path.base path.noise physicalN (path.physicalPolynomial originalpoly)
    (fun g => (input.kernel_geometry g).1) hactiveLength).symm

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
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

namespace ActualFixedSpatialForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv physicalN τ δslice P Pbad Ppres}

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ δslice)
variable (num : ActualFixedSpatialSlicedForecastNumerics s)
variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv
  (allocatedPhysicalRootBudget B U b S (fun _ => 0)) (S.value : ℝ)
  physicalN τ δbase s.P s.Pbad PpresBase)
variable (input : ActualFixedSpatialDenseSliceInput s num)

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : ((path.toDenseSliceMember input).slice).path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {t δ ε η : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
variable (hδ : 0 < δ) (hδone : δ ≤ 1)
variable (hdense : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), δ * S.value ≤
    ((integerProgressionSupport (((path.toDenseSliceMember input).slice).principalStart ⟨a.val,p⟩) (((path.toDenseSliceMember input).slice).step : ℤ)
      (((path.toDenseSliceMember input).slice).principalLength ⟨a.val,p⟩)).card : ℝ))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ ((path.toDenseSliceMember input).slice).path.referenceModulus)
variable (hsizeG : ∀ g, q ≤ ((path.toDenseSliceMember input).slice).kernelLength g)
variable (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / ((path.toDenseSliceMember input).slice).kernelLength g) < 1)
variable (hsize : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), q ≤ ((path.toDenseSliceMember input).slice).principalLength ⟨a.val,p⟩)
variable (hsmall : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
    scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / ((path.toDenseSliceMember input).slice).principalLength ⟨a.val,p⟩) < 1)
variable (hε : 0 ≤ ε) (hmesh : (((path.toDenseSliceMember input).slice).step : ℝ) / S.value ≤ ε)
variable (hη : 0 < η)
variable (htail : |t| * polynomialMassC2Budget
  (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val))) m 1 ≤
  slicedPrincipalC2Tolerance
    (Fintype.card (Σ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val)))
    (Fintype.card {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}) m 1
    (unitProfilePrincipalLowerBound B) (δ / 2) s.L η)

variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : ((path.toDenseSliceMember input).slice).path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable {Pnative massLog capLog Edata Ptest : ℝ}
variable (data : ActualForecastData physicalN originalpoly Pnative massLog capLog Edata)
variable (hcenter : data.centerConstant = fun j => (((path.toDenseSliceMember input).slice).path.center j).val)
variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value ((∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ))) τ)
variable (hUniversal : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖((path.toDenseSliceMember input).slice).targetAt (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb poly hm s.κ u -
    ∑ i, data.coefficient i * (data.twists i).eval physicalN
      (fun j => subtractConstant (data.centerConstant j) (poly j)) u‖ ≤ Real.exp (-Edata))
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Eprec Rrank : ℝ} (hEprec : 0 ≤ Eprec)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) Eprec + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (cutoff : ℕ) (hcutoff : 0 < cutoff)
variable {δgrid : ℝ} (hδgrid : 0 ≤ δgrid) (hδgrid1 : δgrid ≤ 1)
variable (hgridmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) /
  forecastJointGridScale U b R S.value physicalN τ j ≤ δgrid)
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center ((path.toDenseSliceMember input).slice).path.center ((path.toDenseSliceMember input).slice).path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center ((path.toDenseSliceMember input).slice).path.base ((path.toDenseSliceMember input).slice).path.noise ≠ 0)
variable (hsampleAt : sampleFn ((path.toDenseSliceMember input).slice).path.noise = ((path.toDenseSliceMember input).slice).path.sample)
variable (hreadAt : readFn ((path.toDenseSliceMember input).slice).path.noise = ((path.toDenseSliceMember input).slice).path.read)

variable (hfinite : (integerBox physicalN).Nonempty)
variable (htarget : data.target = ((path.toDenseSliceMember input).slice).target (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb originalpoly hmem s.κ)

include hR hσ hdegree hξ hbox hframe ht hσbound hδ hδone hdense hperiod hcover hqN
  hsizeG hsmallG hsize hsmall hε hmesh hη htail ν hlattice hcompact hmargin htrimbase
  hcenter hκ hUniversal hPtest hLw hpw hcw hEprec hlarge hRrank hrank hcutoff hδgrid
  hδgrid1 hgridmesh hglobal hz hsampleAt hreadAt hfinite htarget in

theorem denseFiber_ambient_model_comparison :
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => W.eval physicalN (path.physicalPolynomial originalpoly)
          (fun a => path.base a + integerPhysicalSite z.val path.noise a)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN
          (fun j => subtractConstant (data.centerConstant j) (originalpoly j)) u.val * data.target u)‖ ≤
      ((path.toDenseSliceMember input).slice).comparisonError (Lip := Lip) (ξ := ξ) (t := t) (δ := δ) (ε := ε) (η := η) (q := q)
        (hδ := hδ) (o := o) (δnative := Real.exp (-Edata)) (M := Real.exp massLog)
        (Eprec := Eprec) (cutoff := cutoff) (δgrid := δgrid) := by
  have hc := ((path.toDenseSliceMember input).slice).native_ambient_model_comparison
    (s := s) (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := originalpoly)
    (hmem := hmem) (hdegree := hdegree) (ξ := ξ) (hξ := hξ) (hbox := hbox)
    (hframe := hframe) (ht := ht) (hσbound := hσbound) (hδ := hδ) (hδone := hδone)
    (hdense := hdense) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (hsizeG := hsizeG) (hsmallG := hsmallG) (hsize := hsize) (hsmall := hsmall)
    (hε := hε) (hmesh := hmesh) (hη := hη) (htail := htail)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (data := data) (hcenter := hcenter) (hκ := hκ) (hUniversal := hUniversal)
    (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (cutoff := cutoff) (hcutoff := hcutoff) (hδgrid := hδgrid) (hδgrid1 := hδgrid1)
    (hgridmesh := hgridmesh) (C := C) (hglobal := hglobal) (hz := hz)
    (hsampleAt := hsampleAt) (hreadAt := hreadAt) (hfinite := hfinite) (htarget := htarget)
  rw [path.toDenseSliceMember_nativeMean input W originalpoly] at hc
  exact hc

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable {qnum : ActualFixedSpatialSlicedForecastNumerics s}
variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ δbase s.P s.Pbad PpresBase)
variable (input : ActualFixedSpatialDenseSliceInput s qnum)
variable (hcost_match : input.cost = cost)

namespace ActualFixedSpatialForecastPath

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {V E Ptest : ℝ}
variable (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
  s.D (s.D + (s.slicedComparisonSourceLog Ptest) + 4) (cost + 1) (2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14) m))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ path.referenceModulus)
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable {Pnative massLog capLog Edata : ℝ}
variable (data : ActualForecastData physicalN originalpoly Pnative massLog capLog Edata)
variable (hcenter : data.centerConstant = fun j => (path.center j).val)
variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hUniversal : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖(path.toDenseSliceMember input).slice.targetAt (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb poly hm s.κ u -
    ∑ i, data.coefficient i * (data.twists i).eval physicalN
      (fun j => subtractConstant (data.centerConstant j) (poly j)) u‖ ≤ Real.exp (-Edata))
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Rrank : ℝ} (hEprec : 0 ≤ massLog + E + 8)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) (massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * Pnative + 3) + 1)) (massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center path.center path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center path.base path.noise ≠ 0)
variable (hsampleAt : sampleFn path.noise = path.sample)
variable (hreadAt : readFn path.noise = path.read)

variable (hfinite : (integerBox physicalN).Nonempty)
variable (htarget : data.target = (path.toDenseSliceMember input).slice.target (allocatedShortIntegerSelection U b S.value)
  s.hBactive o bW hb originalpoly hmem s.κ)
variable (hcost : 0 ≤ cost) (hE : 0 ≤ E)
variable (hτ1 : τ ≤ 1)
variable (hq : (q : ℝ) ≤ Real.exp V)
variable (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) V E ≤ S.value)
variable (hξsmall : ξ ≤ Real.exp (-(2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14)))
variable (hEdata : E + 8 ≤ Edata)
variable (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
  (Dmod + Fintype.card (Σ j, I j)) (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
  (E + 4) V s.Pτ) ≤ (physicalN i : ℝ))

include hR hσ hdegree hξ hbox hframe hσbound hperiod hcover hqN
  ν hlattice hcompact hmargin htrimbase hcenter hκ hUniversal hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hz hsampleAt hreadAt hfinite htarget
  hcost hE hτ1 hq hfloor hξsmall hEdata hNgrid hcost_match in

theorem denseFiber_ambient_model_precision :
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => W.eval physicalN (path.physicalPolynomial originalpoly)
          (fun a => path.base a + integerPhysicalSite z.val path.noise a)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN
          (fun j => subtractConstant (data.centerConstant j) (originalpoly j)) u.val * data.target u)‖ ≤
      Real.exp (-E) := by
  obtain ⟨hPu, hDsq, hAL, htest⟩ := s.slicedComparisonSourceLog_bounds Ptest
  have hLip := hLw.trans (Real.exp_le_exp.mpr htest)
  have hHP : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      ∀ p : B a.val × Fin (layerSamplerDegree I n a.val),
        Real.exp (-cost) * S.value ≤
          ((path.toDenseSliceMember input).slice.principalLength ⟨a.val,p⟩ : ℝ) := by
    intro a p
    change Real.exp (-cost) * S.value ≤
      (input.box.fiberParameterLength (Sum.inr ⟨a.val,p⟩) : ℝ)
    rw [input.box.fiberParameterLength_of_keep _ (input.active_kept a p)]
    simpa only [Sum.elim_inr, allocatedPrincipalSides_not_short B U b S a p, hcost_match]
      using input.dense ⟨Sum.inr ⟨a.val,p⟩, input.active_kept a p⟩
  have hHG : ∀ g, Real.exp (-cost) * S.value ≤
      ((path.toDenseSliceMember input).slice.kernelLength g : ℝ) := by
    intro g
    change Real.exp (-cost) * S.value ≤ (input.box.length ⟨Sum.inl g,input.kernel_kept g⟩ : ℝ)
    simpa only [Sum.elim_inl, hcost_match] using input.dense ⟨Sum.inl g,input.kernel_kept g⟩
  have hstep : ((path.toDenseSliceMember input).slice.step : ℝ) ≤ 2 * Real.exp cost := by
    change (input.step : ℝ) ≤ 2 * Real.exp cost
    simpa only [hcost_match] using input.step_le
  have hcomp := (path.toDenseSliceMember input).slice.native_ambient_model_precision
    (s := s) (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := originalpoly)
    (hmem := hmem) (hdegree := hdegree) (ξ := ξ) (hξ := hξ) (hbox := hbox) (hframe := hframe)
    (hσbound := hσbound) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (data := data) (hcenter := hcenter) (hκ := hκ) (hUniversal := hUniversal)
    (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt) (hreadAt := hreadAt)
    (hfinite := hfinite) (htarget := htarget) (hcost := hcost) (hPu := hPu) (hE := hE)
    (hDsq := hDsq) (hAL := hAL) (hτ1 := hτ1) (hLip := hLip) (hq := hq) (hfloor := hfloor)
    (hHP := hHP) (hHG := hHG) (hstep := hstep) (hξsmall := hξsmall) (hEdata := hEdata)
    (hNgrid := hNgrid)
  rw [path.toDenseSliceMember_nativeMean input W originalpoly] at hcomp
  exact hcomp

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable {qnum : ActualFixedSpatialSlicedForecastNumerics s}
variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ δbase s.P s.Pbad PpresBase)
variable (input : ActualFixedSpatialDenseSliceInput s qnum)
variable (hcost_match : input.cost = cost)

namespace ActualFixedSpatialForecastPath

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {V E Ptest : ℝ}
variable (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
  s.D (s.D + (s.slicedComparisonSourceLog Ptest) + 4) (cost + 1) (2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14) m))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ path.referenceModulus)
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable {latePnative lateMassLog lateCapLog lateEdata : ℝ}
variable (lateData : ActualForecastData physicalN originalpoly latePnative lateMassLog lateCapLog lateEdata)
variable (hLateCenter : lateData.centerConstant = fun j => (path.center j).val)
variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hUniversal : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (hm : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
  ‖(path.toDenseSliceMember input).slice.targetAt (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb poly hm s.κ u -
    ∑ i, lateData.coefficient i * (lateData.twists i).eval physicalN
      (fun j => subtractConstant (lateData.centerConstant j) (poly j)) u‖ ≤ Real.exp (-lateEdata))
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Rrank : ℝ} (hEprec : 0 ≤ lateMassLog + E + 8)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * latePnative + 3) + 1)) (lateMassLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * latePnative + 3) + 1)) (lateMassLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center path.center path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center path.base path.noise ≠ 0)
variable (hsampleAt : sampleFn path.noise = path.sample)
variable (hreadAt : readFn path.noise = path.read)

variable (hfinite : (integerBox physicalN).Nonempty)
variable (hLateTarget : lateData.target = (path.toDenseSliceMember input).slice.target (allocatedShortIntegerSelection U b S.value)
  s.hBactive o bW hb originalpoly hmem s.κ)
variable (hcost : 0 ≤ cost) (hE : 0 ≤ E)
variable (hτ1 : τ ≤ 1)
variable (hq : (q : ℝ) ≤ Real.exp V)
variable (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) V E ≤ S.value)
variable (hξsmall : ξ ≤ Real.exp (-(2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14)))
variable (hEdata : E + 8 ≤ lateEdata)
variable (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
  (Dmod + Fintype.card (Σ j, I j)) (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
  (E + 4) V s.Pτ) ≤ (physicalN i : ℝ))

variable {earlyPnative earlyMassLog earlyCapLog earlyEdata : ℝ}
variable (earlyData : ActualForecastData physicalN originalpoly
  earlyPnative earlyMassLog earlyCapLog earlyEdata)
variable (hEarlyCenter : earlyData.centerConstant = fun j => (path.center j).val)
variable (hEarlyTarget : earlyData.target =
  (path.toDenseSliceMember input).slice.target (allocatedShortIntegerSelection U b S.value)
    s.hBactive o bW hb originalpoly hmem s.κ)

include hR hσ hdegree hξ hbox hframe hσbound hperiod hcover hqN
  ν hlattice hcompact hmargin htrimbase hLateCenter hκ hUniversal hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hz hsampleAt hreadAt hfinite hLateTarget
  hcost hE hτ1 hq hfloor hξsmall hEdata hNgrid hcost_match hEarlyCenter hEarlyTarget in

theorem denseFiber_ambient_early_model_precision :
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => W.eval physicalN (path.physicalPolynomial originalpoly)
          (fun a => path.base a + integerPhysicalSite z.val path.noise a)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN
          (fun j => subtractConstant (earlyData.centerConstant j) (originalpoly j)) u.val *
            earlyData.target u)‖ ≤ Real.exp (-E) := by
  have hc := denseFiber_ambient_model_precision
    (s := s) (path := path) (input := input) (hcost_match := hcost_match)
    (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := originalpoly)
    (hmem := hmem) (hdegree := hdegree) (ξ := ξ) (hξ := hξ) (hbox := hbox) (hframe := hframe)
    (hσbound := hσbound) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (data := lateData) (hcenter := hLateCenter) (hκ := hκ) (hUniversal := hUniversal)
    (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt) (hreadAt := hreadAt)
    (hfinite := hfinite) (htarget := hLateTarget) (hcost := hcost) (hE := hE)
    (hτ1 := hτ1) (hq := hq) (hfloor := hfloor) (hξsmall := hξsmall)
    (hEdata := hEdata) (hNgrid := hNgrid)
  have hcenterEq : lateData.centerConstant = earlyData.centerConstant :=
    hLateCenter.trans hEarlyCenter.symm
  have htargetEq : lateData.target = earlyData.target := hLateTarget.trans hEarlyTarget.symm
  simpa only [hcenterEq, htargetEq] using hc

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable {qnum : ActualFixedSpatialSlicedForecastNumerics s}
variable (qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
variable (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ δbase s.P s.Pbad PpresBase)
variable (input : ActualFixedSpatialDenseSliceInput s qnum)
variable (hcost_match : input.cost = cost)

namespace ActualFixedSpatialForecastPath

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {V E Ptest : ℝ}
variable (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
  s.D (s.D + (s.slicedComparisonSourceLog Ptest) + 4) (cost + 1) (2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14) m))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ path.referenceModulus)
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Rrank : ℝ} (hEprec : 0 ≤ qLate.massLog + E + 8)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center path.center path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center path.base path.noise ≠ 0)
variable (hsampleAt : sampleFn path.noise = path.sample)
variable (hreadAt : readFn path.noise = path.read)

variable (hfinite : (integerBox physicalN).Nonempty)
variable (hcost : 0 ≤ cost) (hE : 0 ≤ E)
variable (hτ1 : τ ≤ 1)
variable (hq : (q : ℝ) ≤ Real.exp V)
variable (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) V E ≤ S.value)
variable (hξsmall : ξ ≤ Real.exp (-(2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14)))
variable (hEdata : E + 8 ≤ qLate.E)
variable (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
  (Dmod + Fintype.card (Σ j, I j)) (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
  (E + 4) V s.Pτ) ≤ (physicalN i : ℝ))

variable {earlyPnative earlyMassLog earlyCapLog earlyEdata : ℝ}
variable (earlyData : ActualForecastData physicalN originalpoly
  earlyPnative earlyMassLog earlyCapLog earlyEdata)
variable (hEarlyCenter : earlyData.centerConstant = fun j => (path.center j).val)
variable (hEarlyTarget : earlyData.target =
  (path.toDenseSliceMember input).slice.target (allocatedShortIntegerSelection U b S.value)
    s.hBactive o bW hb originalpoly hmem s.κ)

include hR hσ hdegree hξ hbox hframe hσbound hperiod hcover hqN
  ν hlattice hcompact hmargin htrimbase hκ hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hz hsampleAt hreadAt hfinite
  hcost hE hτ1 hq hfloor hξsmall hEdata hNgrid hcost_match hEarlyCenter hEarlyTarget hδlate hHlate hvlate hTaillate in

theorem denseFiber_ambient_constructed_late_precision :
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => W.eval physicalN (path.physicalPolynomial originalpoly)
          (fun a => path.base a + integerPhysicalSite z.val path.noise a)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN
          (fun j => subtractConstant (earlyData.centerConstant j) (originalpoly j)) u.val *
            earlyData.target u)‖ ≤ Real.exp (-E) := by
  obtain ⟨lateData, hLateTarget, hLateCenter, hUniversal⟩ :=
    exists_actualSlicedForecast_late_data s qnum qLate o bW hb originalpoly hmem
      (path.toDenseSliceMember input) hδlate hHlate hvlate hTaillate
  exact denseFiber_ambient_early_model_precision
    (s := s) (path := path) (input := input) (hcost_match := hcost_match)
    (hb := hb) (o := o) (bW := bW) (W := W) (originalpoly := originalpoly)
    (hmem := hmem) (hdegree := hdegree) (ξ := ξ) (hξ := hξ) (hbox := hbox) (hframe := hframe)
    (hσbound := hσbound) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (lateData := lateData) (hLateCenter := hLateCenter) (hκ := hκ) (hUniversal := hUniversal)
    (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt) (hreadAt := hreadAt)
    (hfinite := hfinite) (hLateTarget := hLateTarget) (hcost := hcost) (hE := hE)
    (hτ1 := hτ1) (hq := hq) (hfloor := hfloor) (hξsmall := hξsmall)
    (hEdata := hEdata) (hNgrid := hNgrid)
    (earlyData := earlyData) (hEarlyCenter := hEarlyCenter) (hEarlyTarget := hEarlyTarget)

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable {qnum : ActualFixedSpatialSlicedForecastNumerics s}
variable (qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
variable (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ δbase s.P s.Pbad PpresBase)
variable (input : ActualFixedSpatialDenseSliceInput s qnum)
variable (hcost_match : input.cost = cost)

namespace ActualFixedSpatialForecastPath

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {V E Ptest : ℝ}
variable (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
  s.D (s.D + (s.slicedComparisonSourceLog Ptest) + 4) (cost + 1) (2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14) m))
variable (q : ℕ) [NeZero q]
variable (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
variable (hqN : q ∣ path.referenceModulus)
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Rrank : ℝ} (hEprec : 0 ≤ qLate.massLog + E + 8)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center path.center path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center path.base path.noise ≠ 0)
variable (hsampleAt : sampleFn path.noise = path.sample)
variable (hreadAt : readFn path.noise = path.read)

variable (hfinite : (integerBox physicalN).Nonempty)
variable (hcost : 0 ≤ cost) (hE : 0 ≤ E)
variable (hτ1 : τ ≤ 1)
variable (hq : (q : ℝ) ≤ Real.exp V)
variable (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) V E ≤ S.value)
variable (hξsmall : ξ ≤ Real.exp (-(2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14)))
variable (hEdata : E + 8 ≤ qLate.E)
variable (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
  (Dmod + Fintype.card (Σ j, I j)) (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
  (E + 4) V s.Pτ) ≤ (physicalN i : ℝ))

variable {earlyPnative earlyMassLog earlyCapLog earlyEdata : ℝ}
variable (earlyData : ActualForecastData physicalN originalpoly
  earlyPnative earlyMassLog earlyCapLog earlyEdata)
variable (hEarlyCenter : earlyData.centerConstant = fun j => (path.center j).val)
variable (hEarlyTarget : earlyData.target =
  (path.toDenseSliceMember input).slice.target (allocatedShortIntegerSelection U b S.value)
    s.hBactive o bW hb originalpoly hmem s.κ)

include hR hσ hdegree hξ hbox hframe hσbound hperiod hcover hqN
  ν hlattice hcompact hmargin htrimbase hκ hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hz hsampleAt hreadAt hfinite
  hcost hE hτ1 hq hfloor hξsmall hEdata hNgrid hcost_match hEarlyCenter hEarlyTarget hδlate hHlate hvlate hTaillate in

theorem denseFiber_ambient_original_twist_precision :
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => W.eval physicalN originalpoly
          (fun a => path.base a + integerPhysicalSite z.val path.noise a)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN originalpoly u.val * earlyData.target u)‖ ≤ Real.exp (-E) := by
  have hc := denseFiber_ambient_constructed_late_precision
    (s := s) (qLate := qLate) (hδlate := hδlate) (hHlate := hHlate)
    (hvlate := hvlate) (hTaillate := hTaillate)
    (path := path) (input := input) (hcost_match := hcost_match)
    (hb := hb) (o := o) (bW := bW)
    (W := W.shiftConstant (fun j => -(path.center j).val))
    (originalpoly := originalpoly) (hmem := hmem) (hdegree := hdegree)
    (ξ := ξ) (hξ := hξ) (hbox := hbox) (hframe := hframe)
    (hσbound := hσbound) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (hκ := hκ) (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt) (hreadAt := hreadAt)
    (hfinite := hfinite) (hcost := hcost) (hE := hE) (hτ1 := hτ1) (hq := hq)
    (hfloor := hfloor) (hξsmall := hξsmall) (hEdata := hEdata) (hNgrid := hNgrid)
    (earlyData := earlyData) (hEarlyCenter := hEarlyCenter) (hEarlyTarget := hEarlyTarget)
  simpa only [NormalizedPolynomialTwist.eval_shiftConstant, physicalPolynomial,
    hEarlyCenter, subtractConstant_neg_cancel] using hc

include hR hσ hdegree hξ hbox hframe hσbound hperiod hcover hqN
  ν hlattice hcompact hmargin htrimbase hκ hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hz hsampleAt hreadAt hfinite
  hcost hE hτ1 hq hfloor hξsmall hEdata hNgrid hcost_match hEarlyCenter hEarlyTarget hδlate hHlate hvlate hTaillate in

theorem denseFiber_ambient_original_star_twist_precision :
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => star (W.eval physicalN originalpoly
          (fun a => path.base a + integerPhysicalSite z.val path.noise a))) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => star (W.eval physicalN originalpoly u.val) * earlyData.target u)‖ ≤ Real.exp (-E) := by
  have hc := denseFiber_ambient_original_twist_precision
    (s := s) (qLate := qLate) (hδlate := hδlate) (hHlate := hHlate)
    (hvlate := hvlate) (hTaillate := hTaillate)
    (path := path) (input := input) (hcost_match := hcost_match)
    (hb := hb) (o := o) (bW := bW)
    (W := W)
    (originalpoly := originalpoly) (hmem := hmem) (hdegree := hdegree)
    (ξ := ξ) (hξ := hξ) (hbox := hbox) (hframe := hframe)
    (hσbound := hσbound) (q := q) (hperiod := hperiod) (hcover := hcover) (hqN := hqN)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (hκ := hκ) (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt) (hreadAt := hreadAt)
    (hfinite := hfinite) (hcost := hcost) (hE := hE) (hτ1 := hτ1) (hq := hq)
    (hfloor := hfloor) (hξsmall := hξsmall) (hEdata := hEdata) (hNgrid := hNgrid)
    (earlyData := earlyData) (hEarlyCenter := hEarlyCenter) (hEarlyTarget := hEarlyTarget)
  have htarget (u : integerBox physicalN) : star (earlyData.target u) = earlyData.target u := by
    rw [hEarlyTarget]
    exact (path.toDenseSliceMember input).slice.target_star
      (allocatedShortIntegerSelection U b S.value) s.hBactive o bW hb s.κ originalpoly hmem u
  rw [FiniteProbabilityWeights.complexMean_star]
  have hmean :
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => star (W.eval physicalN originalpoly u.val) * earlyData.target u) =
      star ((FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN originalpoly u.val * earlyData.target u)) := by
    rw [← FiniteProbabilityWeights.complexMean_star]
    congr 1
    funext u
    rw [star_mul, htarget]
    exact mul_comm _ _
  rw [hmean, ← star_sub, norm_star]
  exact hc

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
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
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {physicalN : X → ℕ} {τ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod (allocatedShortIntegerSelection U b S.value) τ (Real.exp (-cost) / 2))
variable {qnum : ActualFixedSpatialSlicedForecastNumerics s}
variable (qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
variable (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
variable {δbase PpresBase : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv (allocatedPhysicalRootBudget B U b S (fun _ => 0))
  (S.value : ℝ) physicalN τ δbase s.P s.Pbad PpresBase)
variable (input : ActualFixedSpatialDenseSliceInput s qnum)
variable (hcost_match : input.cost = cost)

namespace ActualFixedSpatialForecastPath

variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
variable (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (originalpoly j))
variable (ξ : ℝ) (hξ : 0 < ξ)
variable (hbox : ∀ x, 0 < physicalN x)
variable (hframe : path.noise ∈ rectangularWeightIndices 0
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ physicalN) 1)
variable {E Ptest : ℝ}
variable (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
  s.D (s.D + (s.slicedComparisonSourceLog Ptest) + 4) (cost + 1) (2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14) m))
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
variable (htrimbase : path.base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))

variable (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) U b R S.value (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection U b S.value) a).1) ((allocatedShortIntegerSelection U b S.value) a).2 : ℝ)) τ)
variable (hPtest : 0 ≤ Ptest) (hLw : (Lip : ℝ) ≤ Real.exp Ptest)
variable (hpw : periodCap ≤ Real.exp Ptest) (hcw : coverCap ≤ Real.exp Ptest)
variable {Rrank : ℝ} (hEprec : 0 ≤ qLate.massLog + E + 8)
variable (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
variable (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1)) (qLate.massLog + E + 8) + nativeForecastAmbientExponent m) ^
  nativeForecastAmbientExponent m) ≤ Rrank)
variable (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
  Rrank (U j) (originalpoly j))
variable (C : ℝ)
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
variable {sampleFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n}
variable {readFn : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
  AllocatedActualCoefficientIndex G X I Eout n B → ℤ}
variable (hglobal : AllocatedCenteredRecoveredSampleReadAt B U bW b hb o S hR hσ
  originalpoly hmem (allocatedShortAxis (I := I) U b S.value) spatial kernel block C
  center path.center path.base sampleFn readFn)
variable (hz : allocatedCenteredJointDensity B U b hb o hR hσ S originalpoly hmem
  center path.base path.noise ≠ 0)
variable (hsampleAt : sampleFn path.noise = path.sample)
variable (hreadAt : readFn path.noise = path.read)

variable (hfinite : (integerBox physicalN).Nonempty)
variable (hcost : 0 ≤ cost) (hE : 0 ≤ E)
variable (hτ1 : τ ≤ 1)
variable (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) (2 * Ptest) E ≤ S.value)
variable (hξsmall : ξ ≤ Real.exp (-(2 * (s.slicedComparisonSourceLog Ptest) + (E + 4) + 14)))
variable (hEdata : E + 8 ≤ qLate.E)
variable (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
  (Dmod + Fintype.card (Σ j, I j)) (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
  (E + 4) (2 * Ptest) s.Pτ) ≤ (physicalN i : ℝ))

variable {earlyPnative earlyMassLog earlyCapLog earlyEdata : ℝ}
variable (earlyData : ActualForecastData physicalN originalpoly
  earlyPnative earlyMassLog earlyCapLog earlyEdata)
variable (hEarlyCenter : earlyData.centerConstant = fun j => (path.center j).val)
variable (hEarlyTarget : earlyData.target =
  (path.toDenseSliceMember input).slice.target (allocatedShortIntegerSelection U b S.value)
    s.hBactive o bW hb originalpoly hmem s.κ)

variable (hprimes : path.primes = boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊)
variable (hexponent : path.exponent = fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)

include hR hσ hdegree hξ hbox hframe hσbound
  ν hlattice hcompact hmargin htrimbase hκ hPtest hLw hpw hcw
  hEprec hlarge hRrank hrank hglobal hz hsampleAt hreadAt hfinite
  hcost hE hτ1 hfloor hξsmall hEdata hNgrid hcost_match hEarlyCenter hEarlyTarget
  hδlate hHlate hvlate hTaillate hprimes hexponent in

theorem denseFiber_ambient_bounded_original_twist_precision :
    ‖(input.box.fiberSliceLaw input.length_pos input.fixed input.fixed_inside).complexMean
        (fun z => W.eval physicalN originalpoly
          (fun a => path.base a + integerPhysicalSite z.val path.noise a)) -
      (FiniteProbabilityWeights.uniformFinset (integerBox physicalN) hfinite).complexMean
        (fun u => W.eval physicalN originalpoly u.val * earlyData.target u)‖ ≤ Real.exp (-E) := by
  let q := W.modulus * W.cover
  have hqpos : 0 < q := Nat.mul_pos W.modulus_pos W.cover_pos
  let : NeZero q := ⟨hqpos.ne'⟩
  have hq : (q : ℝ) ≤ Real.exp (2 * Ptest) := by
    calc
      (q : ℝ) = (W.modulus : ℝ) * (W.cover : ℝ) := Nat.cast_mul _ _
      _ ≤ Real.exp Ptest * Real.exp Ptest := mul_le_mul
        (W.modulus_bound.trans hpw) (W.cover_bound.trans hcw)
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * Ptest) := by rw [← Real.exp_add]; congr 1; ring
  have hqNat : q ≤ ⌈Real.exp (2 * Ptest)⌉₊ := by
    exact_mod_cast hq.trans (Nat.le_ceil _)
  have hqN : q ∣ path.referenceModulus :=
    path.dvd_referenceModulus_of_le_bound _ hprimes hexponent hqpos hqNat
  exact denseFiber_ambient_original_twist_precision
    (s := s) (qLate := qLate) (hδlate := hδlate) (hHlate := hHlate)
    (hvlate := hvlate) (hTaillate := hTaillate)
    (path := path) (input := input) (hcost_match := hcost_match)
    (hb := hb) (o := o) (bW := bW) (W := W)
    (originalpoly := originalpoly) (hmem := hmem) (hdegree := hdegree)
    (ξ := ξ) (hξ := hξ) (hbox := hbox) (hframe := hframe)
    (hσbound := hσbound) (q := q)
    (hperiod := Nat.dvd_mul_right _ _) (hcover := Nat.dvd_mul_left _ _) (hqN := hqN)
    (ν := ν) (hmargin := hmargin) (htrimbase := htrimbase)
    (hκ := hκ) (hPtest := hPtest) (hLw := hLw) (hpw := hpw) (hcw := hcw)
    (hEprec := hEprec) (hlarge := hlarge) (hRrank := hRrank) (hrank := hrank)
    (C := C) (hglobal := hglobal) (hz := hz) (hsampleAt := hsampleAt) (hreadAt := hreadAt)
    (hfinite := hfinite) (hcost := hcost) (hE := hE) (hτ1 := hτ1) (hq := hq)
    (hfloor := hfloor) (hξsmall := hξsmall) (hEdata := hEdata) (hNgrid := hNgrid)
    (earlyData := earlyData) (hEarlyCenter := hEarlyCenter) (hEarlyTarget := hEarlyTarget)

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalCandidateShearBufferedScore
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

namespace AllocatedExternalCandidateProblem.Conclusion

variable {A} {Y M : Type*} [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    (patch : PolynomialPatch Y s d) [Fintype (PolynomialShearIndex patch.weight)]
    {Fmark : NilpotentLieFiltration M t}
    {φ : PolynomialShearLieAlgebra patch.weight ℚ →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    {cost massThreshold scoreThreshold outputCost outputMass outputScore : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le) Fmark φ marked
      (fun _ z => (patch.shearObservable z : ℂ)) (fun x => ((f x - lam : ℝ) : ℂ))
      cost massThreshold scoreThreshold}
    (out : P.Conclusion outputCost outputMass outputScore)

theorem siteLaw_shear_buffered_score
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    {tagCount : ℕ} (e : Fin tagCount ≃ Σ j, J j) (z : out.retained) :
    outputScore ≤ (out.siteLaw z).mean (fun site =>
      bufferedScalarScore (majorPhasePlateauKernel tagCount)
        (fullTaggedBufferedCoordinates e poly (fun j => (P.centerLift j).val))
        (fun x lifts => (patch.ofTaggedWeightedShearOrbit e out.ambient).value
          (Sum.elim (fun i => (x i : ℝ)) (fun i => (lifts i : ℝ))))
        f lam (A.physical z.val site)) := by
  rw [patch.ofTaggedWeightedShearOrbit_plateauMean_eq_score e poly
    (fun j => (P.centerLift j).val) out.ambient (out.siteLaw z)
    (A.physical z.val) f lam
    (out.siteLaw_fullTaggedBufferedCoordinates_close hσ1 H hH hchart hsmall hp e z)]
  exact out.siteLaw_score hσ1 H hH hchart hsmall hp z

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateSpatialNativeBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def spatialNativeVerticalParameter (pNative pLocal r : ℝ) : ℝ :=
  max pNative 0 + pLocal + r + 1

def spatialNativeFactorParameter (p pNative pLocal r : ℝ) : ℝ :=
  max p (r + verticalDecompositionBudget (spatialNativeVerticalParameter pNative pLocal r) + 2)

theorem spatialNativeVerticalFactorBounds (p pNative pLocal r : ℝ)
    (hlocal : 0 ≤ pLocal) (hr : 0 ≤ r) :
    0 ≤ spatialNativeVerticalParameter pNative pLocal r ∧
    pNative ≤ spatialNativeVerticalParameter pNative pLocal r ∧
    pLocal + r + 1 ≤ spatialNativeVerticalParameter pNative pLocal r ∧
    p ≤ spatialNativeFactorParameter p pNative pLocal r ∧
    0 ≤ spatialNativeFactorParameter p pNative pLocal r ∧
    verticalDecompositionBudget (spatialNativeVerticalParameter pNative pLocal r) ≤
      spatialNativeFactorParameter p pNative pLocal r ∧
    r + verticalDecompositionBudget (spatialNativeVerticalParameter pNative pLocal r) + 2 ≤
      spatialNativeFactorParameter p pNative pLocal r := by
  have hmax0 : 0 ≤ max pNative 0 := le_max_right _ _
  have hmax : pNative ≤ max pNative 0 := le_max_left _ _
  have hvertical : 0 ≤ spatialNativeVerticalParameter pNative pLocal r := by
    unfold spatialNativeVerticalParameter
    linarith only [hmax0, hlocal, hr]
  have hdecomp := verticalDecompositionBudget_nonneg hvertical
  have hright : r + verticalDecompositionBudget
      (spatialNativeVerticalParameter pNative pLocal r) + 2 ≤
        spatialNativeFactorParameter p pNative pLocal r := le_max_right _ _
  refine ⟨hvertical, ?_, ?_, le_max_left _ _, ?_, ?_, hright⟩
  · unfold spatialNativeVerticalParameter
    linarith only [hmax, hlocal, hr]
  · unfold spatialNativeVerticalParameter
    linarith only [hmax0]
  · exact (by linarith only [hr, hdecomp] :
      0 ≤ r + verticalDecompositionBudget
        (spatialNativeVerticalParameter pNative pLocal r) + 2).trans hright
  · exact (by linarith only [hr] :
      verticalDecompositionBudget (spatialNativeVerticalParameter pNative pLocal r) ≤
        r + verticalDecompositionBudget
          (spatialNativeVerticalParameter pNative pLocal r) + 2).trans hright

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {X : Type*} (J : Fin m → Type*)

noncomputable def fullTaggedSpatialIntegerChart (x : X) : MvPolynomial (X ⊕ (Σ j, J j)) ℤ :=
  MvPolynomial.X (Sum.inl x)

theorem fullTaggedSpatialIntegerChart_support (x : X) :
    integerSampledRealChart (fullTaggedSpatialIntegerChart (X := X) J) x ∈
      weightedSupportLE (fullTaggedVariableWeight J) 1 := by
  change MvPolynomial.map (Int.castRingHom ℝ) (MvPolynomial.X (Sum.inl x)) ∈ _
  rw [MvPolynomial.map_X]
  exact weightedSupportLE_X (fullTaggedVariableWeight J) (Sum.inl x)

end Erdos3.VectorPolynomial

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open VectorPolynomial
open scoped TensorProduct

variable {m : ℕ} {X L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d}
    (Q : D.Niltest (fun _ : X => 1)) (J : Fin m → Type*)

noncomputable def fullTaggedSpatial : D.Niltest (fullTaggedVariableWeight (X := X) J) :=
  Q.integerChartPullback (fullTaggedVariableWeight J) (fullTaggedSpatialIntegerChart J)
    (fullTaggedSpatialIntegerChart_support J)

@[simp] theorem fullTaggedSpatial_eval (u : X ⊕ (Σ j, J j) → ℤ) :
    (Q.fullTaggedSpatial J).eval u = Q.eval (fun x => u (Sum.inl x)) := by
  rw [fullTaggedSpatial, integerChartPullback_eval]
  simp only [fullTaggedSpatialIntegerChart, MvPolynomial.eval_X]

@[simp] theorem fullTaggedSpatial_eval_physical
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (u : X → ℤ) :
    (Q.fullTaggedSpatial J).eval (fullTaggedPhysicalIntegerPoint J poly c u) = Q.eval u := by
  rw [fullTaggedSpatial_eval]
  rfl

@[simp] theorem fullTaggedSpatial_normBound :
    (Q.fullTaggedSpatial J).normBound = Q.normBound := rfl

@[simp] theorem fullTaggedSpatial_complexity (p : ℝ) :
    (Q.fullTaggedSpatial J).ComplexityLE p ↔ Q.ComplexityLE p := Iff.rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

namespace Erdos3.NativeSampleModel

open VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

variable {m s : ℕ} {X T : Type*} {p : ℝ}
    {sample : T → X → ℤ} {f : T → ℂ}
    (Q : NativeSampleModel (fun _ : X => 1) s p sample f)
    (J : Fin m → Type*) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))

noncomputable def fullTaggedSpatial (c : ∀ j, J j → ℝ) :
    NativeSampleModel (fullTaggedVariableWeight J) s p
      (fun t => fullTaggedPhysicalIntegerPoint J poly c (sample t)) f where
  L := Q.L
  dim := Q.dim
  model := Q.model
  test := Q.test.fullTaggedSpatial J
  norm := Q.norm
  complexity := Q.complexity
  eval t := by
    rw [RationalFilteredNilmanifold.Niltest.fullTaggedSpatial_eval_physical]
    exact Q.eval t

theorem fullTaggedSpatial_test_independent (c c' : ∀ j, J j → ℝ) :
    (Q.fullTaggedSpatial J poly c).test = (Q.fullTaggedSpatial J poly c').test := rfl

theorem fullTaggedSpatial_orbit_independent (c c' : ∀ j, J j → ℝ) :
    (Q.fullTaggedSpatial J poly c).test.orbit =
      (Q.fullTaggedSpatial J poly c').test.orbit := rfl

end Erdos3.NativeSampleModel

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators Classical

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

theorem exists_spatialNative_slice_tagged_vertical_partners
    {Ω Pivot K X T LG : Type*} [Fintype Ω] [Fintype Pivot] [Fintype K] [DecidableEq K]
    [LieRing LG] [LieAlgebra ℚ LG]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {m s d : ℕ} (J : Fin m → Type*)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (D : RationalFilteredNilmanifold LG s d)
    {pNative : ℝ} (sample : T → X → ℤ)
    (nativeValue : Pivot → T → ℂ)
    (native : ∀ j, NativeSampleModel (fun _ : X => 1) s pNative sample (nativeValue j))
    (P : Ω → Pivot → D.Niltest (fun _ : K => 1))
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    {N : K → ℕ} (stride : Ω → Pivot → ℕ)
    (S : ∀ a j, ResidueBoxSlice N (stride a j))
    (hstride : ∀ a ∈ H, ∀ j, 0 < stride a j)
    (hlen : ∀ a j i, 0 < (S a j).length i)
    (physical : Ω → integerBox N → T)
    (center : Ω → ∀ j, J j → ℝ)
    (twist : Ω → Pivot → integerBox N → ℂ)
    {pLocal r q : ℝ} (hpLocal : 0 ≤ pLocal) (hr : 0 ≤ r) (hpq : pNative ≤ q)
    (hprecision : pLocal + r + 1 ≤ q)
    (hP : ∀ a ∈ H, ∀ j, (P a j).ComplexityLE pLocal)
    (htwist : ∀ a ∈ H, ∀ j t, ‖twist a j t‖ ≤ 1)
    (hcorr : ∀ a ∈ H, ∀ j, Real.exp (-r) ≤
      ‖((S a j).fullSliceLaw (hlen a j)).complexMean (fun t =>
        (star (twist a j t) * nativeValue j (physical a t)) * (P a j).eval t.val)‖) :
    ∃ (freq : ∀ j, (native j).L →ₗ[ℚ] ℚ)
      (V : ∀ j, (native j).model.Niltest (fullTaggedVariableWeight (X := X) J))
      (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      Real.exp (-verticalDecompositionBudget q * Fintype.card Pivot) * outer.mass H ≤
        outer.mass retained ∧
      (∀ j, (V j).orbit = ((native j).test.fullTaggedSpatial J).orbit ∧
        (V j).ComplexityLE pNative ∧ (V j).normBound ≤ 1) ∧
      (∀ j i, rationalLogHeight (freq j ((native j).model.basis i)) ≤
        verticalDecompositionBudget q) ∧
      (∀ j z, z ∈ (native j).model.filtration.realification.subgroup s → ∀ x,
        (V j).observable (z • x) = character
          ((realifyFunctional (freq j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x) ∧
      ∀ a ∈ retained, ∀ j,
        Real.exp (-r) / (2 * Real.exp (verticalDecompositionBudget q)) ≤
          ‖((S a j).fullSliceLaw (hlen a j)).complexMean (fun t =>
            star (twist a j t) * ((P a j).eval t.val *
              (V j).eval (fullTaggedPhysicalIntegerPoint J poly (center a)
                (sample (physical a t)))))‖ := by
  have hnativeCorr (a : Ω) (ha : a ∈ H) (j : Pivot) :
      Real.exp (-r) ≤ ‖((S a j).fullSliceLaw (hlen a j)).complexMean (fun t =>
        ((P a j).eval t.val * star (twist a j t)) *
          (native j).test.eval (sample (physical a t)))‖ := by
    convert hcorr a ha j using 2
    congr 1
    funext t
    rw [(native j).eval]
    ring
  obtain ⟨freq, V, retained, hsub, hpos, hmass, hcert, hheight, hvert, _hint,
      _hpres, hselected⟩ := exists_sliceLaw_localPivot_weighted_native_vertical_partners
    (fun j => (native j).model) (fun _ _ => D) (fun j => (native j).test) P
    outer H hH stride S hstride hlen (fun a t => sample (physical a t)) (fun _ _ t => t.val)
    (fun a j t => star (twist a j t)) hpLocal hr hpq hprecision
    (fun j => (native j).complexity) (fun j => by exact_mod_cast (native j).norm)
    hP (fun a ha j t => by simpa only [norm_star] using htwist a ha j t) hnativeCorr
  refine ⟨freq, (fun j => (V j).fullTaggedSpatial J), retained,
    hsub, hpos, hmass, ?_, hheight, hvert, ?_⟩
  · intro j
    refine ⟨?_, (hcert j).1, ?_⟩
    · simp only [Niltest.fullTaggedSpatial, Niltest.integerChartPullback,
        Niltest.withOrbit, (hcert j).2.1]
    · exact_mod_cast (hcert j).2.2.2.2
  · intro a ha j
    convert hselected a ha j using 2
    congr 1
    funext t
    rw [Niltest.fullTaggedSpatial_eval_physical]
    ring

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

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

structure AllocatedExternalCandidateSpatialNativeFamily
    (Deck : Fin m → Type*) (Ω Pivot : Type*) [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ}
    (D : RationalFilteredNilmanifold LG s d₀)
    (Fmark : NilpotentLieFiltration LM t) (φ : LG →ₗ⁅ℚ⁆ LM)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (keep : LayerSamplerVariables G I n B → Prop)
    (cost p pLocal pNative r periodCap coverCap : ℝ) (Lip : ℝ≥0) where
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
  nativeValue : Pivot → integerBox N → ℂ
  native : ∀ j, NativeSampleModel (fun _ : X => 1) s pNative
    (fun x : integerBox N => x.val) (nativeValue j)
  twist : Ω → Pivot → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip
  hp : 0 ≤ p
  hpLocal : 0 ≤ pLocal
  hr : 0 ≤ r
  hcost : cost ≤ p
  hlocal : pLocal ≤ p
  hnative : pNative ≤ p
  hperiod : ∀ a j, (((twist a j).modulus * (twist a j).cover : ℕ) : ℝ) ≤ Real.exp p
  hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
    ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p
  hV : ∀ a j, (reference a j).ComplexityLE pLocal
  η : Pivot → LG →ₗ[ℚ] ℚ
  hηheight : ∀ j i, rationalLogHeight (η j (D.basis i)) ≤ p
  hη : ∀ a j z, z ∈ D.filtration.realification.subgroup s → ∀ x,
    (reference a j).observable (z • x) = CircleFourier.character
      ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * (reference a j).observable x
  hK : (Fintype.card {i // keep i} : ℝ) ≤ p

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {A} {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

def chart (a : Ω) : AllocatedExternalLocalChart (E := Deck) A cost :=
  (F.sourceChart a).withKeep keep (F.keep_eq a)

def candidate (a : Ω) : AllocatedExternalLocalCandidate (F.chart a) D Fmark φ marked :=
  (F.sourceCandidate a).withKeep keep (F.keep_eq a)

def localTest (a : Ω) (j : Pivot) : D.Niltest (fun _ : {i // keep i} => 1) :=
  (F.reference a j).withOrbit (F.candidate a).orbit

def jointOrbit (a : Ω) : ∀ i : Option Pivot,
    (optionFactors D (fun j => (F.native j).model) i).filtration.realification.PolynomialOrbit
      (fun _ : {i // keep i} => 1)
  | none => (F.candidate a).orbit
  | some j => (((F.native j).test.fullTaggedSpatial J).integerChartPullback
      (fun _ : {i // keep i} => 1)
      (F.chart a).integerChart (F.chart a).integerChart_support).orbit

def physicalBox (a : Ω) (u : integerBox (fun i : {i // keep i} => A.sides i.val)) :
    integerBox N :=
  ⟨A.physical (F.chart a).path ((F.chart a).site u.val u.property),
    A.physical_mem_integerBox F.hξ _ _⟩

@[simp] theorem physicalBox_val (a : Ω)
    (u : integerBox (fun i : {i // keep i} => A.sides i.val)) :
    (F.physicalBox a u).val = (F.chart a).physical u.val := rfl

def sitePhysicalBox (a : Ω) (site : A.Site) : integerBox N :=
  ⟨A.physical (F.sourceChart a).path site,
    A.physical_mem_integerBox F.hξ _ _⟩

def correlation (a : Ω) (j : Pivot) : ℂ :=
  (F.sourceChart a).localLaw.complexMean (fun site =>
    star ((F.twist a j).eval N poly (F.sitePhysicalBox a site).val) *
      ((F.reference a j).observable ((F.sourceCandidate a).siteValue site) *
        F.nativeValue j (F.sitePhysicalBox a site)))

@[simp] theorem chart_localLaw (a : Ω) :
    (F.chart a).localLaw = (F.sourceChart a).localLaw :=
  (F.sourceChart a).withKeep_localLaw A keep (F.keep_eq a)

theorem rawCorrelation_fullSliceLaw (a : Ω) (j : Pivot)
    (hcorr : Real.exp (-r) ≤ ‖F.correlation a j‖) :
    Real.exp (-r) ≤
      ‖((F.chart a).slice.fullSliceLaw
        ((F.chart a).slice.length_pos_of_dense (F.chart a).dense)).complexMean (fun u =>
        (star ((F.twist a j).eval N poly (F.physicalBox a u).val) *
          F.nativeValue j (F.physicalBox a u)) * (F.localTest a j).eval u.val)‖ := by
  have hm := (F.chart a).localLaw_complexMean_eq_fullSliceLaw_site (fun site =>
    star ((F.twist a j).eval N poly (F.sitePhysicalBox a site).val) *
      ((F.reference a j).observable ((F.sourceCandidate a).siteValue site) *
        F.nativeValue j (F.sitePhysicalBox a site)))
  rw [F.chart_localLaw] at hm
  unfold correlation at hcorr
  rw [hm] at hcorr
  convert hcorr using 2
  congr 1
  funext u
  have hv : (F.sourceCandidate a).siteValue ((F.chart a).site u.val u.property) =
      (F.candidate a).value u.val := by
    rw [← (F.sourceCandidate a).withKeep_siteValue keep (F.keep_eq a)]
    change (F.candidate a).value
      ((F.chart a).retainedParameter ((F.chart a).parameter u.val)) = _
    rw [(F.chart a).retainedParameter_parameter]
  simp only [localTest, hv]
  change (star ((F.twist a j).eval N poly (F.physicalBox a u).val) *
      F.nativeValue j (F.physicalBox a u)) *
      (F.reference a j).observable ((F.candidate a).value u.val) =
    star ((F.twist a j).eval N poly (F.physicalBox a u).val) *
      ((F.reference a j).observable ((F.candidate a).value u.val) *
        F.nativeValue j (F.physicalBox a u))
  ring

theorem selectedCorrelation_localLaw
    (V : ∀ j, (F.native j).model.Niltest (fullTaggedVariableWeight (X := X) J))
    (a : Ω) (j : Pivot)
    (hcorr : Real.exp (-p) ≤
      ‖((F.chart a).slice.fullSliceLaw
        ((F.chart a).slice.length_pos_of_dense (F.chart a).dense)).complexMean (fun u =>
        star ((F.twist a j).eval N poly (F.physicalBox a u).val) *
          ((F.localTest a j).eval u.val *
            (V j).eval (fullTaggedPhysicalIntegerPoint J poly
              (fun k => ((F.chart a).centerLift k).val) (F.physicalBox a u).val)))‖) :
    Real.exp (-p) ≤ ‖(F.sourceChart a).localLaw.complexMean (fun site =>
      star ((F.twist a j).eval N poly (A.physical (F.sourceChart a).path site)) *
        ((F.reference a j).observable
            ((F.candidate a).value ((F.chart a).retainedParameter site.val)) *
          (V j).eval (fullTaggedPhysicalIntegerPoint J poly
            (fun k => ((F.sourceChart a).centerLift k).val)
            (A.physical (F.sourceChart a).path site))))‖ := by
  have hm := (F.chart a).localLaw_complexMean_eq_fullSliceLaw_site (fun site =>
    star ((F.twist a j).eval N poly (A.physical (F.sourceChart a).path site)) *
      ((F.reference a j).observable
          ((F.candidate a).value ((F.chart a).retainedParameter site.val)) *
        (V j).eval (fullTaggedPhysicalIntegerPoint J poly
          (fun k => ((F.sourceChart a).centerLift k).val)
          (A.physical (F.sourceChart a).path site))))
  rw [F.chart_localLaw] at hm
  rw [hm]
  convert hcorr using 2
  congr 1
  funext u
  change star ((F.twist a j).eval N poly (F.physicalBox a u).val) *
      ((F.reference a j).observable
          ((F.candidate a).value ((F.chart a).retainedParameter ((F.chart a).parameter u.val))) *
        (V j).eval (fullTaggedPhysicalIntegerPoint J poly
          (fun k => ((F.chart a).centerLift k).val) (F.physicalBox a u).val)) = _
  rw [(F.chart a).retainedParameter_parameter]
  rfl

theorem exp_correlation_bound {q : ℝ}
    (hbudget : r + verticalDecompositionBudget q + 2 ≤ p) :
    Real.exp (-p) ≤ Real.exp (-r) / (2 * Real.exp (verticalDecompositionBudget q)) := by
  apply (Real.exp_le_exp.mpr (neg_le_neg hbudget)).trans
  apply (le_div_iff₀ (by positivity)).mpr
  have he : Real.exp (-(r + verticalDecompositionBudget q + 2)) *
      (2 * Real.exp (verticalDecompositionBudget q)) = 2 * Real.exp (-r - 2) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ Real.exp 2 * Real.exp (-r - 2) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = Real.exp (-r) := by rw [← Real.exp_add]; congr 1; ring

theorem exists_taggedPairFamily [Fintype Ω]
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    {q : ℝ} (hpq : pNative ≤ q) (hprecision : pLocal + r + 1 ≤ q)
    (hfrequency : verticalDecompositionBudget q ≤ p)
    (hbudget : r + verticalDecompositionBudget q + 2 ≤ p)
    (hcorr : ∀ a ∈ H, ∀ j, Real.exp (-r) ≤ ‖F.correlation a j‖) :
    ∃ (retained : Finset Ω),
      retained ⊆ H ∧ 0 < outer.mass retained ∧
      Real.exp (-verticalDecompositionBudget q * Fintype.card Pivot) * outer.mass H ≤
        outer.mass retained ∧
      ∃ selectedFamily : AllocatedExternalCandidateTaggedPairFamily A Deck
          {a // a ∈ retained} Pivot D (fun j => (F.native j).model) Fmark φ marked
          keep cost p periodCap coverCap Lip,
        (∀ a, selectedFamily.sourceChart a = F.sourceChart a.val) ∧
        (∀ a, HEq (selectedFamily.sourceCandidate a) (F.sourceCandidate a.val)) ∧
        selectedFamily.reference = (fun a => F.reference a.val) ∧
        selectedFamily.twist = (fun a => F.twist a.val) ∧
        selectedFamily.η = F.η ∧
        (∀ j, selectedFamily.ambient j = (F.native j).test.fullTaggedSpatial J) ∧
        ∀ a, selectedFamily.jointOrbit a = F.jointOrbit a.val := by
  classical
  have hfull (a : Ω) (ha : a ∈ H) (j : Pivot) :
      Real.exp (-r) ≤
        ‖((F.chart a).slice.fullSliceLaw
          ((F.chart a).slice.length_pos_of_dense (F.chart a).dense)).complexMean (fun u =>
          (star ((F.twist a j).eval N poly (F.physicalBox a u).val) *
            F.nativeValue j (F.physicalBox a u)) * (F.localTest a j).eval u.val)‖ := by
    exact F.rawCorrelation_fullSliceLaw a j (hcorr a ha j)
  obtain ⟨freq, V, retained, hsub, hpos, hmass, hcert, hheight, hvert, hselected⟩ :=
    exists_spatialNative_slice_tagged_vertical_partners
      (Ω := Ω) (Pivot := Pivot) (K := {i // keep i})
      (N := fun i : {i // keep i} => A.sides i.val)
      (pNative := pNative) (pLocal := pLocal) (r := r) (q := q) J poly D
      (fun x : integerBox N => x.val) F.nativeValue F.native F.localTest outer H hH
      (fun a _ => (F.chart a).step) (fun a _ => (F.chart a).slice)
      (fun a _ _ => (F.chart a).step_pos)
      (fun a _ i => (F.chart a).slice.length_pos_of_dense (F.chart a).dense i)
      F.physicalBox (fun a k => ((F.chart a).centerLift k).val)
      (fun a j u => (F.twist a j).eval N poly (F.physicalBox a u).val)
      F.hpLocal F.hr hpq hprecision
      (fun a _ j => F.hV a j)
      (fun a _ j u => (F.twist a j).norm_eval_le N poly _) hfull
  let selectedFamily : AllocatedExternalCandidateTaggedPairFamily A Deck
      {a // a ∈ retained} Pivot D (fun j => (F.native j).model) Fmark φ marked
      keep cost p periodCap coverCap Lip := {
    hpoly := F.hpoly
    hτ1 := F.hτ1
    hξ := F.hξ
    hσ1 := F.hσ1
    Cgeo := F.Cgeo
    hCgeo := F.hCgeo
    hchart := F.hchart
    hsmall := F.hsmall
    sourceChart := fun a => F.sourceChart a.val
    keep_eq := fun a => F.keep_eq a.val
    sourceCandidate := fun a => F.sourceCandidate a.val
    reference := fun a => F.reference a.val
    ambient := fun j => (F.native j).test.fullTaggedSpatial J
    selected := V
    selected_orbit := fun j => (hcert j).1
    twist := fun a => F.twist a.val
    hp := F.hp
    hcost := F.hcost
    hperiod := fun a => F.hperiod a.val
    hvariation := F.hvariation
    hV := fun a j => (F.hV a.val j).mono F.hlocal
    hW := fun j => (hcert j).2.1.mono F.hnative
    hWnorm := fun j => (hcert j).2.2
    η := F.η
    θ := freq
    hηheight := F.hηheight
    hθheight := fun j i => (hheight j i).trans hfrequency
    hη := fun a => F.hη a.val
    hθ := hvert
    hK := F.hK
    hcorr := by
      intro a j
      exact F.selectedCorrelation_localLaw V a.val j
        ((exp_correlation_bound hbudget).trans (hselected a.val a.property j)) }
  exact ⟨retained, hsub, hpos, hmass, selectedFamily,
    (fun _ => rfl), (fun _ => HEq.rfl), rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl)⟩

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {Ω Freq Bin : Type} [Fintype Ω] [Fintype Bin] [Nonempty Bin]
    {LG LM : Type} [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d t rank : ℕ} (D : RationalFilteredNilmanifold LG s d)
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {cost : ℝ} (C : Ω → AllocatedExternalLocalChart (E := Deck) A cost)
    (candidate : ∀ a, AllocatedExternalLocalCandidate (C a) D Fmark φ marked)
    (hξ1 : ξ ≤ 1)

theorem exists_precenter_spatial_native_family
    (external : Freq → integerBox N → D.Niltest (fullTaggedVariableWeight (X := X) J))
    (representative : Bin → integerBox N)
    (eta : Freq → LG →ₗ[ℚ] ℚ)
    {p pLocal pNative r inputBound ε δ coefficientBound termBound residualBound : ℝ}
    (hcomplex : ∀ f x, (external f x).ComplexityLE pLocal)
    (hnet : ∀ f x, ∃ i, ∀ y, ‖(external f x).observable y -
      (external f (representative i)).observable y‖ ≤ ε)
    (input : integerBox N → ℂ)
    (models : (Freq × Bin) → CenteredForecastModel (integerBox N))
    (periodCap coverCap : ℝ) (Lip : ℝ≥0)
    {Y Forecast : Type} [MeasurableSpace Y]
    (jointLaw : Measure Y) (referenceLaw : FiniteProbabilityWeights (integerBox N))
    (forecast : Forecast → integerBox N → ℂ)
    (localSeminorm : (integerBox N → ℂ) → ℝ)
    (selectedLocal : (integerBox N → ℂ) → (Y → ℂ) → Prop)
    (hmodels : ∀ branch, CenteredForecastModelBounds jointLaw
      (twistedNativeSampleFunctions (fun _ : X => 1) s pNative
        (fun x : integerBox N => x.val)
        (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
          (x : integerBox N) => twist.eval N poly x.val))
      referenceLaw forecast localSeminorm selectedLocal
      (externalNetMaskFamily (fun f x => (external f x).observable)
        (fun f i => (external f (representative i)).observable) hnet input branch)
      coefficientBound residualBound termBound (models branch))
    (hM : 0 < coefficientBound) (hterm : 1 ≤ termBound)
    (code : Fin rank → Option Freq)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (hB : 0 ≤ inputBound) (hδ : 0 < δ) (herror : inputBound * ε ≤ δ / 2)
    (hinput : ∀ x, ‖input x‖ ≤ inputBound)
    {Eres sliceBudget testBudget : ℝ}
    (hcost0 : 0 ≤ cost)
    (hshort : ∀ a ∈ H, ∀ i : {i // ¬(C a).keep i},
      (A.sides i.val : ℝ) ≤ Real.exp cost)
    (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : pLocal ≤ testBudget)
    (hUniform : ∀ a ∈ H, ∀ f i,
      ∀ packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget,
        ‖𝔼 site ∈ packet.slice.subtypeSites,
          (models (f, i)).residual (A.boxedPhysical hξ1 (C a).path site) *
            packet.weight site.val‖ ≤ Real.exp (-Eres))
    (hresBudget : Real.exp (pLocal - Eres) ≤ (δ / (2 * Fintype.card Bin)) / 2)
    (hscore : ∀ a ∈ H, ∀ i f, code i = some f → δ ≤
      ‖(C a).localLaw.complexMean (fun site =>
        input (A.boxedPhysical hξ1 (C a).path site) *
          (external f (A.boxedPhysical hξ1 (C a).path site)).observable
            ((candidate a).siteValue site))‖)
    (hcorrBudget : Real.exp (-r) ≤ (δ / (2 * Fintype.card Bin)) / (2 * coefficientBound))
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ a, (C a).keep = keep)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : 0 ≤ p) (hpLocal : 0 ≤ pLocal) (hr : 0 ≤ r)
    (hcost : cost ≤ p) (hlocal : pLocal ≤ p) (hnative : pNative ≤ p)
    (hperiod : periodCap * coverCap ≤ Real.exp p)
    (hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
      ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p)
    (hetaHeight : ∀ f i, rationalLogHeight (eta f (D.basis i)) ≤ p)
    (hvertical : ∀ f x z, z ∈ D.filtration.realification.subgroup s → ∀ y,
      (external f x).observable (z • y) = CircleFourier.character
        ((realifyFunctional (eta f) z.coord : ℝ) : CircleFourier.Circle) *
          (external f x).observable y)
    (hK : (Fintype.card {i // keep i} : ℝ) ≤ p) :
    ∃ (retained : Finset Ω), retained ⊆ H ∧ 0 < outer.mass retained ∧
      outer.mass H / ((Fintype.card Bin : ℝ) ^ rank * termBound ^ rank) ≤ outer.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω
          (KernelProjectionPresentPivot code) D Fmark φ marked keep cost p pLocal pNative r
          periodCap coverCap Lip,
        F.sourceChart = C ∧ (∀ a, HEq (F.sourceCandidate a) (candidate a)) ∧
        F.η = (fun k => eta (kernelProjectionSelectedPivot code k)) ∧
        ∀ a ∈ retained, ∀ k, Real.exp (-r) ≤ ‖F.correlation a k‖ := by
  have hresidual : ∀ a ∈ H, ∀ f i,
      ‖(C a).localLaw.complexMean (fun site =>
        (models (f, i)).residual (A.boxedPhysical hξ1 (C a).path site) *
          (external f (representative i)).observable ((candidate a).siteValue site))‖ ≤
            (δ / (2 * Fintype.card Bin)) / 2 := by
    intro a ha f i
    exact ((candidate a).localLaw_residual_le_exp_of_universal_native_budget
      (external f (representative i)) (hcomplex f _) hcost0 (hshort a ha)
      hSliceBudget hTestBudget
      (fun site => (models (f, i)).residual (A.boxedPhysical hξ1 (C a).path site))
      (hUniform a ha f i)).trans hresBudget
  obtain ⟨chosen, twist, value, native, retained, hsub, hpos, hmass, _, hcorr⟩ :=
    A.exists_precenter_native_partners D C candidate hξ1 external representative hcomplex hnet
      input models s pNative periodCap coverCap Lip jointLaw referenceLaw forecast localSeminorm
      selectedLocal hmodels hM hterm code outer H hH hB hδ herror hinput hresidual hscore
  let F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω
      (KernelProjectionPresentPivot code) D Fmark φ marked keep cost p pLocal pNative r
      periodCap coverCap Lip := {
    hpoly := hpoly
    hτ1 := hτ1
    hξ := hξ1
    hσ1 := hσ1
    Cgeo := Cgeo
    hCgeo := hCgeo
    hchart := hchart
    hsmall := hsmall
    sourceChart := C
    keep_eq := hkeep
    sourceCandidate := candidate
    reference := fun _ k => external (kernelProjectionSelectedPivot code k) (representative (chosen k))
    nativeValue := value
    native := native
    twist := fun _ => twist
    hp := hp
    hpLocal := hpLocal
    hr := hr
    hcost := hcost
    hlocal := hlocal
    hnative := hnative
    hperiod := by
      intro a k
      rw [Nat.cast_mul]
      exact (mul_le_mul (twist k).modulus_bound (twist k).cover_bound
        (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (twist k).modulus_bound)).trans hperiod
    hvariation := hvariation
    hV := fun _ k => hcomplex _ _
    η := fun k => eta (kernelProjectionSelectedPivot code k)
    hηheight := fun k i => hetaHeight _ i
    hη := fun _ k => hvertical _ _
    hK := hK }
  refine ⟨retained, hsub, hpos, hmass, F, rfl, (fun _ => HEq.rfl), rfl, ?_⟩
  intro a ha k
  apply hcorrBudget.trans
  simpa only [AllocatedExternalCandidateSpatialNativeFamily.correlation,
    AllocatedExternalCandidateSpatialNativeFamily.sitePhysicalBox, F, boxedPhysical, mul_assoc]
    using hcorr a ha k

end AllocatedExternalCandidateSampler
end
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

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

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {A} {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

def withBudget (q : ℝ) (hpq : p ≤ q) :
    AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost q pLocal pNative r periodCap coverCap Lip where
  hpoly := F.hpoly
  hτ1 := F.hτ1
  hξ := F.hξ
  hσ1 := F.hσ1
  Cgeo := F.Cgeo
  hCgeo := F.hCgeo
  hchart := F.hchart
  hsmall := F.hsmall
  sourceChart := F.sourceChart
  keep_eq := F.keep_eq
  sourceCandidate := F.sourceCandidate
  reference := F.reference
  nativeValue := F.nativeValue
  native := F.native
  twist := F.twist
  hp := F.hp.trans hpq
  hpLocal := F.hpLocal
  hr := F.hr
  hcost := F.hcost.trans hpq
  hlocal := F.hlocal.trans hpq
  hnative := F.hnative.trans hpq
  hperiod := fun a j => (F.hperiod a j).trans (Real.exp_le_exp.mpr hpq)
  hvariation := F.hvariation.trans (Real.exp_le_exp.mpr hpq)
  hV := F.hV
  η := F.η
  hηheight := fun j i => (F.hηheight j i).trans hpq
  hη := F.hη
  hK := F.hK.trans hpq

@[simp] theorem withBudget_sourceChart (q : ℝ) (hpq : p ≤ q) :
    (F.withBudget q hpq).sourceChart = F.sourceChart := rfl

@[simp] theorem withBudget_sourceCandidate (q : ℝ) (hpq : p ≤ q) :
    (F.withBudget q hpq).sourceCandidate = F.sourceCandidate := rfl

@[simp] theorem withBudget_reference (q : ℝ) (hpq : p ≤ q) :
    (F.withBudget q hpq).reference = F.reference := rfl

@[simp] theorem withBudget_nativeValue (q : ℝ) (hpq : p ≤ q) :
    (F.withBudget q hpq).nativeValue = F.nativeValue := rfl

@[simp] theorem withBudget_native (q : ℝ) (hpq : p ≤ q) :
    (F.withBudget q hpq).native = F.native := rfl

@[simp] theorem withBudget_twist (q : ℝ) (hpq : p ≤ q) :
    (F.withBudget q hpq).twist = F.twist := rfl

@[simp] theorem withBudget_eta (q : ℝ) (hpq : p ≤ q) :
    (F.withBudget q hpq).η = F.η := rfl

@[simp] theorem withBudget_chart (q : ℝ) (hpq : p ≤ q) (a : Ω) :
    (F.withBudget q hpq).chart a = F.chart a := rfl

@[simp] theorem withBudget_candidate (q : ℝ) (hpq : p ≤ q) (a : Ω) :
    (F.withBudget q hpq).candidate a = F.candidate a := rfl

@[simp] theorem withBudget_jointOrbit (q : ℝ) (hpq : p ≤ q) (a : Ω) :
    (F.withBudget q hpq).jointOrbit a = F.jointOrbit a := rfl

@[simp] theorem withBudget_correlation (q : ℝ) (hpq : p ≤ q) (a : Ω) (j : Pivot) :
    (F.withBudget q hpq).correlation a j = F.correlation a j := rfl

def withFactorBudget :
    AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost (spatialNativeFactorParameter p pNative pLocal r)
      pLocal pNative r periodCap coverCap Lip :=
  F.withBudget (spatialNativeFactorParameter p pNative pLocal r) (le_max_left _ _)

@[simp] theorem withFactorBudget_sourceChart :
    F.withFactorBudget.sourceChart = F.sourceChart := rfl

@[simp] theorem withFactorBudget_sourceCandidate :
    F.withFactorBudget.sourceCandidate = F.sourceCandidate := rfl

@[simp] theorem withFactorBudget_native : F.withFactorBudget.native = F.native := rfl

@[simp] theorem withFactorBudget_twist : F.withFactorBudget.twist = F.twist := rfl

@[simp] theorem withFactorBudget_eta : F.withFactorBudget.η = F.η := rfl

@[simp] theorem withFactorBudget_correlation (a : Ω) (j : Pivot) :
    F.withFactorBudget.correlation a j = F.correlation a j := rfl

include F in

theorem factorBudget_bounds :
    pNative ≤ spatialNativeVerticalParameter pNative pLocal r ∧
    pLocal + r + 1 ≤ spatialNativeVerticalParameter pNative pLocal r ∧
    verticalDecompositionBudget (spatialNativeVerticalParameter pNative pLocal r) ≤
      spatialNativeFactorParameter p pNative pLocal r ∧
    r + verticalDecompositionBudget (spatialNativeVerticalParameter pNative pLocal r) + 2 ≤
      spatialNativeFactorParameter p pNative pLocal r := by
  obtain ⟨_, hnative, hprecision, _, _, hfrequency, hbudget⟩ :=
    spatialNativeVerticalFactorBounds p pNative pLocal r F.hpLocal F.hr
  exact ⟨hnative, hprecision, hfrequency, hbudget⟩

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateSpatialNativeReindex
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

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

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {A} {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

def reindex {Ω' : Type*} (f : Ω' → Ω) :
    AllocatedExternalCandidateSpatialNativeFamily A Deck Ω' Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip where
  hpoly := F.hpoly
  hτ1 := F.hτ1
  hξ := F.hξ
  hσ1 := F.hσ1
  Cgeo := F.Cgeo
  hCgeo := F.hCgeo
  hchart := F.hchart
  hsmall := F.hsmall
  sourceChart := fun a => F.sourceChart (f a)
  keep_eq := fun a => F.keep_eq (f a)
  sourceCandidate := fun a => F.sourceCandidate (f a)
  reference := fun a => F.reference (f a)
  nativeValue := F.nativeValue
  native := F.native
  twist := fun a => F.twist (f a)
  hp := F.hp
  hpLocal := F.hpLocal
  hr := F.hr
  hcost := F.hcost
  hlocal := F.hlocal
  hnative := F.hnative
  hperiod := fun a => F.hperiod (f a)
  hvariation := F.hvariation
  hV := fun a => F.hV (f a)
  η := F.η
  hηheight := F.hηheight
  hη := fun a => F.hη (f a)
  hK := F.hK

@[simp] theorem reindex_nativeValue {Ω' : Type*} (f : Ω' → Ω) :
    (F.reindex f).nativeValue = F.nativeValue := rfl

@[simp] theorem reindex_native {Ω' : Type*} (f : Ω' → Ω) :
    (F.reindex f).native = F.native := rfl

@[simp] theorem reindex_η {Ω' : Type*} (f : Ω' → Ω) :
    (F.reindex f).η = F.η := rfl

@[simp] theorem reindex_sourceChart {Ω' : Type*} (f : Ω' → Ω) (a : Ω') :
    (F.reindex f).sourceChart a = F.sourceChart (f a) := rfl

@[simp] theorem reindex_sourceCandidate {Ω' : Type*} (f : Ω' → Ω) (a : Ω') :
    (F.reindex f).sourceCandidate a = F.sourceCandidate (f a) := rfl

@[simp] theorem reindex_correlation {Ω' : Type*} (f : Ω' → Ω) (a : Ω') (j : Pivot) :
    (F.reindex f).correlation a j = F.correlation (f a) j := rfl

@[simp] theorem reindex_jointOrbit {Ω' : Type*} (f : Ω' → Ω) (a : Ω') :
    (F.reindex f).jointOrbit a = F.jointOrbit (f a) := rfl

def positiveMassRetract [Fintype Ω]
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (a : Ω) : {a // a ∈ H} := by
  have hne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty,
      lt_self_iff_false] at hH)
  exact if ha : a ∈ H then ⟨a, ha⟩ else ⟨hne.choose, hne.choose_spec⟩

@[simp] theorem positiveMassRetract_mem [Fintype Ω]
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (a : Ω) (ha : a ∈ H) :
    positiveMassRetract outer H hH a = ⟨a, ha⟩ := by
  simp only [positiveMassRetract, dite_eq_left ha]

variable [Fintype Ω] (outer : FiniteProbabilityWeights Ω) (H : Finset Ω)
    (hH : 0 < outer.mass H)
    (FH : AllocatedExternalCandidateSpatialNativeFamily A Deck {a // a ∈ H} Pivot
      D Fmark φ marked keep cost p pLocal pNative r periodCap coverCap Lip)

def extend : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
    keep cost p pLocal pNative r periodCap coverCap Lip :=
  FH.reindex (positiveMassRetract outer H hH)

@[simp] theorem extend_nativeValue :
    (FH.extend outer H hH).nativeValue = FH.nativeValue := rfl

@[simp] theorem extend_native :
    (FH.extend outer H hH).native = FH.native := rfl

@[simp] theorem extend_η :
    (FH.extend outer H hH).η = FH.η := rfl

@[simp] theorem extend_sourceChart (a : Ω) (ha : a ∈ H) :
    (FH.extend outer H hH).sourceChart a = FH.sourceChart ⟨a, ha⟩ := by
  change FH.sourceChart (positiveMassRetract outer H hH a) = _
  rw [positiveMassRetract_mem outer H hH a ha]

@[simp] theorem extend_sourceCandidate (a : Ω) (ha : a ∈ H) :
    HEq ((FH.extend outer H hH).sourceCandidate a) (FH.sourceCandidate ⟨a, ha⟩) := by
  change HEq (FH.sourceCandidate (positiveMassRetract outer H hH a)) _
  rw [positiveMassRetract_mem outer H hH a ha]

@[simp] theorem extend_correlation (a : Ω) (ha : a ∈ H) (j : Pivot) :
    (FH.extend outer H hH).correlation a j = FH.correlation ⟨a, ha⟩ j := by
  change FH.correlation (positiveMassRetract outer H hH a) j = _
  rw [positiveMassRetract_mem outer H hH a ha]

@[simp] theorem extend_jointOrbit (a : Ω) (ha : a ∈ H) :
    (FH.extend outer H hH).jointOrbit a = FH.jointOrbit ⟨a, ha⟩ := by
  change FH.jointOrbit (positiveMassRetract outer H hH a) = _
  rw [positiveMassRetract_mem outer H hH a ha]

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateUniformSuccessor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))

    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : P.productive,
      AllocatedExternalLocalCandidate (P.chart z) Dref Fref.filtration (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)

variable (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (hsection : Function.RightInverse sectionMap φ)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (kE kR : D.RealGroup)
    (hkE : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kE = 1)
    (hkR : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kR = 1)
    (localLeft localRight : ∀ z : P.productive,
      (D.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (localLeftMark localRightMark : ∀ z : P.productive,
      (Fmark.filtration.realification.adaptedPolynomialFiltration
        (fun _ : (P.chart z).Variables => 1)).Group)
    (hfactor : ∀ z : P.productive,
      localLeft z * P.refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
        markedMiddle middle z * localRight z =
      D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit)
    (hleft : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => ((P.chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : P.productive, ∀ u ∈ (P.chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => ((P.chart z).chartValues u i : ℝ)) rightMark)

namespace Refinement

variable {A Fmark φ P} {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)

include hsection hkE hkR hfactor hleft hright

theorem nativeFrozen_mark_on_slice
    (hprojLeft : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ => 1) (localLeft z) = localLeftMark z)
    (hprojRight : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ => 1) (localRight z) = localRightMark z)
    (z : refinement.problem.productive) (u : (refinement.problem.chart z).Variables → ℤ)
    (hu : u ∈ (refinement.problem.chart z).slice.integerPoints) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((refinement.problem.chart z).chartValues u)
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J)
            sectionMap hSectionFilt leftMark kE) *
        realificationMap (hnil := Dref.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot)
          (D.filtration.gradedRefiltrationSubalgebra W).incl
          (Dref.filtration.realification.polynomialOrbitEval (fun _ => 1) u
            ((refinement.refilteredMiddle hφ W Dref Fref markedMiddle middle) z).orbit) *
        D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((refinement.problem.chart z).chartValues u)
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J)
            sectionMap hSectionFilt rightMark kR)) =
      Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
        ((refinement.problem.chart z).chartValues u) marked := by
  apply refinement.refiltered_mark_on_slice hφ W Dref Fref markedMiddle middle
    (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J)
      sectionMap hSectionFilt leftMark kE)
    (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J)
      sectionMap hSectionFilt rightMark kR) ?_ z u hu
  exact P.refilteredFrozen_mark_on_slice A Fmark φ hφ W Dref hDref Fref markedMiddle middle
    sectionMap hSectionFilt hsection leftMark rightMark kE kR hkE hkR
    localLeft localRight localLeftMark localRightMark hfactor hleft hright hprojLeft hprojRight

end Refinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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

variable {L M κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : (P₀.withKeep keep hkeep).productive,
      AllocatedExternalLocalCandidate ((P₀.withKeep keep hkeep).chart z) Dref Fref.filtration
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (localLeft localRight : (P₀.withKeep keep hkeep).productive →
      (D.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (localLeftMark localRightMark : (P₀.withKeep keep hkeep).productive →
      (Fmark.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (hfactor : ∀ z : (P₀.withKeep keep hkeep).productive,
      (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localLeft z) *
        (P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
          markedMiddle middle z *
        (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localRight z) =
      D.filtration.realification.polynomialOrbitCoordinates _ ((P₀.withKeep keep hkeep).candidate z).orbit)
    (hprojLeft : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localLeft z) = localLeftMark z)
    (hprojRight : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localRight z) = localRightMark z)
    (hleft : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) rightMark)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

variable (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    {nQ nQF : ℕ}
    (Qquot : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQquot : Qquot.filtration = Dref.filtration.quotientTop)
    (Fquot : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hFquot : Fquot.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Qquot.Space] [PseudoMetricSpace Fref.Space]
    (K : ℝ≥0)

include hQquot hDref hfactor hprojLeft hprojRight hleft hright htests hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 750000 in
theorem conclusion_of_dictionary_successor
    {l : ℕ} {slow ε budget Bweight Bobs Lip frozenThreshold θ densityCost : ℝ}
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt l
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow ε budget)
    (hslowLeft : ∀ z, D.filtration.PolynomialSlowBound D.basis (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeft z))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeftMark z))
    (hrationalRight : ∀ z, D.filtration.PolynomialRationalGrid D.basis
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRight z))
    (hrationalMark : ∀ z, Fmark.filtration.PolynomialRationalGrid c
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRightMark z))
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * budget * max 1 budget) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip) (hε : 0 ≤ ε)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hthreshold : 0 ≤ frozenThreshold) (hθ : 0 < θ)
    (hbudget : frozenThreshold + Bweight * (Lip * ε) + (Bweight * Bobs) * θ < scoreThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (hmass : 0 ≤ massThreshold)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (fw : κ → ℕ)
    (hfb : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ fw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (hrecovery : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount, ∀ x, x ∈ integerBox N → ∀ source,
      positiveImageSlice
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot) K
        ((P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right ij.2)) x)
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).2
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).1 =
        (P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right ij.2)) x source)
    (recursionParameter : ℝ)
    (hcostRec : (max cost (densityCost + Real.log ((4 * budget * max 1 budget * (Fintype.card { i : LayerSamplerVariables G I n B // keep i } + 1 : ℝ)) / θ))) ≤ recursionParameter)
    (hmassRec : Real.exp (-recursionParameter) ≤ massThreshold / budget ^ 2)
    (hscoreRec : Real.exp (-recursionParameter) ≤ frozenThreshold)
    {outputCost outputMass outputScore : ℝ}
    (recurse : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ lowerProblem : AllocatedExternalCandidateProblem (E := E) A Qquot Fquot.filtration
        (Dref.topQuotientMarkedMap Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref)) (Fref.topQuotientOrbit Fquot hFquot markedMiddle)
        ((P₀.withKeep keep hkeep).refilteredQuotientObservable A Fmark φ hφ W Dref Fref Qquot (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right ij.2)) markedMiddle K)
        weight recursionParameter (Real.exp (-recursionParameter)) (Real.exp (-recursionParameter)),
        Nonempty (lowerProblem.Conclusion outputCost outputMass outputScore)) :
    Nonempty (P₀.Conclusion outputCost outputMass outputScore) := by
  obtain ⟨chosen, refinement, hfrozen⟩ :=
    P₀.exists_finite_freezing_refinement_of_dictionary Fmark φ hφ keep hkeep W Dref hDref Fref
      markedMiddle middle sectionMap hSectionFilt c leftMark rightMark
      localLeft localRight localLeftMark localRightMark hfactor hprojLeft hprojRight
      hleft hright tests htests hσ1 H hH hchart hsmall hp
      dictionary hslowLeft hslowMark hrationalRight hrationalMark hdensity hfloor
      hBweight hBobs hLip hε hweight hnorm hlip hthreshold hθ hbudget
  let : Nonempty (Fin dictionary.rightCount) := ⟨⟨0, dictionary.rightCount_pos⟩⟩
  have hcostBound := finiteFreezing_cost_le_uniform
    (cost := cost) (densityCost := densityCost)
    (k := Fintype.card { i : LayerSamplerVariables G I n B // keep i })
    hθ dictionary.modulus_pos dictionary.Q_pos dictionary.modulus_bound dictionary.Q_bound
  have hmassBound : massThreshold / budget ^ 2 ≤
      massThreshold / (Fintype.card ((Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) : ℝ) :=
    div_le_div_of_nonneg_left hmass (by exact_mod_cast Fintype.card_pos) dictionary.pairCard_bound
  let uniform := refinement.mono (hcostBound.trans hcostRec) (hmassRec.trans hmassBound) le_rfl
  let leftOrbit := D.filtration.frozenMarkedLeftOrbit Fmark.filtration
    (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left chosen.1)
  let rightOrbit := D.filtration.frozenMarkedRightOrbit Fmark.filtration
    (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right chosen.2)
  have hscoreUniform : ∀ z : uniform.problem.productive, Real.exp (-recursionParameter) ≤
      uniform.problem.refilteredFrozenScore A Fmark φ hφ W Dref Fref leftOrbit rightOrbit
        markedMiddle (uniform.refilteredMiddle hφ W Dref Fref markedMiddle middle) z := by
    intro z
    exact (hscoreRec.trans (hfrozen z)).trans_eq
      (refinement.refilteredFrozenScore_mono hφ W Dref Fref markedMiddle middle
        (hcostBound.trans hcostRec) (hmassRec.trans hmassBound) leftOrbit rightOrbit z).symm
  have hphysical := fun (z : uniform.problem.productive) u hu =>
    (uniform.problem.chart z).physical_mem_integerBox hξ1 u hu
  have hrec := hrecovery chosen
  let lowerProblem := uniform.problem.refilteredQuotientScoredProblem_on A Fmark φ hφ W
    Dref hDref Fref hFref Qquot hQquot Fquot hFquot leftOrbit rightOrbit markedMiddle K
    hσ1 H hH hchart hsmall hp
    (uniform.refilteredMiddle hφ W Dref Fref markedMiddle middle)
    (fun x => x ∈ integerBox N) hphysical hrec hscoreUniform
  obtain ⟨lower⟩ := recurse chosen lowerProblem
  have hmark := uniform.nativeFrozen_mark_on_slice hφ W Dref hDref Fref
    markedMiddle middle sectionMap hSectionFilt hsection leftMark rightMark
    (dictionary.left chosen.1) (dictionary.right chosen.2)
    (dictionary.left_bounds chosen.1).1 (dictionary.right_bounds chosen.2).1
    localLeft localRight localLeftMark localRightMark hfactor hleft hright hprojLeft hprojRight
  obtain ⟨out⟩ := uniform.problem.conclusion_of_refilteredQuotientScored_on A Fmark φ hφ W
    Dref hDref Fref hFref Qquot hQquot Fquot hFquot leftOrbit rightOrbit markedMiddle K
    hσ1 H hH hchart hsmall hp
    (uniform.refilteredMiddle hφ W Dref Fref markedMiddle middle)
    (fun x => x ∈ integerBox N) hphysical hrec hscoreUniform hmark
    D.basis dw hdb c fw hfb hW hsurj lower
  exact ⟨P₀.conclusion_of_withKeep keep hkeep (uniform.conclusion out)⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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

variable {L M κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : (P₀.withKeep keep hkeep).productive,
      AllocatedExternalLocalCandidate ((P₀.withKeep keep hkeep).chart z) Dref Fref.filtration
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (localLeft localRight : (P₀.withKeep keep hkeep).productive →
      (D.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (localLeftMark localRightMark : (P₀.withKeep keep hkeep).productive →
      (Fmark.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (hfactor : ∀ z : (P₀.withKeep keep hkeep).productive,
      (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localLeft z) *
        (P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
          markedMiddle middle z *
        (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localRight z) =
      D.filtration.realification.polynomialOrbitCoordinates _ ((P₀.withKeep keep hkeep).candidate z).orbit)
    (hprojLeft : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localLeft z) = localLeftMark z)
    (hprojRight : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localRight z) = localRightMark z)
    (hleft : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) rightMark)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

variable (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    {nQ nQF : ℕ}
    (Qquot : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQquot : Qquot.filtration = Dref.filtration.quotientTop)
    (Fquot : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hFquot : Fquot.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Qquot.Space] [PseudoMetricSpace Fref.Space]
    (K : ℝ≥0)

include hQquot hDref hfactor hprojLeft hprojRight hleft hright htests hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 750000 in
theorem conclusion_of_finite_freezing_successor
    {l : ℕ} {slow ε budget Bweight Bobs Lip frozenThreshold θ densityCost : ℝ}
    (hfreeze : D.ExternalMarkedAffineSliceFreezing (X := X → ℤ) Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt l
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow ε budget)
    (hslowLeft : ∀ z, D.filtration.PolynomialSlowBound D.basis (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeft z))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeftMark z))
    (hrationalRight : ∀ z, D.filtration.PolynomialRationalGrid D.basis
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRight z))
    (hrationalMark : ∀ z, Fmark.filtration.PolynomialRationalGrid c
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRightMark z))
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * budget * max 1 budget) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip) (hε : 0 ≤ ε)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hthreshold : 0 ≤ frozenThreshold) (hθ : 0 < θ)
    (hbudget : frozenThreshold + Bweight * (Lip * ε) + (Bweight * Bobs) * θ < scoreThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (hmass : 0 ≤ massThreshold)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (fw : κ → ℕ)
    (hfb : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ fw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hrecovery : ∀ denominator : ℕ, 0 < denominator → (denominator : ℝ) ≤ budget →
      ∀ kE kR : D.RealGroup,
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kE = 1 ∧
        ∀ k, |(D.basis.baseChange ℝ).repr kE.coord k| ≤ budget) →
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kR = 1 ∧
        (∀ k, |(D.basis.baseChange ℝ).repr kR.coord k| ≤ budget) ∧
        (D.basis.baseChange ℝ).equivFun kR.coord ∈ realDenominatorGrid denominator) →
      ∀ x source, positiveImageSlice
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot) K
        ((P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR) x)
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).2
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).1 =
        (P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR) x source)
    {outputCost outputMass outputScore : ℝ}
    (recurse : ∀ denominator : ℕ, 0 < denominator → (denominator : ℝ) ≤ budget →
      ∀ kE kR : D.RealGroup,
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kE = 1 ∧
        ∀ k, |(D.basis.baseChange ℝ).repr kE.coord k| ≤ budget) →
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := Fmark.filtration.lowerCentralSeries_eq_bot) φ kR = 1 ∧
        (∀ k, |(D.basis.baseChange ℝ).repr kR.coord k| ≤ budget) ∧
        (D.basis.baseChange ℝ).equivFun kR.coord ∈ realDenominatorGrid denominator) →
      ∀ lowerProblem : AllocatedExternalCandidateProblem (E := E) A Qquot Fquot.filtration
        (Dref.topQuotientMarkedMap Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref))
        (Fref.topQuotientOrbit Fquot hFquot markedMiddle)
        ((P₀.withKeep keep hkeep).refilteredQuotientObservable A Fmark φ hφ W Dref Fref Qquot (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark kE) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark kR) markedMiddle K)
        weight (max cost (densityCost + Real.log ((4 * budget * max 1 budget * (Fintype.card { i : LayerSamplerVariables G I n B // keep i } + 1 : ℝ)) / θ))) (massThreshold / budget ^ 2) frozenThreshold,
        Nonempty (lowerProblem.Conclusion outputCost outputMass outputScore)) :
    Nonempty (P₀.Conclusion outputCost outputMass outputScore) := by
  obtain ⟨grid, Q, modulus, denominator, rightCount, hgrid, hQ, hQbound, hmodulus,
      hdenominator, hrightCount, hgridCard, hcellCard, hmodulusBound, hdenominatorBound,
      hrightBound, hpair, left, right, hleftCenters, hrightCenters, chosen,
      refinement, hfrozen⟩ :=
    P₀.exists_finite_freezing_refinement Fmark φ hφ keep hkeep W Dref hDref Fref
      markedMiddle middle sectionMap hSectionFilt c leftMark rightMark
      localLeft localRight localLeftMark localRightMark hfactor hprojLeft hprojRight
      hleft hright tests htests hσ1 H hH hchart hsmall hp
      hfreeze hslowLeft hslowMark hrationalRight hrationalMark hdensity hfloor
      hBweight hBobs hLip hε hweight hnorm hlip hthreshold hθ hbudget
  let : Nonempty (Fin rightCount) := ⟨⟨0, hrightCount⟩⟩
  have hcostBound := finiteFreezing_cost_le_uniform
    (cost := cost) (densityCost := densityCost)
    (k := Fintype.card { i : LayerSamplerVariables G I n B // keep i })
    hθ hmodulus hQ hmodulusBound hQbound
  have hmassBound : massThreshold / budget ^ 2 ≤
      massThreshold / (Fintype.card ((Fin d → Fin (grid + 1)) × Fin rightCount) : ℝ) :=
    div_le_div_of_nonneg_left hmass (by exact_mod_cast Fintype.card_pos) hpair
  let uniform := refinement.mono hcostBound hmassBound le_rfl
  let leftOrbit := D.filtration.frozenMarkedLeftOrbit Fmark.filtration
    (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (left chosen.1)
  let rightOrbit := D.filtration.frozenMarkedRightOrbit Fmark.filtration
    (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (right chosen.2)
  have hscoreUniform : ∀ z : uniform.problem.productive, frozenThreshold ≤
      uniform.problem.refilteredFrozenScore A Fmark φ hφ W Dref Fref leftOrbit rightOrbit
        markedMiddle (uniform.refilteredMiddle hφ W Dref Fref markedMiddle middle) z := by
    intro z
    exact (hfrozen z).trans_eq
      (refinement.refilteredFrozenScore_mono hφ W Dref Fref markedMiddle middle
        hcostBound hmassBound leftOrbit rightOrbit z).symm
  have hrec := hrecovery denominator hdenominator hdenominatorBound
    (left chosen.1) (right chosen.2) (hleftCenters chosen.1) (hrightCenters chosen.2)
  let lowerProblem := uniform.problem.refilteredQuotientScoredProblem A Fmark φ hφ W
    Dref hDref Fref hFref Qquot hQquot Fquot hFquot leftOrbit rightOrbit markedMiddle K
    hσ1 H hH hchart hsmall hp
    (uniform.refilteredMiddle hφ W Dref Fref markedMiddle middle) hrec hscoreUniform
  obtain ⟨lower⟩ := recurse denominator hdenominator hdenominatorBound
    (left chosen.1) (right chosen.2) (hleftCenters chosen.1) (hrightCenters chosen.2) lowerProblem
  have hmark := uniform.nativeFrozen_mark_on_slice hφ W Dref hDref Fref
    markedMiddle middle sectionMap hSectionFilt hsection leftMark rightMark
    (left chosen.1) (right chosen.2) (hleftCenters chosen.1).1 (hrightCenters chosen.2).1
    localLeft localRight localLeftMark localRightMark hfactor hleft hright hprojLeft hprojRight
  obtain ⟨out⟩ := uniform.problem.conclusion_of_refilteredQuotientScored A Fmark φ hφ W
    Dref hDref Fref hFref Qquot hQquot Fquot hFquot leftOrbit rightOrbit markedMiddle K
    hσ1 H hH hchart hsmall hp
    (uniform.refilteredMiddle hφ W Dref Fref markedMiddle middle) hrec hscoreUniform hmark
    D.basis dw hdb c fw hfb hW hsurj lower
  exact ⟨P₀.conclusion_of_withKeep keep hkeep (uniform.conclusion out)⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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

variable {L M κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (middle : ∀ z : (P₀.withKeep keep hkeep).productive,
      AllocatedExternalLocalCandidate ((P₀.withKeep keep hkeep).chart z) Dref Fref.filtration
        (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) markedMiddle)
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis κ ℚ M)
    (leftMark rightMark : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (localLeft localRight : (P₀.withKeep keep hkeep).productive →
      (D.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (localLeftMark localRightMark : (P₀.withKeep keep hkeep).productive →
      (Fmark.filtration.realification.adaptedPolynomialFiltration (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)).Group)
    (hfactor : ∀ z : (P₀.withKeep keep hkeep).productive,
      (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localLeft z) *
        (P₀.withKeep keep hkeep).refilteredLocalCoordinates A Fmark φ hφ W Dref hDref Fref
          markedMiddle middle z *
        (show (D.filtration.realification.adaptedPolynomialFiltration
          (fun _ : ((P₀.withKeep keep hkeep).chart z).Variables => 1)).Group from localRight z) =
      D.filtration.realification.polynomialOrbitCoordinates _ ((P₀.withKeep keep hkeep).candidate z).orbit)
    (hprojLeft : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localLeft z) = localLeftMark z)
    (hprojRight : ∀ z, D.filtration.realPolynomialGroupMap Fmark.filtration φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) (localRight z) = localRightMark z)
    (hleft : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localLeftMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) leftMark)
    (hright : ∀ z : (P₀.withKeep keep hkeep).productive, ∀ u ∈ ((P₀.withKeep keep hkeep).chart z).slice.integerPoints,
      Fmark.filtration.adaptedPolynomialRealValueHom (fun _ => 1) (fun i => (u i : ℝ))
        (localRightMark z) =
      Fmark.filtration.realification.polynomialOrbitRealEval (fullTaggedVariableWeight (X := X) J)
        (fun i => (((P₀.withKeep keep hkeep).chart z).chartValues u i : ℝ)) rightMark)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

variable (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    {nQ nQF : ℕ}
    (Qquot : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQquot : Qquot.filtration = Dref.filtration.quotientTop)
    (Fquot : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hFquot : Fquot.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Qquot.Space] [PseudoMetricSpace Fref.Space]
    (K : ℝ≥0)

include hQquot hDref hfactor hprojLeft hprojRight hleft hright htests hσ1 H hH hchart hsmall hp

theorem conclusion_of_uniform_dictionary_successor
    {l : ℕ} {slow Bweight Bobs Lip densityCost p budgetLog massLog : ℝ}
    (C : ℕ) (hp0 : 0 ≤ p) (hC : 2 ≤ C)
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt l
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (finiteFreezingInitialPrecision p) (Real.exp budgetLog))
    (hslowLeft : ∀ z, D.filtration.PolynomialSlowBound D.basis (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeft z))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (localLeftMark z))
    (hrationalRight : ∀ z, D.filtration.PolynomialRationalGrid D.basis
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRight z))
    (hrationalMark : ∀ z, Fmark.filtration.PolynomialRationalGrid c
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) l (localRightMark z))
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * (Real.exp budgetLog) * max 1 (Real.exp budgetLog)) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hweightCap : Bweight ≤ Real.exp p) (hobsCap : Bobs ≤ Real.exp p)
    (hlipCap : Lip ≤ Real.exp p) (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ (p + C) ^ C) (hdensityInput : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C)
    (hcount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ (p + C) ^ C)
    (hmassLog : massLog ≤ (p + C) ^ C) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (fw : κ → ℕ)
    (hfb : ∀ j, Fmark.filtration.layer j = Submodule.span ℚ (c '' {i | j ≤ fw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (hrecovery : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount, ∀ x, x ∈ integerBox N → ∀ source,
      positiveImageSlice
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot) K
        ((P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right ij.2)) x)
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).2
        (Dref.markedTopQuotientDiagram Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) Qquot source).1 =
        (P₀.withKeep keep hkeep).refilteredFrozenObservable A Fmark φ W Dref (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right ij.2)) x source)
    {outputCost outputMass outputScore : ℝ}
    (recurse : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ lowerProblem : AllocatedExternalCandidateProblem (E := E) A Qquot Fquot.filtration
        (Dref.topQuotientMarkedMap Fref (D.filtration.gradedRefiltrationMap Fmark.filtration φ hφ W) (D.refilteredMarkedMap_mem_layer Fmark φ hφ W Dref hDref Fref hFref)) (Fref.topQuotientOrbit Fquot hFquot markedMiddle)
        ((P₀.withKeep keep hkeep).refilteredQuotientObservable A Fmark φ hφ W Dref Fref Qquot (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt leftMark (dictionary.left ij.1)) (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight (X := X) J) sectionMap hSectionFilt rightMark (dictionary.right ij.2)) markedMiddle K)
        weight (finiteFreezingRecursiveParameter C p) (Real.exp (-(finiteFreezingRecursiveParameter C p))) (Real.exp (-(finiteFreezingRecursiveParameter C p))),
        Nonempty (lowerProblem.Conclusion outputCost outputMass outputScore)) :
    Nonempty (P₀.Conclusion outputCost outputMass outputScore) := by
  obtain ⟨hcostRec, hmassRec, hscoreRec⟩ :=
    finiteFreezing_uniform_recursive_budget
      (Fintype.card { i : LayerSamplerVariables G I n B // keep i })
      hp0 hC hcostInput hdensityInput hbudgetLog0 hbudgetLog hcount hmassLog hmassInput
  have hsurplus := finiteFreezing_initial_score_surplus hp0 hBobs hLip
    hweightCap hobsCap hlipCap hscoreInput
  exact P₀.conclusion_of_dictionary_successor Fmark φ hφ keep hkeep W Dref hDref Fref
    markedMiddle middle sectionMap hSectionFilt c leftMark rightMark
    localLeft localRight localLeftMark localRightMark hfactor hprojLeft hprojRight
    hleft hright tests htests hσ1 H hH hchart hsmall hp
    hFref Qquot hQquot Fquot hFquot K
    dictionary hslowLeft hslowMark hrationalRight hrationalMark hdensity hfloor
    hBweight hBobs hLip (finiteFreezing_initial_precision_pos p).le hweight hnorm hlip
    (by positivity) (finiteFreezing_initial_discard_pos p) hsurplus
    hsection ((Real.exp_nonneg _).trans hmassInput)
    dw hdb fw hfb hW hsurj hξ1 hrecovery
    (finiteFreezingRecursiveParameter C p) hcostRec hmassRec hscoreRec recurse

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AllocatedExternalCandidateQuotientNiltests
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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

namespace AllocatedExternalCandidateProblem

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF nQ nQF : ℕ}
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (Dref : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) nD)
    (hDref : Dref.filtration = D.filtration.gradedRefiltration W)
    (Fref : RationalFilteredNilmanifold
      (Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) (s + 1) nF)
    (hFref : Fref.filtration = Fmark.filtration.gradedRefiltration
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)))
    (Q : RationalFilteredNilmanifold
      ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)) s nQ)
    (hQ : Q.filtration = Dref.filtration.quotientTop)
    (QF : RationalFilteredNilmanifold
      ((Fmark.filtration.gradedRefiltrationSubalgebra
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))) ⧸
        Fref.filtration.layerIdeal (s + 1)) s nQF)
    (hQF : QF.filtration = Fref.filtration.quotientTop)
    [PseudoMetricSpace Fref.Space]
    [TopologicalSpace (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]
    [T2Space (ℝ ⊗[ℚ] ((D.filtration.gradedRefiltrationSubalgebra W) ⧸ Dref.filtration.layerIdeal (s + 1)))]

variable (left right : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (markedMiddle : Fref.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (K : ℝ≥0)

theorem exists_refilteredQuotient_niltests
    {σtest : Type*} (w : σtest → ℕ) {pGeo : ℝ}
    (hGeo : Q.GeometryComplexityLE pGeo) (hK : (K : ℝ) ≤ Real.exp pGeo)
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1) :
    letI := Q.metricSpace
    ∃ tests : (X → ℤ) → Q.Niltest w, ∀ x,
      (tests x).orbit = 1 ∧
      (tests x).observable =
        P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K x ∧
      (tests x).normBound = 1 ∧ (tests x).lipBound = K ∧
      (tests x).UnitIntervalValued ∧ (tests x).ComplexityLE (pGeo + 3) ∧
      ∀ (orbit : Q.filtration.realification.PolynomialOrbit w) u,
        ((tests x).withOrbit orbit).eval u =
          P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K x
            (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval w u orbit)) := by
  let := Q.metricSpace
  let f := P.refilteredQuotientObservable A Fmark φ hφ W Dref Fref Q left right markedMiddle K
  have hLip (x : X → ℤ) : LipschitzWith K (f x) := by
    apply positiveImageSlice_lipschitz
    intro source
    exact (hpositive x _).2.1
  have hcap (x : X → ℤ) (y : Q.Space) : ‖f x y‖ ≤ 1 :=
    positiveImageExtension_norm_le_one _ _ _ _
  have hunit (x : X → ℤ) (y : Q.Space) :
      (f x y).im = 0 ∧ 0 ≤ (f x y).re ∧ (f x y).re ≤ 1 :=
    positiveImageExtension_unit_interval _ _ _ _
  let tests (x : X → ℤ) : Q.Niltest w :=
    Q.externalNetNiltest (f x) K (hcap x) (hLip x) 1
  refine ⟨tests, fun x => ⟨rfl, rfl, rfl, rfl, hunit x, ?_, fun _ _ => rfl⟩⟩
  exact Q.externalNetNiltest_complexity (f x) K (hcap x) (hLip x) 1
    ((Nat.cast_nonneg _).trans hGeo.1) hGeo hK

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedExternalCandidateFixedLawSpatialFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

noncomputable section

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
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

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {Ω Freq Bin : Type} [Fintype Ω] [Fintype Bin] [Nonempty Bin]
    {LG LM : Type} [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d t rank : ℕ} (D : RationalFilteredNilmanifold LG s d)
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {cost : ℝ} (C : Ω → AllocatedExternalLocalChart (E := Deck) A cost)
    (candidate : ∀ a, AllocatedExternalLocalCandidate (C a) D Fmark φ marked)
    (hξ1 : ξ ≤ 1)

theorem exists_fixedLaw_spatial_native_family
    (external : Freq → integerBox N → D.Niltest (fullTaggedVariableWeight (X := X) J))
    (representative : Bin → integerBox N)
    (eta : Freq → LG →ₗ[ℚ] ℚ)
    {p pLocal pNative r inputBound ε δ coefficientBound termBound : ℝ}
    (hcomplex : ∀ f x, (external f x).ComplexityLE pLocal)
    (hnet : ∀ f x, ∃ i, ∀ y, ‖(external f x).observable y -
      (external f (representative i)).observable y‖ ≤ ε)
    (input : integerBox N → ℂ)
    (models : (Freq × Bin) → CenteredForecastModel (integerBox N))
    (periodCap coverCap : ℝ) (Lip : ℝ≥0)
    (hnativeModels : ∀ branch i, (models branch).models i ∈
      twistedNativeSampleFunctions (fun _ : X => 1) s pNative
        (fun x : integerBox N => x.val)
        (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
          (x : integerBox N) => twist.eval N poly x.val))
    (hmodel : ∀ branch, externalNetMaskFamily (fun f x => (external f x).observable)
        (fun f i => (external f (representative i)).observable) hnet input branch =
      (∑ i, (models branch).coefficient i • (models branch).models i) + (models branch).residual)
    (hcoefficient : ∀ branch, (∑ i, |(models branch).coefficient i|) ≤ coefficientBound)
    (hterms : ∀ branch, ((models branch).nterms : ℝ) ≤ termBound)
    (hM : 0 < coefficientBound) (hterm : 1 ≤ termBound)
    (code : Fin rank → Option Freq)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (hB : 0 ≤ inputBound) (hδ : 0 < δ) (herror : inputBound * ε ≤ δ / 2)
    (hinput : ∀ x, ‖input x‖ ≤ inputBound)
    {Eres sliceBudget testBudget : ℝ}
    (hcost0 : 0 ≤ cost)
    (hshort : ∀ a ∈ H, ∀ i : {i // ¬(C a).keep i},
      (A.sides i.val : ℝ) ≤ Real.exp cost)
    (hSliceBudget : cost ≤ sliceBudget) (hTestBudget : pLocal ≤ testBudget)
    (hUniform : ∀ a ∈ H, ∀ f i,
      ∀ packet : UniversalLocalMajorSliceTest A.sides s sliceBudget testBudget,
        ‖𝔼 site ∈ packet.slice.subtypeSites,
          (models (f, i)).residual (A.boxedPhysical hξ1 (C a).path site) *
            packet.weight site.val‖ ≤ Real.exp (-Eres))
    (hresBudget : Real.exp (pLocal - Eres) ≤ (δ / (2 * Fintype.card Bin)) / 2)
    (hscore : ∀ a ∈ H, ∀ i f, code i = some f → δ ≤
      ‖(C a).localLaw.complexMean (fun site =>
        input (A.boxedPhysical hξ1 (C a).path site) *
          (external f (A.boxedPhysical hξ1 (C a).path site)).observable
            ((candidate a).siteValue site))‖)
    (hcorrBudget : Real.exp (-r) ≤ (δ / (2 * Fintype.card Bin)) / (2 * coefficientBound))
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ a, (C a).keep = keep)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ1 : τ ≤ 1) (hσ1 : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : 0 ≤ p) (hpLocal : 0 ≤ pLocal) (hr : 0 ≤ r)
    (hcost : cost ≤ p) (hlocal : pLocal ≤ p) (hnative : pNative ≤ p)
    (hperiod : periodCap * coverCap ≤ Real.exp p)
    (hvariation : (Lip : ℝ) * (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
      ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤ Real.exp p)
    (hetaHeight : ∀ f i, rationalLogHeight (eta f (D.basis i)) ≤ p)
    (hvertical : ∀ f x z, z ∈ D.filtration.realification.subgroup s → ∀ y,
      (external f x).observable (z • y) = CircleFourier.character
        ((realifyFunctional (eta f) z.coord : ℝ) : CircleFourier.Circle) *
          (external f x).observable y)
    (hK : (Fintype.card {i // keep i} : ℝ) ≤ p) :
    ∃ (retained : Finset Ω), retained ⊆ H ∧ 0 < outer.mass retained ∧
      outer.mass H / ((Fintype.card Bin : ℝ) ^ rank * termBound ^ rank) ≤ outer.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω
          (KernelProjectionPresentPivot code) D Fmark φ marked keep cost p pLocal pNative r
          periodCap coverCap Lip,
        F.sourceChart = C ∧ (∀ a, HEq (F.sourceCandidate a) (candidate a)) ∧
        F.η = (fun k => eta (kernelProjectionSelectedPivot code k)) ∧
        ∀ a ∈ retained, ∀ k, Real.exp (-r) ≤ ‖F.correlation a k‖ := by
  have hresidual : ∀ a ∈ H, ∀ f i,
      ‖(C a).localLaw.complexMean (fun site =>
        (models (f, i)).residual (A.boxedPhysical hξ1 (C a).path site) *
          (external f (representative i)).observable ((candidate a).siteValue site))‖ ≤
            (δ / (2 * Fintype.card Bin)) / 2 := by
    intro a ha f i
    exact ((candidate a).localLaw_residual_le_exp_of_universal_native_budget
      (external f (representative i)) (hcomplex f _) hcost0 (hshort a ha)
      hSliceBudget hTestBudget
      (fun site => (models (f, i)).residual (A.boxedPhysical hξ1 (C a).path site))
      (hUniform a ha f i)).trans hresBudget
  obtain ⟨chosen, twist, value, native, retained, hsub, hpos, hmass, _, hcorr⟩ :=
    exists_external_kernel_precenter_native_point_partners D external representative hcomplex hnet
      input models (fun _ : X => 1) s pNative (fun x : integerBox N => x.val)
      (fun (twist : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
        (x : integerBox N) => twist.eval N poly x.val)
      hnativeModels hmodel hcoefficient hterms hM hterm code outer H hH
      (fun a => (C a).localLaw) (fun a => (candidate a).siteValue)
      (fun a => A.boxedPhysical hξ1 (C a).path)
      hB hδ herror hinput hresidual hscore
  let F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω
      (KernelProjectionPresentPivot code) D Fmark φ marked keep cost p pLocal pNative r
      periodCap coverCap Lip := {
    hpoly := hpoly
    hτ1 := hτ1
    hξ := hξ1
    hσ1 := hσ1
    Cgeo := Cgeo
    hCgeo := hCgeo
    hchart := hchart
    hsmall := hsmall
    sourceChart := C
    keep_eq := hkeep
    sourceCandidate := candidate
    reference := fun _ k => external (kernelProjectionSelectedPivot code k) (representative (chosen k))
    nativeValue := value
    native := native
    twist := fun _ => twist
    hp := hp
    hpLocal := hpLocal
    hr := hr
    hcost := hcost
    hlocal := hlocal
    hnative := hnative
    hperiod := by
      intro a k
      rw [Nat.cast_mul]
      exact (mul_le_mul (twist k).modulus_bound (twist k).cover_bound
        (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (twist k).modulus_bound)).trans hperiod
    hvariation := hvariation
    hV := fun _ k => hcomplex _ _
    η := fun k => eta (kernelProjectionSelectedPivot code k)
    hηheight := fun k i => hetaHeight _ i
    hη := fun _ k => hvertical _ _
    hK := hK }
  refine ⟨retained, hsub, hpos, hmass, F, rfl, (fun _ => HEq.rfl), rfl, ?_⟩
  intro a ha k
  apply hcorrBudget.trans
  simpa only [AllocatedExternalCandidateSpatialNativeFamily.correlation,
    AllocatedExternalCandidateSpatialNativeFamily.sitePhysicalBox, F, boxedPhysical, mul_assoc, mul_left_comm, mul_comm]
    using hcorr a ha k

end AllocatedExternalCandidateSampler
end
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedExternalCandidateSpatialNativeFrequencyTransport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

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

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {A} {Deck : Fin m → Type*} {Ω Pivot : Type*} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ t : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM t} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

def withFrequencies (eta : Pivot → LG →ₗ[ℚ] ℚ) (h : F.η = eta) :
    AllocatedExternalCandidateSpatialNativeFamily A Deck Ω Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip :=
  { F with
    η := eta
    hηheight := by simpa only [← h] using F.hηheight
    hη := by simpa only [← h] using F.hη }

variable (eta : Pivot → LG →ₗ[ℚ] ℚ) (h : F.η = eta)

@[simp] theorem withFrequencies_eta : (F.withFrequencies eta h).η = eta := rfl

@[simp] theorem withFrequencies_sourceChart :
    (F.withFrequencies eta h).sourceChart = F.sourceChart := rfl

@[simp] theorem withFrequencies_sourceCandidate :
    (F.withFrequencies eta h).sourceCandidate = F.sourceCandidate := rfl

@[simp] theorem withFrequencies_reference :
    (F.withFrequencies eta h).reference = F.reference := rfl

@[simp] theorem withFrequencies_nativeValue :
    (F.withFrequencies eta h).nativeValue = F.nativeValue := rfl

@[simp] theorem withFrequencies_native :
    (F.withFrequencies eta h).native = F.native := rfl

@[simp] theorem withFrequencies_twist :
    (F.withFrequencies eta h).twist = F.twist := rfl

@[simp] theorem withFrequencies_chart (a : Ω) :
    (F.withFrequencies eta h).chart a = F.chart a := rfl

@[simp] theorem withFrequencies_candidate (a : Ω) :
    (F.withFrequencies eta h).candidate a = F.candidate a := rfl

@[simp] theorem withFrequencies_localTest (a : Ω) (j : Pivot) :
    (F.withFrequencies eta h).localTest a j = F.localTest a j := rfl

@[simp] theorem withFrequencies_jointOrbit (a : Ω) :
    (F.withFrequencies eta h).jointOrbit a = F.jointOrbit a := rfl

@[simp] theorem withFrequencies_physicalBox (a : Ω)
    (u : integerBox (fun i : {i // keep i} => A.sides i.val)) :
    (F.withFrequencies eta h).physicalBox a u = F.physicalBox a u := rfl

@[simp] theorem withFrequencies_sitePhysicalBox (a : Ω) (site : A.Site) :
    (F.withFrequencies eta h).sitePhysicalBox a site = F.sitePhysicalBox a site := rfl

@[simp] theorem withFrequencies_correlation (a : Ω) (j : Pivot) :
    (F.withFrequencies eta h).correlation a j = F.correlation a j := rfl

theorem withFrequencies_withBudget (q : ℝ) (hpq : p ≤ q) :
    (F.withFrequencies eta h).withBudget q hpq =
      (F.withBudget q hpq).withFrequencies eta h := rfl

theorem withFrequencies_withFactorBudget :
    (F.withFrequencies eta h).withFactorBudget =
      F.withFactorBudget.withFrequencies eta h := rfl

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

end OAI
end

