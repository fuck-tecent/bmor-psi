import Conjectures.Erdos.ProgressionsPort.G0196
import Conjectures.Erdos.ProgressionsPort.G0197

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCandidateInnerSourceGain
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

theorem preparedFiniteForwardFixedCenterThreshold_le_seed_half
    (A : ℕ) (constants : ℕ → ℕ) (stage : ℕ)
    {x gainLog stageLog : ℝ} (hA : 2 ≤ A) (hx : 0 ≤ x)
    (hg : 0 ≤ gainLog) (hs : 0 ≤ stageLog) :
    Real.exp (-(2 * preparedFiniteForwardModelPrecision A constants stage x gainLog stageLog +
      4 * preparedFiniteForwardWork A constants stage x + 8)) ≤ Real.exp (-x) / 2 := by
  have hwork : x + 1 ≤ preparedFiniteForwardWork A constants stage x := by
    simpa only [Nat.cast_one, pow_one] using
      preparedFiniteForward_shiftedPower_le_work A 1 constants stage hA (by omega) hx
  have hw0 := preparedFiniteForwardWork_nonneg A constants stage hx
  have hprefix := (preparedFiniteForward_prefix_bounds A constants stage hx).2.1
  have hfloor : x + 1 ≤
      2 * preparedFiniteForwardModelPrecision A constants stage x gainLog stageLog +
        4 * preparedFiniteForwardWork A constants stage x + 8 := by
    unfold preparedFiniteForwardModelPrecision
    linarith only [hwork, hw0, hprefix, hg, hs]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hhalf : 2 * Real.exp (-(x + 1)) ≤ Real.exp (-x) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-(x + 1)) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ht := Real.exp_le_exp.mpr (neg_le_neg hfloor)
  linarith only [ht, hhalf]

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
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
    {sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler.InnerSourceProfile

noncomputable def raise_gain {degree : ℕ} (P : sampler.InnerSourceProfile degree)
    (gain : ℝ) (hgain : P.gainLog ≤ gain) (hgainx : gain ≤ P.x)
    (hloss : ∀ r < degree, P.detectionLoss r ≤ Real.exp (-gain) / 2) :
    sampler.InnerSourceProfile degree := by
  refine { P with
    gainLog := gain
    gain_range := ⟨P.gain_range.1.trans hgain, hgainx⟩
    source_bound := ?_
    loss_bound := hloss
  }
  intro r hr
  apply (P.source_bound r hr).trans
  have hsource0 := (preparedFiniteForward_model_precision_bounds
    P.scheduleExponent AllocatedExternalCandidateSampler.degreeSourceCountConstants r
    P.x_nonneg P.gain_range P.stage_range).2.1
  have hwork0 := preparedFiniteForwardWork_nonneg P.scheduleExponent
    AllocatedExternalCandidateSampler.degreeSourceCountConstants r P.x_nonneg
  apply pow_le_pow_left₀ (add_nonneg (add_nonneg hsource0 hwork0) (Nat.cast_nonneg _))
  unfold preparedFiniteForwardSourcePrecision preparedFiniteForwardModelPrecision
  linarith only [hgain]

noncomputable def with_gain_detection {degree : ℕ} (P : sampler.InnerSourceProfile degree)
    (gain : ℝ) (hgain : P.gainLog ≤ gain) (hgainx : gain ≤ P.x)
    (loss : ℕ → ℝ) (hzero : ∀ r < degree, 0 ≤ loss r)
    (hloss : ∀ r < degree, loss r ≤ Real.exp (-gain) / 2)
    (hdetect : ∀ r < degree, sampler.NativeDetection r
      (allocatedCandidateStageSlice degree m P.Cprimitive
        (preparedFiniteForwardParameter P.scheduleExponent
          AllocatedExternalCandidateSampler.degreeSourceCountConstants r P.x))
      (P.pTest r) (P.sourceNative r) (loss r)) :
    sampler.InnerSourceProfile degree := by
  have hweaken : Real.exp (-gain) / 2 ≤ Real.exp (-P.gainLog) / 2 :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hgain)) (by norm_num)
  let Q : sampler.InnerSourceProfile degree := { P with
    detectionLoss := loss
    loss_nonneg := hzero
    loss_bound := fun r hr => (hloss r hr).trans hweaken
    detection := hdetect
  }
  exact Q.raise_gain gain hgain hgainx hloss

end AllocatedExternalCandidateSampler.InnerSourceProfile
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCandidateTerminalNextWork
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_allocatedCandidateTerminalFullInput_forward_budget
    (s m Cprimitive A : ℕ) (stageCountConstant : ℕ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      allocatedCandidateTerminalFullInput s m Cprimitive x
        (preparedFiniteForwardWork A stageCountConstant s x)
        (preparedFiniteForwardCumulative A stageCountConstant s x) ≤ (x + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let cumulative : Polynomial ℕ :=
    ∑ j ∈ Finset.range s, preparedFiniteForwardCapPolynomial A stageCountConstant j
  let Q : Polynomial ℕ := cumulative + ((cumulative + 2) ^ 2 + 2) ^ 63
  let B : Polynomial ℕ := 2 * cumulative + (Q + 2) ^ 10 + (Q + 2) ^ 8 + 1
  let P : Polynomial ℕ :=
    (X + Polynomial.C Cprimitive) ^ Cprimitive + X +
      preparedFiniteForwardWorkPolynomial A stageCountConstant s +
      Polynomial.C s * Polynomial.C m * B + B + Polynomial.C s + Polynomial.C m + 10
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hcumulative : cumulative.eval₂ (Nat.castRingHom ℝ) x =
      preparedFiniteForwardCumulative A stageCountConstant s x := by
    simp only [cumulative, Polynomial.eval₂_finsetSum, preparedFiniteForwardCumulative,
      preparedFiniteForwardCap]
  have hB : B.eval₂ (Nat.castRingHom ℝ) x =
      certifiedAffineCenterBudget (preparedFiniteForwardCumulative A stageCountConstant s x) := by
    simp only [B, Q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_ofNat, Polynomial.eval₂_one, hcumulative, certifiedAffineCenterBudget]
  simpa only [P, X, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Nat.coe_castRingHom,
    hB, allocatedCandidateTerminalFullInput, preparedFiniteForwardWork] using hbudget x hx

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

private noncomputable def terminalAffinePolynomial : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + ((X + 2) ^ 2 + 2) ^ 63
  2 * X + (Q + 2) ^ 10 + (Q + 2) ^ 8 + 1

private theorem terminalAffinePolynomial_eval (x : ℝ) :
    terminalAffinePolynomial.eval₂ (Nat.castRingHom ℝ) x = certifiedAffineCenterBudget x := by
  simp only [terminalAffinePolynomial, certifiedAffineCenterBudget, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_one]

private noncomputable def terminalUniformPolynomial (s m Cprimitive : ℕ) : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C Cprimitive) ^ Cprimitive + Polynomial.X + Polynomial.X +
    Polynomial.C s * Polynomial.C m * terminalAffinePolynomial + terminalAffinePolynomial +
    Polynomial.C s + Polynomial.C m + 10

private theorem terminalUniformPolynomial_eval (s m Cprimitive : ℕ) (x : ℝ) :
    (terminalUniformPolynomial s m Cprimitive).eval₂ (Nat.castRingHom ℝ) x =
      allocatedCandidateTerminalFullInput s m Cprimitive x x x := by
  simp only [terminalUniformPolynomial, allocatedCandidateTerminalFullInput,
    Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Nat.coe_castRingHom,
    terminalAffinePolynomial_eval]

attribute [local irreducible] certifiedAffineCenterBudget
  preparedFiniteForwardParameter preparedFiniteForwardWork preparedFiniteForwardCap
  preparedFiniteForwardBranch preparedFiniteForwardCumulative

private theorem terminalFullInput_le_uniform (s m Cprimitive : ℕ)
    {x work cumulative u : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ cumulative)
    (hxu : x ≤ u) (hwu : work ≤ u) (hcu : cumulative ≤ u) :
    allocatedCandidateTerminalFullInput s m Cprimitive x work cumulative ≤
      (terminalUniformPolynomial s m Cprimitive).eval₂ (Nat.castRingHom ℝ) u := by
  have hB : certifiedAffineCenterBudget cumulative ≤ certifiedAffineCenterBudget u := by
    simpa only [terminalAffinePolynomial_eval] using
      natPolynomial_eval_mono_nonneg terminalAffinePolynomial hc hcu
  rw [terminalUniformPolynomial_eval]
  unfold allocatedCandidateTerminalFullInput
  gcongr

theorem exists_allocatedCandidateTerminalFullInput_polynomial_next_work
    (s m Cprimitive : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (stageCountConstant : ℕ → ℕ) {x : ℝ},
      C ≤ A → 0 ≤ x →
      P.eval₂ (Nat.castRingHom ℝ)
        (allocatedCandidateTerminalFullInput s m Cprimitive x
          (preparedFiniteForwardWork A stageCountConstant s x)
          (preparedFiniteForwardCumulative A stageCountConstant s x)) ≤
        preparedFiniteForwardWork A stageCountConstant (s + 1) x := by
  obtain ⟨C, hC, hcap⟩ := exists_preparedFiniteForward_polynomial_cap
    (P.comp (terminalUniformPolynomial s m Cprimitive))
  refine ⟨C, hC, ?_⟩
  intro A stageCountConstant x hCA hx
  have hA : 2 ≤ A := hC.trans hCA
  have hzero : (0 : ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, hx⟩
  have hprec := preparedFiniteForward_model_precision_bounds A stageCountConstant s hx hzero hzero
  have hprefix := preparedFiniteForward_prefix_bounds A stageCountConstant s hx
  have hwork := preparedFiniteForward_model_scalar_bounds A stageCountConstant s 0 hA hx
    (by simpa only [Nat.cast_zero] using hx)
  let u := preparedFiniteForwardSourcePrecision A stageCountConstant s x 0 0 +
    preparedFiniteForwardWork A stageCountConstant s x
  have hwu : preparedFiniteForwardWork A stageCountConstant s x ≤ u :=
    le_add_of_nonneg_left hprec.2.1
  have hxu : x ≤ u :=
    (le_preparedFiniteForwardParameter A stageCountConstant s hx).trans (hwork.2.1.trans hwu)
  have hcu : preparedFiniteForwardCumulative A stageCountConstant s x ≤ u :=
    hprefix.1.2.trans (hwork.2.1.trans hwu)
  have hinput := terminalFullInput_le_uniform s m Cprimitive hx hprefix.1.1 hxu hwu hcu
  have hinput0 :=
    (allocatedCandidateTerminalFullInput_bounds s m Cprimitive hx hwork.1 hprefix.1.1).1
  have hP := natPolynomial_eval_mono_nonneg P hinput0 hinput
  have hcapP : P.eval₂ (Nat.castRingHom ℝ)
      ((terminalUniformPolynomial s m Cprimitive).eval₂ (Nat.castRingHom ℝ) u) ≤
        preparedFiniteForwardCap A stageCountConstant s x := by
    simpa only [Polynomial.eval₂_comp, u] using hcap A stageCountConstant s hCA hx hzero hzero
  have hnext := preparedFiniteForward_model_scalar_bounds A stageCountConstant (s + 1) 0 hA hx
    (by simpa only [Nat.cast_zero] using hx)
  have hcapNext : preparedFiniteForwardCap A stageCountConstant s x ≤
      preparedFiniteForwardParameter A stageCountConstant (s + 1) x := by
    rw [preparedFiniteForwardParameter_succ]
    have hb := preparedFiniteForwardParameter_nonneg A stageCountConstant s hx
    have hbranch := preparedFiniteForwardBranch_nonneg A stageCountConstant s hx
    linarith only [hb, hbranch]
  exact (hP.trans hcapP).trans (hcapNext.trans hnext.2.1)

theorem exists_allocatedCandidateTerminalFullInput_next_work (s m Cprimitive : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ) (stageCountConstant : ℕ → ℕ) {x : ℝ},
      C ≤ A → 0 ≤ x →
      allocatedCandidateTerminalFullInput s m Cprimitive x
        (preparedFiniteForwardWork A stageCountConstant s x)
        (preparedFiniteForwardCumulative A stageCountConstant s x) ≤
        preparedFiniteForwardWork A stageCountConstant (s + 1) x := by
  simpa only [Polynomial.eval₂_X] using
    exists_allocatedCandidateTerminalFullInput_polynomial_next_work s m Cprimitive Polynomial.X

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCandidateNestedTerminalUniformLayersBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

private noncomputable def uniformLayersAffinePolynomial : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + ((X + 2) ^ 2 + 2) ^ 63
  2 * X + (Q + 2) ^ 10 + (Q + 2) ^ 8 + 1

private theorem uniformLayersAffinePolynomial_eval (x : ℝ) :
    uniformLayersAffinePolynomial.eval₂ (Nat.castRingHom ℝ) x =
      certifiedAffineCenterBudget x := by
  simp only [uniformLayersAffinePolynomial, certifiedAffineCenterBudget,
    Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Polynomial.eval₂_one]

private noncomputable def uniformLayersTerminalPolynomial (s Cprimitive : ℕ) : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C Cprimitive) ^ Cprimitive + Polynomial.X + Polynomial.X +
    Polynomial.C s * Polynomial.X * uniformLayersAffinePolynomial +
    uniformLayersAffinePolynomial + Polynomial.C s + Polynomial.X + 10

private theorem uniformLayersTerminalPolynomial_eval (s Cprimitive : ℕ) (x : ℝ) :
    (uniformLayersTerminalPolynomial s Cprimitive).eval₂ (Nat.castRingHom ℝ) x =
      (x + Cprimitive) ^ Cprimitive + x + x +
        s * x * certifiedAffineCenterBudget x + certifiedAffineCenterBudget x + s + x + 10 := by
  simp only [uniformLayersTerminalPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
    Nat.coe_castRingHom, uniformLayersAffinePolynomial_eval]

attribute [local irreducible] certifiedAffineCenterBudget
  preparedFiniteForwardParameter preparedFiniteForwardWork preparedFiniteForwardCap
  preparedFiniteForwardBranch preparedFiniteForwardCumulative

private theorem terminalFullInput_le_uniformLayers (s m Cprimitive : ℕ)
    {x work cumulative u : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ cumulative)
    (hmx : (m : ℝ) ≤ x) (hxu : x ≤ u) (hwu : work ≤ u) (hcu : cumulative ≤ u) :
    allocatedCandidateTerminalFullInput s m Cprimitive x work cumulative ≤
      (uniformLayersTerminalPolynomial s Cprimitive).eval₂ (Nat.castRingHom ℝ) u := by
  have hmu : (m : ℝ) ≤ u := hmx.trans hxu
  have hu : 0 ≤ u := hx.trans hxu
  have hB : certifiedAffineCenterBudget cumulative ≤ certifiedAffineCenterBudget u := by
    simpa only [uniformLayersAffinePolynomial_eval] using
      natPolynomial_eval_mono_nonneg uniformLayersAffinePolynomial hc hcu
  have hB0 : 0 ≤ certifiedAffineCenterBudget cumulative := by
    simpa only [uniformLayersAffinePolynomial_eval] using
      natPolynomial_eval_nonneg uniformLayersAffinePolynomial hc
  have hBu0 : 0 ≤ certifiedAffineCenterBudget u := hB0.trans hB
  rw [uniformLayersTerminalPolynomial_eval]
  unfold allocatedCandidateTerminalFullInput
  gcongr

private theorem exists_terminalFullInput_uniformLayers_polynomial_next_work
    (s Cprimitive : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (m A : ℕ) (constants : ℕ → ℕ) {x : ℝ},
      C ≤ A → 0 ≤ x → (m : ℝ) ≤ x →
      P.eval₂ (Nat.castRingHom ℝ)
        (allocatedCandidateTerminalFullInput s m Cprimitive x
          (preparedFiniteForwardWork A constants s x)
          (preparedFiniteForwardCumulative A constants s x)) ≤
        preparedFiniteForwardWork A constants (s + 1) x := by
  obtain ⟨C, hC, hcap⟩ := exists_preparedFiniteForward_polynomial_cap
    (P.comp (uniformLayersTerminalPolynomial s Cprimitive))
  refine ⟨C, hC, ?_⟩
  intro m A constants x hCA hx hmx
  have hA : 2 ≤ A := hC.trans hCA
  have hzero : (0 : ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, hx⟩
  have hprec := preparedFiniteForward_model_precision_bounds A constants s hx hzero hzero
  have hprefix := preparedFiniteForward_prefix_bounds A constants s hx
  have hwork := preparedFiniteForward_model_scalar_bounds A constants s 0 hA hx
    (by simpa only [Nat.cast_zero] using hx)
  let u := preparedFiniteForwardSourcePrecision A constants s x 0 0 +
    preparedFiniteForwardWork A constants s x
  have hwu : preparedFiniteForwardWork A constants s x ≤ u :=
    le_add_of_nonneg_left hprec.2.1
  have hxu : x ≤ u :=
    (le_preparedFiniteForwardParameter A constants s hx).trans (hwork.2.1.trans hwu)
  have hcu : preparedFiniteForwardCumulative A constants s x ≤ u :=
    hprefix.1.2.trans (hwork.2.1.trans hwu)
  have hinput := terminalFullInput_le_uniformLayers s m Cprimitive hx hprefix.1.1
    hmx hxu hwu hcu
  have hinput0 :=
    (allocatedCandidateTerminalFullInput_bounds s m Cprimitive hx hwork.1 hprefix.1.1).1
  have hP := natPolynomial_eval_mono_nonneg P hinput0 hinput
  have hcapP : P.eval₂ (Nat.castRingHom ℝ)
      ((uniformLayersTerminalPolynomial s Cprimitive).eval₂ (Nat.castRingHom ℝ) u) ≤
        preparedFiniteForwardCap A constants s x := by
    simpa only [Polynomial.eval₂_comp, u] using hcap A constants s hCA hx hzero hzero
  have hnext := preparedFiniteForward_model_scalar_bounds A constants (s + 1) 0 hA hx
    (by simpa only [Nat.cast_zero] using hx)
  have hcapNext : preparedFiniteForwardCap A constants s x ≤
      preparedFiniteForwardParameter A constants (s + 1) x := by
    rw [preparedFiniteForwardParameter_succ]
    have hb := preparedFiniteForwardParameter_nonneg A constants s hx
    have hbranch := preparedFiniteForwardBranch_nonneg A constants s hx
    linarith only [hb, hbranch]
  exact (hP.trans hcapP).trans (hcapNext.trans hnext.2.1)

theorem exists_allocatedCandidateNestedTerminal_uniformLayers_polynomial_budget
    (s Cprimitive : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (m A : ℕ) (constants : ℕ → ℕ) (innerDepth outer : ℕ) {x : ℝ},
        C ≤ A → s + 1 ≤ innerDepth → 0 ≤ x →
        (m : ℝ) ≤ candidateNestedForwardSeed A constants innerDepth outer x →
        let seed := candidateNestedForwardSeed A constants innerDepth outer x
        P.eval₂ (Nat.castRingHom ℝ)
          (allocatedCandidateTerminalFullInput s m Cprimitive seed
            (preparedFiniteForwardWork A constants s seed)
            (preparedFiniteForwardCumulative A constants s seed)) ≤
          candidateNestedForwardSeed A constants innerDepth (outer + 1) x := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_terminalFullInput_uniformLayers_polynomial_next_work s Cprimitive P
  refine ⟨C, hC, ?_⟩
  intro m A constants innerDepth outer x hCA hdepth hx hm seed
  have hseed : 0 ≤ seed := candidateNestedForwardSeed_nonneg A constants innerDepth outer hx
  exact (hbound m A constants hCA hseed hm).trans
    (candidateNestedForwardWork_le_next_seed A constants innerDepth outer (s + 1) hx hdepth)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarBaseAllowancePowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

private theorem shifted_source_power_le {p : ℝ} (hp : 2 ≤ p) (H C : ℕ) :
    ((p + 2) ^ H + 2) ^ C ≤ (p + 2) ^ ((H + 1) * C) := by
  have hb : 1 ≤ (p + 2) ^ H := one_le_pow₀ (by linarith)
  have hshift : (p + 2) ^ H + 2 ≤ (p + 2) ^ (H + 1) := by
    rw [pow_succ']
    nlinarith
  calc
    _ ≤ ((p + 2) ^ (H + 1)) ^ C := pow_le_pow_left₀ (by positivity) hshift C
    _ = _ := (pow_mul _ _ _).symm

theorem exists_scalarBaseAllowance_power
    (s exponent innerDepth basePower shapePower nativeC lowerExponent : ℕ) :
    ∃ H : ℕ, 1 ≤ H ∧ basePower ≤ H ∧ (shapePower + 1) * nativeC ≤ H ∧
      lowerExponent ≤ H ∧ ∀ {p : ℝ}, 2 ≤ p →
        (((p + 2) ^ shapePower + 2) ^ nativeC ≤ (p + 2) ^ H) ∧
        candidateDegreeReturnBudget s
          (candidateNestedForwardSeed exponent
            AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * s)
            ((p + 2) ^ basePower)) ≤ (p + 2) ^ H := by
  obtain ⟨Creturn, _, hReturn⟩ := exists_candidateNestedDegreeReturn_power_budget
    s exponent AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth
  let H := 1 + basePower + (shapePower + 1) * nativeC + lowerExponent +
    (basePower + 1) * Creturn
  have hbase : basePower ≤ H := by dsimp only [H]; omega
  have hshape : (shapePower + 1) * nativeC ≤ H := by dsimp only [H]; omega
  have hlower : lowerExponent ≤ H := by dsimp only [H]; omega
  have hreturn : (basePower + 1) * Creturn ≤ H := by dsimp only [H]; omega
  refine ⟨H, by dsimp only [H]; omega, hbase, hshape, hlower, ?_⟩
  intro p hp
  have hpone : 1 ≤ p + 2 := by linarith
  refine ⟨(shifted_source_power_le hp shapePower nativeC).trans
    (pow_le_pow_right₀ hpone hshape), ?_⟩
  exact (hReturn (by positivity : 0 ≤ (p + 2) ^ basePower)).trans
    ((shifted_source_power_le hp basePower Creturn).trans
      (pow_le_pow_right₀ hpone hreturn))

theorem exists_scalarBaseAllowance_power_of_le
    (s exponent innerDepth basePower shapePower nativeC lowerExponent : ℕ) :
    ∃ H : ℕ, 1 ≤ H ∧ basePower ≤ H ∧ (shapePower + 1) * nativeC ≤ H ∧
      lowerExponent ≤ H ∧ ∀ {p shape : ℝ}, 2 ≤ p →
        0 ≤ shape → shape ≤ (p + 2) ^ shapePower →
        (shape + 2) ^ nativeC ≤ (p + 2) ^ H ∧
        candidateDegreeReturnBudget s
          (candidateNestedForwardSeed exponent
            AllocatedExternalCandidateSampler.degreeSourceCountConstants innerDepth (2 * s)
            ((p + 2) ^ basePower)) ≤ (p + 2) ^ H := by
  obtain ⟨H, hH, hbase, hshape, hlower, hbound⟩ :=
    exists_scalarBaseAllowance_power s exponent innerDepth basePower shapePower nativeC lowerExponent
  refine ⟨H, hH, hbase, hshape, hlower, ?_⟩
  intro p shape hp hshape0 hshapeBound
  exact ⟨(pow_le_pow_left₀ (by linarith : 0 ≤ shape + 2)
    (add_le_add hshapeBound (le_refl (2 : ℝ))) nativeC).trans (hbound hp).1, (hbound hp).2⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ScalarEndpointLatePrimeCommonSide
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical BigOperators

theorem exists_scalarEndpoint_late_prime_common_side
    (n scalarE scalarC scalarF inputPower earlyExponent : ℕ)
    (hn : 2 ≤ n) (hE : 2 ≤ scalarE) (hC : 2 ≤ scalarC) (_hF : 2 ≤ scalarF)
    (hInput : max 1 earlyExponent ≤ inputPower) :
    ∃ latePower : ℕ, 2 ≤ latePower ∧ ∃ sizePower : ℕ, 2 ≤ sizePower ∧
    ∀ {p : ℝ}, 2 ≤ p →
      let b := (p + 2) ^ inputPower
      let scalarInput := (b + 2) ^ scalarE
      let ratio := unconditionedCommonSideScalarRatio n
      let t := (8 * ((ratio * n : ℕ) + 1 : ℝ) * (scalarInput + 1) + 2) ^ scalarC
      p ≤ t ∧ (p + 2) ^ earlyExponent ≤ t ∧
      (scalarInput + scalarF) ^ scalarF ≤ (p + 2) ^ sizePower ∧
      ∃ (P : Fin n → ℕ) (hprime : ∀ j, (P j).Prime) (S : ℕ),
        S = unconditionedCommonSide P ∧ 0 < S ∧
        Function.Injective P ∧ (∀ i j, P i ≤ 2 ^ (n + 1) * P j) ∧
        (∀ j, Real.exp p ≤ (P j : ℝ) ∧ P j ≤ S) ∧
        (∀ j, Real.exp t ≤ (P j : ℝ) ∧ (P j : ℝ) ≤ Real.exp (t + (n : ℝ) + 2)) ∧
        (∀ j, (S : ℝ) / (P j : ℝ) ≤ Real.exp (unconditionedCommonSideExtra n)) ∧
        Real.exp t ≤ (S : ℝ) ∧ (S : ℝ) ≤ (ratio : ℝ) * Real.exp t ∧
        (S : ℝ) ≤ Real.exp ((p + 2) ^ latePower) ∧
        ∀ nX : ℕ, (nX : ℝ) ≤ p →
          let : ∀ j, NeZero (P j) := fun j => ⟨(hprime j).ne_zero⟩
          unconditionedSpatialWidthCutoff ((n : ℝ) * (S : ℝ))
            (unconditionedSpatialTrimFraction nX (Real.exp (-p)))
            (unconditionedCollisionWidth P (Real.exp (-p))) ≤ Real.exp ((p + 2) ^ sizePower) := by
  let ratio := unconditionedCommonSideScalarRatio n
  obtain ⟨A, _, hChoose⟩ := exists_unconditioned_late_prime_common_side_budget n
  obtain ⟨latePower, hLate, hScale⟩ :=
    exists_scalarEndpointScale_power_budget n ratio scalarE scalarC inputPower earlyExponent hE hC hInput
  obtain ⟨sizePower, hSize, hCutoff⟩ :=
    exists_scalarLatePrimeCutoff_composite_power_budget n ratio scalarE scalarC scalarF A inputPower
  refine ⟨latePower, hLate, sizePower, hSize, ?_⟩
  intro p hp b scalarInput ratio' t
  have hScale' := hScale p hp
  change p ≤ t ∧ (p + 2) ^ earlyExponent ≤ t ∧
    (ratio' : ℝ) * Real.exp t ≤ Real.exp ((p + 2) ^ latePower) at hScale'
  have hCutoff' := hCutoff p hp
  change (scalarInput + scalarF) ^ scalarF ≤ (p + 2) ^ sizePower ∧
    (t + 2) ^ A ≤ (p + 2) ^ sizePower at hCutoff'
  refine ⟨hScale'.1, hScale'.2.1, hCutoff'.1, ?_⟩
  obtain ⟨P, hprime, S, hinj, hcompare, hrange, hearly, hS, hSpos, hleS,
    _, _, hWidth⟩ := hChoose p t hp hScale'.1
  have hSeq : S = unconditionedCommonSide P := hS
  have ht0 : 0 ≤ t := (by linarith : 0 ≤ p).trans hScale'.1
  have hSup : (S : ℝ) ≤ (ratio' : ℝ) * Real.exp t := by
    rw [hSeq]
    exact unconditionedCommonSide_scalar_bound_of_range P ht0 (fun j => (hrange j).2)
  have hSlo : Real.exp t ≤ (S : ℝ) :=
    (hrange (⟨0, by omega⟩ : Fin n)).1.trans
      (Nat.cast_le.mpr (hleS (⟨0, by omega⟩ : Fin n)))
  refine ⟨P, hprime, S, hSeq, hSpos, hinj, hcompare,
    (fun j => ⟨hearly j, hleS j⟩), hrange, ?_, hSlo, hSup,
    hSup.trans hScale'.2.2, ?_⟩
  · intro j
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hprime j).pos)).mpr
    rw [hSeq]
    exact unconditionedCommonSide_le_exp_extra_mul P (fun j => (hprime j).pos) hcompare j
  · intro nX hnX
    let : ∀ j, NeZero (P j) := fun j => ⟨(hprime j).ne_zero⟩
    exact (hWidth nX hnX).trans (Real.exp_le_exp.mpr hCutoff'.2)

end Erdos3

end

end OAI
end

