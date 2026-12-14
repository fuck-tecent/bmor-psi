import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.CompProdEqIff
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofMeanDecorrelation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.SetAlgebra
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofExt
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofBirkhoffLp
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofConditionalCoordinates
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofIntegrableCorner

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: Codex
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Kernel/Invariant.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The case of `map_condExpKernel_ae_eq_of_invariant` where `m` is a sub-σ-algebra. -/
private theorem map_condExpKernel_ae_eq_of_invariant_of_le
    {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hinv : ∀ s, MeasurableSet[m] s → T ⁻¹' s =ᵐ[μ] s) :
    ∀ᵐ x ∂μ, (condExpKernel μ m x).map T = condExpKernel μ m x := by
  have hid : @Measurable Ω Ω mΩ m id := measurable_id'' hm
  have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    hid.prodMk measurable_id
  have hpair : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) (fun x => (x, T x)) :=
    hid.prodMk hT.measurable
  have hjoint :
      @Measure.map (Ω × Ω) (Ω × Ω) (m.prod mΩ) (m.prod mΩ) (Prod.map id T)
        (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ) =
        @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ := by
    rw [Measure.map_map (measurable_id.prodMap hT.measurable) hdiag]
    simp only [Function.comp_def, Function.diag_apply, Prod.map_apply, id_eq]
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply hpair (hs.prod ht), Measure.map_apply hdiag (hs.prod ht),
      Set.mk_preimage_prod, Set.preimage_id', Set.diag_preimage_prod,
      measure_congr ((hinv s hs).symm.inter .rfl),
      ← Set.preimage_inter, hT.measure_preimage ((hm s hs).inter ht).nullMeasurableSet]
  have hcomp : (μ.trim hm) ⊗ₘ (condExpKernel μ m).map T =
      (μ.trim hm) ⊗ₘ condExpKernel μ m := by
    rw [Measure.compProd_map hT.measurable, compProd_trim_condExpKernel hm, hjoint]
  simpa only [Kernel.map_apply _ hT.measurable] using
    ae_of_ae_trim hm (Kernel.ae_eq_of_compProd_eq hcomp)

/-- Conditioning on events fixed almost surely by a measure-preserving transformation gives
conditional laws that are almost surely invariant under that transformation. -/
theorem map_condExpKernel_ae_eq_of_invariant
    {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hinv : ∀ s, MeasurableSet[m] s → T ⁻¹' s =ᵐ[μ] s) :
    ∀ᵐ x ∂μ, (condExpKernel μ m x).map T = condExpKernel μ m x := by
  rcases isEmpty_or_nonempty Ω with h | _
  · simp [Measure.eq_zero_of_isEmpty μ]
  -- `condExpKernel μ m` only depends on the sub-σ-algebra `m ⊓ mΩ`.
  have h := map_condExpKernel_ae_eq_of_invariant_of_le (m := m ⊓ mΩ) inf_le_right hT
    fun s hs ↦ hinv s (MeasurableSpace.measurableSet_inf.1 hs).1
  simp only [condExpKernel_apply_eq_condDistrib] at h ⊢
  rwa [inf_right_idem] at h

end TauCeti.Probability

end

/-
Source: https://github.com/google-deepmind/formal-papers/blob/4573418837ba257bb7b870b5536c64527b803642/PaperLib/Probability/Ergodic/ErgodicDecomposition.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

open Filter Function MeasureTheory Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

section GeneratingSetAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {T : Ω → Ω}

private lemma abs_measureReal_inter_preimage_sub_le [IsFiniteMeasure ν]
    (hT : MeasurePreserving T ν ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hTE : T ⁻¹' E = E) (k : ℕ) :
    |ν.real (A ∩ T^[k] ⁻¹' A) - ν.real E| ≤ 2 * ν.real (A ∆ E) := by
  have hTk : MeasurePreserving (T^[k]) ν ν := hT.iterate k
  have hEk : T^[k] ⁻¹' E = E := IsFixedPt.preimage_iterate hTE k
  have hsub : (A ∩ T^[k] ⁻¹' A) ∆ E ⊆ (A ∆ E) ∪ T^[k] ⁻¹' (A ∆ E) := by
    intro x hx
    have hxE : T^[k] x ∈ E ↔ x ∈ E := by rw [← mem_preimage, hEk]
    simp only [mem_symmDiff, mem_inter_iff, mem_union, mem_preimage] at hx ⊢
    grind
  calc
    |ν.real (A ∩ T^[k] ⁻¹' A) - ν.real E|
        ≤ ν.real ((A ∩ T^[k] ⁻¹' A) ∆ E) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            (hA.inter (hTk.measurable hA)).nullMeasurableSet hE.nullMeasurableSet
    _ ≤ ν.real (A ∆ E) + ν.real (T^[k] ⁻¹' (A ∆ E)) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = 2 * ν.real (A ∆ E) := by
          rw [hTk.measureReal_preimage (hA.symmDiff hE).nullMeasurableSet]; ring

/-- **Generating set-algebra criterion for ergodicity on a finite measure space.** If $\mathcal{A}$
is an algebra of sets generating the measurable space on $\Omega$ and $T : \Omega \to \Omega$
preserves a finite measure $\nu$, then $T$ is ergodic with respect to $\nu$ if and only if
$\frac{1}{n}\sum_{k=0}^{n-1} \nu_{\mathbb{R}}(A \cap T^{-k} A)\,\nu_{\mathbb{R}}(\Omega)$ converges
to $\nu_{\mathbb{R}}(A)^2$ for every $A \in \mathcal{A}$. -/
theorem MeasurePreserving.ergodic_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
    [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›) :
    Ergodic T ν ↔
      ∀ A ∈ 𝒜,
        Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ)
          atTop (𝓝 ((ν.real A) ^ 2)) := by
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  refine ⟨fun herg A hA ↦ ?_, fun hlim ↦ ?_⟩
  · simpa only [inter_comm, sq] using
      (hT.ergodic_iff_tendsto_cesaro_measureReal_inter.mp herg) A A (h𝒜_meas hA) (h𝒜_meas hA)
  · refine Ergodic.of_preimage_eq hT fun E hE hTE ↦ ?_
    have hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ ν (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, countable_singleton Set.univ, singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
    have h_eq : (ν.real E) ^ 2 = ν.real E * ν.real Set.univ := by
      suffices hzero : |(ν.real E) ^ 2 - ν.real E * ν.real Set.univ| ≤ 0 from
        sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let M : ℝ := 4 * ν.real Set.univ + 1
      have hM_pos : 0 < M := by positivity
      let δ : ℝ := ε / M
      have hδ_pos : 0 < δ := div_pos hε hM_pos
      obtain ⟨A, hA_mem, hAE_lt⟩ :=
        exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing hcov hgen.symm hE
          (ENNReal.ofReal_pos.mpr hδ_pos)
      have hA_meas : MeasurableSet A := h𝒜_meas hA_mem
      have hAE_real : ν.real (A ∆ E) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ_pos.le hAE_lt.le
      have hces_bound : ∀ᶠ n : ℕ in atTop,
          |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ -
              ν.real E * ν.real Set.univ| ≤ 2 * ν.real (A ∆ E) * ν.real Set.univ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hconst : ν.real E * ν.real Set.univ =
            (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ν.real E * ν.real Set.univ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn_pos.ne', one_mul]
        rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        calc
          (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n,
              (ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ - ν.real E * ν.real Set.univ)|
              ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
                  |ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ - ν.real E * ν.real Set.univ| := by
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (2 * ν.real (A ∆ E) * ν.real Set.univ) := by
                gcongr with k
                rw [← sub_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
                exact mul_le_mul_of_nonneg_right
                  (abs_measureReal_inter_preimage_sub_le hT hA_meas hE hTE k) measureReal_nonneg
          _ = 2 * ν.real (A ∆ E) * ν.real Set.univ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hlim_bound :
          |(ν.real A) ^ 2 - ν.real E * ν.real Set.univ| ≤ 2 * ν.real (A ∆ E) * ν.real Set.univ :=
        le_of_tendsto (((hlim A hA_mem).sub_const (ν.real E * ν.real Set.univ)).abs) hces_bound
      have hsq_bound :
          |(ν.real E) ^ 2 - (ν.real A) ^ 2| ≤ 2 * ν.real (A ∆ E) * ν.real Set.univ := by
        have hfac : (ν.real E) ^ 2 - (ν.real A) ^ 2 =
            (ν.real E - ν.real A) * (ν.real E + ν.real A) := by ring
        have hdiff : |ν.real E - ν.real A| ≤ ν.real (A ∆ E) := by
          rw [abs_sub_comm]
          exact abs_measureReal_sub_le_measureReal_symmDiff
            hA_meas.nullMeasurableSet hE.nullMeasurableSet
        have hsum_nonneg : 0 ≤ ν.real E + ν.real A :=
          by exact add_nonneg measureReal_nonneg measureReal_nonneg
        have hsum_le : ν.real E + ν.real A ≤ 2 * ν.real Set.univ := by
          linarith [measureReal_mono (subset_univ E) (μ := ν),
            measureReal_mono (subset_univ A) (μ := ν)]
        rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
        exact (mul_le_mul hdiff hsum_le hsum_nonneg measureReal_nonneg).trans_eq (by ring)
      calc
        |(ν.real E) ^ 2 - ν.real E * ν.real Set.univ|
            = |((ν.real E) ^ 2 - (ν.real A) ^ 2) +
                ((ν.real A) ^ 2 - ν.real E * ν.real Set.univ)| := by ring_nf
        _ ≤ |(ν.real E) ^ 2 - (ν.real A) ^ 2| +
              |(ν.real A) ^ 2 - ν.real E * ν.real Set.univ| := abs_add_le _ _
        _ ≤ 4 * ν.real (A ∆ E) * ν.real Set.univ := by linarith
        _ ≤ 4 * δ * ν.real Set.univ := by gcongr
        _ ≤ M * δ := by dsimp [M]; nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have hprod : ν.real E * ν.real Eᶜ = 0 := by rw [measureReal_compl hE]; linarith
    rcases mul_eq_zero.mp hprod with hE0 | hEc0
    · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hE0
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inr (ae_iff.mpr (by simpa using hE0.resolve_right (measure_ne_top ν E))))
    · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEc0
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inl (ae_iff.mpr (hEc0.resolve_right (measure_ne_top ν Eᶜ))))

/-- **Generating set-algebra criterion for ergodicity on a probability space.** If $\mathcal{A}$ is
an algebra of sets generating the measurable space on $\Omega$ and $T : \Omega \to \Omega$ preserves
a probability measure $\nu$, then $T$ is ergodic with respect to $\nu$ if and only if
$\frac{1}{n}\sum_{k=0}^{n-1} \nu_{\mathbb{R}}(A \cap T^{-k} A) \to \nu_{\mathbb{R}}(A)^2$ for every
$A \in \mathcal{A}$. -/
theorem MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
    [IsProbabilityMeasure ν] (hT : MeasurePreserving T ν ν) {𝒜 : Set (Set Ω)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›) :
    Ergodic T ν ↔
      ∀ A ∈ 𝒜,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ν.real (A ∩ T^[k] ⁻¹' A))
          atTop (𝓝 ((ν.real A) ^ 2)) := by
  simpa only [probReal_univ, mul_one] using
    hT.ergodic_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜 hgen

end GeneratingSetAlgebra

end MeasureTheory

namespace ProbabilityTheory

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

noncomputable def ergodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    Kernel Ω Ω :=
  (condExpKernel μ (MeasurableSpace.invariants T)).comap id
    (measurable_id'' (MeasurableSpace.invariants_le T))

/-- Definitional expansion of `ProbabilityTheory.ergodicComponentKernel`. -/
lemma ergodicComponentKernel_def (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    ergodicComponentKernel μ T =
      (condExpKernel μ (MeasurableSpace.invariants T)).comap id
        (measurable_id'' (MeasurableSpace.invariants_le T)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ergodicComponentKernel` agrees with
`ProbabilityTheory.condExpKernel` given `MeasurableSpace.invariants T`. -/
lemma ergodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) (ω : Ω) :
    ergodicComponentKernel μ T ω = condExpKernel μ (MeasurableSpace.invariants T) ω := by rfl

/-- `ProbabilityTheory.ergodicComponentKernel` is a Markov kernel. -/
instance instIsMarkovKernelErgodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) : IsMarkovKernel (ergodicComponentKernel μ T) := by
  rw [ergodicComponentKernel_def]; infer_instance

/-- The fiber of `ProbabilityTheory.ergodicComponentKernel` at $\omega \in \Omega$, bundled as an
element of the Giry space `MeasureTheory.ProbabilityMeasure Ω`. -/
noncomputable def ergodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    (ω : Ω) : ProbabilityMeasure Ω :=
  ⟨ergodicComponentKernel μ T ω, inferInstance⟩

/-- Definitional expansion of `ProbabilityTheory.ergodicComponentProbMeasure`. -/
lemma ergodicComponentProbMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) (ω : Ω) :
    ergodicComponentProbMeasure μ T ω = ⟨ergodicComponentKernel μ T ω, inferInstance⟩ := by rfl

/-- Coercing `ProbabilityTheory.ergodicComponentProbMeasure` to `MeasureTheory.Measure Ω` recovers
the fiber of `ProbabilityTheory.ergodicComponentKernel`. -/
@[simp]
lemma coe_ergodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) (ω : Ω) :
    (ergodicComponentProbMeasure μ T ω : Measure Ω) = ergodicComponentKernel μ T ω := by rfl

/-- The fiber map `ProbabilityTheory.ergodicComponentProbMeasure` is measurable into the Giry space
`MeasureTheory.ProbabilityMeasure Ω`. -/
theorem measurable_ergodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    Measurable (ergodicComponentProbMeasure μ T) :=
  (ergodicComponentKernel μ T).measurable.subtype_mk

/-- The **ergodic mixing measure** $\pi_{\mu, T}$ on `MeasureTheory.ProbabilityMeasure Ω`, defined
as the pushforward of $\mu$ along `ProbabilityTheory.ergodicComponentProbMeasure`. -/
noncomputable def ergodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    Measure (ProbabilityMeasure Ω) :=
  μ.map (ergodicComponentProbMeasure μ T)

/-- Definitional expansion of `ProbabilityTheory.ergodicMixingMeasure`. -/
lemma ergodicMixingMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    ergodicMixingMeasure μ T = μ.map (ergodicComponentProbMeasure μ T) := by rfl

/-- Evaluation of `ProbabilityTheory.ergodicMixingMeasure` on a Giry-measurable subset of
`MeasureTheory.ProbabilityMeasure Ω`. -/
lemma ergodicMixingMeasure_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    {W : Set (ProbabilityMeasure Ω)} (hW : MeasurableSet W) :
    ergodicMixingMeasure μ T W = μ (ergodicComponentProbMeasure μ T ⁻¹' W) :=
  Measure.map_apply (measurable_ergodicComponentProbMeasure μ T) hW

/-- For a finite measure $\mu$, `ProbabilityTheory.ergodicMixingMeasure` is a finite measure on
`MeasureTheory.ProbabilityMeasure Ω`. -/
instance instIsFiniteMeasureErgodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    IsFiniteMeasure (ergodicMixingMeasure μ T) := by
  rw [ergodicMixingMeasure_def]; infer_instance

/-- For a probability measure $\mu$, `ProbabilityTheory.ergodicMixingMeasure` is a probability
measure on `MeasureTheory.ProbabilityMeasure Ω`. -/
instance instIsProbabilityMeasureErgodicMixingMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) : IsProbabilityMeasure (ergodicMixingMeasure μ T) :=
  ⟨by rw [ergodicMixingMeasure_apply μ T MeasurableSet.univ, preimage_univ, measure_univ]⟩

end Definitions

section OrbitInvarianceAndDisintegration

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- **Invariant measurability of fibers.** For every measurable set $s \subseteq \Omega$, the fiber
evaluation $\omega \mapsto \kappa_{\mu, T}(\omega, s)$ is measurable with respect to the invariant
sub-$\sigma$-algebra `MeasurableSpace.invariants T`. -/
theorem measurable_invariants_ergodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) {s : Set Ω} (hs : MeasurableSet s) :
    Measurable[MeasurableSpace.invariants T] (fun ω ↦ ergodicComponentKernel μ T ω s) := by
  simpa only [ergodicComponentKernel_apply] using measurable_condExpKernel hs

/-- **Orbit invariance of bundled fiber probability measures.** Every bundled fiber
`ergodicComponentProbMeasure μ T` is strictly constant along forward steps of $T$. -/
@[simp]
theorem ergodicComponentProbMeasure_comp_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    (ω : Ω) :
    ergodicComponentProbMeasure μ T (T ω) = ergodicComponentProbMeasure μ T ω := by
  apply TauCeti.MeasureTheory.probabilityMeasureCode_injective
  funext s
  simp only [TauCeti.MeasureTheory.probabilityMeasureCode_apply, coe_ergodicComponentProbMeasure]
  exact congrFun (MeasurableSpace.comp_eq_of_measurable_invariants
    (measurable_invariants_ergodicComponentKernel_apply μ T
      (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s))) ω

/-- **Orbit invariance of ergodic component fibers.** Every fiber of
`ProbabilityTheory.ergodicComponentKernel` satisfies $\kappa_{\mu, T}(T\omega, \cdot) =
\kappa_{\mu, T}(\omega, \cdot)$ pointwise for all $\omega \in \Omega$. -/
@[simp]
theorem ergodicComponentKernel_comp_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    (ω : Ω) :
    ergodicComponentKernel μ T (T ω) = ergodicComponentKernel μ T ω :=
  congrArg ProbabilityMeasure.toMeasure (ergodicComponentProbMeasure_comp_apply μ T ω)

/-- **Disintegration identity (kernel composition form).** Composing
`ProbabilityTheory.ergodicComponentKernel` with $\mu$ reconstructs $\mu$. -/
@[simp]
theorem ergodicComponentKernel_comp_self (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    ergodicComponentKernel μ T ∘ₘ μ = μ := by
  have hm : MeasurableSpace.invariants T ≤ ‹MeasurableSpace Ω› := MeasurableSpace.invariants_le T
  ext s hs
  rw [Measure.bind_apply hs (ergodicComponentKernel μ T).aemeasurable,
    ← lintegral_trim hm (measurable_invariants_ergodicComponentKernel_apply μ T hs)]
  have hcongr :
      ∫⁻ ω, ergodicComponentKernel μ T ω s ∂(μ.trim hm) =
        ∫⁻ ω, condExpKernel μ (MeasurableSpace.invariants T) ω s ∂(μ.trim hm) :=
    lintegral_congr fun ω ↦ by rw [ergodicComponentKernel_apply]
  have hbind_trim :
      (condExpKernel μ (MeasurableSpace.invariants T) ∘ₘ μ.trim hm) s =
        ∫⁻ ω, condExpKernel μ (MeasurableSpace.invariants T) ω s ∂(μ.trim hm) :=
    Measure.bind_apply hs (condExpKernel μ (MeasurableSpace.invariants T)).aemeasurable
  rw [hcongr, ← hbind_trim, condExpKernel_comp_trim hm]

/-- **Disintegration identity (setwise Lebesgue integral form).** For every measurable set
$s \subseteq \Omega$, $\int^- \omega,\, \kappa_{\mu, T}(\omega, s)\,d\mu(\omega) = \mu(s)$. -/
theorem lintegral_ergodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∫⁻ ω, ergodicComponentKernel μ T ω s ∂μ = μ s := by
  rw [← Measure.bind_apply hs (ergodicComponentKernel μ T).aemeasurable,
    ergodicComponentKernel_comp_self]

/-- **Barycenter reconstruction for the ergodic mixing measure.** Binding
`ProbabilityTheory.ergodicMixingMeasure` along `ProbabilityMeasure.toMeasure` recovers $\mu$. -/
@[simp]
theorem ergodicMixingMeasure_bind (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    (ergodicMixingMeasure μ T).bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ := by
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtype_coe
  rw [ergodicMixingMeasure_def,
    Measure.bind_map (measurable_ergodicComponentProbMeasure μ T).aemeasurable hcoe.aemeasurable]
  exact ergodicComponentKernel_comp_self μ T

/-- **Conditional expectation representation.** For every Bochner-integrable observable
$f : \Omega \to F$ into a real Banach space $F$, the conditional expectation
$\mu[f \mid \mathcal{I}_T]$ agrees $\mu$-almost everywhere with fiberwise integration against
`ProbabilityTheory.ergodicComponentKernel`. -/
theorem condExp_invariants_ae_eq_integral_ergodicComponentKernel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : Ω → Ω) {f : Ω → F} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ]
      fun ω ↦ ∫ y, f y ∂(ergodicComponentKernel μ T ω) := by
  simpa only [ergodicComponentKernel_apply] using
    condExp_ae_eq_integral_condExpKernel (MeasurableSpace.invariants_le T) hf

end OrbitInvarianceAndDisintegration

section AeInvarianceAndErgodicity

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- **Almost-everywhere $T$-invariance of ergodic component fibers.** If $T : \Omega \to \Omega$
preserves a finite measure $\mu$ on a standard Borel space $\Omega$, then for $\mu$-almost every
$\omega \in \Omega$, $T$ preserves the probability measure `ergodicComponentKernel μ T ω`. -/
theorem ae_measurePreserving_ergodicComponentKernel [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, MeasurePreserving T (ergodicComponentKernel μ T ω) (ergodicComponentKernel μ T ω) := by
  have hmap :=
    TauCeti.Probability.map_condExpKernel_ae_eq_of_invariant (m := MeasurableSpace.invariants T) hT
      fun s hs ↦ by rw [hs.2]
  filter_upwards [hmap] with ω hω
  rw [ergodicComponentKernel_apply]; exact ⟨hT.measurable, hω⟩

private lemma ae_fiber_const_ergodicComponentKernel_real [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(ergodicComponentKernel μ T ω),
      (ergodicComponentKernel μ T y).real A = (ergodicComponentKernel μ T ω).real A := by
  let κ : Kernel Ω Ω := ergodicComponentKernel μ T
  let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hm : MeasurableSpace.invariants T ≤ ‹MeasurableSpace Ω› := MeasurableSpace.invariants_le T
  have hg_meas_inv : Measurable[MeasurableSpace.invariants T] g :=
    ENNReal.measurable_toReal.comp (measurable_invariants_ergodicComponentKernel_apply μ T hA)
  have hg_meas : Measurable g := hg_meas_inv.mono hm le_rfl
  have hg_bound : ∀ ω : Ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_meas_inv : Measurable[MeasurableSpace.invariants T] (fun ω ↦ (g ω) ^ 2) :=
    hg_meas_inv.pow_const 2
  have hg2_bound : ∀ ω : Ω, ‖(g ω) ^ 2‖ ≤ 1 := fun ω ↦ by
    rw [norm_pow, sq_le_one_iff_abs_le_one, abs_norm]; exact hg_bound ω
  have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hce1 : ∀ᵐ ω ∂μ, ∫ y, g y ∂(κ ω) = g ω := by
    have h1 := condExp_invariants_ae_eq_integral_ergodicComponentKernel T hg_int
    rw [condExp_of_stronglyMeasurable hm hg_meas_inv.stronglyMeasurable hg_int] at h1
    exact h1.symm
  have hce2 : ∀ᵐ ω ∂μ, ∫ y, (g y) ^ 2 ∂(κ ω) = (g ω) ^ 2 := by
    have h2 := condExp_invariants_ae_eq_integral_ergodicComponentKernel T hg2_int
    rw [condExp_of_stronglyMeasurable hm hg2_meas_inv.stronglyMeasurable hg2_int] at h2
    exact h2.symm
  filter_upwards [hce1, hce2] with ω hω1 hω2
  have hg_int_ω : Integrable g (κ ω) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_int_ω : Integrable (fun y ↦ (g y) ^ 2) (κ ω) :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hsub_int_ω : Integrable (fun y ↦ (g y) ^ 2 - 2 * g ω * g y) (κ ω) :=
    hg2_int_ω.sub (hg_int_ω.const_mul (2 * g ω))
  have hexp_pt : ∀ y : Ω, (g y - g ω) ^ 2 = ((g y) ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 := fun y ↦ by
    ring
  have hsq_int_ω : Integrable (fun y ↦ (g y - g ω) ^ 2) (κ ω) :=
    (hsub_int_ω.add (integrable_const ((g ω) ^ 2))).congr
      (Eventually.of_forall fun y ↦ (hexp_pt y).symm)
  have hint_sq_zero : ∫ y, (g y - g ω) ^ 2 ∂(κ ω) = 0 := by
    rw [integral_congr_ae (Eventually.of_forall hexp_pt),
      integral_add hsub_int_ω (integrable_const ((g ω) ^ 2)),
      integral_sub hg2_int_ω (hg_int_ω.const_mul (2 * g ω)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hω1, hω2]
    ring
  have hae_zero : (fun y ↦ (g y - g ω) ^ 2) =ᵐ[κ ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ sq_nonneg _) hsq_int_ω).mp
      hint_sq_zero
  filter_upwards [hae_zero] with y hy using sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

private lemma ae_tendsto_cesaro_ergodicComponentKernel_inter [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ergodicComponentKernel μ T ω).real (A ∩ T^[k] ⁻¹' A))
        atTop (𝓝 (((ergodicComponentKernel μ T ω).real A) ^ 2)) := by
  let κ : Kernel Ω Ω := ergodicComponentKernel μ T
  let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
  have hce_g : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] g := by
    filter_upwards [condExp_invariants_ae_eq_integral_ergodicComponentKernel T hf_int] with ω hω
    rw [hω]; simpa only [f, g, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
  have hbirk_μ : ∀ᵐ y ∂(κ ∘ₘ μ), Tendsto (fun n ↦ birkhoffAverage ℝ T f n y) atTop (𝓝 (g y)) := by
    rw [ergodicComponentKernel_comp_self μ T]
    filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf_int, hce_g] with y hy hgy
    rwa [hgy] at hy
  filter_upwards [Measure.ae_ae_of_ae_comp hbirk_μ,
    ae_fiber_const_ergodicComponentKernel_real (T := T) hA] with ω hω_birk hω_const
  have hpt : ∀ᵐ y ∂(κ ω),
      Tendsto (fun n ↦ f y * birkhoffAverage ℝ T f n y) atTop (𝓝 (f y * g ω)) := by
    filter_upwards [hω_birk, hω_const] with y hy hgy
    dsimp only [g, κ] at hy ⊢; rw [hgy] at hy; exact hy.const_mul (f y)
  have hba_meas : ∀ n : ℕ, Measurable (fun y ↦ f y * birkhoffAverage ℝ T f n y) := fun n ↦ by
    have hsum_meas : Measurable (birkhoffSum T f n) := by
      induction n with
      | zero => rw [birkhoffSum_zero]; exact measurable_zero
      | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hf_meas.comp (hT.measurable.iterate k))
    exact hf_meas.mul (hsum_meas.const_smul (n : ℝ)⁻¹)
  have hba_bound : ∀ (n : ℕ) (y : Ω), ‖f y * birkhoffAverage ℝ T f n y‖ ≤ 1 := fun n y ↦ by
    have hf_le : ∀ z : Ω, |f z| ≤ 1 := fun z ↦ by by_cases hz : z ∈ A <;> simp [f, hz]
    have hsum_le : |birkhoffSum T f n y| ≤ n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [birkhoffSum_succ_apply, Nat.cast_add, Nat.cast_one]
        exact (abs_add_le _ _).trans (add_le_add ih (hf_le _))
    have havg_le : |birkhoffAverage ℝ T f n y| ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact ((mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_eq
          (inv_mul_cancel₀ hn_pos.ne'))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hf_le y) havg_le (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hdom :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hba_meas n).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun n ↦ Eventually.of_forall (hba_bound n)) hpt
  have hlim_val : ∫ y, f y * g ω ∂(κ ω) = ((κ ω).real A) ^ 2 := by
    rw [integral_mul_const]
    have hf_int_ω : ∫ y, f y ∂(κ ω) = (κ ω).real A := by
      simpa only [f, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
    rw [hf_int_ω]; exact (sq ((κ ω).real A)).symm
  have hterm_val : ∀ n : ℕ,
      ∫ y, f y * birkhoffAverage ℝ T f n y ∂(κ ω) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (κ ω).real (A ∩ T^[k] ⁻¹' A) := fun n ↦ by
    have hfn : (fun y ↦ f y * birkhoffAverage ℝ T f n y) =
        fun y ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (A ∩ T^[k] ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y := by
      ext y
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [← mul_assoc, mul_comm (f y), mul_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hyA : y ∈ A <;> by_cases hyk : T^[k] y ∈ A <;> simp [f, hyA, hyk]
    rw [hfn, integral_const_mul]; congr 1
    rw [integral_finsetSum (Finset.range n) fun k _ ↦
      (integrable_const (1 : ℝ)).indicator (hA.inter ((hT.measurable.iterate k) hA))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [smul_eq_mul, mul_one] using
      integral_indicator_const (1 : ℝ) (hA.inter ((hT.measurable.iterate k) hA))
  exact (hlim_val ▸ hdom).congr hterm_val

/-- **Almost-everywhere ergodicity of ergodic component fibers.** If $T : \Omega \to \Omega$
preserves a finite measure $\mu$ on a standard Borel space $\Omega$, then for $\mu$-almost every
$\omega \in \Omega$, $T$ is ergodic with respect to `ergodicComponentKernel μ T ω`. -/
theorem ae_ergodic_ergodicComponentKernel [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, Ergodic T (ergodicComponentKernel μ T ω) := by
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_count : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hall : ∀ᵐ ω ∂μ, ∀ A ∈ 𝒜,
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ergodicComponentKernel μ T ω).real (A ∩ T^[k] ⁻¹' A))
        atTop (𝓝 (((ergodicComponentKernel μ T ω).real A) ^ 2)) :=
    (ae_ball_iff h𝒜_count).mpr fun A hA ↦
      ae_tendsto_cesaro_ergodicComponentKernel_inter hT
        (h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA)
  filter_upwards [ae_measurePreserving_ergodicComponentKernel hT, hall] with ω hmp hces
  exact (hmp.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜 h𝒜_gen).mpr hces

end AeInvarianceAndErgodicity

end ProbabilityTheory

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter Function
open scoped Topology

noncomputable section

variable {E W : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  [MeasurableSpace W] [CountablyGenerated W] {μE : Measure E} [IsProbabilityMeasure μE]
  {ν : Measure W} [IsProbabilityMeasure ν] {U : E → E} {S : W → W}

/-- Almost every ergodic component of a group lift still projects to its
given ergodic factor. Compare the two Birkhoff limits of every pulled-back
indicator, then use a countable family to recover whole measures. -/
theorem ae_ergodicComponent_projects (hU : MeasurePreserving U μE μE) (hS : Ergodic S ν)
    {p : E → W} (hp : MeasurePreserving p μE ν) (h : Semiconj p U S) :
    ∀ᵐ x ∂μE, (ergodicComponentKernel μE U x).map p = ν := by
  let (x : E) : IsProbabilityMeasure ((ergodicComponentKernel μE U x).map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  let (x : E) : IsProbabilityMeasure ((fun _ : E => ν) x) := inferInstanceAs (IsProbabilityMeasure ν)
  apply ae_eq_probability_laws (fun x => (ergodicComponentKernel μE U x).map p) (fun _ => ν)
  intro s hs
  let f := s.indicator (1 : W → ℝ)
  let g := (p ⁻¹' s).indicator (fun _ => (1:ℝ))
  have hint : Integrable g μE := (integrable_const (1:ℝ)).indicator (hp.measurable hs)
  have hgf : g = f ∘ p := by
    funext x
    by_cases hx : p x ∈ s <;> simp [g,f,hx]
  have hav (n : ℕ) (x : E) : birkhoffAverage ℝ U g n x = birkhoffAverage ℝ S f n (p x) := by
    simp only [birkhoffAverage,birkhoffSum,hgf,Function.comp_apply,(h.iterate_right _).eq]
  have ha := hp.quasiMeasurePreserving.ae (hS.ae_tendsto_birkhoffAverage_indicator_prob hs)
  have hb := hU.ae_tendsto_birkhoffAverage_condExp hint
  have hc := condExpKernel_ae_eq_condExp (μ := μE) (MeasurableSpace.invariants_le U) (hp.measurable hs)
  filter_upwards [ha,hb,hc] with x h₁ h₂ h₃
  have hlim : μE[g | MeasurableSpace.invariants U] x = ν.real s :=
    tendsto_nhds_unique h₂ (show Tendsto (fun n => birkhoffAverage ℝ U g n x) atTop (𝓝 (ν.real s)) by
      simpa only [hav] using h₁)
  rw [Measure.map_apply hp.measurable hs,ergodicComponentKernel_apply,←measureReal_eq_measureReal_iff]
  exact h₃.trans hlim

theorem exists_ergodic_lift_measure (hU : MeasurePreserving U μE μE) (hS : Ergodic S ν)
    {p : E → W} (hp : MeasurePreserving p μE ν) (h : Semiconj p U S) :
    ∃ ρ : ProbabilityMeasure E, Ergodic U ρ.toMeasure ∧ ρ.toMeasure.map p = ν := by
  have hh := (ae_ergodic_ergodicComponentKernel hU).and (ae_ergodicComponent_projects hU hS hp h)
  obtain ⟨x,hx⟩ := hh.exists
  exact ⟨⟨ergodicComponentKernel μE U x,inferInstance⟩,hx⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter Topology TopologicalSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every separable closed factor module has one section whose conditional
support carries the whole module. Disjoint pieces are taken from a dense sequence. -/
theorem IsFactorModule.exists_maximal_support {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : IsFactorModule hm M) [SeparableSpace M] :
    ∃ u ∈ M, ∀ v ∈ M,
      maskL2 (condSupport μ m u)ᶜ (hm _ (condSupport_measurable u).compl) v = 0 := by
  classical
  obtain ⟨x,hd⟩ := exists_dense_seq M
  let v (i : ℕ) : Lp ℂ 2 μ := x i
  let A (i : ℕ) := condSupport μ m (v i)
  let D := disjointed A
  have hD (i) : MeasurableSet[m] (D i) := MeasurableSet.disjointed (fun i => condSupport_measurable (v i)) i
  let P (i) := maskL2 (μ := μ) (D i) (hm _ (hD i))
  let d (i) := P i (v i)
  let c (i : ℕ) := (1/2:ℝ)^i / (1+‖d i‖)
  let b (i : ℕ) := (c i : ℂ) • d i
  have hc (i) : 0 < c i := by dsimp [c]; positivity
  have hb : Summable b := by
    apply summable_geometric_two.of_norm_bounded
    intro i
    rw [show ‖b i‖ = c i * ‖d i‖ by simp only [b,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc i)]]
    change (1/2:ℝ)^i / (1+‖d i‖) * ‖d i‖ ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+‖d i‖)]
    nlinarith [show 0 ≤ (1/2:ℝ)^i by positivity]
  let u := ∑' i, b i
  have hu : u ∈ M := by
    apply hM.closed.mem_of_tendsto hb.hasSum
    exact Eventually.of_forall fun S => M.sum_mem fun i _ => M.smul_mem _ (hM.mask_mem (hD i) (x i).property)
  have hpiece (i) : P i u = b i := by
    rw [show P i u = _ from (P i).map_tsum hb,tsum_eq_single i]
    · change P i ((c i : ℂ) • P i (v i)) = (c i : ℂ) • P i (v i)
      rw [map_smul,show P i (P i (v i)) = P i (v i) from maskL2_self _ _]
    · intro j hji
      change P i ((c j : ℂ) • P j (v j)) = 0
      rw [map_smul,show P i (P j (v j)) = 0 from maskL2_disjoint _ _ (disjoint_disjointed A hji.symm) _,smul_zero]
  let C := (condSupport μ m u)ᶜ
  have hC : MeasurableSet[m] C := (condSupport_measurable u).compl
  let Q := maskL2 (μ := μ) C (hm _ hC)
  have hQu : Q u = 0 := maskL2_support_compl hm u
  have hdis (i) : ∀ᵐ y ∂μ, y ∈ C → y ∉ D i := by
    have hzero : Q (b i) = 0 := by
      rw [←hpiece]
      change maskL2 C _ (maskL2 (D i) _ u) = 0
      rw [maskL2_comm,show maskL2 C _ u = 0 from hQu,map_zero]
    have hcz : (c i : ℂ) ≠ 0 := by exact_mod_cast (hc i).ne'
    change Q ((c i : ℂ) • d i) = 0 at hzero
    rw [map_smul,smul_eq_zero] at hzero
    have hz : maskL2 (C ∩ D i) (hm _ (hC.inter (hD i))) (v i) = 0 := by
      rw [← maskL2_inter (hm _ hC) (hm _ (hD i))]
      exact hzero.resolve_left hcz
    filter_upwards [(maskL2_eq_zero_iff hm (hC.inter (hD i)) (v i)).mp hz] with y hy hcy hdy
    exact hy ⟨hcy,hdy⟩ (disjointed_subset A i hdy)
  have hzero (i) : Q (v i) = 0 := by
    apply (maskL2_eq_zero_iff hm hC (v i)).mpr
    filter_upwards [ae_all_iff.mpr hdis] with y hy hcy hai
    have hU : y ∈ ⋃ j, A j := mem_iUnion.mpr ⟨i,hai⟩
    rw [←iUnion_disjointed] at hU
    obtain ⟨j,hj⟩ := mem_iUnion.mp hU
    exact hy j hcy hj
  refine ⟨u,hu,?_⟩
  intro z hz
  have hclosed : IsClosed {x : M | Q x.val = 0} := isClosed_eq (Q.continuous.comp continuous_subtype_val) continuous_const
  exact closure_minimal (s := range x) (t := {x : M | Q x.val = 0})
    (by rintro _ ⟨i,rfl⟩; exact hzero i) hclosed (hd ⟨z,hz⟩)

/-- A single conditionally normalized section, with measurable support, certifies
where every vector of the separable module lives. -/
theorem IsFactorModule.exists_full_section {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : IsFactorModule hm M) [SeparableSpace M] :
    ∃ (s : Set X) (hs : MeasurableSet[m] s) (w : Lp ℂ 2 μ), w ∈ M ∧
      (condNormSq μ m w =ᵐ[μ] s.indicator fun _ => (1:ℝ)) ∧
      ∀ v ∈ M, maskL2 sᶜ (hm _ hs.compl) v = 0 := by
  obtain ⟨u,hu,hs⟩ := hM.exists_maximal_support
  obtain ⟨w,hw,_,hn⟩ := hM.exists_normalized hu
  exact ⟨_,condSupport_measurable u,w,hw,hn,hs⟩

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter TopologicalSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A conditional unit section on the full support of a factor module. -/
structure FullSection (hm : m ≤ mX) (M : Submodule ℂ (Lp ℂ 2 μ)) where
  support : Set X
  measurable : MeasurableSet[m] support
  vector : Lp ℂ 2 μ
  mem : vector ∈ M
  unit : condNormSq μ m vector =ᵐ[μ] support.indicator fun _ => (1:ℝ)
  full : ∀ v ∈ M, maskL2 supportᶜ (hm _ measurable.compl) v = 0

variable [SecondCountableTopology (Lp ℂ 2 μ)] {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}

def IsFactorModule.sectionOnSupport (hM : IsFactorModule hm M) : FullSection hm M :=
  Classical.choice (by
    obtain ⟨s,hs,v,hv,hu,hf⟩ := hM.exists_full_section
    exact ⟨⟨s,hs,v,hv,hu,hf⟩⟩)

/-- Iteratively remove the cyclic factor module of a section of maximal support. -/
def residualStage (hM : IsFactorModule hm M) : ℕ → {R : Submodule ℂ (Lp ℂ 2 μ) // IsFactorModule hm R}
  | 0 => ⟨M,hM⟩
  | n+1 =>
    let R := residualStage hM n
    let e := R.property.sectionOnSupport.vector
    let C := factorSpan hm {e}
    ⟨R.val ⊓ Cᗮ, R.property.inf (isFactorModule_factorSpan hm {e}).orthogonal⟩

def stageSection (hM : IsFactorModule hm M) (n : ℕ) : FullSection hm (residualStage hM n).val :=
  (residualStage hM n).property.sectionOnSupport

theorem residualStage_succ (hM : IsFactorModule hm M) (n : ℕ) :
    (residualStage hM (n+1)).val = (residualStage hM n).val ⊓ (factorSpan hm {(stageSection hM n).vector})ᗮ := rfl

theorem residualStage_antitone (hM : IsFactorModule hm M) :
    Antitone (fun n => (residualStage hM n).val) :=
  antitone_nat_of_succ_le fun n => by rw [residualStage_succ]; exact inf_le_left

theorem stage_vector_mem (hM : IsFactorModule hm M) (n : ℕ) : (stageSection hM n).vector ∈ M :=
  residualStage_antitone hM (Nat.zero_le n) (stageSection hM n).mem

theorem stage_orthogonal (hM : IsFactorModule hm M) {i j : ℕ} (hij : i < j) :
    (condInner μ m (stageSection hM i).vector (stageSection hM j).vector =ᵐ[μ] 0) ∧
    (condInner μ m (stageSection hM j).vector (stageSection hM i).vector =ᵐ[μ] 0) := by
  let a := (stageSection hM i).vector
  let b := (stageSection hM j).vector
  let C := factorSpan hm {a}
  have ha : a ∈ C := mem_factorSpan hm (mem_singleton a)
  have hb : b ∈ (residualStage hM (i+1)).val := residualStage_antitone hM hij (stageSection hM j).mem
  rw [residualStage_succ] at hb
  have hC := isFactorModule_factorSpan hm {a}
  exact ⟨hC.orthogonal.condInner_orthogonal hb.2 (C.le_orthogonal_orthogonal ha),hC.condInner_orthogonal ha hb.2⟩

theorem stage_support_antitone_ae (hM : IsFactorModule hm M) {i j : ℕ} (hij : i ≤ j) :
    ∀ᵐ x ∂μ, x ∈ (stageSection hM j).support → x ∈ (stageSection hM i).support := by
  let a := stageSection hM i
  let b := stageSection hM j
  have hb : b.vector ∈ (residualStage hM i).val := residualStage_antitone hM hij b.mem
  have hz := (maskL2_eq_zero_iff hm a.measurable.compl b.vector).mp (a.full _ hb)
  filter_upwards [hz,b.unit] with x hx he hxs
  by_contra h
  have hzero := hx h
  change ¬ 0 < condNormSq μ m b.vector x at hzero
  rw [Set.indicator_of_mem hxs] at he
  exact hzero (he.symm ▸ zero_lt_one)

theorem residualStage_generates (hM : IsFactorModule hm M) (N : ℕ) (G : Submodule ℂ (Lp ℂ 2 μ))
    (hG : IsFactorModule hm G) (hs : ∀ i < N, (stageSection hM i).vector ∈ G)
    (hR : (residualStage hM N).val ≤ G) : M ≤ G := by
  induction N with
  | zero => exact hR
  | succ n ih =>
    apply ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    let a := (stageSection hM n).vector
    let C := factorSpan hm {a}
    have hC := isFactorModule_factorSpan hm {a}
    have hCR : C ≤ (residualStage hM n).val :=
      factorSpan_le (residualStage hM n).property (singleton_subset_iff.mpr (stageSection hM n).mem)
    have hCG : C ≤ G := factorSpan_le hG (singleton_subset_iff.mpr (hs n (Nat.lt_succ_self n)))
    exact le_of_residual_le hC.closed hCR hCG hR

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter TopologicalSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

theorem condInner_mask (hm : m ≤ mX) {s : Set X} (hs : MeasurableSet[m] s) (u v : Lp ℂ 2 μ) :
    condInner μ m (maskL2 s (hm s hs) u) (maskL2 s (hm s hs) v) =ᵐ[μ] s.indicator (condInner μ m u v) := by
  have h : (fun x => inner ℂ ((maskL2 s (hm s hs) u) x) ((maskL2 s (hm s hs) v) x)) =ᵐ[μ]
      s.indicator (fun x => inner ℂ (u x) (v x)) := by
    filter_upwards [maskL2_apply (hm s hs) u,maskL2_apply (hm s hs) v] with x hx hy
    by_cases hxs : x ∈ s <;> simp [hx,hy,hxs]
  exact (condExp_congr_ae h).trans (condExp_indicator (L2.integrable_inner u v) hs)

variable [IsProbabilityMeasure μ]
section Separable

variable [SecondCountableTopology (Lp ℂ 2 μ)] {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}

theorem stage_local_frame (hM : IsFactorModule hm M) (N : ℕ) :
    let a := stageSection hM N
    ConditionalFrameOn μ m a.support (fun i : Fin (N+1) =>
      maskL2 a.support (hm _ a.measurable) (stageSection hM i.val).vector) := by
  let a := stageSection hM N
  let e (i : Fin (N+1)) := (stageSection hM i.val).vector
  change ConditionalFrameOn μ m a.support (fun i : Fin (N+1) => maskL2 a.support (hm _ a.measurable) (e i))
  intro i j
  have hk := condInner_mask hm a.measurable (e i) (e j)
  refine hk.trans ?_
  by_cases hij : i = j
  · subst j
    have hsub := stage_support_antitone_ae hM (Nat.le_of_lt_succ i.isLt)
    filter_upwards [condInner_self_eq (m := m) (e i),(stageSection hM i.val).unit,hsub] with x hx hy hz
    by_cases hxs : x ∈ a.support
    · have hi : x ∈ (stageSection hM i.val).support := hz hxs
      change condNormSq μ m (e i) x = _ at hy
      simp only [Set.indicator_of_mem hi] at hy
      simp [hxs,hx,hy]
    · simp [hxs]
  · have hne : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    have hzero : condInner μ m (e i) (e j) =ᵐ[μ] 0 := by
      obtain h | h := lt_or_gt_of_ne hne
      · exact (stage_orthogonal hM h).1
      · exact (stage_orthogonal hM h).2
    filter_upwards [hzero] with x hx
    by_cases hxs : x ∈ a.support <;> simp [hij,hxs,hx]

theorem IsFactorModule.finite_span_of_frame_bound (hM : IsFactorModule hm M) (N : ℕ)
    (hbound : ∀ (s : Set X) (_ : MeasurableSet[m] s) (e : Fin (N+1) → Lp ℂ 2 μ),
      (∀ i, e i ∈ M) → ConditionalFrameOn μ m s e → μ.real s = 0) :
    M = factorSpan hm (range fun i : Fin N => (stageSection hM i.val).vector) := by
  let a := stageSection hM N
  let S := range fun i : Fin N => (stageSection hM i.val).vector
  let G := factorSpan hm S
  have h0 := hbound a.support a.measurable _
    (fun i => hM.mask_mem a.measurable (stage_vector_mem hM (i:ℕ))) (stage_local_frame hM N)
  have hnull := measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff (measure_ne_top μ a.support)).mp h0)
  have hR : (residualStage hM N).val ≤ G := by
    intro v hv
    have he : maskL2 a.supportᶜ (hm _ a.measurable.compl) v = v := by
      apply Lp.ext
      refine (maskL2_apply (hm _ a.measurable.compl) v).trans ?_
      filter_upwards [hnull] with x hx
      exact indicator_of_mem (s := a.supportᶜ) hx _
    rw [←he,a.full v hv]
    exact G.zero_mem
  apply le_antisymm
  · apply residualStage_generates hM N G (isFactorModule_factorSpan hm S) _ hR
    intro i hi
    exact mem_factorSpan hm ⟨⟨i,hi⟩,rfl⟩
  · apply factorSpan_le hM
    rintro _ ⟨i,rfl⟩
    exact stage_vector_mem hM i.val

end Separable

variable [MeasurableSpace.CountablyGenerated X] {T : StationaryIntAction X μ}

omit [MeasurableSpace.CountablyGenerated X] in
/-- A conditional orthonormal family exceeding the rank bound has null support. -/
theorem CubeCoordinates.kernelCut_frame_null (P : CubeCoordinates T) (J : UnitObservation P.cube.Space)
    {t : ℝ} (ht : 0 < t) {s : Set X}
    (hs : MeasurableSet[recoverableField P.cube.measure P.cube.origin P.puncture] s)
    (e : Fin (⌊t⁻¹⌋₊+1) → Lp ℂ 2 μ) (hmem : ∀ i, e i ∈ kernelCut (P.complexKernel J) t)
    (hframe : ConditionalFrameOn μ (recoverableField P.cube.measure P.cube.origin P.puncture) s e) :
    μ.real s = 0 := by
  by_contra hne
  have hpos : 0 < μ.real s := lt_of_le_of_ne (measureReal_nonneg) (Ne.symm hne)
  have hle := P.kernelCut_rank_bound J hs hpos e hmem hframe
  have hlt : 1 / t < ((⌊t⁻¹⌋₊+1 : ℕ) : ℝ) := by simpa [one_div] using Nat.lt_succ_floor (t⁻¹)
  exact (not_lt_of_ge hle) ((div_lt_iff₀ ht).mp hlt)

/-- For a genuine bounded cube kernel, its cut is a closed module over the
recoverable factor generated by at most floor(1/t) measurable sections. -/
theorem CubeCoordinates.kernelCut_finitely_generated (P : CubeCoordinates T)
    (J : UnitObservation P.cube.Space) {t : ℝ} (ht : 0 < t) :
    let hm := recoverableField_le P.cube.measure P.cube.origin P.puncture
    ∃ e : Fin ⌊t⁻¹⌋₊ → Lp ℂ 2 μ, (∀ i, e i ∈ kernelCut (P.complexKernel J) t) ∧
      kernelCut (P.complexKernel J) t = factorSpan hm (range e) := by
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let N := ⌊t⁻¹⌋₊
  let hM := P.isFactorModule_kernelCut J t
  refine ⟨fun i => (stageSection hM i.val).vector,fun i => stage_vector_mem hM i.val,?_⟩
  apply hM.finite_span_of_frame_bound N
  exact fun _ hs e hmem hframe => P.kernelCut_frame_null J ht hs e hmem hframe

end

end OddLogChowla

end

section

namespace OddLogChowla

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive spectral cut stays inside every closed subspace containing the range.
This lets us keep the finite modules inside the higher cube factor. -/
theorem kernelCut_le_of_range_le (K : E →L[ℂ] H) (N : Submodule ℂ H) (hN : IsClosed (N : Set H))
    (hK : K.range ≤ N) {t : ℝ} (ht : 0 < t) : kernelCut K t ≤ N := by
  let : CompleteSpace N := hN.completeSpace_coe
  let P := N.starProjection
  have hp : P.comp K = K := ContinuousLinearMap.ext fun v =>
    N.starProjection_eq_self_iff.mpr (hK ⟨v,rfl⟩)
  have hs : P.adjoint = P := (isSelfAdjoint_starProjection N).star_eq
  have hq : K.adjoint.comp P = K.adjoint := by
    simpa only [adjoint_comp,hs] using congrArg ContinuousLinearMap.adjoint hp
  have hc : Commute (K.comp K.adjoint) P := by
    apply ContinuousLinearMap.ext
    intro x
    change K (K.adjoint (P x)) = P (K (K.adjoint x))
    rw [show K.adjoint (P x) = K.adjoint x from DFunLike.congr_fun hq x]
    exact (DFunLike.congr_fun hp _).symm
  intro x hx
  have hr := (kernelCut K t).sub_mem hx (kernelCut_invariant K t P hc hx)
  have he := kernelCut_coercive K t hr
  have hz : K.adjoint (x-P x) = 0 := by
    rw [map_sub,show K.adjoint (P x) = K.adjoint x from DFunLike.congr_fun hq x,sub_self]
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  have hle : ‖x-P x‖^2 ≤ 0 := nonpos_of_mul_nonpos_right he ht
  have hnorm : ‖x-P x‖ = 0 := by nlinarith [norm_nonneg (x-P x)]
  exact N.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter

noncomputable section

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def StationaryIntAction.shiftL2 (T : StationaryIntAction X μ) (k : ℤ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) (T.shift k) (T.preserves k)

/-- The real span of finitely many bounded generators with arbitrary bounded
coefficients measurable on the base field. This module need not be invariant. -/
def finiteBaseModule (μ : Measure X) [IsProbabilityMeasure μ] (m : Set.Iic mX) (S : Finset (UnitObservation X)) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ {v | ∃ a ∈ S, ∃ b : UnitObservation X, Measurable[m.val] b.val ∧ v = (a.mul b).toL2 μ}

theorem finiteBaseModule_mono (μ : Measure X) [IsProbabilityMeasure μ] (m : Set.Iic mX) {S U : Finset (UnitObservation X)}
    (h : S ⊆ U) : finiteBaseModule μ m S ≤ finiteBaseModule μ m U := by
  apply Submodule.span_mono
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact ⟨a,h ha,b,hb,rfl⟩

/-- Uniform approximation in ordinary L² by a single finitely generated module
over a factor; the same generators serve every integer time. -/
def HasModuleApprox (T : StationaryIntAction X μ) (m : Set.Iic mX) (f : Lp ℝ 2 μ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset (UnitObservation X), ∀ k : ℤ, ∃ v ∈ finiteBaseModule μ m S,
    ‖T.shiftL2 k f-v‖ < ε

variable (T : StationaryIntAction X μ) (m : Set.Iic mX)

theorem hasModuleApprox_zero : HasModuleApprox T m 0 := by
  intro ε hε
  exact ⟨∅,fun k => ⟨0,(finiteBaseModule μ m ∅).zero_mem,by simpa only [map_zero,sub_zero,norm_zero] using hε⟩⟩

theorem HasModuleApprox.add {f g : Lp ℝ 2 μ} (hf : HasModuleApprox T m f) (hg : HasModuleApprox T m g) :
    HasModuleApprox T m (f+g) := by
  classical
  intro ε hε
  obtain ⟨S,hS⟩ := hf (ε/2) (by positivity)
  obtain ⟨U,hU⟩ := hg (ε/2) (by positivity)
  refine ⟨S ∪ U,fun k => ?_⟩
  obtain ⟨v,hv,hv'⟩ := hS k
  obtain ⟨w,hw,hw'⟩ := hU k
  refine ⟨v+w,(finiteBaseModule μ m _).add_mem (finiteBaseModule_mono μ m Finset.subset_union_left hv)
    (finiteBaseModule_mono μ m Finset.subset_union_right hw),?_⟩
  rw [map_add,show T.shiftL2 k f+T.shiftL2 k g-(v+w) = (T.shiftL2 k f-v)+(T.shiftL2 k g-w) by abel]
  exact (norm_add_le ..).trans_lt (by linarith only [hv',hw'])

theorem HasModuleApprox.smul {f : Lp ℝ 2 μ} (hf : HasModuleApprox T m f) (a : ℝ) :
    HasModuleApprox T m (a • f) := by
  by_cases ha : a = 0
  · simpa [ha] using hasModuleApprox_zero T m
  intro ε hε
  have hpos := abs_pos.mpr ha
  obtain ⟨S,hS⟩ := hf (ε/|a|) (div_pos hε hpos)
  refine ⟨S,fun k => ?_⟩
  obtain ⟨v,hv,hd⟩ := hS k
  refine ⟨a • v,(finiteBaseModule μ m S).smul_mem a hv,?_⟩
  rw [map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,mul_comm]
  exact (lt_div_iff₀ hpos).mp hd

def moduleApproxSubspace : Submodule ℝ (Lp ℝ 2 μ) := {
  carrier := {f | HasModuleApprox T m f}, add_mem' u v := HasModuleApprox.add T m u v
  zero_mem' := hasModuleApprox_zero T m
  smul_mem' a _ hf := HasModuleApprox.smul T m hf a }

theorem moduleApproxSubspace_closed : IsClosed (moduleApproxSubspace T m : Set (Lp ℝ 2 μ)) := by
  apply isClosed_of_closure_subset
  intro f hf ε hε
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hf (ε/2) (by positivity)
  obtain ⟨S,hS⟩ := (show HasModuleApprox T m g from hg) (ε/2) (by positivity)
  refine ⟨S,fun k => ?_⟩
  obtain ⟨v,hv,herr⟩ := hS k
  refine ⟨v,hv,?_⟩
  rw [dist_eq_norm] at hd
  have he : ‖T.shiftL2 k f-T.shiftL2 k g‖ = ‖f-g‖ := by rw [←map_sub,(T.shiftL2 k).norm_map]
  have ht := dist_triangle (T.shiftL2 k f) (T.shiftL2 k g) v
  simp only [dist_eq_norm] at ht
  linarith only [ht,he,hd,herr]

variable [StandardBorelSpace X]

/-- Every bounded invariant cross-kernel output has a uniformly approximable orbit. -/
theorem invariantKernel_mem_moduleApprox (d : ℕ) (J : UnitObservation (fullCubeCoordinates d T).cube.Space)
    (hJ : ∀ k : ℤ, J.val ∘ (fullCubeCoordinates d T).cube.diagonal.shift k =ᵐ[(fullCubeCoordinates d T).cube.measure] J.val)
    (g : UnitObservation (fullCubeCoordinates d T).Other) :
    ((fullCubeCoordinates d T).crossKernel J g).toL2 μ ∈ moduleApproxSubspace T ⟨cornerFactor d T,cornerFactor_le d T⟩ := by
  classical
  let P := fullCubeCoordinates d T
  intro ε hε
  obtain ⟨c,hc⟩ := invariantKernel_orbit_module_approx d T J hJ g hε
  refine ⟨c.support.image Prod.fst,fun k => ?_⟩
  obtain ⟨v,hv,herr⟩ := hc k
  refine ⟨c.sum (fun ab t => t • (ab.1.mul (v ab)).toL2 μ),?_,?_⟩
  · apply Submodule.sum_mem
    intro ab hab
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨ab.1,Finset.mem_image_of_mem _ hab,v ab,hv ab,rfl⟩
  · change ‖Lp.compMeasurePreserving _ (T.preserves k) ((P.crossKernel J g).toL2 μ) - _‖ < ε
    rw [toL2_pullback]
    exact herr

end

end OddLogChowla

end
