import Conjectures.Erdos.P1017.Part005
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Probability.UniformOn
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.IsLUB

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- DecoratedMomentBasis
section
noncomputable section
open MeasureTheory
namespace Erdos1017.DecoratedKernel
abbrev Test (C : Type*) [TopologicalSpace C] :=
  {f : C(C, ℝ) // ∀ c, f c ∈ Set.Icc 0 1}
instance {C : Type*} [TopologicalSpace C] : Nonempty (Test C) :=
  ⟨⟨0, fun _ => by simp⟩⟩
theorem exists_dense_tests (C : Type*) [MetricSpace C] [CompactSpace C] :
    ∃ tests : ℕ → Test C, DenseRange tests :=
  TopologicalSpace.exists_dense_seq (Test C)
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  [MetricSpace C] [CompactSpace C] [BorelSpace C]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem moment_dist_le (W : DecoratedKernel Ω C μ) (f g : Test C) (p : Ω × Ω) :
    |W.moment f.1 p - W.moment g.1 p| ≤ dist f g := by
  have hf : Integrable f.1 (W.kernel p) :=
    (BoundedContinuousFunction.mkOfCompact f.1).integrable _
  have hg : Integrable g.1 (W.kernel p) :=
    (BoundedContinuousFunction.mkOfCompact g.1).integrable _
  rw [Subtype.dist_eq, moment, moment, ← integral_sub hf hg]
  have h := norm_integral_le_of_norm_le_const
    (μ := W.kernel p) (f := fun c => f.1 c - g.1 c)
    (Filter.Eventually.of_forall (fun c => by
      simpa only [Real.norm_eq_abs, ← Real.dist_eq] using f.1.dist_apply_le_dist (g := g.1) c))
  simpa [Real.norm_eq_abs, Measure.real] using h
theorem momentGraphon_lipschitz (W : DecoratedKernel Ω C μ) (f g : Test C) :
    Graphon.cutNormDiff
      (W.momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2)
      (W.momentGraphon g.1 g.1.continuous.stronglyMeasurable g.2) ≤ dist f g := by
  have hbound : ∀ᵐ p ∂μ.prod μ,
      |(W.momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2).toAEEqFun p -
        (W.momentGraphon g.1 g.1.continuous.stronglyMeasurable g.2).toAEEqFun p| ≤ dist f g := by
    filter_upwards [AEEqFun.coeFn_mk (W.moment f.1)
      (W.stronglyMeasurable_moment f.1.continuous.stronglyMeasurable).aestronglyMeasurable,
      AEEqFun.coeFn_mk (W.moment g.1)
        (W.stronglyMeasurable_moment g.1.continuous.stronglyMeasurable).aestronglyMeasurable]
      with p hf hg
    simpa only [momentGraphon, hf, hg] using W.moment_dist_le f g p
  unfold Graphon.cutNormDiff
  apply Real.iSup_le _ dist_nonneg
  intro S
  apply Real.iSup_le _ dist_nonneg
  intro _
  apply Real.iSup_le _ dist_nonneg
  intro T
  apply Real.iSup_le _ dist_nonneg
  intro _
  simp only [Graphon.rectIntegralDiff]
  have h := norm_integral_le_of_norm_le_const
    (μ := (μ.prod μ).restrict (S ×ˢ T))
    (f := fun p =>
      (W.momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2).toAEEqFun p -
        (W.momentGraphon g.1 g.1.continuous.stronglyMeasurable g.2).toAEEqFun p)
    (C := dist f g)
    (by simpa only [Real.norm_eq_abs] using ae_restrict_of_ae hbound)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right dist_nonneg (by
    simpa only [Measure.real, Measure.restrict_apply_univ] using
      (measureReal_le_one (μ := μ.prod μ) (s := S ×ˢ T))))
theorem momentGraphon_converges_of_dense_tests
    (tests : ℕ → Test C) (hdense : DenseRange tests)
    (W : ℕ → DecoratedKernel Ω C μ) (V : DecoratedKernel Ω C μ)
    (hconv : ∀ j ε, 0 < ε → ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff
        ((W n).momentGraphon (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2)
        (V.momentGraphon (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2) < ε) :
    ∀ (f : Test C) ε, 0 < ε → ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff
        ((W n).momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2)
        (V.momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2) < ε := by
  intro f ε hε
  obtain ⟨j, hj⟩ := hdense.exists_dist_lt f (by positivity : 0 < ε / 3)
  obtain ⟨N, hN⟩ := hconv j (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := Graphon.cutNormDiff_triangle
    ((W n).momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2)
    ((W n).momentGraphon (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2)
    (V.momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2)
  have h2 := Graphon.cutNormDiff_triangle
    ((W n).momentGraphon (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2)
    (V.momentGraphon (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2)
    (V.momentGraphon f.1 f.1.continuous.stronglyMeasurable f.2)
  have hleft := (W n).momentGraphon_lipschitz f (tests j)
  have hright := V.momentGraphon_lipschitz (tests j) f
  rw [dist_comm (tests j) f] at hright
  linarith [hN n hn]
end Erdos1017.DecoratedKernel
end
end
-- DecoratedPullbackMoments
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.DecoratedKernel
variable {Ω Λ C : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace C]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem momentGraphon_pullback (W : DecoratedKernel Λ C ν) (h : Ω → Λ)
    (hh : MeasurePreserving h μ ν) (f : C → ℝ) (hf : StronglyMeasurable f)
    (hbound : ∀ c, f c ∈ Set.Icc 0 1) :
    (W.pullback h hh).momentGraphon f hf hbound =
      Graphon.pullback (W.momentGraphon f hf hbound) h hh := by
  apply Graphon.ext
  apply SymmKernel.ext
  rw [Graphon.pullback_toAEEqFun]
  rfl
end Erdos1017.DecoratedKernel
namespace Erdos1017.CappedModel
variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem continuousTestIntegral_pullback (W : Model Λ ν) (h : Ω → Λ)
    (hh : MeasurePreserving h μ ν) (n : ℕ)
    (F : C(CliquePair n → CappedColor, ℝ)) :
    continuousTestIntegral (W.pullback h hh) n F = continuousTestIntegral W n F := by
  have hpi : MeasurePreserving (fun x : Fin n → Ω => h ∘ x)
      (Measure.pi (fun _ : Fin n => μ)) (Measure.pi (fun _ : Fin n => ν)) :=
    measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν) (fun _ => hh)
  have hsm : StronglyMeasurable (fun x : Fin n → Λ =>
      ∫ c, F c ∂cliqueLaw W x) := by
    change StronglyMeasurable (fun x => ∫ c, F c ∂cliqueKernel W n x)
    exact F.continuous.stronglyMeasurable.integral_kernel
  have he := integral_map_of_stronglyMeasurable (μ := Measure.pi (fun _ : Fin n => μ))
    hpi.measurable hsm
  rw [hpi.map_eq] at he
  unfold continuousTestIntegral
  simpa only [cliqueLaw, DecoratedKernel.sampleLaw_pullback, Function.comp_apply] using he.symm
end Erdos1017.CappedModel
end
end
-- GraphonFamilyRegularity
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.GraphonFamily
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype ι]
theorem regularity_refinement (W : ι → Graphon Ω μ)
    (P₀ : MeasurablePartition Ω μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : MeasurablePartition Ω μ,
      Graphon.Refines Q P₀ ∧
      Q.parts.card ≤ 4 ^ (Nat.ceil ((Fintype.card ι : ℝ) / ε ^ 2) + 1) * P₀.parts.card ∧
      ∀ i, Graphon.cutNormDiff (W i) (Graphon.stepify Q (W i)) ≤ ε := by
  classical
  let E : MeasurablePartition Ω μ → ℝ := fun P => ∑ i, Graphon.energy (W i) P
  have hnonneg (P : MeasurablePartition Ω μ) : 0 ≤ E P :=
    Finset.sum_nonneg (fun i _ => Graphon.energy_nonneg (W i) P)
  have hbound (P : MeasurablePartition Ω μ) : E P ≤ Fintype.card ι := by
    calc
      E P ≤ ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => Graphon.energy_le_one (W i) P)
      _ = Fintype.card ι := by simp
  have hstep (P : MeasurablePartition Ω μ) (i : ι)
      (hi : ε < Graphon.cutNormDiff (W i) (Graphon.stepify P (W i))) :
      ∃ Q : MeasurablePartition Ω μ, Graphon.Refines Q P ∧
        Q.parts.card ≤ 4 * P.parts.card ∧ E P + ε ^ 2 ≤ E Q := by
    obtain ⟨Q, hQP, hcard, hgain, hmono⟩ :=
      Graphon.energy_increment_pair (W i) P ε hε hi
    refine ⟨Q, hQP, hcard, ?_⟩
    have hsum : (∑ j, (Graphon.energy (W j) P + if j = i then ε ^ 2 else 0)) ≤ E Q := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hji : j = i
      · subst j
        simpa using hgain
      · simpa [hji] using hmono (W j)
    simpa [E, Finset.sum_add_distrib] using hsum
  have hiter : ∀ n : ℕ, ∀ P : MeasurablePartition Ω μ,
      ∃ Q : MeasurablePartition Ω μ, Graphon.Refines Q P ∧
        Q.parts.card ≤ 4 ^ n * P.parts.card ∧
        ((∀ i, Graphon.cutNormDiff (W i) (Graphon.stepify Q (W i)) ≤ ε) ∨
          E P + n * ε ^ 2 ≤ E Q) := by
    intro n
    induction n with
    | zero =>
      intro P
      exact ⟨P, Graphon.Refines.refl P, by simp, Or.inr (by simp)⟩
    | succ n ih =>
      intro P
      by_cases hgood : ∀ i, Graphon.cutNormDiff (W i) (Graphon.stepify P (W i)) ≤ ε
      · refine ⟨P, Graphon.Refines.refl P, ?_, Or.inl hgood⟩
        have hpow : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
        simpa using Nat.mul_le_mul_right P.parts.card hpow
      · push Not at hgood
        obtain ⟨i, hi⟩ := hgood
        obtain ⟨Q, hQP, hQcard, hgain⟩ := hstep P i hi
        obtain ⟨R, hRQ, hRcard, hresult⟩ := ih Q
        refine ⟨R, Graphon.Refines.trans hQP hRQ, ?_, ?_⟩
        · calc
            R.parts.card ≤ 4 ^ n * Q.parts.card := hRcard
            _ ≤ 4 ^ n * (4 * P.parts.card) := Nat.mul_le_mul_left _ hQcard
            _ = 4 ^ (n + 1) * P.parts.card := by rw [pow_succ, Nat.mul_assoc]
        · rcases hresult with hresult | hresult
          · exact Or.inl hresult
          · right
            push_cast
            nlinarith
  let N := Nat.ceil ((Fintype.card ι : ℝ) / ε ^ 2) + 1
  obtain ⟨Q, hQP, hcard, hresult⟩ := hiter N P₀
  refine ⟨Q, hQP, hcard, ?_⟩
  rcases hresult with hresult | hresult
  · exact hresult
  · exfalso
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hceil := (div_le_iff₀ hεsq).mp (Nat.le_ceil ((Fintype.card ι : ℝ) / ε ^ 2))
    have hN : (Fintype.card ι : ℝ) < N * ε ^ 2 := by
      dsimp [N]
      push_cast
      nlinarith
    have hQ := hbound Q
    have hP := hnonneg P₀
    linarith
theorem regularity (W : ι → Graphon Ω μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : MeasurablePartition Ω μ,
      P.parts.card ≤ 4 ^ (Nat.ceil ((Fintype.card ι : ℝ) / ε ^ 2) + 1) ∧
      ∀ i, Graphon.cutNormDiff (W i) (Graphon.stepify P (W i)) ≤ ε := by
  obtain ⟨P, _, hcard, happrox⟩ :=
    regularity_refinement W (Graphon.trivialPartition (α := Ω) (μ := μ)) ε hε
  exact ⟨P, by simpa only [Graphon.trivialPartition_card, mul_one] using hcard, happrox⟩
end Erdos1017.GraphonFamily
end
end
-- GraphonFamilyRounding
section
noncomputable section
open MeasureTheory
open Graphon
open scoped ENNReal
namespace Erdos1017.GraphonFamily
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem exists_common_equipartition_rounding
    (P : MeasurablePartition Ω μ) {q : ℕ} (hq : 0 < q) :
    ∃ (Q : MeasurablePartition Ω μ) (parent : Set Ω → Set Ω)
      (hparent : ∀ A, parent A ∈ P.parts),
      Q.parts.card = q ∧
      (∀ A ∈ Q.parts, μ A = (1 : ℝ≥0∞) / q) ∧
      ∀ (c : Set Ω → Set Ω → ℝ)
        (hc_symm : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T = c T S)
        (hc_mem : ∀ S ∈ P.parts, ∀ T ∈ P.parts, c S T ∈ Set.Icc 0 1),
        cutNormDiff (mkStepGraphon P c hc_symm hc_mem)
          (mkStepGraphon Q (fun A B => c (parent A) (parent B))
            (fun A _ B _ => hc_symm _ (hparent A) _ (hparent B))
            (fun A _ B _ => hc_mem _ (hparent A) _ (hparent B)))
          ≤ 2 * (P.parts.card : ℝ) / q := by
  classical
  obtain ⟨Q, hQcard, hQmu, bad, hbad_meas, hbad_le, hrefine⟩ :=
    exists_equipartition_almost_refining P hq
  have hQne : Q.parts.Nonempty := by rw [← Finset.card_pos, hQcard]; exact hq
  obtain ⟨A₀, hA₀⟩ := hQne
  obtain ⟨S₀, hS₀, -⟩ := hrefine A₀ hA₀
  choose par hpar_mem hpar_sub using hrefine
  set parentOf : Set Ω → Set Ω := fun A => if hA : A ∈ Q.parts then par A hA else S₀
    with hpar_def
  have hparentOf_mem : ∀ A, parentOf A ∈ P.parts := by
    intro A
    simp only [hpar_def]
    by_cases hA : A ∈ Q.parts
    · rw [dite_eq_left hA]; exact hpar_mem A hA
    · rw [dite_eq_right hA]; exact hS₀
  have hparentOf_sub : ∀ A, A ∈ Q.parts → A \ bad ⊆ parentOf A := by
    intro A hA
    simp only [hpar_def]
    rw [dite_eq_left hA]; exact hpar_sub A hA
  refine ⟨Q, parentOf, hparentOf_mem, hQcard, hQmu, ?_⟩
  intro c hc_symm hc_mem
  set cQ : Set Ω → Set Ω → ℝ := fun A B => c (parentOf A) (parentOf B) with hcQ_def
  have hcQ_symm : ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ A B = cQ B A := by
    intro A _ B _
    simp only [hcQ_def]
    exact hc_symm _ (hparentOf_mem A) _ (hparentOf_mem B)
  have hcQ_mem : ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ A B ∈ Set.Icc 0 1 := by
    intro A _ B _
    simp only [hcQ_def]
    exact hc_mem _ (hparentOf_mem A) _ (hparentOf_mem B)
  have hU_eq : ∀ᵐ p ∂(μ.prod μ),
      (mkStepGraphon P c hc_symm hc_mem).toAEEqFun p = mkStepFun P c p :=
    AEEqFun.coeFn_mk (mkStepFun P c) (mkStepFun_measurable P c).aestronglyMeasurable
  have hW_eq : ∀ᵐ p ∂(μ.prod μ),
      (mkStepGraphon Q cQ hcQ_symm hcQ_mem).toAEEqFun p = mkStepFun Q cQ p :=
    AEEqFun.coeFn_mk (mkStepFun Q cQ) (mkStepFun_measurable Q cQ).aestronglyMeasurable
  have hAcov : ∀ᵐ p ∂(μ.prod μ), ∃ A ∈ Q.parts, p.1 ∈ A :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst Q.ae_covers
  have hBcov : ∀ᵐ p ∂(μ.prod μ), ∃ B ∈ Q.parts, p.2 ∈ B :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd Q.ae_covers
  refine le_trans (cutNormDiff_le_of_ae_agree_off_strip _ _ bad hbad_meas ?_) ?_
  ·
    filter_upwards [hU_eq, hW_eq, hAcov, hBcov] with p hPeq hQeq hAc hBc h1 h2
    obtain ⟨A, hA, hpA⟩ := hAc
    obtain ⟨B, hB, hpB⟩ := hBc
    have hp1par : p.1 ∈ parentOf A := hparentOf_sub A hA ⟨hpA, h1⟩
    have hp2par : p.2 ∈ parentOf B := hparentOf_sub B hB ⟨hpB, h2⟩
    rw [hPeq, hQeq,
      mkStepFun_eq_at P c (hparentOf_mem A) (hparentOf_mem B)
        (Set.mem_prod.mpr ⟨hp1par, hp2par⟩),
      mkStepFun_eq_at Q cQ hA hB (Set.mem_prod.mpr ⟨hpA, hpB⟩)]
  ·
    have hqE : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
    have hne : ((P.parts.card : ℝ≥0∞) / q) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hqE
    have hbad_toReal : (μ bad).toReal ≤ (P.parts.card : ℝ) / q := by
      calc (μ bad).toReal ≤ ((P.parts.card : ℝ≥0∞) / q).toReal :=
            ENNReal.toReal_mono hne hbad_le
        _ = (P.parts.card : ℝ) / q := by
            rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    rw [mul_div_assoc]
    linarith [hbad_toReal]
theorem reround_family_to_equipartition
    (P : MeasurablePartition Ω μ) (c : ι → Set Ω → Set Ω → ℝ)
    (hc_symm : ∀ i, ∀ S ∈ P.parts, ∀ T ∈ P.parts, c i S T = c i T S)
    (hc_mem : ∀ i, ∀ S ∈ P.parts, ∀ T ∈ P.parts, c i S T ∈ Set.Icc 0 1)
    {q : ℕ} (hq : 0 < q) :
    ∃ (Q : MeasurablePartition Ω μ) (cQ : ι → Set Ω → Set Ω → ℝ)
      (hcQ_symm : ∀ i, ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ i A B = cQ i B A)
      (hcQ_mem : ∀ i, ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, cQ i A B ∈ Set.Icc 0 1),
      Q.parts.card = q ∧
      (∀ A ∈ Q.parts, μ A = (1 : ℝ≥0∞) / q) ∧
      ∀ i, cutNormDiff (mkStepGraphon P (c i) (hc_symm i) (hc_mem i))
        (mkStepGraphon Q (cQ i) (hcQ_symm i) (hcQ_mem i))
        ≤ 2 * (P.parts.card : ℝ) / q := by
  obtain ⟨Q, parent, hparent, hQcard, hQmu, happrox⟩ :=
    exists_common_equipartition_rounding P hq
  refine ⟨Q, fun i A B => c i (parent A) (parent B),
    (fun i A _ B _ => hc_symm i _ (hparent A) _ (hparent B)),
    (fun i A _ B _ => hc_mem i _ (hparent A) _ (hparent B)), hQcard, hQmu, ?_⟩
  intro i
  exact happrox (c i) (hc_symm i) (hc_mem i)
end Erdos1017.GraphonFamily
end
end
-- GraphonFamilyNets
section
noncomputable section
open MeasureTheory
open Graphon
open scoped ENNReal
namespace Erdos1017.GraphonFamily
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [NullSingletonClass μ] [Fintype ι]
theorem exists_finite_net (ε : ℝ) (hε : ε > 0) :
    ∃ (S : Finset (ι → Graphon Ω μ)), ∀ W : ι → Graphon Ω μ,
      ∃ V ∈ S, ∃ e : Ω ≃ᵐ Ω, ∃ he : MeasurePreserving e μ μ,
        ∀ i, Graphon.cutNormDiff (Graphon.pullback (W i) e he) (V i) ≤ ε := by
  classical
  set ε₃ := ε / 3 with hε₃_def
  have hε₃ : ε₃ > 0 := by positivity
  set N := Nat.ceil (3 / ε) with hN_def
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h1N_le : (1 : ℝ) / N ≤ ε₃ := by
    rw [hε₃_def]
    have hN_le : (3 / ε : ℝ) ≤ N := Nat.le_ceil (3 / ε)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN_pos) (by norm_num : (0:ℝ) < 3), one_mul]
    calc (3 : ℝ) = ε * (3 / ε) := by field_simp
      _ ≤ ε * N := by apply mul_le_mul_of_nonneg_left hN_le hε.le
  set m₀ := 4 ^ (Nat.ceil ((Fintype.card ι : ℝ) / ε₃ ^ 2) + 1) with hm₀_def
  set q := Nat.ceil (6 * (m₀ : ℝ) / ε) + 1 with hq_def
  have hq : 0 < q := by omega
  have hq_real : (0 : ℝ) < q := by exact_mod_cast hq
  have hεq : 6 * (m₀ : ℝ) ≤ ε * q := by
    have h1 : (6 * (m₀ : ℝ) / ε) ≤ q := by
      have hc := Nat.le_ceil (6 * (m₀ : ℝ) / ε)
      rw [hq_def]; push_cast; linarith
    calc 6 * (m₀ : ℝ) = ε * (6 * (m₀ : ℝ) / ε) := by field_simp
      _ ≤ ε * q := by apply mul_le_mul_of_nonneg_left h1 hε.le
  have h2m0q : 2 * (m₀ : ℝ) / q ≤ ε₃ := by
    rw [div_le_iff₀ hq_real, hε₃_def]; nlinarith [hεq]
  obtain ⟨E, hEcard, hEmu, -⟩ :=
    exists_equipartition_almost_refining (trivialPartition (α := Ω) (μ := μ)) hq
  set eqE := (E.parts.equivFinOfCardEq hEcard).symm with heqE_def
  set ιE : Fin q → Set Ω := fun i => (eqE i : Set Ω) with hιE_def
  have hιE_mem : ∀ i, ιE i ∈ E.parts := fun i => (eqE i).2
  have hιE_inj : Function.Injective ιE := fun i j h => eqE.injective (Subtype.ext h)
  have hιE_mu : ∀ i, μ (ιE i) = (1 : ℝ≥0∞) / q := fun i => hEmu _ (hιE_mem i)
  let toCoeff : (ι → ↑E.parts → ↑E.parts → Fin (N + 1)) → ι → Set Ω → Set Ω → ℝ :=
    fun f i S T =>
      if hS : S ∈ E.parts then
        if hT : T ∈ E.parts then
          ((f i ⟨S, hS⟩ ⟨T, hT⟩ : ℕ) + (f i ⟨T, hT⟩ ⟨S, hS⟩ : ℕ)) / (2 * N)
        else 0
      else 0
  have htoCoeff_symm : ∀ f, ∀ i, ∀ S ∈ E.parts, ∀ T ∈ E.parts,
      toCoeff f i S T = toCoeff f i T S := by
    intro f i S hS T hT
    simp only [toCoeff, hS, hT, dite_eq_left]
    ring
  have htoCoeff_mem : ∀ f, ∀ i, ∀ S ∈ E.parts, ∀ T ∈ E.parts,
      toCoeff f i S T ∈ Set.Icc 0 1 := by
    intro f i S hS T hT
    simp only [toCoeff, hS, hT, dite_eq_left, Set.mem_Icc]
    refine ⟨by positivity, ?_⟩
    have h1 : (f i ⟨S, hS⟩ ⟨T, hT⟩ : ℕ) ≤ N := by omega
    have h2 : (f i ⟨T, hT⟩ ⟨S, hS⟩ : ℕ) ≤ N := by omega
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
    have h1' : (↑(f i ⟨S, hS⟩ ⟨T, hT⟩ : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h1
    have h2' : (↑(f i ⟨T, hT⟩ ⟨S, hS⟩ : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2
    linarith
  let netMap : (ι → ↑E.parts → ↑E.parts → Fin (N + 1)) → ι → Graphon Ω μ :=
    fun f i => mkStepGraphon E (toCoeff f i) (htoCoeff_symm f i) (htoCoeff_mem f i)
  let net : Finset (ι → Graphon Ω μ) := Finset.univ.image netMap
  use net
  intro W
  obtain ⟨P_W, hP_W_card, hP_W_close⟩ := regularity W ε₃ hε₃
  have hRA_symm : ∀ i, ∀ S ∈ P_W.parts, ∀ T ∈ P_W.parts,
      rectAverage (W i) S T = rectAverage (W i) T S := by
    intro i S hS T hT
    exact rectAverage_symm (W i) S T (P_W.measurableSet_part hS) (P_W.measurableSet_part hT)
  have hRA_mem : ∀ i, ∀ S ∈ P_W.parts, ∀ T ∈ P_W.parts,
      rectAverage (W i) S T ∈ Set.Icc 0 1 := by
    intro i S hS T hT
    exact rectAverage_mem_Icc (W i) S T (P_W.measurableSet_part hS) (P_W.measurableSet_part hT)
  let V_avg : ι → Graphon Ω μ := fun i =>
    mkStepGraphon P_W (rectAverage (W i)) (hRA_symm i) (hRA_mem i)
  have h_cn_stepavg : ∀ i, cutNormDiff (stepify P_W (W i)) (V_avg i) = 0 := by
    intro i
    have h_stepify_eq_avg : ∀ᵐ p ∂(μ.prod μ),
        (stepify P_W (W i)).toAEEqFun p = (V_avg i).toAEEqFun p := by
      have h_fun_eq : stepifyFun P_W (W i) = mkStepFun P_W (rectAverage (W i)) := rfl
      have h1 := stepify_ae P_W (W i)
      have h2 : ∀ᵐ p ∂(μ.prod μ), (V_avg i).toAEEqFun p =
          mkStepFun P_W (rectAverage (W i)) p := AEEqFun.coeFn_mk _ _
      filter_upwards [h1, h2] with p hp1 hp2
      rw [hp1, h_fun_eq, hp2]
    unfold cutNormDiff rectIntegralDiff
    apply le_antisymm
    · apply Real.iSup_le _ le_rfl
      intro S'; apply Real.iSup_le _ le_rfl
      intro hS'; apply Real.iSup_le _ le_rfl
      intro T'; apply Real.iSup_le _ le_rfl
      intro hT'
      have h_ae : ∀ᵐ p ∂(μ.prod μ),
          (stepify P_W (W i)).toAEEqFun p - (V_avg i).toAEEqFun p = 0 := by
        filter_upwards [h_stepify_eq_avg] with p hp
        rw [hp, sub_self]
      have h_zero : ∫ p in S' ×ˢ T',
          ((stepify P_W (W i)).toAEEqFun p - (V_avg i).toAEEqFun p) ∂(μ.prod μ) = 0 := by
        rw [setIntegral_congr_ae (hS'.prod hT') (h_ae.mono (fun p hp _ => hp))]
        simp
      rw [h_zero]; simp
    · exact cutNormDiff_nonneg _ _
  obtain ⟨Q, cQ, hcQ_symm, hcQ_mem, hQcard, hQmu, hbound⟩ :=
    reround_family_to_equipartition P_W (fun i => rectAverage (W i)) hRA_symm hRA_mem hq
  let V_Q : ι → Graphon Ω μ := fun i => mkStepGraphon Q (cQ i) (hcQ_symm i) (hcQ_mem i)
  have h_cn_reround : ∀ i, cutNormDiff (V_avg i) (V_Q i) ≤ ε₃ := by
    intro i
    calc cutNormDiff (V_avg i) (V_Q i)
        ≤ 2 * (P_W.parts.card : ℝ) / q := hbound i
      _ ≤ 2 * (m₀ : ℝ) / q := by gcongr
      _ ≤ ε₃ := h2m0q
  let roundCQ : ι → Set Ω → Set Ω → ℝ := fun i S T =>
    if hS : S ∈ Q.parts then
      if hT : T ∈ Q.parts then
        (Nat.floor (cQ i S T * N) : ℝ) / N
      else 0
    else 0
  have hroundCQ_symm : ∀ i, ∀ S ∈ Q.parts, ∀ T ∈ Q.parts, roundCQ i S T = roundCQ i T S := by
    intro i S hS T hT
    simp only [roundCQ, hS, hT, dite_eq_left]
    rw [hcQ_symm i S hS T hT]
  have hroundCQ_mem : ∀ i, ∀ S ∈ Q.parts, ∀ T ∈ Q.parts, roundCQ i S T ∈ Set.Icc 0 1 := by
    intro i S hS T hT
    simp only [roundCQ, hS, hT, dite_eq_left, Set.mem_Icc]
    have hc := hcQ_mem i S hS T hT
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Nat.cast_pos.mpr hN_pos)]
    have : cQ i S T * N ≤ N := by nlinarith [hc.2]
    exact_mod_cast Nat.floor_le_of_le (by exact_mod_cast this)
  have hroundCQ_close : ∀ i, ∀ S ∈ Q.parts, ∀ T ∈ Q.parts,
      |cQ i S T - roundCQ i S T| ≤ 1 / (N : ℝ) := by
    intro i S hS T hT
    simp only [roundCQ, hS, hT, dite_eq_left]
    have hc := hcQ_mem i S hS T hT
    have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h_nn : 0 ≤ cQ i S T * N := mul_nonneg hc.1 (Nat.cast_nonneg N)
    have h_floor_le : (Nat.floor (cQ i S T * N) : ℝ) ≤ cQ i S T * N := Nat.floor_le h_nn
    have h_lt : cQ i S T * ↑N < (Nat.floor (cQ i S T * ↑N) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h_sub_nn : 0 ≤ cQ i S T - (↑⌊cQ i S T * ↑N⌋₊ : ℝ) / N := by
        rw [sub_nonneg, div_le_iff₀ hN_pos']; linarith
      have h_inv_pos : (0 : ℝ) < 1 / N := div_pos one_pos hN_pos'
      linarith
    · rw [sub_le_iff_le_add,
        show 1 / (↑N : ℝ) + (↑⌊cQ i S T * ↑N⌋₊ : ℝ) / ↑N =
          (↑⌊cQ i S T * ↑N⌋₊ + 1) / ↑N from by ring, le_div_iff₀ hN_pos']
      linarith
  let V_QR : ι → Graphon Ω μ := fun i =>
    mkStepGraphon Q (roundCQ i) (hroundCQ_symm i) (hroundCQ_mem i)
  have h_cn_grid : ∀ i, cutNormDiff (V_Q i) (V_QR i) ≤ ε₃ := by
    intro i
    calc cutNormDiff (V_Q i) (V_QR i)
        ≤ 1 / (N : ℝ) := cutNormDiff_mkStepGraphon_le Q (cQ i) (roundCQ i)
            (hcQ_symm i) (hcQ_mem i) (hroundCQ_symm i) (hroundCQ_mem i)
            (1 / N) (hroundCQ_close i)
      _ ≤ ε₃ := h1N_le
  set eqQ := (Q.parts.equivFinOfCardEq hQcard).symm with heqQ_def
  set ιQ : Fin q → Set Ω := fun i => (eqQ i : Set Ω) with hιQ_def
  have hιQ_mem : ∀ i, ιQ i ∈ Q.parts := fun i => (eqQ i).2
  have hιQ_inj : Function.Injective ιQ := fun i j h => eqQ.injective (Subtype.ext h)
  have hιQ_mu : ∀ i, μ (ιQ i) = (1 : ℝ≥0∞) / q := fun i => hQmu _ (hιQ_mem i)
  have hμ_match : ∀ i, μ (ιE i) = μ (ιQ i) := fun i => by rw [hιE_mu, hιQ_mu]
  obtain ⟨e, he, h_align⟩ :=
    MeasurePreserving.exists_controlled_cell_alignment E Q ιE ιQ
      hιE_mem hιQ_mem hιE_inj hιQ_inj hμ_match
  let f : ι → ↑E.parts → ↑E.parts → Fin (N + 1) := fun i S T =>
    ⟨Nat.floor (cQ i (ιQ (eqE.symm S)) (ιQ (eqE.symm T)) * N), by
      have hc := hcQ_mem i (ιQ (eqE.symm S)) (hιQ_mem _) (ιQ (eqE.symm T)) (hιQ_mem _)
      apply Nat.lt_succ_of_le
      exact Nat.floor_le_of_le
        (by exact_mod_cast (by nlinarith [hc.2] :
          cQ i (ιQ (eqE.symm S)) (ιQ (eqE.symm T)) * ↑N ≤ ↑N))⟩
  have h_coeff_eq : ∀ i, ∀ S (hS : S ∈ E.parts) T (hT : T ∈ E.parts),
      toCoeff f i S T = roundCQ i (ιQ (eqE.symm ⟨S, hS⟩)) (ιQ (eqE.symm ⟨T, hT⟩)) := by
    intro i S hS T hT
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [toCoeff, hS, hT, dite_eq_left, f, roundCQ,
      hιQ_mem (eqE.symm ⟨S, hS⟩), hιQ_mem (eqE.symm ⟨T, hT⟩)]
    have h_symm := hcQ_symm i (ιQ (eqE.symm ⟨T, hT⟩)) (hιQ_mem _)
      (ιQ (eqE.symm ⟨S, hS⟩)) (hιQ_mem _)
    rw [h_symm]
    field_simp
    ring
  have hf_mem : netMap f ∈ net := Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
  have h_align_all : ∀ᵐ x ∂μ, ∀ i, x ∈ ιE i → e x ∈ ιQ i := (ae_all_iff).mpr h_align
  have h_e_fst : ∀ᵐ p ∂(μ.prod μ), ∀ i, p.1 ∈ ιE i → e p.1 ∈ ιQ i :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h_align_all
  have h_e_snd : ∀ᵐ p ∂(μ.prod μ), ∀ i, p.2 ∈ ιE i → e p.2 ∈ ιQ i :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h_align_all
  have h_fst : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ E.parts, p.1 ∈ S :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst E.ae_covers
  have h_snd : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ E.parts, p.2 ∈ S :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd E.ae_covers
  have h_pb_ae (i : ι) : ∀ᵐ p ∂(μ.prod μ),
      (pullback (V_QR i) e he).toAEEqFun p = (netMap f i).toAEEqFun p := by
    have h_pb := pullback_ae (V_QR i) (⇑e) he
    have h_net : ∀ᵐ p ∂(μ.prod μ),
        (netMap f i).toAEEqFun p = mkStepFun E (toCoeff f i) p := AEEqFun.coeFn_mk _ _
    have h_vr : ∀ᵐ p ∂(μ.prod μ),
        (V_QR i).toAEEqFun p = mkStepFun Q (roundCQ i) p := AEEqFun.coeFn_mk _ _
    have h_vr_image : ∀ᵐ p ∂(μ.prod μ),
        (V_QR i).toAEEqFun (e p.1, e p.2) =
          mkStepFun Q (roundCQ i) (e p.1, e p.2) :=
      (MeasurePreserving.prod he he).quasiMeasurePreserving.ae h_vr
    filter_upwards [h_pb, h_net, h_vr_image, h_fst, h_snd, h_e_fst, h_e_snd]
      with p h_pb h_net h_vr_image ⟨S₁, hS₁, hpS₁⟩ ⟨S₂, hS₂, hpS₂⟩ h_ef h_es
    rw [h_pb]
    have hpi₁ : p.1 ∈ ιE (eqE.symm ⟨S₁, hS₁⟩) := by
      show p.1 ∈ ((eqE (eqE.symm ⟨S₁, hS₁⟩)) : Set Ω)
      rw [Equiv.apply_symm_apply]; exact hpS₁
    have hpi₂ : p.2 ∈ ιE (eqE.symm ⟨S₂, hS₂⟩) := by
      show p.2 ∈ ((eqE (eqE.symm ⟨S₂, hS₂⟩)) : Set Ω)
      rw [Equiv.apply_symm_apply]; exact hpS₂
    have heQ₁ : e p.1 ∈ ιQ (eqE.symm ⟨S₁, hS₁⟩) := h_ef _ hpi₁
    have heQ₂ : e p.2 ∈ ιQ (eqE.symm ⟨S₂, hS₂⟩) := h_es _ hpi₂
    have h_vr_val : (V_QR i).toAEEqFun (e p.1, e p.2)
        = roundCQ i (ιQ (eqE.symm ⟨S₁, hS₁⟩)) (ιQ (eqE.symm ⟨S₂, hS₂⟩)) := by
      rw [h_vr_image]
      exact mkStepFun_eq_at Q (roundCQ i) (hιQ_mem _) (hιQ_mem _)
        (Set.mem_prod.mpr ⟨heQ₁, heQ₂⟩)
    rw [h_vr_val, h_net,
      mkStepFun_eq_at E (toCoeff f i) hS₁ hS₂ (Set.mem_prod.mpr ⟨hpS₁, hpS₂⟩),
      h_coeff_eq i S₁ hS₁ S₂ hS₂]
  have h_cn_pb (i : ι) : cutNormDiff (pullback (V_QR i) e he) (netMap f i) = 0 := by
    apply le_antisymm
    · unfold cutNormDiff rectIntegralDiff
      apply Real.iSup_le _ le_rfl; intro S'
      apply Real.iSup_le _ le_rfl; intro hS'
      apply Real.iSup_le _ le_rfl; intro T'
      apply Real.iSup_le _ le_rfl; intro hT'
      have h_zero_ae : ∀ᵐ p ∂(μ.prod μ),
          (pullback (V_QR i) e he).toAEEqFun p - (netMap f i).toAEEqFun p = 0 := by
        filter_upwards [h_pb_ae i] with p hp; rw [hp, sub_self]
      rw [setIntegral_congr_ae (hS'.prod hT') (h_zero_ae.mono (fun p hp _ => hp))]
      simp
    · exact cutNormDiff_nonneg _ _
  refine ⟨netMap f, hf_mem, e, he, ?_⟩
  intro i
  have h1 := cutNormDiff_triangle (pullback (W i) e he)
    (pullback (stepify P_W (W i)) e he) (netMap f i)
  have h2 := cutNormDiff_triangle (pullback (stepify P_W (W i)) e he)
    (pullback (V_avg i) e he) (netMap f i)
  have h3 := cutNormDiff_triangle (pullback (V_avg i) e he)
    (pullback (V_Q i) e he) (netMap f i)
  have h4 := cutNormDiff_triangle (pullback (V_Q i) e he)
    (pullback (V_QR i) e he) (netMap f i)
  have hstep := cutNormDiff_pullback_measurableEquiv (W i) (stepify P_W (W i)) e he
  have havg := cutNormDiff_pullback_measurableEquiv (stepify P_W (W i)) (V_avg i) e he
  have hreround := cutNormDiff_pullback_measurableEquiv (V_avg i) (V_Q i) e he
  have hgrid := cutNormDiff_pullback_measurableEquiv (V_Q i) (V_QR i) e he
  rw [hstep] at h1
  rw [havg] at h2
  rw [hreround] at h3
  rw [hgrid] at h4
  linarith [hP_W_close i, h_cn_stepavg i, h_cn_reround i, h_cn_grid i, h_cn_pb i,
    h1, h2, h3, h4]
end Erdos1017.GraphonFamily
end
end
-- GraphonFamilyCompactness
section
noncomputable section
open MeasureTheory
namespace Erdos1017.GraphonFamily
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]
theorem common_alignment_of_center (U V C : ι → Graphon Ω μ)
    (p : ι → Prop) (ε : ℝ) (e f : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e μ μ) (hf : MeasurePreserving f μ μ)
    (hU : ∀ i, p i → Graphon.cutNormDiff (Graphon.pullback (U i) e he) (C i) ≤ ε)
    (hV : ∀ i, p i → Graphon.cutNormDiff (Graphon.pullback (V i) f hf) (C i) ≤ ε) :
    ∃ (g : Ω ≃ᵐ Ω) (hg : MeasurePreserving g μ μ),
      ∀ i, p i → Graphon.cutNormDiff (Graphon.pullback (U i) g hg) (V i) ≤ 2 * ε := by
  let g := f.symm.trans e
  have hg : MeasurePreserving g μ μ := he.comp (hf.symm f)
  refine ⟨g, hg, fun i hi => ?_⟩
  have hcancel : Graphon.pullback (Graphon.pullback (V i) f hf) f.symm (hf.symm f) = V i := by
    rw [Graphon.pullback_pullback]
    simpa only [f.self_comp_symm] using Graphon.pullback_id (V i)
  calc
    Graphon.cutNormDiff (Graphon.pullback (U i) g hg) (V i)
        = Graphon.cutNormDiff
          (Graphon.pullback (Graphon.pullback (U i) e he) f.symm (hf.symm f))
          (Graphon.pullback (Graphon.pullback (V i) f hf) f.symm (hf.symm f)) := by
            rw [hcancel, Graphon.pullback_pullback]
            rfl
    _ = Graphon.cutNormDiff (Graphon.pullback (U i) e he)
          (Graphon.pullback (V i) f hf) :=
        Graphon.cutNormDiff_pullback_measurableEquiv _ _ f.symm (hf.symm f)
    _ ≤ Graphon.cutNormDiff (Graphon.pullback (U i) e he) (C i) +
          Graphon.cutNormDiff (C i) (Graphon.pullback (V i) f hf) :=
        Graphon.cutNormDiff_triangle _ _ _
    _ ≤ 2 * ε := by rw [Graphon.cutNormDiff_symm (C i)]; linarith [hU i hi, hV i hi]
theorem exists_subsequence_common_fibers {K : ℕ → Type*} [∀ k, Finite (K k)]
    (c : ∀ k, ℕ → K k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, c k (φ (k + 1)) = c k (φ k) := by
  classical
  have hrefine (A : Set ℕ) (hA : A.Infinite) (k : ℕ) :
      ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ ∀ m ∈ B, ∀ n ∈ B, c k m = c k n := by
    let g : A → K k := fun n => c k n
    have : Infinite A := Set.infinite_coe_iff.mpr hA
    obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber g
    refine ⟨Subtype.val '' (g ⁻¹' {v}), ?_, ?_, ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact n.property
    · exact (Set.infinite_coe_iff.mp hv).image Subtype.val_injective.injOn
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
      exact (Set.mem_singleton_iff.mp hm).trans (Set.mem_singleton_iff.mp hn).symm
  choose B hB using hrefine
  let J : ℕ → {A : Set ℕ // A.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun k A => ⟨B A.1 A.2 k, (hB A.1 A.2 k).2.1⟩
  have hnest (k : ℕ) : (J (k + 1)).1 ⊆ (J k).1 := (hB (J k).1 (J k).2 k).1
  have hpick (k bound : ℕ) : ∃ n ∈ (J (k + 1)).1, bound < n :=
    (J (k + 1)).2.exists_gt bound
  choose next hnext_mem hnext_gt using hpick
  let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k n => next (k + 1) n
  refine ⟨φ, strictMono_nat_of_lt_succ (fun k => hnext_gt (k + 1) (φ k)), fun k => ?_⟩
  have hmem (k : ℕ) : φ k ∈ (J (k + 1)).1 := by
    cases k with
    | zero => exact hnext_mem 0 0
    | succ k => exact hnext_mem (k + 1) (φ k)
  exact (hB (J k).1 (J k).2 k).2.2 _ (hnest (k + 1) (hmem (k + 1))) _ (hmem k)
theorem exists_common_realignment (W : ℕ → ι → Graphon Ω μ)
    (p : ℕ → ι → Prop) (δ : ℕ → ℝ)
    (hW : ∀ k, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
      ∀ i, p k i → Graphon.cutNormDiff (Graphon.pullback (W (k + 1) i) e he) (W k i) ≤ δ k) :
    ∃ (f : ℕ → Ω ≃ᵐ Ω) (hf : ∀ k, MeasurePreserving (f k) μ μ),
      ∀ k i, p k i → Graphon.cutNormDiff
        (Graphon.pullback (W (k + 1) i) (f (k + 1)) (hf (k + 1)))
        (Graphon.pullback (W k i) (f k) (hf k)) ≤ δ k := by
  choose e he hbound using hW
  let f : ℕ → Ω ≃ᵐ Ω := Nat.rec (MeasurableEquiv.refl Ω) fun k prev => prev.trans (e k)
  have hf : ∀ k, MeasurePreserving (f k) μ μ := by
    intro k
    induction k with
    | zero => exact MeasurePreserving.id μ
    | succ k ih => exact (he k).comp ih
  refine ⟨f, hf, fun k i hi => ?_⟩
  show Graphon.cutNormDiff
    (Graphon.pullback (W (k + 1) i) (↑(e k) ∘ ↑(f k)) ((he k).comp (hf k)))
    (Graphon.pullback (W k i) (f k) (hf k)) ≤ δ k
  rw [← Graphon.pullback_pullback (W (k + 1) i) (e k) (he k) (f k) (hf k)]
  rw [Graphon.cutNormDiff_pullback_measurableEquiv _ _ (f k) (hf k)]
  exact hbound k i hi
theorem exists_rapid_subsequence {K : ℕ → Type*} [∀ k, Finite (K k)]
    (W : ℕ → ι → Graphon Ω μ) (C : ∀ k, K k → ι → Graphon Ω μ)
    (p : ℕ → ι → Prop) (ε : ℕ → ℝ)
    (happrox : ∀ k n, ∃ c : K k, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
      ∀ i, p k i → Graphon.cutNormDiff (Graphon.pullback (W n i) e he) (C k c i) ≤ ε k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
        ∀ i, p k i → Graphon.cutNormDiff
          (Graphon.pullback (W (φ (k + 1)) i) e he) (W (φ k) i) ≤ 2 * ε k := by
  choose c e he hbound using happrox
  obtain ⟨φ, hφ, hc⟩ := exists_subsequence_common_fibers c
  refine ⟨φ, hφ, fun k => ?_⟩
  apply common_alignment_of_center (W (φ (k + 1))) (W (φ k)) (C k (c k (φ k)))
    (p k) (ε k) (e k (φ (k + 1))) (e k (φ k)) (he k (φ (k + 1))) (he k (φ k))
  · intro i hi
    rw [← hc k]
    exact hbound k (φ (k + 1)) i hi
  · exact hbound k (φ k)
theorem exists_common_limit_of_summable [StandardBorelSpace Ω]
    (W : ℕ → ι → Graphon Ω μ) (p : ℕ → ι → Prop) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 ≤ δ k) (hsum : Summable δ)
    (hcover : ∀ i, ∃ M, ∀ k ≥ M, p k i)
    (hW : ∀ k, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
      ∀ i, p k i → Graphon.cutNormDiff (Graphon.pullback (W (k + 1) i) e he) (W k i) ≤ δ k) :
    ∃ (L : ι → Graphon Ω μ) (f : ℕ → Ω ≃ᵐ Ω)
      (hf : ∀ k, MeasurePreserving (f k) μ μ),
      ∀ i ε, 0 < ε → ∃ N, ∀ n ≥ N,
        Graphon.cutNormDiff (Graphon.pullback (W n i) (f n) (hf n)) (L i) < ε := by
  obtain ⟨f, hf, hbound⟩ := exists_common_realignment W p δ hW
  have hlimit (i : ι) : ∃ L : Graphon Ω μ, ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff (Graphon.pullback (W n i) (f n) (hf n)) L < ε := by
    obtain ⟨M, hM⟩ := hcover i
    have hshift : Summable (fun k => δ (M + k)) :=
      hsum.comp_injective (fun _ _ h => by omega)
    obtain ⟨L, hL⟩ := Graphon.exists_cutNormDiff_limit_of_summable
      (fun n => Graphon.pullback (W (M + n) i) (f (M + n)) (hf (M + n)))
      (fun n => δ (M + n)) (fun n => hδ (M + n)) hshift
      (fun k => by simpa [Nat.add_assoc] using hbound (M + k) i (hM _ (by omega)))
    refine ⟨L, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hL ε hε
    refine ⟨M + N, fun n hn => ?_⟩
    have h := hN (n - M) (by omega)
    simpa [Nat.add_sub_of_le (show M ≤ n by omega)] using h
  choose L hL using hlimit
  exact ⟨L, f, hf, hL⟩
theorem compact_of_finite_covers [StandardBorelSpace Ω]
    {K : ℕ → Type*} [∀ k, Finite (K k)]
    (W : ℕ → ι → Graphon Ω μ) (C : ∀ k, K k → ι → Graphon Ω μ)
    (p : ℕ → ι → Prop) (hcover : ∀ i, ∃ M, ∀ k ≥ M, p k i)
    (happrox : ∀ k n, ∃ c : K k, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
      ∀ i, p k i → Graphon.cutNormDiff
        (Graphon.pullback (W n i) e he) (C k c i) ≤ ((1 : ℝ) / 2) ^ k) :
    ∃ (L : ι → Graphon Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ),
        ∀ i ε, 0 < ε → ∃ N, ∀ n ≥ N,
          Graphon.cutNormDiff (Graphon.pullback (W (φ n) i) (e n) (he n)) (L i) < ε := by
  obtain ⟨φ, hφ, hchain⟩ := exists_rapid_subsequence W C p (fun k => ((1 : ℝ) / 2) ^ k) happrox
  have hsum : Summable (fun k : ℕ => 2 * ((1 : ℝ) / 2) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left 2
  obtain ⟨L, e, he, hL⟩ := exists_common_limit_of_summable
    (fun n => W (φ n)) p (fun k => 2 * ((1 : ℝ) / 2) ^ k)
    (fun k => by positivity) hsum hcover hchain
  exact ⟨L, φ, hφ, e, he, hL⟩
theorem compact_countable_of_finite_nets [StandardBorelSpace Ω]
    (hnet : ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ S : Finset (Fin m → Graphon Ω μ), ∀ V : Fin m → Graphon Ω μ,
        ∃ C ∈ S, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
          ∀ i, Graphon.cutNormDiff (Graphon.pullback (V i) e he) (C i) ≤ ε)
    (W : ℕ → ℕ → Graphon Ω μ) :
    ∃ (L : ℕ → Graphon Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ),
        ∀ i ε, 0 < ε → ∃ N, ∀ n ≥ N,
          Graphon.cutNormDiff (Graphon.pullback (W (φ n) i) (e n) (he n)) (L i) < ε := by
  classical
  choose S hS using fun k : ℕ => hnet (k + 1) (((1 : ℝ) / 2) ^ k) (by positivity)
  let K (k : ℕ) := {V // V ∈ S k}
  let C (k : ℕ) (V : K k) (i : ℕ) : Graphon Ω μ :=
    if h : i < k + 1 then V.1 ⟨i, h⟩ else Graphon.zero
  have happrox (k n : ℕ) : ∃ c : K k, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
      ∀ i, i ≤ k → Graphon.cutNormDiff
        (Graphon.pullback (W n i) e he) (C k c i) ≤ ((1 : ℝ) / 2) ^ k := by
    obtain ⟨V, hV, e, he, hbound⟩ := hS k (fun i => W n i.1)
    refine ⟨⟨V, hV⟩, e, he, fun i hi => ?_⟩
    simpa only [C, dite_eq_left (show i < k + 1 by omega)] using hbound ⟨i, by omega⟩
  exact compact_of_finite_covers W C (fun k i => i ≤ k) (fun i => ⟨i, fun _ h => h⟩) happrox
theorem compact_of_finite_nets [StandardBorelSpace Ω] [Fintype ι]
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (ι → Graphon Ω μ),
      ∀ V : ι → Graphon Ω μ, ∃ C ∈ S,
        ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
          ∀ i, Graphon.cutNormDiff (Graphon.pullback (V i) e he) (C i) ≤ ε)
    (W : ℕ → ι → Graphon Ω μ) :
    ∃ (L : ι → Graphon Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ),
        ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N, ∀ i,
          Graphon.cutNormDiff (Graphon.pullback (W (φ n) i) (e n) (he n)) (L i) < ε := by
  classical
  choose S hS using fun k : ℕ => hnet (((1 : ℝ) / 2) ^ k) (by positivity)
  let K (k : ℕ) := {V // V ∈ S k}
  have happrox (k n : ℕ) : ∃ c : K k, ∃ (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ),
      ∀ i, True → Graphon.cutNormDiff
        (Graphon.pullback (W n i) e he) (c.1 i) ≤ ((1 : ℝ) / 2) ^ k := by
    obtain ⟨V, hV, e, he, hbound⟩ := hS k (W n)
    exact ⟨⟨V, hV⟩, e, he, fun i _ => hbound i⟩
  obtain ⟨L, φ, hφ, e, he, hL⟩ := compact_of_finite_covers (K := K) W (fun k (V : K k) => V.1)
    (fun _ _ => True) (fun _ => ⟨0, fun _ _ => trivial⟩) happrox
  refine ⟨L, φ, hφ, e, he, fun ε hε => ?_⟩
  choose N hN using fun i => hL i ε hε
  refine ⟨Finset.univ.sup N, fun n hn i => ?_⟩
  exact hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)
theorem compact [StandardBorelSpace Ω] [NullSingletonClass μ] [Fintype ι]
    (W : ℕ → ι → Graphon Ω μ) :
    ∃ (L : ι → Graphon Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ),
        ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N, ∀ i,
          Graphon.cutNormDiff (Graphon.pullback (W (φ n) i) (e n) (he n)) (L i) < ε :=
  compact_of_finite_nets (fun ε hε => exists_finite_net ε hε) W
theorem compact_countable [StandardBorelSpace Ω] [NullSingletonClass μ]
    (W : ℕ → ℕ → Graphon Ω μ) :
    ∃ (L : ℕ → Graphon Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ),
        ∀ i ε, 0 < ε → ∃ N, ∀ n ≥ N,
          Graphon.cutNormDiff (Graphon.pullback (W (φ n) i) (e n) (he n)) (L i) < ε :=
  compact_countable_of_finite_nets (fun _ ε hε => exists_finite_net ε hε) W
end Erdos1017.GraphonFamily
end
end
-- DecoratedCompactness
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.DecoratedKernel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  [MetricSpace Ω] [MetricSpace C] [CompactSpace Ω] [CompactSpace C]
  [BorelSpace Ω] [BorelSpace C] [Nonempty C]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem compact_moments (W : ℕ → DecoratedKernel Ω C μ) :
    ∃ (V : DecoratedKernel Ω C μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ),
        Tendsto (fun n => ((W (φ n)).pullback (e n) (he n)).jointLaw)
          atTop (𝓝 V.jointLaw) ∧
        ∀ (f : C(C, ℝ)) (hbound : ∀ c, f c ∈ Set.Icc 0 1) ε, 0 < ε →
          ∃ N, ∀ n ≥ N,
            Graphon.cutNormDiff
              (Graphon.pullback ((W (φ n)).momentGraphon f
                f.continuous.stronglyMeasurable hbound) (e n) (he n))
              (V.momentGraphon f f.continuous.stronglyMeasurable hbound) < ε := by
  obtain ⟨tests, hdense⟩ := exists_dense_tests C
  let moments : ℕ → ℕ → Graphon Ω μ := fun n j =>
    (W n).momentGraphon (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2
  obtain ⟨L, φ, hφ, e, he, hcut⟩ := Erdos1017.GraphonFamily.compact_countable moments
  let A : ℕ → DecoratedKernel Ω C μ := fun n => (W (φ n)).pullback (e n) (he n)
  obtain ⟨V, ψ, hψ, hweak⟩ := exists_jointLaw_limit A
  have htests : ∀ j ε, 0 < ε → ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff
        ((A (ψ n)).momentGraphon (tests j).1
          (tests j).1.continuous.stronglyMeasurable (tests j).2)
        (V.momentGraphon (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2) < ε := by
    intro j
    apply momentGraphon_converges_of_jointLaw_tendsto (fun n => A (ψ n)) V
      (tests j).1 (tests j).2 (L j) hweak
    intro ε hε
    obtain ⟨N, hN⟩ := hcut j ε hε
    refine ⟨N, fun n hn => ?_⟩
    change Graphon.cutNormDiff
      (((W (φ (ψ n))).pullback (e (ψ n)) (he (ψ n))).momentGraphon
        (tests j).1 (tests j).1.continuous.stronglyMeasurable (tests j).2) (L j) < ε
    rw [momentGraphon_pullback]
    exact hN (ψ n) (hn.trans (hψ.id_le n))
  refine ⟨V, φ ∘ ψ, hφ.comp hψ, e ∘ ψ, (fun n => he (ψ n)), hweak, ?_⟩
  intro f hbound ε hε
  have h := momentGraphon_converges_of_dense_tests tests hdense
    (fun n => A (ψ n)) V htests ⟨f, hbound⟩ ε hε
  simpa only [A, Function.comp_apply, momentGraphon_pullback] using h
end Erdos1017.DecoratedKernel
end
end
-- DecoratedCounting
section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Erdos1017.DecoratedCounting
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def eval01 (U : Graphon Ω μ) (p : Ω × Ω) : ℝ :=
  max 0 (min 1 (U.toAEEqFun p))
theorem measurable_eval01 (U : Graphon Ω μ) : Measurable (eval01 U) :=
  measurable_const.max (measurable_const.min U.toAEEqFun.measurable)
theorem eval01_mem_Icc (U : Graphon Ω μ) (p : Ω × Ω) : eval01 U p ∈ Set.Icc 0 1 := by
  unfold eval01
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem eval01_ae_eq (U : Graphon Ω μ) :
    ∀ᵐ p ∂μ.prod μ, eval01 U p = U.toAEEqFun p := by
  filter_upwards [U.ae_mem_Icc] with p hp
  simp [eval01, min_eq_right hp.2, max_eq_right hp.1]
def coloredDensity (n : ℕ) (U : CliquePair n → Graphon Ω μ) : ℝ :=
  ∫ x : Fin n → Ω,
    ∏ e, eval01 (U e) (x e.val.1, x e.val.2)
      ∂Measure.pi (fun _ : Fin n => μ)
variable [IsProbabilityMeasure μ]
theorem eval01_vertex_ae_eq (n : ℕ) (U : Graphon Ω μ) (e : CliquePair n) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      eval01 U (x e.val.1, x e.val.2) = U.toAEEqFun (x e.val.1, x e.val.2) := by
  filter_upwards [Graphon.graphonEval_mem_Icc_ae U (ne_of_lt e.property)] with x hx
  simp [eval01, min_eq_right hx.2, max_eq_right hx.1]
theorem coloredDensity_eq_integral (n : ℕ) (U : CliquePair n → Graphon Ω μ) :
    coloredDensity n U =
      ∫ x : Fin n → Ω, ∏ e, (U e).toAEEqFun (x e.val.1, x e.val.2)
        ∂Measure.pi (fun _ : Fin n => μ) := by
  unfold coloredDensity
  apply integral_congr_ae
  have h : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ e : CliquePair n,
      eval01 (U e) (x e.val.1, x e.val.2) =
        (U e).toAEEqFun (x e.val.1, x e.val.2) :=
    (ae_all_iff).mpr (fun e => eval01_vertex_ae_eq n (U e) e)
  filter_upwards [h] with x hx
  exact Finset.prod_congr rfl (fun e _ => hx e)
omit [IsProbabilityMeasure μ] in
theorem coloredIntegrand_measurable (n : ℕ) (U : CliquePair n → Graphon Ω μ) :
    Measurable (fun x : Fin n → Ω =>
      ∏ e, eval01 (U e) (x e.val.1, x e.val.2)) := by
  apply Finset.measurable_prod
  intro e _
  exact (measurable_eval01 (U e)).comp
    ((measurable_pi_apply e.val.1).prodMk (measurable_pi_apply e.val.2))
omit [IsProbabilityMeasure μ] in
theorem coloredIntegrand_mem_Icc (n : ℕ) (U : CliquePair n → Graphon Ω μ)
    (x : Fin n → Ω) :
    (∏ e, eval01 (U e) (x e.val.1, x e.val.2)) ∈ Set.Icc 0 1 := by
  refine ⟨Finset.prod_nonneg (fun e _ => (eval01_mem_Icc (U e) _).1), ?_⟩
  apply Finset.prod_le_one₀
  · intro e _
    exact (eval01_mem_Icc (U e) _).1
  · intro e _
    exact (eval01_mem_Icc (U e) _).2
theorem coloredIntegrand_integrable (n : ℕ) (U : CliquePair n → Graphon Ω μ) :
    Integrable (fun x : Fin n → Ω =>
      ∏ e, eval01 (U e) (x e.val.1, x e.val.2))
      (Measure.pi (fun _ : Fin n => μ)) :=
  Integrable.of_mem_Icc 0 1 (coloredIntegrand_measurable n U).aemeasurable
    (Filter.Eventually.of_forall (coloredIntegrand_mem_Icc n U))
def touches {n : ℕ} (e : CliquePair n) (v : Fin n) : Prop :=
  e.val.1 = v ∨ e.val.2 = v
theorem touches_both_eq {n : ℕ} (e j : CliquePair n)
    (hja : touches j e.val.1) (hjb : touches j e.val.2) : j = e := by
  apply Subtype.ext
  rcases hja with hja | hja <;> rcases hjb with hjb | hjb
  · exfalso
    have : e.val.1 = e.val.2 := hja.symm.trans hjb
    exact (ne_of_lt e.property) this
  · exact Prod.ext hja hjb
  · exfalso
    have hj : j.val.1 < j.val.2 := j.property
    have he : e.val.1 < e.val.2 := e.property
    omega
  · exfalso
    have : e.val.1 = e.val.2 := hja.symm.trans hjb
    exact (ne_of_lt e.property) this
private def indexedProduct {n m : ℕ} (E : Fin m → CliquePair n)
    (U : Fin m → Graphon Ω μ) (s : Finset (Fin m)) (x : Fin n → Ω) : ℝ :=
  ∏ j ∈ s, eval01 (U j) (x (E j).val.1, x (E j).val.2)
omit [IsProbabilityMeasure μ] in
private theorem indexedProduct_measurable {n m : ℕ} (E : Fin m → CliquePair n)
    (U : Fin m → Graphon Ω μ) (s : Finset (Fin m)) :
    Measurable (indexedProduct E U s) := by
  apply Finset.measurable_prod
  intro j _
  exact (measurable_eval01 (U j)).comp
    ((measurable_pi_apply (E j).val.1).prodMk
      (measurable_pi_apply (E j).val.2))
omit [IsProbabilityMeasure μ] in
private theorem indexedProduct_mem_Icc {n m : ℕ} (E : Fin m → CliquePair n)
    (U : Fin m → Graphon Ω μ) (s : Finset (Fin m)) (x : Fin n → Ω) :
    indexedProduct E U s x ∈ Set.Icc 0 1 := by
  refine ⟨Finset.prod_nonneg (fun j _ => (eval01_mem_Icc (U j) _).1), ?_⟩
  apply Finset.prod_le_one₀
  · intro j _
    exact (eval01_mem_Icc (U j) _).1
  · intro j _
    exact (eval01_mem_Icc (U j) _).2
private theorem indexedProduct_integrable {n m : ℕ} (E : Fin m → CliquePair n)
    (U : Fin m → Graphon Ω μ) (s : Finset (Fin m)) :
    Integrable (indexedProduct E U s) (Measure.pi (fun _ : Fin n => μ)) :=
  Integrable.of_mem_Icc 0 1 (indexedProduct_measurable E U s).aemeasurable
    (Filter.Eventually.of_forall (indexedProduct_mem_Icc E U s))
omit [IsProbabilityMeasure μ] in
private theorem indexedProduct_update {n m : ℕ} (E : Fin m → CliquePair n)
    (U : Fin m → Graphon Ω μ) (s : Finset (Fin m)) (v : Fin n)
    (hs : ∀ j ∈ s, ¬touches (E j) v) (x : Fin n → Ω) (y : Ω) :
    indexedProduct E U s (Function.update x v y) = indexedProduct E U s x := by
  unfold indexedProduct
  apply Finset.prod_congr rfl
  intro j hj
  have h1 : (E j).val.1 ≠ v := by
    intro h
    exact hs j hj (Or.inl h)
  have h2 : (E j).val.2 ≠ v := by
    intro h
    exact hs j hj (Or.inr h)
  simp [Function.update_of_ne h1, Function.update_of_ne h2]
private def hybridKernel {m : ℕ} (U V : Fin m → Graphon Ω μ)
    (i j : Fin m) : Graphon Ω μ :=
  if j < i then U j else V j
private def hybridWeight {n m : ℕ} (E : Fin m → CliquePair n)
    (U V : Fin m → Graphon Ω μ) (i : Fin m)
    (s : Finset (Fin m)) (x : Fin n → Ω) : ℝ :=
  indexedProduct E (hybridKernel U V i) s x
omit [IsProbabilityMeasure μ] in
open scoped Classical in
private theorem hybridWeight_split {n m : ℕ} (E : Fin m → CliquePair n)
    (U V : Fin m → Graphon Ω μ) (i : Fin m)
    (s : Finset (Fin m)) (x : Fin n → Ω) :
    hybridWeight E U V i s x =
      (∏ j ∈ s with j < i, eval01 (U j) (x (E j).val.1, x (E j).val.2)) *
      (∏ j ∈ s with i ≤ j, eval01 (V j) (x (E j).val.1, x (E j).val.2)) := by
  classical
  unfold hybridWeight indexedProduct hybridKernel
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun j : Fin m => j < i)]
  simp only [not_lt]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro j hj
  · simp [(Finset.mem_filter.mp hj).2]
  · have hji : ¬j < i := not_lt.mpr (Finset.mem_filter.mp hj).2
    simp [hji]
omit [IsProbabilityMeasure μ] in
private theorem hybridWeight_erase_eq {n m : ℕ} (E : Fin m → CliquePair n)
    (U V : Fin m → Graphon Ω μ) (i : Fin m) (x : Fin n → Ω) :
    hybridWeight E U V i (Finset.univ.erase i) x =
      (∏ j ∈ Finset.univ with j < i,
        eval01 (U j) (x (E j).val.1, x (E j).val.2)) *
      (∏ j ∈ Finset.univ with i < j,
        eval01 (V j) (x (E j).val.1, x (E j).val.2)) := by
  classical
  rw [hybridWeight_split]
  congr 1
  · apply Finset.prod_congr
    · ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨ne_of_lt h, trivial⟩, h⟩
    · intro j _
      rfl
  · apply Finset.prod_congr
    · ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hneq, -⟩, hle⟩
        exact lt_of_le_of_ne hle hneq.symm
      · intro h
        exact ⟨⟨(ne_of_gt h), trivial⟩, h.le⟩
    · intro j _
      rfl
private theorem abs_integral_hybrid_edge_le {n m : ℕ} (E : Fin m ≃ CliquePair n)
    (U V : Fin m → Graphon Ω μ) (i : Fin m) :
    |∫ z : Fin n → Ω,
      hybridWeight E U V i (Finset.univ.erase i) z *
        (eval01 (U i) (z (E i).val.1, z (E i).val.2) -
          eval01 (V i) (z (E i).val.1, z (E i).val.2))
        ∂Measure.pi (fun _ : Fin n => μ)| ≤ Graphon.cutNormDiff (U i) (V i) := by
  classical
  let a := (E i).val.1
  let b := (E i).val.2
  have hab : a ≠ b := ne_of_lt (E i).property
  let s : Finset (Fin m) := Finset.univ.erase i
  let K : Fin m → Graphon Ω μ := hybridKernel U V i
  let sA := s.filter (fun j => touches (E j) a)
  let sNotA := s.filter (fun j => ¬touches (E j) a)
  let sB := sNotA.filter (fun j => touches (E j) b)
  let sR := sNotA.filter (fun j => ¬touches (E j) b)
  let f : (Fin n → Ω) → ℝ := indexedProduct E K sA
  let g : (Fin n → Ω) → ℝ := indexedProduct E K sB
  let r : (Fin n → Ω) → ℝ := indexedProduct E K sR
  have hsAavoidB : ∀ j ∈ sA, ¬touches (E j) b := by
    intro j hj hjb
    have hja : touches (E j) a := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    exact hji (E.injective (touches_both_eq (E i) (E j) hja hjb))
  have hsBavoidA : ∀ j ∈ sB, ¬touches (E j) a := by
    intro j hj
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  have hsRavoidA : ∀ j ∈ sR, ¬touches (E j) a := by
    intro j hj
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  have hsRavoidB : ∀ j ∈ sR, ¬touches (E j) b := by
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hfactor (z : Fin n → Ω) :
      hybridWeight E U V i s z = r z * f z * g z := by
    have hsplit1 := Finset.prod_filter_mul_prod_filter_not s
      (fun j => touches (E j) a)
      (fun j => eval01 (K j) (z (E j).val.1, z (E j).val.2))
    have hsplit2 := Finset.prod_filter_mul_prod_filter_not sNotA
      (fun j => touches (E j) b)
      (fun j => eval01 (K j) (z (E j).val.1, z (E j).val.2))
    change f z * (indexedProduct E K sNotA z) = hybridWeight E U V i s z at hsplit1
    change g z * r z = indexedProduct E K sNotA z at hsplit2
    rw [← hsplit1, ← hsplit2]
    ring
  have hpair := measurePreserving_pairProjection (μ := μ) a b hab
  have hclipU : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ),
      eval01 (U i) (z a, z b) = (U i).toAEEqFun (z a, z b) :=
    hpair.quasiMeasurePreserving.ae (eval01_ae_eq (U i))
  have hclipV : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ),
      eval01 (V i) (z a, z b) = (V i).toAEEqFun (z a, z b) :=
    hpair.quasiMeasurePreserving.ae (eval01_ae_eq (V i))
  have hint :
      (∫ z : Fin n → Ω,
        hybridWeight E U V i s z *
          (eval01 (U i) (z a, z b) - eval01 (V i) (z a, z b))
          ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ z : Fin n → Ω, r z * f z * g z *
        ((U i).toAEEqFun (z a, z b) - (V i).toAEEqFun (z a, z b))
          ∂Measure.pi (fun _ : Fin n => μ) := by
    apply integral_congr_ae
    filter_upwards [hclipU, hclipV] with z hzU hzV
    rw [hfactor, hzU, hzV]
  change |∫ z : Fin n → Ω,
      hybridWeight E U V i s z *
        (eval01 (U i) (z a, z b) - eval01 (V i) (z a, z b))
        ∂Measure.pi (fun _ : Fin n => μ)| ≤ _
  rw [hint]
  exact abs_integral_changed_edge_le a b hab (U i) (V i) r f g
    (indexedProduct_measurable E K sR) (indexedProduct_measurable E K sA)
    (indexedProduct_measurable E K sB)
    (indexedProduct_mem_Icc E K sR) (indexedProduct_mem_Icc E K sA)
    (indexedProduct_mem_Icc E K sB)
    (fun z x => indexedProduct_update E K sR a hsRavoidA z x)
    (fun z y => indexedProduct_update E K sR b hsRavoidB z y)
    (fun z y => indexedProduct_update E K sA b hsAavoidB z y)
    (fun z x => indexedProduct_update E K sB a hsBavoidA z x)
omit [IsProbabilityMeasure μ] in
private theorem coloredDensity_eq_indexed {n m : ℕ} (E : Fin m ≃ CliquePair n)
    (U : CliquePair n → Graphon Ω μ) :
    coloredDensity n U =
      ∫ z : Fin n → Ω,
        ∏ i : Fin m, eval01 (U (E i)) (z (E i).val.1, z (E i).val.2)
          ∂Measure.pi (fun _ : Fin n => μ) := by
  unfold coloredDensity
  congr 1
  funext z
  exact (Fintype.prod_equiv E
    (fun i : Fin m => eval01 (U (E i)) (z (E i).val.1, z (E i).val.2))
    (fun e : CliquePair n => eval01 (U e) (z e.val.1, z e.val.2))
    (fun i => rfl)).symm
private theorem integrable_hybrid_edge {n m : ℕ} (E : Fin m ≃ CliquePair n)
    (U V : Fin m → Graphon Ω μ) (i : Fin m) :
    Integrable (fun z : Fin n → Ω =>
      hybridWeight E U V i (Finset.univ.erase i) z *
        (eval01 (U i) (z (E i).val.1, z (E i).val.2) -
          eval01 (V i) (z (E i).val.1, z (E i).val.2)))
      (Measure.pi (fun _ : Fin n => μ)) := by
  let s := Finset.univ.erase i
  let K := hybridKernel U V i
  have hm : Measurable (fun z : Fin n → Ω =>
      hybridWeight E U V i s z *
        (eval01 (U i) (z (E i).val.1, z (E i).val.2) -
          eval01 (V i) (z (E i).val.1, z (E i).val.2))) := by
    exact (indexedProduct_measurable E K s).mul
      (((measurable_eval01 (U i)).comp
        ((measurable_pi_apply (E i).val.1).prodMk
          (measurable_pi_apply (E i).val.2))).sub
        ((measurable_eval01 (V i)).comp
          ((measurable_pi_apply (E i).val.1).prodMk
            (measurable_pi_apply (E i).val.2))))
  apply Integrable.of_mem_Icc (-1) 1 hm.aemeasurable
  apply Filter.Eventually.of_forall
  intro z
  have hw := indexedProduct_mem_Icc E K s z
  have hU := eval01_mem_Icc (U i) (z (E i).val.1, z (E i).val.2)
  have hV := eval01_mem_Icc (V i) (z (E i).val.1, z (E i).val.2)
  change hybridWeight E U V i s z ∈ Set.Icc 0 1 at hw
  have hlow : -1 ≤ eval01 (U i) (z (E i).val.1, z (E i).val.2) -
      eval01 (V i) (z (E i).val.1, z (E i).val.2) := by
    linarith [hU.1, hV.2]
  have hupp : eval01 (U i) (z (E i).val.1, z (E i).val.2) -
      eval01 (V i) (z (E i).val.1, z (E i).val.2) ≤ 1 := by
    linarith [hU.2, hV.1]
  rcases hw with ⟨hwlo, hwup⟩
  have hmul₁ := mul_le_mul_of_nonneg_left hlow hwlo
  have hmul₂ := mul_le_mul_of_nonneg_left hupp hwlo
  constructor <;> nlinarith
theorem abs_coloredDensity_sub_le (n : ℕ)
    (U V : CliquePair n → Graphon Ω μ) :
    |coloredDensity n U - coloredDensity n V| ≤
      ∑ e : CliquePair n, Graphon.cutNormDiff (U e) (V e) := by
  classical
  let m := Fintype.card (CliquePair n)
  let E : Fin m ≃ CliquePair n := (Fintype.equivFin (CliquePair n)).symm
  let A : Fin m → Graphon Ω μ := U ∘ E
  let B : Fin m → Graphon Ω μ := V ∘ E
  let a : Fin m → (Fin n → Ω) → ℝ :=
    fun j z => eval01 (A j) (z (E j).val.1, z (E j).val.2)
  let b : Fin m → (Fin n → Ω) → ℝ :=
    fun j z => eval01 (B j) (z (E j).val.1, z (E j).val.2)
  have hpoint (z : Fin n → Ω) :
      (∏ j : Fin m, a j z) - (∏ j : Fin m, b j z) =
        ∑ i : Fin m, hybridWeight E A B i (Finset.univ.erase i) z *
          (a i z - b i z) := by
    have h := Finset.prod_add_ordered (Finset.univ : Finset (Fin m))
      (fun j => b j z) (fun j => a j z - b j z)
    simp_rw [show ∀ j : Fin m, b j z + (a j z - b j z) = a j z from
      fun j => by ring] at h
    have h' : (∏ j : Fin m, a j z) - (∏ j : Fin m, b j z) =
        ∑ i : Fin m, (a i z - b i z) *
          (∏ j ∈ Finset.univ with j < i, a j z) *
          (∏ j ∈ Finset.univ with i < j, b j z) :=
      sub_eq_iff_eq_add.mpr (by simpa [add_comm] using h)
    calc
      _ = ∑ i : Fin m, (a i z - b i z) *
          (∏ j ∈ Finset.univ with j < i, a j z) *
          (∏ j ∈ Finset.univ with i < j, b j z) := h'
      _ = ∑ i : Fin m, hybridWeight E A B i (Finset.univ.erase i) z *
          (a i z - b i z) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hybridWeight_erase_eq]
        ring
  have hA : Integrable (fun z : Fin n → Ω => ∏ j : Fin m, a j z)
      (Measure.pi (fun _ : Fin n => μ)) := indexedProduct_integrable E A Finset.univ
  have hB : Integrable (fun z : Fin n → Ω => ∏ j : Fin m, b j z)
      (Measure.pi (fun _ : Fin n => μ)) := indexedProduct_integrable E B Finset.univ
  calc
    |coloredDensity n U - coloredDensity n V|
        = |∫ z : Fin n → Ω, (∏ j : Fin m, a j z) - (∏ j : Fin m, b j z)
            ∂Measure.pi (fun _ : Fin n => μ)| := by
          rw [coloredDensity_eq_indexed E U, coloredDensity_eq_indexed E V]
          exact congrArg abs (integral_sub hA hB).symm
    _ = |∫ z : Fin n → Ω,
          ∑ i : Fin m, hybridWeight E A B i (Finset.univ.erase i) z *
            (a i z - b i z) ∂Measure.pi (fun _ : Fin n => μ)| := by
          congr 1
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hpoint
    _ = |∑ i : Fin m, ∫ z : Fin n → Ω,
          hybridWeight E A B i (Finset.univ.erase i) z * (a i z - b i z)
            ∂Measure.pi (fun _ : Fin n => μ)| := by
          rw [integral_finsetSum]
          intro i _
          exact integrable_hybrid_edge E A B i
    _ ≤ ∑ i : Fin m, |∫ z : Fin n → Ω,
          hybridWeight E A B i (Finset.univ.erase i) z * (a i z - b i z)
            ∂Measure.pi (fun _ : Fin n => μ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, Graphon.cutNormDiff (A i) (B i) := by
          apply Finset.sum_le_sum
          intro i _
          exact abs_integral_hybrid_edge_le E A B i
    _ = ∑ e : CliquePair n, Graphon.cutNormDiff (U e) (V e) := by
          exact Fintype.sum_equiv E
            (fun i : Fin m => Graphon.cutNormDiff (A i) (B i))
            (fun e : CliquePair n => Graphon.cutNormDiff (U e) (V e)) (fun i => rfl)
end Erdos1017.DecoratedCounting
end
end
-- DecoratedCountingConvergence
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem coloredDensity_momentGraphon_eq_tensorTestIntegral
    (W : Model Ω μ) (n : ℕ) (f : CliquePair n → C(CappedColor, ℝ))
    (hf : ∀ e c, f e c ∈ Set.Icc 0 1) :
    DecoratedCounting.coloredDensity n (fun e => W.momentGraphon (f e)
      (f e).continuous.stronglyMeasurable (hf e)) =
      tensorTestIntegral W n (fun e => f e) := by
  rw [DecoratedCounting.coloredDensity_eq_integral,
    tensorTestIntegral_eq_momentIntegral]
  apply integral_congr_ae
  have h : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ), ∀ e : CliquePair n,
      (W.momentGraphon (f e) (f e).continuous.stronglyMeasurable (hf e)).toAEEqFun
        (z e.val.1, z e.val.2) = W.moment (f e) (z e.val.1, z e.val.2) := by
    apply (ae_all_iff).mpr
    intro e
    have hpair := DecoratedCounting.measurePreserving_pairProjection (μ := μ)
      e.val.1 e.val.2 (ne_of_lt e.property)
    have h0 : ∀ᵐ p ∂μ.prod μ,
        (W.momentGraphon (f e) (f e).continuous.stronglyMeasurable (hf e)).toAEEqFun p =
          W.moment (f e) p := AEEqFun.coeFn_mk _ _
    exact hpair.quasiMeasurePreserving.ae h0
  filter_upwards [h] with z hz
  exact Finset.prod_congr rfl (fun e _ => hz e)
theorem tensorTestIntegral_tendsto_of_momentGraphonCut
    (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (hcut : ∀ (f : C(CappedColor, ℝ))
      (hf : ∀ c, f c ∈ Set.Icc 0 1) ε, 0 < ε → ∃ N, ∀ k ≥ N,
        Graphon.cutNormDiff
          ((W k).momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε)
    (n : ℕ) (f : CliquePair n → C(CappedColor, ℝ))
    (hf : ∀ e c, f e c ∈ Set.Icc 0 1) :
    Filter.Tendsto (fun k => tensorTestIntegral (W k) n (fun e => f e))
      Filter.atTop (nhds (tensorTestIntegral V n (fun e => f e))) := by
  let U (k : ℕ) (e : CliquePair n) : Graphon Ω μ :=
    (W k).momentGraphon (f e) (f e).continuous.stronglyMeasurable (hf e)
  let A (e : CliquePair n) : Graphon Ω μ :=
    V.momentGraphon (f e) (f e).continuous.stronglyMeasurable (hf e)
  have hterm (e : CliquePair n) : Filter.Tendsto
      (fun k => Graphon.cutNormDiff (U k e) (A e)) Filter.atTop (nhds (0 : ℝ)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hcut (f e) (hf e) ε hε
    refine ⟨N, fun k hk => ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (Graphon.cutNormDiff_nonneg (U k e) (A e))]
      using hN k hk
  have hsum : Filter.Tendsto
      (fun k => ∑ e : CliquePair n, Graphon.cutNormDiff (U k e) (A e))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (CliquePair n))
      (fun e _ => hterm e)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum ε hε
  refine ⟨N, fun k hk => ?_⟩
  have hnonneg : 0 ≤ ∑ e : CliquePair n, Graphon.cutNormDiff (U k e) (A e) := by
    exact Finset.sum_nonneg (fun e _ => Graphon.cutNormDiff_nonneg (U k e) (A e))
  rw [Real.dist_eq,
    ← coloredDensity_momentGraphon_eq_tensorTestIntegral (W k) n f hf,
    ← coloredDensity_momentGraphon_eq_tensorTestIntegral V n f hf]
  calc
    |DecoratedCounting.coloredDensity n (U k) - DecoratedCounting.coloredDensity n A| ≤
        ∑ e : CliquePair n, Graphon.cutNormDiff (U k e) (A e) :=
      DecoratedCounting.abs_coloredDensity_sub_le n (U k) A
    _ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hN k hk
theorem continuousTestIntegral_tendsto_of_momentGraphonCut
    (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (hcut : ∀ (f : C(CappedColor, ℝ))
      (hf : ∀ c, f c ∈ Set.Icc 0 1) ε, 0 < ε → ∃ N, ∀ k ≥ N,
        Graphon.cutNormDiff
          ((W k).momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε)
    (n : ℕ) (F : C(CliquePair n → CappedColor, ℝ)) :
    Filter.Tendsto (fun k => continuousTestIntegral (W k) n F)
      Filter.atTop (nhds (continuousTestIntegral V n F)) := by
  apply continuousTestIntegral_tendsto_of_normalizedTensor W V n
  intro f hf
  exact tensorTestIntegral_tendsto_of_momentGraphonCut W V hcut n f hf
end Erdos1017.CappedModel
end
end
-- DecoratedCappedCompactness
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.DecoratedKernel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  [MetricSpace Ω] [MetricSpace C] [CompactSpace Ω] [CompactSpace C]
  [BorelSpace Ω] [BorelSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 800000 in
private theorem joint_eval (X : DecoratedKernel Ω C μ) (f : C(C, ℝ)) :
    (∫ z, f z.2 ∂(X.jointLaw : Measure ((Ω × Ω) × C))) =
      ∫ p, X.moment f p ∂μ.prod μ := by
  apply X.integral_jointLaw (F := fun z => f z.2)
  exact Integrable.of_bound (f.continuous.comp continuous_snd).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun z => f.norm_coe_le_norm z.2)
set_option maxHeartbeats 2000000 in
theorem integral_moment_tendsto_of_jointLaw
    (W : ℕ → DecoratedKernel Ω C μ) (V : DecoratedKernel Ω C μ)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw))
    (f : C(C, ℝ)) :
    Tendsto (fun n => ∫ p, (W n).moment f p ∂μ.prod μ) atTop
      (𝓝 (∫ p, V.moment f p ∂μ.prod μ)) := by
  let F : C((Ω × Ω) × C, ℝ) :=
    ⟨fun z => f z.2, f.continuous.comp continuous_snd⟩
  have h := (ProbabilityMeasure.continuous_integral_continuousMap F).tendsto
    V.jointLaw |>.comp hweak
  rw [← joint_eval V f]
  exact h.congr' (Eventually.of_forall fun n => joint_eval (W n) f)
end Erdos1017.DecoratedKernel
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem testIntegral_tendsto_of_continuousTestIntegral
    (W : ℕ → Model Ω μ) (V : Model Ω μ) (n : ℕ)
    (hconv : Tendsto (fun k => continuousTestIntegral (W k) n
      ⟨violation, continuous_violation n⟩) atTop
      (𝓝 (continuousTestIntegral V n ⟨violation, continuous_violation n⟩))) :
    Tendsto (fun k => testIntegral (W k) n) atTop (𝓝 (testIntegral V n)) := by
  simp_rw [testIntegral_eq_ofReal_continuousTestIntegral]
  exact ENNReal.continuous_ofReal.tendsto _ |>.comp hconv
theorem feasible_of_continuousTestIntegral_tendsto
    (W : ℕ → Model Ω μ) (V : Model Ω μ) (r : ℕ)
    (hW : ∀ k, Feasible r (W k))
    (hconv : ∀ n, 2 ≤ n → n ≤ r →
      Tendsto (fun k => continuousTestIntegral (W k) n
        ⟨violation, continuous_violation n⟩) atTop
        (𝓝 (continuousTestIntegral V n ⟨violation, continuous_violation n⟩))) :
    Feasible r V := by
  apply (feasible_iff_testIntegral V r).mpr
  intro n hn hnr
  have hzero (k : ℕ) :
      continuousTestIntegral (W k) n ⟨violation, continuous_violation n⟩ = 0 := by
    have ht := (feasible_iff_testIntegral (W k) r).mp (hW k) n hn hnr
    rw [testIntegral_eq_ofReal_continuousTestIntegral] at ht
    apply le_antisymm (ENNReal.ofReal_eq_zero.mp ht)
    exact integral_nonneg (fun _ => integral_nonneg violation_nonneg)
  have hv : continuousTestIntegral V n ⟨violation, continuous_violation n⟩ = 0 := by
    apply tendsto_nhds_unique (hconv n hn hnr)
    simpa only [hzero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  rw [testIntegral_eq_ofReal_continuousTestIntegral, hv, ENNReal.ofReal_zero]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem density_tendsto_of_jointLaw (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw)) :
    Tendsto (fun n => density (W n)) atTop (𝓝 (density V)) := by
  exact (DecoratedKernel.integral_moment_tendsto_of_jointLaw W V hweak
    ⟨CappedColor.adjacency, CappedColor.continuous_adjacency⟩).div_const 2
theorem objective_tendsto_of_jointLaw (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw)) :
    Tendsto (fun n => objective (W n)) atTop (𝓝 (objective V)) := by
  exact (DecoratedKernel.integral_moment_tendsto_of_jointLaw W V hweak
    ⟨CappedColor.charge, CappedColor.continuous_charge⟩).div_const 2
variable [NullSingletonClass μ]
theorem exists_sampledTest_limit (W : ℕ → Model Ω μ) :
    ∃ (V : Model Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ (n : ℕ) (F : C(CliquePair n → CappedColor, ℝ)),
        Tendsto (fun k => continuousTestIntegral (W (φ k)) n F) atTop
          (𝓝 (continuousTestIntegral V n F))) ∧
      Tendsto (fun k => density (W (φ k))) atTop (𝓝 (density V)) ∧
      Tendsto (fun k => objective (W (φ k))) atTop (𝓝 (objective V)) := by
  have : Nonempty CappedColor := ⟨CappedColor.absent⟩
  obtain ⟨V, φ, hφ, e, he, hweak, hcut⟩ := DecoratedKernel.compact_moments W
  let A : ℕ → Model Ω μ := fun k => (W (φ k)).pullback (e k) (he k)
  have hcut' : ∀ (f : C(CappedColor, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) ε,
      0 < ε → ∃ N, ∀ k ≥ N,
        Graphon.cutNormDiff ((A k).momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε := by
    intro f hf ε hε
    simpa only [A, DecoratedKernel.momentGraphon_pullback] using hcut f hf ε hε
  refine ⟨V, φ, hφ, ?_, ?_, ?_⟩
  · intro n F
    have h := continuousTestIntegral_tendsto_of_momentGraphonCut A V hcut' n F
    simpa only [A, continuousTestIntegral_pullback] using h
  · simpa only [A, density_pullback] using density_tendsto_of_jointLaw A V hweak
  · simpa only [A, objective_pullback] using objective_tendsto_of_jointLaw A V hweak
theorem exists_feasible_sampledTest_limit (W : ℕ → Model Ω μ) (r : ℕ)
    (hW : ∀ k, Feasible r (W k)) :
    ∃ (V : Model Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧ Feasible r V ∧
      (∀ (n : ℕ) (F : C(CliquePair n → CappedColor, ℝ)),
        Tendsto (fun k => continuousTestIntegral (W (φ k)) n F) atTop
          (𝓝 (continuousTestIntegral V n F))) ∧
      Tendsto (fun k => density (W (φ k))) atTop (𝓝 (density V)) ∧
      Tendsto (fun k => objective (W (φ k))) atTop (𝓝 (objective V)) := by
  obtain ⟨V, φ, hφ, hconv, hdensity, hobjective⟩ := exists_sampledTest_limit W
  refine ⟨V, φ, hφ, ?_, hconv, hdensity, hobjective⟩
  exact feasible_of_continuousTestIntegral_tendsto (fun k => W (φ k)) V r
    (fun k => hW (φ k)) (fun n _ _ => hconv n ⟨violation, continuous_violation n⟩)
end Erdos1017.CappedModel
end
end
-- CappedAttainment
section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def capValue (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ) (d : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ W : Model Ω μ, Feasible r W ∧ density W = d ∧ objective W = v}
private def neutralPresent : CappedColor := CappedColor.present 0 (by norm_num)
private def neutralPresentModel : Model Ω μ where
  kernel := Kernel.const (Ω × Ω) (Measure.dirac neutralPresent)
  markov := by infer_instance
  symm := Filter.Eventually.of_forall (fun _ => by simp [Kernel.const_apply])
private theorem neutralPresentModel_feasible (r : ℕ) :
    Feasible r (neutralPresentModel (Ω := Ω) (μ := μ)) := by
  intro n _ _
  filter_upwards with x
  have hcolors : ∀ᵐ c ∂cliqueLaw (neutralPresentModel (Ω := Ω) (μ := μ)) x,
      c = fun _ => neutralPresent := by
    change ∀ᵐ c ∂Measure.pi (fun _ : CliquePair n => Measure.dirac neutralPresent),
      c = fun _ => neutralPresent
    have h := Measure.ae_eq_pi
      (μ := fun _ : CliquePair n => Measure.dirac neutralPresent)
      (f := fun _ => id) (f' := fun _ _ => neutralPresent)
      (fun _ => ae_eq_dirac (fun c : CappedColor => c))
    filter_upwards [h] with c hc
    exact hc
  filter_upwards [hcolors] with c hc
  subst c
  simp [violation, neutralPresent, CappedColor.charge, CappedColor.present]
private theorem neutralPresentModel_density [IsProbabilityMeasure μ] :
    density (neutralPresentModel (Ω := Ω) (μ := μ)) = 1 / 2 := by
  simp [density, neutralPresentModel, neutralPresent, DecoratedKernel.moment,
    Kernel.const_apply, CappedColor.adjacency, CappedColor.present]
private theorem neutralPresentModel_objective [IsProbabilityMeasure μ] :
    objective (neutralPresentModel (Ω := Ω) (μ := μ)) = 0 := by
  simp [objective, neutralPresentModel, neutralPresent, DecoratedKernel.moment,
    Kernel.const_apply, CappedColor.charge, CappedColor.present]
theorem exists_zeroCharge_competitor [IsProbabilityMeasure μ] (r : ℕ) (d : ℝ)
    (hd : d ∈ Icc 0 (1 / 2)) :
    ∃ W : Model Ω μ, Feasible r W ∧ density W = d ∧ objective W = 0 := by
  let t : unitInterval := ⟨1 - 2 * d, by linarith [hd.2], by linarith [hd.1]⟩
  refine ⟨thin (neutralPresentModel (Ω := Ω) (μ := μ)) t,
    feasible_thin _ (neutralPresentModel_feasible r) t, ?_, ?_⟩
  · rw [density_thin, neutralPresentModel_density]
    change (1 - (1 - 2 * d)) * (1 / 2 : ℝ) = d
    ring
  · rw [objective_thin, neutralPresentModel_objective]
    ring
variable [IsProbabilityMeasure μ] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [NullSingletonClass μ]
theorem exists_fixedMeasureMaximizer (r : ℕ) (d : ℝ) (hd : d ∈ Icc 0 (1 / 2)) :
    ∃ W : Model Ω μ, Feasible r W ∧ density W = d ∧
      objective W = capValue Ω μ r d ∧ IsFixedMeasureMaximizer r W := by
  let S : Set ℝ :=
    {v | ∃ W : Model Ω μ, Feasible r W ∧ density W = d ∧ objective W = v}
  have hnonempty : S.Nonempty := by
    obtain ⟨W, hW, hdW, hoW⟩ := exists_zeroCharge_competitor (μ := μ) r d hd
    exact ⟨0, W, hW, hdW, hoW⟩
  have hbdd : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro v ⟨W, _, hdW, rfl⟩
    exact (objective_le_density W).trans_eq hdW
  obtain ⟨v, _, hvlim, hvS⟩ := exists_seq_tendsto_sSup hnonempty hbdd
  choose W hW hdW hoW using hvS
  obtain ⟨V, φ, hφ, hV, _, hdenlim, hobjlim⟩ :=
    exists_feasible_sampledTest_limit W r hW
  have hdlim : Tendsto (fun _ : ℕ => d) atTop (𝓝 (density V)) := by
    simpa only [hdW] using hdenlim
  have hdV : density V = d :=
    tendsto_nhds_unique hdlim tendsto_const_nhds
  have hvl : Tendsto (fun k => v (φ k)) atTop (𝓝 (sSup S)) :=
    hvlim.comp hφ.tendsto_atTop
  have holim : Tendsto (fun k => v (φ k)) atTop (𝓝 (objective V)) := by
    simpa only [hoW] using hobjlim
  have hoV : objective V = capValue Ω μ r d := by
    change objective V = sSup S
    exact tendsto_nhds_unique holim hvl
  refine ⟨V, hV, hdV, hoV, ⟨hV, ?_⟩⟩
  intro U hU hdU
  have hmem : objective U ∈ S := ⟨U, hU, hdU.trans hdV, rfl⟩
  rw [hoV]
  exact le_csSup hbdd hmem
theorem exists_maximizer [StandardBorelSpace Ω] (r : ℕ) (d : ℝ)
    (hd : d ∈ Icc 0 (1 / 2)) :
    ∃ W : Model Ω μ, IsMaximizer r W ∧ density W = d ∧
      objective W = capValue Ω μ r d := by
  obtain ⟨W, _, hdW, hoW, hm⟩ := exists_fixedMeasureMaximizer (μ := μ) r d hd
  exact ⟨W, isMaximizer_of_isFixedMeasureMaximizer W hm, hdW, hoW⟩
end Erdos1017.CappedModel
end
end
-- CappedSamplingApproximation
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem integrable_sample_test (W : Model Ω μ) (n : ℕ)
    (F : C(CliquePair n → CappedColor, ℝ)) :
    Integrable F (sampledColorLaw W n : Measure _) :=
  Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun c => F.norm_coe_le_norm c)
theorem sampled_cap_bound (W : Model Ω μ) {r : ℕ} (hr : 2 ≤ r)
    (hW : Feasible r W) (n : ℕ) (hn : 0 < n) :
    (1 - 1 / (n : ℝ)) * objective W ≤
      FractionalGraph.densityLimit (density W) +
        3 * (∫ c, |sampleDensity c - density W|
          ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) +
        ((1 - 1 / (n : ℝ)) * density W) / (r.choose 2 : ℝ) := by
  let A : C(CliquePair n → CappedColor, ℝ) :=
    ⟨sampleDensity, by unfold sampleDensity CappedColor.adjacency; fun_prop⟩
  let C : C(CliquePair n → CappedColor, ℝ) :=
    ⟨sampleCharge, by unfold sampleCharge CappedColor.charge; fun_prop⟩
  let E : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => |sampleDensity c - density W|, by unfold sampleDensity CappedColor.adjacency; fun_prop⟩
  have hA := integrable_sample_test W n A
  have hC := integrable_sample_test W n C
  have hE := integrable_sample_test W n E
  have hconst : Integrable (fun _ : CliquePair n → CappedColor =>
      FractionalGraph.densityLimit (density W)) (sampledColorLaw W n : Measure _) :=
    integrable_const _
  have hR := (hconst.add (hE.const_mul 3)).add (hA.div_const (r.choose 2 : ℝ))
  have hmeas : MeasurableSet {c : CliquePair n → CappedColor |
      C c ≤ FractionalGraph.densityLimit (density W) + 3 * E c + A c / (r.choose 2 : ℝ)} :=
    isClosed_le C.continuous (by fun_prop) |>.measurableSet
  have hsample : ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      C c ≤ FractionalGraph.densityLimit (density W) + 3 * E c + A c / (r.choose 2 : ℝ) := by
    apply Measure.ae_comp_of_ae_ae hmeas
    exact ae_sampleCharge_le_densityLimit W hr hW n hn (density W)
  have h := integral_mono_ae hC hR hsample
  have hadd := integral_add (hconst.add (hE.const_mul 3)) (hA.div_const (r.choose 2 : ℝ))
  have hinner := integral_add hconst (hE.const_mul 3)
  simp only [Pi.add_apply] at hadd hinner
  simp only [Pi.add_apply] at h
  rw [hadd, hinner, integral_const_mul, integral_div] at h
  dsimp only [A, C, E] at h
  simp only [ContinuousMap.coe_mk] at h
  simpa only [integral_sampleCharge W n hn, integral_sampleDensity W n hn,
    integral_const, probReal_univ, smul_eq_mul, one_mul] using h
theorem objective_le_densityLimit_add_cap_error (W : Model Ω μ) {r : ℕ}
    (hr : 2 ≤ r) (hW : Feasible r W) :
    objective W ≤ FractionalGraph.densityLimit (density W) +
      density W / (r.choose 2 : ℝ) := by
  have hbias : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hleft := hbias.mul_const (objective W)
  have hconstant : Tendsto (fun _ : ℕ => FractionalGraph.densityLimit (density W)) atTop
      (𝓝 (FractionalGraph.densityLimit (density W))) := tendsto_const_nhds
  have hright := (hconstant.add
    ((sampleDensity_abs_error_tendsto W).const_mul 3)).add
    ((hbias.mul_const (density W)).div_const (r.choose 2 : ℝ))
  have hbound : ∀ᶠ n : ℕ in atTop,
      (1 - 1 / (n : ℝ)) * objective W ≤
        FractionalGraph.densityLimit (density W) +
          3 * (∫ c, |sampleDensity c - density W|
            ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) +
          ((1 - 1 / (n : ℝ)) * density W) / (r.choose 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact sampled_cap_bound W hr hW n (by omega)
  simpa using le_of_tendsto_of_tendsto hleft hright hbound
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem capValue_le_densityLimit_add_error (r : ℕ) (hr : 2 ≤ r) (d : ℝ)
    (hd : d ∈ Set.Icc 0 (1 / 2)) :
    capValue Ω μ r d ≤ FractionalGraph.densityLimit d + d / (r.choose 2 : ℝ) := by
  obtain ⟨W, hW, hdW, hoW, _⟩ := exists_fixedMeasureMaximizer (μ := μ) r d hd
  simpa only [hdW, hoW] using objective_le_densityLimit_add_cap_error W hr hW
end Erdos1017.CappedModel
end
end
-- CappedGrowingLimit
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def FullFeasible (W : Model Ω μ) : Prop := ∀ r : ℕ, Feasible r W
omit [IsProbabilityMeasure μ] in
theorem feasible_mono {W : Model Ω μ} {r s : ℕ} (hW : Feasible s W) (hrs : r ≤ s) :
    Feasible r W :=
  fun n hn hnr => hW n hn (hnr.trans hrs)
theorem fullFeasible_objective_le_densityLimit (W : Model Ω μ) (hW : FullFeasible W) :
    objective W ≤ FractionalGraph.densityLimit (density W) := by
  have hbound (n : ℕ) : objective W ≤ FractionalGraph.densityLimit (density W) +
      density W / ((n : ℝ) + 1) := by
    have h := objective_le_densityLimit_add_cap_error W (r := n + 2) (by omega) (hW _)
    have hchoose : (n : ℝ) + 1 ≤ ((n + 2).choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hdiv := div_le_div_of_nonneg_left (density_mem W).1 hden hchoose
    linarith
  have hlim : Tendsto (fun n : ℕ => FractionalGraph.densityLimit (density W) +
      density W / ((n : ℝ) + 1)) atTop (𝓝 (FractionalGraph.densityLimit (density W))) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (density W)
    simpa only [mul_zero, add_zero, mul_one_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => FractionalGraph.densityLimit (density W))
        atTop (𝓝 (FractionalGraph.densityLimit (density W)))).add h
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => objective W) atTop (𝓝 (objective W)))
    hlim (Eventually.of_forall hbound)
theorem feasible_of_eventual_sampledTest_limit (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (r : ℕ) (hW : ∀ᶠ k in atTop, Feasible r (W k))
    (hconv : ∀ n, 2 ≤ n → n ≤ r →
      Tendsto (fun k => continuousTestIntegral (W k) n
        ⟨violation, continuous_violation n⟩) atTop
        (𝓝 (continuousTestIntegral V n ⟨violation, continuous_violation n⟩))) :
    Feasible r V := by
  apply (feasible_iff_testIntegral V r).mpr
  intro n hn hnr
  have hzero : (fun k => continuousTestIntegral (W k) n
      ⟨violation, continuous_violation n⟩) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [hW] with k hk
    have ht := (feasible_iff_testIntegral (W k) r).mp hk n hn hnr
    rw [testIntegral_eq_ofReal_continuousTestIntegral] at ht
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp ht)
      (integral_nonneg (fun _ => integral_nonneg violation_nonneg))
  have hzlim : Tendsto (fun k => continuousTestIntegral (W k) n
      ⟨violation, continuous_violation n⟩) atTop (𝓝 0) :=
    (tendsto_congr' hzero).mpr tendsto_const_nhds
  have hz : continuousTestIntegral V n ⟨violation, continuous_violation n⟩ = 0 :=
    tendsto_nhds_unique (hconv n hn hnr) hzlim
  rw [testIntegral_eq_ofReal_continuousTestIntegral, hz, ENNReal.ofReal_zero]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem exists_fullFeasible_growing_limit (W : ℕ → Model Ω μ) (r : ℕ → ℕ)
    (hr : Tendsto r atTop atTop) (hW : ∀ k, Feasible (r k) (W k)) :
    ∃ (V : Model Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧ FullFeasible V ∧
      (∀ (n : ℕ) (F : C(CliquePair n → CappedColor, ℝ)),
        Tendsto (fun k => continuousTestIntegral (W (φ k)) n F) atTop
          (𝓝 (continuousTestIntegral V n F))) ∧
      Tendsto (fun k => density (W (φ k))) atTop (𝓝 (density V)) ∧
      Tendsto (fun k => objective (W (φ k))) atTop (𝓝 (objective V)) := by
  obtain ⟨V, φ, hφ, hconv, hdensity, hobjective⟩ := exists_sampledTest_limit W
  refine ⟨V, φ, hφ, ?_, hconv, hdensity, hobjective⟩
  intro s
  apply feasible_of_eventual_sampledTest_limit (fun k => W (φ k)) V s
  · have hs := (hr.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop s)
    exact hs.mono (fun k hk => feasible_mono (hW (φ k)) hk)
  · intro n _ _
    exact hconv n ⟨violation, continuous_violation n⟩
end Erdos1017.CappedModel
end
end
-- FractionalDualBounds
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.WeightedGraph
variable {n : ℕ}
def isSelectedEdge (u v i j : Fin n) : Prop :=
  (i = u ∧ j = v) ∨ (i = v ∧ j = u)
def eraseEdge (y : Fin n → Fin n → ℝ) (u v : Fin n) :
    Fin n → Fin n → ℝ := by
  classical
  exact fun i j => if isSelectedEdge u v i j then 0 else y i j
private theorem isSelectedEdge_swap (u v i j : Fin n) :
    isSelectedEdge u v i j ↔ isSelectedEdge u v j i := by
  simp only [isSelectedEdge]
  tauto
theorem dualFeasible_eraseEdge (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y) (u v : Fin n)
    (huv : G.Adj u v) :
    DualFeasible (G.deleteEdges {s(u, v)}) (eraseEdge y u v) := by
  classical
  have hnot_selected {i j : Fin n} (h : ¬isSelectedEdge u v i j)
      (hij : G.Adj i j) : (G.deleteEdges {s(u, v)}).Adj i j := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hij, ?_⟩
    intro heq
    exact h (by simpa [isSelectedEdge, Sym2.eq_iff] using heq)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : isSelectedEdge u v i j
    · have h' := (isSelectedEdge_swap u v i j).mp h
      simp [eraseEdge, h, h']
    · have h' := (isSelectedEdge_swap u v i j).mpr.mt h
      simp [eraseEdge, h, h', hy.1 i j]
  · intro i j hij
    by_cases h : isSelectedEdge u v i j
    · simp [eraseEdge, h]
    · have hG : ¬G.Adj i j := fun hadj => hij (hnot_selected h hadj)
      simp [eraseEdge, h, hy.2.1 i j hG]
  · intro S hS
    have hG : G.IsClique (S : Set (Fin n)) := by
      intro i hi j hj hij
      exact (SimpleGraph.deleteEdges_adj.mp (hS hi hj hij)).1
    have hno : ¬(u ∈ S ∧ v ∈ S) := by
      intro h
      have hadj := hS h.1 h.2 huv.ne
      exact (SimpleGraph.deleteEdges_adj.mp hadj).2 (Set.mem_singleton_iff.mpr rfl)
    have hsame : ∀ i ∈ S, ∀ j ∈ S, eraseEdge y u v i j = y i j := by
      intro i hi j hj
      have h : ¬isSelectedEdge u v i j := by
        intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno ⟨hi, hj⟩
        · exact hno ⟨hj, hi⟩
      simp [eraseEdge, h]
    calc
      charge (eraseEdge y u v) S = charge y S := by
        rw [charge_eq_sum, charge_eq_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact hsame i hi j hj
      _ ≤ 1 := hy.2.2 S hG
theorem objective_eraseEdge (y : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, y i j = y j i) (u v : Fin n) (huv : u ≠ v) :
    objective (fun _ => 1) (eraseEdge y u v) =
      objective (fun _ => 1) y - y u v := by
  classical
  have hterm (i j : Fin n) : eraseEdge y u v i j =
      y i j - (if i = u ∧ j = v then y u v else 0) -
        (if i = v ∧ j = u then y v u else 0) := by
    by_cases h₁ : i = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := h₁
      simp [eraseEdge, isSelectedEdge, huv, huv.symm]
    · by_cases h₂ : i = v ∧ j = u
      · obtain ⟨rfl, rfl⟩ := h₂
        simp [eraseEdge, isSelectedEdge, huv, huv.symm]
      · simp [eraseEdge, isSelectedEdge, h₁, h₂]
  have hmask₁ : (∑ i : Fin n, ∑ j : Fin n,
      if i = u ∧ j = v then y u v else 0) = y u v := by
    simp [ite_and]
  have hmask₂ : (∑ i : Fin n, ∑ j : Fin n,
      if i = v ∧ j = u then y v u else 0) = y v u := by
    simp [ite_and]
  simp only [objective, mul_one, hterm, Finset.sum_sub_distrib]
  rw [hmask₁, hmask₂, hsymm v u]
  ring
private theorem dualFeasible_entry_le_one (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y) (i j : Fin n) :
    y i j ≤ 1 := by
  by_cases hij : G.Adj i j
  · have hclique : G.IsClique (({i, j} : Finset (Fin n)) : Set (Fin n)) := by
      simpa using (SimpleGraph.isClique_pair).mpr (fun _ => hij)
    have h := hy.2.2 {i, j} hclique
    have hdiagᵢ : y i i = 0 := hy.2.1 i i (fun h => G.irrefl h)
    have hdiagⱼ : y j j = 0 := hy.2.1 j j (fun h => G.irrefl h)
    have hcharge : charge y {i, j} = y i j := by
      rw [charge_eq_sum]
      simp [Finset.sum_pair hij.ne, hdiagᵢ, hdiagⱼ, hy.1 j i]
    rwa [hcharge] at h
  · rw [hy.2.1 i j hij]
    norm_num
theorem optimal_dual_mem_Icc (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y)
    (hopt : objective (fun _ => 1) y = FractionalGraph.value G) (i j : Fin n) :
    y i j ∈ Set.Icc (-3 : ℝ) 1 := by
  constructor
  · by_cases hij : G.Adj i j
    · have hnew := dualFeasible_eraseEdge G y hy i j hij
      have hweak := dual_objective_le_value (G.deleteEdges {s(i, j)})
        (eraseEdge y i j) hnew
      have hdelete := FractionalGraph.value_delete_edge_le G i j hij
      rw [objective_eraseEdge y hy.1 i j hij.ne, hopt] at hweak
      linarith
    · rw [hy.2.1 i j hij]
      norm_num
  · exact dualFeasible_entry_le_one G y hy i j
end Erdos1017.WeightedGraph
end
end
-- FiniteLinearProgram
section
namespace Erdos1017.FiniteLinearProgram
open scoped BigOperators
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem weak_duality (a : ι → E) (b : E) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmoment : ∑ i, w i • a i = b)
    (y : E →L[ℝ] ℝ) (hy : ∀ i, y (a i) ≤ 1) : y b ≤ ∑ i, w i := by
  rw [← hmoment, map_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [map_smul, smul_eq_mul, mul_one] using mul_le_mul_of_nonneg_left (hy i) (hw i)
theorem complementary_slackness (a : ι → E) (b : E) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmoment : ∑ i, w i • a i = b)
    (y : E →L[ℝ] ℝ) (hy : ∀ i, y (a i) ≤ 1) (hvalue : y b = ∑ i, w i)
    {i : ι} (hi : 0 < w i) : y (a i) = 1 := by
  have hsum : ∑ i, w i * (1 - y (a i)) = 0 := by
    rw [← hmoment, map_sum] at hvalue
    simp only [map_smul, smul_eq_mul] at hvalue
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hw j) (sub_nonneg.mpr (hy j)))).mp hsum
  have hzero := (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left hi.ne'
  linarith
theorem normalize_support (a : ι → E) (b : E) (p : ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hmoment : ∑ i, w i • a i = b)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (f : E × ℝ →L[ℝ] ℝ) (hf : f ≠ 0)
    (hcolumns : ∀ i, f (a i, 1) ≤ 0) (hcost : f (0, 1) ≤ 0)
    (hsupport : f (b, p) = 0) :
    ∃ y : E →L[ℝ] ℝ, (∀ i, y (a i) ≤ 1) ∧ y b = p := by
  let g : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hsplit (x : E) (t : ℝ) : f (x, t) = g x + t * f (0, 1) := by
    have heq : (x, t) = (x, 0) + t • (0, (1 : ℝ)) := by simp
    rw [heq, map_add, map_smul]
    rfl
  have hnegative : f (0, 1) < 0 := by
    apply lt_of_le_of_ne hcost
    intro hzero
    have hcol : ∀ i, g (a i) ≤ 0 := by
      intro i
      have h := hcolumns i
      rw [hsplit, hzero, mul_zero, add_zero] at h
      exact h
    have hb : g b = 0 := by
      rw [hsplit, hzero, mul_zero, add_zero] at hsupport
      exact hsupport
    have hsum : ∑ i, w i * g (a i) = 0 := by
      rw [← hmoment, map_sum] at hb
      simpa only [map_smul, smul_eq_mul] using hb
    have hterm : ∀ i, w i * g (a i) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonpos
        (fun i (_ : i ∈ Finset.univ) => mul_nonpos_of_nonneg_of_nonpos (hw i).le (hcol i))).mp hsum
      exact fun i => h i (Finset.mem_univ i)
    have hg : g.toLinearMap = 0 := by
      apply LinearMap.ext_on_range hspan
      intro i
      exact (mul_eq_zero.mp (hterm i)).resolve_left (hw i).ne'
    apply hf
    apply ContinuousLinearMap.ext
    rintro ⟨x, t⟩
    have hgx : g x = 0 := congrArg (fun h : E →ₗ[ℝ] ℝ => h x) hg
    rw [hsplit, hgx, hzero, mul_zero, add_zero]
    rfl
  refine ⟨(-f (0, 1))⁻¹ • g, ?_, ?_⟩
  · intro i
    change (-f (0, 1))⁻¹ * g (a i) ≤ 1
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (neg_pos.mpr hnegative)).mpr
    have h := hcolumns i
    rw [hsplit] at h
    linarith
  · change (-f (0, 1))⁻¹ * g b = p
    rw [← div_eq_inv_mul]
    apply (div_eq_iff (neg_ne_zero.mpr hnegative.ne)).mpr
    rw [hsplit] at hsupport
    linarith
theorem exists_primal_dual [FiniteDimensional ℝ E] (a : ι → E) (b : E) (w₀ : ι → ℝ)
    (hw₀ : ∀ i, 0 < w₀ i) (hmoment : FinitePrimal.moment a w₀ = b)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ w, FinitePrimal.Feasible a b w ∧ ∃ y : E →L[ℝ] ℝ,
      (∀ i, y (a i) ≤ 1) ∧ y b = FinitePrimal.cost w ∧
        ∀ v, FinitePrimal.Feasible a b v → FinitePrimal.cost w ≤ FinitePrimal.cost v := by
  obtain ⟨w, hw, _, hoptimal⟩ := FinitePrimal.exists_optimal a b w₀ ⟨fun i => (hw₀ i).le, hmoment⟩
  obtain ⟨f, hf, hsupport⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (FinitePrimal.augmentedCone_convex a) (FinitePrimal.optimal_not_mem_interior a b w hoptimal)
    (FinitePrimal.augmentedCone_interior_nonempty a hspan)
  have hpoint : f (b, FinitePrimal.cost w) = 0 := by
    have hzero := hsupport 0 (FinitePrimal.zero_mem_augmentedCone a)
    have htwice : ((2 : ℝ) • b, 2 * FinitePrimal.cost w) ∈ FinitePrimal.augmentedCone a := by
      refine ⟨fun i => 2 * w i, fun i => mul_nonneg (by norm_num) (hw.1 i), ?_, ?_⟩
      · change (∑ i, (2 * w i) • a i) = (2 : ℝ) • b
        simp only [mul_smul, ← Finset.smul_sum]
        exact congrArg (fun x => (2 : ℝ) • x) hw.2
      · simp [FinitePrimal.cost, Finset.mul_sum]
    have htwo := hsupport _ htwice
    change f ((2 : ℝ) • (b, FinitePrimal.cost w)) ≤ f (b, FinitePrimal.cost w) at htwo
    rw [map_smul] at htwo
    simp only [map_zero, smul_eq_mul] at hzero htwo
    linarith
  have hcolumns : ∀ i, f (a i, 1) ≤ 0 := by
    intro i
    simpa only [hpoint] using hsupport _ (FinitePrimal.column_mem_augmentedCone a i)
  have hcost : f (0, 1) ≤ 0 := by
    simpa only [hpoint] using hsupport _ (FinitePrimal.costUnit_mem_augmentedCone a)
  obtain ⟨y, hy, hvalue⟩ := normalize_support a b (FinitePrimal.cost w) w₀ hw₀ hmoment
    hspan f hf hcolumns hcost hpoint
  exact ⟨w, hw, y, hy, hvalue, hoptimal⟩
end Erdos1017.FiniteLinearProgram
end
-- FractionalBoundedDual
section
noncomputable section
namespace Erdos1017.FractionalGraph
open scoped BigOperators
variable {n : ℕ}
open scoped Classical
def edgeClique (G : SimpleGraph (Fin n)) (e : Edge G) : Clique G := by
  rcases e with ⟨e, he⟩
  refine ⟨e.toFinset, ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp he
    rw [Sym2.toFinset_mk_eq, Finset.card_pair huv.ne, Finset.coe_pair]
    exact ⟨le_rfl, SimpleGraph.isClique_pair.mpr (fun _ => huv)⟩
theorem edge_toFinset_card (G : SimpleGraph (Fin n)) (e : Edge G) :
    e.val.toFinset.card = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp he
    simp [Sym2.toFinset_mk_eq, Finset.card_pair huv.ne]
theorem column_edgeClique (G : SimpleGraph (Fin n)) (e : Edge G) :
    column G (edgeClique G e) = Pi.single e 1 := by
  funext q
  by_cases h : q = e
  · subst q
    have hsub : e.val.toFinset ⊆ (edgeClique G e).val := Finset.Subset.rfl
    simp [column, hsub]
  · have hnot : ¬q.val.toFinset ⊆ e.val.toFinset := by
      intro hsub
      have heq : q.val.toFinset = e.val.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [edge_toFinset_card G q, edge_toFinset_card G e])
      rcases q with ⟨q, hq⟩
      induction q using Sym2.ind with
      | h u v =>
        have huv : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp hq
        have hu : u ∈ e.val := by
          rw [← Sym2.mem_toFinset, ← heq]
          simp
        have hv : v ∈ e.val := by
          rw [← Sym2.mem_toFinset, ← heq]
          simp
        exact h (Subtype.ext ((Sym2.mem_and_mem_iff huv.ne).mp ⟨hu, hv⟩).symm)
    have hsub : ¬q.val.toFinset ⊆ (edgeClique G e).val := hnot
    simp [column, hsub, h]
def positiveWeight (G : SimpleGraph (Fin n)) (K : Clique G) : ℝ :=
  let ε : ℝ := 1 / (2 * (Fintype.card (Clique G) + 1))
  ε + ∑ e : Edge G,
    (if K = edgeClique G e then
      1 - ε * ∑ L : Clique G, column G L e else 0)
theorem column_le_one (G : SimpleGraph (Fin n)) (K : Clique G) (e : Edge G) :
    column G K e ≤ 1 := by
  unfold column
  split_ifs <;> norm_num
theorem positiveWeight_pos (G : SimpleGraph (Fin n)) (K : Clique G) :
    0 < positiveWeight G K := by
  let ε : ℝ := 1 / (2 * (Fintype.card (Clique G) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsum (e : Edge G) : 0 ≤ 1 - ε * ∑ L : Clique G, column G L e := by
    have hcount : (∑ L : Clique G, column G L e) ≤ Fintype.card (Clique G) := by
      calc
        (∑ L : Clique G, column G L e) ≤ ∑ _ : Clique G, (1 : ℝ) :=
          Finset.sum_le_sum (fun L _ => column_le_one G L e)
        _ = Fintype.card (Clique G) := by simp
    have hcast : (0 : ℝ) ≤ Fintype.card (Clique G) := Nat.cast_nonneg _
    have hden : (0 : ℝ) < 2 * (Fintype.card (Clique G) + 1) := by positivity
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hden).mpr
    nlinarith
  unfold positiveWeight
  apply add_pos_of_pos_of_nonneg hε
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact hsum e
  · exact le_rfl
theorem positiveWeight_moment (G : SimpleGraph (Fin n)) :
    FinitePrimal.moment (column G) (positiveWeight G) = (fun _ => 1) := by
  classical
  funext q
  simp only [FinitePrimal.moment, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let ε : ℝ := 1 / (2 * (Fintype.card (Clique G) + 1))
  change (∑ K : Clique G, (ε + ∑ e : Edge G,
    if K = edgeClique G e then 1 - ε * ∑ L : Clique G, column G L e else 0) *
      column G K q) = 1
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (e : Edge G) :
      (∑ K : Clique G,
        (if K = edgeClique G e then
          1 - ε * ∑ L : Clique G, column G L e else 0) * column G K q) =
        (1 - ε * ∑ L : Clique G, column G L e) * column G (edgeClique G e) q := by
    simp
  simp_rw [hterm, column_edgeClique]
  simp only [Pi.single_apply]
  have hsum : (∑ e : Edge G,
      (1 - ε * ∑ L : Clique G, column G L e) *
        (if q = e then (1 : ℝ) else 0)) =
      1 - ε * ∑ L : Clique G, column G L q := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro e _ he
      simp [Ne.symm he]
    · simp
  rw [hsum, ← Finset.mul_sum]
  ring
theorem columns_span (G : SimpleGraph (Fin n)) :
    Submodule.span ℝ (Set.range (column G)) = ⊤ := by
  apply top_unique
  intro v _
  have hbasis (e : Edge G) :
      Pi.single e (1 : ℝ) ∈ Submodule.span ℝ (Set.range (column G)) := by
    rw [← column_edgeClique G e]
    exact Submodule.subset_span ⟨edgeClique G e, rfl⟩
  have hv := (Pi.basisFun ℝ (Edge G)).sum_repr v
  rw [← hv]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  simpa only [Pi.basisFun_apply] using hbasis e
theorem exists_linear_primal_dual (G : SimpleGraph (Fin n)) :
    ∃ w : Clique G → ℝ, Feasible G w ∧
      ∃ y : (Edge G → ℝ) →L[ℝ] ℝ,
        (∀ K, y (column G K) ≤ 1) ∧
        y (fun _ => 1) = FinitePrimal.cost w ∧
        ∀ v, Feasible G v → FinitePrimal.cost w ≤ FinitePrimal.cost v := by
  exact FiniteLinearProgram.exists_primal_dual (column G) (fun _ => 1)
    (positiveWeight G) (positiveWeight_pos G) (positiveWeight_moment G) (columns_span G)
theorem ordered_edge_sum (G : SimpleGraph (Fin n)) (f : Edge G → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      if h : G.Adj i j then f ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr h⟩ else 0) =
      2 * ∑ e : Edge G, f e := by
  classical
  let edgeOfDart (d : G.Dart) : Edge G := ⟨d.edge, d.edge_mem⟩
  have hfiber (e : Edge G) :
      (∑ d : G.Dart with edgeOfDart d = e, f e) = 2 * f e := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun d : G.Dart => edgeOfDart d = e).card = 2 := by
      convert G.dart_edge_fiber_card e.val e.property using 1
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => congrArg Subtype.val h
      · exact fun h => Subtype.ext h
    simp [hcard]
  have hgroup : (∑ d : G.Dart, f (edgeOfDart d)) = 2 * ∑ e : Edge G, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (g := edgeOfDart) (by simp)
      (f := fun d => f (edgeOfDart d))]
    have hterm (e : Edge G) :
        (∑ d : G.Dart with edgeOfDart d = e, f (edgeOfDart d)) = 2 * f e := by
      calc
        _ = ∑ d : G.Dart with edgeOfDart d = e, f e := by
          apply Finset.sum_congr rfl
          intro d hd
          exact congrArg f (Finset.mem_filter.mp hd).2
        _ = 2 * f e := hfiber e
    simp_rw [hterm]
    rw [Finset.mul_sum]
  rw [← hgroup]
  let F (p : Fin n × Fin n) : ℝ :=
    if h : G.Adj p.1 p.2 then f ⟨s(p.1, p.2), (SimpleGraph.mem_edgeSet G).mpr h⟩ else 0
  let dartEquiv : G.Dart ≃ {p : Fin n × Fin n // G.Adj p.1 p.2} :=
    { toFun := fun d => ⟨d.toProd, d.adj⟩
      invFun := fun p => ⟨p.val, p.property⟩
      left_inv := by intro d; cases d; rfl
      right_inv := by intro p; cases p; rfl }
  have hsub := Finset.sum_subtype (p := fun p : Fin n × Fin n => G.Adj p.1 p.2)
    (F := inferInstance) (Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2))
    (by simp) F
  rw [Finset.sum_filter] at hsub
  calc
    (∑ i : Fin n, ∑ j : Fin n,
      if h : G.Adj i j then f ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr h⟩ else 0) =
        ∑ p : Fin n × Fin n, F p := by
      rw [Fintype.sum_prod_type]
    (∑ p : Fin n × Fin n, F p) = ∑ d : G.Dart, F d.toProd := by
      have hfilter : (∑ p : Fin n × Fin n, F p) =
          ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then F p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : G.Adj p.1 p.2 <;> simp [F, h]
      rw [hfilter, hsub]
      rw [← Equiv.sum_comp dartEquiv]
      rfl
    _ = ∑ d : G.Dart, f (edgeOfDart d) := by
      apply Finset.sum_congr rfl
      intro d _
      unfold F
      rw [dif_pos d.adj]
      rfl
def functionalMatrix (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (i j : Fin n) : ℝ :=
  if h : G.Adj i j then
    y (Pi.single (⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr h⟩ : Edge G) 1) else 0
theorem functionalMatrix_symm (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (i j : Fin n) :
    functionalMatrix G y i j = functionalMatrix G y j i := by
  by_cases h : G.Adj i j
  · have h' : G.Adj j i := h.symm
    have heq : (⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr h⟩ : Edge G) =
        (⟨s(j, i), (SimpleGraph.mem_edgeSet G).mpr h'⟩ : Edge G) :=
      Subtype.ext Sym2.eq_swap
    simp only [functionalMatrix, dite_eq_left h, dite_eq_left h']
    rw [heq]
  · have h' : ¬G.Adj j i := fun hji => h hji.symm
    simp [functionalMatrix, h, h']
theorem functionalMatrix_nonedge (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (i j : Fin n) (h : ¬G.Adj i j) :
    functionalMatrix G y i j = 0 := by
  simp [functionalMatrix, h]
theorem functional_eq_edge_sum (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (v : Edge G → ℝ) :
    y v = ∑ e : Edge G, v e * y (Pi.single e 1) := by
  have hv := (Pi.basisFun ℝ (Edge G)).sum_repr v
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_apply, Pi.basisFun_repr]
theorem functionalMatrix_objective (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) :
    WeightedGraph.objective (fun _ => 1) (functionalMatrix G y) = y (fun _ => 1) := by
  have hsum := ordered_edge_sum G (fun e => y (Pi.single e 1))
  simp only [WeightedGraph.objective, mul_one] at *
  change (∑ i : Fin n, ∑ j : Fin n, functionalMatrix G y i j) =
    2 * ∑ e : Edge G, y (Pi.single e 1) at hsum
  rw [hsum, functional_eq_edge_sum G y (fun _ => 1)]
  simp
theorem functionalMatrix_charge (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (K : Clique G) :
    WeightedGraph.charge (functionalMatrix G y) K.val = y (column G K) := by
  let f : Edge G → ℝ := fun e =>
    if e.val.toFinset ⊆ K.val then y (Pi.single e 1) else 0
  have hterm (i j : Fin n) :
      (if i ∈ K.val ∧ j ∈ K.val then functionalMatrix G y i j else 0) =
        if h : G.Adj i j then f ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr h⟩ else 0 := by
    by_cases h : G.Adj i j
    · have hsubset : s(i, j).toFinset ⊆ K.val ↔ i ∈ K.val ∧ j ∈ K.val := by
        simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
          Finset.singleton_subset_iff]
      simp only [functionalMatrix, f, dite_eq_left h]
      by_cases hmem : i ∈ K.val ∧ j ∈ K.val
      · simp [hmem, hsubset]
      · simp [hmem, hsubset]
    · simp [functionalMatrix, h]
  calc
    WeightedGraph.charge (functionalMatrix G y) K.val =
        (∑ i : Fin n, ∑ j : Fin n,
          if h : G.Adj i j then f ⟨s(i, j), (SimpleGraph.mem_edgeSet G).mpr h⟩ else 0) / 2 := by
      unfold WeightedGraph.charge
      simp_rw [hterm]
    _ = ∑ e : Edge G, f e := by rw [ordered_edge_sum]; ring
    _ = y (column G K) := by
      rw [functional_eq_edge_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e.val.toFinset ⊆ K.val <;> simp [f, column, h]
theorem functionalMatrix_charge_small (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (S : Finset (Fin n)) (hS : S.card < 2) :
    WeightedGraph.charge (functionalMatrix G y) S = 0 := by
  unfold WeightedGraph.charge
  have hzero : (∑ i : Fin n, ∑ j : Fin n,
      if i ∈ S ∧ j ∈ S then functionalMatrix G y i j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hij : i = j := by
        by_contra hne
        have hsub : ({i, j} : Finset (Fin n)) ⊆ S := by
          simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hi, hj]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hcard
        omega
      subst j
      have hno : ¬G.Adj i i := fun h => G.irrefl h
      simp [hi, functionalMatrix_nonedge G y i i hno]
    · simp [hj]
    · simp [hi]
    · simp [hi]
  rw [hzero]
  norm_num
theorem functionalMatrix_dualFeasible (G : SimpleGraph (Fin n))
    (y : (Edge G → ℝ) →L[ℝ] ℝ) (hy : ∀ K, y (column G K) ≤ 1) :
    WeightedGraph.DualFeasible G (functionalMatrix G y) := by
  refine ⟨functionalMatrix_symm G y, functionalMatrix_nonedge G y, ?_⟩
  intro S hS
  by_cases hcard : 2 ≤ S.card
  · let K : Clique G := ⟨S, hcard, hS⟩
    simpa only [K] using (functionalMatrix_charge G y K).trans_le (hy K)
  · rw [functionalMatrix_charge_small G y S (by omega)]
    norm_num
theorem exists_bounded_dual (G : SimpleGraph (Fin n)) :
    ∃ y : Fin n → Fin n → ℝ,
      WeightedGraph.DualFeasible G y ∧
      (∀ i j, y i j ∈ Set.Icc (-3 : ℝ) 1) ∧
      WeightedGraph.objective (fun _ => 1) y = value G := by
  obtain ⟨w, hw, y, hy, hvalue, hmin⟩ := exists_linear_primal_dual G
  let z := functionalMatrix G y
  have hz : WeightedGraph.DualFeasible G z := functionalMatrix_dualFeasible G y hy
  have hopt : WeightedGraph.objective (fun _ => 1) z = value G := by
    rw [functionalMatrix_objective, hvalue, value_eq_optimal G w hw hmin]
  exact ⟨z, hz, fun i j => WeightedGraph.optimal_dual_mem_Icc G z hz hopt i j, hopt⟩
end Erdos1017.FractionalGraph
end
end
-- FiniteGraphCliqueViolation
section
noncomputable section
namespace Erdos1017.CappedModel
open scoped BigOperators
variable {k : ℕ}
theorem violation_eq_zero_of_configuration_dualFeasible
    (c : CliquePair k → CappedColor)
    (hc : WeightedGraph.DualFeasible (configurationGraph c) (chargeMatrix c)) :
    violation c = 0 := by
  classical
  by_cases hz : ∃ p, CappedColor.adjacency (c p) = 0
  · obtain ⟨p, hp⟩ := hz
    have hprod : (∏ q, CappedColor.adjacency (c q)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) hp
    simp only [violation, hprod, mul_zero]
  · have hA (p : CliquePair k) : CappedColor.adjacency (c p) = 1 :=
      (CappedColor.adjacency_eq_zero_or_one _).resolve_left (fun hp => hz ⟨p, hp⟩)
    have hclique : (configurationGraph c).IsClique
        ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := by
      intro i _ j _ hij
      change CappedColor.adjacency (pairColor c i j) = 1
      rcases lt_or_gt_of_ne hij with h | h
      · rw [pairColor_lt c i j h]
        exact hA _
      · rw [pairColor_symm, pairColor_lt c j i h]
        exact hA _
    have hcharge := hc.2.2 Finset.univ hclique
    have hobj : WeightedGraph.charge (chargeMatrix c) Finset.univ =
        WeightedGraph.objective (fun _ => 1) (chargeMatrix c) := by
      simp [WeightedGraph.charge_eq_sum, WeightedGraph.objective]
    rw [hobj, chargeMatrix_objective] at hcharge
    simp only [violation, hA, Finset.prod_const_one, mul_one,
      max_eq_right (sub_nonpos.mpr hcharge)]
end Erdos1017.CappedModel
end
end
-- FiniteGraphDecoratedRealization
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel
variable {n : ℕ}
private def labelMeasure (n : ℕ) : Measure (Fin n) := uniformOn Set.univ
private theorem labelMeasure_real_singleton (i : Fin n) :
    (labelMeasure n).real {i} = 1 / (n : ℝ) := by
  rw [Measure.real, labelMeasure, uniformOn_univ]
  simp [Fintype.card_fin]
private theorem integral_labelMeasure (hn : 0 < n) (f : Fin n → ℝ) :
    (∫ i, f i ∂labelMeasure n) = (∑ i, f i) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  have hf : Integrable f (labelMeasure n) := Integrable.of_finite
  rw [integral_fintype hf]
  simp_rw [labelMeasure_real_singleton, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring
private theorem integral_labelPair (hn : 0 < n) (f : Fin n × Fin n → ℝ) :
    (∫ p, f p ∂(labelMeasure n).prod (labelMeasure n)) =
      (∑ i : Fin n, ∑ j : Fin n, f (i, j)) / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  have hf : Integrable f ((labelMeasure n).prod (labelMeasure n)) := Integrable.of_finite
  rw [integral_prod _ hf]
  simp_rw [integral_labelMeasure hn]
  rw [← Finset.sum_div]
  ring
private def graphColor (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (i j : Fin n) : CappedColor := by
  classical
  exact if h : G.Adj i j then CappedColor.present (y i j) (hyIcc i j)
    else CappedColor.absent
private theorem graphColor_symm (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ)
    (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (i j : Fin n) :
    graphColor G y hyIcc i j = graphColor G y hyIcc j i := by
  classical
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := G.adj_symm hij
    simp [graphColor, hij, hji, hy.1 i j]
  · have hji : ¬G.Adj j i := fun h => hij (G.adj_symm h)
    simp [graphColor, hij, hji]
private theorem graphColor_adjacency (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1)
    (i j : Fin n) : CappedColor.adjacency (graphColor G y hyIcc i j) =
      if G.Adj i j then 1 else 0 := by
  classical
  split_ifs with hij <;>
    simp [graphColor, hij, CappedColor.adjacency, CappedColor.present, CappedColor.absent]
private theorem graphColor_charge (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (i j : Fin n) :
    CappedColor.charge (graphColor G y hyIcc i j) = y i j := by
  classical
  by_cases hij : G.Adj i j
  · simp [graphColor, hij, CappedColor.charge, CappedColor.present]
  · simp [graphColor, hij, hy.2.1 i j hij]
private def graphModel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) : Model (Fin n × Ω) μ := by
  let labels : ((Fin n × Ω) × (Fin n × Ω)) → Fin n × Fin n :=
    fun p => (p.1.1, p.2.1)
  have hlabels : Measurable labels :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  let color : ((Fin n × Ω) × (Fin n × Ω)) → CappedColor :=
    fun p => graphColor G y hyIcc p.1.1 p.2.1
  have hcolor : Measurable color :=
    (measurable_of_finite (fun q : Fin n × Fin n => graphColor G y hyIcc q.1 q.2)).comp hlabels
  exact {
    kernel := Kernel.deterministic color hcolor
    markov := by infer_instance
    symm := Filter.Eventually.of_forall (fun p => by
      simp only [Kernel.deterministic_apply]
      exact congrArg Measure.dirac (graphColor_symm G y hy hyIcc p.1.1 p.2.1).symm) }
private theorem graphModel_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1)
    (f : CappedColor → ℝ) (p : (Fin n × Ω) × (Fin n × Ω)) :
    (graphModel μ G y hy hyIcc).moment f p =
      f (graphColor G y hyIcc p.1.1 p.2.1) := by
  simp [DecoratedKernel.moment, graphModel, Kernel.deterministic_apply]
private def sampledGraphColors {k : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1)
    (π : Fin k → Fin n) (e : CliquePair k) : CappedColor :=
  graphColor G y hyIcc (π e.val.1) (π e.val.2)
private theorem pairColor_sampledGraphColors {k : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (π : Fin k → Fin n)
    (i j : Fin k) :
    pairColor (sampledGraphColors G y hyIcc π) i j =
      graphColor G y hyIcc (π i) (π j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [pairColor, sampledGraphColors, hij]
  · simp [pairColor, graphColor]
  · rw [pairColor_symm]
    rw [graphColor_symm G y hy hyIcc (π i) (π j)]
    simp [pairColor, sampledGraphColors, hji]
private theorem sampledGraphColors_dualFeasible {k : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (π : Fin k → Fin n) :
    WeightedGraph.DualFeasible
      (configurationGraph (sampledGraphColors G y hyIcc π))
      (chargeMatrix (sampledGraphColors G y hyIcc π)) := by
  have hgraph : configurationGraph (sampledGraphColors G y hyIcc π) = G.comap π := by
    ext i j
    change CappedColor.adjacency
      (pairColor (sampledGraphColors G y hyIcc π) i j) = 1 ↔ G.Adj (π i) (π j)
    rw [pairColor_sampledGraphColors G y hy hyIcc π i j,
      graphColor_adjacency]
    simp
  have hmatrix : chargeMatrix (sampledGraphColors G y hyIcc π) =
      (fun i j => y (π i) (π j)) := by
    funext i j
    rw [chargeMatrix, pairColor_sampledGraphColors G y hy hyIcc π i j,
      graphColor_charge G y hy hyIcc]
  rw [hgraph, hmatrix]
  exact WeightedGraph.dualFeasible_comap G π y hy
private theorem graphModel_cliqueLaw_ae {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (x : Fin k → Fin n × Ω) :
    ∀ᵐ c ∂cliqueLaw (graphModel μ G y hy hyIcc) x,
      c = sampledGraphColors G y hyIcc (fun i => (x i).1) := by
  change ∀ᵐ c ∂Measure.pi (fun e : CliquePair k =>
      Measure.dirac (sampledGraphColors G y hyIcc (fun i => (x i).1) e)),
    c = sampledGraphColors G y hyIcc (fun i => (x i).1)
  have h := Measure.ae_eq_pi
    (μ := fun e : CliquePair k =>
      Measure.dirac (sampledGraphColors G y hyIcc (fun i => (x i).1) e))
    (f := fun _ => id)
    (f' := fun e _ => sampledGraphColors G y hyIcc (fun i => (x i).1) e)
    (fun _ => ae_eq_dirac (fun c : CappedColor => c))
  filter_upwards [h] with c hc
  exact hc
private theorem graphModel_feasible {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Fin n × Ω)) (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) (r : ℕ) :
    Feasible r (graphModel μ G y hy hyIcc) := by
  intro k _ _
  filter_upwards with x
  filter_upwards [graphModel_cliqueLaw_ae μ G y hy hyIcc x] with c hc
  subst c
  exact violation_eq_zero_of_configuration_dualFeasible _
    (sampledGraphColors_dualFeasible G y hy hyIcc (fun i => (x i).1))
private theorem integral_labelProduct {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 0 < n)
    (f : Fin n × Fin n → ℝ) :
    (∫ p : (Fin n × Ω) × (Fin n × Ω), f (p.1.1, p.2.1)
      ∂((labelMeasure n).prod μ).prod ((labelMeasure n).prod μ)) =
      (∑ i : Fin n, ∑ j : Fin n, f (i, j)) / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  let ν : Measure (Fin n × Ω) := (labelMeasure n).prod μ
  have hfst : MeasurePreserving (fun p : Fin n × Ω => p.1) ν (labelMeasure n) :=
    measurePreserving_fst
  have hpair := hfst.prod hfst
  have hf : StronglyMeasurable f := (measurable_of_finite f).stronglyMeasurable
  have he := integral_map_of_stronglyMeasurable (μ := ν.prod ν) hpair.measurable hf
  rw [hpair.map_eq] at he
  exact he.symm.trans (integral_labelPair hn f)
private theorem graphModel_density {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : SimpleGraph (Fin n))
    (hn : 0 < n) (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) :
    density (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
      (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 := by
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0) / 2 =
      (G.edgeSet.ncard : ℝ) := by
    simpa [WeightedGraph.objective, WeightedGraph.adjacencyMatrix] using
      WeightedGraph.adjacency_objective G
  calc
    density (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
        ((∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0) /
          (n : ℝ) ^ 2) / 2 := by
      unfold density
      simp_rw [graphModel_moment, graphColor_adjacency]
      exact congrArg (fun z : ℝ => z / 2)
        (integral_labelProduct (Ω := Ω) (μ := μ) hn
          (fun p : Fin n × Fin n => if G.Adj p.1 p.2 then 1 else 0))
    _ = (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 := by
      rw [← hsum]
      ring
private theorem graphModel_objective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : SimpleGraph (Fin n))
    (hn : 0 < n) (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) :
    objective (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
      WeightedGraph.objective (fun _ => 1) y / (n : ℝ) ^ 2 := by
  calc
    objective (graphModel ((labelMeasure n).prod μ) G y hy hyIcc) =
        ((∑ i : Fin n, ∑ j : Fin n, y i j) / (n : ℝ) ^ 2) / 2 := by
      unfold objective
      simp_rw [graphModel_moment, graphColor_charge G y hy hyIcc]
      exact congrArg (fun z : ℝ => z / 2)
        (integral_labelProduct (Ω := Ω) (μ := μ) hn
          (fun p : Fin n × Fin n => y p.1 p.2))
    _ = WeightedGraph.objective (fun _ => 1) y / (n : ℝ) ^ 2 := by
      simp [WeightedGraph.objective]
      ring
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem exists_fullyFeasible_realization (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (y : Fin n → Fin n → ℝ) (hy : WeightedGraph.DualFeasible G y)
    (hyIcc : ∀ i j, y i j ∈ Icc (-3 : ℝ) 1) :
    ∃ W : Model Ω μ, (∀ r, Feasible r W) ∧
      density W = (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 ∧
      objective W = WeightedGraph.objective (fun _ => 1) y / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsProbabilityMeasure (labelMeasure n) := by unfold labelMeasure; infer_instance
  let ν : Measure (Fin n × Ω) := (labelMeasure n).prod μ
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have : NullSingletonClass ν := by dsimp [ν]; infer_instance
  obtain ⟨h, hh⟩ := exists_measurePreserving (μ := μ) (ν := ν)
  let W₀ : Model (Fin n × Ω) ν := graphModel ν G y hy hyIcc
  let W : Model Ω μ := W₀.pullback h hh
  refine ⟨W, ?_, ?_, ?_⟩
  · intro r
    exact feasible_pullback W₀ (graphModel_feasible ν G y hy hyIcc r) h hh
  · exact (density_pullback W₀ h hh).trans
      (graphModel_density (μ := μ) G hn y hy hyIcc)
  · exact (objective_pullback W₀ h hh).trans
      (graphModel_objective (μ := μ) G hn y hy hyIcc)
end Erdos1017.CappedModel
end
end
-- CappedLowerComparison
section
noncomputable section
namespace Erdos1017.CappedModel
open MeasureTheory Set
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem finite_fractional_value_le_capValue {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 0 < n) (r : ℕ) (d : ℝ) (hd : d ∈ Icc 0 (1 / 2)) :
    FractionalGraph.value G / (n : ℝ) ^ 2 -
      3 * |(G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 - d| ≤ capValue Ω μ r d := by
  obtain ⟨M, _, hdM, hoM, hM⟩ := exists_fixedMeasureMaximizer (μ := μ) r d hd
  obtain ⟨y, hy, hyIcc, hopt⟩ := FractionalGraph.exists_bounded_dual G
  obtain ⟨U, hU, hdenU, hobjU⟩ :=
    exists_fullyFeasible_realization (Ω := Ω) (μ := μ) G hn y hy hyIcc
  obtain ⟨R, hR, hdR, hcostR⟩ := exists_density_restoration U (hU r) d hd
  have hRle : objective R ≤ objective M := hM.2 R hR (hdR.trans hdM.symm)
  calc
    FractionalGraph.value G / (n : ℝ) ^ 2 -
        3 * |(G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 - d| =
      objective U - 3 * |density U - d| := by rw [hdenU, hobjU, hopt]
    _ ≤ objective R := hcostR
    _ ≤ objective M := hRle
    _ = capValue Ω μ r d := hoM
theorem densityLimit_le_capValue (r : ℕ) (d : ℝ) (hd : d ∈ Icc 0 (1 / 2)) :
    FractionalGraph.densityLimit d ≤ capValue Ω μ r d := by
  obtain ⟨M, _, hdM, hoM, hM⟩ := exists_fixedMeasureMaximizer (μ := μ) r d hd
  have hnonneg : 0 ≤ capValue Ω μ r d := by
    obtain ⟨Z, hZ, hdZ, hoZ⟩ := exists_zeroCharge_competitor (μ := μ) r d hd
    have hZle := hM.2 Z hZ (hdZ.trans hdM.symm)
    rw [hoZ, hoM] at hZle
    exact hZle
  unfold FractionalGraph.densityLimit
  apply csSup_le (FractionalGraph.densityCandidates_nonempty d)
  rintro c (rfl | ⟨N, G, rfl⟩)
  · exact hnonneg
  · exact finite_fractional_value_le_capValue (μ := μ) G (Nat.succ_pos N) r d hd
end Erdos1017.CappedModel
end
end
