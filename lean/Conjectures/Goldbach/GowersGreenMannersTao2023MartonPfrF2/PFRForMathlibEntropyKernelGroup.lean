import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibEntropyKernelMutualInfo
import Mathlib.MeasureTheory.Group.Arithmetic

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/ForMathlib/Entropy/Kernel/Group.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open MeasureTheory ProbabilityTheory

variable {Ω Ω' Ω'' Ω''' G T : Type*}
  [MeasurableSpace T]
  [MeasurableSpace G] [MeasurableSingletonClass G] [Group G] [Countable G]
  {κ : Kernel T G} {μ : Measure T}

@[simp]
lemma measureEntropy_inv (μ : Measure G) : (ProbabilityTheory.measureEntropy (μ.map (·⁻¹))) = (ProbabilityTheory.measureEntropy μ) :=
  measureEntropy_map_of_injective μ _ measurable_inv inv_injective

variable [AddGroup G] in
omit [Group G] in
@[simp]
lemma measureEntropy_neg (μ : Measure G) : (ProbabilityTheory.measureEntropy (μ.map (- ·))) = (ProbabilityTheory.measureEntropy μ) :=
  measureEntropy_map_of_injective μ _ measurable_neg neg_injective

lemma measureEntropy_div_comm (μ : Measure (G × G)) :
    (ProbabilityTheory.measureEntropy (μ.map fun p ↦ p.1 / p.2)) = (ProbabilityTheory.measureEntropy (μ.map fun p ↦ p.2 / p.1)) := by
  rw [← measureEntropy_inv, Measure.map_map measurable_inv measurable_div]
  congr with x
  simp

variable [AddGroup G] in
omit [Group G] in
lemma measureEntropy_sub_comm (μ : Measure (G × G)) :
    (ProbabilityTheory.measureEntropy (μ.map fun p ↦ p.1 - p.2)) = (ProbabilityTheory.measureEntropy (μ.map fun p ↦ p.2 - p.1)) := by
  rw [← measureEntropy_neg, Measure.map_map measurable_neg measurable_sub]
  congr with x
  simp

namespace ProbabilityTheory.Kernel

lemma entropy_inv (κ : Kernel T G) (μ : Measure T) : (ProbabilityTheory.Kernel.entropy (map κ (·⁻¹)) μ) = (ProbabilityTheory.Kernel.entropy κ μ) :=
  entropy_map_of_injective κ μ inv_injective measurable_inv

variable [AddGroup G] in
omit [Group G] in
lemma entropy_neg (κ : Kernel T G) (μ : Measure T) : (ProbabilityTheory.Kernel.entropy (map κ (- ·)) μ) = (ProbabilityTheory.Kernel.entropy κ μ) :=
  entropy_map_of_injective κ μ neg_injective measurable_neg

lemma entropy_div_comm (κ : Kernel T (G × G)) (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 / p.2)) μ)
      = (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 / p.1)) μ) := by
  rw [← entropy_inv, Kernel.map_map _ (by fun_prop) (by fun_prop)]
  congr with x
  simp

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_comm (κ : Kernel T (G × G)) (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ)
      = (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 - p.1)) μ) := by
  rw [← entropy_neg, Kernel.map_map _ (by fun_prop) (by fun_prop)]
  congr with x
  simp

variable [Countable T] [MeasurableSingletonClass T]

lemma entropy_snd_sub_mutualInfo_le_entropy_map_mul
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 * p.2)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ mul_right_injective hκ

variable [AddGroup G] in
omit [Group G] in
lemma entropy_snd_sub_mutualInfo_le_entropy_map_add
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 + p.2)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ add_right_injective hκ

lemma entropy_snd_sub_mutualInfo_le_entropy_map_mul'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 * p.1)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ mul_left_injective hκ

variable [AddGroup G] in
omit [Group G] in
lemma entropy_snd_sub_mutualInfo_le_entropy_map_add'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 + p.1)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ add_left_injective hκ

lemma entropy_fst_sub_mutualInfo_le_entropy_map_mul
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 * p.2)) μ) := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_mul' (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.2 * p.1) ∘ Prod.swap = (fun p ↦ p.1 * p.2) := rfl
    simp_rw [this]

variable [AddGroup G] in
omit [Group G] in
lemma entropy_fst_sub_mutualInfo_le_entropy_map_add
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 + p.2)) μ) := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_add' (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.2 + p.1) ∘ Prod.swap = (fun p ↦ p.1 + p.2) := rfl
    simp_rw [this]

lemma entropy_fst_sub_mutualInfo_le_entropy_map_mul'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 * p.1)) μ) := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_mul (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.1 * p.2) ∘ Prod.swap = (fun p ↦ p.2 * p.1) := rfl
    simp_rw [this]

variable [AddGroup G] in
omit [Group G] in
lemma entropy_fst_sub_mutualInfo_le_entropy_map_add'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 + p.1)) μ) := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_add (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.1 + p.2) ∘ Prod.swap = (fun p ↦ p.2 + p.1) := rfl
    simp_rw [this]

lemma entropy_snd_sub_mutualInfo_le_entropy_map_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 / p.2)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ (fun _ ↦ div_right_injective) hκ

variable [AddGroup G] in
omit [Group G] in
lemma entropy_snd_sub_mutualInfo_le_entropy_map_sub
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ (fun _ ↦ sub_right_injective) hκ

lemma entropy_fst_sub_mutualInfo_le_entropy_map_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 / p.2)) μ) := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_div (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.1 / p.2) ∘ Prod.swap = (fun p ↦ p.2 / p.1) := rfl
    simp_rw [this]
    rw [← entropy_div_comm]

variable [AddGroup G] in
omit [Group G] in
lemma entropy_fst_sub_mutualInfo_le_entropy_map_sub
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ) := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_sub (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.1 - p.2) ∘ Prod.swap = (fun p ↦ p.2 - p.1) := rfl
    simp_rw [this]
    rw [← entropy_sub_comm]

lemma max_entropy_sub_mutualInfo_le_entropy_mul
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 * p.2)) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_mul _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_mul _ _ hκ⟩

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_sub_mutualInfo_le_entropy_add
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 + p.2)) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_add _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_add _ _ hκ⟩

lemma max_entropy_sub_mutualInfo_le_entropy_mul'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 * p.1)) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_mul' _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_mul' _ _ hκ⟩

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_sub_mutualInfo_le_entropy_add'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 + p.1)) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_add' _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_add' _ _ hκ⟩

lemma max_entropy_sub_mutualInfo_le_entropy_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 / p.2)) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_div _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_div _ _ hκ⟩

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_sub_mutualInfo_le_entropy_sub
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_sub _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_sub _ _ hκ⟩

lemma max_entropy_le_entropy_mul_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 * p.2)) μ) := by
  calc max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ))
    = max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) - (ProbabilityTheory.Kernel.mutualInfo (κ ×ₖ η) μ) := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 * p.2)) μ) := by
        convert max_entropy_sub_mutualInfo_le_entropy_mul (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_le_entropy_add_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 + p.2)) μ) := by
  calc max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ))
    = max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) - (ProbabilityTheory.Kernel.mutualInfo (κ ×ₖ η) μ) := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 + p.2)) μ) := by
        convert max_entropy_sub_mutualInfo_le_entropy_add (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp

lemma max_entropy_le_entropy_div_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 / p.2)) μ) := by
  calc max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ))
    = max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) - (ProbabilityTheory.Kernel.mutualInfo (κ ×ₖ η) μ) := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 / p.2)) μ) := by
        convert max_entropy_sub_mutualInfo_le_entropy_div (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_le_entropy_sub_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 - p.2)) μ) := by
  calc max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ))
    = max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) - (ProbabilityTheory.Kernel.mutualInfo (κ ×ₖ η) μ) := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 - p.2)) μ) := by
        convert max_entropy_sub_mutualInfo_le_entropy_sub (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp

end ProbabilityTheory.Kernel
