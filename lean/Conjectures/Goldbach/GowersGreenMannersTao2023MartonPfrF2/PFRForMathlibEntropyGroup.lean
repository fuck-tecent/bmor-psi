import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibEntropyBasic
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibEntropyKernelGroup

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/ForMathlib/Entropy/Group.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory

universe uΩ uS uT uU
variable {Ω : Type uΩ} {G : Type uS} {T : Type uT} {U : Type uU} [mΩ : MeasurableSpace Ω]
  [Countable G] [Countable T] [Countable U]
  [hG : MeasurableSpace G] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSingletonClass G] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
  [Group G] {X Y : Ω → G} {μ : Measure Ω}

namespace ProbabilityTheory
section entropy

@[simp]
lemma entropy_mul_const (hX : Measurable X) (c : G) :
    (ProbabilityTheory.entropy (X * fun _ ↦ c) μ) = (ProbabilityTheory.entropy X μ) := by
  apply entropy_comp_of_injective μ hX _ <| mul_left_injective c

variable [AddGroup G] in
omit [Group G] in
@[simp]
lemma entropy_add_const (hX : Measurable X) (c : G) :
    (ProbabilityTheory.entropy (X + fun _ ↦ c) μ) = (ProbabilityTheory.entropy X μ) := by
  apply entropy_comp_of_injective μ hX _ <| add_left_injective c

lemma entropy_mul_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (X * Y))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.mulLeft ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _

variable [AddGroup G] in
omit [Group G] in
lemma entropy_add_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (X + Y))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.addLeft ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _

lemma entropy_mul_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (Y * X))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.mulRight ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _

variable [AddGroup G] in
omit [Group G] in
lemma entropy_add_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (Y + X))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.addRight ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _

lemma entropy_mul_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (Y * X) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hY.mul hX) hY _).trans <| (entropy_mul_right hY hX _).trans <| entropy_comm hY hX _

variable [AddGroup G] in
omit [Group G] in
lemma entropy_add_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (Y + X) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hY.add hX) hY _).trans <| (entropy_add_right hY hX _).trans <| entropy_comm hY hX _

lemma entropy_mul_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (X * Y) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hX.mul hY) hY _).trans <| (entropy_mul_right' hY hX _).trans <|
    entropy_comm hY hX _

variable [AddGroup G] in
omit [Group G] in
lemma entropy_add_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (X + Y) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hX.add hY) hY _).trans <| (entropy_add_right' hY hX _).trans <|
    entropy_comm hY hX _

lemma entropy_inv_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (Y⁻¹))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodCongr (Equiv.inv _) ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

variable [AddGroup G] in
omit [Group G] in
lemma entropy_neg_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X ((-Y)))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodCongr (Equiv.neg _) ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

lemma entropy_inv_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (X⁻¹) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.inv _).prodCongr (Equiv.refl _) ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

variable [AddGroup G] in
omit [Group G] in
lemma entropy_neg_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair ((-X)) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.neg _).prodCongr (Equiv.refl _) ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

lemma entropy_div_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (X / Y))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.divLeft ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (X - Y))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.subLeft ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

lemma entropy_div_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (Y / X))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.divRight ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair X (Y - X))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.subRight ∘ (pfrRandomPair X Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

lemma entropy_div_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (Y / X) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hY.div hX) hY _).trans <| (entropy_div_right hY hX _).trans <| entropy_comm hY hX _

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (Y - X) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hY.sub hX) hY _).trans <| (entropy_sub_right hY hX _).trans <| entropy_comm hY hX _

lemma entropy_div_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (X / Y) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hX.div hY) hY _).trans <| (entropy_div_right' hY hX _).trans <|
    entropy_comm hY hX _

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((pfrRandomPair (X - Y) Y)) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) :=
  (entropy_comm (hX.sub hY) hY _).trans <| (entropy_sub_right' hY hX _).trans <|
    entropy_comm hY hX _

lemma entropy_inv (hX : Measurable X) : (ProbabilityTheory.entropy (X⁻¹) μ) = (ProbabilityTheory.entropy X μ) :=
  entropy_comp_of_injective μ hX (·⁻¹) inv_injective

variable [AddGroup G] in
omit [Group G] in
lemma entropy_neg (hX : Measurable X) : (ProbabilityTheory.entropy ((-X)) μ) = (ProbabilityTheory.entropy X μ) :=
  entropy_comp_of_injective μ hX (- ·) neg_injective

lemma entropy_div_comm {Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy (X / Y) μ) = (ProbabilityTheory.entropy (Y / X) μ) := by rw [← inv_div]; exact entropy_inv (hY.div hX)

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_comm {Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy (X - Y) μ) = (ProbabilityTheory.entropy (Y - X) μ) := by rw [← neg_sub]; exact entropy_neg (hY.sub hX)

lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_div [FiniteRange X] [FiniteRange Y]
    {Z : Ω → T} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsProbabilityMeasure μ] [FiniteRange Z] :
    (max (ProbabilityTheory.condEntropy X Z μ) (ProbabilityTheory.condEntropy Y Z μ)) - (ProbabilityTheory.condMutualInfo X Y Z μ) ≤ (ProbabilityTheory.condEntropy (X / Y) Z μ) := by
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy ?_ hZ]
  swap ; · exact hX.div hY
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm, max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_div _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  rw [Kernel.entropy_div_comm]
  have h := condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 / x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl

variable [AddGroup G] in
omit [Group G] in
lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_sub [FiniteRange X] [FiniteRange Y]
    {Z : Ω → T} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsProbabilityMeasure μ] [FiniteRange Z] :
    (max (ProbabilityTheory.condEntropy X Z μ) (ProbabilityTheory.condEntropy Y Z μ)) - (ProbabilityTheory.condMutualInfo X Y Z μ) ≤ (ProbabilityTheory.condEntropy (X - Y) Z μ) := by
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy ?_ hZ]
  swap ; · exact hX.sub hY
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm, max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_sub _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  rw [Kernel.entropy_sub_comm]
  have h := condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 - x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl

end entropy

section condEntropy
variable [IsFiniteMeasure μ] [FiniteRange Y]

lemma condEntropy_mul_left (hX : Measurable X) (hY : Measurable Y) :
     (ProbabilityTheory.condEntropy (Y * X) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y * x) mul_right_injective

variable [AddGroup G] in
omit [Group G] in
lemma condEntropy_add_left (hX : Measurable X) (hY : Measurable Y) :
     (ProbabilityTheory.condEntropy (Y + X) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y + x) add_right_injective

lemma condEntropy_mul_right (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (X * Y) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x * y) mul_left_injective

variable [AddGroup G] in
omit [Group G] in
lemma condEntropy_add_right (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (X + Y) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x + y) add_left_injective

lemma condEntropy_div_left (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (Y / X) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y / x) fun _ ↦ div_right_injective

variable [AddGroup G] in
omit [Group G] in
lemma condEntropy_sub_left (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (Y - X) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y - x) fun _ ↦ sub_right_injective

lemma condEntropy_div_right (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (X / Y) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x / y) fun _ ↦ div_left_injective

variable [AddGroup G] in
omit [Group G] in
lemma condEntropy_sub_right (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (X - Y) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x - y) fun _ ↦ sub_left_injective

end condEntropy

section mutualInfo

variable [FiniteRange X] [FiniteRange Y]

lemma mutualInfo_mul_right (hX : Measurable X) (hY : Measurable Y) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IndepFun X Y μ) :
    (ProbabilityTheory.mutualInfo X (X * Y) μ) = (ProbabilityTheory.entropy (X * Y) μ) - (ProbabilityTheory.entropy Y μ) := by
  rw [mutualInfo_def, entropy_mul_right hX hY, h.entropy_pair_eq_add hX hY]
  abel

variable [AddGroup G] in
omit [Group G] in
lemma mutualInfo_add_right (hX : Measurable X) (hY : Measurable Y) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IndepFun X Y μ) :
    (ProbabilityTheory.mutualInfo X (X + Y) μ) = (ProbabilityTheory.entropy (X + Y) μ) - (ProbabilityTheory.entropy Y μ) := by
  rw [mutualInfo_def, entropy_add_right hX hY, h.entropy_pair_eq_add hX hY]
  abel

end mutualInfo

section IsProbabilityMeasure
variable [IsProbabilityMeasure μ] {Y : Ω → G} [FiniteRange X] [FiniteRange Y]

lemma entropy_sub_mutualInfo_le_entropy_mul (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X * Y) μ) := by
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_mul_right hX hY]
  exact condEntropy_le_entropy _ (hX.mul hY) hY

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_mutualInfo_le_entropy_add (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_add_right hX hY]
  exact condEntropy_le_entropy _ (hX.add hY) hY

lemma entropy_sub_mutualInfo_le_entropy_mul' (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X * Y) μ) := by
  rw [entropy_sub_mutualInfo_eq_condEntropy' hX hY, ← condEntropy_mul_left hY hX]
  exact condEntropy_le_entropy _ (hX.mul hY) hX

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_mutualInfo_le_entropy_add' (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  rw [entropy_sub_mutualInfo_eq_condEntropy' hX hY, ← condEntropy_add_left hY hX]
  exact condEntropy_le_entropy _ (hX.add hY) hX

lemma entropy_sub_mutualInfo_le_entropy_div (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X / Y) μ) := by
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_div_right hX hY]
  exact condEntropy_le_entropy _ (hX.div hY) hY

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_mutualInfo_le_entropy_sub (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_sub_right hX hY]
  exact condEntropy_le_entropy _ (hX.sub hY) hY

lemma entropy_sub_mutualInfo_le_entropy_div' (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X / Y) μ) := by
  rw [mutualInfo_comm hX hY, entropy_sub_mutualInfo_eq_condEntropy hY hX,
    ← condEntropy_div_left hY hX]
  exact condEntropy_le_entropy _ (hX.div hY) hX

variable [AddGroup G] in
omit [Group G] in
lemma entropy_sub_mutualInfo_le_entropy_sub' (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  rw [mutualInfo_comm hX hY, entropy_sub_mutualInfo_eq_condEntropy hY hX,
    ← condEntropy_sub_left hY hX]
  exact condEntropy_le_entropy _ (hX.sub hY) hX

lemma max_entropy_sub_mutualInfo_le_entropy_mul (hX : Measurable X) (hY : Measurable Y) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X * Y) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_mul hX hY, entropy_sub_mutualInfo_le_entropy_mul' hX hY⟩

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_sub_mutualInfo_le_entropy_add (hX : Measurable X) (hY : Measurable Y) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_add hX hY, entropy_sub_mutualInfo_le_entropy_add' hX hY⟩

lemma max_entropy_sub_mutualInfo_le_entropy_div (hX : Measurable X) (hY : Measurable Y) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X / Y) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_div hX hY, entropy_sub_mutualInfo_le_entropy_div' hX hY⟩

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_sub_mutualInfo_le_entropy_sub (hX : Measurable X) (hY : Measurable Y) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_sub hX hY, entropy_sub_mutualInfo_le_entropy_sub' hX hY⟩

lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_mul {Z : Ω → T} [FiniteRange Z]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    max (ProbabilityTheory.condEntropy X Z μ) (ProbabilityTheory.condEntropy Y Z μ) - (ProbabilityTheory.condMutualInfo X Y Z μ) ≤ (ProbabilityTheory.condEntropy (X * Y) Z μ) := by
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy (show Measurable (X * Y) from hX.mul hY) hZ]
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm,
    max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_mul' _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  have h := condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 * x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl

variable [AddGroup G] in
omit [Group G] in
lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_add {Z : Ω → T} [FiniteRange Z]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    max (ProbabilityTheory.condEntropy X Z μ) (ProbabilityTheory.condEntropy Y Z μ) - (ProbabilityTheory.condMutualInfo X Y Z μ) ≤ (ProbabilityTheory.condEntropy (X + Y) Z μ) := by
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy (show Measurable (X + Y) from hX.add hY) hZ]
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm,
    max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_add' _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  have h := condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 + x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl

lemma max_entropy_le_entropy_mul (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) ≤ (ProbabilityTheory.entropy (X * Y) μ) := by
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_mul hX hY (μ := μ)

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_le_entropy_add (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_add hX hY (μ := μ)

lemma max_entropy_le_entropy_div (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) ≤ (ProbabilityTheory.entropy (X / Y) μ) := by
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_div hX hY (μ := μ)

variable [AddGroup G] in
omit [Group G] in
lemma max_entropy_le_entropy_sub (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_sub hX hY (μ := μ)

lemma max_entropy_le_entropy_prod {G : Type*} [Countable G] [hG : MeasurableSpace G]
    [MeasurableSingletonClass G] [CommGroup G] [MeasurableMul₂ G]
    {I : Type*} {s : Finset I} {i₀ : I} (hi₀ : i₀ ∈ s) {X : I → Ω → G} [∀ i, FiniteRange (X i)]
    (hX : (i : I) → Measurable (X i)) (h_indep : iIndepFun X μ) :
    (ProbabilityTheory.entropy (X i₀) μ) ≤ (ProbabilityTheory.entropy (∏ i ∈ s, X i) μ) := by
  have hs : s.Nonempty := ⟨i₀, hi₀⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp_all
  | cons j s Hnot _ Hind =>
  rw [Finset.prod_cons]
  rcases Finset.mem_cons.mp hi₀ with rfl | hi₀
  · calc
      _ ≤ max (ProbabilityTheory.entropy (X i₀) μ) (ProbabilityTheory.entropy (∏ i ∈ s, X i) μ) := le_max_left _ _
      _ ≤ (ProbabilityTheory.entropy (X i₀ * ∏ i ∈ s, X i) μ) := by
        refine max_entropy_le_entropy_mul (hX i₀) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetProd_of_notMem h_indep hX Hnot |>.symm
  · calc
      _ ≤ (ProbabilityTheory.entropy (∏ i ∈ s, X i) μ) := Hind hi₀
      _ ≤ max (ProbabilityTheory.entropy (X j) μ) (ProbabilityTheory.entropy (∏ i ∈ s, X i) μ) := le_max_right _ _
      _ ≤ (ProbabilityTheory.entropy (X j * ∏ x ∈ s, X x) μ) := by
        refine max_entropy_le_entropy_mul (hX j) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetProd_of_notMem h_indep hX Hnot |>.symm

lemma max_entropy_le_entropy_sum {G : Type*} [Countable G] [hG : MeasurableSpace G]
    [MeasurableSingletonClass G] [AddCommGroup G] [MeasurableAdd₂ G]
    {I : Type*} {s : Finset I} {i₀ : I} (hi₀ : i₀ ∈ s) {X : I → Ω → G} [∀ i, FiniteRange (X i)]
    (hX : (i : I) → Measurable (X i)) (h_indep : iIndepFun X μ) :
    (ProbabilityTheory.entropy (X i₀) μ) ≤ (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := by
  have hs : s.Nonempty := ⟨i₀, hi₀⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp_all
  | cons j s Hnot _ Hind =>
  rw [Finset.sum_cons]
  rcases Finset.mem_cons.mp hi₀ with rfl | hi₀
  · calc
      _ ≤ max (ProbabilityTheory.entropy (X i₀) μ) (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := le_max_left _ _
      _ ≤ (ProbabilityTheory.entropy (X i₀ + ∑ i ∈ s, X i) μ) := by
        refine max_entropy_le_entropy_add (hX i₀) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetSum_of_notMem h_indep hX Hnot |>.symm
  · calc
      _ ≤ (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := Hind hi₀
      _ ≤ max (ProbabilityTheory.entropy (X j) μ) (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := le_max_right _ _
      _ ≤ (ProbabilityTheory.entropy (X j + ∑ x ∈ s, X x) μ) := by
        refine max_entropy_le_entropy_add (hX j) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetSum_of_notMem h_indep hX Hnot |>.symm

end IsProbabilityMeasure
end ProbabilityTheory
