import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportShiftedAssembly

open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace DavenportMomentRecombination
open DavenportFourierShift (phase phase_add phase_continuous corrected_window_product)
open DavenportMomentBDG (boxVolume)
open DavenportShiftedAssembly
noncomputable section

def shiftInput (α : Fin 4 → ℝ) (x : ℤ) : ℝ := ∑ j : Fin 4, α j*(x:ℝ)^(j.val+1)

def gammaVolume : Measure ((Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
  (boxVolume 10).prod (boxVolume 10)

def kernelWeight (P : ℕ) (η : (Fin 10 → ℝ) × (Fin 10 → ℝ)) : ℂ :=
  (∏ i, DavenportCompletionL1.kernel P (η.1 i)) *
    (∏ i, DavenportCompletionL1.kernel P (η.2 i))

private theorem shiftedWave_Icc (P : ℕ) (v : ℤ) (γ : ℝ) (α : Fin 4 → ℝ) :
    shiftedWave P v γ α =
    ∑ x ∈ Finset.Icc 1 P, phase (shiftInput α ((x:ℤ)-v)+γ*(((x:ℤ)-v:ℤ):ℝ)) := by
  let f (x : ℕ) := phase (shiftInput α ((x:ℤ)-v)+γ*(((x:ℤ)-v:ℤ):ℝ))
  have hI : Finset.Icc 1 P = Finset.Ico 1 (P+1) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  change shiftedWave P v γ α = ∑ x ∈ Finset.Icc 1 P, f x
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right, ← Fin.sum_univ_eq_sum_range]
  unfold shiftedWave
  apply Finset.sum_congr rfl
  intro x _
  unfold f shiftInput
  rw [add_comm 1 x.val, add_comm]
  push_cast
  rfl

private theorem phase_conj (t : ℝ) : (starRingEnd ℂ) (phase t) = phase (-t) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem conj_neg_shiftedWave_Icc (P : ℕ) (v : ℤ) (γ : ℝ) (α : Fin 4 → ℝ) :
    (starRingEnd ℂ) (shiftedWave P v (-γ) α) =
    ∑ x ∈ Finset.Icc 1 P, phase (-shiftInput α ((x:ℤ)-v)+γ*(((x:ℤ)-v:ℤ):ℝ)) := by
  rw [shiftedWave_Icc, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [phase_conj]
  congr 1
  ring

/-- Complete all twenty factors of the unshifted quartic moment at a fixed
coefficient vector, keeping the Fourier completion weights explicitly. -/
theorem product_completion_eq (P v : ℕ) (hv : v ≤ P) (α : Fin 4 → ℝ) :
    shiftedProduct (s := 10) P 0 (fun _ => 0) (fun _ => 0) α =
    ∫ η, shiftedProduct (2*P) (v:ℤ) η.1 (fun i => -η.2 i) α * kernelWeight P η ∂gammaVolume := by
  let : SigmaFinite unitMeasure := by unfold unitMeasure; infer_instance
  let : IsFiniteMeasure (boxVolume 10) := by unfold boxVolume; infer_instance
  let B (γ : Fin 10 → ℝ) :=
    ∏ i, shiftedWave (2*P) (v:ℤ) (γ i) α * DavenportCompletionL1.kernel P (γ i)
  let D (δ : Fin 10 → ℝ) :=
    ∏ i, (starRingEnd ℂ) (shiftedWave (2*P) (v:ℤ) (-δ i) α) *
      DavenportCompletionL1.kernel P (δ i)
  have onePos :
      (∫ t : ℝ, shiftedWave (2*P) (v:ℤ) t α * DavenportCompletionL1.kernel P t ∂unitMeasure) =
        shiftedWave P 0 0 α := by
    unfold unitMeasure
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simp_rw [shiftedWave_Icc]
    have he := DavenportFourierShift.corrected_window_completion P v hv (shiftInput α)
    simp only [sub_zero,zero_mul,add_zero]
    exact he
  have oneNeg :
      (∫ t : ℝ, (starRingEnd ℂ) (shiftedWave (2*P) (v:ℤ) (-t) α) *
        DavenportCompletionL1.kernel P t ∂unitMeasure) =
        (starRingEnd ℂ) (shiftedWave P 0 0 α) := by
    unfold unitMeasure
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h0 := conj_neg_shiftedWave_Icc P 0 0 α
    simp only [sub_zero,neg_zero,zero_mul,add_zero] at h0
    rw [h0]
    simp_rw [conj_neg_shiftedWave_Icc]
    exact DavenportFourierShift.corrected_window_completion P v hv (fun z => -shiftInput α z)
  have hB : (∫ γ, B γ ∂boxVolume 10) =
    ∏ i : Fin 10, shiftedWave P 0 0 α := by
    unfold B
    rw [show boxVolume 10 = Measure.pi (fun _ : Fin 10 => unitMeasure) by rfl]
    rw [integral_fin_nat_prod_eq_prod
      (μ := fun _ : Fin 10 => unitMeasure)
      (fun (_ : Fin 10) (t : ℝ) => shiftedWave (2*P) (v:ℤ) t α * DavenportCompletionL1.kernel P t)]
    simp_rw [onePos]
  have hD : (∫ δ, D δ ∂boxVolume 10) =
    ∏ i : Fin 10, (starRingEnd ℂ) (shiftedWave P 0 0 α) := by
    unfold D
    rw [show boxVolume 10 = Measure.pi (fun _ : Fin 10 => unitMeasure) by rfl]
    rw [integral_fin_nat_prod_eq_prod
      (μ := fun _ : Fin 10 => unitMeasure) (fun (_ : Fin 10) (t : ℝ) =>
        (starRingEnd ℂ) (shiftedWave (2*P) (v:ℤ) (-t) α) * DavenportCompletionL1.kernel P t)]
    simp_rw [oneNeg]
  change ((∏ i : Fin 10, shiftedWave P 0 0 α) *
         (∏ i : Fin 10, (starRingEnd ℂ) (shiftedWave P 0 0 α))) = _
  rw [← hB, ← hD, ← integral_prod_mul (μ := boxVolume 10) (ν := boxVolume 10) B D]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun η => ?_
  change B η.1 * D η.2 = shiftedProduct (2*P) (v:ℤ) η.1 (fun i => -η.2 i) α * kernelWeight P η
  dsimp only [B, D, kernelWeight, shiftedProduct]
  simp only [Finset.prod_mul_distrib]
  ring

private theorem wave_phase_cont (P : ℕ) (v : ℤ) :
    Continuous (fun p : (Fin 4 → ℝ) × ℝ => shiftedWave P v p.2 p.1) := by
  unfold shiftedWave
  refine continuous_finsetSum _ fun x _ => phase_continuous.comp ?_
  let k : ℝ := ((x.val+1:ℕ):ℝ)-(v:ℝ)
  change Continuous (fun p : (Fin 4 → ℝ) × ℝ =>
    p.2*k+∑ j : Fin 4, p.1 j*k^(j.val+1))
  have H : Continuous (fun p : (Fin 4 → ℝ) × ℝ => ∑ j : Fin 4, p.1 j*k^(j.val+1)) :=
    continuous_finsetSum Finset.univ (fun j _ =>
      ((continuous_apply j).comp continuous_fst).mul continuous_const)
  exact (continuous_snd.mul continuous_const).add H

private theorem weight_cont (P : ℕ) : Continuous (kernelWeight P) := by
  unfold kernelWeight
  refine Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ (fun i _ =>
      (DavenportCompletionL1.continuous_kernel P).comp ((continuous_apply i).comp continuous_fst))
  · exact continuous_finsetProd _ (fun i _ =>
      (DavenportCompletionL1.continuous_kernel P).comp ((continuous_apply i).comp continuous_snd))

private theorem joint_envelope (P : ℕ) (v h : ℤ)
    (z : (Fin 4 → ℝ) × ((Fin 10 → ℝ) × (Fin 10 → ℝ))) :
    ‖shiftedProduct (2*P) v z.2.1 (fun i => -z.2.2 i) z.1 *
      kernelWeight P z.2 * phase (-(h:ℝ)*z.1 2)‖ ≤
        (((2*P:ℕ):ℝ)^10 * ((2*P:ℕ):ℝ)^10)*((P:ℝ)^10*(P:ℝ)^10) := by
  have ho (u : ℝ) : ‖phase u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have aw (t : ℝ) : ‖shiftedWave (2*P) v t z.1‖ ≤ (2*P:ℕ) := by
    unfold shiftedWave
    exact (norm_sum_le _ _).trans_eq (by simp [ho])
  have hw (t : Fin 10 → ℝ) : (∏ i, ‖shiftedWave (2*P) v (t i) z.1‖) ≤ ((2*P:ℕ):ℝ)^10 :=
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => aw (t i))).trans_eq (by simp)
  have hk (t : Fin 10 → ℝ) : (∏ i, ‖DavenportCompletionL1.kernel P (t i)‖) ≤ (P:ℝ)^10 :=
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      (fun i _ => DavenportCompletionL1.kernel_norm_le_card P (t i))).trans_eq (by simp)
  simp only [norm_mul, norm_prod, ho, mul_one, shiftedProduct, kernelWeight, Complex.norm_conj]
  exact mul_le_mul
    (mul_le_mul (hw z.2.1) (hw (fun i => -z.2.2 i))
      (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (by positivity))
    (mul_le_mul (hk z.2.1) (hk z.2.2)
      (Finset.prod_nonneg (fun i _ => norm_nonneg _)) (by positivity))
    (mul_nonneg (Finset.prod_nonneg (fun i _ => norm_nonneg _))
      (Finset.prod_nonneg (fun i _ => norm_nonneg _))) (by positivity)

private theorem joint_integrable (M : Set ℝ) (P : ℕ) (v h : ℤ) :
    Integrable
      (fun z : (Fin 4 → ℝ) × ((Fin 10 → ℝ) × (Fin 10 → ℝ)) =>
        shiftedProduct (2*P) v z.2.1 (fun i => -z.2.2 i) z.1 * kernelWeight P z.2 *
          phase (-(h:ℝ)*z.1 2))
      ((topMinor M).prod gammaVolume) := by
  let : IsFiniteMeasure (boxVolume 4) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure (topMinor M) := by unfold topMinor; infer_instance
  let : IsFiniteMeasure (boxVolume 10) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure gammaVolume := by unfold gammaVolume; infer_instance
  let T := (Fin 4 → ℝ) × ((Fin 10 → ℝ) × (Fin 10 → ℝ))
  have cA : Continuous (fun z : T => z.1) := continuous_fst
  have cG (i : Fin 10) : Continuous (fun z : T => z.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have cD (i : Fin 10) : Continuous (fun z : T => -z.2.2 i) :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).neg
  have hw (i : Fin 10) : Continuous (fun z : T => shiftedWave (2*P) v (z.2.1 i) z.1) := by
    let g (z : T) : (Fin 4 → ℝ) × ℝ := (z.1,z.2.1 i)
    have hg : Continuous g := cA.prodMk (cG i)
    have he : (fun z : T => shiftedWave (2*P) v (z.2.1 i) z.1) =
      (fun p : (Fin 4 → ℝ) × ℝ => shiftedWave (2*P) v p.2 p.1) ∘ g := by
      funext z
      rfl
    rw [he]
    exact (wave_phase_cont (2*P) v).comp hg
  have hδ (i : Fin 10) : Continuous (fun z : T => (starRingEnd ℂ)
      (shiftedWave (2*P) v (-z.2.2 i) z.1)) := by
    let g (z : T) : (Fin 4 → ℝ) × ℝ := (z.1,-z.2.2 i)
    have hg : Continuous g := cA.prodMk (cD i)
    have he : (fun z : T => (starRingEnd ℂ) (shiftedWave (2*P) v (-z.2.2 i) z.1)) =
      (starRingEnd ℂ) ∘ ((fun p : (Fin 4 → ℝ) × ℝ => shiftedWave (2*P) v p.2 p.1) ∘ g) := by
      funext z
      rfl
    rw [he]
    exact Complex.continuous_conj.comp ((wave_phase_cont (2*P) v).comp hg)
  have hj : Continuous (fun z : (Fin 4 → ℝ) × ((Fin 10 → ℝ) × (Fin 10 → ℝ)) =>
      shiftedProduct (2*P) v z.2.1 (fun i => -z.2.2 i) z.1) := by
    unfold shiftedProduct
    exact (continuous_finsetProd _ (fun i _ => hw i)).mul
      (continuous_finsetProd _ (fun i _ => hδ i))
  have hq : Continuous (fun z : (Fin 4 → ℝ) × ((Fin 10 → ℝ) × (Fin 10 → ℝ)) =>
      phase (-(h:ℝ)*z.1 2)) :=
    phase_continuous.comp (continuous_const.mul ((continuous_apply 2).comp continuous_fst))
  have hFull : Continuous (fun z : T => shiftedProduct (2*P) v z.2.1 (fun i => -z.2.2 i) z.1 *
      kernelWeight P z.2 * phase (-(h:ℝ)*z.1 2)) :=
    (hj.mul ((weight_cont P).comp continuous_snd)).mul hq
  exact Integrable.of_bound hFull.aestronglyMeasurable _
    (Filter.Eventually.of_forall (fun z => joint_envelope P v h z))

/-- Apply the completed-factor identity under the projected minor integral,
then swap the finite-measure integrals. -/
theorem projection_completion_eq (M : Set ℝ) (P v : ℕ) (hv : v ≤ P) (h : ℤ) :
    projectedIntegral (s := 10) M P 0 h 0 0 (fun _ => 0) (fun _ => 0) =
      ∫ η, projectedIntegral M (2*P) (v:ℤ) h 0 0 η.1 (fun i => -η.2 i) *
        kernelWeight P η ∂gammaVolume := by
  let : IsFiniteMeasure (boxVolume 4) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure (topMinor M) := by unfold topMinor; infer_instance
  let : IsFiniteMeasure (boxVolume 10) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure gammaVolume := by unfold gammaVolume; infer_instance
  let K (α : Fin 4 → ℝ) (η : (Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    shiftedProduct (2*P) (v:ℤ) η.1 (fun i => -η.2 i) α *
      kernelWeight P η * phase (-(h:ℝ)*α 2)
  calc
    _ = ∫ α : Fin 4 → ℝ, (∫ η, K α η ∂gammaVolume) ∂topMinor M := by
      unfold projectedIntegral
      simp only [Int.cast_zero, zero_mul, zero_sub, add_zero]
      simp_rw [product_completion_eq P v hv, K, integral_mul_const, neg_mul]
    _ = ∫ η, (∫ α, K α η ∂topMinor M) ∂gammaVolume :=
      integral_integral_swap (f := K) (joint_integrable M P (v:ℤ) h)
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun η => ?_
      unfold projectedIntegral
      simp only [Int.cast_zero, zero_mul, zero_sub, add_zero]
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun α => ?_
      simp only [K, neg_mul]
      exact mul_right_comm _ _ _

private theorem projected_weight_integrable (M : Set ℝ) (P v : ℕ) (h : ℤ) :
    Integrable (fun η : (Fin 10 → ℝ) × (Fin 10 → ℝ) =>
      projectedIntegral M (2*P) (v:ℤ) h 0 0 η.1 (fun i => -η.2 i) *
        kernelWeight P η) gammaVolume := by
  let : IsFiniteMeasure (boxVolume 4) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure (topMinor M) := by unfold topMinor; infer_instance
  let : IsFiniteMeasure (boxVolume 10) := by unfold boxVolume; infer_instance
  let : IsFiniteMeasure gammaVolume := by unfold gammaVolume; infer_instance
  apply (joint_integrable M P (v:ℤ) h).integral_prod_right.congr
  refine Filter.Eventually.of_forall fun η => ?_
  unfold projectedIntegral
  simp only [Int.cast_zero,zero_mul,zero_sub,add_zero,neg_mul]
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun α => ?_
  exact mul_right_comm _ _ _

theorem kernelWeight_L1_le {P : ℕ} (hP : 2 ≤ P) :
    (∫ η, ‖kernelWeight P η‖ ∂gammaVolume) ≤ (2*(1+Real.log P))^20 := by
  let : IsFiniteMeasure (boxVolume 10) := by unfold boxVolume; infer_instance
  let K (τ : Fin 10 → ℝ) := ‖∏ i, DavenportCompletionL1.kernel P (τ i)‖
  have hk : (∫ τ, K τ ∂boxVolume 10) =
      (∫ t : ℝ in (0:ℝ)..1, ‖DavenportCompletionL1.kernel P t‖)^10 :=
    DavenportFourierShift.completion_kernel_L1_product _
  have H := DavenportCompletionL1.integral_kernel_norm_le P hP
  have h₀ : 0 ≤ ∫ t : ℝ in (0:ℝ)..1, ‖DavenportCompletionL1.kernel P t‖ :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  calc
    _ = ∫ η, K η.1*K η.2 ∂gammaVolume := by simp [K,kernelWeight]
    _ = (∫ τ, K τ ∂boxVolume 10)*(∫ τ, K τ ∂boxVolume 10) := integral_prod_mul K K
    _ = (∫ t : ℝ in (0:ℝ)..1, ‖DavenportCompletionL1.kernel P t‖)^20 := by rw [hk, ← pow_add]
    _ ≤ _ := pow_le_pow_left₀ h₀ H _

/-- Quantitative completed minor moment with the cubic frequency removed. This
is the integrated version of the averaged projection-to-BDG bound. -/
theorem cubicOmitted_le_BDG {P : ℕ} (hP : 2 ≤ P) :
    ‖cubicOmittedIntegral (trueMinor P) P‖ ≤
      (1130*(P:ℝ)^(9/4:ℝ)*(1+Real.log P)*(DavenportMomentBDG.momentCount 4 10 (2*P):ℝ)) *
      (2*(1+Real.log P))^20 := by
  let M := trueMinor P
  let H := 10*P^3
  let S := Finset.Icc (-(H:ℤ)) (H:ℤ)
  let range := Finset.Icc 1 P
  let F (v : ℕ) (h : ℤ) (η : (Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    projectedIntegral M (2*P) (v:ℤ) h 0 0 η.1 (fun i => -η.2 i)
  let A (η : (Fin 10 → ℝ) × (Fin 10 → ℝ)) :=
    ((P:ℂ)⁻¹)*(∑ v ∈ range, ∑ h ∈ S, F v h η)
  let C : ℝ := 1130*(P:ℝ)^(9/4:ℝ)*(1+Real.log P)*(DavenportMomentBDG.momentCount 4 10 (2*P):ℝ)
  have hP0 : (P:ℂ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
  have hIn (v : ℕ) (h : ℤ) : Integrable (fun η => F v h η * kernelWeight P η) gammaVolume :=
    projected_weight_integrable M P v h
  have hOne (v : ℕ) (hv : v ∈ range) :
      cubicOmittedIntegral M P =
        ∫ η, (∑ h ∈ S, F v h η)*kernelWeight P η ∂gammaVolume := by
    rw [cubicOmitted_eq_projection_sum]
    have hv' : v ≤ P := (Finset.mem_Icc.mp hv).2
    simp_rw [projection_completion_eq M P v hv']
    rw [← integral_finsetSum S (fun h _ => hIn v h)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun η => ?_
    exact (Finset.sum_mul _ _ _).symm
  have hIdentity : cubicOmittedIntegral M P = ∫ η, A η*kernelWeight P η ∂gammaVolume := by
    calc
      _ = (P:ℂ)⁻¹*(∑ v ∈ range, cubicOmittedIntegral M P) := by
        simp [range,Nat.card_Icc,nsmul_eq_mul,hP0]
      _ = (P:ℂ)⁻¹*(∑ v ∈ range, ∫ η, (∑ h ∈ S, F v h η)*kernelWeight P η ∂gammaVolume) := by
        congr 1
        exact Finset.sum_congr rfl hOne
      _ = _ := by
        have hInt (v : ℕ) (_ : v ∈ range) : Integrable
            (fun η => (∑ h ∈ S, F v h η)*kernelWeight P η) gammaVolume := by
          simp_rw [Finset.sum_mul]
          exact integrable_finsetSum S (fun h _ => hIn v h)
        rw [← integral_finsetSum range hInt, ← integral_const_mul]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun η => ?_
        simp only [A, mul_assoc, Finset.sum_mul]
  have hIntA : Integrable (fun η => A η*kernelWeight P η) gammaVolume := by
    simp_rw [A, mul_assoc, Finset.sum_mul]
    exact (integrable_finsetSum range (fun v _ => integrable_finsetSum S (fun h _ => hIn v h))).const_mul _
  have hIntK : Integrable (fun η => ‖kernelWeight P η‖) gammaVolume := by
    let : IsFiniteMeasure (boxVolume 10) := by unfold boxVolume; infer_instance
    let : IsFiniteMeasure gammaVolume := by unfold gammaVolume; infer_instance
    refine Integrable.of_bound (weight_cont P).norm.aestronglyMeasurable ((P:ℝ)^10*(P:ℝ)^10) ?_
    refine Filter.Eventually.of_forall fun η => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hk (τ : Fin 10 → ℝ) : (∏ i, ‖DavenportCompletionL1.kernel P (τ i)‖) ≤ (P:ℝ)^10 :=
      (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        (fun i _ => DavenportCompletionL1.kernel_norm_le_card P (τ i))).trans_eq (by simp)
    simp only [kernelWeight,norm_mul,norm_prod]
    exact mul_le_mul (hk η.1) (hk η.2) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
  have hC : 0 ≤ C := by
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ P by exact_mod_cast (show 1≤P by omega))
    unfold C
    positivity
  change ‖cubicOmittedIntegral M P‖ ≤ C*(2*(1+Real.log P))^20
  rw [hIdentity]
  calc
    _ ≤ ∫ η, ‖A η * kernelWeight P η‖ ∂gammaVolume := norm_integral_le_integral_norm _
    _ ≤ ∫ η, C*‖kernelWeight P η‖ ∂gammaVolume := by
      apply integral_mono hIntA.norm (hIntK.const_mul _)
      intro η
      change ‖A η * kernelWeight P η‖ ≤ C * ‖kernelWeight P η‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (projected_average_le_BDG hP η.1 (fun i => -η.2 i)) (norm_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (kernelWeight_L1_le hP) hC

end
end DavenportMomentRecombination

