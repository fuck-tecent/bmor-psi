import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoEnergyCS -/
section

/-! Basic positivity, monotonicity, scaling, and Cauchy-Schwarz / Young
split inequalities for the L² energy functional on subsets of `line`. -/

namespace Lin2

open MeasureTheory

private lemma integrableOn_norm_sq {A : Set ℝ} (ha : A ⊆ line) {F : ℝ → ℂ} (hf : Continuous F) :
    IntegrableOn (fun θ => ‖F θ‖ ^ 2) A :=
  ((continuous_norm.comp hf).pow 2).continuousOn.integrableOn_Icc.mono_set
    (ha.trans Set.Ioc_subset_Icc_self)

theorem energy_nonneg (N : ℕ) (A : Set ℝ) (F : ℝ → ℂ) : 0 ≤ energy N A F := by
  unfold energy
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem energy_mono {N : ℕ} {A D : Set ℝ} (ha : A ⊆ D) (hd : D ⊆ line) {F : ℝ → ℂ}
    (hf : Continuous F) : energy N A F ≤ energy N D F := by
  unfold energy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact integral_mono_measure (Measure.restrict_mono ha le_rfl)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrableOn_norm_sq hd hf)

theorem energy_sub {A : Set ℝ} (ha : A ⊆ line) (N : ℕ) (F G : ℝ → ℂ) (hf : Continuous F)
    (hg : Continuous G) {δ : ℝ} (hd : 0 < δ) :
    energy N A F ≤ (1+δ)*energy N A G + (1+δ⁻¹)*energy N A (fun x => F x - G x) := by
  have hF : IntegrableOn (fun θ => ‖F θ‖ ^ 2) A := integrableOn_norm_sq ha hf
  have hG : IntegrableOn (fun θ => ‖G θ‖ ^ 2) A := integrableOn_norm_sq ha hg
  have hFG : IntegrableOn (fun θ => ‖F θ - G θ‖ ^ 2) A := integrableOn_norm_sq ha (hf.sub hg)
  have hpt : ∀ θ : ℝ, ‖F θ‖ ^ 2 ≤ (1 + δ) * ‖G θ‖ ^ 2 + (1 + δ⁻¹) * ‖F θ - G θ‖ ^ 2 := by
    intro θ
    have htri : ‖F θ‖ ≤ ‖G θ‖ + ‖F θ - G θ‖ := by
      simpa [add_sub_cancel] using norm_add_le (G θ) (F θ - G θ)
    have hsq : ‖F θ‖ ^ 2 ≤ (‖G θ‖ + ‖F θ - G θ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    have hnn : 0 ≤ δ⁻¹ * (δ * ‖G θ‖ - ‖F θ - G θ‖) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hd.le) (sq_nonneg _)
    have hid : (1 + δ) * ‖G θ‖ ^ 2 + (1 + δ⁻¹) * ‖F θ - G θ‖ ^ 2 -
        (‖G θ‖ + ‖F θ - G θ‖) ^ 2 = δ⁻¹ * (δ * ‖G θ‖ - ‖F θ - G θ‖) ^ 2 := by
      have h1 : δ⁻¹ * (δ * ‖G θ‖ - ‖F θ - G θ‖) ^ 2 =
          (δ * δ⁻¹) * δ * ‖G θ‖ ^ 2 - 2 * (δ * δ⁻¹) * ‖G θ‖ * ‖F θ - G θ‖ +
            δ⁻¹ * ‖F θ - G θ‖ ^ 2 := by ring
      rw [h1, hinv]
      ring
    linarith
  have hint : (∫ θ in A, ‖F θ‖ ^ 2) ≤
      (1 + δ) * (∫ θ in A, ‖G θ‖ ^ 2) + (1 + δ⁻¹) * (∫ θ in A, ‖F θ - G θ‖ ^ 2) := by
    calc (∫ θ in A, ‖F θ‖ ^ 2)
        ≤ ∫ θ in A, ((1 + δ) * ‖G θ‖ ^ 2 + (1 + δ⁻¹) * ‖F θ - G θ‖ ^ 2) :=
          integral_mono hF ((hG.const_mul _).add (hFG.const_mul _)) hpt
      _ = (∫ θ in A, (1 + δ) * ‖G θ‖ ^ 2) + (∫ θ in A, (1 + δ⁻¹) * ‖F θ - G θ‖ ^ 2) :=
          integral_add (hG.const_mul _) (hFG.const_mul _)
      _ = (1 + δ) * (∫ θ in A, ‖G θ‖ ^ 2) + (1 + δ⁻¹) * (∫ θ in A, ‖F θ - G θ‖ ^ 2) := by
          rw [integral_const_mul, integral_const_mul]
  unfold energy
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

theorem energy_norm_le {N : ℕ} {A : Set ℝ} (ha : A ⊆ line) {F G : ℝ → ℂ} (hf : Continuous F)
    (hg : Continuous G) {c : ℝ} (hc : ∀ x ∈ A, ‖F x‖ ≤ c * ‖G x‖) :
    energy N A F ≤ c^2 * energy N A G := by
  have hF : IntegrableOn (fun θ => ‖F θ‖ ^ 2) A := integrableOn_norm_sq ha hf
  have hG : IntegrableOn (fun θ => ‖G θ‖ ^ 2) A := integrableOn_norm_sq ha hg
  have hae : (fun θ => ‖F θ‖ ^ 2) ≤ᵐ[volume.restrict A] (fun θ => c ^ 2 * ‖G θ‖ ^ 2) := by
    rw [Filter.EventuallyLE, ae_iff]
    have hopen : IsOpen {θ : ℝ | ¬ ‖F θ‖ ^ 2 ≤ c ^ 2 * ‖G θ‖ ^ 2} := by
      simp_rw [not_le]
      exact isOpen_lt (continuous_const.mul ((continuous_norm.comp hg).pow 2))
        ((continuous_norm.comp hf).pow 2)
    rw [Measure.restrict_apply hopen.measurableSet]
    have hemp : {θ : ℝ | ¬ ‖F θ‖ ^ 2 ≤ c ^ 2 * ‖G θ‖ ^ 2} ∩ A = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun θ ⟨hnot, hx⟩ => ?_
      exact hnot <| (pow_le_pow_left₀ (norm_nonneg _) (hc θ hx) 2).trans_eq (mul_pow c ‖G θ‖ 2)
    rw [hemp, measure_empty]
  have hint : (∫ θ in A, ‖F θ‖ ^ 2) ≤ c ^ 2 * (∫ θ in A, ‖G θ‖ ^ 2) := by
    calc (∫ θ in A, ‖F θ‖ ^ 2)
        ≤ ∫ θ in A, c ^ 2 * ‖G θ‖ ^ 2 := integral_mono_ae hF (hG.const_mul _) hae
      _ = c ^ 2 * (∫ θ in A, ‖G θ‖ ^ 2) := integral_const_mul _ _
  unfold energy
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

end Lin2

end
