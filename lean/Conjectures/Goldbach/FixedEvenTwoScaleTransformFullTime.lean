import Mathlib

namespace FixedEvenTwoScaleTransformFullTimeAux

open MeasureTheory Set Filter Topology
open scoped ENNReal

private lemma cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

private lemma cpow_mul_ofReal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a * b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  rw [cpow_ofReal_pos (mul_pos ha hb), cpow_ofReal_pos ha, cpow_ofReal_pos hb,
    Real.log_mul ha.ne' hb.ne', Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma rpow_exp_mul (s β : ℝ) :
    Real.exp s * (Real.exp s) ^ (β - 1) = Real.exp (β * s) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, ← Real.exp_add]
  congr 1
  ring

private lemma scale_norm_integrable_and_integral {φ : ℝ → ℂ} {β c : ℝ}
    (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun v => v ^ (β - 1) * ‖φ v‖) (Ioi (0 : ℝ)))
    (hc : 0 < c) :
    Integrable (fun τ : ℝ => (Real.exp (β * τ) : ℂ) * φ (c * Real.exp τ)) ∧
      (∫ τ : ℝ, ‖(Real.exp (β * τ) : ℂ) * φ (c * Real.exp τ)‖) =
        c ^ (-β) * (∫ v in Ioi (0 : ℝ), v ^ (β - 1) * ‖φ v‖) := by
  let H : ℝ → ℝ := fun v => v ^ (β - 1) * ‖φ v‖
  have hH_exp : Integrable (fun s : ℝ => Real.exp s * H (Real.exp s)) := by
    simpa [smul_eq_mul] using (integrable_comp_exp H).mpr hφ_int
  have hH_shift : Integrable (fun τ : ℝ => Real.exp (τ + Real.log c) * H (Real.exp (τ + Real.log c))) :=
    hH_exp.comp_add_right (Real.log c)
  have hnorm_eq : ∀ τ : ℝ,
      ‖(Real.exp (β * τ) : ℂ) * φ (c * Real.exp τ)‖ =
        c ^ (-β) * (Real.exp (τ + Real.log c) * H (Real.exp (τ + Real.log c))) := by
    intro τ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [H]
    rw [← mul_assoc (Real.exp (τ + Real.log c)), rpow_exp_mul]
    have hexp_c : Real.exp (τ + Real.log c) = c * Real.exp τ := by
      rw [Real.exp_add, Real.exp_log hc, mul_comm]
    rw [hexp_c, ← mul_assoc]
    congr 1
    rw [Real.rpow_def_of_pos hc, ← Real.exp_add]
    congr 1
    ring
  have hnorm_int : Integrable (fun τ : ℝ => ‖(Real.exp (β * τ) : ℂ) * φ (c * Real.exp τ)‖) := by
    simpa only [hnorm_eq] using hH_shift.const_mul (c ^ (-β))
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => (Real.exp (β * τ) : ℂ) * φ (c * Real.exp τ)) volume := by
    refine Measurable.aestronglyMeasurable ?_
    refine (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_id.const_mul β))).mul ?_
    exact hφ_meas.comp (Real.measurable_exp.const_mul c)
  refine ⟨(integrable_norm_iff hmeas).mp hnorm_int, ?_⟩
  simp_rw [hnorm_eq]
  rw [integral_const_mul, integral_add_right_eq_self (fun s => Real.exp s * H (Real.exp s)) (Real.log c)]
  simpa [smul_eq_mul] using congrArg (fun x => c ^ (-β) * x) (integral_comp_exp H)

private lemma scale_fourier_integral {φ : ℝ → ℂ} {β c u : ℝ} (hc : 0 < c) :
    let z : ℂ := (β : ℂ) + (u : ℂ) * Complex.I
    (∫ τ : ℝ, ((Real.exp (β * τ) : ℂ) * φ (c * Real.exp τ)) *
        Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)) =
      (c : ℂ) ^ (-z) * (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * φ v) := by
  intro z
  let K : ℝ → ℂ := fun v => (v : ℂ) ^ (z - 1) * φ v
  have hpt : ∀ τ : ℝ,
      ((Real.exp (β * τ) : ℂ) * φ (c * Real.exp τ)) *
        Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I) =
      (c : ℂ) ^ (-z) * (Real.exp (τ + Real.log c) • K (Real.exp (τ + Real.log c))) := by
    intro τ
    dsimp [K]
    have hexp_c : Real.exp (τ + Real.log c) = c * Real.exp τ := by
      rw [Real.exp_add, Real.exp_log hc, mul_comm]
    rw [cpow_ofReal_pos (Real.exp_pos _) (z - 1), Real.log_exp, cpow_ofReal_pos hc (-z), hexp_c]
    have hce : (c * Real.exp τ : ℂ) = Complex.exp ((τ + Real.log c : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, hexp_c, Complex.ofReal_mul]
    rw [Complex.ofReal_exp (β * τ)]
    calc
      Complex.exp ((β * τ : ℝ) : ℂ) * φ (c * Real.exp τ) *
          Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)
        = (Complex.exp ((β * τ : ℝ) : ℂ) * Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)) *
            φ (c * Real.exp τ) := by ring
      _ = Complex.exp (((β * τ : ℝ) : ℂ) + ((u * τ : ℝ) : ℂ) * Complex.I) *
            φ (c * Real.exp τ) := by rw [← Complex.exp_add]
      _ = Complex.exp ((Real.log c : ℂ) * -z + ((τ + Real.log c : ℝ) : ℂ) +
            ((τ + Real.log c : ℝ) : ℂ) * (z - 1)) * φ (c * Real.exp τ) := by
          congr 2; dsimp [z]; push_cast; ring
      _ = (Complex.exp ((Real.log c : ℂ) * -z) * Complex.exp ((τ + Real.log c : ℝ) : ℂ) *
            Complex.exp (((τ + Real.log c : ℝ) : ℂ) * (z - 1))) * φ (c * Real.exp τ) := by
          rw [Complex.exp_add, Complex.exp_add]
      _ = Complex.exp ((Real.log c : ℂ) * -z) *
            (((c * Real.exp τ : ℝ) : ℂ) *
              (Complex.exp (((τ + Real.log c : ℝ) : ℂ) * (z - 1)) * φ (c * Real.exp τ))) := by
          rw [Complex.ofReal_mul, hce]; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun s => Real.exp s • K (Real.exp s)) (Real.log c),
    integral_comp_exp K]

end FixedEvenTwoScaleTransformFullTimeAux

theorem Conjectures.Goldbach.FixedEvenTwoScaleTransformFullTime : (by
  classical
  exact ∀ (A : ℕ → ℝ → ℂ) (β : ℝ),
    (∀ k, Measurable (A k)) →
    (∀ k, MeasureTheory.IntegrableOn (fun v => v^(β-1) * ‖A k v‖)
      (Set.Ioi (0 : ℝ))) →
    let I := fun k : ℕ => ∫ v in Set.Ioi (0 : ℝ), v^(β-1)*‖A k v‖
    let L := fun k : ℕ => ((k+1 : ℕ) : ℝ)^(-β)*I k
    Summable L →
    let g := fun τ : ℝ => ∑' k : ℕ, (Real.exp (β*τ) : ℂ) *
      (A k (((k+1 : ℕ) : ℝ)*Real.exp τ) -
       A k (2*((k+1 : ℕ) : ℝ)*Real.exp τ))
    MeasureTheory.Integrable g ∧ (∫ τ : ℝ, ‖g τ‖) ≤ (1+(2 : ℝ)^(-β))*(∑' k : ℕ, L k) ∧
      ∀ u : ℝ, let z : ℂ := (β : ℂ)+(u : ℂ)*Complex.I
        (∫ τ : ℝ, g τ * Complex.exp (((u*τ : ℝ) : ℂ)*Complex.I)) =
          (1-(2 : ℂ)^(-z)) * (∑' k : ℕ, ((k+1 : ℕ) : ℂ)^(-z) *
            (∫ v in Set.Ioi (0 : ℝ), (v : ℂ)^(z-1)*A k v))) := by
  classical
  open MeasureTheory Set Filter Topology FixedEvenTwoScaleTransformFullTimeAux in
  intro A β hA_meas hA_int I L hL_sum g
  let f₁ : ℕ → ℝ → ℂ := fun k τ => (Real.exp (β * τ) : ℂ) * A k (((k + 1 : ℕ) : ℝ) * Real.exp τ)
  let f₂ : ℕ → ℝ → ℂ := fun k τ => (Real.exp (β * τ) : ℂ) * A k (2 * ((k + 1 : ℕ) : ℝ) * Real.exp τ)
  let f : ℕ → ℝ → ℂ := fun k τ =>
    (Real.exp (β * τ) : ℂ) * (A k (((k + 1 : ℕ) : ℝ) * Real.exp τ) - A k (2 * ((k + 1 : ℕ) : ℝ) * Real.exp τ))
  have hf_sub : ∀ k τ, f k τ = f₁ k τ - f₂ k τ := fun k τ => by
    dsimp [f, f₁, f₂]; ring
  have hk_pos : ∀ k : ℕ, (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := fun k => by positivity
  have h1 : ∀ k, Integrable (f₁ k) ∧ (∫ τ : ℝ, ‖f₁ k τ‖) = L k := fun k =>
    scale_norm_integrable_and_integral (hA_meas k) (hA_int k) (hk_pos k)
  have h2 : ∀ k, Integrable (f₂ k) ∧ (∫ τ : ℝ, ‖f₂ k τ‖) = (2 : ℝ) ^ (-β) * L k := by
    intro k
    have hc : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
    have hs := scale_norm_integrable_and_integral (hA_meas k) (hA_int k) hc
    refine ⟨?_, ?_⟩
    · simpa only [f₂, mul_assoc] using hs.1
    · have heq : (∫ τ : ℝ, ‖f₂ k τ‖) = (2 * ((k + 1 : ℕ) : ℝ)) ^ (-β) * I k := by
        simpa only [f₂, mul_assoc] using hs.2
      rw [heq, Real.mul_rpow (by positivity) (hk_pos k).le, mul_assoc]
  have hf_int : ∀ k, Integrable (f k) := fun k => by
    have : f k = fun τ => f₁ k τ - f₂ k τ := funext (hf_sub k)
    rw [this]
    exact (h1 k).1.sub (h2 k).1
  have hf_norm_le : ∀ k, (∫ τ : ℝ, ‖f k τ‖) ≤ (1 + (2 : ℝ) ^ (-β)) * L k := by
    intro k
    have hpt : ∀ τ, ‖f k τ‖ ≤ ‖f₁ k τ‖ + ‖f₂ k τ‖ := fun τ => by
      rw [hf_sub]; exact norm_sub_le _ _
    calc
      (∫ τ : ℝ, ‖f k τ‖) ≤ ∫ τ : ℝ, (‖f₁ k τ‖ + ‖f₂ k τ‖) :=
        integral_mono (hf_int k).norm ((h1 k).1.norm.add (h2 k).1.norm) hpt
      _ = (∫ τ : ℝ, ‖f₁ k τ‖) + (∫ τ : ℝ, ‖f₂ k τ‖) :=
        integral_add (h1 k).1.norm (h2 k).1.norm
      _ = L k + (2 : ℝ) ^ (-β) * L k := by rw [(h1 k).2, (h2 k).2]
      _ = (1 + (2 : ℝ) ^ (-β)) * L k := by ring
  have hf_norm_nonneg : ∀ k, 0 ≤ ∫ τ : ℝ, ‖f k τ‖ := fun k =>
    integral_nonneg fun τ => norm_nonneg _
  have hf_sum : Summable (fun k => ∫ τ : ℝ, ‖f k τ‖) :=
    Summable.of_nonneg_of_le hf_norm_nonneg hf_norm_le (hL_sum.mul_left _)
  have hlintegral_eq : ∀ k, (∫⁻ τ : ℝ, ‖f k τ‖ₑ) = ENNReal.ofReal (∫ τ : ℝ, ‖f k τ‖) := fun k =>
    (ofReal_integral_norm_eq_lintegral_eNorm (hf_int k)).symm
  have htsum_lintegral :
      (∫⁻ τ : ℝ, ∑' k : ℕ, ‖f k τ‖ₑ) = ENNReal.ofReal (∑' k : ℕ, ∫ τ : ℝ, ‖f k τ‖) := by
    rw [lintegral_tsum (fun k => (hf_int k).aestronglyMeasurable.eNorm)]
    simp_rw [hlintegral_eq]
    rw [ENNReal.ofReal_tsum_of_nonneg hf_norm_nonneg hf_sum]
  have htsum_ne_top : (∫⁻ τ : ℝ, ∑' k : ℕ, ‖f k τ‖ₑ) ≠ ⊤ := by
    rw [htsum_lintegral]
    exact ENNReal.ofReal_ne_top
  have hae_summable_norm : ∀ᵐ τ : ℝ, Summable (fun k : ℕ => ‖f k τ‖) := by
    have hlt := ae_lt_top' (AEMeasurable.tsum fun k => (hf_int k).aestronglyMeasurable.eNorm) htsum_ne_top
    filter_upwards [hlt] with τ hτ
    have hnn : Summable (fun k : ℕ => ‖f k τ‖₊) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa only [eNorm_eq_nnNorm] using hτ.ne
    exact NNReal.summable_coe.mpr hnn
  have hae_summable : ∀ᵐ τ : ℝ, Summable (fun k : ℕ => f k τ) := by
    filter_upwards [hae_summable_norm] with τ hτ
    exact hτ.of_norm
  have hg_aem : AEStronglyMeasurable g volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n τ => ∑ k ∈ Finset.range n, f k τ)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hf_int k).aestronglyMeasurable) ?_
    filter_upwards [hae_summable] with τ hτ
    exact hτ.hasSum.tendsto_sum_nat
  have hof_e : ∀ x : ℂ, ENNReal.ofReal ‖x‖ = ‖x‖ₑ := fun x => by
    rw [eNorm_eq_nnNorm, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  have hg_lintegral_le : (∫⁻ τ : ℝ, ‖g τ‖ₑ) ≤ ENNReal.ofReal (∑' k : ℕ, ∫ τ : ℝ, ‖f k τ‖) := by
    rw [← htsum_lintegral]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_summable_norm] with τ hτ
    have hle : ‖g τ‖ ≤ ∑' k : ℕ, ‖f k τ‖ := norm_tsum_le_tsum_norm hτ
    calc
      ‖g τ‖ₑ = ENNReal.ofReal ‖g τ‖ := (hof_e (g τ)).symm
      _ ≤ ENNReal.ofReal (∑' k : ℕ, ‖f k τ‖) := ENNReal.ofReal_le_ofReal hle
      _ = ∑' k : ℕ, ENNReal.ofReal ‖f k τ‖ :=
        ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hτ
      _ = ∑' k : ℕ, ‖f k τ‖ₑ := by simp_rw [hof_e]
  have hg_int : Integrable g :=
    ⟨hg_aem, lt_of_le_of_lt hg_lintegral_le ENNReal.ofReal_lt_top⟩
  have hg_norm_bound : (∫ τ : ℝ, ‖g τ‖) ≤ (1 + (2 : ℝ) ^ (-β)) * (∑' k : ℕ, L k) := by
    have hle1 : (∫ τ : ℝ, ‖g τ‖) ≤ ∑' k : ℕ, ∫ τ : ℝ, ‖f k τ‖ := by
      have hof := hg_lintegral_le
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hg_int] at hof
      exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hf_norm_nonneg)).mp hof
    have hle2 : (∑' k : ℕ, ∫ τ : ℝ, ‖f k τ‖) ≤ ∑' k : ℕ, (1 + (2 : ℝ) ^ (-β)) * L k :=
      hf_sum.tsum_le_tsum hf_norm_le (hL_sum.mul_left _)
    rw [tsum_mul_left] at hle2
    exact hle1.trans hle2
  refine ⟨hg_int, hg_norm_bound, ?_⟩
  intro u z
  let e : ℝ → ℂ := fun τ => Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)
  have he_norm : ∀ τ, ‖e τ‖ = 1 := fun τ => Complex.norm_exp_ofReal_mul_I (u * τ)
  have he_meas : Measurable e :=
    Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (measurable_id.const_mul u)).mul measurable_const)
  let F : ℕ → ℝ → ℂ := fun k τ => f k τ * e τ
  have hF_norm : ∀ k τ, ‖F k τ‖ = ‖f k τ‖ := fun k τ => by
    dsimp [F]; rw [norm_mul, he_norm, mul_one]
  have hF_int : ∀ k, Integrable (F k) := fun k => by
    have hmeas : AEStronglyMeasurable (F k) volume :=
      (hf_int k).aestronglyMeasurable.mul he_meas.aestronglyMeasurable
    refine (integrable_norm_iff hmeas).mp ?_
    simpa only [hF_norm] using (hf_int k).norm
  have hF_sum : Summable (fun k => ∫ τ : ℝ, ‖F k τ‖) := by
    simpa only [hF_norm] using hf_sum
  have h_lhs_congr :
      (∫ τ : ℝ, g τ * e τ) = ∫ τ : ℝ, ∑' k : ℕ, F k τ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_summable] with τ hτ
    exact (hτ.tsum_mul_right (e τ)).symm
  rw [h_lhs_congr, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ k,
      (∫ τ : ℝ, F k τ) =
        (1 - (2 : ℂ) ^ (-z)) * (((k + 1 : ℕ) : ℂ) ^ (-z) *
          (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * A k v)) := by
    intro k
    have hF1_int : Integrable (fun τ => f₁ k τ * e τ) := by
      have hm : AEStronglyMeasurable (fun τ => f₁ k τ * e τ) volume :=
        (h1 k).1.aestronglyMeasurable.mul he_meas.aestronglyMeasurable
      refine (integrable_norm_iff hm).mp ?_
      simpa only [norm_mul, he_norm, mul_one] using (h1 k).1.norm
    have hF2_int : Integrable (fun τ => f₂ k τ * e τ) := by
      have hm : AEStronglyMeasurable (fun τ => f₂ k τ * e τ) volume :=
        (h2 k).1.aestronglyMeasurable.mul he_meas.aestronglyMeasurable
      refine (integrable_norm_iff hm).mp ?_
      simpa only [norm_mul, he_norm, mul_one] using (h2 k).1.norm
    have hF_sub : F k = fun τ => f₁ k τ * e τ - f₂ k τ * e τ := funext fun τ => by
      dsimp [F]; rw [hf_sub, sub_mul]
    rw [hF_sub, integral_sub hF1_int hF2_int]
    have hi1 := scale_fourier_integral (φ := A k) (β := β) (u := u) (hk_pos k)
    have hi2 := scale_fourier_integral (φ := A k) (β := β) (u := u) (c := 2 * ((k + 1 : ℕ) : ℝ)) (by positivity)
    have hi1' : (∫ τ : ℝ, f₁ k τ * e τ) =
        ((k + 1 : ℕ) : ℂ) ^ (-z) * (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * A k v) := by
      simpa only [f₁, e, Complex.ofReal_natCast] using hi1
    have hi2' : (∫ τ : ℝ, f₂ k τ * e τ) =
        (2 : ℂ) ^ (-z) * (((k + 1 : ℕ) : ℂ) ^ (-z) *
          (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * A k v)) := by
      have hsplit : ((2 * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-z) =
          (2 : ℂ) ^ (-z) * ((k + 1 : ℕ) : ℂ) ^ (-z) := by
        simpa only [Complex.ofReal_ofNat, Complex.ofReal_natCast] using
          cpow_mul_ofReal_pos (by positivity : (0 : ℝ) < 2) (hk_pos k) (-z)
      have hi2a : (∫ τ : ℝ, f₂ k τ * e τ) =
          ((2 * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-z) *
            (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * A k v) := by
        simpa only [f₂, e, mul_assoc] using hi2
      rw [hi2a, hsplit, mul_assoc]
    rw [hi1', hi2']
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
