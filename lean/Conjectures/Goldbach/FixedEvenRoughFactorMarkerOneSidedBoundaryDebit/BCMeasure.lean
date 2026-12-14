import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCCore
open MeasureTheory Finset Filter Real
open scoped Classical
noncomputable section
namespace MarkerConst
variable {k : ℕ}

lemma nu_pos : 0 < ν := by norm_num [ν]
lemma nu_lt : ν < 1 := by norm_num [ν]

def rho (t : ℝ) := if t ∈ Set.Icc ν 1 then t⁻¹ else 0
def chi (t : ℝ) := if t ∈ Set.Icc ν 1 then (1:ℝ) else 0
def mass (w : Fin k → ℝ) := ∏ i, rho (w i)
def totalVar (w : Fin k → ℝ) := ∑ i, w i
def kernel (k : ℕ) (t : ℝ) := ∫ w : Fin k → ℝ, mass w * rho (t-totalVar w)

lemma rho_meas : Measurable rho := measurable_inv.ite measurableSet_Icc measurable_const
lemma chi_meas : Measurable chi := measurable_const.ite measurableSet_Icc measurable_const

lemma rho_abs (u : ℝ) : |rho u| ≤ ν⁻¹ := by
  unfold rho
  split
  · rename_i h
    rw [abs_of_nonneg (inv_nonneg.mpr (nu_pos.le.trans h.1))]
    exact inv_anti₀ nu_pos h.1
  rw [abs_zero]
  exact inv_nonneg.mpr nu_pos.le

lemma rho_chi (u : ℝ) : rho u * u = chi u := by
  unfold rho chi
  split
  · rename_i h
    exact inv_mul_cancel₀ (nu_pos.trans_le h.1).ne'
  rw [zero_mul]

lemma rho_int : Integrable rho := by
  have hh : Integrable (Set.Icc ν (1:ℝ) |>.indicator fun _ => ν⁻¹) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  apply hh.mono' rho_meas.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  by_cases h : x ∈ Set.Icc ν (1:ℝ)
  · rw [Set.indicator_of_mem h]
    exact rho_abs _
  simp [rho,h]

lemma mass_int : Integrable (mass (k:=k)) :=
  Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun _ => rho) (fun _ => rho_int)

lemma mass_meas : Measurable (mass (k:=k)) :=
  Finset.measurable_prod _ fun i _ => rho_meas.comp (measurable_pi_apply i)

lemma sum_meas : Measurable (totalVar (k:=k)) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

lemma mass_zero {w : Fin k → ℝ} (h : ∃ i, w i ∉ Set.Icc ν 1) : mass w = 0 := by
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (show rho (w i) = 0 by simp [rho,hi])

lemma support {w : Fin k → ℝ} (h : mass w ≠ 0) :
    (∀ i, w i ∈ Set.Icc ν 1) ∧ (k:ℝ)*ν ≤ totalVar w ∧ totalVar w ≤ k := by
  have he (i : Fin k) : w i ∈ Set.Icc ν 1 := by
    by_contra hn
    exact h (mass_zero ⟨i,hn⟩)
  refine ⟨he,?_,?_⟩
  · simpa [totalVar] using sum_le_sum (s:=univ) (fun i _ => (he i).1)
  simpa [totalVar] using sum_le_sum (s:=univ) (fun i _ => (he i).2)

lemma product_int {g : (Fin k → ℝ) → ℝ} (hg : Measurable g)
    {C : ℝ} (h : ∀ w, |g w| ≤ C) :
    Integrable (fun w => mass w * g w) := by
  apply (mass_int.norm.mul_const C).mono' (mass_meas.mul hg).aestronglyMeasurable
  filter_upwards with w
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h w) (abs_nonneg _)

lemma kernel_int (k : ℕ) (t : ℝ) :
    Integrable (fun w : Fin k → ℝ => mass w * rho (t-totalVar w)) :=
  product_int (rho_meas.comp (measurable_const.sub sum_meas)) (fun _ => rho_abs _)

lemma kernel_meas (k : ℕ) : Measurable (kernel k) := by
  have h : Measurable (fun z : ℝ × (Fin k → ℝ) => mass z.2 * rho (z.1-totalVar z.2)) :=
    (mass_meas.comp measurable_snd).mul
      (rho_meas.comp (measurable_fst.sub (sum_meas.comp measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma kernel_zero {t : ℝ} (ht : t ∉ Set.Icc ((k+1:ℕ)*ν) ((k+1:ℕ):ℝ)) : kernel k t = 0 := by
  unfold kernel
  apply integral_eq_zero_of_ae
  filter_upwards with w
  by_cases hm : mass w = 0
  · simp [hm]
  have hv := support hm
  have he : t-totalVar w ∉ Set.Icc ν 1 := by
    intro h
    apply ht
    push_cast
    exact ⟨by linarith [hv.2.1,h.1],by linarith [hv.2.2,h.2]⟩
  simp [rho,he]

def bound (k : ℕ) := ∫ w : Fin k → ℝ, ‖mass w‖ * ν⁻¹

lemma kernel_bound (k : ℕ) (t : ℝ) : |kernel k t| ≤ bound k := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (mass_int.norm.mul_const ν⁻¹)
  filter_upwards with w
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (rho_abs _) (abs_nonneg _)

lemma kernel_integrable (k : ℕ) : Integrable (kernel k) := by
  have hh : Integrable ((Set.Icc ((k+1:ℕ)*ν) ((k+1:ℕ):ℝ)).indicator fun _ => bound k) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  apply hh.mono' (kernel_meas k).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs]
  by_cases h : t ∈ Set.Icc ((k+1:ℕ)*ν) ((k+1:ℕ):ℝ)
  · rw [Set.indicator_of_mem h]
    exact kernel_bound _ _
  rw [Set.indicator_of_notMem h,kernel_zero h,abs_zero]

end MarkerConst
end
