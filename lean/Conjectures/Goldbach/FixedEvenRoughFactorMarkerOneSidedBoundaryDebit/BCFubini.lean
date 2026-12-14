import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCMeasure
open MeasureTheory Finset Filter Real
open scoped Classical
noncomputable section
namespace MarkerConst
variable {k : ℕ}

lemma integral_split (i : Fin (k+1)) {G : (Fin (k+1) → ℝ) → ℝ} (hg : Integrable G) :
    (∫ w, G w) = ∫ w : Fin k → ℝ, ∫ z : ℝ, G (i.insertNth (α:=fun _ => ℝ) z w) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i).symm
  rw [← h.integral_comp' G]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hg)

lemma mass_insert (i : Fin (k+1)) (z : ℝ) (w : Fin k → ℝ) :
    mass (i.insertNth (α:=fun _ => ℝ) z w) = rho z * mass w := by
  unfold mass
  rw [Fin.prod_univ_succAbove _ i]
  simp

lemma sum_insert' (i : Fin (k+1)) (z : ℝ) (w : Fin k → ℝ) :
    totalVar (i.insertNth (α:=fun _ => ℝ) z w) = z + totalVar w := by
  unfold totalVar
  rw [Fin.sum_univ_succAbove _ i]
  simp

lemma transfer_int (k : ℕ) {H : ℝ → ℝ} (hH : Integrable H) (hM : Measurable H) :
    Integrable (fun z : (Fin k → ℝ) × ℝ => mass z.1 * rho (z.2-totalVar z.1) * H z.2) := by
  have h := (mass_int (k:=k)).norm.mul_prod hH.norm
  apply (h.mul_const ν⁻¹).mono'
  · exact (((mass_meas.comp measurable_fst).mul
      (rho_meas.comp (measurable_snd.sub (sum_meas.comp measurable_fst)))).mul
      (hM.comp measurable_snd)).aestronglyMeasurable
  filter_upwards with z
  rw [norm_mul,norm_mul,mul_right_comm,mul_assoc]
  rw [Real.norm_eq_abs (rho _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rho_abs _) (norm_nonneg _))
    (norm_nonneg _)).trans_eq (mul_assoc ..).symm

lemma push (k : ℕ) {H : ℝ → ℝ} (hH : Integrable H) (hM : Measurable H)
    {C : ℝ} (hb : ∀ u, |H u| ≤ C) :
    (∫ w : Fin (k+1) → ℝ, mass w * H (totalVar w)) =
      ∫ s, kernel k s * H s := by
  have hh : Integrable (fun w : Fin (k+1) → ℝ => mass w * H (totalVar w)) :=
    product_int (hM.comp sum_meas) (fun _ => hb _)
  rw [integral_split 0 hh]
  have ht := transfer_int k hH hM
  calc
    _ = ∫ w : Fin k → ℝ, ∫ s, mass w * rho (s-totalVar w) * H s := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← integral_add_right_eq_self (fun s => mass w * rho (s-totalVar w) * H s) (totalVar w)]
      apply integral_congr_ae
      filter_upwards with z
      rw [mass_insert,sum_insert',add_sub_cancel_right,mul_comm (rho z)]
    _ = ∫ s, ∫ w : Fin k → ℝ, mass w * rho (s-totalVar w) * H s := by
      exact (integral_prod _ ht).symm.trans (integral_prod_symm _ ht)
    _ = _ := by simp_rw [kernel,integral_mul_const]

lemma product_moment_int (i : Fin k) (t : ℝ) :
    Integrable (fun w : Fin k → ℝ => mass w * rho (t-totalVar w) * w i) := by
  have hh : Measurable (fun w : Fin k → ℝ => mass w * rho (t-totalVar w) * w i) :=
    (mass_meas.mul (rho_meas.comp (measurable_const.sub sum_meas))).mul (measurable_pi_apply i)
  apply (kernel_int k t).norm.mono' hh.aestronglyMeasurable
  filter_upwards with w
  by_cases h : mass w = 0
  · simp [h]
  obtain ⟨h₁,h₂⟩ := (support h).1 i
  rw [norm_mul,Real.norm_eq_abs (w i),abs_of_pos (nu_pos.trans_le h₁)]
  exact mul_le_of_le_one_right (norm_nonneg _) h₂

lemma chi_abs (u : ℝ) : |chi u| ≤ 1 := by simp [chi];split <;>norm_num

lemma moment (i : Fin (k+1)) (t : ℝ) :
    (∫ w : Fin (k+1) → ℝ, mass w * rho (t-totalVar w) * w i) =
      ∫ w : Fin (k+1) → ℝ, mass w * chi (t-totalVar w) := by
  have h₁ := product_moment_int i t
  have h₂ : Integrable (fun w : Fin (k+1) → ℝ => mass w * chi (t-totalVar w)) :=
    product_int (chi_meas.comp (measurable_const.sub sum_meas)) (fun _ => chi_abs _)
  rw [integral_split i h₁,integral_split i h₂]
  apply integral_congr_ae
  filter_upwards with w
  simp only [mass_insert,sum_insert',Fin.insertNth_apply_same]
  rw [← integral_sub_left_eq_self (fun z => rho z * mass w * chi (t-(z+totalVar w))) volume
    (t-totalVar w)]
  apply integral_congr_ae
  filter_upwards with z
  rw [show t - (t-totalVar w-z+totalVar w) = z by ring,
    show t-(z+totalVar w) = t-totalVar w-z by ring,←rho_chi z]
  ring

lemma moment_all (k : ℕ) (t : ℝ) :
    kernel k t * t = ((k+1:ℕ):ℝ) * ∫ w : Fin k → ℝ, mass w * chi (t-totalVar w) := by
  have h₁ : ∀ i : Fin k, (∫ w : Fin k → ℝ, mass w * rho (t-totalVar w) * w i) =
      ∫ w : Fin k → ℝ, mass w * chi (t-totalVar w) := by
    intro i
    cases k with
    | zero => exact Fin.elim0 i
    | succ k => exact moment i t
  have h₂ : Integrable (fun w : Fin k → ℝ => mass w * chi (t-totalVar w)) :=
    product_int (chi_meas.comp (measurable_const.sub sum_meas)) (fun _ => chi_abs _)
  have h₃ := fun i (_ : i ∈ (univ:Finset (Fin k))) => product_moment_int i t
  rw [kernel,← integral_mul_const]
  calc
    _ = ∫ w : Fin k → ℝ, ((∑ i, mass w * rho (t-totalVar w) * w i) +
        mass w * chi (t-totalVar w)) := by
      apply integral_congr_ae
      filter_upwards with w
      rw [←mul_sum,←rho_chi]
      unfold totalVar
      ring
    _ = _ := by
      rw [integral_add (integrable_finsetSum _ h₃) h₂,integral_finsetSum _ h₃]
      simp only [h₁,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]
      ring

end MarkerConst
end
