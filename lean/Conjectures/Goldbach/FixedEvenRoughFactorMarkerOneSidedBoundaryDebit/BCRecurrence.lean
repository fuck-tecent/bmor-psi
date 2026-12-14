import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCFubini
open MeasureTheory Finset Filter Real
open scoped Classical
noncomputable section
namespace MarkerConst
variable {k : ℕ} {t : ℝ}

lemma chi_int : Integrable chi := by
  have he : chi = (Set.Icc ν (1:ℝ)).indicator (fun _ => (1:ℝ)) := by
    funext s
    by_cases h : s ∈ Set.Icc ν (1:ℝ) <;> simp [chi,h]
  rw [he]
  exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc

lemma chi_identity (k : ℕ) (ht : t ≤ 1) :
    (∫ s, kernel k s * chi (t-s)) =
      ∫ s in Set.Icc (((k+1:ℕ):ℝ)*ν) (t-ν), kernel k s := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases he : s ∈ Set.Icc (((k+1:ℕ):ℝ)*ν) (t-ν)
  · have hv : t-s ∈ Set.Icc ν 1 := by
      have h₀ : 0 ≤ ((k+1:ℕ):ℝ)*ν := mul_nonneg (by positivity) nu_pos.le
      exact ⟨by linarith [he.2],by linarith [he.1]⟩
    rw [Set.indicator_of_mem he,chi,ite_eq_left hv,mul_one]
  rw [Set.indicator_of_notMem he,chi]
  split
  · rename_i h
    rw [kernel_zero (k:=k) (t:=s) (fun hh => he ⟨hh.1,by linarith [h.1]⟩),zero_mul]
  rw [mul_zero]

lemma recurrence (k : ℕ) (ht : t ≤ 1) :
    kernel (k+1) t * t =
      ((k+2:ℕ):ℝ) * ∫ s in Set.Icc (((k+1:ℕ):ℝ)*ν) (t-ν), kernel k s := by
  have hi := ((volume : Measure ℝ).measurePreserving_sub_left t).integrable_comp_of_integrable chi_int
  have he := push k (H:=fun s => chi (t-s)) hi
    (chi_meas.comp (measurable_const.sub measurable_id)) (fun _ => chi_abs _)
  rw [moment_all,he,chi_identity k ht]

lemma kernel_first (ht : t ≤ 1) : kernel 0 t = F 1 t := by
  have he : kernel 0 t = rho t := by simp [kernel,mass,totalVar,measureReal_def,volume_pi]
  rw [he,F,C,rho]
  by_cases h : ν ≤ t
  · rw [ite_eq_left (show t ∈ Set.Icc ν 1 from ⟨h,ht⟩),ite_eq_left h,one_div]
  rw [ite_eq_right (show t ∉ Set.Icc ν 1 from fun h' => h h'.1),ite_eq_right h,zero_div]

theorem kernel_formula (k : ℕ) (ht : t ≤ 1) :
    kernel k t = ((k+1).factorial:ℝ) * F (k+1) t := by
  induction k generalizing t with
  | zero => simpa using kernel_first ht
  | succ k ih =>
    by_cases h : ((k+2:ℕ):ℝ)*ν ≤ t
    · have ht' : 0 < t := (mul_pos (by positivity) nu_pos).trans_le h
      have hh := recurrence k ht
      have he : (∫ s in Set.Icc (((k+1:ℕ):ℝ)*ν) (t-ν), kernel k s) =
          ((k+1).factorial:ℝ)*C (k+2) t := by
        rw [C,← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        exact ih (by linarith [nu_pos,hs.2])
      rw [he] at hh
      rw [F,Nat.factorial_succ,Nat.cast_mul,← mul_div_assoc,eq_div_iff ht'.ne']
      exact hh.trans (mul_assoc ..).symm
    have he : t-ν < ((k+1:ℕ):ℝ)*ν := by push_cast at h ⊢;linarith
    rw [kernel_zero (k:=k+1) (t:=t) (fun ht' => h ht'.1), F, C,
      Set.Icc_eq_empty_of_lt he]
    simp

end MarkerConst
end
