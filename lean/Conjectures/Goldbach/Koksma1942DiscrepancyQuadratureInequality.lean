import Mathlib
open Finset Set MeasureTheory
theorem Conjectures.Goldbach.Koksma1942DiscrepancyQuadratureInequality : (letI := Classical.propDecidable;
∀ (N : ℕ), 1 ≤ N →
  ∀ (x : Fin N → ℝ), (∀ n : Fin N, 0 ≤ x n ∧ x n < 1) →
    ∀ (D : ℝ), 0 ≤ D →
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |(((Finset.univ.filter (fun n : Fin N => x n < u)).card : ℝ) / (N : ℝ)) - u| ≤ D) →
      ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f →
        |((Finset.sum Finset.univ (fun n : Fin N => f (x n))) / (N : ℝ)) -
          (∫ t in (0 : ℝ)..1, f t)| ≤
          D * (∫ t in (0 : ℝ)..1, |deriv f t|)) := by
  classical
  intro N hN x hx D hD discrepancy f hf
  let I := Set.Ioc (0:ℝ) 1
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have cd := hf.continuous_deriv le_rfl
  have diff := hf.differentiable (by decide : (1:WithTop ℕ∞) ≠ 0)
  let row := fun n : Fin N => (Set.Ioc (x n) 1).indicator (deriv f)
  have idf : IntegrableOn (deriv f) I := cd.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ir (n) : IntegrableOn (row n) I := idf.indicator measurableSet_Ioc
  have base (n) : (∫ t in I,row n t) = f 1 - f (x n) := by
    have hsub : Set.Ioc (x n) 1 ⊆ I := fun y h => ⟨(hx n).1.trans_lt h.1,h.2⟩
    dsimp only [row]
    rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr hsub,
      ←intervalIntegral.integral_of_le (hx n).2.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (diff t).hasDerivAt)
      (cd.intervalIntegrable ..)
  let g := fun t : ℝ => t*deriv f t
  have cg : Continuous g := continuous_id.mul cd
  have ig : IntegrableOn g I := cg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ibp : (∫ t in I,g t) = f 1 - ∫ t in I,f t := by
    have tmp : (∫ t in (0:ℝ)..1, f t+g t) = 1*f 1-0*f 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => t*f t)
      · intro t _
        simpa only [Pi.mul_def,one_mul,id_eq,g] using! (hasDerivAt_id t).mul (diff t).hasDerivAt
      · exact (hf.continuous.add cg).intervalIntegrable ..
    rw [intervalIntegral.integral_of_le zero_le_one,integral_add (hf.continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ig] at tmp
    linarith only [tmp]
  let v := fun t : ℝ => (∑ n, row n t)/(N:ℝ)-g t
  have iv : IntegrableOn v I := ((integrable_finsetSum (s:=Finset.univ) fun n _ => ir n).div_const _).sub ig
  have identity : (∫ t in I,v t) = (∫ t in I,f t) - (∑ n,f (x n))/(N:ℝ) := by
    dsimp only [v]
    rw [integral_sub ((integrable_finsetSum (s:=Finset.univ) fun n _ => ir n).div_const _) ig,
      integral_div,integral_finsetSum _ (fun n _ => ir n),ibp]
    simp_rw [base]
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp <;> ring
  have pt (t) (ht : t ∈ I) : |v t| ≤ D*|deriv f t| := by
    have one (n) : row n t = if x n<t then deriv f t else 0 := by
      simp [row,Set.indicator_apply,Set.mem_Ioc,ht.2]
    dsimp only [v,g]
    simp_rw [one]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rw [show ((#(Finset.univ.filter (fun n => x n < t)):ℝ)*deriv f t)/(N:ℝ)-t*deriv f t =
      (((#(Finset.univ.filter (fun n => x n < t)):ℝ)/(N:ℝ))-t)*deriv f t by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (discrepancy t ht.1.le ht.2) (abs_nonneg _)
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    abs_sub_comm,←identity]
  calc
    _ ≤ ∫ t in I,|v t| := by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume.restrict I) v)
    _ ≤ ∫ t in I,D*|deriv f t| := setIntegral_mono_on iv.abs (idf.abs.const_mul D) measurableSet_Ioc pt
    _ = _ := integral_const_mul ..

