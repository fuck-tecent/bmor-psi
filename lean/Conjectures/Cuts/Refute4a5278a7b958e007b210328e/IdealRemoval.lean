import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.IdealSplit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.GShift

open scoped Classical
open MeasureTheory Set Real Filter
noncomputable section
namespace Shift18.Ideal

lemma w_eq (L h : ℝ) (z : ℂ) :
    w L h z = (((g (z.re+h)):ℂ) * (Mesh12.h (L*z.im):ℂ)) * e (L*z.re) := by
  unfold w Mesh12.w Mesh12.g g e
  rw [sub_neg_eq_add, Complex.ofReal_mul]

lemma cosh_bound (x : ℝ) (hx : |x| ≤ 2) : ‖(Mesh12.h x : ℂ)‖ ≤ Real.exp 2 := by
  have h : |Mesh12.g (max 0 (2*|x|-1))| ≤ 1 := by
    unfold Mesh12.g
    split
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact Real.cos_sq_le_one _
    · norm_num
  have hh : Real.cosh x ≤ Real.exp 2 := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (abs_le.mp hx).2,
      Real.exp_le_exp.mpr (show -x ≤ 2 by linarith [(abs_le.mp hx).1])]
  rw [Complex.norm_real,Real.norm_eq_abs,Mesh12.h,abs_mul,abs_of_pos (Real.cosh_pos x)]
  exact (mul_le_mul_of_nonneg_left h (Real.cosh_pos x).le).trans (by rwa [mul_one])

lemma w_sub {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ∈ D L) (h : ℝ) :
    ‖w L h z - w L 0 z‖ ≤ |h| * Real.exp 2 := by
  have ht : |L*z.im| ≤ 2 := by
    rw [abs_mul,abs_of_pos hL,mul_comm];exact (le_div_iff₀ hL).mp hz.2
  rw [w_eq,w_eq,add_zero,←sub_mul,←sub_mul,norm_mul,e_norm,mul_one,norm_mul,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul ?_ (cosh_bound _ ht) (norm_nonneg _) (abs_nonneg _)
  simpa only [add_sub_cancel_left] using g_lip (z.re+h) z.re

lemma exp_integral : (∫ σ in seg, e (4*σ)) = 0 := by
  have he : (fun σ : ℝ => e (4*σ)) =
      (fun σ : ℝ => Complex.exp ((4*Complex.I)*(σ:ℂ))) := by
    funext σ
    unfold e
    congr 1
    push_cast
    ring
  rw [he,seg,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity),
    integral_exp_mul_complex (by exact mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  have h : (4*Complex.I)*(↑(2*π:ℝ):ℂ) =
      (↑(4:ℤ):ℂ) * (2*(π:ℂ)*Complex.I) := by push_cast;ring
  rw [h,Complex.exp_int_mul_two_pi_mul_I]
  simp

lemma expand (L h : ℝ) {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : ∀ z ∈ D L, AnalyticAt ℂ f z)
    (hs : ∀ z ∈ D L, f z = 0 → z ∈ S)
    (hd : ∀ z ∈ S, z ∈ D L) :
    T L h f = ∑ z ∈ S, (analyticOrderNatAt f z:ℂ) * w L h z := by
  change (∑ᶠ z, entry L h f z) = _
  rw [finsum_eq_sum_of_support_subset _ (support hf hs)]
  exact Finset.sum_congr rfl (fun z hz => by rw [entry,ite_eq_left (hd z hz)])

lemma cont (L A : ℝ) {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : ∀ z ∈ D L, AnalyticAt ℂ f z)
    (hs : ∀ z ∈ D L, f z = 0 → z ∈ S)
    (hd : ∀ z ∈ S, z ∈ D L) :
    Continuous (fun σ : ℝ => T L (σ/A) f) := by
  simp_rw [fun h => expand L h hf hs hd]
  apply continuous_finsetSum
  intro z _
  simp_rw [w_eq]
  have hg := g_cont.comp (show Continuous (fun σ : ℝ => z.re+σ/A) by fun_prop)
  exact continuous_const.mul (((Complex.continuous_ofReal.comp hg).mul continuous_const).mul
    continuous_const)

lemma lim_bound {L A : ℝ} (hL : 0 < L) (ha : 0 < A) {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : ∀ z ∈ D L, AnalyticAt ℂ f z)
    (hs : ∀ z ∈ D L, f z = 0 → z ∈ S)
    (hd : ∀ z ∈ S, z ∈ D L)
    (hn : (∑ z ∈ S, (analyticOrderNatAt f z : ℝ)) ≤ 1000*A) :
    ‖∫ σ in seg, e (4*σ) * T L (σ/A) f‖ ≤ 49000 * Real.exp 2 := by
  have h0 : (∫ σ in seg, e (4*σ) * T L 0 f) = 0 := by
    rw [integral_mul_const,exp_integral,zero_mul]
  have h1 : Integrable (fun σ => e (4*σ) * T L (σ/A) f) (volume.restrict seg) :=
    ((e_cont.comp (by fun_prop)).mul (cont L A hf hs hd)).integrableOn_Icc
  have h2 : Integrable (fun σ => e (4*σ) * T L 0 f) (volume.restrict seg) :=
    ((e_cont.comp (by fun_prop)).mul continuous_const).integrableOn_Icc
  rw [←sub_zero (∫ σ in seg, e (4*σ) * T L (σ/A) f),←h0,←integral_sub h1 h2]
  have hμ : volume.real seg ≤ 7 := by
    rw [seg,Real.volume_real_Icc]
    exact max_le (by linarith [pi_lt_d2]) (by norm_num)
  refine (norm_setIntegral_le_of_norm_le_const (C := 7000 * Real.exp 2)
    (isCompact_Icc.measure_lt_top) ?_).trans ?_
  · intro σ hσ
    rw [←mul_sub,norm_mul,e_norm,one_mul,expand _ _ hf hs hd,expand _ _ hf hs hd,
      ←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ z ∈ S, (analyticOrderNatAt f z : ℝ) * (|σ/A| * Real.exp 2) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [←mul_sub,norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (w_sub hL (hd z hz) _) (by positivity)
      _ ≤ 1000*A*(|σ/A| * Real.exp 2) := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ 7000*Real.exp 2 := by
        rw [abs_div,abs_of_pos ha,abs_of_nonneg hσ.1]
        have he : 1000*A*(σ/A*Real.exp 2) = 1000*σ*Real.exp 2 := by field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (by linarith [hσ.2,pi_lt_d2]) (by positivity)
  · exact (mul_le_mul_of_nonneg_left hμ (by positivity)).trans (by linarith)

end Shift18.Ideal
