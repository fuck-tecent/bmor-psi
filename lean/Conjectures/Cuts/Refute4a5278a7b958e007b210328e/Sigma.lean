import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.SigmaMoment
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.SigmaTri

noncomputable section
open MeasureTheory Metric Set Filter
namespace Shift18
open Sig

theorem sigma_uniform : ∃ D : ℝ, 0<D ∧ ∀ (A B C : ℂ) (f : ℂ → ℂ),
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    0 < m → AnalyticOnNhd ℂ f (closedBall 0 40) →
    (∀ z ∈ closedBall (0:ℂ) 40, ‖f z - tri A B C z‖ ≤ m/10) →
    IntegrableOn (fun σ : ℝ => Real.log ‖f σ‖) (Icc 0 (2*Real.pi)) ∧
    (∫ σ : ℝ in Icc 0 (2*Real.pi), (Real.log ‖f σ‖-Real.log m)^2) ≤ D := by
  obtain ⟨D,hD,H⟩ := Sig.uniform
  refine ⟨D,hD,?_⟩
  intro A B C f m hm hf he
  obtain ⟨z,hz⟩ := tri_good A B C f hm hf he
  exact ⟨(H hz).int hz,(H hz).2.2⟩

private lemma log_dir {u v m T : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < m) (hT : 0 < T) (hd : u-v ≤ (Real.exp (-T)/T)*m) :
    T * (Real.log u - Real.log v) ≤
      1 + 2*((Real.log u - Real.log m)^2+(Real.log v - Real.log m)^2) := by
  let a := Real.log u - Real.log m
  let b := Real.log v - Real.log m
  by_cases h : v ≤ Real.exp (-T)*m
  · have hh := Real.log_le_log hv h
    rw [Real.log_mul (Real.exp_pos _).ne' hm.ne',Real.log_exp] at hh
    have hb : T ≤ -b := by unfold b;linarith
    have hd' := pow_le_pow_left₀ hT.le hb 2
    have he : Real.log u - Real.log v = a-b := by unfold a b;ring
    change T * (Real.log u - Real.log v) ≤ 1+2*(a^2+b^2)
    rw [he]
    nlinarith only [hd',sq_nonneg (a-T),sq_nonneg (b+T),sq_nonneg a,sq_nonneg b]
  · have hv' : Real.exp (-T)*m ≤ v := le_of_not_ge h
    have hv'' := (mul_le_mul_of_nonneg_left hd hT.le).trans
      (show T * (Real.exp (-T)/T*m) ≤ v by
        rw [←mul_assoc,mul_div_cancel₀ _ hT.ne']
        exact hv')
    have hb : T * (u/v - 1) ≤ 1 := by
      apply (mul_le_mul_iff_left₀ hv).mp
      rw [mul_assoc, sub_mul,div_mul_cancel₀ _ hv.ne',one_mul]
      exact hv''
    have hu' := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at hu'
    exact ((mul_le_mul_of_nonneg_left hu' hT.le).trans hb).trans
      (le_add_of_nonneg_right (by positivity))

private lemma log_bound {u v m T : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hm : 0 < m) (hT : 0 < T) (hd : |u-v| ≤ (Real.exp (-T)/T)*m) :
    T * |Real.log u - Real.log v| ≤
      1 + 2*((Real.log u - Real.log m)^2+(Real.log v - Real.log m)^2) := by
  rcases le_total (Real.log v) (Real.log u) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_dir hu hv hm hT ((le_abs_self _).trans hd)
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,add_comm ((Real.log u - Real.log m)^2)]
    exact log_dir hv hu hm hT ((le_abs_self _).trans (by rwa [abs_sub_comm]))

private lemma log_close {f g : ℂ → ℂ} {m D T : ℝ}
    {z w : ℂ} (hf : Good f m z) (hg : Good g m w)
    (cf : Control f m D) (cg : Control g m D) (hT : 0 < T)
    (he : ∀ z ∈ disk, ‖f z-g z‖ ≤ Real.exp (-T)/T*m) :
    T * (∫ σ : ℝ, |Real.log ‖f σ‖-Real.log ‖g σ‖| ∂μ) ≤ 7+2*(D+D) := by
  have hu : Integrable (fun t => (W f m t)^2 + (W g m t)^2) μ := cf.2.1.add cg.2.1
  have hv : Integrable (fun t : ℝ => |Real.log ‖f t‖-Real.log ‖g t‖|) μ :=
    ((cf.int hf).sub (cg.int hg)).abs
  have hb : Integrable (fun t => 1+2*((W f m t)^2+(W g m t)^2)) μ :=
    (integrable_const _).add (hu.const_mul 2)
  rw [←integral_const_mul]
  refine (integral_mono_ae (hv.const_mul T) hb ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume)
      (show MeasurableSet seg from measurableSet_Icc),cf.1,cg.1] with t ht hx hy
    exact log_bound hx hy hf.pos hT ((abs_norm_sub_norm_le _ _).trans (he _ (in_disk ht)))
  · rw [integral_add (integrable_const _) (hu.const_mul 2),integral_const,smul_eq_mul,
      integral_const_mul,integral_add cf.2.1 cg.2.1,mul_one]
    exact add_le_add mass_seg (mul_le_mul_of_nonneg_left (add_le_add cf.2.2 cg.2.2) (by norm_num))

theorem sigma_stable (δ : ℝ) (hd : 0<δ) : ∃ ε : ℝ, 0<ε ∧ ∀ (A B C : ℂ) (f : ℂ → ℂ),
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    0 < m → AnalyticOnNhd ℂ f (closedBall 0 40) →
    (∀ z ∈ closedBall (0:ℂ) 40, ‖f z - tri A B C z‖ ≤ ε*m) →
    (∫ σ : ℝ in Icc 0 (2*Real.pi), |Real.log ‖f σ‖-Real.log ‖tri A B C σ‖|) ≤ δ := by
  obtain ⟨D,hD,H⟩ := Sig.uniform
  let T := (7+2*(D+D))/δ
  have ht : 0 < T := by unfold T;positivity
  refine ⟨min (1/10) (Real.exp (-T)/T),by positivity,?_⟩
  intro A B C f m hm hf he
  obtain ⟨z,hz⟩ := tri_good A B C f hm hf (by
    intro t h
    apply (he t h).trans
    change min (1/10) (Real.exp (-T)/T)*m ≤ m/10
    rw [div_eq_inv_mul m]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by norm_num)) hm.le)
  obtain ⟨w,hw⟩ := tri_good A B C _ hm (tri_diff A B C)
    (fun _ _ => by rw [sub_self,norm_zero];exact div_nonneg hm.le (by norm_num))
  apply (mul_le_mul_iff_right₀ ht).mp
  have hh : T*δ = 7+2*(D+D) := div_mul_cancel₀ _ hd.ne'
  rw [hh]
  exact log_close hz hw (H hz) (H hw) ht (fun t h =>
    (he t h).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le))

end Shift18
