import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Sigma
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.IdealFixed
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ProjectDefs

noncomputable section
open MeasureTheory Metric Set Filter
namespace Shift18

private lemma seg_size : volume.real seg ≤ 7 := by
  rw [seg,Real.volume_real_Icc]
  exact max_le (by linarith [Real.pi_lt_d2]) (by norm_num)

private lemma log_center (f : ℝ → ℝ) (m : ℝ) (hf : Integrable f Sig.μ) :
    ‖coefficient f‖ ≤ ∫ t, |f t - m| ∂Sig.μ := by
  have hp : Continuous (fun t : ℝ => e (4*t)) := e_cont.comp (by fun_prop)
  have hi : Integrable (fun t => e (4*t) * (f t:ℂ)) Sig.μ :=
    hf.ofReal.bdd_mul hp.aestronglyMeasurable (Eventually.of_forall (fun t => (e_norm _).le))
  have hc : Integrable (fun t : ℝ => e (4*t) * (m:ℂ)) Sig.μ :=
    (hp.mul continuous_const).integrableOn_Icc
  have h₀ : (∫ t, e (4*t) * (m:ℂ) ∂Sig.μ) = 0 := by
    rw [integral_mul_const]
    exact congrArg (fun z : ℂ => z * (m:ℂ)) Ideal.exp_integral |>.trans (zero_mul _)
  change ‖∫ t, e (4*t) * (f t:ℂ) ∂Sig.μ‖ ≤ _
  rw [← sub_zero (∫ t, e (4*t) * (f t:ℂ) ∂Sig.μ), ←h₀, ←integral_sub hi hc]
  refine norm_integral_le_of_norm_le (hf.sub (integrable_const m)).abs ?_
  filter_upwards with t
  simp only [←mul_sub, ←Complex.ofReal_sub, norm_mul, e_norm, one_mul,
    Complex.norm_real, Real.norm_eq_abs, le_refl]

theorem log_uniform : ∃ R : ℝ, 0<R ∧ ∀ (A B C : ℂ) (f : ℂ → ℂ),
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    0 < m → AnalyticOnNhd ℂ f (closedBall 0 40) →
    (∀ z ∈ closedBall (0:ℂ) 40, ‖f z-tri A B C z‖ ≤ m/10) →
    (∀ᵐ t : ℝ ∂volume.restrict seg, f t ≠ 0) ∧
    IntegrableOn (fun t : ℝ => Real.log ‖f t‖) seg ∧
    (∫ t : ℝ in seg, |Real.log ‖f t‖|) ≤ R+7*|Real.log m| ∧
    ‖coefficient (fun t : ℝ => Real.log ‖f t‖)‖ ≤ R := by
  obtain ⟨D,hD,H⟩ := Sig.uniform
  refine ⟨D+7,by positivity,?_⟩
  intro A B C f m hm hf he
  obtain ⟨z,hz⟩ := Sig.tri_good A B C f hm hf he
  have ht := H hz
  have hi := ht.int hz
  have hw : Integrable (Sig.W f m) Sig.μ := hi.sub (integrable_const (Real.log m))
  have hb : (∫ t, |Sig.W f m t| ∂Sig.μ) ≤ D+7 := by
    have hj := ht.2.1
    have h₁ : (∫ _ : ℝ, (1:ℝ) ∂Sig.μ) ≤ 7 := by
      change (∫ _ : ℝ in seg, (1:ℝ)) ≤ 7
      rw [setIntegral_const,smul_eq_mul,mul_one]
      exact seg_size
    refine (integral_mono hw.abs (hj.add (integrable_const 1)) ?_).trans ?_
    · intro t
      dsimp only [Pi.add_apply]
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (Sig.W f m t + 1), sq_nonneg (Sig.W f m t - 1)]
    · simp only [Pi.add_apply]
      rw [integral_add hj (integrable_const 1)]
      exact add_le_add ht.2.2 h₁
  refine ⟨ht.1.mono (fun _ ht => norm_pos_iff.mp ht),hi,?_,(log_center _ _ hi).trans hb⟩
  refine (integral_mono hi.abs (hw.abs.add (integrable_const |Real.log m|)) ?_).trans ?_
  · intro t
    dsimp only [Pi.add_apply]
    simpa only [Sig.W,sub_add_cancel] using abs_add_le (Sig.W f m t) (Real.log m)
  · simp only [Pi.add_apply]
    rw [integral_add hw.abs (integrable_const _)]
    apply add_le_add hb
    change (∫ _ : ℝ in seg, |Real.log m|) ≤ _
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right seg_size (abs_nonneg _)

private lemma cos_data (P B : ℝ) (z : ℂ) (hz : |B*z.im| ≤ 5) :
    ∃ A B' : ℂ, (fun t : ℂ => Complex.cos ((P:ℂ)+B*z+t)) = tri A B' 0 ∧
      0 < max (max ‖A‖ ‖B'‖) ‖(0:ℂ)‖ ∧
      |Real.log (max (max ‖A‖ ‖B'‖) ‖(0:ℂ)‖)| ≤ 7 := by
  let x := (P:ℂ) + B*z
  let A := Complex.exp (x * Complex.I)/2
  let A' := Complex.exp (-x * Complex.I)/2
  have he : ‖A‖ = Real.exp (-(B*z.im))/2 := by
    simp [A,x,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have he' : ‖A'‖ = Real.exp (B*z.im)/2 := by
    simp [A',x,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hp : 0 < ‖A‖ := by rw [he]; positivity
  have hl {r : ℝ} (hr : |r| ≤ 5) : |Real.log (Real.exp r/2)| ≤ 7 := by
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hr
    have h₃ := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have h₄ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨A,A',?_,hp.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  · funext t
    change Complex.cos (x+t) = _
    unfold Complex.cos tri A A'
    rw [add_mul x t, neg_add, add_mul (-x) (-t), Complex.exp_add (x*Complex.I), Complex.exp_add (-x*Complex.I)]
    rw [mul_comm t Complex.I, show -t * Complex.I = -Complex.I*t by ring]
    ring
  · rw [norm_zero,max_eq_left (hp.le.trans (le_max_left _ _)), he, he']
    rcases max_choice (Real.exp (-(B*z.im))/2) (Real.exp (B*z.im)/2) with e|e <;> rw [e]
    · exact hl (by simpa using hz)
    · exact hl hz

private lemma cos_logs : ∃ R : ℝ, 0<R ∧ ∀ P B : ℝ, ∀ z : ℂ, |B*z.im| ≤ 5 →
    (∀ᵐ σ : ℝ ∂volume.restrict seg, cosPart P B σ z ≠ 0) ∧
    IntegrableOn (fun t : ℝ => Real.log ‖cosPart P B t z‖) seg ∧
    (∫ t : ℝ in seg, |Real.log ‖cosPart P B t z‖|) ≤ R := by
  obtain ⟨R,hR,H⟩ := log_uniform
  refine ⟨R+49,by positivity,?_⟩
  intro P B z hz
  obtain ⟨A,A',he,hp,hl⟩ := cos_data P B z hz
  have hg : AnalyticOnNhd ℂ (fun t : ℂ => Complex.cos ((P:ℂ)+B*z+t)) (closedBall 0 40) := by
    rw [he]
    exact Sig.tri_diff _ _ _
  have hc := H A A' 0 (fun t : ℂ => Complex.cos ((P:ℂ)+B*z+t)) hp hg (by
    intro t ht
    rw [congrFun he t,sub_self,show ‖(0:ℂ)‖ = 0 by simp]
    exact div_nonneg (le_max_right _ _) (by norm_num))
  exact ⟨hc.1,hc.2.1,hc.2.2.1.trans (by linarith)⟩

theorem cos_uniform : ∃ R : ℝ, 0<R ∧ ∀ P B : ℝ, ∀ z : ℂ, |B*z.im| ≤ 5 →
    IntegrableOn (fun t : ℝ => Real.log ‖cosPart P B t z‖) seg ∧
    (∫ t : ℝ in seg, |Real.log ‖cosPart P B t z‖|) ≤ R := by
  obtain ⟨R,hR,H⟩ := cos_logs
  exact ⟨R,hR,fun P B z hz => (H P B z hz).2⟩

theorem cos_ae (P B : ℝ) (z : ℂ) (hz : |B*z.im| ≤ 5) :
    ∀ᵐ σ : ℝ ∂volume.restrict seg, cosPart P B σ z ≠ 0 := by
  obtain ⟨_,_,H⟩ := cos_logs
  exact (H P B z hz).1

end Shift18
