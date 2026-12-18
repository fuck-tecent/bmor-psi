import Conjectures.TriangleLogSaving.SM12.Defs

open Filter MeasureTheory Set

noncomputable section

namespace Mesh12.Jensen

private theorem avg_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (z : ℂ) (r : ℝ) :
    Real.circleAverage f z r = (2 * Real.pi)⁻¹ •
      ∫ a in Ioc (0 : ℝ) (2 * Real.pi), f (z + circleMap 0 r a) := by
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)]
  simp only [circleMap, zero_add]

private theorem shift_average (w : ℂ → ℂ) (hw : Continuous w) (hck : HasCompactSupport w)
    (f : ℂ → ℝ) (hf : Integrable f) (r : ℝ) :
    Integrable (fun z => ((Real.circleAverage f z r : ℝ) : ℂ) * w z) ∧
    Integrable (fun z => (f z : ℂ) * Real.circleAverage w z r) ∧
    (∫ z : ℂ, ((Real.circleAverage f z r : ℝ) : ℂ) * w z) =
      ∫ z : ℂ, (f z : ℂ) * Real.circleAverage w z r := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let u : ℝ → ℂ := circleMap 0 r
  let fc : ℂ → ℂ := Complex.ofReal ∘ f
  have hu : Continuous u := continuous_circleMap _ _
  have hfc : Integrable fc := Complex.ofRealCLM.integrable_comp hf
  obtain ⟨C, hC⟩ := hck.exists_bound_of_continuous hw
  let fl : ℂ × ℝ → ℂ := fun z => fc (z.1 + u z.2)
  have hp (a : ℝ) : MeasurePreserving (fun z : ℂ => z + u a) volume volume :=
    measurePreserving_add_right _ _
  have hfl : Integrable fl ((volume : Measure ℂ).prod ν) := by
    have hq : QuasiMeasurePreserving (fun z : ℂ × ℝ => z.1 + u z.2)
        ((volume : Measure ℂ).prod ν) volume :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop)
        (ae_of_all _ fun a => (hp a).quasiMeasurePreserving)
    apply (integrable_prod_iff' (hfc.aestronglyMeasurable.comp_quasiMeasurePreserving hq)).2
    refine ⟨ae_of_all _ (fun a => (hp a).integrable_comp_of_integrable hfc), ?_⟩
    have hnorm (a : ℝ) : (∫ z : ℂ, ‖fc (z + u a)‖) = ∫ z : ℂ, ‖fc z‖ :=
      integral_add_right_eq_self (fun z : ℂ => ‖fc z‖) (u a)
    exact (integrable_const (∫ z : ℂ, ‖fc z‖)).congr (ae_of_all _ fun a => (hnorm a).symm)
  let gl : ℂ × ℝ → ℂ := fun z => fl z * w z.1
  let gr : ℂ × ℝ → ℂ := fun z => fc z.1 * w (z.1 - u z.2)
  have hgl : Integrable gl ((volume : Measure ℂ).prod ν) :=
    hfl.mul_bdd (hw.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun z => hC z.1)
  have hgr : Integrable gr ((volume : Measure ℂ).prod ν) :=
    (hfc.comp_fst ν).mul_bdd (by dsimp [u]; fun_prop) (ae_of_all _ fun z => hC (z.1 - u z.2))
  let a₀ : ℝ := (2 * Real.pi)⁻¹
  have hgl_value (z : ℂ) : a₀ • (∫ a, gl (z,a) ∂ν) = ((Real.circleAverage f z r : ℝ) : ℂ) * w z := by
    rw [avg_integral, smul_eq_mul, Complex.ofReal_mul]
    simp only [gl, fl, fc, Function.comp_apply, integral_mul_const, integral_complex_ofReal,
      Complex.real_smul, mul_assoc]
    rfl
  have hgr_value (z : ℂ) : a₀ • (∫ a, gr (z,a) ∂ν) = (f z : ℂ) * Real.circleAverage w z r := by
    rw [← Real.circleAverage_neg_radius (R := r), avg_integral]
    simp only [gr, fc, Function.comp_apply, integral_const_mul, mul_smul_comm]
    congr 2
    simp [circleMap, u, sub_eq_add_neg, ν]
  refine ⟨(hgl.integral_prod_left.smul a₀).congr (ae_of_all _ hgl_value),
    (hgr.integral_prod_left.smul a₀).congr (ae_of_all _ hgr_value), ?_⟩
  simp_rw [← hgl_value, ← hgr_value, integral_smul]
  congr 1
  rw [integral_integral_swap (f := fun z a => gl (z,a)) hgl,
    integral_integral_swap (f := fun z a => gr (z,a)) hgr]
  apply integral_congr_ae (ae_of_all _ fun a => ?_)
  calc
    (∫ z : ℂ, gl (z,a)) = ∫ z : ℂ, gr (z+u a,a) := by
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      simp [gl, gr, fl]
    _ = _ := integral_add_right_eq_self (fun z : ℂ => gr (z,a)) (u a)

theorem shift (w : ℂ → ℂ) (hw : Continuous w) (hck : HasCompactSupport w)
    (f : ℂ → ℝ) (hf : Integrable f) (r : ℝ) :
    Integrable (fun z => ((Real.circleAverage f z r - f z : ℝ) : ℂ) * w z) ∧
    (∫ z : ℂ, ((Real.circleAverage f z r - f z : ℝ):ℂ) * w z) =
      ∫ z : ℂ, (f z:ℂ) * (Real.circleAverage w z r - w z) := by
  obtain ⟨C,hC⟩ := hck.exists_bound_of_continuous hw
  have hfc : Integrable (fun z => (f z : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hprod : Integrable (fun z => (f z : ℂ)*w z) :=
    hfc.mul_bdd hw.aestronglyMeasurable (ae_of_all _ hC)
  obtain ⟨hl, hr, he⟩ := shift_average w hw hck f hf r
  simp only [Complex.ofReal_sub, sub_mul, mul_sub]
  exact ⟨hl.sub hprod, by rw [integral_sub hl hprod, integral_sub hr hprod, he]⟩

theorem shift_int (w : ℂ → ℂ) (hw : Continuous w) (hck : HasCompactSupport w)
    (f : ℂ → ℝ) (hf : Integrable f) (r : ℝ) :
    Integrable (fun z => (f z : ℂ) * (Real.circleAverage w z r - w z)) := by
  obtain ⟨C,hC⟩ := hck.exists_bound_of_continuous hw
  have hfc : Integrable (fun z => (f z : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have hprod : Integrable (fun z => (f z : ℂ)*w z) :=
    hfc.mul_bdd hw.aestronglyMeasurable (ae_of_all _ hC)
  rw [show (fun z => (f z : ℂ) * (Real.circleAverage w z r - w z)) =
    (fun z => (f z : ℂ) * Real.circleAverage w z r) - (fun z => (f z : ℂ) * w z) by
      ext z; exact mul_sub _ _ _]
  exact (shift_average w hw hck f hf r).2.1.sub hprod

theorem second {w : ℂ → ℂ} (hw : Continuous w) {C : ℝ}
    (h : ∀ z u : ℂ, ‖u‖ ≤ 1 → ‖w (z+u)+w (z-u)-2*w z‖ ≤ C * ‖u‖^2)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (z : ℂ) :
    ‖Real.circleAverage w z r - w z‖ ≤ C * r^2 := by
  let p : ℝ → ℂ := fun a => w (z + circleMap 0 r a)
  let m : ℝ → ℂ := fun a => w (z - circleMap 0 r a)
  let b : ℝ → ℂ := fun a => p a + m a - 2*w z
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hm : Continuous m := by dsimp [m]; fun_prop
  have hb : Continuous b := (hp.add hm).sub continuous_const
  have hpi : IntervalIntegrable p volume 0 (2*Real.pi) := hp.intervalIntegrable _ _
  have hmi : IntervalIntegrable m volume 0 (2*Real.pi) := hm.intervalIntegrable _ _
  have hbi : Integrable b ν :=
    ((hb.intervalIntegrable 0 (2*Real.pi)).1)
  let a₀ : ℝ := (2*Real.pi)⁻¹
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hv : ν.real univ = 2*Real.pi := by
    simp [ν, Real.volume_Ioc, measureReal_def, Real.pi_nonneg]
  have hpm : a₀ • (∫ a, p a ∂ν) = Real.circleAverage w z r := by
    rw [avg_integral]
  have hmm : a₀ • (∫ a, m a ∂ν) = Real.circleAverage w z r := by
    rw [← Real.circleAverage_neg_radius (R := r), avg_integral]
    congr 2
    simp [circleMap, m, sub_eq_add_neg]
  have hbint : a₀ • (∫ a, b a ∂ν) = 2 * (Real.circleAverage w z r - w z) := by
    have he (W : ℂ) : a₀ • ((2*Real.pi) • W) = W := by
      rw [← smul_assoc, smul_eq_mul, show a₀ * (2*Real.pi) = 1 by
        dsimp [a₀]; exact inv_mul_cancel₀ (by positivity), one_smul]
    change a₀ • (∫ a, (p+m) a - 2*w z ∂ν) = _
    have hp' : Integrable p ν := hpi.1
    have hm' : Integrable m ν := hmi.1
    rw [integral_sub (hp'.add hm') (integrable_const _)]
    change a₀ • ((∫ a, p a + m a ∂ν) - (∫ _ : ℝ, 2*w z ∂ν)) = _
    rw [integral_add hp' hm', integral_const, hv, smul_sub, smul_add, hpm, hmm, he]
    ring
  have hnorm (a : ℝ) : ‖b a‖ ≤ C*r^2 := by
    have hu : ‖circleMap 0 r a‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    simpa only [b, p, m, hu] using h z (circleMap 0 r a) (hu.le.trans hr1)
  have heft : ‖a₀ • (∫ a, b a ∂ν)‖ ≤ C*r^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha₀]
    have h1 := integral_mono (hbi.norm) (integrable_const (C*r^2)) hnorm
    have hh := (norm_integral_le_integral_norm b).trans h1
    have hh' := mul_le_mul_of_nonneg_left hh ha₀.le
    simpa only [integral_const, hv, smul_eq_mul, ← mul_assoc,
      show a₀ * (2*Real.pi) = 1 by dsimp [a₀]; exact inv_mul_cancel₀ (by positivity),
      one_mul] using hh'
  rw [hbint, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num] at heft
  nlinarith [norm_nonneg (Real.circleAverage w z r - w z)]

end Mesh12.Jensen
