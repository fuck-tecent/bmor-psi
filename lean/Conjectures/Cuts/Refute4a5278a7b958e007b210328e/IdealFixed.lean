import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.IdealLower
open MeasureTheory Set Real Filter
noncomputable section

namespace Shift18.Ideal

theorem fixed_coeff (G : ℂ → ℂ) (K : ℕ) (c y L B : ℝ)
    (hy : 100 ≤ y) (ha : 20000 ≤ Real.log K) (hl : Real.log K ≤ L)
    (hly : Real.log y ≤ Real.log K) (hb : 0 < B)
    (heb : B = Real.log K-b y) :
    let R := fun σ : ℝ => T L 0 (ideal G K c y σ)
    ContinuousOn R seg ∧
    (∫ σ in seg, e (4*σ) * R σ) =
      e (-4*P G c y)*((B:ℂ)*(2*wave (fun _ => 1) 0 (L-4*B))) := by
  intro R
  obtain ⟨hf,S,hs,_,_⟩ := shifted_count y (Real.log K) L hy hly ha hl
  let U := fun z : ℂ => Complex.exp (Complex.I * (SM23.th G y + (b y:ℂ)*z)) * 2
  have hu : ∀ z, AnalyticAt ℂ U z ∧ U z ≠ 0 := by
    intro z
    exact ⟨by unfold U; fun_prop,mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)⟩
  let Z₀ := T L 0 (shiftedZ y)
  let W₀ := fun σ => CosGrid.sumG (P G c y) B L 0 σ
  have hw : Continuous W₀ := CosGrid.cont_grid _ _ _ continuous_const
  have ht : EqOn R (fun σ => Z₀ + W₀ σ) seg := by
    intro σ hσ
    unfold R
    rw [spec,←heb]
    refine (split (P := P G c y) (h := 0) hb hσ hu hf hs).trans ?_
    rw [CosGrid.trace_eq _ _ _ _ hσ hb (by linarith) (by norm_num)]
  refine ⟨(continuousOn_const.add hw.continuousOn).congr ht,?_⟩
  have he : (∫ σ in seg, e (4*σ) * R σ) =
      ∫ σ in seg, e (4*σ)*Z₀ + e (4*σ)*W₀ σ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro σ hσ
    dsimp only
    rw [ht hσ,mul_add]
  have hp : Continuous (fun t : ℝ => e (4*t)) := e_cont.comp (by fun_prop)
  have i1 : Integrable (fun σ => e (4*σ) * Z₀) (volume.restrict seg) :=
    (hp.mul continuous_const).integrableOn_Icc
  have i2 : Integrable (fun σ => e (4*σ) * W₀ σ) (volume.restrict seg) :=
    (hp.mul hw).integrableOn_Icc
  rw [he,integral_add i1 i2,integral_mul_const,exp_integral,zero_mul,zero_add]
  exact CosGrid.flat _ _ _ hb
end Shift18.Ideal
namespace Shift18

theorem ideal_lower_fixed (G : ℂ → ℂ) (_hG : SM23.IsLogGamma G)
    (ω : ℝ) (hw : wave (fun _ => 1) 0 ω ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ K : ℕ in atTop, ∀ c y : ℝ, 100 ≤ y → y ≤ K →
      Real.log K/3 ≤ Real.log K-b y → Real.log K ≤ l G K → l G K ≤ 3*Real.log K →
      |l G K -4*(Real.log K-b y)-ω| ≤ d →
      IntegrableOn (fun σ : ℝ => T (l G K) 0 (ideal G K c y σ)) seg ∧
      d*Real.log K ≤ ‖∫ σ in seg, e (4*σ)*T (l G K) 0 (ideal G K c y σ)‖ := by
  let F₀ := wave (fun _ => 1) 0
  have hf : Continuous F₀ := wave_cont _ _ continuous_const
  have hp : 0 < ‖F₀ ω‖ := norm_pos_iff.mpr hw
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hf.norm.continuousAt (x := ω))
    _ (half_pos hp)
  let d := min (δ/2) (‖F₀ ω‖/3)
  have hd : 0 < d := by unfold d;positivity
  have hlog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨d,hd,?_⟩
  filter_upwards [hlog.eventually (eventually_ge_atTop 20000)] with K hA
  intro c y hy hyK hb hl _ hω
  let B := Real.log K-b y
  have hb' : 0 < B := by unfold B;linarith
  obtain ⟨hc,he⟩ := Ideal.fixed_coeff G K c y (l G K) B hy hA hl
    (Real.log_le_log (by linarith) hyK) hb' rfl
  refine ⟨hc.integrableOn_Icc,?_⟩
  rw [he,norm_mul,e_norm,one_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hb',norm_mul]
  have hh := h (x := l G K-4*B) (by
    rw [Real.dist_eq];exact lt_of_le_of_lt (hω.trans (min_le_left _ _)) (by linarith))
  rw [Real.dist_eq,abs_lt] at hh
  have hle : 3*d ≤ 2*‖F₀ (l G K-4*B)‖ := by
    linarith [hh.1,show d ≤ ‖F₀ ω‖/3 from min_le_right _ _]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hb'.le)
  have hb'' : Real.log K/3 ≤ B := hb
  nlinarith [mul_le_mul_of_nonneg_left hb'' hd.le]

end Shift18
