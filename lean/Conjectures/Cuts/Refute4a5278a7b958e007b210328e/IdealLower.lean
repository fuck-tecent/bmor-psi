import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.IdealRemoval
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.CosBound
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShiftedCount

open Set MeasureTheory Filter Real
noncomputable section
namespace Shift18
namespace Ideal

lemma estimate (G : ℂ → ℂ) (K : ℕ) (c y A L B : ℝ)
    (hy : 100 ≤ y) (ha : 20000 ≤ A) (hl : A ≤ L)
    (hly : Real.log y ≤ A) (hb : 10 ≤ B) (_he : A = Real.log K)
    (heb : B = Real.log K-b y) :
    let C := fun σ : ℝ => T L (σ/A) (cosPart (P G c y) B σ)
    let R := fun σ : ℝ => T L (σ/A) (ideal G K c y σ)
    IntegrableOn R seg ∧
    ‖∫ σ in seg, e (4*σ) * C σ‖ ≤ 49000 * Real.exp 2 + ‖∫ σ in seg, e (4*σ) * R σ‖ := by
  intro C R
  obtain ⟨hf,S,hs,hd,hn⟩ := shifted_count y A L hy hly ha hl
  let Z₀ := fun σ : ℝ => T L (σ/A) (shiftedZ y)
  let U := fun z : ℂ => Complex.exp (Complex.I * (SM23.th G y + (b y:ℂ)*z)) * 2
  have hu : ∀ z, AnalyticAt ℂ U z ∧ U z ≠ 0 := by
    intro z
    exact ⟨by unfold U; fun_prop,mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)⟩
  have hB : 0 < B := by linarith
  have ht : EqOn R (fun σ => Z₀ σ + C σ) seg := by
    intro σ hσ
    unfold R
    rw [spec,←heb]
    exact split hB hσ hu hf hs
  have hz : Continuous Z₀ := cont L A (fun z hz => (hf z hz).1) hs hd
  have hc : ContinuousOn C seg :=
    (CosGrid.cont_grid (P G c y) B L (h := fun σ => σ/A) (by fun_prop)).continuousOn.congr
      (CosGrid.trace_all (P G c y) B L A hb (by linarith) (by linarith))
  refine ⟨((hz.continuousOn.add hc).congr ht).integrableOn_Icc,?_⟩
  have hp : Continuous (fun t : ℝ => e (4*t)) := e_cont.comp (by fun_prop)
  have i1 : Integrable (fun σ => e (4*σ) * Z₀ σ) (volume.restrict seg) :=
    (hp.mul hz).integrableOn_Icc
  have i2 : Integrable (fun σ => e (4*σ) * C σ) (volume.restrict seg) :=
    (hp.continuousOn.mul hc).integrableOn_Icc
  have hh : (∫ σ in seg, e (4*σ) * R σ) =
      (∫ σ in seg, e (4*σ) * Z₀ σ) + ∫ σ in seg, e (4*σ) * C σ := by
    rw [←integral_add i1 i2]
    apply setIntegral_congr_fun measurableSet_Icc
    intro σ hσ
    dsimp only
    rw [ht hσ,mul_add]
  have hk : ‖∫ σ in seg, e (4*σ) * Z₀ σ‖ ≤ 49000 * Real.exp 2 :=
    lim_bound (by linarith) (by linarith) (fun z hz => (hf z hz).1) hs hd hn
  rw [hh,add_comm (49000 * _)]
  refine le_trans ?_ (add_le_add le_rfl hk)
  simpa only [add_sub_cancel_left] using norm_sub_le
    ((∫ σ in seg, e (4*σ) * Z₀ σ) + (∫ σ in seg, e (4*σ) * C σ))
    (∫ σ in seg, e (4*σ) * Z₀ σ)
end Ideal

theorem ideal_lower (G : ℂ → ℂ) (_hG : SM23.IsLogGamma G)
    (ω : ℝ) (hw : wave (fun _ => 1) 0 ω ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ K : ℕ in atTop, ∀ c y : ℝ, 100 ≤ y → y ≤ K →
      Real.log K/3 ≤ Real.log K-b y → Real.log K ≤ l G K → l G K ≤ 3*Real.log K →
      |l G K -4*(Real.log K-b y)-ω| ≤ d →
      IntegrableOn (fun σ : ℝ => T (l G K) (σ/Real.log K) (ideal G K c y σ)) seg ∧
      d*Real.log K ≤ ‖∫ σ in seg, e (4*σ)*T (l G K) (σ/Real.log K) (ideal G K c y σ)‖ := by
  obtain ⟨d,hd,hc⟩ := cos_lower ω hw
  have hlog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨d/6,by positivity,?_⟩
  filter_upwards [hlog.eventually (eventually_ge_atTop 20000),
    hlog.eventually (eventually_ge_atTop (1/d)),hlog.eventually
    (eventually_ge_atTop (6*(49000*Real.exp 2)/d))] with K hA h1 h2
  intro c y hy hyK hb hl _ hω
  have hb' : 10 ≤ Real.log K - b y := by linarith
  have hh := hc (l G K) (P G c y) (Real.log K-b y) (Real.log K)
    (by linarith) hb' (by linarith) h1 (by linarith)
  have hr := Ideal.estimate G K c y (Real.log K) (l G K) (Real.log K-b y)
    hy hA hl (Real.log_le_log (by linarith) hyK) hb' rfl rfl
  refine ⟨hr.1,?_⟩
  have he := hh.2.trans hr.2
  linarith [mul_le_mul_of_nonneg_left hb hd.le, (div_le_iff₀ hd).mp h2]

end Shift18
