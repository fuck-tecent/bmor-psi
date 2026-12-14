import Conjectures.Tfc.Tf022Part01.LimitMoment
import Mathlib.Analysis.MeanInequalitiesPow
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem pow_sub_bound {r x y : ℝ} (hr : 1≤r) (hx : 0≤x) (hy : 0≤y) :
    |x-y|^r≤x^r+y^r-2*min (x^r) (y^r) := by
  rcases le_total x y with h|h
  · have H := Real.add_rpow_le_rpow_add hx (sub_nonneg.mpr h) hr
    rw [add_sub_cancel] at H
    rw [min_eq_left (Real.rpow_le_rpow hx h (zero_le_one.trans hr)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    linarith
  · have H := Real.add_rpow_le_rpow_add hy (sub_nonneg.mpr h) hr
    rw [add_sub_cancel] at H
    rw [min_eq_right (Real.rpow_le_rpow hy h (zero_le_one.trans hr)),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
theorem strong_of_power_moments {N : ℕ} {r : ℝ} (hr : 1≤r) {u : ℕ → Profile N} {b : Profile N}
    (hu : ∀ n, MemLp (u n) (ENNReal.ofReal r) (lebesgue N)) (hb : MemLp b (ENNReal.ofReal r) (lebesgue N))
    (hn : ∀ n x, 0≤u n x) (hbn : ∀ x, 0≤b x)
    (hp : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (b x)))
    (hM : Tendsto (fun n => localLq r (u n)) atTop (𝓝 (localLq r b))) :
    Tendsto (fun n => eLpNorm (fun x => u n x-b x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) := by
  let μ := lebesgue N
  have hr0 := zero_lt_one.trans_le hr
  let f := fun n => absPow r (u n)
  let g := absPow r b
  let m := fun n x => min (f n x) (g x)
  have hInt {a : Profile N} (ha : MemLp a (ENNReal.ofReal r) μ) : Integrable (absPow r a) μ := by
    change Integrable (fun x => |a x|^r) μ
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hr0.le] using
      ha.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  have hf n : Integrable (f n) μ := hInt (hu n)
  have hg : Integrable g μ := hInt hb
  have hmm n : Integrable (m n) μ := (hf n).inf hg
  have ht : Tendsto (fun n => ∫ y, m n y ∂μ) atTop (𝓝 (localLq r b)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun n => (hmm n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        change ‖min (f n x) (g x)‖≤g x
        rw [Real.norm_of_nonneg (le_min (show 0≤f n x from Real.rpow_nonneg (abs_nonneg _) _) (show 0≤g x from Real.rpow_nonneg (abs_nonneg _) _))]
        exact min_le_right _ _
    · exact hg
    · apply ae_of_all
      intro x
      simpa [m,g,f,absPow] using ((hp x).abs.rpow_const (p:=r) (Or.inr hr0.le)).min (tendsto_const_nhds (x:=|b x|^r))
  have hdiff n : MemLp (fun x => u n x-b x) (ENNReal.ofReal r) μ := (hu n).sub hb
  have hle n : localLq r (fun x => u n x-b x)≤localLq r (u n)+localLq r b-2*(∫ x, m n x ∂μ) := by
    change (∫ x, absPow r (fun y => u n y-b y) x ∂μ)≤(∫ x, f n x ∂μ)+(∫ x, g x ∂μ)-2*(∫ x, m n x ∂μ)
    have hsum : Integrable (fun x => f n x+g x) μ := (hf n).add hg
    rw [←integral_add (hf n) hg,←integral_const_mul,←integral_sub hsum ((hmm n).const_mul 2)]
    apply integral_mono (hInt (hdiff n)) (((hf n).add hg).sub ((hmm n).const_mul 2))
    intro x
    change |u n x-b x|^r ≤ |u n x|^r+|b x|^r-2*min (|u n x|^r) (|b x|^r)
    simpa only [abs_of_nonneg (hn n x),abs_of_nonneg (hbn x)] using pow_sub_bound hr (hn n x) (hbn x)
  have hz : Tendsto (fun n => localLq r (fun x => u n x-b x)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => localLq_nonneg _ _) hle
    simpa only [show localLq r b+localLq r b-2*localLq r b=0 by ring] using (hM.add_const (localLq r b)).sub (ht.const_mul 2)
  have hpow := hz.rpow_const (p:=r⁻¹) (Or.inr (inv_nonneg.mpr hr0.le))
  have hfinal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
  convert hfinal using 1
  · funext n
    rw [(hdiff n).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr0.le]
    rfl
  · simp [Real.zero_rpow (inv_ne_zero hr0.ne')]
end CriticalScale
