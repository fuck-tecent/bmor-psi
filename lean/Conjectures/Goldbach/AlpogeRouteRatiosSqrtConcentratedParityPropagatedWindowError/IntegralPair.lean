import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Pair
namespace WindowPropagation
open MeasureTheory Set
noncomputable section
def mass (f : ℝ → ℂ) := ∫ t in window, tent t * ‖f t‖
def energy (f g : ℝ → ℂ) := ∫ t in window, tent t * polar (f t) (g (-t))

lemma energy_cont {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => tent t * polar (f t) (g (-t))) := by
  unfold polar
  exact tent_cont.mul (((hf.add (hg.comp continuous_neg)).norm.pow 2).sub
    ((hf.sub (hg.comp continuous_neg)).norm.pow 2))

lemma mass_reflect (g : ℝ → ℂ) : (∫ t in window, tent t * ‖g (-t)‖) = mass g := by
  simpa only [mass,tent,abs_neg] using reflect (fun t => (1-|t|)*‖g t‖)

lemma energy_error {f g f' g' : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf' : Continuous f') (hg' : Continuous g')
    (a b : ℝ) (ha : ∀ t ∈ window, ‖f' t-f t‖ ≤ a)
    (hb : ∀ t ∈ window, ‖g' t-g t‖ ≤ b) :
    |energy f' g'-energy f g| ≤ 4*(b*mass f+a*mass g+a*b) := by
  let diff := fun t => tent t * polar (f' t) (g' (-t)) - tent t * polar (f t) (g (-t))
  have hdiff : Continuous diff := (energy_cont hf' hg').sub (energy_cont hf hg)
  have hfg := (energy_cont hf hg).integrableOn_Icc (μ:=volume) (a:=(-1:ℝ)) (b:=1)
  have hfg' := (energy_cont hf' hg').integrableOn_Icc (μ:=volume) (a:=(-1:ℝ)) (b:=1)
  let c := fun t => b*(tent t*‖f t‖) + a*(tent t*‖g (-t)‖) + (a*b)*tent t
  have hc1 : IntegrableOn (fun t => b*(tent t*‖f t‖)) window := ((continuous_const (y:=b)).mul (tent_cont.mul hf.norm)).integrableOn_Icc
    (μ:=volume) (a:=(-1:ℝ)) (b:=1)
  have hc2 : IntegrableOn (fun t => a*(tent t*‖g (-t)‖)) window := ((continuous_const (y:=a)).mul (tent_cont.mul (hg.comp continuous_neg).norm)).integrableOn_Icc
    (μ:=volume) (a:=(-1:ℝ)) (b:=1)
  have hc3 : IntegrableOn (fun t => (a*b)*tent t) window := ((continuous_const (y:=a*b)).mul tent_cont).integrableOn_Icc
    (μ:=volume) (a:=(-1:ℝ)) (b:=1)
  have hc12 : IntegrableOn (fun t => b*(tent t*‖f t‖)+a*(tent t*‖g (-t)‖)) window := hc1.add hc2
  have hc : IntegrableOn c window := (hc1.add hc2).add hc3
  unfold energy
  rw [←integral_sub (μ:=volume.restrict window) hfg' hfg]
  change |∫ t in window, diff t| ≤ _
  calc
    _ ≤ ∫ t in window, |diff t| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict window) diff
    _ ≤ ∫ t in window, 4*c t := by
      apply setIntegral_mono_on (hdiff.abs.integrableOn_Icc) (hc.const_mul _) measurableSet_Icc
      intro t ht
      have ht' : -t ∈ window := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      dsimp only [diff,c]
      rw [←mul_sub,abs_mul,abs_of_nonneg (tent_nn ht)]
      have h := mul_le_mul_of_nonneg_left (polar_error _ _ _ _ a b (ha t ht) (hb (-t) ht')) (tent_nn ht)
      linarith
    _ = _ := by
      rw [integral_const_mul]
      dsimp only [c]
      rw [integral_add hc12 hc3,integral_add hc1 hc2,
        integral_const_mul,integral_const_mul,integral_const_mul,mass_reflect,tent_mass,mul_one]
      rfl
end
end WindowPropagation





