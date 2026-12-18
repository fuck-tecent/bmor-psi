import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltDiagonal
import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltSelect
import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltBound
import Conjectures.Cuts.Refute20a9f61063251284452456cd.SmoothMean

noncomputable section
open MeasureTheory Set Filter
namespace Shift20
open TiltData

private def mean (P K : ℕ) (u l h : ℝ) : ℝ :=
  ∫ x in Icc (-l) l, ∫ y in Icc (-l) l,
    tiltWeight P (u+x+y) * ‖Shift18.F K ((u+x+y+h:ℝ):ℂ)‖^2

private theorem mean_error (P : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, bank P ≤ K → ∀ u h : ℝ,
      let l := (b-a)*K/4
      |mean P K u l h - (2*l)^2*Real.log K*tiltFactor P h| ≤ C*(K:ℝ)^2 := by
  obtain ⟨C,hC,hdiag⟩ := diag_error P
  let A : ℝ := 100*(bank P:ℝ)^4+((b-a)/2)^2*C
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro K hK u h
  let l := (b-a)*(K:ℝ)/4
  change |mean P K u l h - (2*l)^2*Real.log K*tiltFactor P h| ≤ A*K^2
  have hKp : 0 < (K:ℝ) := by exact_mod_cast (bank_pos P).trans_le hK
  have hl : 0 < l := by dsimp [l]; positivity
  have h₁ := smooth_mean (bank P*K) (coeff P K h) (bank P) u l hl
    (fun n _ => coeff_bound P K h n)
  simp_rw [← poly_product, norm_mul] at h₁
  have hpows : ∀ x y : ℝ, (‖tiltPoly P (u+x+y)‖ *
      ‖Shift18.F K ((u+x+y+h:ℝ):ℂ)‖)^2 =
      tiltWeight P (u+x+y) * ‖Shift18.F K ((u+x+y+h:ℝ):ℂ)‖^2 :=
    fun _ _ => mul_pow _ _ 2
  simp_rw [hpows] at h₁
  change |mean P K u l h - (2*l)^2 *
    (∑ n ∈ Finset.Icc 1 (bank P*K), ‖coeff P K h n‖^2/(n:ℝ))| ≤ _ at h₁
  have h₂ := hdiag K hK h
  let Z := ∑ n ∈ Finset.Icc 1 (bank P*K), ‖coeff P K h n‖^2/(n:ℝ)
  calc
    _ ≤ |mean P K u l h - (2*l)^2*Z|
          + (2*l)^2*|Z-Real.log K*tiltFactor P h| := by
      have he : mean P K u l h - (2*l)^2*Real.log K*tiltFactor P h =
          (mean P K u l h - (2*l)^2*Z) + (2*l)^2*(Z-Real.log K*tiltFactor P h) := by ring
      rw [he]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (2*l))]
    _ ≤ 100*(bank P:ℝ)^2*((bank P*K:ℕ):ℝ)^2+(2*l)^2*C := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
    _ = _ := by dsimp [l,A]; push_cast; ring

private theorem tiltFactor_cont (P : ℕ) : Continuous (tiltFactor P) := by
  unfold tiltFactor
  apply continuous_finsetProd
  intro p hp
  fun_prop

private theorem integrate_error (P K : ℕ) (u l E z : ℝ) {r s : ℝ}
    (hz : ∀ h, |mean P K u l h - z * tiltFactor P h| ≤ E) :
    |(∫ h in Icc r s, mean P K u l h) - z * (∫ h in Icc r s, tiltFactor P h)| ≤
      volume.real (Icc r s) * E := by
  have hm : Continuous (mean P K u l) := by
    apply int_cont
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    change Continuous (fun p : (ℝ × ℝ) × ℝ =>
      tiltWeight P (u+p.1.2+p.2) * ‖Shift18.F K ((u+p.1.2+p.2+p.1.1:ℝ):ℂ)‖^2)
    have hfa : Continuous (fun p : (ℝ × ℝ) × ℝ => u+p.1.2+p.2) := by fun_prop
    exact ((tilt_cont P).comp hfa).mul (((F_cont K).comp
      (hfa.add (continuous_fst.fst))).norm.pow 2)
  have hf : IntegrableOn (fun h => mean P K u l h - z * tiltFactor P h) (Icc r s) :=
    (hm.sub (continuous_const.mul (tiltFactor_cont P))).integrableOn_Icc
  have hsub := integral_sub (μ := volume.restrict (Icc r s))
    hm.integrableOn_Icc ((continuous_const (y := z)).mul (tiltFactor_cont P)).integrableOn_Icc
  simp only [Pi.mul_apply, integral_const_mul] at hsub
  rw [← hsub]
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_on hf.norm ((continuous_const (y := E)).integrableOn_Icc)
    measurableSet_Icc fun h _ => ?_).trans_eq ?_
  · simpa [Real.norm_eq_abs] using hz h
  · simp [smul_eq_mul]

private theorem mean_swap (P K : ℕ) (u l r s : ℝ) :
    (∫ h in Icc r s, mean P K u l h) =
      ∫ x in Icc (-l) l, ∫ y in Icc (-l) l,
        tiltWeight P (u+x+y) * (∫ h in Icc r s, ‖Shift18.F K ((u+x+y+h:ℝ):ℂ)‖^2) := by
  let f : ℝ → ℝ → ℝ → ℝ := fun h x y =>
    tiltWeight P (u+x+y) * ‖Shift18.F K ((u+x+y+h:ℝ):ℂ)‖^2
  have hf₁ : ∀ x : ℝ, Integrable (fun p : ℝ×ℝ => f p.1 x p.2)
      ((volume.restrict (Icc r s)).prod (volume.restrict (Icc (-l) l))) := by
    intro x
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn
    have hfa : Continuous (fun p : ℝ×ℝ => u+x+p.2) := by fun_prop
    exact ((tilt_cont P).comp hfa).mul (((F_cont K).comp (hfa.add continuous_fst)).norm.pow 2)
  have hf₂ : Integrable (fun p : ℝ×ℝ => ∫ y in Icc (-l) l, f p.1 p.2 y)
      ((volume.restrict (Icc r s)).prod (volume.restrict (Icc (-l) l))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    have hfa : Continuous (fun p : (ℝ×ℝ)×ℝ => u+p.1.2+p.2) := by fun_prop
    exact ((tilt_cont P).comp hfa).mul (((F_cont K).comp (hfa.add continuous_fst.fst)).norm.pow 2)
  change (∫ h in Icc r s, ∫ x in Icc (-l) l, ∫ y in Icc (-l) l, f h x y) = _
  rw [integral_integral_swap (show Integrable (Function.uncurry
    (fun h x => ∫ y in Icc (-l) l, f h x y)) _ from hf₂)]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_integral_swap (show Integrable (Function.uncurry (fun h y => f h x y)) _ from hf₁ x)]
  apply integral_congr_ae
  filter_upwards with y
  exact integral_const_mul _ _

theorem tilt : Tilt := by
  intro a b ha hab hb
  obtain ⟨P,hG⟩ := tilt_gap
  obtain ⟨C,hC,hmean⟩ := mean_error P hab
  let G := (∫ h in Icc (-(1/20:ℝ)) (1/20), tiltFactor P h) -
    1000*((∫ h in Icc (-7:ℝ) 7, tiltFactor P h) -
          (∫ h in Icc (-(1/20:ℝ)) (1/20), tiltFactor P h))
  have hGp : 0 < G := hG
  let γ := ((b-a)/2)^2*G/2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨c,hc,hsel⟩ := tilt_of_energy P hab hγ
  refine ⟨c,hc,?_⟩
  have hlog : Tendsto (fun K : ℕ => Real.log (K:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsel,eventually_ge_atTop (bank P),
    hlog.eventually_ge_atTop (15000*C/γ)] with K hsel hK hL
  let l := (b-a)*(K:ℝ)/4
  let u := -((a+b)*(K:ℝ)/2)
  let z := (2*l)^2*Real.log K
  have hE : 0 ≤ C*(K:ℝ)^2 := by positivity
  have he₁ := integrate_error P K u l (C*K^2) z
    (r := -(1/20:ℝ)) (s := 1/20) (hmean K hK u)
  have he₂ := integrate_error P K u l (C*K^2) z
    (r := -7) (s := 7) (hmean K hK u)
  rw [Real.volume_real_Icc] at he₁ he₂
  norm_num at he₁ he₂
  have hneg := (abs_le.mp he₁).1
  have hpos := (abs_le.mp he₂).2
  have hsc : 15000*C ≤ γ*Real.log K := by
    simpa [mul_comm] using (div_le_iff₀ hγ).mp hL
  have hsc' := mul_le_mul_of_nonneg_right hsc (sq_nonneg (K:ℝ))
  have hz : z*G = 2*γ*(K:ℝ)^2*Real.log K := by dsimp [z,l,γ]; ring
  let I := ∫ h in Icc (-(1/20:ℝ)) (1/20), mean P K u l h
  let O := ∫ h in Icc (-7:ℝ) 7, mean P K u l h
  have hh : γ*(K:ℝ)^2*Real.log K ≤ I-1000*(O-I) := by
    have he : z*G =
      z*(∫ h in Icc (-(1/20:ℝ)) (1/20), tiltFactor P h) -
      1000*(z*(∫ h in Icc (-7:ℝ) 7, tiltFactor P h) -
            z*(∫ h in Icc (-(1/20:ℝ)) (1/20), tiltFactor P h)) := by dsimp [G]; ring
    dsimp [I,O]
    linarith only [hneg,hpos,hsc',hz,he,hE]
  apply hsel
  dsimp [I,O] at hh
  simp only [mean_swap] at hh
  let f (x y : ℝ) : ℝ := tiltWeight P (u+x+y) * innerMass K (u+x+y)
  let g (x y : ℝ) : ℝ := tiltWeight P (u+x+y) *
    (∫ h in Icc (-7:ℝ) 7, ‖Shift18.F K ((u+x+y+h:ℝ):ℂ)‖^2)
  change γ*(K:ℝ)^2*Real.log K ≤
    (∫ x in Icc (-l) l, ∫ y in Icc (-l) l, f x y) -
      1000*((∫ x in Icc (-l) l, ∫ y in Icc (-l) l, g x y) -
            (∫ x in Icc (-l) l, ∫ y in Icc (-l) l, f x y)) at hh
  have hf : Continuous (Function.uncurry f) :=
    ((tilt_cont P).mul (energy_cont K _ _)).comp
      ((continuous_const.add continuous_fst).add continuous_snd)
  have hg : Continuous (Function.uncurry g) :=
    ((tilt_cont P).mul (energy_cont K _ _)).comp
      ((continuous_const.add continuous_fst).add continuous_snd)
  have hfg (a b : ℝ) : (∫ x in Icc (-l) l, ∫ y in Icc (-l) l, a*f x y + b*g x y) =
      a*(∫ x in Icc (-l) l, ∫ y in Icc (-l) l, f x y) +
      b*(∫ x in Icc (-l) l, ∫ y in Icc (-l) l, g x y) := by
    have hc (x : ℝ) (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
        Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
    have intlin {F G : ℝ → ℝ} (hf' : Continuous F) (hg' : Continuous G) :
        (∫ y in Icc (-l) l, a*F y + b*G y) =
          a*(∫ y in Icc (-l) l, F y) + b*(∫ y in Icc (-l) l, G y) := by
      have he := integral_add (μ := volume.restrict (Icc (-l) l))
        ((continuous_const (y := a)).mul hf').integrableOn_Icc
        ((continuous_const (y := b)).mul hg').integrableOn_Icc
      simpa only [Pi.add_apply, Pi.mul_apply, integral_const_mul] using he
    simp_rw [fun x => intlin (hc x f hf) (hc x g hg)]
    exact intlin (int_cont hf _ _) (int_cont hg _ _)
  change γ*K^2*Real.log K ≤ ∫ x in Icc (-l) l, ∫ y in Icc (-l) l,
    tiltWeight P (u+x+y)*(innerMass K (u+x+y)-1000*outerMass K (u+x+y))
  have he : ∀ x y : ℝ, tiltWeight P (u+x+y) *
      (innerMass K (u+x+y)-1000*outerMass K (u+x+y)) = 1001*f x y + (-1000)*g x y := by
    intro x y
    dsimp [outerMass,f,g]
    ring
  simp_rw [he]
  rw [hfg]
  linarith only [hh]

end Shift20
