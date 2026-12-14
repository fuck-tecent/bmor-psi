import Conjectures.Tfc.Tf044.TranslateBase

-- One-dimensional adaptation of Conjectures.Tfc.Tf051.Fourier (Goldbach Proofs).
noncomputable section
open MeasureTheory Filter FourierTransform
namespace TF44
namespace Line

def phase (z w : ℝ) : ℂ :=
  ↑(Real.fourierChar (inner ℝ z w))

theorem phase_norm (z w : ℝ) : ‖phase z w‖ = 1 := by
  simp [phase]

theorem phase_continuous (z : ℝ) : Continuous (phase z) := by
  unfold phase
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

theorem phase_mem (z : ℝ) (f : Hilbert) :
    MemLp (fun w : ℝ => phase z w * f w) 2 volume := by
  apply (Lp.memLp f).congr_norm
  · exact (phase_continuous z).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · exact Eventually.of_forall fun w => by rw [norm_mul, phase_norm, one_mul]

def phaseMap (z : ℝ) (f : Hilbert) : Hilbert :=
  (phase_mem z f).toLp _

theorem phaseMap_ae (z : ℝ) (f : Hilbert) :
    phaseMap z f =ᵐ[volume] fun w => phase z w * f w :=
  (phase_mem z f).coeFn_toLp

def phaseIsometry (z : ℝ) : Hilbert →ₗᵢ[ℂ] Hilbert where
  toFun := phaseMap z
  map_add' f g := by
    apply Lp.ext
    filter_upwards [phaseMap_ae z (f+g), phaseMap_ae z f, phaseMap_ae z g, Lp.coeFn_add f g,
      Lp.coeFn_add (phaseMap z f) (phaseMap z g)] with w ha hb hc hd he
    simp only [Pi.add_apply] at hd he
    rw [ha, he, hb, hc, hd, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [phaseMap_ae z (c • f), phaseMap_ae z f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (phaseMap z f)] with w ha hb hc hd
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hc hd ⊢
    rw [ha, hc, hd, hb]
    ring
  norm_map' f := by
    simp only [Lp.norm_def]
    congr 1
    change eLpNorm (phaseMap z f : ℝ → ℂ) 2 volume = eLpNorm f 2 volume
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (phaseMap z f)) (Lp.aestronglyMeasurable f)
    filter_upwards [phaseMap_ae z f] with w hw
    rw [hw, norm_mul, phase_norm, one_mul]

def translation (z : ℝ) : Hilbert →ₗᵢ[ℂ] Hilbert :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x+z) (measurePreserving_add_right volume z)

theorem translation_ae (z : ℝ) (f : Hilbert) :
    translation z f =ᵐ[volume] fun x => f (x+z) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume z)

theorem point_fourier_shift (z : ℝ) (f : ℝ → ℂ) :
    𝓕 (fun x => f (x+z)) = fun w => phase z w * 𝓕 f w := by
  change VectorFourier.fourierIntegral _ _ _ (f ∘ fun x : ℝ => x+z) = _
  rw [VectorFourier.fourierIntegral_comp_add_right]
  rfl

theorem translation_schwartz (z : ℝ) (f : SchwartzMap (ℝ) ℂ) :
    translation z (f.toLp 2 volume) = (f.compSubConstCLM ℂ (-z)).toLp 2 volume := by
  apply Lp.ext
  have hm := measurePreserving_add_right (volume : Measure (ℝ)) z
  filter_upwards [translation_ae z (f.toLp 2 volume),
    hm.quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2 volume),
    (f.compSubConstCLM ℂ (-z)).coeFn_toLp 2 volume] with x ha hb hc
  simp only [Function.comp_apply] at hb
  rw [ha, hb, hc, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

theorem hilbert_fourier_shift (z : ℝ) (f : Hilbert) :
    𝓕 (translation z f) = phaseIsometry z (𝓕 f) := by
  apply DenseRange.induction_on (p := fun g : Hilbert =>
    𝓕 (translation z g) = phaseIsometry z (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := (volume : Measure (ℝ)))
      (p := 2) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · exact (Lp.fourierTransformₗᵢ (ℝ) ℂ).continuous.comp (translation z).continuous
    · exact (phaseIsometry z).continuous.comp (Lp.fourierTransformₗᵢ (ℝ) ℂ).continuous
  · intro g
    simp only [SchwartzMap.toLpCLM_apply, translation_schwartz, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 (g.compSubConstCLM ℂ (-z))).coeFn_toLp 2 volume,
      phaseMap_ae z ((𝓕 g).toLp 2 volume), (𝓕 g).coeFn_toLp 2 volume] with w ha hb hc
    change _ = phaseMap z ((𝓕 g).toLp 2 volume) w
    rw [ha, hb, hc]
    change ((𝓕 (g.compSubConstCLM ℂ (-z)) : SchwartzMap (ℝ) ℂ) : ℝ → ℂ) w =
      phase z w * ((𝓕 g : SchwartzMap (ℝ) ℂ) : ℝ → ℂ) w
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have he : (g.compSubConstCLM ℂ (-z) : ℝ → ℂ) = fun x => g (x+z) := by
      funext x
      simp
    rw [he]
    exact congrFun (point_fourier_shift z (g : ℝ → ℂ)) w

theorem phase_gap (ξ z : ℝ) :
    ‖1-phase (-z) (scale • ξ)‖^2 = 2*(1-Real.cos (ξ*z)) := by
  have he : 2*Real.pi * inner ℝ (-z) (scale • ξ) = -(ξ*z) := by
    rw [Real.inner_apply,scale,smul_eq_mul]
    field_simp
  have hr : (phase (-z) (scale • ξ)).re = Real.cos (ξ*z) := by
    rw [phase, Real.fourierChar_apply, he]
    rw [Complex.exp_re]; simp
  rw [norm_sub_sq (𝕜 := ℂ), norm_one, phase_norm]
  simp [RCLike.inner_apply]
  rw [smul_eq_mul] at hr
  rw [hr]
  ring

variable {v : ℝ → ℝ}

theorem trans_lift (hv : MemLp v 2 volume) (z : ℝ)
    (hw : MemLp (fun x => v (x-z)) 2 volume) :
    lift hw = translation (-z) (lift hv) := by
  apply Lp.ext
  have hm := measurePreserving_add_right (volume : Measure ℝ) (-z)
  filter_upwards [lift_ae hw, translation_ae (-z) (lift hv),
    hm.quasiMeasurePreserving.ae_eq_comp (lift_ae hv)] with x ha hb hc
  simpa only [Function.comp_apply,ha,hb,sub_eq_add_neg] using hc.symm

theorem trans_ft (hv : MemLp v 2 volume) (z : ℝ)
    (hw : MemLp (fun x => v (x-z)) 2 volume) :
    ft (fun x => v (x-z)) =ᵐ[volume] fun ξ => phase (-z) (scale • ξ)*ft v ξ := by
  filter_upwards [scale_ae.ae (phaseMap_ae (-z) (𝓕 (lift hv)))] with ξ hξ
  rw [ft_eq hw, trans_lift hv z hw, hilbert_fourier_shift, ft_eq hv]
  change amp • phaseMap (-z) (𝓕 (lift hv)) (scale • ξ) = _
  rw [hξ,mul_smul_comm]

end Line
open Line

theorem ft_shift {v : ℝ → ℝ} (hv : MemLp v 2 volume) (z : ℝ) :
    (∫ x, (v x-v (x-z))^2) = ∫ ξ, 2*(1-Real.cos (ξ*z))*‖ft v ξ‖^2 := by
  have hw : MemLp (fun x => v (x-z)) 2 volume := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      hv.comp_measurePreserving (measurePreserving_add_right volume (-z))
  have hd : MemLp (fun x => v x-v (x-z)) 2 volume := hv.sub hw
  rw [← ft_mass hd]
  apply integral_congr_ae
  filter_upwards [ft_sub hv hw, trans_ft hv z hw] with ξ ha hb
  rw [ha,hb,← one_sub_mul,norm_mul,mul_pow,phase_gap]

end TF44
