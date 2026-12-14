import Conjectures.Tfc.Tf044.Defs

-- One-dimensional adaptation of Conjectures.Tfc.Tf051.Fourier (Goldbach Proofs).
noncomputable section
open MeasureTheory Filter FourierTransform
namespace TF44
namespace Line

abbrev Hilbert := Lp ℂ 2 (volume : Measure ℝ)
def scale : ℝ := (2 * Real.pi)⁻¹
def amp : ℝ := (2 * Real.pi)^(-(1:ℝ)/2)
theorem scale_pos : 0 < scale := by unfold scale; positivity
theorem scale_ae : QuasiMeasurePreserving (fun ξ : ℝ => scale • ξ) volume volume :=
  Measure.quasiMeasurePreserving_smul volume scale_pos.ne'

variable {v w : ℝ → ℝ}
theorem cmem (hv : MemLp v 2 volume) : MemLp (fun x => (v x : ℂ)) 2 volume :=
  MemLp.congr_norm hv
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (.of_forall fun x => (Complex.norm_real (v x)).symm)

def lift (hv : MemLp v 2 volume) : Hilbert := (cmem hv).toLp _

theorem lift_ae (hv : MemLp v 2 volume) : lift hv =ᵐ[volume] fun x => (v x : ℂ) :=
  (cmem hv).coeFn_toLp

theorem lift_sub (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    lift (hv.sub hw) = lift hv - lift hw := by
  apply Lp.ext
  filter_upwards [lift_ae (hv.sub hw), lift_ae hv, lift_ae hw, Lp.coeFn_sub (lift hv) (lift hw)]
    with x ha hb hc hd
  rw [ha,hd,Pi.sub_apply,Pi.sub_apply,hb,hc,Complex.ofReal_sub]

theorem ft_eq (hv : MemLp v 2 volume) (ξ : ℝ) : ft v ξ = amp • (𝓕 (lift hv)) (scale • ξ) := by
  dsimp [ft]
  rw [dite_eq_left (cmem hv),div_eq_inv_mul ξ]
  rfl

theorem hilbert_mass (F : Hilbert) : (∫ ξ, ‖F ξ‖ ^ 2) = ‖F‖ ^ 2 := by
  calc
    _ = ∫ ξ, inner ℝ (F ξ) (F ξ) := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = _ := real_inner_self_eq_norm_sq F

theorem scaled_mass (F : Hilbert) :
    (∫ ξ : ℝ, ‖amp • F (scale • ξ)‖ ^ 2) = ‖F‖ ^ 2 := by
  have ha : 0 < amp := by unfold amp; positivity
  have hae : amp^2 = scale := by
    unfold amp scale
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi)]
    rw [show (-(1:ℝ)/2)*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
  simp_rw [norm_smul,Real.norm_of_nonneg ha.le,mul_pow,hae]
  rw [integral_const_mul,Measure.integral_comp_smul (μ := (volume : Measure ℝ))
    (fun x => ‖F x‖^2) scale]
  simp only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr scale_pos),smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ scale_pos.ne',one_mul,hilbert_mass]

end Line
open Line
variable {v w : ℝ → ℝ}

theorem ft_l2 (hv : MemLp v 2 volume) : MemLp (ft v) 2 volume := by
  let F := 𝓕 (lift hv)
  have hF : MemLp (fun x => F x) 2 (Measure.map (fun ξ : ℝ => scale • ξ) volume) := by
    rw [Measure.map_addHaar_smul _ scale_pos.ne']
    exact (Lp.memLp F).smul_measure ENNReal.ofReal_ne_top
  rw [funext (ft_eq hv)]
  exact (hF.comp_of_map (by fun_prop)).const_smul amp

theorem ft_mass (hv : MemLp v 2 volume) : (∫ ξ, ‖ft v ξ‖^2) = ∫ x,(v x)^2 := by
  simp_rw [ft_eq hv]
  rw [scaled_mass,show ‖𝓕 (lift hv)‖ = ‖lift hv‖ from
    (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map _, ← hilbert_mass]
  apply integral_congr_ae
  filter_upwards [lift_ae hv] with x hx
  rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem ft_sub (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    ft (fun x => v x-w x) =ᵐ[volume] fun ξ => ft v ξ - ft w ξ := by
  change ft (v-w) =ᵐ[volume] _
  have he : 𝓕 (lift (hv.sub hw)) = 𝓕 (lift hv) - 𝓕 (lift hw) := by
    rw [lift_sub]
    exact map_sub (Lp.fourierTransformₗᵢ ℝ ℂ) _ _
  filter_upwards [scale_ae.ae (Lp.coeFn_sub (𝓕 (lift hv)) (𝓕 (lift hw)))] with ξ hξ
  rw [ft_eq (hv.sub hw), he, hξ,Pi.sub_apply,smul_sub,ft_eq hv,ft_eq hw]

end TF44
