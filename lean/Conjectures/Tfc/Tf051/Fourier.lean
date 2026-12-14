import Conjectures.Tfc.Tf051.Variational

section
noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology

namespace Dot051Fourier

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

def gaussian (N : ℕ) (a : ℝ) (x : Space N) : ℝ :=
  (a / Real.pi) ^ ((N : ℝ) / 2) * Real.exp (-(a * ‖x‖ ^ 2))

theorem gaussian_measurable (N : ℕ) (a : ℝ) : Measurable (gaussian N a) := by
  unfold gaussian
  fun_prop

theorem gaussian_nonneg (N : ℕ) (a : ℝ) (ha : 0 < a) (x : Space N) :
    0 ≤ gaussian N a x := by
  unfold gaussian
  positivity

set_option maxHeartbeats 800000 in
theorem gaussian_integrable (N : ℕ) {a : ℝ} (ha : 0 < a) : Integrable (gaussian N a) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space N)
    (b := (a : ℂ)) (by simpa using ha) 0 (0 : Space N)
  have hr := Complex.reCLM.integrable_comp h
  have hs : Integrable (fun x : Space N => Real.exp (-(a * ‖x‖ ^ 2))) := by
    apply hr.congr
    refine Eventually.of_forall fun x => ?_
    change (Complex.exp (-(a : ℂ) * (‖x‖ : ℂ)^2 +
      (0 : ℂ) * (inner ℝ (0 : Space N) x : ℝ))).re =
        Real.exp (-(a * ‖x‖ ^ 2))
    rw [zero_mul, add_zero]
    have he : (-(a : ℂ) * (‖x‖ : ℂ)^2) = (↑(-(a * ‖x‖ ^ 2)) : ℂ) := by
      push_cast
      ring
    rw [he, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hs.const_mul _

theorem gaussian_fourier (N : ℕ) {a : ℝ} (ha : 0 < a) (w : Space N) :
    𝓕 (fun x : Space N => (gaussian N a x : ℂ)) w =
      (Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a)) : ℂ) := by
  have hc : 0 < ((a : ℂ).re) := by simpa using ha
  have hcoef : (↑((a / Real.pi) ^ ((N : ℝ) / 2)) : ℂ) *
      ((Real.pi : ℂ) / (a : ℂ)) ^ ((N : ℂ) / 2) = 1 := by
    rw [← Complex.ofReal_div, show ((N : ℂ) / 2) = (↑((N : ℝ) / 2) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul]
    have hmul : a / Real.pi * (Real.pi / a) = 1 := by
      field_simp
    rw [← Real.mul_rpow (by positivity : 0 ≤ a / Real.pi)
      (by positivity : 0 ≤ Real.pi / a), hmul, Real.one_rpow, Complex.ofReal_one]
  have heq : (fun x : Space N => (gaussian N a x : ℂ)) =
      (↑((a / Real.pi) ^ ((N : ℝ) / 2)) : ℂ) •
        (fun x : Space N => Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
    ext x
    unfold gaussian
    push_cast
    simp [Pi.smul_apply, smul_eq_mul, neg_mul]
  have hlin (c : ℂ) (g : Space N → ℂ) : 𝓕 (c • g) w = c * 𝓕 g w := by
    simp only [Real.fourier_eq, Pi.smul_apply]
    simp_rw [smul_comm _ c]
    rw [integral_smul, smul_eq_mul]
  rw [heq, hlin, fourier_gaussian_innerProductSpace hc]
  simp only [finrank_euclideanSpace_fin]
  rw [← mul_assoc, hcoef, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gaussian_mass (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x : Space N, gaussian N a x = 1 := by
  have h := gaussian_fourier N ha (0 : Space N)
  have hz : 𝓕 (fun x : Space N => (gaussian N a x : ℂ)) 0 =
      ∫ x : Space N, (gaussian N a x : ℂ) := by
    simp [Real.fourier_eq]
  rw [hz] at h
  simp at h
  have hr := congrArg Complex.re h
  have hi : Integrable (gaussian N a) := gaussian_integrable N ha
  have hc : Integrable (fun x : Space N => (gaussian N a x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hi
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hc] at hr
  simpa using hr

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace Dot051Fourier

def kernelCoefficient (N : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (((N : ℝ) - α) / 2) /
    (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))

def spectralWeight (α a : ℝ) : ℝ :=
  a ^ (-α / 2 - 1) / ((2 : ℝ) ^ α * Real.Gamma (α / 2))

theorem spectralWeight_pos {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    0 < spectralWeight α a := by
  unfold spectralWeight
  exact div_pos (Real.rpow_pos_of_pos ha _) (mul_pos (by positivity)
      (Real.Gamma_pos_of_pos (by linarith)))

private theorem laplace {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    (∫ a : ℝ in Ioi 0, a ^ (u - 1) * Real.exp (-(b * a))) =
      b ^ (-u) * Real.Gamma u := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hu hb, one_div,
    ← Real.rpow_neg_eq_inv_rpow]

theorem spatial_mellin (N : ℕ) {α : ℝ} (hα : α < (N : ℝ)) (x : Space N) (hx : x ≠ 0) :
    (∫ a : ℝ in Ioi 0, spectralWeight α a * gaussian N a x) =
      kernelCoefficient N α * ‖x‖ ^ (α - (N : ℝ)) := by
  let u : ℝ := ((N : ℝ) - α) / 2
  let d : ℝ := Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)
  have hu : 0 < u := by dsimp [u]; linarith
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfun : ∀ a ∈ Ioi (0 : ℝ), spectralWeight α a * gaussian N a x =
      d⁻¹ * (a ^ (u - 1) * Real.exp (-(‖x‖ ^ 2 * a))) := by
    intro a ha
    have ap : 0 < a := ha
    have he : -α / 2 - 1 + (N : ℝ) / 2 = u - 1 := by dsimp [u]; ring
    unfold spectralWeight gaussian d
    rw [Real.div_rpow ap.le Real.pi_pos.le, mul_comm a (‖x‖ ^ 2)]
    calc
      _ = ((a ^ (-α / 2 - 1) * a ^ ((N : ℝ) / 2)) *
          Real.exp (-(‖x‖ ^ 2 * a))) *
            (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [← Real.rpow_add ap, he]; ring
  calc
    _ = ∫ a : ℝ in Ioi 0, d⁻¹ * (a ^ (u - 1) * Real.exp (-(‖x‖ ^ 2 * a))) :=
      setIntegral_congr_fun measurableSet_Ioi hfun
    _ = d⁻¹ * ((‖x‖ ^ 2) ^ (-u) * Real.Gamma u) := by
      rw [integral_const_mul, laplace hu (by positivity)]
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      have h : (↑(2 : ℕ) : ℝ) * -u = α - (N : ℝ) := by dsimp [u]; norm_num; ring
      rw [h]
      change _ = (Real.Gamma u / d) * _
      ring

theorem frequency_mellin {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (∫ a : ℝ in Ioi 0, spectralWeight α a * Real.exp (-(r ^ 2 / (4 * a)))) =
      r ^ (-α) := by
  let u : ℝ := α / 2
  let b : ℝ := r^2 / 4
  let d : ℝ := (2 : ℝ) ^ α * Real.Gamma u
  have hu : 0 < u := by dsimp [u]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hsub := integral_comp_rpow_Ioi (E := ℝ)
    (fun a : ℝ => a ^ (u-1) * Real.exp (-(b*a))) (p := -1) (by norm_num)
  have he : ∀ a ∈ Ioi (0 : ℝ), spectralWeight α a * Real.exp (-(r^2/(4*a))) =
      d⁻¹ * ((|(-1 : ℝ)| * a ^ ((-1 : ℝ)-1)) •
        ((a ^ (-1 : ℝ)) ^ (u-1) * Real.exp (-(b * a ^ (-1 : ℝ))))) := by
    intro a ha
    have ap : 0 < a := ha
    have hexp : -α / 2 - 1 = (-1 : ℝ)-1 + (-1) * (u-1) := by dsimp [u]; ring
    have hb' : b * a⁻¹ = r^2/(4*a) := by dsimp [b]; ring
    unfold spectralWeight
    rw [hexp, Real.rpow_add ap, ← Real.rpow_mul ap.le, Real.rpow_neg_one,
      hb', abs_neg, abs_one, one_mul, smul_eq_mul]
    change _ / d * _ = _
    ring
  calc
    _ = ∫ a : ℝ in Ioi 0, d⁻¹ * ((|(-1 : ℝ)| * a ^ ((-1 : ℝ)-1)) •
        ((a ^ (-1 : ℝ)) ^ (u-1) * Real.exp (-(b * a ^ (-1 : ℝ))))) :=
      setIntegral_congr_fun measurableSet_Ioi he
    _ = d⁻¹ * (b ^ (-u) * Real.Gamma u) := by
      rw [integral_const_mul, hsub, laplace hu hb]
    _ = _ := by
      have h2 : (0 : ℝ) < 2 := by norm_num
      have hgamma := (Real.Gamma_pos_of_pos hu).ne'
      have htwo := (Real.rpow_pos_of_pos h2 α).ne'
      have hpow : b ^ (-u) = r ^ (-α) * (2 : ℝ)^α := by
        dsimp [b]
        rw [Real.div_rpow (by positivity : 0 ≤ r^2) (by norm_num : (0:ℝ) ≤ 4),
          ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        have hh : (↑(2 : ℕ) : ℝ) * (-u) = -α := by dsimp [u]; norm_num; ring
        rw [hh, show (4:ℝ) = (2:ℝ)^((2 : ℕ) : ℝ) by norm_num,
          ← Real.rpow_mul h2.le, hh, Real.rpow_neg h2.le, div_inv_eq_mul]
      rw [hpow]
      dsimp [d]
      field_simp

end Dot051Fourier
end
end

section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Dot051Fourier

def diffWeight (r α : ℝ) : ℝ := (r ^ (-α) - 1) / α

theorem diffWeight_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (diffWeight r) (𝓝[≠] 0) (𝓝 (-Real.log r)) := by
  let f : ℝ → ℝ := fun a => Real.exp (-a * Real.log r)
  have h := ((hasDerivAt_id (0 : ℝ)).neg.mul_const (Real.log r)).exp
  have hh : HasDerivAt f (-Real.log r) 0 := by simpa [f] using h
  convert hh.tendsto_slope using 1
  ext α
  simp [diffWeight, f, slope_def_field, Real.rpow_def_of_pos hr, mul_comm]
  
theorem diffWeight_mono {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b) :
    diffWeight r a ≤ diffWeight r b := by
  let l : ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ (-Real.log r)
  have hcv := convexOn_exp.comp_linearMap l
  have hc : ConvexOn ℝ univ (fun s : ℝ => Real.exp (s * (-Real.log r))) := by
    simpa [Function.comp_def, l, mul_comm] using hcv
  rcases lt_or_eq_of_le hab with hlt | rfl
  · have hh := hc.secant_mono (mem_univ (0 : ℝ)) (mem_univ a) (mem_univ b) ha.ne' (ha.trans hlt).ne' hlt.le
    simpa [diffWeight, Real.rpow_def_of_pos hr, neg_mul, mul_comm] using hh
  · exact le_rfl

theorem diffWeight_nonneg {r a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ha : 0 < a) :
    0 ≤ diffWeight r a := by
  unfold diffWeight
  apply div_nonneg _ ha.le
  rw [Real.rpow_def_of_pos hr, sub_nonneg, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hr.le hr1) (by linarith))

theorem diffWeight_nonpos {r a : ℝ} (hr1 : 1 ≤ r) (ha : 0 < a) :
    diffWeight r a ≤ 0 := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  unfold diffWeight
  apply div_nonpos_of_nonpos_of_nonneg _ ha.le
  rw [Real.rpow_def_of_pos hr, sub_nonpos, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hr1) (by linarith))

theorem diffWeight_low_bound {r a b : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ha : 0 < a)
    (hab : a ≤ b) : |diffWeight r a| ≤ r ^ (-b) / b := by
  have hb : 0 < b := ha.trans_le hab
  rw [abs_of_nonneg (diffWeight_nonneg hr hr1 ha)]
  refine (diffWeight_mono hr ha hab).trans ?_
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hb.le

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Set FourierTransform
namespace Dot051Fourier

def freqScale : ℝ := (2 * Real.pi)⁻¹

theorem freqScale_pos : 0 < freqScale := by
  unfold freqScale
  positivity

def U (N : ℕ) (f : Space N → ℝ) (ξ : Space N) : ℂ := by
  classical
  exact
  let g := fun x : Space N => (f x : ℂ)
  if h : MemLp g 2 volume then
    ((2*Real.pi)^(-(N : ℝ)/2) : ℝ) •
      (Lp.fourierTransformₗᵢ (Space N) ℂ (h.toLp g)) (freqScale • ξ)
    else 0

theorem natural_gaussian_fourier (N : ℕ) {a : ℝ} (ha : 0 < a) (ξ : Space N) :
    𝓕 (fun x : Space N => (gaussian N a x : ℂ)) (freqScale • ξ) =
      (Real.exp (-(‖ξ‖ ^ 2 / (4 * a))) : ℂ) := by
  rw [gaussian_fourier N ha, norm_smul, Real.norm_of_nonneg freqScale_pos.le]
  congr 2
  unfold freqScale
  field_simp [Real.pi_ne_zero, ha.ne']
  ; ring

theorem scaled_frequency_energy (N : ℕ) (f : Space N → ℝ)
    (h : MemLp (fun x : Space N => (f x : ℂ)) 2 volume) (w : Space N → ℝ) :
    (∫ ξ : Space N, w (freqScale • ξ) * ‖U N f ξ‖ ^ 2) =
      (∫ ξ : Space N, w ξ *
        ‖Lp.fourierTransformₗᵢ (Space N) ℂ (h.toLp (fun x => (f x : ℂ))) ξ‖ ^ 2) := by
  let F := Lp.fourierTransformₗᵢ (Space N) ℂ (h.toLp (fun x => (f x : ℂ)))
  let c : ℝ := (2 * Real.pi) ^ (-(N : ℝ) / 2)
  have hcp : 0 < c := by dsimp [c]; positivity
  have he : ∀ ξ : Space N, w (freqScale • ξ) * ‖U N f ξ‖ ^ 2 =
      c^2 * (w (freqScale • ξ) * ‖F (freqScale • ξ)‖ ^ 2) := by
    intro ξ
    dsimp [U]
    rw [dite_eq_left h]
    change _ * ‖c • F (freqScale • ξ)‖ ^ 2 = _
    rw [norm_smul]
    rw [Real.norm_of_nonneg hcp.le]
    ring
  calc
    _ = c ^ 2 * (∫ ξ : Space N, w (freqScale • ξ) * ‖F (freqScale • ξ)‖ ^ 2) := by
      simp_rw [he]
      rw [integral_const_mul]
    _ = _ := by
      have hs := MeasureTheory.Measure.integral_comp_smul
        (μ := (volume : Measure (Space N))) (fun ξ : Space N => w ξ * ‖F ξ‖ ^ 2) freqScale
      rw [hs]
      simp only [finrank_euclideanSpace_fin, smul_eq_mul]
      have heq : c^2 * freqScale ^ (- (N : ℝ)) = 1 := by
        dsimp [c, freqScale]
        have hp : 0 < 2 * Real.pi := by positivity
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.inv_rpow hp.le]
        rw [← Real.rpow_neg hp.le]
        rw [← Real.rpow_add hp]
        have he : (-(N : ℝ) / 2) * (↑(2 : ℕ) : ℝ) + -(-(N : ℝ)) = 0 := by
          norm_num
        rw [he, Real.rpow_zero]
      have hh : |(freqScale ^ N)⁻¹| = freqScale ^ (- (N : ℝ)) := by
        rw [Real.rpow_neg freqScale_pos.le, Real.rpow_natCast,
          abs_of_nonneg (inv_nonneg.mpr (pow_nonneg freqScale_pos.le _))]
      rw [hh, ← mul_assoc, heq, one_mul]
end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Topology

namespace Dot051Fourier

abbrev Hilbert (N : ℕ) := Lp ℂ 2 (volume : Measure (Space N))

def phase {N : ℕ} (z w : Space N) : ℂ :=
  ↑(Real.fourierChar (inner ℝ z w))

theorem phase_norm {N : ℕ} (z w : Space N) : ‖phase z w‖ = 1 := by
  simp [phase]

theorem phase_continuous {N : ℕ} (z : Space N) : Continuous (phase z) := by
  unfold phase
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

theorem phase_mem {N : ℕ} (z : Space N) (f : Hilbert N) :
    MemLp (fun w : Space N => phase z w * f w) 2 volume := by
  apply (Lp.memLp f).congr_norm
  · exact (phase_continuous z).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · exact Eventually.of_forall fun w => by rw [norm_mul, phase_norm, one_mul]

def phaseMap {N : ℕ} (z : Space N) (f : Hilbert N) : Hilbert N :=
  (phase_mem z f).toLp _

theorem phaseMap_ae {N : ℕ} (z : Space N) (f : Hilbert N) :
    phaseMap z f =ᵐ[volume] fun w => phase z w * f w :=
  (phase_mem z f).coeFn_toLp

def phaseIsometry {N : ℕ} (z : Space N) : Hilbert N →ₗᵢ[ℂ] Hilbert N where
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
    change eLpNorm (phaseMap z f : Space N → ℂ) 2 volume = eLpNorm f 2 volume
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (phaseMap z f)) (Lp.aestronglyMeasurable f)
    filter_upwards [phaseMap_ae z f] with w hw
    rw [hw, norm_mul, phase_norm, one_mul]

def translation {N : ℕ} (z : Space N) : Hilbert N →ₗᵢ[ℂ] Hilbert N :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Space N => x+z) (measurePreserving_add_right volume z)

theorem translation_ae {N : ℕ} (z : Space N) (f : Hilbert N) :
    translation z f =ᵐ[volume] fun x => f (x+z) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume z)

theorem point_fourier_shift {N : ℕ} (z : Space N) (f : Space N → ℂ) :
    𝓕 (fun x => f (x+z)) = fun w => phase z w * 𝓕 f w := by
  change VectorFourier.fourierIntegral _ _ _ (f ∘ fun x : Space N => x+z) = _
  rw [VectorFourier.fourierIntegral_comp_add_right]
  rfl

theorem translation_schwartz {N : ℕ} (z : Space N) (f : SchwartzMap (Space N) ℂ) :
    translation z (f.toLp 2 volume) = (f.compSubConstCLM ℂ (-z)).toLp 2 volume := by
  apply Lp.ext
  have hm := measurePreserving_add_right (volume : Measure (Space N)) z
  filter_upwards [translation_ae z (f.toLp 2 volume),
    hm.quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2 volume),
    (f.compSubConstCLM ℂ (-z)).coeFn_toLp 2 volume] with x ha hb hc
  simp only [Function.comp_apply] at hb
  rw [ha, hb, hc, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

theorem hilbert_fourier_shift {N : ℕ} (z : Space N) (f : Hilbert N) :
    𝓕 (translation z f) = phaseIsometry z (𝓕 f) := by
  apply DenseRange.induction_on (p := fun g : Hilbert N =>
    𝓕 (translation z g) = phaseIsometry z (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (E := Space N) (F := ℂ) (μ := (volume : Measure (Space N)))
      (p := 2) ENNReal.ofNat_ne_top) f
  · apply isClosed_eq
    · exact (Lp.fourierTransformₗᵢ (Space N) ℂ).continuous.comp (translation z).continuous
    · exact (phaseIsometry z).continuous.comp (Lp.fourierTransformₗᵢ (Space N) ℂ).continuous
  · intro g
    simp only [SchwartzMap.toLpCLM_apply, translation_schwartz, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 (g.compSubConstCLM ℂ (-z))).coeFn_toLp 2 volume,
      phaseMap_ae z ((𝓕 g).toLp 2 volume), (𝓕 g).coeFn_toLp 2 volume] with w ha hb hc
    change _ = phaseMap z ((𝓕 g).toLp 2 volume) w
    rw [ha, hb, hc]
    change ((𝓕 (g.compSubConstCLM ℂ (-z)) : SchwartzMap (Space N) ℂ) : Space N → ℂ) w =
      phase z w * ((𝓕 g : SchwartzMap (Space N) ℂ) : Space N → ℂ) w
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have he : (g.compSubConstCLM ℂ (-z) : Space N → ℂ) = fun x => g (x+z) := by
      funext x
      simp
    rw [he]
    exact congrFun (point_fourier_shift z (g : Space N → ℂ)) w

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Filter Set FourierTransform
open scoped ComplexInnerProductSpace

namespace Dot051Fourier

theorem hilbert_sq_integrable {N : ℕ} (f : Hilbert N) :
    Integrable (fun x : Space N => ‖f x‖^2) volume := by
  have h := (L2.integrable_inner (𝕜 := ℂ) f f).norm
  simpa [inner_self_eq_norm_sq_to_K] using h

theorem correlation {N : ℕ} (z : Space N) (f : Hilbert N) :
    (∫ x : Space N, inner ℂ (f x) (f (x+z))) =
      ∫ w : Space N, phase z w * (‖(𝓕 f) w‖ : ℂ)^2 := by
  calc
    _ = inner ℂ f (translation z f) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [translation_ae z f] with x hx
      rw [hx]
    _ = inner ℂ (𝓕 f) (phaseIsometry z (𝓕 f)) := by
      rw [← hilbert_fourier_shift, Lp.inner_fourier_eq]
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [phaseMap_ae z (𝓕 f)] with w hw
      change inner ℂ ((𝓕 f) w) (phaseMap z (𝓕 f) w) = _
      rw [hw, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
      rfl

theorem gaussianPhase {N : ℕ} {a : ℝ} (ha : 0 < a) (w : Space N) :
    (∫ z : Space N, (gaussian N a z : ℂ) * phase z w) =
      (Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a)) : ℂ) := by
  calc
    _ = 𝓕 (fun z : Space N => (gaussian N a z : ℂ)) (-w) := by
      rw [Real.fourier_eq]
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simp [phase, Circle.smul_def, mul_comm]
    _ = _ := by rw [gaussian_fourier N ha, norm_neg]

theorem gaussianCorrelation {N : ℕ} {a : ℝ} (ha : 0 < a) (f : Hilbert N) :
    (∫ z : Space N, (gaussian N a z : ℂ) * ∫ x : Space N, inner ℂ (f x) (f (x+z))) =
      ∫ w : Space N, (Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a)) : ℂ) * (‖(𝓕 f) w‖ : ℂ)^2 := by
  let F := 𝓕 f
  let θ : Space N → Space N → ℂ := fun z w =>
    (gaussian N a z : ℂ) * (phase z w * (‖F w‖ : ℂ)^2)
  have hm : Measurable (Function.uncurry (fun z w : Space N => phase z w)) := by
    unfold phase Function.uncurry
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))).measurable
  have hi : Integrable (Function.uncurry θ) (volume.prod volume) := by
    have hd := (gaussian_integrable N ha).mul_prod (hilbert_sq_integrable F)
    apply hd.mono'
    · unfold θ
      have h0 : Measurable (fun p : Space N × Space N => gaussian N a p.1) :=
        (gaussian_measurable N a).comp measurable_fst
      have h1 := (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving
         (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space N))) (ν := volume))
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h0.aestronglyMeasurable).mul
        (hm.aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable h1.norm).pow 2))
    · refine Eventually.of_forall fun p => ?_
      change ‖(gaussian N a p.1 : ℂ) * (phase p.1 p.2 * (‖F p.2‖ : ℂ)^2)‖ ≤
          gaussian N a p.1 * ‖F p.2‖ ^ 2
      simp [phase_norm, Complex.norm_real, abs_of_nonneg (gaussian_nonneg N a ha p.1)]
  calc
    _ = ∫ z : Space N, ∫ w : Space N, θ z w := by
      refine integral_congr_ae <| Eventually.of_forall fun z => ?_
      dsimp only
      rw [correlation, ← integral_const_mul]
    _ = ∫ w : Space N, ∫ z : Space N, θ z w := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae <| Eventually.of_forall fun w => ?_
      unfold θ
      simp only [← mul_assoc]
      rw [integral_mul_const, gaussianPhase ha]

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped ComplexInnerProductSpace
namespace Dot051Fourier

open TfcTf000.AlphaZero
open TfcTf000 (massL2 lebesgue)

theorem complex_mem {N : ℕ} {f : Space N → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : Space N => (f x : ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Space N => (f x : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact MemLp.congr_norm hf hm (Eventually.of_forall fun x => (Complex.norm_real (f x)).symm)

theorem correlation_meas {N : ℕ} (f : Space N → ℝ) (hf : AEMeasurable f volume) :
    Measurable (TfcTf000.AlphaZero.correlation (N := N) f) := by
  let F := hf.mk f
  have hF : TfcTf000.AlphaZero.correlation (N := N) f = TfcTf000.AlphaZero.correlation (N := N) F := by
    funext z
    unfold TfcTf000.AlphaZero.correlation
    apply integral_congr_ae
    have hshift := (measurePreserving_sub_right (volume : Measure (Space N)) z).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk
    filter_upwards [hf.ae_eq_mk, hshift] with x hx hxy
    simp only [Function.comp_apply] at hxy
    exact congrArg₂ (· * ·) hx hxy
  rw [hF]
  exact correlation_measurable_of_measurable hf.measurable_mk

def complexProfile {N : ℕ} (f : Space N → ℝ) (hf : MemLp f 2 volume) : Hilbert N :=
  (complex_mem hf).toLp (fun x => (f x : ℂ))

theorem complexProfile_ae {N : ℕ} (f : Space N → ℝ) (hf : MemLp f 2 volume) :
    complexProfile f hf =ᵐ[volume] fun x => (f x : ℂ) :=
  (complex_mem hf).coeFn_toLp

set_option maxHeartbeats 400000 in
theorem cor_complex {N : ℕ} (f : Space N → ℝ) (hf : MemLp f 2 volume) (z : Space N) :
    (∫ x : Space N, inner ℂ (complexProfile f hf x) (complexProfile f hf (x+z))) =
        (TfcTf000.AlphaZero.correlation (N := N) f (-z) : ℂ) := by
  have hreal : Integrable (fun x : Space N => f x * f (x+z)) := by
    simpa only [lebesgue, sub_neg_eq_add] using correlation_integrable (N := N) hf (-z)
  change _ = Complex.ofRealCLM (∫ x : Space N, f x * f (x- (-z)))
  simp_rw [sub_neg_eq_add]
  rw [← Complex.ofRealCLM.integral_comp_comm hreal]
  apply integral_congr_ae
  have hshift := (measurePreserving_add_right (volume : Measure (Space N)) z).quasiMeasurePreserving.ae_eq_comp (complexProfile_ae f hf)
  filter_upwards [complexProfile_ae f hf, hshift] with x hx hxy
  simp only [Function.comp_apply] at hxy
  rw [hx, hxy]
  simp [RCLike.inner_apply, mul_comm]

set_option maxHeartbeats 400000 in
theorem spatial_heat_integrable {N : ℕ} {a : ℝ} (ha : 0 < a)
    (f : Space N → ℝ) (hf : MemLp f 2 volume) (ε : Bool) :
    Integrable (fun z : Space N => gaussian N a z *
      TfcTf000.AlphaZero.correlation (N := N) f (if ε then -z else z)) := by
  have hdom := (gaussian_integrable N ha).mul_const (massL2 f)
  apply hdom.mono'
  · apply (gaussian_measurable N a).aestronglyMeasurable.mul
    have hm := correlation_meas f hf.aestronglyMeasurable.aemeasurable
    cases ε
    · exact hm.aestronglyMeasurable
    · exact (hm.comp measurable_neg).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (gaussian_nonneg N a ha z), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (correlation_abs_le (N := N) hf _) (gaussian_nonneg N a ha z)

theorem frequency_heat_integrable {N : ℕ} {a : ℝ} (ha : 0 < a)
    (F : Hilbert N) :
    Integrable (fun w : Space N => Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a)) * ‖F w‖^2) := by
  apply (hilbert_sq_integrable F).mono'
  · have he : Continuous (fun w : Space N => Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a))) := by fun_prop
    exact he.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable F).norm.pow 2)
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_of_le_one_left (by positivity)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by positivity) ha.le))

set_option maxHeartbeats 600000 in
theorem gaussianCorrelation_real {N : ℕ} {a : ℝ} (ha : 0 < a)
    (f : Space N → ℝ) (hf : MemLp f 2 volume) :
    (∫ z : Space N, gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f z) =
      ∫ w : Space N, Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a)) *
        ‖(𝓕 (complexProfile f hf)) w‖ ^ 2 := by
  let F : Hilbert N := 𝓕 (complexProfile f hf)
  let L : Space N → ℝ := fun z => gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f (-z)
  let R : Space N → ℝ := fun w => Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a)) * ‖F w‖^2
  have hg : Integrable L := spatial_heat_integrable ha f hf true
  have hF : Integrable R := frequency_heat_integrable ha F
  have left_eq :
      (∫ z : Space N, (gaussian N a z : ℂ) *
          ∫ x : Space N, inner ℂ (complexProfile f hf x) (complexProfile f hf (x+z))) =
        Complex.ofRealCLM (∫ z : Space N, L z) := by
    rw [← Complex.ofRealCLM.integral_comp_comm hg]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [cor_complex f hf z]
    exact (Complex.ofReal_mul _ _).symm
  have right_eq :
      (∫ w : Space N, (Real.exp (-(Real.pi ^ 2 * ‖w‖ ^ 2 / a)) : ℂ) * (‖F w‖ : ℂ)^2) =
        Complex.ofRealCLM (∫ w : Space N, R w) := by
    rw [← Complex.ofRealCLM.integral_comp_comm hF]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    change _ = (R w : ℂ)
    unfold R
    push_cast
    rfl
  have hC := gaussianCorrelation ha (complexProfile f hf)
  have hC' := left_eq.symm.trans (hC.trans right_eq)
  have hr : (∫ z : Space N, L z) = ∫ w : Space N, R w := Complex.ofReal_injective hC'
  have hneg : (∫ z : Space N, L z) =
      ∫ z : Space N, gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f z := by
    have h : (∫ z : Space N, gaussian N a (-z) * TfcTf000.AlphaZero.correlation (N := N) f (-z)) =
        ∫ z : Space N, gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f z :=
      integral_neg_eq_self (fun z : Space N => gaussian N a z *
        TfcTf000.AlphaZero.correlation (N := N) f z) volume
    simpa only [L, gaussian, norm_neg] using h
  exact hneg.symm.trans hr

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Dot051Fourier

theorem lintegral_mix {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {ν : Measure A} {μ : Measure X} [SFinite ν] [SFinite μ]
    (w : A → ℝ≥0∞) (K : A → X → ℝ≥0∞) (h : X → ℝ≥0∞)
    (hw : ∀ a, w a ≠ ∞) (hh : ∀ x, h x ≠ ∞)
    (hm : AEMeasurable (fun p : X × A => w p.2 * K p.2 p.1 * h p.1) (μ.prod ν)) :
    (∫⁻ x : X, (∫⁻ a : A, w a * K a x ∂ν) * h x ∂μ) =
      ∫⁻ a : A, w a * (∫⁻ x : X, K a x * h x ∂μ) ∂ν := by
  calc
    _ = ∫⁻ x : X, ∫⁻ a : A, w a * K a x * h x ∂ν ∂μ := by
      apply lintegral_congr
      intro x
      exact (lintegral_mul_const' (h x) _ (hh x)).symm
    _ = ∫⁻ a : A, ∫⁻ x : X, w a * K a x * h x ∂μ ∂ν :=
      lintegral_lintegral_swap hm
    _ = _ := by
      apply lintegral_congr
      intro a
      simp_rw [mul_assoc]
      exact lintegral_const_mul' (w a) _ (hw a)

theorem energy_mix_of_real {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {ν : Measure A} {μ : Measure X} [SFinite ν] [SFinite μ]
    (w : A → ℝ) (K : A → X → ℝ) (h q : X → ℝ)
    (hw : ∀ᵐ a ∂ν, 0 ≤ w a) (hK : ∀ᵐ a ∂ν, ∀ x, 0 ≤ K a x) (hh : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hiA : ∀ᵐ x ∂μ, Integrable (fun a => w a * K a x) ν)
    (hiX : ∀ᵐ a ∂ν, Integrable (fun x => K a x * h x) μ)
    (hrep : ∀ᵐ x ∂μ, (∫ a, w a * K a x ∂ν) = q x)
    (hm : AEMeasurable (fun p : X × A => ENNReal.ofReal (w p.2) *
        ENNReal.ofReal (K p.2 p.1) * ENNReal.ofReal (h p.1)) (μ.prod ν)) :
    (∫⁻ x : X, ENNReal.ofReal (q x * h x) ∂μ) =
      ∫⁻ a : A, ENNReal.ofReal (w a) * ENNReal.ofReal (∫ x : X, K a x * h x ∂μ) ∂ν := by
  have hm' := lintegral_mix (fun a => ENNReal.ofReal (w a))
    (fun a x => ENNReal.ofReal (K a x)) (fun x => ENNReal.ofReal (h x))
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top) hm
  have hleft : (∫⁻ x : X, ENNReal.ofReal (q x * h x) ∂μ) =
      ∫⁻ x : X, (∫⁻ a : A, ENNReal.ofReal (w a) * ENNReal.ofReal (K a x) ∂ν) *
        ENNReal.ofReal (h x) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hiA, hrep, hh] with x hxi hxrep hxnon
    have han : ∀ᵐ a ∂ν, 0 ≤ w a * K a x := by
      filter_upwards [hw, hK] with a ha hka using mul_nonneg ha (hka x)
    have hA : (∫⁻ a : A, ENNReal.ofReal (w a) * ENNReal.ofReal (K a x) ∂ν) =
        ENNReal.ofReal (q x) := by
      rw [← hxrep, ofReal_integral_eq_lintegral_ofReal hxi han]
      apply lintegral_congr_ae
      filter_upwards [hw] with a ha using (ENNReal.ofReal_mul ha).symm
    rw [hA, ENNReal.ofReal_mul' hxnon]
  rw [hleft, hm']
  apply lintegral_congr_ae
  filter_upwards [hiX, hK] with a hai hak
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hai]
  · apply lintegral_congr
    intro x
    exact (ENNReal.ofReal_mul (hak x)).symm
  · filter_upwards [hh] with x hx using mul_nonneg (hak x) hx

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Filter Set
namespace Dot051Fourier

theorem scalar_laplace_integrable {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (u-1) * Real.exp (-(b*t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := u - 1) (b := b) (by linarith) zero_lt_one hb
  simpa only [Real.rpow_one, neg_mul] using h

theorem spatial_row_integrable (N : ℕ) {α : ℝ} (hα : α < (N : ℝ))
    (x : Space N) (hx : x ≠ 0) :
    IntegrableOn (fun a : ℝ => spectralWeight α a * gaussian N a x) (Ioi 0) := by
  let u : ℝ := ((N : ℝ) - α) / 2
  let d : ℝ := Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)
  have hu : 0 < u := by dsimp [u]; linarith
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfun : ∀ a ∈ Ioi (0 : ℝ), spectralWeight α a * gaussian N a x =
      d⁻¹ * (a ^ (u - 1) * Real.exp (-(‖x‖ ^ 2 * a))) := by
    intro a ha
    have ap : 0 < a := ha
    have he : -α / 2 - 1 + (N : ℝ) / 2 = u - 1 := by dsimp [u]; ring
    unfold spectralWeight gaussian d
    rw [Real.div_rpow ap.le Real.pi_pos.le, mul_comm a (‖x‖ ^ 2)]
    calc
      _ = ((a ^ (-α / 2 - 1) * a ^ ((N : ℝ) / 2)) *
          Real.exp (-(‖x‖ ^ 2 * a))) *
            (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [← Real.rpow_add ap, he]; ring
  have hi := (scalar_laplace_integrable hu (by positivity : 0 < ‖x‖ ^ 2)).const_mul d⁻¹
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha using (hfun a ha).symm

theorem frequency_row_integrable {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    IntegrableOn (fun a : ℝ => spectralWeight α a * Real.exp (-(r ^ 2 / (4 * a)))) (Ioi 0) := by
  let u : ℝ := α / 2
  let b : ℝ := r^2 / 4
  let d : ℝ := (2 : ℝ) ^ α * Real.Gamma u
  have hu : 0 < u := by dsimp [u]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have he : ∀ a ∈ Ioi (0 : ℝ), spectralWeight α a * Real.exp (-(r^2/(4*a))) =
      d⁻¹ * ((|(-1 : ℝ)| * a ^ ((-1 : ℝ)-1)) •
        ((a ^ (-1 : ℝ)) ^ (u-1) * Real.exp (-(b * a ^ (-1 : ℝ))))) := by
    intro a ha
    have ap : 0 < a := ha
    have hexp : -α / 2 - 1 = (-1 : ℝ)-1 + (-1) * (u-1) := by dsimp [u]; ring
    have hb' : b * a⁻¹ = r^2/(4*a) := by dsimp [b]; ring
    unfold spectralWeight
    rw [hexp, Real.rpow_add ap, ← Real.rpow_mul ap.le, Real.rpow_neg_one,
      hb', abs_neg, abs_one, one_mul, smul_eq_mul]
    change _ / d * _ = _
    ring
  have hI := scalar_laplace_integrable hu hb
  have hSub := (integrableOn_Ioi_comp_rpow_iff (p := (-1:ℝ))
    (fun a : ℝ => a^(u-1) * Real.exp (-(b*a))) (by norm_num)).mpr hI
  apply Integrable.congr (hSub.const_mul d⁻¹)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha using (he a ha).symm

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Filter Set
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal
namespace Dot051Fourier

theorem spatial_mix {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα : 0 < α) (hαN : α < (N : ℝ))
    (f : Space N → ℝ) (hf : MemLp f 2 volume) (hf0 : NonnegativeAE (N := N) f) :
    (∫⁻ z : Space N, ENNReal.ofReal
      (rieszKernel N α z * TfcTf000.AlphaZero.correlation (N := N) f z)) =
      ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (spectralWeight α a) *
        ENNReal.ofReal (∫ z : Space N, gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f z) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let C : Space N → ℝ := TfcTf000.AlphaZero.correlation (N := N) f
  have hn : ∀ᵐ a ∂ν, 0 < a := ae_restrict_mem measurableSet_Ioi
  have hnz : ∀ᵐ z ∂(volume : Measure (Space N)), z ≠ 0 := by
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact volume.ae_ne 0
  have hm : Measurable (fun p : Space N × ℝ => ENNReal.ofReal (spectralWeight α p.2) *
      ENNReal.ofReal (gaussian N p.2 p.1) * ENNReal.ofReal (C p.1)) := by
    have hw : Measurable (fun p : Space N × ℝ => spectralWeight α p.2) := by
      unfold spectralWeight
      fun_prop
    have hG : Measurable (fun p : Space N × ℝ => gaussian N p.2 p.1) := by
      unfold gaussian
      fun_prop
    have hC : Measurable (fun p : Space N × ℝ => C p.1) :=
      (correlation_meas f hf.aestronglyMeasurable.aemeasurable).comp measurable_fst
    exact (hw.ennreal_ofReal.mul hG.ennreal_ofReal).mul hC.ennreal_ofReal
  apply energy_mix_of_real (ν := ν) (spectralWeight α) (gaussian N) C (rieszKernel N α)
  · exact hn.mono fun _ ha => (spectralWeight_pos hα ha).le
  · exact hn.mono fun a ha z => gaussian_nonneg N a ha z
  · exact Eventually.of_forall (correlation_nonneg (N := N) hf0)
  · exact hnz.mono fun z hz => spatial_row_integrable N hαN z hz
  · exact hn.mono fun _ ha => spatial_heat_integrable ha f hf false
  · filter_upwards [hnz] with z hz
    rw [rieszKernel_eq_of_ne_zero N α hz]
    exact spatial_mellin N hαN z hz
  · exact hm.aemeasurable

end Dot051Fourier
end
end

section
open MeasureTheory Filter Set FourierTransform
open scoped ENNReal
noncomputable section
namespace Dot051Fourier
variable {N : ℕ}

theorem U_measurable (N : ℕ) (f : Space N → ℝ) : Measurable (U N f) := by
  classical
  let g := fun x : Space N => (f x : ℂ)
  by_cases h : MemLp g 2 volume
  · let F := Lp.fourierTransformₗᵢ (Space N) ℂ (h.toLp g)
    have he : U N f = fun ξ => ((2*Real.pi)^(-(N:ℝ)/2) : ℝ) • F (freqScale • ξ) := by
      funext ξ
      dsimp [U]
      rw [dite_eq_left h]
    rw [he]
    exact ((Lp.stronglyMeasurable F).measurable.comp
      (show Measurable (fun ξ : Space N => freqScale • ξ) by fun_prop)).const_smul ((2*Real.pi)^(-(N:ℝ)/2) : ℝ)
  · have he : U N f = fun _ => 0 := by
      funext ξ
      dsimp [U]
      rw [dite_eq_right h]
    rw [he]
    exact measurable_const

theorem U_memLp (N : ℕ) (f : Space N → ℝ) : MemLp (U N f) 2 volume := by
  classical
  let g := fun x : Space N => (f x : ℂ)
  by_cases h : MemLp g 2 volume
  · let F := Lp.fourierTransformₗᵢ (Space N) ℂ (h.toLp g)
    have he : U N f = fun ξ => ((2*Real.pi)^(-(N:ℝ)/2) : ℝ) • F (freqScale • ξ) := by
      funext ξ
      dsimp [U]
      rw [dite_eq_left h]
    have hF : MemLp (fun x => F x) 2
        (Measure.map (fun ξ : Space N => freqScale • ξ) volume) := by
      rw [Measure.map_addHaar_smul _ freqScale_pos.ne']
      exact (Lp.memLp F).smul_measure ENNReal.ofReal_ne_top
    rw [he]
    exact (hF.comp_of_map (by fun_prop)).const_smul ((2*Real.pi)^(-(N:ℝ)/2) : ℝ)
  · have he : U N f = fun _ => 0 := by
      funext ξ
      dsimp [U]
      rw [dite_eq_right h]
    rw [he]
    exact MemLp.zero

theorem U_sq_integrable (N : ℕ) (f : Space N → ℝ) :
    Integrable (fun ξ => ‖U N f ξ‖^2) volume :=
  (U_memLp N f).norm.integrable_sq

theorem U_heat_integrable {a : ℝ} (ha : 0 < a) (f : Space N → ℝ) :
    Integrable (fun ξ => Real.exp (-(‖ξ‖^2/(4*a))) * ‖U N f ξ‖^2) volume := by
  have hm : Continuous (fun ξ : Space N => Real.exp (-(‖ξ‖^2/(4*a)))) := by fun_prop
  apply (U_sq_integrable N f).mono'
    (hm.measurable.mul ((U_measurable N f).norm.pow_const (2:ℕ))).aestronglyMeasurable
  filter_upwards with ξ
  change ‖Real.exp (-(‖ξ‖^2/(4*a))) * ‖U N f ξ‖^2‖ ≤ ‖U N f ξ‖^2
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem scaled_heat_flux {a : ℝ} (ha : 0 < a)
    (f : Space N → ℝ) (hf : MemLp (fun x : Space N => (f x : ℂ)) 2 volume) :
    (∫ ξ : Space N, Real.exp (-(‖ξ‖^2/(4*a))) * ‖U N f ξ‖^2) =
    ∫ w : Space N, Real.exp (-(Real.pi^2 * ‖w‖^2 / a)) *
      ‖Lp.fourierTransformₗᵢ (Space N) ℂ (hf.toLp (fun x => (f x : ℂ))) w‖^2 := by
  have h := scaled_frequency_energy N f hf
    (fun w => Real.exp (-(Real.pi^2 * ‖w‖^2 / a)))
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with ξ
  have he : Real.exp (-(Real.pi^2 * ‖freqScale • ξ‖^2 / a)) =
      Real.exp (-(‖ξ‖^2/(4*a))) := by
    rw [norm_smul, Real.norm_of_nonneg freqScale_pos.le]
    unfold freqScale
    congr 1
    field_simp [Real.pi_ne_zero, ha.ne']
    ring
  rw [he]

end Dot051Fourier
end
end

section
open MeasureTheory
noncomputable section
namespace Dot051Fourier

theorem GaussianHeat {N : ℕ} {a : ℝ} (ha : 0 < a) (f : Space N → ℝ) (hf : MemLp f 2 volume) :
    (∫ z : Space N, gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f z) =
      ∫ ξ : Space N, Real.exp (-(‖ξ‖^2/(4*a))) * ‖U N f ξ‖^2 :=
  (gaussianCorrelation_real ha f hf).trans (scaled_heat_flux ha f (complex_mem hf)).symm

end Dot051Fourier
end
end

section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Dot051Fourier

theorem spectral_mix {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα : 0 < α)
    (f : Space N → ℝ) (hf : MemLp f 2 volume) :
    (∫⁻ ξ : Space N, ENNReal.ofReal (‖ξ‖ ^ (-α) * ‖U N f ξ‖ ^ 2)) =
      ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (spectralWeight α a) * ENNReal.ofReal
        (∫ z : Space N, gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f z) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let K := fun a : ℝ => fun ξ : Space N => Real.exp (-(‖ξ‖^2/(4*a)))
  let h := fun ξ : Space N => ‖U N f ξ‖^2
  let q := fun ξ : Space N => ‖ξ‖ ^ (-α)
  have hne := (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hw : ∀ᵐ a ∂volume.restrict (Ioi 0), 0 ≤ spectralWeight α a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact (spectralWeight_pos hα ha).le
  have hed : ∀ᵐ ξ ∂volume, (∫ a : ℝ in Ioi 0, spectralWeight α a * K a ξ) = q ξ := by
    filter_upwards [hne] with ξ hξ
    exact frequency_mellin hα (norm_pos_iff.mpr hξ)
  have hia : ∀ᵐ ξ ∂volume, Integrable (fun a => spectralWeight α a * K a ξ)
      (volume.restrict (Ioi 0)) := by
    filter_upwards [hne,hed] with ξ hξ he
    by_contra hn
    rw [integral_undef hn] at he
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) (-α)).ne he
  have hix : ∀ᵐ a ∂volume.restrict (Ioi 0), Integrable (fun ξ => K a ξ * h ξ) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact U_heat_integrable ha f
  have hm : Measurable (fun p : Space N × ℝ => ENNReal.ofReal (spectralWeight α p.2) *
      ENNReal.ofReal (K p.2 p.1) * ENNReal.ofReal (h p.1)) := by
    have ha : Measurable (spectralWeight α) := by unfold spectralWeight; fun_prop
    have hb : Measurable (fun p : Space N × ℝ => K p.2 p.1) := by unfold K; fun_prop
    have hc : Measurable h := (U_measurable N f).norm.pow_const _
    exact ((ha.comp measurable_snd).ennreal_ofReal.mul hb.ennreal_ofReal).mul
      (hc.comp measurable_fst).ennreal_ofReal
  refine (energy_mix_of_real (spectralWeight α) K h q hw
    (.of_forall fun a ξ => (Real.exp_pos _).le)
    (.of_forall fun ξ => sq_nonneg _) hia hix hed hm.aemeasurable).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [GaussianHeat ha f hf]

theorem spectral_measurable {N : ℕ} (α : ℝ) (f : Space N → ℝ) :
    Measurable (fun ξ => ‖ξ‖ ^ (-α) * ‖U N f ξ‖ ^ 2) :=
  (measurable_norm.pow_const _).mul ((U_measurable N f).norm.pow_const _)

theorem spectral_of_mix {N : ℕ} {α c : ℝ} (hN : 1 ≤ N) (hα : 0 < α)
    (f : Space N → ℝ) (hf : MemLp f 2 volume) (hc : 0 ≤ c)
    (he : (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (spectralWeight α a) * ENNReal.ofReal
      (∫ z : Space N, gaussian N a z * TfcTf000.AlphaZero.correlation (N := N) f z)) =
      ENNReal.ofReal c) :
    Integrable (fun ξ => ‖ξ‖ ^ (-α) * ‖U N f ξ‖ ^ 2) volume ∧
      c = ∫ ξ, ‖ξ‖ ^ (-α) * ‖U N f ξ‖ ^ 2 := by
  have hh := (spectral_mix hN hα f hf).trans he
  have hn : ∀ ξ : Space N, 0 ≤ ‖ξ‖ ^ (-α) * ‖U N f ξ‖ ^ 2 :=
    fun ξ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hi : Integrable (fun ξ => ‖ξ‖ ^ (-α) * ‖U N f ξ‖ ^ 2) volume :=
    ⟨(spectral_measurable α f).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)] at hh
  exact ⟨hi, (ENNReal.ofReal_eq_ofReal_iff hc (integral_nonneg hn)).mp hh.symm⟩

end Dot051Fourier
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p L : ℝ} {a : ℕ → ℝ} {g : Profile N}


theorem physical_near_of_bounded (hN : 1 ≤ N) (hg : MemLp g 2 (lebesgue N))
    (hunit : massL2 g = 1) (ha : Tendsto a atTop (𝓝 0))
    (hap : ∀ᶠ j in atTop, 0 < a j) {C : ℝ}
    (hB : ∀ᶠ j in atTop, nearTranslationIntegral (a j) g ≤ C) : FiniteNearForm g := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hap.and (ha.eventually_lt_const hn))
  have hpos (j : ℕ) := hk (j+k) (Nat.le_add_left k j)
  have herr (δ : ℝ) (_hδ : 0 < δ) :
      Tendsto (fun _ : ℕ => exteriorL2Error δ g g) atTop (𝓝 0) := by
    have hzero : exteriorL2Error δ g g = 0 := by
      unfold exteriorL2Error massL2
      apply integral_eq_zero_of_ae
      filter_upwards with x
      simp
    rw [hzero]
    exact tendsto_const_nhds
  exact (unit_density_no_concentration (f := fun _ => g) hN
    (ha.comp (tendsto_add_atTop_nat k)) (fun j => (hpos j).1) (fun j => (hpos j).2)
    (fun _ => hg) (fun _ => hunit) hg hunit.le herr
    ((tendsto_add_atTop_nat k).eventually hB)).2.2.1

theorem physical_near_of_limit (hN : 1 ≤ N) (hp : 1 < p) (hg : DensityClass N (2/p) g)
    (ha : Tendsto a atTop (𝓝 0)) (hap : ∀ᶠ j in atTop, 0 < a j)
    (hd : Tendsto (fun j => (intK (a j) g - massL2 g)/a j) atTop (𝓝 L)) :
    FiniteNearForm g := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ha,hap⟩
  have hm := (kernelMassFactor_first_order hN).comp ha'
  have hc := (rieszConstant_div_alpha_tendsto hN).comp ha'
  have hf := (full_class_far_tendsto hN hp hg).comp ha'
  have hs := sphereCoefficient_pos hN
  have hnz : 1 / sphereCoefficient N / 2 ≠ 0 := by positivity
  let B := (firstCoefficient N * massL2 g + (1 / sphereCoefficient N) *
      farCorrelationIntegral 0 g - L) / (1 / sphereCoefficient N / 2)
  have hnear : Tendsto (fun j => nearTranslationIntegral (a j) g) atTop (𝓝 B) := by
    apply ((((hm.mul_const (massL2 g)).add (hc.mul hf)).sub hd).div (hc.div_const 2) hnz).congr'
    filter_upwards [hap,ha.eventually_lt_const (alphaZeroWindow_pos hN hp)] with j hj hw
    have hpar := zeroParameters_isAdmissible hN hp le_rfl hj hw.le
    have hI := partial_density_riesz_pair_integrable hpar hg.nonnegative hg.memLp_m hg.memLp_two
    have hr : 0 < rieszConstant N (a j) := rieszConstant_pos hj hpar.alpha_lt_N
    simp only [Function.comp_apply, Pi.div_apply]
    rw [intK_pair hpar hg.nonnegative hg.memLp_m hg.memLp_two,
      (pairEnergy_first_order_identity hN hj hpar.alpha_lt_N hg.memLp_two hI).2,
      div_eq_iff (by positivity)]
    ring
  exact physical_near_of_bounded hN hg.memLp_two hg.moment_two ha hap
    ((hnear.eventually_lt_const (show B < B + 1 by linarith)).mono fun _ h => h.le)

theorem physical_integral_iff (hN : 1 ≤ N) (hp : 1 < p) (hg : DensityClass N (2/p) g)
    (ha : Tendsto a atTop (𝓝 0)) (hap : ∀ᶠ j in atTop, 0 < a j) :
    Tendsto (fun j => (intK (a j) g - massL2 g)/a j) atTop (𝓝 L) ↔
    FiniteNearForm g ∧ L = criticalForm g := by
  have ha' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ha,hap⟩
  have H (hn : FiniteNearForm g) :
      Tendsto (fun j => (intK (a j) g - massL2 g)/a j) atTop (𝓝 (criticalForm g)) := by
    apply ((full_class_pairEnergy_first_order_tendsto hN hp hg hn).comp ha').congr'
    filter_upwards [hap,ha.eventually_lt_const (alphaZeroWindow_pos hN hp)] with j hj hw
    have hpar := zeroParameters_isAdmissible hN hp le_rfl hj hw.le
    rw [intK_pair hpar hg.nonnegative hg.memLp_m hg.memLp_two, hg.moment_two]
    rfl
  constructor
  · intro h
    have hn := physical_near_of_limit hN hp hg ha hap h
    exact ⟨hn,tendsto_nhds_unique h (H hn)⟩
  · rintro ⟨hn,rfl⟩
    exact H hn

end Tf051Proof
end
end

section
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Dot051Fourier
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r h : X → ℝ} {a : ℕ → ℝ} {b L : ℝ}


theorem diffWeight_int_base (hi : Integrable h μ)
    (hbI : Integrable (fun x => r x ^ (-b) * h x) μ) :
    Integrable (fun x => diffWeight (r x) b * h x) μ := by
  apply ((hbI.sub hi).div_const b).congr
  filter_upwards with x
  change (r x ^ (-b) * h x - h x) / b = _
  unfold diffWeight
  ring

theorem diffWeight_integrable (hrm : AEMeasurable r μ) (hr : ∀ᵐ x ∂μ, 0 < r x)
    (hn : ∀ᵐ x ∂μ, 0 ≤ h x) (hi : Integrable h μ)
    (hbI : Integrable (fun x => r x ^ (-b) * h x) μ) {c : ℝ} (hc : 0 < c) (hcb : c ≤ b) :
    Integrable (fun x => diffWeight (r x) c * h x) μ := by
  have hi' := diffWeight_int_base hi hbI
  have hm : AEMeasurable (fun x => diffWeight (r x) c * h x) μ :=
    (((hrm.pow_const _).sub aemeasurable_const).div_const _).mul hi.aemeasurable
  refine (hi'.abs.add (hi.div_const c)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hr,hn] with x hx hy
  change ‖diffWeight (r x) c * h x‖ ≤ |diffWeight (r x) b * h x| + h x / c
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have ht : -(h x / c) ≤ diffWeight (r x) c * h x := by
      unfold diffWeight
      rw [div_mul_eq_mul_div, ← neg_div]
      apply div_le_div_of_nonneg_right _ hc.le
      nlinarith only [mul_nonneg (Real.rpow_nonneg hx.le (-c)) hy]
    exact (neg_le_neg (le_add_of_nonneg_left (abs_nonneg _))).trans ht
  · exact (mul_le_mul_of_nonneg_right (diffWeight_mono hx hc hcb) hy).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (div_nonneg hy hc.le)))

theorem int_of_eventual_l1 {F : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hme : ∀ j, AEStronglyMeasurable (F j) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hcap : ∀ᶠ j in atTop, Integrable (F j) μ ∧ (∫ x, ‖F j x‖ ∂μ) ≤ C) :
    Integrable f μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ hme hlim, ?_⟩
  change (∫⁻ x, ‖f x‖ₑ ∂μ) < ⊤
  have he : (∫⁻ x, ‖f x‖ₑ ∂μ) = ∫⁻ x, liminf (fun j => ‖F j x‖ₑ) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hlim] with x hx
    simpa only [ofReal_norm] using (ENNReal.tendsto_ofReal hx.norm).liminf_eq.symm
  rw [he]
  refine lt_of_le_of_lt (lintegral_liminf_le' (fun j => (hme j).aemeasurable.eNorm)) ?_
  refine lt_of_le_of_lt (liminf_le_of_frequently_le ?_) (ENNReal.ofReal_lt_top (r := C))
  apply Eventually.frequently
  filter_upwards [hcap] with j hj
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hj.1]
  exact ENNReal.ofReal_le_ofReal hj.2

theorem diffWeight_integral_iff (hrm : AEMeasurable r μ) (hr : ∀ᵐ x ∂μ, 0 < r x)
    (hn : ∀ᵐ x ∂μ, 0 ≤ h x) (hi : Integrable h μ) (hb : 0 < b)
    (hbI : Integrable (fun x => r x ^ (-b) * h x) μ)
    (ha : Tendsto a atTop (𝓝 0)) (hap : ∀ᶠ j in atTop, 0 < a j) :
    Tendsto (fun j => ∫ x, diffWeight (r x) (a j) * h x ∂μ) atTop (𝓝 L) ↔
    Integrable (fun x => Real.log (r x) * h x) μ ∧ L = ∫ x, -Real.log (r x) * h x ∂μ := by
  let F := fun j x => diffWeight (r x) (a j) * h x
  let G := fun x => diffWeight (r x) b * h x
  let f := fun x => -Real.log (r x) * h x
  have ha' : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,hap.mono fun _ h => h.ne'⟩
  have hlt := ha.eventually_lt_const hb
  have hgm : Integrable G μ := diffWeight_int_base hi hbI
  have hm (j : ℕ) : AEStronglyMeasurable (F j) μ :=
    ((((hrm.pow_const _).sub aemeasurable_const).div_const _).mul hi.aemeasurable).aestronglyMeasurable
  have ht : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x)) := by
    filter_upwards [hr] with x hx
    exact ((diffWeight_tendsto hx).comp ha').mul_const (h x)
  have hge : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, F j x ≤ G x := by
    filter_upwards [hap,hlt] with j hj hj'
    filter_upwards [hr,hn] with x hx hy
    exact mul_le_mul_of_nonneg_right (diffWeight_mono hx hj hj'.le) hy
  have hlo : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, f x ≤ F j x := by
    filter_upwards [hap] with j hj
    filter_upwards [ht,hr,hn] with x hx hx' hy
    apply le_of_tendsto hx
    filter_upwards [hap,ha.eventually_lt_const hj] with k hk hk'
    exact mul_le_mul_of_nonneg_right (diffWeight_mono hx' hk hk'.le) hy
  have hiff : Integrable f μ ↔ Integrable (fun x => Real.log (r x) * h x) μ := by
    simp only [f, neg_mul]
    exact integrable_neg_iff
  have hD (hf : Integrable f μ) :
      Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) ?_
      (hgm.abs.add hf.abs) ht
    filter_upwards [hlo,hge] with j hj hj'
    filter_upwards [hj,hj'] with x hx hx'
    change ‖F j x‖ ≤ |G x| + |f x|
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hx,hx',neg_le_abs (f x),le_abs_self (G x),
      abs_nonneg (f x),abs_nonneg (G x)]
  constructor
  · intro hl
    have hf : Integrable f μ := by
      refine int_of_eventual_l1 (C := (∫ x, 2 * |G x| ∂μ) - (L - 1)) hm ht ?_
      filter_upwards [hap,hlt,hge,hl.eventually_const_lt (show L-1 < L by linarith)]
        with j hj hj' hjg hjl
      have hi' : Integrable (F j) μ := diffWeight_integrable hrm hr hn hi hbI hj hj'.le
      refine ⟨hi',?_⟩
      calc
        _ ≤ ∫ x, 2 * |G x| - F j x ∂μ := by
          apply integral_mono_ae hi'.norm ((hgm.abs.const_mul _).sub hi')
          filter_upwards [hjg] with x hx
          change ‖F j x‖ ≤ 2 * |G x| - F j x
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith only [hx,le_abs_self (G x),abs_nonneg (G x)]
        _ ≤ _ := by
          rw [integral_sub (hgm.abs.const_mul _) hi']
          exact sub_le_sub_left hjl.le _
    exact ⟨hiff.mp hf,tendsto_nhds_unique hl (hD hf)⟩
  · rintro ⟨hi',rfl⟩
    exact hD (hiff.mpr hi')

theorem diffWeight_integral_eq (hi : Integrable h μ)
    (hbI : Integrable (fun x => r x ^ (-b) * h x) μ) :
    (∫ x, diffWeight (r x) b * h x ∂μ) =
      ((∫ x, r x ^ (-b) * h x ∂μ) - ∫ x, h x ∂μ) / b := by
  rw [← integral_sub hbI hi, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  unfold diffWeight
  ring

end Dot051Fourier
end
end

section
open Filter MeasureTheory Set FourierTransform
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open scoped ENNReal Topology
noncomputable section
namespace Dot051Fourier

theorem hilbert_real_mass {N : ℕ}
    (F : Lp ℂ 2 (volume : Measure (Dot051Fourier.Space N))) :
    (∫ ξ, ‖F ξ‖ ^ 2) = ‖F‖ ^ 2 := by
  calc
    _ = ∫ ξ, inner ℝ (F ξ) (F ξ) := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = _ := real_inner_self_eq_norm_sq F

theorem U_mass {N : ℕ} {f : Profile N} (hf : MemLp f 2 (lebesgue N)) :
    (∫ ξ, ‖U N f ξ‖ ^ 2) = massL2 f := by
  let g := fun x => (f x : ℂ)
  have hg : MemLp g 2 volume :=
    MemLp.congr_norm hf
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun x => (Complex.norm_real (f x)).symm)
  have hs := scaled_frequency_energy N f hg (fun _ => 1)
  simp only [one_mul] at hs
  rw [hs, hilbert_real_mass, LinearIsometryEquiv.norm_map, ← hilbert_real_mass]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with ξ hξ
  change ‖hg.toLp g ξ‖ ^ 2 = |f ξ| ^ 2
  rw [hξ]
  simp [g, Complex.norm_real, Real.norm_eq_abs]

theorem Fourier_bridge_of_riesz_mult {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 1 < p)
    (hp2 : p < 2) {f : Profile N} (hf : DensityClass N (2/p) f)
    (hMult : ∀ {α : ℝ}, 0 < α → α < min (N:ℝ) (N*(p-1)) →
      Integrable (fun ξ => ‖ξ‖^(-α)*‖U N f ξ‖^2) volume ∧
      intK α f = ∫ ξ, ‖ξ‖^(-α)*‖U N f ξ‖^2) :
    (FiniteNearForm f ↔ Integrable (fun ξ => Real.log ‖ξ‖ * ‖U N f ξ‖^2) volume) ∧
    (FiniteNearForm f → criticalForm f = ∫ ξ, -Real.log ‖ξ‖ * ‖U N f ξ‖^2) := by
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have h₁ : 1 ≤ N := by omega
  have hdim : (0:ℝ) < N := Nat.cast_pos.mpr h₁
  have hr : ∀ᵐ ξ ∂(volume : Measure (Dot051Fourier.Space N)), 0 < ‖ξ‖ :=
    (volume.ae_ne (0 : Dot051Fourier.Space N)).mono fun _ hx => norm_pos_iff.mpr hx
  let H := fun ξ => ‖U N f ξ‖ ^ 2
  have hH : (∫ ξ, H ξ) = massL2 f := U_mass hf.memLp_two
  have hI : Integrable H volume := by
    by_contra h
    rw [integral_undef h, hf.moment_two] at hH
    exact zero_ne_one hH
  let b := (N:ℝ) * (p-1) / 2
  have hpos : 0 < (N:ℝ)*(p-1) := mul_pos hdim (sub_pos.mpr hp)
  have hb : 0 < b := half_pos hpos
  have hB : b < min (N:ℝ) (N*(p-1)) := by
    unfold b
    exact lt_min (by nlinarith) (half_lt_self hpos)
  let a := fun j : ℕ => (1 / ((j:ℝ)+1)) * b
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const b
  have hp' (j : ℕ) : 0 < a j := by unfold a; positivity
  have hap : ∀ᶠ j in atTop, 0 < a j := .of_forall hp'
  have haB (j : ℕ) : a j < min (N:ℝ) (N*(p-1)) := by
    refine lt_of_le_of_lt (mul_le_of_le_one_left hb.le ?_) hB
    rw [div_le_iff₀ (by positivity)]
    simp
  have he : (fun j => ∫ ξ, diffWeight ‖ξ‖ (a j) * H ξ) =
      (fun j => (intK (a j) f - massL2 f)/a j) := by
    funext j
    obtain ⟨hi,hq⟩ := hMult (hp' j) (haB j)
    rw [diffWeight_integral_eq (r := fun ξ => ‖ξ‖) hI hi, hH, hq]
  have hbridge (L : ℝ) : (FiniteNearForm f ∧ L = criticalForm f) ↔
      Integrable (fun ξ => Real.log ‖ξ‖ * H ξ) volume ∧ L = ∫ ξ, -Real.log ‖ξ‖ * H ξ := by
    have hd := diffWeight_integral_iff (L := L) measurable_norm.aemeasurable hr
      (.of_forall (fun ξ => sq_nonneg _)) hI hb (hMult hb hB).1 ha hap
    rw [he] at hd
    exact (physical_integral_iff h₁ hp hf ha hap).symm.trans hd
  constructor
  · exact ⟨fun h => ((hbridge _).mp ⟨h,rfl⟩).1,
      fun h => ((hbridge _).mpr ⟨h,rfl⟩).1⟩
  · exact fun h => ((hbridge _).mp ⟨h,rfl⟩).2

end Dot051Fourier
end
end

section
noncomputable section
open MeasureTheory Filter Set
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
open scoped ENNReal
namespace Dot051Fourier

theorem rieszMult {N : ℕ} {p α : ℝ} (hN : 1 ≤ N) (hp : 1 < p)
    {f : Profile N} (hf : DensityClass N (2/p) f)
    (hα : 0 < α) (hαmax : α < min (N:ℝ) (N*(p-1))) :
    Integrable (fun ξ => ‖ξ‖^(-α) * ‖U N f ξ‖^2) volume ∧
      intK α f = ∫ ξ, ‖ξ‖^(-α) * ‖U N f ξ‖^2 := by
  have hαN := hαmax.trans_le (min_le_left _ _)
  have hαp : α < (N:ℝ)*(p-1) := hαmax.trans_le (min_le_right _ _)
  have hNp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hp0 : 0 < p := by linarith
  have hPar : (zeroParameters N p (2*p) α).IsAdmissible := by
    change 1 ≤ N ∧ 0 < α ∧ α < (N : ℝ) ∧
      ((N : ℝ) + α) / (N : ℝ) < p ∧ 2 * (N : ℝ) * p / ((N : ℝ) + α) < 2 * p
    refine ⟨hN,hα,hαN,?_,?_⟩
    · rw [div_lt_iff₀ hNp]
      linarith
    · rw [div_lt_iff₀ (add_pos hNp hα)]
      nlinarith [mul_pos hp0 hα]
  have hPair := hf.riesz_pair_integrable hPar
  have hInt := weighted_correlation_integrable hPair
  have hI : intK α f =
      ∫ z : Dot051Fourier.Space N, rieszKernel N α z *
        TfcTf000.AlphaZero.correlation (N := N) f z := by
    rw [intK_pair hPar hf.nonnegative hf.memLp_m hf.memLp_two]
    exact pairEnergy_eq_correlation hPair
  have hnon (z : Dot051Fourier.Space N) :
      0 ≤ rieszKernel N α z * TfcTf000.AlphaZero.correlation (N := N) f z :=
    mul_nonneg (rieszKernel_nonneg hα hαN z) (correlation_nonneg hf.nonnegative z)
  have hC : 0 ≤ intK α f := hI.symm ▸ integral_nonneg hnon
  have hM := spatial_mix hN hα hαN f hf.memLp_two hf.nonnegative
  have hE : (∫⁻ a : ℝ in Ioi 0,
      ENNReal.ofReal (spectralWeight α a) *
        ENNReal.ofReal (∫ z : Dot051Fourier.Space N, gaussian N a z *
          TfcTf000.AlphaZero.correlation (N := N) f z)) = ENNReal.ofReal (intK α f) := by
    rw [← hM, hI]
    exact (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hnon)).symm
  exact spectral_of_mix hN hα f hf.memLp_two hC hE

theorem Fourier_bridge {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 1 < p)
    (hp2 : p < 2) {f : Profile N} (hf : DensityClass N (2/p) f) :
    (FiniteNearForm f ↔ Integrable (fun ξ => Real.log ‖ξ‖ * ‖U N f ξ‖^2) volume) ∧
    (FiniteNearForm f → criticalForm f = ∫ ξ, -Real.log ‖ξ‖ * ‖U N f ξ‖^2) := by
  apply Fourier_bridge_of_riesz_mult hN hp hp2 hf
  exact fun hα hmax => rieszMult (by omega) hp hf hα hmax

end Dot051Fourier
end
end
