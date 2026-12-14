import Conjectures.Tfc.Route251.Part4Band
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

section Householder3

def householder3LM (v0 v1 v2 : ℝ) : X3 →ₗ[ℝ] X3 :=
  let nv2 : ℝ := v0 ^ 2 + v1 ^ 2 + v2 ^ 2
  { toFun := fun y =>
      if nv2 = 0 then y
      else
        let d : ℝ := 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / nv2
        WithLp.toLp 2 ![y 0 - d * v0, y 1 - d * v1, y 2 - d * v2]
    map_add' := fun y z => by
      by_cases h : nv2 = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c y => by
      by_cases h : nv2 = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        ext i; fin_cases i <;> simp <;> ring }

def householder3 (v0 v1 v2 : ℝ) : X3 ≃ₗᵢ[ℝ] X3 where
  toLinearEquiv :=
    LinearEquiv.ofLinear (householder3LM v0 v1 v2) (householder3LM v0 v1 v2)
      (by
        ext y i
        change (householder3LM v0 v1 v2 (householder3LM v0 v1 v2 y)) i = y i
        unfold householder3LM
        by_cases h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0
        · simp [h]
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
          fin_cases i <;> simp <;> field_simp [h] <;> ring)
      (by
        ext y i
        change (householder3LM v0 v1 v2 (householder3LM v0 v1 v2 y)) i = y i
        unfold householder3LM
        by_cases h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0
        · simp [h]
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
          fin_cases i <;> simp <;> field_simp [h] <;> ring)
  norm_map' y := by
    change ‖householder3LM v0 v1 v2 y‖ = ‖y‖
    unfold householder3LM
    by_cases h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0
    · simp [h]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
      have hsq : ‖(WithLp.toLp 2 ![y 0 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v0,
          y 1 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v1,
          y 2 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v2] : X3)‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_sq_X3, norm_sq_X3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [h]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![y 0 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v0,
          y 1 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v1,
          y 2 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v2] : X3), norm_nonneg y]

lemma exists_isometry_to_e0 (x : X3) :
    ∃ H : X3 ≃ₗᵢ[ℝ] X3, H x = WithLp.toLp 2 ![‖x‖, 0, 0] := by
  let H := householder3 (x 0 - ‖x‖) (x 1) (x 2)
  refine ⟨H, ?_⟩
  change householder3LM (x 0 - ‖x‖) (x 1) (x 2) x = _
  unfold householder3LM
  have hnx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_X3 x
  by_cases h : (x 0 - ‖x‖) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
    have h0 : x 0 = ‖x‖ := by nlinarith [sq_nonneg (x 0 - ‖x‖), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - ‖x‖), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 - ‖x‖), sq_nonneg (x 1), sq_nonneg (x 2)]
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
    have hdot : 2 * (x 0 * (x 0 - ‖x‖) + x 1 * x 1 + x 2 * x 2) =
        (x 0 - ‖x‖) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by linarith [hnx]
    have hd1 : 2 * (x 0 * (x 0 - ‖x‖) + x 1 * x 1 + x 2 * x 2) /
        ((x 0 - ‖x‖) ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 1 := by rw [hdot, div_self h]
    ext i; fin_cases i <;> simp [hd1]

end Householder3

section ShellAverage

lemma integral_inv_quad_shell {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : s ≠ r) :
    ∫ u in (-1 : ℝ)..1, 1 / (r ^ 2 + s ^ 2 - 2 * r * s * u) =
      (1 / (r * s)) * Real.log (|(r + s) / (r - s)|) := by
  have hpos_on : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, 0 < r ^ 2 + s ^ 2 - 2 * r * s * u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have hdiff : 0 < (r - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    nlinarith [hu.2, mul_pos hr hs]
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -(1 / (2 * r * s)) * Real.log (r ^ 2 + s ^ 2 - 2 * r * s * t))
        (1 / (r ^ 2 + s ^ 2 - 2 * r * s * u)) u := by
    intro u hu
    have hlin : HasDerivAt (fun t : ℝ => r ^ 2 + s ^ 2 - 2 * r * s * t) (-(2 * r * s)) u := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * r * s * t) (2 * r * s) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * r * s)
      have h2 : HasDerivAt (fun t : ℝ => r ^ 2 + s ^ 2 - 2 * r * s * t) (0 - 2 * r * s) u :=
        (hasDerivAt_const u (r ^ 2 + s ^ 2)).sub h1
      rwa [zero_sub] at h2
    have hlog := (Real.hasDerivAt_log (hpos_on u hu).ne').comp u hlin
    have hmul := hlog.const_mul (-(1 / (2 * r * s)))
    have hval : -(1 / (2 * r * s)) * ((r ^ 2 + s ^ 2 - 2 * r * s * u)⁻¹ * -(2 * r * s)) =
        1 / (r ^ 2 + s ^ 2 - 2 * r * s * u) := by
      have hrs : r * s ≠ 0 := (mul_pos hr hs).ne'
      have hden : r ^ 2 + s ^ 2 - 2 * r * s * u ≠ 0 := (hpos_on u hu).ne'
      field_simp [hrs, hden]
    rwa [hval] at hmul
  have hint : IntervalIntegrable (fun u : ℝ => 1 / (r ^ 2 + s ^ 2 - 2 * r * s * u)) volume (-1) 1 := by
    have hcont : ContinuousOn (fun u : ℝ => 1 / (r ^ 2 + s ^ 2 - 2 * r * s * u)) (Set.uIcc (-1) 1) :=
      continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun u hu => (hpos_on u hu).ne'
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : r ^ 2 + s ^ 2 - 2 * r * s * 1 = (r - s) ^ 2 := by ring
  have h2 : r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (r + s) ^ 2 := by ring
  rw [h1, h2]
  have hsub_ne : r - s ≠ 0 := sub_ne_zero.mpr hne.symm
  have hadd_pos : 0 < r + s := by linarith
  have hlog_eq : Real.log ((r + s) ^ 2) - Real.log ((r - s) ^ 2) = 2 * Real.log (|(r + s) / (r - s)|) := by
    rw [← Real.log_div (sq_pos_of_pos hadd_pos).ne' (sq_pos_of_ne_zero hsub_ne).ne',
        ← div_pow, ← sq_abs ((r + s) / (r - s)), Real.log_pow]
    push_cast; ring
  calc -(1 / (2 * r * s)) * Real.log ((r - s) ^ 2) - -(1 / (2 * r * s)) * Real.log ((r + s) ^ 2)
      = (1 / (2 * r * s)) * (Real.log ((r + s) ^ 2) - Real.log ((r - s) ^ 2)) := by ring
    _ = (1 / (2 * r * s)) * (2 * Real.log (|(r + s) / (r - s)|)) := by rw [hlog_eq]
    _ = (1 / (r * s)) * Real.log (|(r + s) / (r - s)|) := by
        have hrs : r * s ≠ 0 := (mul_pos hr hs).ne'
        field_simp [hrs]

lemma potential_radial_zero_lintegral {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ s, 0 ≤ h s) :
    ∫⁻ y : X3, ENNReal.ofReal (KFun (0 - y) * h ‖y‖) ∂volume =
      ENNReal.ofReal (2 / Real.pi) * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (h s) ∂volume := by
  have heq : (fun y : X3 => ENNReal.ofReal (KFun (0 - y) * h ‖y‖)) =
      fun y => ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖y‖ ^ 2) * h ‖y‖) := by
    funext y; rw [KFun_eq, zero_sub, norm_neg]
  rw [heq]
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * s ^ 2) * h s)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((measurable_const.div (measurable_const.mul (continuous_pow 2).measurable)).mul hm)
  change ∫⁻ y : X3, f ‖y‖ ∂volume = _
  rw [lintegral_X3_radial hf]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ 2) * f s = ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) * ENNReal.ofReal (h s) := by
    intro s hs
    have hs0 : 0 < s := hs
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (sq_nonneg s), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hs0.ne', Real.pi_ne_zero]
  have hm_ofh : Measurable (fun s : ℝ => ENNReal.ofReal (h s)) := ENNReal.measurable_ofReal.comp hm
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_const_mul _ hm_ofh,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp [Real.pi_ne_zero]; ring

lemma potential_radial_pos_lintegral {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ s, 0 ≤ h s)
    {x : X3} (hx : x ≠ 0) :
    ∫⁻ y : X3, ENNReal.ofReal (KFun (x - y) * h ‖y‖) ∂volume =
      ENNReal.ofReal (1 / (Real.pi * ‖x‖)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * h s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) ∂volume := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  obtain ⟨H, hHx⟩ := exists_isometry_to_e0 x
  have hmp : MeasurePreserving H.symm (volume : Measure X3) (volume : Measure X3) :=
    H.symm.measurePreserving
  rw [← hmp.lintegral_comp_emb H.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  have hcongr_H : (fun y : X3 => ENNReal.ofReal (KFun (x - H.symm y) * h ‖H.symm y‖)) =
      fun y => ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * (r ^ 2 + ‖y‖ ^ 2 - 2 * r * ‖y‖ * (y 0 / ‖y‖))) * h ‖y‖) := by
    funext y
    rw [KFun_eq, H.symm.norm_map]
    have hdist : ‖x - H.symm y‖ ^ 2 = r ^ 2 + ‖y‖ ^ 2 - 2 * r * ‖y‖ * (y 0 / ‖y‖) := by
      have h1 : ‖x - H.symm y‖ = ‖H x - y‖ := by
        have := H.norm_map (x - H.symm y)
        rw [map_sub, LinearIsometryEquiv.apply_symm_apply] at this
        exact this.symm
      rw [h1, hHx, norm_sq_X3]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_sub]
      have hny := norm_sq_X3 y
      by_cases hy0 : ‖y‖ = 0
      · have hyz : y = 0 := norm_eq_zero.mp hy0
        subst hyz; simp [r]
      · field_simp [hy0]; linarith [hny]
    rw [hdist]
  rw [hcongr_H]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * (r ^ 2 + p.1 ^ 2 - 2 * r * p.1 * p.2)) * h p.1)
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.div (measurable_const.mul
        ((measurable_const.add (continuous_fst.pow 2).measurable).sub
          ((measurable_const.mul measurable_fst).mul measurable_snd)))).mul (hm.comp measurable_fst))
  change ∫⁻ y : X3, F (‖y‖, y 0 / ‖y‖) ∂volume = _
  rw [lintegral_X3_cyl hF]
  have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (s ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, F (s, u) ∂volume =
        ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * r)) *
          ENNReal.ofReal (s * h s * Real.log (|(r + s) / (r - s)|)) := by
    have hne_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), s ≠ r := by
      rw [ae_iff]; simp [measure_mono_null (Set.inter_subset_right) (measure_singleton r)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_ae] with s hs hne
    have hs0 : 0 < s := hs
    have hpos_on : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < r ^ 2 + s ^ 2 - 2 * r * s * u := by
      intro u hu
      have hdiff : 0 < (r - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
      nlinarith [hu.2, mul_pos hr hs0]
    have hcont_u : ContinuousOn (fun u : ℝ => 1 / (2 * Real.pi ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * u)) * h s)
        (Set.Icc (-1) 1) :=
      (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
        fun u hu => (mul_pos (by positivity) (hpos_on u hu)).ne').mul continuousOn_const
    have hint_u : IntegrableOn (fun u : ℝ => 1 / (2 * Real.pi ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * u)) * h s)
        (Set.Ioo (-1) 1) volume :=
      hcont_u.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn_u : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] fun u : ℝ =>
        1 / (2 * Real.pi ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * u)) * h s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hp := hpos_on u ⟨hu.1.le, hu.2.le⟩
      have hh := hnn s; positivity
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hrearr : (fun u : ℝ => 1 / (2 * Real.pi ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * u)) * h s) =
        fun u => (h s / (2 * Real.pi ^ 2)) * (1 / (r ^ 2 + s ^ 2 - 2 * r * s * u)) := by
      funext u; field_simp [Real.pi_ne_zero]
    rw [hrearr, intervalIntegral.integral_const_mul, integral_inv_quad_shell hr hs0 hne,
        ← ENNReal.ofReal_mul (sq_nonneg s), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hr.ne', hs0.ne', Real.pi_ne_zero]
  rw [lintegral_congr_ae hae_s]
  have hm_rhs : Measurable (fun s : ℝ => ENNReal.ofReal (s * h s * Real.log (|(r + s) / (r - s)|))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_id.mul hm)).mul
        (Real.measurable_log.comp (continuous_abs.measurable.comp
          ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))))
  rw [lintegral_const_mul _ hm_rhs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hcoef : 2 * Real.pi * (1 / (2 * Real.pi ^ 2 * r)) = 1 / (Real.pi * ‖x‖) := by
    dsimp only [r]; field_simp [Real.pi_ne_zero, hr.ne']
  rw [hcoef]

end ShellAverage

section LayerCakeAndKernel

-- Layer-cake comparison for antitone h ≥ 0 with h(s) → 0 at ∞:
-- If ∫_0^R k1 ≤ C ∫_0^R k2 for all R > 0, then ∫_0^∞ k1 h ≤ C ∫_0^∞ k2 h!
lemma lintegral_antitone_le_of_ball {h : ℝ → ℝ} (hanti : Antitone h) (hnn : ∀ s, 0 ≤ h s)
    (hlim0 : Tendsto h atTop (𝓝 0)) {k1 k2 : ℝ → ℝ≥0∞} (hk1 : Measurable k1) (hk2 : Measurable k2)
    {c : ℝ} (hc : 0 ≤ c)
    (hball : ∀ R : ℝ, 0 < R →
      ∫⁻ s in Set.Ioo (0 : ℝ) R, k1 s ∂volume ≤
        ENNReal.ofReal c * ∫⁻ s in Set.Ioo (0 : ℝ) R, k2 s ∂volume) :
    ∫⁻ s in Set.Ioi (0 : ℝ), k1 s * ENNReal.ofReal (h s) ∂volume ≤
      ENNReal.ofReal c * ∫⁻ s in Set.Ioi (0 : ℝ), k2 s * ENNReal.ofReal (h s) ∂volume := by
  have hm_h : Measurable h := hanti.measurable
  have hlayer : ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      ∫⁻ s in Set.Ioi (0 : ℝ), k s * ENNReal.ofReal (h s) ∂volume =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
          (if t < h s then k s else 0) ∂volume ∂volume := by
    intro k hk
    have hpt : ∀ s : ℝ, k s * ENNReal.ofReal (h s) =
        ∫⁻ t in Set.Ioi (0 : ℝ), (if t < h s then k s else 0) ∂volume := by
      intro s
      have hset : (fun t : ℝ => if t < h s then k s else 0) =
          (Set.Iio (h s)).indicator (fun _ => k s) := by
        funext t; by_cases ht : t < h s <;> simp [Set.indicator, ht]
      rw [hset, lintegral_indicator measurableSet_Iio, setLIntegral_const,
          Measure.restrict_apply measurableSet_Iio]
      have hinter : Set.Iio (h s) ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 (h s) := by
        ext t; simp [and_comm]
      rw [hinter, Real.volume_Ioo, sub_zero]
    simp_rw [hpt]
    have hm_pair : Measurable (fun p : ℝ × ℝ => if p.2 < h p.1 then k p.1 else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd (hm_h.comp measurable_fst))
        (hk.comp measurable_fst) measurable_const
    exact lintegral_lintegral_swap hm_pair.aemeasurable
  rw [hlayer k1 hk1, hlayer k2 hk2, ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => ?_)
  have ht_pos : 0 < t := ht
  let E : Set ℝ := {s : ℝ | 0 < s ∧ t < h s}
  have hrew : ∀ (k : ℝ → ℝ≥0∞),
      ∫⁻ s in Set.Ioi (0 : ℝ), (if t < h s then k s else 0) ∂volume = ∫⁻ s in E, k s ∂volume := by
    intro k
    have h1 : ∫⁻ s in Set.Ioi (0 : ℝ), (if t < h s then k s else 0) ∂volume =
        ∫⁻ s in Set.Ioi (0 : ℝ), {s : ℝ | t < h s}.indicator k s ∂volume := by
      refine lintegral_congr fun s => ?_
      by_cases hs : t < h s <;> simp [Set.indicator, hs]
    rw [h1, lintegral_indicator (measurableSet_lt measurable_const hm_h),
        Measure.restrict_restrict (measurableSet_lt measurable_const hm_h)]
    have hset : {s : ℝ | t < h s} ∩ Set.Ioi (0 : ℝ) = E := by ext s; simp [E, and_comm]
    rw [hset]
  rw [hrew k1, hrew k2]
  by_cases hne : E.Nonempty
  · have hbdd : BddAbove E := by
      rw [Metric.tendsto_atTop] at hlim0
      obtain ⟨M, hM⟩ := hlim0 t ht_pos
      refine ⟨max M 1, fun s hs => ?_⟩
      by_contra hgt
      push Not at hgt
      have h1 := hM s (le_trans (le_max_left M 1) hgt.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn s)] at h1
      linarith [hs.2]
    let R : ℝ := sSup E
    obtain ⟨s0, hs0⟩ := hne
    have hR_pos : 0 < R := lt_of_lt_of_le hs0.1 (le_csSup hbdd hs0)
    have hsub1 : Set.Ioo (0 : ℝ) R ⊆ E := by
      intro s hs
      obtain ⟨s1, hs1, hss1⟩ := (lt_csSup_iff hbdd ⟨s0, hs0⟩).mp hs.2
      exact ⟨hs.1, lt_of_lt_of_le hs1.2 (hanti hss1.le)⟩
    have hsub2 : E ⊆ Set.Ioc (0 : ℝ) R := fun s hs => ⟨hs.1, le_csSup hbdd hs⟩
    have hE_ae : E =ᵐ[volume] Set.Ioo (0 : ℝ) R := by
      refine ae_eq_set.mpr ⟨?_, by simp [Set.diff_eq_empty.mpr hsub1]⟩
      have hdiff : E \ Set.Ioo (0 : ℝ) R ⊆ ({R} : Set ℝ) := by
        intro s ⟨hsE, hsNot⟩
        have hle := (hsub2 hsE).2
        have hge : R ≤ s := by
          by_contra hlt; push Not at hlt; exact hsNot ⟨(hsub2 hsE).1, hlt⟩
        exact le_antisymm hle hge
      exact measure_mono_null hdiff (measure_singleton R)
    rw [setLIntegral_congr hE_ae, setLIntegral_congr hE_ae]
    exact hball R hR_pos
  · have hemp : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, setLIntegral_empty, setLIntegral_empty, mul_zero]

-- Shared derivative helpers for log((1+t)/(1-t)) and log((t+1)/(t-1))
private lemma hasDerivAt_log_ratio_lt {t : ℝ} (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
    HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
    have := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    rwa [zero_add] at this
  have hb : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    rwa [zero_sub] at this
  have hq := ha.div hb h2.ne'
  have hl : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)))
      (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
    hq.log (div_pos h1 h2).ne'
  have hval : ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t)) = 2 / (1 - t ^ 2) := by
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1.ne', h2.ne', h1t2]; ring
  rwa [hval] at hl

private lemma hasDerivAt_log_ratio_gt {t : ℝ} (h1 : 0 < t + 1) (h2 : 0 < t - 1) :
    HasDerivAt (fun s : ℝ => Real.log ((s + 1) / (s - 1))) (-(2 / (t ^ 2 - 1))) t := by
  have ha : HasDerivAt (fun s : ℝ => s + 1) 1 t := by
    have := (hasDerivAt_id t).add (hasDerivAt_const t (1 : ℝ))
    rwa [add_zero] at this
  have hb : HasDerivAt (fun s : ℝ => s - 1) 1 t := by
    have := (hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))
    rwa [sub_zero] at this
  have hq := ha.div hb h2.ne'
  have hl : HasDerivAt (fun s : ℝ => Real.log ((s + 1) / (s - 1)))
      (((1 * (t - 1) - (t + 1) * 1) / (t - 1) ^ 2) / ((t + 1) / (t - 1))) t :=
    hq.log (div_pos h1 h2).ne'
  have hval : ((1 * (t - 1) - (t + 1) * 1) / (t - 1) ^ 2) / ((t + 1) / (t - 1)) = -(2 / (t ^ 2 - 1)) := by
    have ht2 : t ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [h1.ne', h2.ne', ht2]; ring
  rwa [hval] at hl

private lemma measurable_u_log_ratio :
    Measurable (fun u : ℝ => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|))) :=
  ENNReal.measurable_ofReal.comp
    (measurable_id.mul (Real.measurable_log.comp (continuous_abs.measurable.comp
      ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))))

-- Elementary log bounds on [0, 1)
lemma log_ratio_ge_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + (2 / 3 : ℝ) * u ^ 3 ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - (2 * t + (2 / 3 : ℝ) * t ^ 3)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (2 * t ^ 4 / (1 - t ^ 2)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2, hu1]
    have hlog := hasDerivAt_log_ratio_lt h1pt h1mt
    have hpoly : HasDerivAt (fun s : ℝ => 2 * s + (2 / 3 : ℝ) * s ^ 3) (2 + 2 * t ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
        have := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ); convert this using 1; ring
      exact ha.add hb
    have hsub := hlog.sub hpoly
    convert hsub using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [h1pt, h1mt]
    field_simp [h1t2]; ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hu1]
        positivity)
  have hge := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hf0] at hge; dsimp only [f] at hge; linarith

lemma log_ratio_le_inv_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) := by
  let f : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2, hu1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hrat : HasDerivAt (fun s : ℝ => 2 * s / (1 - s ^ 2)) (2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
        convert this using 1; ring
      convert ha.div hb h1t2.ne' using 1
      field_simp [h1t2.ne']; ring
    have hlog := hasDerivAt_log_ratio_lt h1pt h1mt
    convert hrat.sub hlog using 1
    field_simp [h1t2.ne']; ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hderiv t (interior_subset ht)).deriv]; positivity)
  have hge := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hf0] at hge; dsimp only [f] at hge; linarith

lemma log_ratio_le_cbrt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) ^ ((1 : ℝ) / 3) := by
  let f : ℝ → ℝ := fun t => 2 * t * (1 - t ^ 2) ^ (-(1 : ℝ) / 3) - Real.log ((1 + t) / (1 - t))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * (1 - (1 / 3 : ℝ) * t ^ 2 - (1 - t ^ 2) ^ ((1 : ℝ) / 3)) *
        (1 - t ^ 2) ^ (-(4 : ℝ) / 3)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2, hu1]
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hinner : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      convert this using 1; ring
    have hrp : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ (-(1 : ℝ) / 3))
        ((-(1 : ℝ) / 3) * (1 - t ^ 2) ^ (-(1 : ℝ) / 3 - 1) * (-(2 * t))) t := by
      exact (Real.hasDerivAt_rpow_const (Or.inl h1t2.ne')).comp t hinner
    have hprod := ha.mul hrp
    have hlog := hasDerivAt_log_ratio_lt h1pt h1mt
    convert hprod.sub hlog using 1
    have hpow1 : (1 - t ^ 2) ^ (-(1 : ℝ) / 3) = (1 - t ^ 2) * (1 - t ^ 2) ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_one_add' h1t2.le (by norm_num : (1 : ℝ) + -(4 : ℝ) / 3 ≠ 0)]
      congr 1; norm_num
    have hpow2 : (1 - t ^ 2) ^ (-(1 : ℝ) / 3 - 1) = (1 - t ^ 2) ^ (-(4 : ℝ) / 3) := by
      congr 1; norm_num
    have hpow3 : 1 / (1 - t ^ 2) = (1 - t ^ 2) ^ ((1 : ℝ) / 3) * (1 - t ^ 2) ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_add h1t2]
      have : (1 : ℝ) / 3 + -(4 : ℝ) / 3 = -1 := by norm_num
      rw [this, Real.rpow_neg_one, one_div]
    rw [hpow2]
    have h2div : 2 / (1 - t ^ 2) = 2 * ((1 - t ^ 2) ^ ((1 : ℝ) / 3) * (1 - t ^ 2) ^ (-(4 : ℝ) / 3)) := by
      rw [← hpow3]; ring
    rw [h2div, hpow1]; ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hu1]
        have hber : (1 - t ^ 2) ^ ((1 : ℝ) / 3) ≤ 1 - (1 / 3 : ℝ) * t ^ 2 := by
          have hnn1 : 0 ≤ 1 - (1 / 3 : ℝ) * t ^ 2 := by nlinarith [ht'.1, ht'.2, hu1]
          have hcub : ((1 - t ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (1 - (1 / 3 : ℝ) * t ^ 2) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1t2.le]; norm_num
            have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht'.1, ht'.2, hu1]
            nlinarith [sq_nonneg (t ^ 2)]
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt hnn1 (by norm_num : 3 ≠ 0)
          linarith
        exact mul_nonneg (by linarith) (Real.rpow_nonneg h1t2.le _))
  have hge := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hf0] at hge; dsimp only [f] at hge
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hneg : (1 - u ^ 2) ^ (-(1 : ℝ) / 3) = ((1 - u ^ 2) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1u2.le]
  rw [hneg] at hge
  conv_rhs => rw [div_eq_mul_inv]
  linarith

-- Exact evaluation of ∫_0^x u * log |(1+u)/(1-u)| du
set_option maxHeartbeats 400000 in
lemma lintegral_u_log_ratio {x : ℝ} (hx : 0 < x) :
    ∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) ∂volume =
      ENNReal.ofReal (if x = 1 then 1 else x + ((x ^ 2 - 1) / 2) * Real.log (|(1 + x) / (1 - x)|)) := by
  have hanti_lt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 →
      ∫ u in a..b, u * Real.log ((1 + u) / (1 - u)) =
        (b + ((b ^ 2 - 1) / 2) * Real.log ((1 + b) / (1 - b))) -
        (a + ((a ^ 2 - 1) / 2) * Real.log ((1 + a) / (1 - a))) := by
    intro a b ha hab hb
    have hderiv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => t + ((t ^ 2 - 1) / 2) * Real.log ((1 + t) / (1 - t)))
          (u * Real.log ((1 + u) / (1 - u))) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have h1pu : 0 < 1 + u := by linarith [hu.1, ha]
      have h1mu : 0 < 1 - u := by linarith [hu.2, hb]
      have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
      have hlog := hasDerivAt_log_ratio_lt h1pu h1mu
      have hq : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / 2) u u := by
        have hd : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / 2) (((2 : ℕ) * u ^ (2 - 1) - 0) / 2) u :=
          ((hasDerivAt_pow 2 u).sub (hasDerivAt_const u (1 : ℝ))).div_const 2
        have hval : (((2 : ℕ) : ℝ) * u ^ (2 - 1) - 0) / 2 = u := by norm_num
        rwa [hval] at hd
      have hall := (hasDerivAt_id u).add (hq.mul hlog)
      have hval2 : 1 + (u * Real.log ((1 + u) / (1 - u)) + (u ^ 2 - 1) / 2 * (2 / (1 - u ^ 2))) =
          u * Real.log ((1 + u) / (1 - u)) := by field_simp [h1u2]; ring
      rwa [hval2] at hall
    have hcont : ContinuousOn (fun u : ℝ => u * Real.log ((1 + u) / (1 - u))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_id.mul (Real.continuousOn_log.comp
        ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          fun u hu => (by linarith [hu.2, hb] : 1 - u ≠ 0))
        fun u hu => (div_pos (by linarith [hu.1, ha]) (by linarith [hu.2, hb])).ne')
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hanti_gt : ∀ a b : ℝ, 1 < a → a ≤ b →
      ∫ u in a..b, u * Real.log ((u + 1) / (u - 1)) =
        (b + ((b ^ 2 - 1) / 2) * Real.log ((b + 1) / (b - 1))) -
        (a + ((a ^ 2 - 1) / 2) * Real.log ((a + 1) / (a - 1))) := by
    intro a b ha hab
    have hderiv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => t + ((t ^ 2 - 1) / 2) * Real.log ((t + 1) / (t - 1)))
          (u * Real.log ((u + 1) / (u - 1))) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hup1 : 0 < u + 1 := by linarith [hu.1, ha]
      have hum1 : 0 < u - 1 := by linarith [hu.1, ha]
      have hu2m1 : u ^ 2 - 1 ≠ 0 := by nlinarith
      have hlog := hasDerivAt_log_ratio_gt hup1 hum1
      have hq : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / 2) u u := by
        have hd : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / 2) (((2 : ℕ) * u ^ (2 - 1) - 0) / 2) u :=
          ((hasDerivAt_pow 2 u).sub (hasDerivAt_const u (1 : ℝ))).div_const 2
        have hval : (((2 : ℕ) : ℝ) * u ^ (2 - 1) - 0) / 2 = u := by norm_num
        rwa [hval] at hd
      have hall := (hasDerivAt_id u).add (hq.mul hlog)
      have hval2 : 1 + (u * Real.log ((u + 1) / (u - 1)) + (u ^ 2 - 1) / 2 * -(2 / (u ^ 2 - 1))) =
          u * Real.log ((u + 1) / (u - 1)) := by field_simp [hu2m1]; ring
      rwa [hval2] at hall
    have hcont : ContinuousOn (fun u : ℝ => u * Real.log ((u + 1) / (u - 1))) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine continuousOn_id.mul (Real.continuousOn_log.comp
        ((continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const)
          fun u hu => (by linarith [hu.1, ha] : u - 1 ≠ 0))
        fun u hu => (div_pos (by linarith [hu.1, ha]) (by linarith [hu.1, ha])).ne')
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  -- Unit interval (0, 1) via monotone convergence on (0, 1 - 1/(n+2))
  have hunit : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) ∂volume =
      ENNReal.ofReal 1 := by
    let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hseq_pos : ∀ n, 0 < seq n := fun n => by
      dsimp only [seq]; have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr this; linarith
    have hseq_lt : ∀ n, seq n < 1 := fun n => by dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hseq_mono : Monotone seq := fun m n hmn => by
      dsimp only [seq]
      have h1 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : m + 2 ≤ n + 2)
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) h1
      linarith
    have hunion : (⋃ n : ℕ, Set.Ioo (0 : ℝ) (seq n)) = Set.Ioo (0 : ℝ) 1 := by
      ext u; simp only [Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · rintro ⟨n, h0, hlt⟩; exact ⟨h0, hlt.trans (hseq_lt n)⟩
      · rintro ⟨h0, h1⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - u))
        refine ⟨N, h0, ?_⟩
        dsimp only [seq]
        have hlt : 1 / ((N : ℝ) + 2) < 1 - u := by
          rw [div_lt_iff₀ (by positivity)]
          have h1mu : 0 < 1 - u := by linarith
          have := (div_lt_iff₀ h1mu).mp hN
          nlinarith [h1mu]
        linarith
    have hmon : Monotone (fun n : ℕ => (Set.Ioo (0 : ℝ) (seq n)).indicator
        (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)))) := by
      intro m n hmn u
      exact Set.indicator_le_indicator_of_subset (Set.Ioo_subset_Ioo_right (hseq_mono hmn)) (fun _ => zero_le') u
    have hsup : (fun u : ℝ => (Set.Ioo (0 : ℝ) 1).indicator
        (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|))) u) =
        fun u => ⨆ n : ℕ, (Set.Ioo (0 : ℝ) (seq n)).indicator
          (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|))) u := by
      funext u
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        rw [← hunion, Set.mem_iUnion] at hu
        obtain ⟨n0, hn0⟩ := hu
        apply le_antisymm
        · exact le_iSup_of_le n0 (by rw [Set.indicator_of_mem hn0])
        · exact iSup_le fun n => Set.indicator_le_self _ _ u
      · rw [Set.indicator_of_notMem hu]
        symm; apply le_antisymm
        · refine iSup_le fun n => ?_
          have hnot : u ∉ Set.Ioo (0 : ℝ) (seq n) := fun h => hu ⟨h.1, h.2.trans (hseq_lt n)⟩
          rw [Set.indicator_of_notMem hnot]
        · exact zero_le'
    rw [← lintegral_indicator measurableSet_Ioo, hsup,
        lintegral_iSup (fun n => measurable_u_log_ratio.indicator measurableSet_Ioo) hmon]
    have hterm : ∀ n : ℕ, ∫⁻ u : ℝ, (Set.Ioo (0 : ℝ) (seq n)).indicator
          (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|))) u ∂volume =
        ENNReal.ofReal (seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((1 + seq n) / (1 - seq n))) := by
      intro n
      rw [lintegral_indicator measurableSet_Ioo]
      have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) (seq n),
          ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) =
            ENNReal.ofReal (u * Real.log ((1 + u) / (1 - u))) := by
        intro u hu
        rw [abs_of_pos (div_pos (by linarith [hu.1]) (by linarith [hu.2, hseq_lt n]))]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
      have hcont : ContinuousOn (fun u : ℝ => u * Real.log ((1 + u) / (1 - u))) (Set.Icc 0 (seq n)) :=
        continuousOn_id.mul (Real.continuousOn_log.comp
          ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
            fun u hu => (by linarith [hu.2, hseq_lt n] : 1 - u ≠ 0))
          fun u hu => (div_pos (by linarith [hu.1]) (by linarith [hu.2, hseq_lt n])).ne')
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (seq n))] fun u : ℝ => u * Real.log ((1 + u) / (1 - u)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hge1 : 1 ≤ (1 + u) / (1 - u) := (one_le_div (by linarith [hu.2, hseq_lt n])).mpr (by linarith [hu.1])
        exact mul_nonneg hu.1.le (Real.log_nonneg hge1)
      rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hseq_pos n).le,
          hanti_lt 0 (seq n) le_rfl (hseq_pos n).le (hseq_lt n)]
      simp
    simp_rw [hterm]
    -- Show iSup_n ofReal (F (seq n)) = ofReal 1
    apply le_antisymm
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      have hge1 : 1 ≤ (1 + seq n) / (1 - seq n) :=
        (one_le_div (by linarith [hseq_lt n])).mpr (by linarith [hseq_pos n])
      have hlog_nn : 0 ≤ Real.log ((1 + seq n) / (1 - seq n)) := Real.log_nonneg hge1
      have hneg : (seq n ^ 2 - 1) / 2 ≤ 0 := by nlinarith [hseq_pos n, hseq_lt n]
      nlinarith [hseq_lt n]
    · -- For every ε > 0, pick large n so seq n + ((seq n^2 - 1)/2) log((1+seq n)/(1-seq n)) > 1 - ε
      refine le_of_forall_pos_le_add fun ε hε => ?_
      -- Use log y ≤ 2 √y for y = (1 + seq n)/(1 - seq n) ≤ 2 * (n + 2)
      -- Then |(seq n^2 - 1)/2 * log| ≤ (1 - seq n) * 2 * √(2*(n+2)) = 2 * √2 / √(n+2) → 0!
      have hlim : Tendsto (fun n : ℕ => seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((1 + seq n) / (1 - seq n)))
          atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt ((4 / δ) ^ 2)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hn2 : 0 < (n : ℝ) + 2 := by positivity
        have h1ms : 1 - seq n = 1 / ((n : ℝ) + 2) := by dsimp only [seq]; ring
        have h1ps : 1 + seq n ≤ 2 := by linarith [hseq_lt n]
        have hlog_bd : Real.log ((1 + seq n) / (1 - seq n)) ≤ 2 * Real.sqrt (2 * ((n : ℝ) + 2)) := by
          have hy_pos : 0 < (1 + seq n) / (1 - seq n) := div_pos (by linarith [hseq_pos n]) (by linarith [hseq_lt n])
          have hrt_pos : 0 < Real.sqrt ((1 + seq n) / (1 - seq n)) := Real.sqrt_pos.mpr hy_pos
          have h1 := Real.log_le_sub_one_of_pos hrt_pos
          have h2 : Real.log ((1 + seq n) / (1 - seq n)) = 2 * Real.log (Real.sqrt ((1 + seq n) / (1 - seq n))) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hy_pos.le]
          have h3 : (1 + seq n) / (1 - seq n) ≤ 2 * ((n : ℝ) + 2) := by
            rw [h1ms, div_div_eq_mul_div, div_one]; nlinarith
          have h4 := Real.sqrt_le_sqrt h3
          linarith
        have hge1 : 1 ≤ (1 + seq n) / (1 - seq n) :=
          (one_le_div (by linarith [hseq_lt n])).mpr (by linarith [hseq_pos n])
        have hlog_nn : 0 ≤ Real.log ((1 + seq n) / (1 - seq n)) := Real.log_nonneg hge1
        have hupper : seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((1 + seq n) / (1 - seq n)) ≤ 1 := by
          have : (seq n ^ 2 - 1) / 2 ≤ 0 := by nlinarith [hseq_pos n, hseq_lt n]
          nlinarith [hseq_lt n]
        have hterm2 : -(((seq n ^ 2 - 1) / 2) * Real.log ((1 + seq n) / (1 - seq n))) ≤
            3 / Real.sqrt ((n : ℝ) + 2) := by
          have hfac : -((seq n ^ 2 - 1) / 2) = (1 / ((n : ℝ) + 2)) * ((1 + seq n) / 2) := by
            rw [← h1ms]; ring
          rw [← neg_mul, hfac]
          have h1 : (1 / ((n : ℝ) + 2)) * ((1 + seq n) / 2) * Real.log ((1 + seq n) / (1 - seq n)) ≤
              (1 / ((n : ℝ) + 2)) * 1 * (2 * Real.sqrt (2 * ((n : ℝ) + 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hlog_bd hlog_nn (by positivity)
          have h2 : (1 / ((n : ℝ) + 2)) * 1 * (2 * Real.sqrt (2 * ((n : ℝ) + 2))) =
              2 * Real.sqrt 2 / Real.sqrt ((n : ℝ) + 2) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hsq : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hn2.le
            have hsp : Real.sqrt ((n : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr hn2).ne'
            field_simp [hn2.ne', hsp]; linarith [hsq]
          have hrt2 : 2 * Real.sqrt 2 ≤ 3 := by
            have : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          have h3 : 2 * Real.sqrt 2 / Real.sqrt ((n : ℝ) + 2) ≤ 3 / Real.sqrt ((n : ℝ) + 2) :=
            div_le_div_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
          linarith
        have hgap : 1 - (seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((1 + seq n) / (1 - seq n))) ≤
            4 / Real.sqrt ((n : ℝ) + 2) := by
          have h1 : 1 - seq n ≤ 1 / Real.sqrt ((n : ℝ) + 2) := by
            rw [h1ms]
            have hge1 : 1 ≤ Real.sqrt ((n : ℝ) + 2) := by
              rw [Real.le_sqrt (by norm_num) hn2.le]; linarith [Nat.cast_nonneg (α := ℝ) n]
            have hle : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
              nlinarith [Real.sq_sqrt hn2.le]
            exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn2) hle
          have hadd : 1 / Real.sqrt ((n : ℝ) + 2) + 3 / Real.sqrt ((n : ℝ) + 2) = 4 / Real.sqrt ((n : ℝ) + 2) := by ring
          linarith
        have hlt_δ : 4 / Real.sqrt ((n : ℝ) + 2) < δ := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn2)]
          have hgt : (4 / δ) ^ 2 < (n : ℝ) + 2 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have hrt := Real.sqrt_lt_sqrt (sq_nonneg (4 / δ)) hgt
          rw [Real.sqrt_sq (by positivity)] at hrt
          have := (div_lt_iff₀ hδ).mp hrt
          linarith
        rw [abs_of_nonpos (by linarith)]; linarith
      have hlim_e : Tendsto (fun n : ℕ => ENNReal.ofReal (seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((1 + seq n) / (1 - seq n))))
          atTop (𝓝 (ENNReal.ofReal 1)) := (ENNReal.continuous_ofReal.tendsto 1).comp hlim
      have hle_sup : ENNReal.ofReal 1 ≤ ⨆ n : ℕ, ENNReal.ofReal (seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((1 + seq n) / (1 - seq n))) :=
        le_of_tendsto hlim_e (Eventually.of_forall fun n =>
          le_iSup (fun k : ℕ => ENNReal.ofReal (seq k + ((seq k ^ 2 - 1) / 2) * Real.log ((1 + seq k) / (1 - seq k)))) n)
      exact hle_sup.trans (le_self_add)
  -- Split into x < 1, x = 1, x > 1
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [if_neg hx1.ne]
    have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) x,
        ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) =
          ENNReal.ofReal (u * Real.log ((1 + u) / (1 - u))) := fun u hu => by
      rw [abs_of_pos (div_pos (by linarith [hu.1]) (by linarith [hu.2, hx1]))]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    have hcont : ContinuousOn (fun u : ℝ => u * Real.log ((1 + u) / (1 - u))) (Set.Icc 0 x) :=
      continuousOn_id.mul (Real.continuousOn_log.comp
        ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          fun u hu => (by linarith [hu.2, hx1] : 1 - u ≠ 0))
        fun u hu => (div_pos (by linarith [hu.1]) (by linarith [hu.2, hx1])).ne')
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 x)] fun u : ℝ => u * Real.log ((1 + u) / (1 - u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg hu.1.le (Real.log_nonneg ((one_le_div (by linarith [hu.2, hx1])).mpr (by linarith [hu.1])))
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
        hanti_lt 0 x le_rfl hx.le hx1, abs_of_pos (div_pos (by linarith) (by linarith))]
    simp
  · simp only [↓reduceIte]; exact hunit
  · rw [if_neg hx1.ne']
    -- Split (0, x) = (0, 1) ∪ {1} ∪ (1, x)
    have hsplit : Set.Ioo (0 : ℝ) x =ᵐ[volume] Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) x := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : Set.Ioo (0 : ℝ) x \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) x) ⊆ ({1} : Set ℝ) := by
          intro u ⟨hu, hnot⟩
          simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff] at hnot ⊢
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact hnot (Or.inl ⟨hu.1, h⟩)
          · exact hnot (Or.inr ⟨h, hu.2⟩)
        exact measure_mono_null hsub (measure_singleton 1)
      · have hemp : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo (1 : ℝ) x) \ Set.Ioo (0 : ℝ) x = ∅ := by
          ext u; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
          rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hnot⟩
          · exact hnot ⟨h1, h2.trans hx1⟩
          · exact hnot ⟨lt_trans zero_lt_one h1, h2⟩
        rw [hemp, measure_empty]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioo (1 : ℝ) x) :=
      Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_gt hu1.2 hu2.1
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj, hunit]
    -- Compute ∫⁻ u in Ioo 1 x via monotone convergence on (1 + (x-1)/(n+2), x)
    have htail : ∫⁻ u in Set.Ioo (1 : ℝ) x, ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) ∂volume =
        ENNReal.ofReal ((x + ((x ^ 2 - 1) / 2) * Real.log ((x + 1) / (x - 1))) - 1) := by
      let seq : ℕ → ℝ := fun n => 1 + (x - 1) / ((n : ℝ) + 2)
      have hseq_gt : ∀ n, 1 < seq n := fun n => by dsimp only [seq]; linarith [show (0 : ℝ) < (x - 1) / ((n : ℝ) + 2) by positivity]
      have hseq_lt : ∀ n, seq n < x := fun n => by
        dsimp only [seq]
        have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : (x - 1) / ((n : ℝ) + 2) < x - 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
        linarith
      have hseq_anti : Antitone seq := fun m n hmn => by
        dsimp only [seq]
        have h1 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : m + 2 ≤ n + 2)
        have h2 : (x - 1) / ((n : ℝ) + 2) ≤ (x - 1) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h1
        linarith
      have hunion : (⋃ n : ℕ, Set.Ioo (seq n) x) = Set.Ioo (1 : ℝ) x := by
        ext u; simp only [Set.mem_iUnion, Set.mem_Ioo]
        constructor
        · rintro ⟨n, h1, h2⟩; exact ⟨(hseq_gt n).trans h1, h2⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨N, hN⟩ := exists_nat_gt ((x - 1) / (u - 1))
          refine ⟨N, ?_, h2⟩
          dsimp only [seq]
          have hlt : (x - 1) / ((N : ℝ) + 2) < u - 1 := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by linarith : 0 < u - 1)).mp hN
            nlinarith [show 0 < u - 1 by linarith]
          linarith
      have hmon : Monotone (fun n : ℕ => (Set.Ioo (seq n) x).indicator
          (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)))) := fun m n hmn u =>
        Set.indicator_le_indicator_of_subset (Set.Ioo_subset_Ioo_left (hseq_anti hmn)) (fun _ => zero_le') u
      have hsup : (fun u : ℝ => (Set.Ioo (1 : ℝ) x).indicator
          (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|))) u) =
          fun u => ⨆ n : ℕ, (Set.Ioo (seq n) x).indicator
            (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|))) u := by
        funext u
        by_cases hu : u ∈ Set.Ioo (1 : ℝ) x
        · rw [Set.indicator_of_mem hu]
          rw [← hunion, Set.mem_iUnion] at hu
          obtain ⟨n0, hn0⟩ := hu
          exact le_antisymm (le_iSup_of_le n0 (by rw [Set.indicator_of_mem hn0]))
            (iSup_le fun n => Set.indicator_le_self _ _ u)
        · rw [Set.indicator_of_notMem hu]; symm
          exact le_antisymm (iSup_le fun n => by
            have hnot : u ∉ Set.Ioo (seq n) x := fun h => hu ⟨(hseq_gt n).trans h.1, h.2⟩
            rw [Set.indicator_of_notMem hnot]) zero_le'
      rw [← lintegral_indicator measurableSet_Ioo, hsup,
          lintegral_iSup (fun n => measurable_u_log_ratio.indicator measurableSet_Ioo) hmon]
      have hterm : ∀ n : ℕ, ∫⁻ u : ℝ, (Set.Ioo (seq n) x).indicator
            (fun u => ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|))) u ∂volume =
          ENNReal.ofReal ((x + ((x ^ 2 - 1) / 2) * Real.log ((x + 1) / (x - 1))) -
            (seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((seq n + 1) / (seq n - 1)))) := by
        intro n
        rw [lintegral_indicator measurableSet_Ioo]
        have hcongr : ∀ u ∈ Set.Ioo (seq n) x,
            ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) =
              ENNReal.ofReal (u * Real.log ((u + 1) / (u - 1))) := by
          intro u hu
          have hu1 : 1 < u := (hseq_gt n).trans hu.1
          have habs : |(1 + u) / (1 - u)| = (u + 1) / (u - 1) := by
            rw [abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith)]; ring
          rw [habs]
        rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
        have hcont : ContinuousOn (fun u : ℝ => u * Real.log ((u + 1) / (u - 1))) (Set.Icc (seq n) x) :=
          continuousOn_id.mul (Real.continuousOn_log.comp
            ((continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const)
              fun u hu => (by linarith [hu.1, hseq_gt n] : u - 1 ≠ 0))
            fun u hu => (div_pos (by linarith [hu.1, hseq_gt n]) (by linarith [hu.1, hseq_gt n])).ne')
        have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (seq n) x)] fun u : ℝ => u * Real.log ((u + 1) / (u - 1)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hu1 : 1 < u := (hseq_gt n).trans hu.1
          exact mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))
        rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn,
            setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hseq_lt n).le,
            hanti_gt (seq n) x (hseq_gt n) (hseq_lt n).le]
      simp_rw [hterm]
      -- Limit of F(seq n) → 1 as n → ∞
      have hF_lim : Tendsto (fun n : ℕ => seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((seq n + 1) / (seq n - 1)))
          atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (x + 1) ^ 2 / δ) ^ 2)
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hn2 : 0 < (n : ℝ) + 2 := by positivity
        have hsm1 : seq n - 1 = (x - 1) / ((n : ℝ) + 2) := by dsimp only [seq]; ring
        have hsp1 : seq n + 1 ≤ x + 1 := by linarith [hseq_lt n]
        have hge1 : 1 ≤ (seq n + 1) / (seq n - 1) :=
          (one_le_div (by linarith [hseq_gt n])).mpr (by linarith [hseq_gt n])
        have hlog_nn : 0 ≤ Real.log ((seq n + 1) / (seq n - 1)) := Real.log_nonneg hge1
        have hlow : 1 ≤ seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((seq n + 1) / (seq n - 1)) := by
          have : 0 ≤ (seq n ^ 2 - 1) / 2 := by nlinarith [hseq_gt n]
          nlinarith [hseq_gt n]
        have hlog_bd : Real.log ((seq n + 1) / (seq n - 1)) ≤ 2 * Real.sqrt ((seq n + 1) / (seq n - 1)) := by
          have hy : 0 < (seq n + 1) / (seq n - 1) := div_pos (by linarith [hseq_gt n]) (by linarith [hseq_gt n])
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
          have h2 : Real.log ((seq n + 1) / (seq n - 1)) = 2 * Real.log (Real.sqrt ((seq n + 1) / (seq n - 1))) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hy.le]
          linarith
        have hdiff_le : (seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((seq n + 1) / (seq n - 1))) - 1 ≤
            (seq n - 1) + (seq n - 1) * ((seq n + 1) / 2) * (2 * Real.sqrt ((seq n + 1) / (seq n - 1))) := by
          have hfac : (seq n ^ 2 - 1) / 2 = (seq n - 1) * ((seq n + 1) / 2) := by ring
          rw [hfac]
          have : 0 ≤ (seq n - 1) * ((seq n + 1) / 2) := by nlinarith [hseq_gt n]
          nlinarith
        have hterm2 : (seq n - 1) * ((seq n + 1) / 2) * (2 * Real.sqrt ((seq n + 1) / (seq n - 1))) =
            Real.sqrt (seq n - 1) * ((seq n + 1) * Real.sqrt (seq n + 1)) := by
          rw [Real.sqrt_div (by linarith [hseq_gt n])]
          have hpos1 : 0 < seq n - 1 := by linarith [hseq_gt n]
          have hsp : Real.sqrt (seq n - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
          have hdiv : (seq n - 1) / Real.sqrt (seq n - 1) = Real.sqrt (seq n - 1) := by
            rw [div_eq_iff hsp, Real.mul_self_sqrt hpos1.le]
          calc (seq n - 1) * ((seq n + 1) / 2) * (2 * (Real.sqrt (seq n + 1) / Real.sqrt (seq n - 1)))
              = ((seq n - 1) / Real.sqrt (seq n - 1)) * ((seq n + 1) * Real.sqrt (seq n + 1)) := by ring
            _ = Real.sqrt (seq n - 1) * ((seq n + 1) * Real.sqrt (seq n + 1)) := by rw [hdiv]
        have hrt_sm1 : Real.sqrt (seq n - 1) ≤ Real.sqrt (x + 1) / Real.sqrt ((n : ℝ) + 2) := by
          rw [hsm1, Real.sqrt_div (by linarith)]
          exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
        have hsm1_bd : seq n - 1 ≤ (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) := by
          rw [hsm1]
          have hrt_le : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
            have hge : 1 ≤ Real.sqrt ((n : ℝ) + 2) := by
              rw [Real.le_sqrt (by norm_num) hn2.le]; linarith [Nat.cast_nonneg (α := ℝ) n]
            nlinarith [Real.sq_sqrt hn2.le]
          calc (x - 1) / ((n : ℝ) + 2) ≤ (x - 1) / Real.sqrt ((n : ℝ) + 2) :=
                div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hn2) hrt_le
            _ ≤ (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) :=
                div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
        have hterm2_bd : (seq n - 1) * ((seq n + 1) / 2) * (2 * Real.sqrt ((seq n + 1) / (seq n - 1))) ≤
            (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) := by
          rw [hterm2]
          have h1 : Real.sqrt (seq n - 1) * ((seq n + 1) * Real.sqrt (seq n + 1)) ≤
              (Real.sqrt (x + 1) / Real.sqrt ((n : ℝ) + 2)) * ((x + 1) * Real.sqrt (x + 1)) :=
            mul_le_mul hrt_sm1 (mul_le_mul hsp1 (Real.sqrt_le_sqrt hsp1) (Real.sqrt_nonneg _) (by linarith))
              (by positivity) (by positivity)
          have hsq : Real.sqrt (x + 1) * Real.sqrt (x + 1) = x + 1 := Real.mul_self_sqrt (by linarith)
          have h2 : (Real.sqrt (x + 1) / Real.sqrt ((n : ℝ) + 2)) * ((x + 1) * Real.sqrt (x + 1)) =
              (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) := by
            calc (Real.sqrt (x + 1) / Real.sqrt ((n : ℝ) + 2)) * ((x + 1) * Real.sqrt (x + 1))
                = (Real.sqrt (x + 1) * Real.sqrt (x + 1)) * (x + 1) / Real.sqrt ((n : ℝ) + 2) := by ring
              _ = (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) := by rw [hsq]; ring
          linarith
        have hlt_δ : 2 * (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) < δ := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn2)]
          have hgt : (2 * (x + 1) ^ 2 / δ) ^ 2 < (n : ℝ) + 2 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
          rw [Real.sqrt_sq (by positivity)] at hrt
          have := (div_lt_iff₀ hδ).mp hrt
          linarith
        rw [abs_of_nonneg (by linarith)]
        have hcomb : (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) + (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) =
            2 * (x + 1) ^ 2 / Real.sqrt ((n : ℝ) + 2) := by ring
        linarith
      apply le_antisymm
      · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
        have hge1 : 1 ≤ (seq n + 1) / (seq n - 1) :=
          (one_le_div (by linarith [hseq_gt n])).mpr (by linarith [hseq_gt n])
        have hlog_nn : 0 ≤ Real.log ((seq n + 1) / (seq n - 1)) := Real.log_nonneg hge1
        have hpos : 0 ≤ (seq n ^ 2 - 1) / 2 := by nlinarith [hseq_gt n]
        nlinarith [hseq_gt n]
      · have hlim_sub : Tendsto (fun n : ℕ =>
            (x + ((x ^ 2 - 1) / 2) * Real.log ((x + 1) / (x - 1))) -
              (seq n + ((seq n ^ 2 - 1) / 2) * Real.log ((seq n + 1) / (seq n - 1))))
            atTop (𝓝 ((x + ((x ^ 2 - 1) / 2) * Real.log ((x + 1) / (x - 1))) - 1)) :=
          tendsto_const_nhds.sub hF_lim
        have hlim_e := (ENNReal.continuous_ofReal.tendsto _).comp hlim_sub
        exact le_of_tendsto hlim_e (Eventually.of_forall fun n => le_iSup _ n)
    have hFx_ge1 : 0 ≤ (x + ((x ^ 2 - 1) / 2) * Real.log ((x + 1) / (x - 1))) - 1 := by
      have hge1 : 1 ≤ (x + 1) / (x - 1) := (one_le_div (by linarith)).mpr (by linarith)
      have hlog_nn : 0 ≤ Real.log ((x + 1) / (x - 1)) := Real.log_nonneg hge1
      have hpos : 0 ≤ (x ^ 2 - 1) / 2 := by nlinarith
      nlinarith
    rw [htail, ← ENNReal.ofReal_add (by norm_num) hFx_ge1]
    have habs : |(1 + x) / (1 - x)| = (x + 1) / (x - 1) := by
      rw [abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith)]; ring
    rw [habs]; congr 1; ring

-- Scaling helper: ∫_0^R s log|(r+s)/(r-s)| ds = r^2 ∫_0^(R/r) u log|(1+u)/(1-u)| du
lemma lintegral_s_log_ratio_scaled {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s * Real.log (|(r + s) / (r - s)|)) ∂volume =
      ENNReal.ofReal (r ^ 2) *
        ∫⁻ u in Set.Ioo (0 : ℝ) (R / r), ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) ∂volume := by
  have himg : (fun u : ℝ => r * u) '' Set.Ioo (0 : ℝ) (R / r) = Set.Ioo (0 : ℝ) R := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨mul_pos hr hu0, (lt_div_iff₀' hr).mp hu1⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨s / r, ⟨div_pos hs0 hr, (div_lt_div_iff_of_pos_right hr).mpr hs1⟩, mul_div_cancel₀ s hr.ne'⟩
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (R / r), HasDerivWithinAt (fun t : ℝ => r * t) r (Set.Ioo (0 : ℝ) (R / r)) u :=
    fun u _ => by simpa using ((hasDerivAt_id u).const_mul r).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => r * t) (Set.Ioo (0 : ℝ) (R / r)) :=
    fun a _ b _ h => mul_left_cancel₀ hr.ne' h
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) (R / r),
      ENNReal.ofReal |r| * ENNReal.ofReal ((r * u) * Real.log (|(r + r * u) / (r - r * u)|)) =
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (u * Real.log (|(1 + u) / (1 - u)|)) := by
    intro u _
    rw [abs_of_pos hr, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have hfrac : (r + r * u) / (r - r * u) = (1 + u) / (1 - u) := by
      have h1 : r + r * u = r * (1 + u) := by ring
      have h2 : r - r * u = r * (1 - u) := by ring
      rw [h1, h2, mul_div_mul_left _ _ hr.ne']
    rw [hfrac]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_const_mul _ measurable_u_log_ratio]

lemma G_ball_le_linear {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s * Real.log (|(r + s) / (r - s)|)) ∂volume ≤
      ENNReal.ofReal (2 * r) * ∫⁻ s in Set.Ioo (0 : ℝ) R, (1 : ℝ≥0∞) ∂volume := by
  rw [lintegral_s_log_ratio_scaled hr hR, lintegral_u_log_ratio (div_pos hR hr),
      setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (sq_nonneg r),
      ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x : ℝ := R / r
  have hx : 0 < x := div_pos hR hr
  have hFx_le : (if x = 1 then (1 : ℝ) else x + ((x ^ 2 - 1) / 2) * Real.log (|(1 + x) / (1 - x)|)) ≤ 2 * x := by
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · rw [if_neg hx1.ne]
      have hge1 : 1 ≤ |(1 + x) / (1 - x)| := by
        rw [abs_of_pos (div_pos (by linarith) (by linarith))]
        exact (one_le_div (by linarith)).mpr (by linarith)
      have hlog_nn : 0 ≤ Real.log (|(1 + x) / (1 - x)|) := Real.log_nonneg hge1
      have hneg : (x ^ 2 - 1) / 2 ≤ 0 := by nlinarith
      nlinarith
    · rw [hx1]; simp
    · rw [if_neg hx1.ne']
      let t : ℝ := 1 / x
      have ht0 : 0 < t := div_pos one_pos hx
      have ht1 : t < 1 := (div_lt_one hx).mpr hx1
      have habs : |(1 + x) / (1 - x)| = (1 + t) / (1 - t) := by
        rw [abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith)]
        have h1mt : 1 - t ≠ 0 := by linarith
        have h1mx : 1 - x ≠ 0 := by linarith
        dsimp only [t] at h1mt ⊢; field_simp [hx.ne', h1mx, h1mt]; ring
      rw [habs]
      have hlog_le := log_ratio_le_inv_sq ht0.le ht1
      have hpos : 0 ≤ (x ^ 2 - 1) / 2 := by nlinarith
      have hprod : ((x ^ 2 - 1) / 2) * (2 * t / (1 - t ^ 2)) = x := by
        dsimp only [t]
        have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
        have h1t2 : 1 - (1 / x) ^ 2 ≠ 0 := by
          have : 1 - (1 / x) ^ 2 = (x ^ 2 - 1) / x ^ 2 := by field_simp [hx.ne']
          rw [this]; exact div_ne_zero hx2 (sq_pos_of_pos hx).ne'
        field_simp [hx.ne', h1t2]
      nlinarith
  calc r ^ 2 * (if x = 1 then (1 : ℝ) else x + ((x ^ 2 - 1) / 2) * Real.log (|(1 + x) / (1 - x)|))
      ≤ r ^ 2 * (2 * x) := mul_le_mul_of_nonneg_left hFx_le (sq_nonneg r)
    _ = 2 * r * R := by dsimp only [x]; field_simp [hr.ne']

lemma G_ball_le_cubic {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s * Real.log (|(r + s) / (r - s)|)) ∂volume ≤
      ENNReal.ofReal (33 / (10 * r)) * ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ 2) ∂volume := by
  have hs2_int : ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (s ^ 2) ∂volume = ENNReal.ofReal (R ^ 3 / 3) := by
    have hcont : ContinuousOn (fun s : ℝ => s ^ 2) (Set.Icc 0 R) := (continuous_pow 2).continuousOn
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (ae_of_all _ fun _ => sq_nonneg _),
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
        integral_pow]
    norm_num
  rw [lintegral_s_log_ratio_scaled hr hR, lintegral_u_log_ratio (div_pos hR hr), hs2_int,
      ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x : ℝ := R / r
  have hx : 0 < x := div_pos hR hr
  have hFx_le : (if x = 1 then (1 : ℝ) else x + ((x ^ 2 - 1) / 2) * Real.log (|(1 + x) / (1 - x)|)) ≤
      (11 / 10 : ℝ) * x ^ 3 := by
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · rw [if_neg hx1.ne, abs_of_pos (div_pos (by linarith) (by linarith))]
      have hlog_ge := log_ratio_ge_cubic hx.le hx1
      have hneg : (x ^ 2 - 1) / 2 ≤ 0 := by nlinarith
      have h1 : x + ((x ^ 2 - 1) / 2) * Real.log ((1 + x) / (1 - x)) ≤
          x + ((x ^ 2 - 1) / 2) * (2 * x + (2 / 3 : ℝ) * x ^ 3) := by nlinarith
      have h2 : x + ((x ^ 2 - 1) / 2) * (2 * x + (2 / 3 : ℝ) * x ^ 3) = (2 / 3 : ℝ) * x ^ 3 + (1 / 3 : ℝ) * x ^ 5 := by ring
      have hx5 : x ^ 5 ≤ x ^ 3 := by nlinarith [sq_nonneg x, pow_nonneg hx.le 3]
      linarith [pow_nonneg hx.le 3]
    · rw [hx1]; simp; norm_num
    · rw [if_neg hx1.ne']
      let t : ℝ := 1 / x
      have ht0 : 0 < t := div_pos one_pos hx
      have ht1 : t < 1 := (div_lt_one hx).mpr hx1
      have habs : |(1 + x) / (1 - x)| = (1 + t) / (1 - t) := by
        rw [abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith)]
        have h1mt : 1 - t ≠ 0 := by linarith
        have h1mx : 1 - x ≠ 0 := by linarith
        dsimp only [t] at h1mt ⊢; field_simp [hx.ne', h1mx, h1mt]; ring
      rw [habs]
      have hlog_le := log_ratio_le_cbrt ht0.le ht1
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
      let s : ℝ := (1 - t ^ 2) ^ ((1 : ℝ) / 3)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos h1mt2 _
      have hs3 : s ^ 3 = 1 - t ^ 2 := by
        dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1mt2.le]; norm_num
      have hFx_div : (x + ((x ^ 2 - 1) / 2) * Real.log ((1 + t) / (1 - t))) / x ^ 3 ≤
          (1 - s ^ 3) * (1 + s ^ 2) := by
        have hpos : 0 ≤ (x ^ 2 - 1) / 2 := by nlinarith
        have hstep1 : x + ((x ^ 2 - 1) / 2) * Real.log ((1 + t) / (1 - t)) ≤
            x + ((x ^ 2 - 1) / 2) * (2 * t / s) := by nlinarith
        have hstep2 : (x + ((x ^ 2 - 1) / 2) * (2 * t / s)) / x ^ 3 = (1 - s ^ 3) * (1 + s ^ 2) := by
          have ht2 : t ^ 2 = 1 - s ^ 3 := by linarith
          have hx_t : t * x = 1 := one_div_mul_cancel hx.ne'
          have h1 : (x + ((x ^ 2 - 1) / 2) * (2 * t / s)) / x ^ 3 =
              t ^ 2 + (1 - t ^ 2) * t ^ 2 / s := by
            dsimp only [t]; field_simp [hx.ne', hs_pos.ne']
          rw [h1, ht2]
          have h2 : 1 - (1 - s ^ 3) = s ^ 3 := by ring
          rw [h2]; field_simp [hs_pos.ne']
        have := div_le_div_of_nonneg_right hstep1 (pow_nonneg hx.le 3)
        linarith
      -- Exact SOS: 10 s^5 + 10 s^3 - 10 s^2 + 1 > 0 for s > 0!
      have hsos : (1 - s ^ 3) * (1 + s ^ 2) ≤ 11 / 10 := by
        have hid : 10 * s ^ 5 + 10 * s ^ 3 - 10 * s ^ 2 + 1 =
            (s - 1 / 2) ^ 2 * (10 * s ^ 3 + 10 * s ^ 2 + (35 / 2) * s + 17 / 5) +
            (8 / 5) * (s - 39 / 128) ^ 2 + 3 / 2048 := by ring
        have hpoly_pos : 0 < 10 * s ^ 3 + 10 * s ^ 2 + (35 / 2) * s + 17 / 5 := by positivity
        have hnonneg : 0 ≤ 10 * s ^ 5 + 10 * s ^ 3 - 10 * s ^ 2 + 1 := by
          rw [hid]; nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg (s - 39 / 128)]
        linarith
      exact (div_le_iff₀ (pow_pos hx 3)).mp (hFx_div.trans hsos)
  calc r ^ 2 * (if x = 1 then (1 : ℝ) else x + ((x ^ 2 - 1) / 2) * Real.log (|(1 + x) / (1 - x)|))
      ≤ r ^ 2 * ((11 / 10 : ℝ) * x ^ 3) := mul_le_mul_of_nonneg_left hFx_le (sq_nonneg r)
    _ = 33 / (10 * r) * (R ^ 3 / 3) := by dsimp only [x]; field_simp [hr.ne']; ring

-- Gamma(5) upper bound: ∫_0^∞ y^4 e^{-y} dy ≤ 24
lemma lintegral_y4_exp_neg_le :
    ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ 4 * Real.exp (-y)) ∂volume ≤ ENNReal.ofReal 24 := by
  have hunion : (⋃ n : ℕ, Set.Ioo (0 : ℝ) ((n : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h0, _⟩; exact h0
    · intro hy; obtain ⟨N, hN⟩ := exists_nat_gt y; exact ⟨N, hy, by linarith⟩
  have hmon : Monotone (fun n : ℕ => (Set.Ioo (0 : ℝ) ((n : ℝ) + 1)).indicator
      (fun y => ENNReal.ofReal (y ^ 4 * Real.exp (-y)))) := fun m n hmn y =>
    Set.indicator_le_indicator_of_subset
      (Set.Ioo_subset_Ioo_right (by exact_mod_cast (by omega : m + 1 ≤ n + 1))) (fun _ => zero_le') y
  have hsup : (fun y : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (y ^ 4 * Real.exp (-y))) y) =
      fun y => ⨆ n : ℕ, (Set.Ioo (0 : ℝ) ((n : ℝ) + 1)).indicator
        (fun y => ENNReal.ofReal (y ^ 4 * Real.exp (-y))) y := by
    funext y
    by_cases hy : y ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      rw [← hunion, Set.mem_iUnion] at hy
      obtain ⟨n0, hn0⟩ := hy
      exact le_antisymm (le_iSup_of_le n0 (by rw [Set.indicator_of_mem hn0]))
        (iSup_le fun n => Set.indicator_le_self _ _ y)
    · rw [Set.indicator_of_notMem hy]; symm
      exact le_antisymm (iSup_le fun n => by
        have hnot : y ∉ Set.Ioo (0 : ℝ) ((n : ℝ) + 1) := fun h => hy h.1
        rw [Set.indicator_of_notMem hnot]) zero_le'
  have hm_y4 : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 4 * Real.exp (-y))) :=
    ENNReal.measurable_ofReal.comp ((continuous_pow 4).mul (Real.continuous_exp.comp continuous_neg)).measurable
  rw [← lintegral_indicator measurableSet_Ioi, hsup,
      lintegral_iSup (fun n => hm_y4.indicator measurableSet_Ioo) hmon]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator measurableSet_Ioo]
  have hcont : ContinuousOn (fun y : ℝ => y ^ 4 * Real.exp (-y)) (Set.Icc 0 ((n : ℝ) + 1)) :=
    ((continuous_pow 4).mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (ae_of_all _ fun y => mul_nonneg (by positivity) (Real.exp_pos _).le),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) ((n : ℝ) + 1),
      HasDerivAt (fun t : ℝ => -(t ^ 4 + 4 * t ^ 3 + 12 * t ^ 2 + 24 * t + 24) * Real.exp (-t))
        (y ^ 4 * Real.exp (-y)) y := by
    intro y _
    have hp : HasDerivAt (fun t : ℝ => -(t ^ 4 + 4 * t ^ 3 + 12 * t ^ 2 + 24 * t + 24))
        (-(4 * y ^ 3 + 12 * y ^ 2 + 24 * y + 24)) y := by
      have h4 := hasDerivAt_pow 4 y
      have h3 := (hasDerivAt_pow 3 y).const_mul (4 : ℝ)
      have h2 := (hasDerivAt_pow 2 y).const_mul (12 : ℝ)
      have h1 := (hasDerivAt_id y).const_mul (24 : ℝ)
      have h0 := hasDerivAt_const y (24 : ℝ)
      have hd := ((((h4.add h3).add h2).add h1).add h0).neg
      have hval : -(((4 : ℕ) * y ^ (4 - 1) + 4 * ((3 : ℕ) * y ^ (3 - 1)) +
          12 * ((2 : ℕ) * y ^ (2 - 1)) + 24 * 1) + 0) = -(4 * y ^ 3 + 12 * y ^ 2 + 24 * y + 24) := by
        norm_num; ring
      rwa [hval] at hd
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-y)) y := by
      have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-y) * (-1)) y := (hasDerivAt_id y).neg.exp
      have hval : Real.exp (-y) * (-1) = -Real.exp (-y) := by ring
      rwa [hval] at hd
    have hm := hp.mul he
    have hval2 : -(4 * y ^ 3 + 12 * y ^ 2 + 24 * y + 24) * Real.exp (-y) +
        -(y ^ 4 + 4 * y ^ 3 + 12 * y ^ 2 + 24 * y + 24) * (-Real.exp (-y)) = y ^ 4 * Real.exp (-y) := by ring
    rwa [hval2] at hm
  have hcont_u : ContinuousOn (fun y : ℝ => y ^ 4 * Real.exp (-y)) (Set.uIcc 0 ((n : ℝ) + 1)) := by
    rwa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_u.intervalIntegrable]
  have hnn : 0 ≤ (((n : ℝ) + 1) ^ 4 + 4 * ((n : ℝ) + 1) ^ 3 + 12 * ((n : ℝ) + 1) ^ 2 + 24 * ((n : ℝ) + 1) + 24) *
      Real.exp (-((n : ℝ) + 1)) := by positivity
  simp only [pow_zero, zero_pow, mul_zero, add_zero, zero_add, neg_zero, Real.exp_zero, mul_one]
  linarith

private lemma sinh_ge_linear {y : ℝ} (hy : 0 ≤ y) :
    y ≤ Real.exp (y / 2) - Real.exp (-(y / 2)) := by
  let ψ : ℝ → ℝ := fun t => Real.exp (t / 2) - Real.exp (-(t / 2)) - t
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψd : ∀ t ∈ Set.Icc (0 : ℝ) y,
      HasDerivAt ψ ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 - 1) t := by
    intro t _
    have hdiv : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have ha : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := hdiv.exp
    have hb : HasDerivAt (fun s : ℝ => Real.exp (-(s / 2))) (Real.exp (-(t / 2)) * (-(1 / 2))) t := hdiv.neg.exp
    have hd := (ha.sub hb).sub (hasDerivAt_id t)
    have hval : Real.exp (t / 2) * (1 / 2) - Real.exp (-(t / 2)) * (-(1 / 2)) - 1 =
        (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 - 1 := by ring
    rwa [hval] at hd
  have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun t ht => (hψd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hψd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hψd t (interior_subset ht)).deriv]
        have hprod : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos : 0 < Real.exp (t / 2) := Real.exp_pos _
        have hge : 2 ≤ Real.exp (t / 2) + Real.exp (-(t / 2)) := by
          have h1 : 0 ≤ (Real.exp (t / 2) - 1) ^ 2 := sq_nonneg _
          have h2 : (Real.exp (t / 2) + Real.exp (-(t / 2)) - 2) * Real.exp (t / 2) =
              (Real.exp (t / 2) - 1) ^ 2 := by
            linear_combination hprod
          nlinarith
        linarith)
  have hge := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  rw [hψ0] at hge; dsimp only [ψ] at hge; linarith

-- Sharp L^4 kernel norm: ∫_0^∞ t^{-2} (log|(1+t)/(1-t)|)^4 dt ≤ 120
lemma K4_bound :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(2 : ℝ)) * (Real.log (|(1 + t) / (1 - t)|)) ^ 4) ∂volume ≤
      ENNReal.ofReal 120 := by
  let gK : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (-(2 : ℝ)) * (Real.log (|(1 + t) / (1 - t)|)) ^ 4)
  have hm_y4 : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 4 * Real.exp (-y))) :=
    ENNReal.measurable_ofReal.comp ((continuous_pow 4).mul (Real.continuous_exp.comp continuous_neg)).measurable
  have hsplit : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) ⊆ ({1} : Set ℝ) := by
        intro t ⟨ht, hnot⟩
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_singleton_iff] at hnot ⊢
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hnot (Or.inl ⟨ht, h⟩)
        · exact hnot (Or.inr h)
      exact measure_mono_null hsub (measure_singleton 1)
    · have hemp : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) \ Set.Ioi (0 : ℝ) = ∅ := by
        ext t; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        rintro (⟨h1, _⟩ | h1)
        · exact h1
        · exact lt_trans zero_lt_one h1
      rw [hemp, measure_empty]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_gt ht1.2 ht2
  change ∫⁻ t in Set.Ioi (0 : ℝ), gK t ∂volume ≤ _
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioi hdisj]
  -- Fold (1, ∞) onto (0, 1) via t = 1 / u
  have hfold : ∫⁻ t in Set.Ioi (1 : ℝ), gK t ∂volume =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log ((1 + u) / (1 - u))) ^ 4) ∂volume := by
    have himg : (fun u : ℝ => u⁻¹) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
      ext t; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact one_lt_inv_iff₀.mpr ⟨hu0, hu1⟩
      · intro ht; exact ⟨t⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(u ^ 2)⁻¹) (Set.Ioo (0 : ℝ) 1) u :=
      fun u hu => (hasDerivAt_inv hu.1.ne').hasDerivWithinAt
    have hinj : Set.InjOn (fun s : ℝ => s⁻¹) (Set.Ioo (0 : ℝ) 1) :=
      fun a _ b _ h => inv_injective h
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    dsimp only [gK]
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu.1)),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg u))]
    congr 1
    have habs : |(1 + u⁻¹) / (1 - u⁻¹)| = (1 + u) / (1 - u) := by
      have h1 : (1 + u⁻¹) / (1 - u⁻¹) = -((1 + u) / (1 - u)) := by
        field_simp [hu.1.ne', (by linarith [hu.2] : 1 - u ≠ 0), (by linarith [hu.2] : u - 1 ≠ 0)]; ring
      rw [h1, abs_neg, abs_of_pos (div_pos (by linarith [hu.1]) (by linarith [hu.2]))]
    have hpow : (u⁻¹) ^ (-(2 : ℝ)) = u ^ 2 := by
      rw [Real.rpow_neg (inv_nonneg.mpr hu.1.le), Real.inv_rpow hu.1.le, inv_inv,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [habs, hpow]; field_simp [hu.1.ne']
  have hfirst : ∫⁻ u in Set.Ioo (0 : ℝ) 1, gK u ∂volume =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(2 : ℝ)) * (Real.log ((1 + u) / (1 - u))) ^ 4) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    dsimp only [gK]; rw [abs_of_pos (div_pos (by linarith [hu.1]) (by linarith [hu.2]))]
  rw [hfirst, hfold]
  -- Change of variables u = (e^y - 1) / (e^y + 1), y ∈ (0, ∞)
  let φ : ℝ → ℝ := fun y => (Real.exp y - 1) / (Real.exp y + 1)
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have he : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
      exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩
      have hgt1 : 1 < (1 + u) / (1 - u) := (one_lt_div (by linarith)).mpr (by linarith)
      refine ⟨Real.log ((1 + u) / (1 - u)), Real.log_pos hgt1, ?_⟩
      dsimp only [φ]
      rw [Real.exp_log (by linarith)]
      field_simp [(by linarith : 1 - u ≠ 0)]; ring
  have hφ_deriv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (2 * Real.exp y / (Real.exp y + 1) ^ 2) (Set.Ioi (0 : ℝ)) y := by
    intro y _
    have hnum : HasDerivAt (fun t => Real.exp t - 1) (Real.exp y) y := by
      have := (Real.hasDerivAt_exp y).sub (hasDerivAt_const y (1 : ℝ))
      rwa [sub_zero] at this
    have hden : HasDerivAt (fun t => Real.exp t + 1) (Real.exp y) y := by
      have := (Real.hasDerivAt_exp y).add (hasDerivAt_const y (1 : ℝ))
      rwa [add_zero] at this
    have hpos : Real.exp y + 1 ≠ 0 := (by linarith [Real.exp_pos y])
    have hd := hnum.div hden hpos
    have hval : (Real.exp y * (Real.exp y + 1) - (Real.exp y - 1) * Real.exp y) / (Real.exp y + 1) ^ 2 =
        2 * Real.exp y / (Real.exp y + 1) ^ 2 := by ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro a _ b _ h
    dsimp only [φ] at h
    have ha_pos : 0 < Real.exp a + 1 := by linarith [Real.exp_pos a]
    have hb_pos : 0 < Real.exp b + 1 := by linarith [Real.exp_pos b]
    have heq : (Real.exp a - 1) * (Real.exp b + 1) = (Real.exp b - 1) * (Real.exp a + 1) :=
      (div_eq_div_iff ha_pos.ne' hb_pos.ne').mp h
    exact Real.exp_injective (by linarith)
  have hlogφ : ∀ y : ℝ, 0 < y → Real.log ((1 + φ y) / (1 - φ y)) = y := fun y _ => by
    dsimp only [φ]
    have hpos : Real.exp y + 1 ≠ 0 := by linarith [Real.exp_pos y]
    have hrat : (1 + (Real.exp y - 1) / (Real.exp y + 1)) / (1 - (Real.exp y - 1) / (Real.exp y + 1)) =
        Real.exp y := by field_simp [hpos]; ring
    rw [hrat, Real.log_exp]
  -- Bound the two integrals separately!
  have hI2 : ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log ((1 + u) / (1 - u))) ^ 4) ∂volume ≤
      ENNReal.ofReal 48 := by
    rw [← hφ_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj]
    calc ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal |2 * Real.exp y / (Real.exp y + 1) ^ 2| *
            ENNReal.ofReal ((Real.log ((1 + φ y) / (1 - φ y))) ^ 4) ∂volume
        ≤ ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal 2 * ENNReal.ofReal (y ^ 4 * Real.exp (-y)) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy => ?_)
          have hy0 : 0 < y := hy
          rw [hlogφ y hy0, abs_of_pos (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp_pos : 0 < Real.exp y := Real.exp_pos y
          have hden : Real.exp y ^ 2 ≤ (Real.exp y + 1) ^ 2 := by nlinarith
          have hfrac : 2 * Real.exp y / (Real.exp y + 1) ^ 2 ≤ 2 * Real.exp (-y) := by
            rw [Real.exp_neg, div_le_iff₀ (by positivity)]
            have h1 : 2 * (Real.exp y)⁻¹ * Real.exp y ^ 2 = 2 * Real.exp y := by field_simp [hexp_pos.ne']
            nlinarith [inv_pos.mpr hexp_pos]
          have hmul := mul_le_mul_of_nonneg_right hfrac (pow_nonneg hy0.le 4)
          linarith
      _ = ENNReal.ofReal 2 * ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ 4 * Real.exp (-y)) ∂volume :=
          lintegral_const_mul _ hm_y4
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal 24 := mul_le_mul_of_nonneg_left lintegral_y4_exp_neg_le zero_le'
      _ = ENNReal.ofReal 48 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hI1 : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (u ^ (-(2 : ℝ)) * (Real.log ((1 + u) / (1 - u))) ^ 4) ∂volume ≤
      ENNReal.ofReal (212 / 3) := by
    rw [← hφ_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj]
    have hsplit2 : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 2 ∪ Set.Ioi (2 : ℝ) := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 2 ∪ Set.Ioi (2 : ℝ)) ⊆ ({2} : Set ℝ) := by
          intro y ⟨hy, hnot⟩
          simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, Set.mem_singleton_iff] at hnot ⊢
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact hnot (Or.inl ⟨hy, h⟩)
          · exact hnot (Or.inr h)
        exact measure_mono_null hsub (measure_singleton 2)
      · have hemp : (Set.Ioo (0 : ℝ) 2 ∪ Set.Ioi (2 : ℝ)) \ Set.Ioi (0 : ℝ) = ∅ := by
          ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]
          rintro (⟨h1, _⟩ | h1)
          · exact h1
          · exact lt_trans (by norm_num : (0 : ℝ) < 2) h1
        rw [hemp, measure_empty]
    have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) 2) (Set.Ioi (2 : ℝ)) :=
      Set.disjoint_left.mpr fun y hy1 hy2 => not_lt_of_gt hy1.2 hy2
    rw [setLIntegral_congr hsplit2, lintegral_union measurableSet_Ioi hdisj2]
    have hrew : ∀ y : ℝ, 0 < y →
        ENNReal.ofReal |2 * Real.exp y / (Real.exp y + 1) ^ 2| *
          ENNReal.ofReal ((φ y) ^ (-(2 : ℝ)) * (Real.log ((1 + φ y) / (1 - φ y))) ^ 4) =
        ENNReal.ofReal (2 * Real.exp y / (Real.exp y - 1) ^ 2 * y ^ 4) := by
      intro y hy
      have he : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
      have hφpos : 0 < φ y := div_pos (by linarith) (by linarith)
      rw [hlogφ y hy, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : (φ y) ^ (-(2 : ℝ)) = ((Real.exp y + 1) / (Real.exp y - 1)) ^ 2 := by
        rw [Real.rpow_neg hφpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            ← inv_pow]
        dsimp only [φ]; rw [inv_div]
      rw [hpow]
      have h1 : Real.exp y + 1 ≠ 0 := by linarith
      have h2 : Real.exp y - 1 ≠ 0 := by linarith
      field_simp [h1, h2]
    have hpart1 : ∫⁻ y in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal |2 * Real.exp y / (Real.exp y + 1) ^ 2| *
          ENNReal.ofReal ((φ y) ^ (-(2 : ℝ)) * (Real.log ((1 + φ y) / (1 - φ y))) ^ 4) ∂volume ≤
        ENNReal.ofReal (16 / 3) := by
      have hle : ∫⁻ y in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal |2 * Real.exp y / (Real.exp y + 1) ^ 2| *
            ENNReal.ofReal ((φ y) ^ (-(2 : ℝ)) * (Real.log ((1 + φ y) / (1 - φ y))) ^ 4) ∂volume ≤
          ∫⁻ y in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (2 * y ^ 2) ∂volume := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun y hy => ?_)
        rw [hrew y hy.1]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsinh := sinh_ge_linear hy.1.le
        have hfac : (Real.exp y - 1) ^ 2 = Real.exp y * (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 := by
          have he1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by rw [← Real.exp_add]; ring_nf
          have he2 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
          have he3 : Real.exp y * Real.exp (-(y / 2)) ^ 2 = 1 := by
            rw [sq, ← he1]; linear_combination Real.exp (y / 2) * Real.exp (-(y / 2)) * he2 + he2
          symm
          calc Real.exp y * (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2
              = Real.exp y * (Real.exp (y / 2) * Real.exp (y / 2) - 2 * (Real.exp (y / 2) * Real.exp (-(y / 2))) +
                  Real.exp (-(y / 2)) ^ 2) := by ring
            _ = Real.exp y * Real.exp y - 2 * Real.exp y + Real.exp y * Real.exp (-(y / 2)) ^ 2 := by
                rw [he1, he2]; ring
            _ = (Real.exp y - 1) ^ 2 := by rw [he3]; ring
        have hsq_ge : Real.exp y * y ^ 2 ≤ (Real.exp y - 1) ^ 2 := by
          rw [hfac]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hsinh 2) (Real.exp_pos y).le
        have hden_pos : 0 < (Real.exp y - 1) ^ 2 := sq_pos_of_pos (by linarith [Real.one_lt_exp_iff.mpr hy.1])
        rw [mul_comm, ← mul_div_assoc, div_le_iff₀ hden_pos]
        have hgoal : y ^ 4 * (2 * Real.exp y) = (2 * y ^ 2) * (Real.exp y * y ^ 2) := by ring
        rw [hgoal]
        exact mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      have heval : ∫⁻ y in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (2 * y ^ 2) ∂volume = ENNReal.ofReal (16 / 3) := by
        have hcont : ContinuousOn (fun y : ℝ => 2 * y ^ 2) (Set.Icc 0 2) :=
          (continuous_const.mul (continuous_pow 2)).continuousOn
        rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
            (ae_of_all _ fun _ => by positivity),
            setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
            intervalIntegral.integral_const_mul, integral_pow]
        norm_num
      exact hle.trans heval.le
    have hpart2 : ∫⁻ y in Set.Ioi (2 : ℝ), ENNReal.ofReal |2 * Real.exp y / (Real.exp y + 1) ^ 2| *
          ENNReal.ofReal ((φ y) ^ (-(2 : ℝ)) * (Real.log ((1 + φ y) / (1 - φ y))) ^ 4) ∂volume ≤
        ENNReal.ofReal (196 / 3) := by
      have he2 : (7 : ℝ) ≤ Real.exp 2 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
        norm_num at hsum; linarith
      calc ∫⁻ y in Set.Ioi (2 : ℝ), ENNReal.ofReal |2 * Real.exp y / (Real.exp y + 1) ^ 2| *
              ENNReal.ofReal ((φ y) ^ (-(2 : ℝ)) * (Real.log ((1 + φ y) / (1 - φ y))) ^ 4) ∂volume
          ≤ ∫⁻ y in Set.Ioi (2 : ℝ), ENNReal.ofReal (49 / 18) * ENNReal.ofReal (y ^ 4 * Real.exp (-y)) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun y hy => ?_)
            have hy2 : 2 < y := hy
            rw [hrew y (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hey : (7 : ℝ) ≤ Real.exp y := he2.trans (Real.exp_le_exp.mpr hy2.le)
            have hsub : (6 / 7 : ℝ) * Real.exp y ≤ Real.exp y - 1 := by linarith
            have hsq : (36 / 49 : ℝ) * Real.exp y ^ 2 ≤ (Real.exp y - 1) ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hsub 2; linarith
            have hfrac : 2 * Real.exp y / (Real.exp y - 1) ^ 2 ≤ (49 / 18 : ℝ) * Real.exp (-y) := by
              rw [Real.exp_neg, div_le_iff₀ (sq_pos_of_pos (by linarith))]
              have h1 : (49 / 18 : ℝ) * (Real.exp y)⁻¹ * ((36 / 49 : ℝ) * Real.exp y ^ 2) = 2 * Real.exp y := by
                field_simp [(by linarith : Real.exp y ≠ 0)]; ring
              have h2 : (49 / 18 : ℝ) * (Real.exp y)⁻¹ * ((36 / 49 : ℝ) * Real.exp y ^ 2) ≤
                  (49 / 18 : ℝ) * (Real.exp y)⁻¹ * (Real.exp y - 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
              linarith
            have hmul := mul_le_mul_of_nonneg_right hfrac (pow_nonneg (by linarith : 0 ≤ y) 4)
            linarith
        _ ≤ ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (49 / 18) * ENNReal.ofReal (y ^ 4 * Real.exp (-y)) ∂volume :=
            lintegral_mono_set (fun y hy => lt_trans (by norm_num : (0 : ℝ) < 2) hy)
        _ = ENNReal.ofReal (49 / 18) * ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (y ^ 4 * Real.exp (-y)) ∂volume :=
            lintegral_const_mul _ hm_y4
        _ ≤ ENNReal.ofReal (49 / 18) * ENNReal.ofReal 24 := mul_le_mul_of_nonneg_left lintegral_y4_exp_neg_le zero_le'
        _ = ENNReal.ofReal (196 / 3) := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    calc _ ≤ ENNReal.ofReal (16 / 3) + ENNReal.ofReal (196 / 3) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (212 / 3) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  calc _ ≤ ENNReal.ofReal (212 / 3) + ENNReal.ofReal 48 := add_le_add hI1 hI2
    _ = ENNReal.ofReal (356 / 3) := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal 120 := ENNReal.ofReal_le_ofReal (by norm_num)

end LayerCakeAndKernel

end

end TfcRoute251
