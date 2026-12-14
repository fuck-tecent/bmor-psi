import Conjectures.Tfc.Route251.Part3Kzonal
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

noncomputable section

def KFun (z : X3) : ℝ :=
  if z = 0 then 0 else
    Real.Gamma (((3 : ℝ) - 1) / 2) /
      (Real.pi ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) * Real.Gamma ((1 : ℝ) / 2)) *
      ‖z‖ ^ ((1 : ℝ) - (3 : ℝ))

def potentialFun (u : X3 → ℝ) (x : X3) : ℝ :=
  ∫ y : X3, KFun (x - y) * |u y| ^ ((3 : ℝ) / 2)

def DFun (u : X3 → ℝ) : ℝ :=
  ∫ x : X3, potentialFun u x * |u x| ^ ((3 : ℝ) / 2)

def CFun (u : X3 → ℝ) : ℝ :=
  (∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (4 : ℝ)) / 4

def EFun (u : X3 → ℝ) : ℝ :=
  CFun u - DFun u / (2 * ((3 : ℝ) / 2))

def PFun (u : X3 → ℝ) : ℝ :=
  (3 : ℝ) * CFun u - ((3 : ℝ) + 1) * DFun u / (2 * ((3 : ℝ) / 2))

def admissibleFun (u : X3 → ℝ) : Prop :=
  MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal 4) volume ∧
    ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ PFun u = 0

def groundFun (u : X3 → ℝ) : Prop :=
  admissibleFun u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
    (∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ (((3 : ℝ) / 2) - 1)) ∧
    (∀ w, admissibleFun w → EFun u ≤ EFun w)

def decFun (a : X3) (f : X3 → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x - a‖

def vfFun (x : X3) : ℝ := (1 + ‖x‖ ^ 2 / 100)⁻¹

def tpFun (x : X3) : I :=
  ⟨max (-1) (min 1 (2 * vfFun x - 1)),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

def embedFun (u : X3 → ℝ) (W : Field) : Prop :=
  ∀ᵐ x ∂volume, potentialFun u x = vfFun x * W (tpFun x)

lemma vfFun_eq_vFun (x : X3) : vfFun x = vFun x := by
  unfold vfFun vFun; rw [one_div]

lemma tpFun_eq_clampI (x : X3) : tpFun x = clampI ((SFun x) 3) := by
  ext; simp [tpFun, clampI, SFun, vfFun_eq_vFun]

lemma KFun_eq (z : X3) : KFun z = 1 / (2 * Real.pi ^ 2 * ‖z‖ ^ 2) := by
  unfold KFun
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have h1 : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
    have h2 : (1 : ℝ) - 3 = -2 := by norm_num
    rw [h1, h2, Real.Gamma_one, Real.Gamma_one_half_eq, Real.rpow_one]
    have hpi32 : Real.pi ^ ((3 : ℝ) / 2) * Real.sqrt Real.pi = Real.pi ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      have : (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hzn : ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ := by
      rw [Real.rpow_neg hz_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hzn]
    have hden : Real.pi ^ ((3 : ℝ) / 2) * 2 * Real.sqrt Real.pi = 2 * Real.pi ^ 2 := by
      linarith [hpi32]
    rw [hden]
    field_simp [Real.pi_ne_zero, hz_pos.ne']

lemma KFun_nonneg (z : X3) : 0 ≤ KFun z := by
  rw [KFun_eq]; positivity

lemma KFun_measurable : Measurable KFun := by
  have heq : KFun = fun z => 1 / (2 * Real.pi ^ 2 * ‖z‖ ^ 2) := funext KFun_eq
  rw [heq]
  exact measurable_const.div (measurable_const.mul (continuous_norm.pow 2).measurable)

section ScalingAndTrial

lemma measurePreserving_scale_X3 {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving (fun x : X3 => lam⁻¹ • x)
      (volume : Measure X3) ((ENNReal.ofReal (lam ^ 3)) • (volume : Measure X3)) := by
  have hmeas : Measurable (fun x : X3 => lam⁻¹ • x) :=
    (continuous_id.const_smul lam⁻¹).measurable
  refine ⟨hmeas, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hmeas hA]
  have hpre : (fun x : X3 => lam⁻¹ • x) ⁻¹' A = lam • A := by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne']
  rw [hpre, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hlam 3), smul_apply, smul_eq_mul]

lemma integral_scale_X3 {f : X3 → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : X3, f (lam⁻¹ • x) = lam ^ 3 * ∫ x : X3, f x := by
  let e : X3 ≃ᵐ X3 :=
    { toFun := fun x => lam⁻¹ • x
      invFun := fun x => lam • x
      left_inv := fun x => by simp [smul_smul, hlam.ne']
      right_inv := fun x => by simp [smul_smul, hlam.ne']
      measurable_toFun := (continuous_id.const_smul lam⁻¹).measurable
      measurable_invFun := (continuous_id.const_smul lam).measurable }
  have hmp : MeasurePreserving e (volume : Measure X3) ((ENNReal.ofReal (lam ^ 3)) • (volume : Measure X3)) :=
    measurePreserving_scale_X3 hlam
  have h := hmp.integral_comp e.measurableEmbedding f
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  exact h

lemma memLp_scale_X3 {u : X3 → ℝ} {p : ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam)
    (hu : MemLp u p volume) :
    MemLp (fun x : X3 => u (lam⁻¹ • x)) p volume :=
  (hu.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (measurePreserving_scale_X3 hlam)

lemma scale_admissible {u : X3 → ℝ} (hu2 : MemLp u 2 volume) (hu4 : MemLp u (ENNReal.ofReal 4) volume)
    (hne : ¬ (u =ᵐ[volume] (fun _ => 0))) (hC_pos : 0 < CFun u) (hD_pos : 0 < DFun u) :
    let lam : ℝ := (9 / 4 : ℝ) * CFun u / DFun u
    let w : X3 → ℝ := fun x => u (lam⁻¹ • x)
    admissibleFun w ∧ EFun w = (729 / 256 : ℝ) * (CFun u) ^ 4 / (DFun u) ^ 3 := by
  intro lam w
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hw2 : MemLp w 2 volume := memLp_scale_X3 hlam hu2
  have hw4 : MemLp w (ENNReal.ofReal 4) volume := memLp_scale_X3 hlam hu4
  have hw_ne : ¬ (w =ᵐ[volume] (fun _ => 0)) := by
    intro hw0
    apply hne
    have hsm := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure X3)) hlam.ne').ae hw0
    filter_upwards [hsm] with x hx
    dsimp only [w] at hx
    rwa [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hx
  have hCw : CFun w = lam ^ 3 * CFun u := by
    unfold CFun
    have hA : ∫ x : X3, |w x| ^ (2 : ℕ) = lam ^ 3 * ∫ x : X3, |u x| ^ (2 : ℕ) :=
      integral_scale_X3 (f := fun x => |u x| ^ (2 : ℕ)) hlam
    have hB : ∫ x : X3, |w x| ^ (4 : ℝ) = lam ^ 3 * ∫ x : X3, |u x| ^ (4 : ℝ) :=
      integral_scale_X3 (f := fun x => |u x| ^ (4 : ℝ)) hlam
    rw [hA, hB]; ring
  have hVw : ∀ x : X3, potentialFun w x = lam * potentialFun u (lam⁻¹ • x) := by
    intro x
    unfold potentialFun
    have h1 : (fun y : X3 => KFun (x - y) * |w y| ^ ((3 : ℝ) / 2)) =
        fun y => lam⁻¹ ^ 2 * (KFun (lam⁻¹ • x - lam⁻¹ • y) * |u (lam⁻¹ • y)| ^ ((3 : ℝ) / 2)) := by
      funext y
      rw [KFun_eq, KFun_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam]
      by_cases hxy : ‖x - y‖ = 0
      · simp [hxy]
      · dsimp only [w]; field_simp [hlam.ne', hxy]
    rw [h1, integral_const_mul,
        integral_scale_X3 (f := fun y => KFun (lam⁻¹ • x - y) * |u y| ^ ((3 : ℝ) / 2)) hlam,
        ← mul_assoc]
    have hcoef : lam⁻¹ ^ 2 * lam ^ 3 = lam := by field_simp [hlam.ne']
    rw [hcoef]
  have hDw : DFun w = lam ^ 4 * DFun u := by
    unfold DFun
    simp_rw [hVw]
    have h1 : (fun x : X3 => lam * potentialFun u (lam⁻¹ • x) * |w x| ^ ((3 : ℝ) / 2)) =
        fun x => lam * (potentialFun u (lam⁻¹ • x) * |u (lam⁻¹ • x)| ^ ((3 : ℝ) / 2)) := by
      funext x; dsimp only [w]; ring
    rw [h1, integral_const_mul,
        integral_scale_X3 (f := fun x => potentialFun u x * |u x| ^ ((3 : ℝ) / 2)) hlam]
    ring
  have hPw : PFun w = 0 := by
    unfold PFun
    rw [hCw, hDw]
    dsimp only [lam]
    field_simp [hD_pos.ne']
    ring
  refine ⟨⟨hw2, hw4, hw_ne, hPw⟩, ?_⟩
  unfold EFun
  rw [hCw, hDw]
  dsimp only [lam]
  field_simp [hD_pos.ne']
  ring

-- Moment helper on (I, μI) for conformal trial integrals
private lemma integral_vFun_pow (m : ℕ) (hm : 3 ≤ m) :
    ∫ x : X3, vFun x ^ m = 250 * Real.pi ^ 2 * ∫ t : I, (vI t) ^ (m - 3) ∂μI := by
  have hdens_meas : Measurable (fun y : X3 => ENNReal.ofReal (vFun y ^ 3 / 125)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vFun.pow 3).div_const 125).measurable
  have hdens_lt : ∀ᵐ y ∂(volume : Measure X3), ENNReal.ofReal (vFun y ^ 3 / 125) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let fS : Y4 → ℝ := fun s => ((1 + s 3) / 2) ^ (m - 3)
  have hfS_meas : Measurable fS :=
    (((measurable_const.add (EuclideanSpace.proj (3 : Fin 4)).continuous.measurable).div_const 2).pow_const (m - 3))
  have h1 : ∫ x : X3, vFun x ^ m = 125 * ∫ s : Y4, fS s ∂μS3 := by
    rw [← map_SFun_eq_μS3,
        integral_map continuous_SFun.measurable.aemeasurable hfS_meas.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt,
        ← integral_const_mul]
    congr 1; ext x
    have hv_nn : 0 ≤ vFun x ^ 3 / 125 := by have := vFun_pos x; positivity
    rw [ENNReal.toReal_ofReal hv_nn, smul_eq_mul]
    have hS3 : (SFun x) 3 = 2 * vFun x - 1 := rfl
    have hfSx : fS (SFun x) = vFun x ^ (m - 3) := by
      dsimp only [fS]; rw [hS3]
      congr 1; ring
    rw [hfSx]
    have hpow : vFun x ^ m = vFun x ^ 3 * vFun x ^ (m - 3) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    rw [hpow]; ring
  rw [h1]
  -- Evaluate ∫ s, fS s ∂μS3 = 2 π^2 ∫ t : I, (vI t)^(m - 3) ∂μI via lintegral_μS3_marginal
  have h2 : ∫ s : Y4, fS s ∂μS3 = 2 * Real.pi ^ 2 * ∫ t : I, (vI t) ^ (m - 3) ∂μI := by
    have hnn_S : ∀ᵐ s ∂μS3, 0 ≤ fS s := by
      filter_upwards [μS3_ae_sphere] with s hs
      have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs
      have hns2 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 = 1 := by rw [← norm_sq_Y4, hns, one_pow]
      have hge : 0 ≤ (1 + s 3) / 2 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2), sq_nonneg (s 3 + 1)]
      exact pow_nonneg hge _
    have hint_S : Integrable fS μS3 := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) hfS_meas.aestronglyMeasurable ?_
      filter_upwards [μS3_ae_sphere] with s hs
      have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs
      have hns2 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 = 1 := by rw [← norm_sq_Y4, hns, one_pow]
      have hge : 0 ≤ (1 + s 3) / 2 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2), sq_nonneg (s 3 + 1)]
      have hle : (1 + s 3) / 2 ≤ 1 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2), sq_nonneg (s 3 - 1)]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hge _)]
      exact pow_le_one₀ hge hle
    have hof : ENNReal.ofReal (∫ s : Y4, fS s ∂μS3) =
        ENNReal.ofReal (2 * Real.pi ^ 2 * ∫ t : I, (vI t) ^ (m - 3) ∂μI) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_S hnn_S]
      let Hm : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (((1 + p.1) / 2) ^ (m - 3))
      have hHm : Measurable Hm :=
        ENNReal.measurable_ofReal.comp
          (((continuous_const.add continuous_fst).div_const 2).pow (m - 3)).measurable
      change ∫⁻ s : Y4, Hm (s 3, s 0) ∂μS3 = _
      rw [lintegral_μS3_marginal hHm]
      have hcongr : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, Hm (Real.cos φ, Real.sin φ * u) ∂volume =
            ENNReal.ofReal (2 * ((1 + Real.cos φ) / 2) ^ (m - 3) * Real.sin φ ^ 2) := by
        intro φ _
        dsimp only [Hm]
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        have h2e : ENNReal.ofReal (1 - (-1 : ℝ)) = ENNReal.ofReal 2 := by norm_num
        have hnn_c : 0 ≤ ((1 + Real.cos φ) / 2) ^ (m - 3) :=
          pow_nonneg (by linarith [Real.neg_one_le_cos φ]) _
        rw [h2e, ← ENNReal.ofReal_mul hnn_c, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
      have hcont : Continuous (fun φ : ℝ => 2 * ((1 + Real.cos φ) / 2) ^ (m - 3) * Real.sin φ ^ 2) :=
        (continuous_const.mul (((continuous_const.add Real.continuous_cos).div_const 2).pow (m - 3))).mul
          (Real.continuous_sin.pow 2)
      rw [← ofReal_integral_eq_lintegral_ofReal
          (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (ae_of_all _ fun φ => mul_nonneg (mul_nonneg (by norm_num)
            (pow_nonneg (by linarith [Real.neg_one_le_cos φ]) _)) (sq_nonneg _)),
          setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have htrig := integral_μI_eq_trig
        (g := fun x : ℝ => ((1 + x) / 2) ^ (m - 3))
        (((continuous_const.add continuous_id).div_const 2).pow (m - 3)).continuousOn
      have hμ_eq : ∫ t : I, ((1 + t.val) / 2) ^ (m - 3) ∂μI = ∫ t : I, (vI t) ^ (m - 3) ∂μI := rfl
      rw [← hμ_eq, htrig]
      have hmul : (fun φ : ℝ => 2 * ((1 + Real.cos φ) / 2) ^ (m - 3) * Real.sin φ ^ 2) =
          fun φ => 2 * (((1 + Real.cos φ) / 2) ^ (m - 3) * Real.sin φ ^ 2) := by funext φ; ring
      rw [hmul, intervalIntegral.integral_const_mul]
      field_simp [Real.pi_ne_zero]
    have hnn_rhs : 0 ≤ 2 * Real.pi ^ 2 * ∫ t : I, (vI t) ^ (m - 3) ∂μI :=
      mul_nonneg (by positivity) (integral_nonneg fun t => pow_nonneg (vI_nonneg t) _)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_S) hnn_rhs).mp hof
  rw [h2]; ring

-- Exact moments of vI on (I, μI) via Chebyshev U_0, U_1, U_2, U_3, U_4, U_5
private lemma integral_vI_one : ∫ t : I, vI t ∂μI = 1 / 2 := by
  have h : (fun t : I => vI t) = fun t => (1 / 2 : ℝ) * (UFun 0 t * UFun 0 t) + (1 / 4 : ℝ) * (UFun 1 t * UFun 0 t) := by
    funext t; simp [vI, UFun, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one]; ring
  have hi : ∀ k : ℕ, Integrable (fun t : I => UFun k t * UFun 0 t) μI := fun k =>
    ((UCont k).continuous.mul (UCont 0).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h, integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_U_mul_U, integral_U_mul_U]
  norm_num

private lemma integral_vI_five : ∫ t : I, (vI t) ^ 5 ∂μI = 33 / 256 := by
  change ∫ t : I, ((1 + t.val) / 2) ^ 5 ∂μI = _
  have hU0 : ∀ t : I, UFun 0 t = 1 := fun t => by simp [UFun, Polynomial.Chebyshev.U_zero]
  have hU1 : ∀ t : I, UFun 1 t = 2 * t.val := fun t => by simp [UFun, Polynomial.Chebyshev.U_one]
  have hU2 : ∀ t : I, UFun 2 t = 4 * t.val ^ 2 - 1 := fun t => by
    have := Polynomial.Chebyshev.U_add_two ℝ (0 : ℤ)
    simp only [zero_add, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one] at this
    have he := congrArg (Polynomial.eval t.val) this
    simp only [UFun, Nat.cast_ofNat, he, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]; ring
  have hU3 : ∀ t : I, UFun 3 t = 8 * t.val ^ 3 - 4 * t.val := fun t => by
    have := Polynomial.Chebyshev.U_add_two ℝ (1 : ℤ)
    have h3 : (1 : ℤ) + 2 = (3 : ℕ) := rfl
    have h2 : (1 : ℤ) + 1 = (2 : ℕ) := rfl
    rw [h3, h2] at this
    have he := congrArg (Polynomial.eval t.val) this
    simp only [UFun, he, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have h2t := hU2 t; have h1t := hU1 t; unfold UFun at h2t h1t
    simp only [Nat.cast_one] at h1t
    rw [h2t, h1t]; ring
  have hU4 : ∀ t : I, UFun 4 t = 16 * t.val ^ 4 - 12 * t.val ^ 2 + 1 := fun t => by
    have := Polynomial.Chebyshev.U_add_two ℝ (2 : ℤ)
    have h4 : (2 : ℤ) + 2 = (4 : ℕ) := rfl
    have h3 : (2 : ℤ) + 1 = (3 : ℕ) := rfl
    rw [h4, h3] at this
    have he := congrArg (Polynomial.eval t.val) this
    simp only [UFun, he, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have h3t := hU3 t; have h2t := hU2 t; unfold UFun at h3t h2t
    simp only [Nat.cast_ofNat] at h2t
    rw [h3t, h2t]; ring
  have hU5 : ∀ t : I, UFun 5 t = 32 * t.val ^ 5 - 32 * t.val ^ 3 + 6 * t.val := fun t => by
    have := Polynomial.Chebyshev.U_add_two ℝ (3 : ℤ)
    have h5 : (3 : ℤ) + 2 = (5 : ℕ) := rfl
    have h4 : (3 : ℤ) + 1 = (4 : ℕ) := rfl
    rw [h5, h4] at this
    have he := congrArg (Polynomial.eval t.val) this
    simp only [UFun, he, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have h4t := hU4 t; have h3t := hU3 t; unfold UFun at h4t h3t
    simp only [Nat.cast_ofNat] at h3t
    rw [h4t, h3t]; ring
  have hexp : (fun t : I => ((1 + t.val) / 2) ^ 5) = fun t =>
      (33 / 256 : ℝ) * (UFun 0 t * UFun 0 t) +
      (165 / 1024 : ℝ) * (UFun 1 t * UFun 0 t) +
      (55 / 512 : ℝ) * (UFun 2 t * UFun 0 t) +
      (11 / 256 : ℝ) * (UFun 3 t * UFun 0 t) +
      (5 / 512 : ℝ) * (UFun 4 t * UFun 0 t) +
      (1 / 1024 : ℝ) * (UFun 5 t * UFun 0 t) := by
    funext t
    rw [hU0 t, hU1 t, hU2 t, hU3 t, hU4 t, hU5 t]; ring
  rw [hexp]
  have hi : ∀ k : ℕ, Integrable (fun t : I => UFun k t * UFun 0 t) μI := fun k =>
    ((UCont k).continuous.mul (UCont 0).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : Integrable (fun t : I => (33 / 256 : ℝ) * (UFun 0 t * UFun 0 t)) μI := (hi 0).const_mul _
  have h1 : Integrable (fun t : I => (165 / 1024 : ℝ) * (UFun 1 t * UFun 0 t)) μI := (hi 1).const_mul _
  have h2 : Integrable (fun t : I => (55 / 512 : ℝ) * (UFun 2 t * UFun 0 t)) μI := (hi 2).const_mul _
  have h3 : Integrable (fun t : I => (11 / 256 : ℝ) * (UFun 3 t * UFun 0 t)) μI := (hi 3).const_mul _
  have h4 : Integrable (fun t : I => (5 / 512 : ℝ) * (UFun 4 t * UFun 0 t)) μI := (hi 4).const_mul _
  have h5 : Integrable (fun t : I => (1 / 1024 : ℝ) * (UFun 5 t * UFun 0 t)) μI := (hi 5).const_mul _
  have h01 : Integrable (fun t : I => (33 / 256 : ℝ) * (UFun 0 t * UFun 0 t) + (165 / 1024 : ℝ) * (UFun 1 t * UFun 0 t)) μI := h0.add h1
  have h02 : Integrable (fun t : I => (33 / 256 : ℝ) * (UFun 0 t * UFun 0 t) + (165 / 1024 : ℝ) * (UFun 1 t * UFun 0 t) + (55 / 512 : ℝ) * (UFun 2 t * UFun 0 t)) μI := h01.add h2
  have h03 : Integrable (fun t : I => (33 / 256 : ℝ) * (UFun 0 t * UFun 0 t) + (165 / 1024 : ℝ) * (UFun 1 t * UFun 0 t) + (55 / 512 : ℝ) * (UFun 2 t * UFun 0 t) + (11 / 256 : ℝ) * (UFun 3 t * UFun 0 t)) μI := h02.add h3
  have h04 : Integrable (fun t : I => (33 / 256 : ℝ) * (UFun 0 t * UFun 0 t) + (165 / 1024 : ℝ) * (UFun 1 t * UFun 0 t) + (55 / 512 : ℝ) * (UFun 2 t * UFun 0 t) + (11 / 256 : ℝ) * (UFun 3 t * UFun 0 t) + (5 / 512 : ℝ) * (UFun 4 t * UFun 0 t)) μI := h03.add h4
  rw [integral_add h04 h5, integral_add h03 h4, integral_add h02 h3, integral_add h01 h2, integral_add h0 h1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_U_mul_U, integral_U_mul_U, integral_U_mul_U,
      integral_U_mul_U, integral_U_mul_U, integral_U_mul_U]
  norm_num

-- Householder reflection on Y4 fixing coordinate 3 and mapping a = (s0 0, s0 1, s0 2) to b = (√(1 - (s0 3)^2), 0, 0)
def householder4LM (v0 v1 v2 : ℝ) : Y4 →ₗ[ℝ] Y4 :=
  let nv2 : ℝ := v0 ^ 2 + v1 ^ 2 + v2 ^ 2
  { toFun := fun y =>
      if nv2 = 0 then y
      else
        let d : ℝ := 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / nv2
        WithLp.toLp 2 ![y 0 - d * v0, y 1 - d * v1, y 2 - d * v2, y 3]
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

def householder4 (v0 v1 v2 : ℝ) : Y4 ≃ₗᵢ[ℝ] Y4 where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (householder4LM v0 v1 v2) (householder4LM v0 v1 v2)
      (by
        ext y i
        change (householder4LM v0 v1 v2 (householder4LM v0 v1 v2 y)) i = y i
        unfold householder4LM
        by_cases h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0
        · simp [h]
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
          fin_cases i <;> simp <;> field_simp [h] <;> ring)
      (by
        ext y i
        change (householder4LM v0 v1 v2 (householder4LM v0 v1 v2 y)) i = y i
        unfold householder4LM
        by_cases h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0
        · simp [h]
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
          fin_cases i <;> simp <;> field_simp [h] <;> ring)
  norm_map' y := by
    change ‖householder4LM v0 v1 v2 y‖ = ‖y‖
    unfold householder4LM
    by_cases h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0
    · simp [h]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
      have hsq : ‖(WithLp.toLp 2 ![y 0 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v0,
          y 1 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v1,
          y 2 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v2, y 3] : Y4)‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_sq_Y4, norm_sq_Y4]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [h]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![y 0 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v0,
          y 1 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v1,
          y 2 - 2 * (y 0 * v0 + y 1 * v1 + y 2 * v2) / (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * v2, y 3] : Y4), norm_nonneg y]

lemma householder4_apply_3 (v0 v1 v2 : ℝ) (y : Y4) : (householder4 v0 v1 v2 y) 3 = y 3 := by
  change (householder4LM v0 v1 v2 y) 3 = y 3
  unfold householder4LM
  by_cases h : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 0 <;> simp [h]

lemma householder4_measurePreserving_μS3 (v0 v1 v2 : ℝ) :
    MeasurePreserving (householder4 v0 v1 v2) μS3 μS3 := by
  let H := householder4 v0 v1 v2
  have hmeas : Measurable H := H.continuous.measurable
  refine ⟨hmeas, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hmeas hA, μS3_apply_eq _ (hmeas hA), μS3_apply_eq _ hA]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • ((H ⁻¹' A) ∩ Metric.sphere (0 : Y4) 1) =
      H ⁻¹' (Set.Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere (0 : Y4) 1)) := by
    ext y
    constructor
    · rintro ⟨r, hr, z, ⟨hzA, hzS⟩, rfl⟩
      refine ⟨r, hr, H z, ⟨hzA, ?_⟩, (map_smul H r z).symm⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hzS
    · rintro ⟨r, hr, w, ⟨hwA, hwS⟩, hHy⟩
      refine ⟨r, hr, H.symm w, ⟨?_, ?_⟩, ?_⟩
      · simpa [Set.mem_preimage] using hwA
      · simpa [Metric.mem_sphere, dist_zero_right] using hwS
      · apply H.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
        exact hHy
  rw [hpre]
  have hmp : MeasurePreserving H.toHomeomorph.toMeasurableEquiv (volume : Measure Y4) (volume : Measure Y4) :=
    H.measurePreserving
  exact hmp.measure_preimage_equiv _

lemma sphere_zonal_eq_Kzonal (g : Field) {s0 : Y4} (hs0 : s0 ∈ Metric.sphere (0 : Y4) 1) :
    ∫ s : Y4, g (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖s0 - s‖ ^ 2) ∂μS3 =
      Kzonal g (clampI (s0 3)) := by
  have hns0 : ‖s0‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs0
  have hns0_sq : s0 0 ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 + s0 3 ^ 2 = 1 := by
    rw [← norm_sq_Y4, hns0, one_pow]
  have hs3_mem : s0 3 ∈ I := by
    constructor <;> nlinarith [sq_nonneg (s0 0), sq_nonneg (s0 1), sq_nonneg (s0 2),
      sq_nonneg (s0 3 + 1), sq_nonneg (s0 3 - 1)]
  let t : I := clampI (s0 3)
  have ht_val : t.val = s0 3 := clampI_of_mem hs3_mem
  let r0 : ℝ := Real.sqrt (1 - t.val ^ 2)
  have hr0_sq : r0 ^ 2 = s0 0 ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 := by
    dsimp only [r0]
    rw [Real.sq_sqrt (by rw [ht_val]; nlinarith [sq_nonneg (s0 0), sq_nonneg (s0 1), sq_nonneg (s0 2)]), ht_val]
    linarith
  let H := householder4 (s0 0 - r0) (s0 1) (s0 2)
  have hHs0 : H s0 = pOfI t := by
    change householder4LM (s0 0 - r0) (s0 1) (s0 2) s0 = pOfI t
    unfold householder4LM
    by_cases h : (s0 0 - r0) ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 = 0
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
      have h0 : s0 0 = r0 := by nlinarith [sq_nonneg (s0 0 - r0), sq_nonneg (s0 1), sq_nonneg (s0 2)]
      have h1 : s0 1 = 0 := by nlinarith [sq_nonneg (s0 0 - r0), sq_nonneg (s0 1), sq_nonneg (s0 2)]
      have h2 : s0 2 = 0 := by nlinarith [sq_nonneg (s0 0 - r0), sq_nonneg (s0 1), sq_nonneg (s0 2)]
      ext i; fin_cases i
      · simpa [pOfI, r0] using h0
      · simpa [pOfI] using h1
      · simpa [pOfI] using h2
      · simpa [pOfI] using ht_val.symm
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceIte]
      have hdot : 2 * (s0 0 * (s0 0 - r0) + s0 1 * s0 1 + s0 2 * s0 2) =
          (s0 0 - r0) ^ 2 + s0 1 ^ 2 + s0 2 ^ 2 := by linarith [hr0_sq]
      have hd1 : 2 * (s0 0 * (s0 0 - r0) + s0 1 * s0 1 + s0 2 * s0 2) /
          ((s0 0 - r0) ^ 2 + s0 1 ^ 2 + s0 2 ^ 2) = 1 := by
        rw [hdot, div_self h]
      ext i; fin_cases i
      · simp [pOfI, r0, hd1]
      · simp [pOfI, hd1]
      · simp [pOfI, hd1]
      · simp [pOfI, ht_val]
  rw [Kzonal_eq_sphere g t]
  have hmp := householder4_measurePreserving_μS3 (s0 0 - r0) (s0 1) (s0 2)
  rw [← hmp.integral_comp H.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  congr 1; ext s
  have h3 : (H s) 3 = s 3 := householder4_apply_3 _ _ _ s
  have hHH : H (H s) = s := by
    have := LinearIsometryEquiv.symm_apply_apply H s
    exact this
  have hdist : ‖s0 - H s‖ = ‖pOfI t - s‖ := by
    have := H.norm_map (s0 - H s)
    rw [map_sub, hHs0, hHH] at this
    exact this.symm
  rw [h3, hdist]

lemma ground_energy_lt_16 {u : X3 → ℝ} (hu : groundFun u) : EFun u < 16 := by
  let a : ℝ := 21 / 20
  let u0 : X3 → ℝ := fun x => a * vFun x ^ 2
  have ha_pos : 0 < a := by norm_num
  have hu0_nn : ∀ x : X3, 0 ≤ u0 x := fun x => by have := vFun_pos x; positivity
  have hI4 : ∫ x : X3, vFun x ^ 4 = 125 * Real.pi ^ 2 := by
    rw [integral_vFun_pow 4 (by omega)]; simp only [show 4 - 3 = 1 by rfl, pow_one, integral_vI_one]; ring
  have hI8 : ∫ x : X3, vFun x ^ 8 = 4125 / 128 * Real.pi ^ 2 := by
    rw [integral_vFun_pow 8 (by omega)]; simp only [show 8 - 3 = 5 by rfl, integral_vI_five]; ring
  have hv4_int : Integrable (fun x : X3 => vFun x ^ 4) volume := by
    have hnn : ∀ x : X3, 0 ≤ vFun x ^ 4 := fun x => by have := vFun_pos x; positivity
    have hm : Measurable (fun x : X3 => vFun x ^ 4) := (continuous_vFun.pow 4).measurable
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h1 : ∫⁻ x : X3, ‖vFun x ^ 4‖ₑ ∂volume ≤ ∫⁻ x : X3, ENNReal.ofReal (125 * (vFun x ^ 3 / 125)) ∂volume := by
      refine lintegral_mono fun x => ?_
      rw [Real.enorm_eq_ofReal (hnn x)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hv1 := vFun_le_one x; have hv0 := vFun_pos x
      have hpow : vFun x ^ 4 = vFun x ^ 3 * vFun x := by ring
      have : vFun x ^ 4 ≤ vFun x ^ 3 := by rw [hpow]; nlinarith [pow_nonneg hv0.le 3]
      linarith
    have h2 : ∫⁻ x : X3, ENNReal.ofReal (125 * (vFun x ^ 3 / 125)) ∂volume =
        ENNReal.ofReal 125 * μS3 Set.univ := by
      have hfn : (fun x : X3 => ENNReal.ofReal (125 * (vFun x ^ 3 / 125))) =
          fun x => ENNReal.ofReal 125 * ENNReal.ofReal (vFun x ^ 3 / 125) := by
        funext x; rw [ENNReal.ofReal_mul (by norm_num)]
      have hmd : Measurable (fun x : X3 => ENNReal.ofReal (vFun x ^ 3 / 125)) :=
        ENNReal.measurable_ofReal.comp ((continuous_vFun.pow 3).div_const 125).measurable
      rw [hfn, lintegral_const_mul _ hmd]
      congr 1
      rw [← map_SFun_eq_μS3, Measure.map_apply continuous_SFun.measurable MeasurableSet.univ,
          Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt h1 (by rw [h2, μS3_univ, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_lt_top)
  have hu0_2 : MemLp u0 2 volume := by
    have hm : AEStronglyMeasurable u0 volume := (continuous_const.mul (continuous_vFun.pow 2)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    have hfn : (fun x : X3 => u0 x ^ 2) = fun x => a ^ 2 * vFun x ^ 4 := by funext x; dsimp only [u0]; ring
    rw [hfn]; exact hv4_int.const_mul _
  have hu0_4 : MemLp u0 (ENNReal.ofReal 4) volume := by
    have h4eq : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h4eq]
    have hmeas_u0 : AEStronglyMeasurable u0 volume :=
      (continuous_const.mul (continuous_vFun.pow 2)).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_u0]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have hle : ∫⁻ x : X3, ‖u0 x‖ₑ ^ (4 : ℝ) ∂volume ≤
        ENNReal.ofReal (a ^ 4) * ∫⁻ x : X3, ENNReal.ofReal (vFun x ^ 4) ∂volume := by
      have hm4 : Measurable (fun x : X3 => ENNReal.ofReal (vFun x ^ 4)) :=
        ENNReal.measurable_ofReal.comp (continuous_vFun.pow 4).measurable
      rw [← lintegral_const_mul _ hm4]
      refine lintegral_mono fun x => ?_
      rw [Real.eNorm_eq_ofReal (hu0_nn x), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hu0_nn x), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hv1 := vFun_le_one x; have hv0 := vFun_pos x
      have hv4_le : vFun x ^ 4 ≤ 1 := pow_le_one₀ hv0.le hv1
      have hpow : u0 x ^ 4 = a ^ 4 * vFun x ^ 4 * vFun x ^ 4 := by dsimp only [u0]; ring
      rw [hpow]
      have hmul : a ^ 4 * vFun x ^ 4 * vFun x ^ 4 ≤ a ^ 4 * vFun x ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left hv4_le (mul_nonneg (pow_nonneg ha_pos.le 4) (pow_nonneg hv0.le 4))
      linarith
    have hfin : ∫⁻ x : X3, ENNReal.ofReal (vFun x ^ 4) ∂volume < ⊤ := by
      have := hv4_int.2
      unfold HasFiniteIntegral at this
      have heq : (fun x : X3 => ‖vFun x ^ 4‖ₑ) = fun x => ENNReal.ofReal (vFun x ^ 4) := by
        funext x; exact Real.eNorm_eq_ofReal (pow_nonneg (vFun_pos x).le 4)
      rwa [heq] at this
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne
  have hu0_ne : ¬ (u0 =ᵐ[volume] (fun _ => 0)) := by
    intro h0
    have hzero : ∫ x : X3, vFun x ^ 4 = 0 := by
      have hae : (fun x : X3 => vFun x ^ 4) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
        filter_upwards [h0] with x hx
        have hv0 : vFun x ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left ha_pos.ne'
        nlinarith [sq_nonneg (vFun x ^ 2)]
      rw [integral_congr_ae hae, integral_zero]
    rw [hI4] at hzero
    nlinarith [Real.pi_pos]
  have hC0 : CFun u0 = (a ^ 2 * 125 / 2 + a ^ 4 * 4125 / 512) * Real.pi ^ 2 := by
    unfold CFun
    have hA : ∫ x : X3, |u0 x| ^ (2 : ℕ) = a ^ 2 * (125 * Real.pi ^ 2) := by
      have hfn : (fun x : X3 => |u0 x| ^ (2 : ℕ)) = fun x => a ^ 2 * vFun x ^ 4 := by
        funext x; rw [abs_of_nonneg (hu0_nn x)]; dsimp only [u0]; ring
      rw [hfn, integral_const_mul, hI4]
    have hB : ∫ x : X3, |u0 x| ^ (4 : ℝ) = a ^ 4 * (4125 / 128 * Real.pi ^ 2) := by
      have hfn : (fun x : X3 => |u0 x| ^ (4 : ℝ)) = fun x => a ^ 4 * vFun x ^ 8 := by
        funext x; rw [abs_of_nonneg (hu0_nn x), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp only [u0]; ring
      rw [hfn, integral_const_mul, hI8]
    rw [hA, hB]; ring
  let fC : Field := (5 * a ^ ((3 : ℝ) / 2)) • ((1 / 2 : ℝ) • UCont 0 + (1 / 4 : ℝ) • UCont 1)
  let WC : Field := (5 * a ^ ((3 : ℝ) / 2)) • ((1 / 2 : ℝ) • UCont 0 + (1 / 8 : ℝ) • UCont 1)
  have hfC_val : ∀ t : I, fC t = 5 * a ^ ((3 : ℝ) / 2) * vI t := by
    intro t
    have hU0 : (UCont 0) t = 1 := by
      change UFun 0 t = 1; simp [UFun, Polynomial.Chebyshev.U_zero]
    have hU1 : (UCont 1) t = 2 * t.val := by
      change UFun 1 t = 2 * t.val; simp [UFun, Polynomial.Chebyshev.U_one]
    simp only [fC, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, hU0, hU1, vI]
    ring
  have hWC_eq : KzonalCLM fC = WC := by
    dsimp only [fC, WC]
    rw [map_smul, map_add, map_smul, map_smul]
    ext t
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
    change (5 * a ^ ((3 : ℝ) / 2)) * ((1 / 2 : ℝ) * Kzonal (UFun 0) t + (1 / 4 : ℝ) * Kzonal (UFun 1) t) =
      (5 * a ^ ((3 : ℝ) / 2)) * ((1 / 2 : ℝ) * UFun 0 t + (1 / 8 : ℝ) * UFun 1 t)
    rw [Kzonal_U 0 t, Kzonal_U 1 t]
    norm_num; ring
  have hVu0 : ∀ x : X3, potentialFun u0 x = vFun x * WC (clampI ((SFun x) 3)) := by
    intro x
    have hpot : potentialFun u0 x =
        ∫ y : X3, (vFun y ^ 2 * fC (clampI ((SFun y) 3)) / 5) / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) := by
      unfold potentialFun
      congr 1; ext y
      rw [KFun_eq, hfC_val]
      have hS3 : (clampI ((SFun y) 3)).val = 2 * vFun y - 1 := by
        have hS3_eq : (SFun y) 3 = 2 * vFun y - 1 := rfl
        rw [hS3_eq]
        apply clampI_of_mem
        have hv0 := vFun_pos y; have hv1 := vFun_le_one y
        exact ⟨by linarith, by linarith⟩
      have hvI_y : vI (clampI ((SFun y) 3)) = vFun y := by
        unfold vI; rw [hS3]; ring
      rw [hvI_y, abs_of_nonneg (hu0_nn y)]
      have hpow : (a * vFun y ^ 2) ^ ((3 : ℝ) / 2) = a ^ ((3 : ℝ) / 2) * vFun y ^ 3 := by
        rw [Real.mul_rpow ha_pos.le (sq_nonneg _), ← Real.rpow_natCast,
            ← Real.rpow_mul (vFun_pos y).le,
            show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [u0]; rw [hpow]; ring
    rw [hpot]
    have hmeas : Measurable (fun s : Y4 => fC (clampI (s 3))) :=
      (fC.continuous.comp (continuous_clampI.comp (EuclideanSpace.proj (3 : Fin 4)).continuous)).measurable
    rw [V2F3_potential_eq hmeas x]
    congr 1
    rw [sphere_zonal_eq_Kzonal fC (SFun_mem_sphere x)]
    exact congrArg (fun F : Field => F (clampI ((SFun x) 3))) hWC_eq
  have hD0 : DFun u0 = (5625 / 16 : ℝ) * a ^ 3 * Real.pi ^ 2 := by
    unfold DFun
    simp_rw [hVu0]
    have hfn : (fun x : X3 => vFun x * WC (clampI ((SFun x) 3)) * |u0 x| ^ ((3 : ℝ) / 2)) =
        fun x => (vFun x * WC (clampI ((SFun x) 3))) * (vFun x ^ 2 * fC (clampI ((SFun x) 3)) / 5) := by
      funext x
      rw [hfC_val]
      have hS3 : (clampI ((SFun x) 3)).val = 2 * vFun x - 1 := by
        have hS3_eq : (SFun x) 3 = 2 * vFun x - 1 := rfl
        rw [hS3_eq]
        apply clampI_of_mem; exact ⟨by linarith [vFun_pos x], by linarith [vFun_le_one x]⟩
      have hvI_x : vI (clampI ((SFun x) 3)) = vFun x := by unfold vI; rw [hS3]; ring
      rw [hvI_x, abs_of_nonneg (hu0_nn x)]
      have hpow : (a * vFun x ^ 2) ^ ((3 : ℝ) / 2) = a ^ ((3 : ℝ) / 2) * vFun x ^ 3 := by
        rw [Real.mul_rpow ha_pos.le (sq_nonneg _), ← Real.rpow_natCast,
            ← Real.rpow_mul (vFun_pos x).le,
            show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [u0]; rw [hpow]; ring
    rw [hfn]
    have hf_meas : Measurable (fun s : Y4 => fC (clampI (s 3))) :=
      (fC.continuous.comp (continuous_clampI.comp (EuclideanSpace.proj (3 : Fin 4)).continuous)).measurable
    have hW_meas : Measurable (fun s : Y4 => WC (clampI (s 3))) :=
      (WC.continuous.comp (continuous_clampI.comp (EuclideanSpace.proj (3 : Fin 4)).continuous)).measurable
    rw [V2F3_energy_eq hf_meas hW_meas]
    -- Compute ∫ s, WC (clampI (s 3)) * fC (clampI (s 3)) ∂μS3 = 2 π^2 * ∫ t : I, WC t * fC t ∂μI
    have hWf_nn : ∀ t : I, 0 ≤ WC t * fC t := by
      intro t
      have hf_nn : 0 ≤ fC t := by rw [hfC_val]; have := vI_nonneg t; positivity
      have hW_nn : 0 ≤ WC t := by
        have hU0 : (UCont 0) t = 1 := by
          change UFun 0 t = 1; simp [UFun, Polynomial.Chebyshev.U_zero]
        have hU1 : (UCont 1) t = 2 * t.val := by
          change UFun 1 t = 2 * t.val; simp [UFun, Polynomial.Chebyshev.U_one]
        simp only [WC, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, hU0, hU1]
        have ht1 := t.property.1
        have hpos : 0 ≤ 1 / 2 * 1 + 1 / 8 * (2 * t.val) := by linarith
        positivity
      exact mul_nonneg hW_nn hf_nn
    have hS3_eq : ∫ s : Y4, WC (clampI (s 3)) * fC (clampI (s 3)) ∂μS3 =
        2 * Real.pi ^ 2 * ∫ t : I, WC t * fC t ∂μI := by
      have hint_S : Integrable (fun s : Y4 => WC (clampI (s 3)) * fC (clampI (s 3))) μS3 :=
        Integrable.mono' (integrable_const (‖WC‖ * ‖fC‖)) (hW_meas.mul hf_meas).aestronglyMeasurable
          (ae_of_all _ fun s => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm WC _)
              (ContinuousMap.norm_coe_le_norm fC _) (abs_nonneg _) (norm_nonneg _))
      have hof : ENNReal.ofReal (∫ s : Y4, WC (clampI (s 3)) * fC (clampI (s 3)) ∂μS3) =
          ENNReal.ofReal (2 * Real.pi ^ 2 * ∫ t : I, WC t * fC t ∂μI) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_S (ae_of_all _ fun s => hWf_nn _)]
        let Hwf : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (WC (clampI p.1) * fC (clampI p.1))
        have hHwf : Measurable Hwf :=
          ENNReal.measurable_ofReal.comp
            ((WC.continuous.comp (continuous_clampI.comp continuous_fst)).mul
              (fC.continuous.comp (continuous_clampI.comp continuous_fst))).measurable
        change ∫⁻ s : Y4, Hwf (s 3, s 0) ∂μS3 = _
        rw [lintegral_μS3_marginal hHwf]
        have hcongr : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, Hwf (Real.cos φ, Real.sin φ * u) ∂volume =
              ENNReal.ofReal (2 * (WC (clampI (Real.cos φ)) * fC (clampI (Real.cos φ))) * Real.sin φ ^ 2) := by
          intro φ _
          dsimp only [Hwf]
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
          have h2e : ENNReal.ofReal (1 - (-1 : ℝ)) = ENNReal.ofReal 2 := by norm_num
          rw [h2e, ← ENNReal.ofReal_mul (hWf_nn _), ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; ring
        rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
        have hcont : Continuous (fun φ : ℝ => 2 * (WC (clampI (Real.cos φ)) * fC (clampI (Real.cos φ))) * Real.sin φ ^ 2) :=
          (continuous_const.mul ((WC.continuous.comp (continuous_clampI.comp Real.continuous_cos)).mul
            (fC.continuous.comp (continuous_clampI.comp Real.continuous_cos)))).mul (Real.continuous_sin.pow 2)
        rw [← ofReal_integral_eq_lintegral_ofReal
            (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
            (ae_of_all _ fun φ => mul_nonneg (mul_nonneg (by norm_num) (hWf_nn _)) (sq_nonneg _)),
            setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le Real.pi_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have htrig := integral_μI_eq_trig
          (g := fun x : ℝ => WC (clampI x) * fC (clampI x))
          ((WC.continuous.comp continuous_clampI).mul (fC.continuous.comp continuous_clampI)).continuousOn
        have hμ_eq : ∫ t : I, WC (clampI t.val) * fC (clampI t.val) ∂μI = ∫ t : I, WC t * fC t ∂μI := by
          congr 1; ext t; have : clampI t.val = t := Subtype.ext (clampI_of_mem t.property); rw [this]
        rw [← hμ_eq, htrig]
        have hmul : (fun φ : ℝ => 2 * (WC (clampI (Real.cos φ)) * fC (clampI (Real.cos φ))) * Real.sin φ ^ 2) =
            fun φ => 2 * ((WC (clampI (Real.cos φ)) * fC (clampI (Real.cos φ))) * Real.sin φ ^ 2) := by
          funext φ; ring
        rw [hmul, intervalIntegral.integral_const_mul]
        field_simp [Real.pi_ne_zero]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun s => hWf_nn _)
        (mul_nonneg (by positivity) (integral_nonneg fun t => hWf_nn t))).mp hof
    rw [hS3_eq]
    have hWf_I : ∫ t : I, WC t * fC t ∂μI = (225 / 32 : ℝ) * a ^ 3 := by
      have ha3 : (a ^ ((3 : ℝ) / 2)) ^ 2 = a ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le,
            show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hexp : (fun t : I => WC t * fC t) = fun t =>
          (25 * a ^ 3) * ((1 / 4 : ℝ) * (UFun 0 t * UFun 0 t) +
            (3 / 16 : ℝ) * (UFun 0 t * UFun 1 t) +
            (1 / 32 : ℝ) * (UFun 1 t * UFun 1 t)) := by
        funext t
        simp only [WC, fC, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
          UCont, ContinuousMap.coe_mk]
        linear_combination 25 * ((1 / 2 : ℝ) * UFun 0 t + (1 / 8 : ℝ) * UFun 1 t) *
          ((1 / 2 : ℝ) * UFun 0 t + (1 / 4 : ℝ) * UFun 1 t) * ha3
      rw [hexp, integral_const_mul]
      have hi : ∀ j k : ℕ, Integrable (fun t : I => UFun j t * UFun k t) μI := fun j k =>
        ((UCont j).continuous.mul (UCont k).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h00 : Integrable (fun t : I => (1 / 4 : ℝ) * (UFun 0 t * UFun 0 t)) μI := (hi 0 0).const_mul _
      have h01 : Integrable (fun t : I => (3 / 16 : ℝ) * (UFun 0 t * UFun 1 t)) μI := (hi 0 1).const_mul _
      have h11 : Integrable (fun t : I => (1 / 32 : ℝ) * (UFun 1 t * UFun 1 t)) μI := (hi 1 1).const_mul _
      have h001 : Integrable (fun t : I => (1 / 4 : ℝ) * (UFun 0 t * UFun 0 t) + (3 / 16 : ℝ) * (UFun 0 t * UFun 1 t)) μI := h00.add h01
      rw [integral_add h001 h11, integral_add h00 h01,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_U_mul_U, integral_U_mul_U, integral_U_mul_U]
      norm_num
    rw [hWf_I]; ring
  have hC0_pos : 0 < CFun u0 := by rw [hC0]; positivity
  have hD0_pos : 0 < DFun u0 := by rw [hD0]; positivity
  obtain ⟨hw_adm, hw_E⟩ := scale_admissible hu0_2 hu0_4 hu0_ne hC0_pos hD0_pos
  have hEu_le : EFun u ≤ EFun (fun x => u0 (((9 / 4 : ℝ) * CFun u0 / DFun u0)⁻¹ • x)) :=
    hu.2.2.2 _ hw_adm
  rw [hw_E, hC0, hD0] at hEu_le
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi2_lt : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
  have hcoef_eq : (729 / 256 : ℝ) * ((a ^ 2 * 125 / 2 + a ^ 4 * 4125 / 512) * Real.pi ^ 2) ^ 4 /
      ((5625 / 16 : ℝ) * a ^ 3 * Real.pi ^ 2) ^ 3 =
      ((729 / 256 : ℝ) * (a ^ 2 * 125 / 2 + a ^ 4 * 4125 / 512) ^ 4 /
        ((5625 / 16 : ℝ) * a ^ 3) ^ 3) * Real.pi ^ 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hcoef_eq] at hEu_le
  have hnum : (729 / 256 : ℝ) * (a ^ 2 * 125 / 2 + a ^ 4 * 4125 / 512) ^ 4 /
      ((5625 / 16 : ℝ) * a ^ 3) ^ 3 * 3.1416 ^ 2 < 16 := by
    dsimp only [a]; norm_num
  have hpos_c : 0 < (729 / 256 : ℝ) * (a ^ 2 * 125 / 2 + a ^ 4 * 4125 / 512) ^ 4 /
      ((5625 / 16 : ℝ) * a ^ 3) ^ 3 := by positivity
  nlinarith

lemma ground_nehari_bounds {u : X3 → ℝ} (hu : groundFun u) :
    (∫ x : X3, |u x| ^ (2 : ℕ)) = 7 * EFun u ∧
    (∫ x : X3, |u x| ^ (4 : ℝ)) = 2 * EFun u ∧
    DFun u = 9 * EFun u ∧
    CFun u = 4 * EFun u ∧
    0 < EFun u ∧
    (∫ x : X3, |u x| ^ (2 : ℕ)) < 112 := by
  have hu2 : MemLp u 2 volume := hu.1.1
  have hu4 : MemLp u (ENNReal.ofReal 4) volume := hu.1.2.1
  have hP0 : PFun u = 0 := hu.1.2.2.2
  have hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x := hu.2.1
  have hEL : ∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ (((3 : ℝ) / 2) - 1) := hu.2.2.1
  have hA_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) volume := by
    have h := (memLp_two_iff_integrable_sq hu2.aestronglyMeasurable).mp hu2
    exact h.congr (ae_of_all _ fun x => (sq_abs (u x)).symm)
  have hB_int : Integrable (fun x : X3 => |u x| ^ (4 : ℝ)) volume := by
    have h4eq : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h4eq] at hu4
    simpa [Real.norm_eq_abs] using hu4.integrable_norm_rpow (by norm_num) (by norm_num)
  -- Multiply Euler-Lagrange by u: u^2 + u^4 = potential u * u^(3/2) a.e.
  have hNehari_ae : (fun x : X3 => |u x| ^ (2 : ℕ) + |u x| ^ (4 : ℝ)) =ᵐ[volume]
      fun x => potentialFun u x * |u x| ^ ((3 : ℝ) / 2) := by
    filter_upwards [hu_nn, hEL] with x hnn hel
    rw [abs_of_nonneg hnn]
    have h1 := congrArg (fun t => t * u x) hel
    have hl : (u x + u x ^ ((4 : ℝ) - 1)) * u x = u x ^ (2 : ℕ) + u x ^ (4 : ℝ) := by
      rw [add_mul, ← pow_two]
      congr 1
      by_cases hx0 : u x = 0
      · simp [hx0, Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
      · have hpos : 0 < u x := lt_of_le_of_ne hnn (Ne.symm hx0)
        rw [← Real.rpow_add_one hpos.ne']; congr 1; norm_num
    have hr : potentialFun u x * u x ^ (((3 : ℝ) / 2) - 1) * u x = potentialFun u x * u x ^ ((3 : ℝ) / 2) := by
      rw [mul_assoc]
      congr 1
      by_cases hx0 : u x = 0
      · simp [hx0, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
      · have hpos : 0 < u x := lt_of_le_of_ne hnn (Ne.symm hx0)
        rw [← Real.rpow_add_one hpos.ne']; congr 1; norm_num
    rw [hl, hr] at h1
    exact h1
  have hNehari : (∫ x : X3, |u x| ^ (2 : ℕ)) + (∫ x : X3, |u x| ^ (4 : ℝ)) = DFun u := by
    unfold DFun
    rw [← integral_congr_ae hNehari_ae, integral_add hA_int hB_int]
  have hA_pos : 0 < ∫ x : X3, |u x| ^ (2 : ℕ) := by
    by_contra hle
    have h0 : ∫ x : X3, |u x| ^ (2 : ℕ) = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg fun _ => sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hA_int).mp h0
    apply hu.1.2.2.1
    filter_upwards [hae0] with x hx
    exact abs_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hB_nn : 0 ≤ ∫ x : X3, |u x| ^ (4 : ℝ) := integral_nonneg fun _ => by positivity
  have hE16 : EFun u < 16 := ground_energy_lt_16 hu
  unfold PFun at hP0
  unfold EFun at hE16 ⊢
  unfold CFun at hP0 hE16 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ScalingAndTrial

end

end TfcRoute251
