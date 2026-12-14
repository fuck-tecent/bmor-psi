import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack13
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack19
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack20
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 32 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainRepoModel.lean (this project)
section
namespace BlueMod.FI

open MeasureTheory

noncomputable def repoHol (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (k : ℕ) : ℝ :=
  if h : 0 < R ∧ 2 ≤ k ∧ Even k then
    haveI : NeZero R := ⟨h.1.ne'⟩
    (((k - 1 : ℕ) : ℝ) * ((k - 2).factorial : ℝ)) *
      ∑' i : (Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R k).index,
        ‖∑ n ∈ I, a n * Erdos287.HolomorphicPoincare.spectralCoefficient
            ((Erdos287.HolomorphicPoincare.nAtiveSpectralBasis R k).forms i) n.toNat‖ ^ 2
  else 0

lemma repoHol_nonneg (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (k : ℕ) : 0 ≤ repoHol R I a k := by
  unfold repoHol
  split_ifs with h
  · exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))
  · exact le_rfl

noncomputable def repoMu (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℝ) : Measure ℝ :=
  if h : 0 < R ∧ ∀ n ∈ I, n ≠ 0 then
    Erdos287.MaassPoincare.surfaceSpectralMeasure h.1
      (Erdos287.SpectralProbe.bandCoefficientVector h.1 U I a h.2)
  else 0

instance repoMu_finite (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℝ) : IsFiniteMeasure (repoMu R I a U) := by
  unfold repoMu
  split_ifs <;> infer_instance

noncomputable def repoModel : SpecModel where
  μ := repoMu
  finite := repoMu_finite
  hol := repoHol
  hol_nonneg := repoHol_nonneg

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainModel.lean (this project)
section
namespace BlueMod.FI

noncomputable def specModel : SpecModel := repoModel

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/BesselKSize.lean (this project)
section
namespace BlueMod.FI.Bessel

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselTransform
open scoped Topology ContDiff

def A0 (f : ℝ → ℂ) : ℝ := ∫ u, ‖f u‖

def A2 (f : ℝ → ℂ) : ℝ :=
  ∫ u, ‖deriv (deriv f) u - 3 * deriv f u + 2 * f u‖ * Real.exp (-2 * u)

def expK (w : ℂ) (u : ℝ) : ℂ := Complex.exp (-((Real.exp u : ℂ) * w))

def lapL (f : ℝ → ℂ) (w : ℂ) : ℂ := ∫ u, f u * expK w u

lemma continuous_expK (w : ℂ) : Continuous (expK w) := by
  unfold expK; fun_prop

lemma hasDerivAt_expK (w : ℂ) (u : ℝ) :
    HasDerivAt (expK w) (-((Real.exp u : ℂ) * w) * expK w u) u := by
  have h1 : HasDerivAt (fun s : ℝ => ((Real.exp s : ℝ) : ℂ)) (Real.exp u : ℂ) u :=
    (Real.hasDerivAt_exp u).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => -((Real.exp s : ℂ) * w)) (-((Real.exp u : ℂ) * w)) u :=
    (h1.mul_const w).neg
  have h3 := h2.cexp
  unfold expK
  convert h3 using 1
  ring

lemma norm_expK_le_one {w : ℂ} (hw : 0 ≤ w.re) (u : ℝ) : ‖expK w u‖ ≤ 1 := by
  unfold expK
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have : (-((Real.exp u : ℂ) * w)).re = -(Real.exp u * w.re) := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  rw [this]
  have := Real.exp_pos u
  nlinarith

lemma integrable_mul_expK {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    (F : ℝ → ℂ) (hF : Continuous F) : Integrable (fun u => g u * F u) :=
  (hg.mul hF).integrable_of_hasCompactSupport hc.mul_right

lemma norm_lapL_le_A0 {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {w : ℂ} (hw : 0 ≤ w.re) : ‖lapL f w‖ ≤ A0 f := by
  unfold lapL A0
  apply norm_integral_le_of_norm_le (hf.norm.integrable_of_hasCompactSupport hc.norm)
  refine Eventually.of_forall (fun u => ?_)
  rw [norm_mul]
  calc ‖f u‖ * ‖expK w u‖ ≤ ‖f u‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_expK_le_one hw u) (norm_nonneg _)
    _ = ‖f u‖ := mul_one _

lemma ibp_expK {p p' : ℝ → ℂ} (hp : ∀ u, HasDerivAt p (p' u) u) (hp'c : Continuous p')
    (hps : HasCompactSupport p) (hp's : HasCompactSupport p') (w : ℂ) :
    ∫ u, p' u * expK w u = w * ∫ u, p u * ((Real.exp u : ℂ) * expK w u) := by
  have hpc : Continuous p := continuous_iff_continuousAt.mpr (fun u => (hp u).continuousAt)
  have hE : Continuous (fun u : ℝ => -((Real.exp u : ℂ) * w) * expK w u) := by
    have := continuous_expK w; fun_prop
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := p) (v := expK w) (u' := p') (v' := fun u => -((Real.exp u : ℂ) * w) * expK w u)
    (fun u _ => hp u) (fun u _ => hasDerivAt_expK w u)
    (integrable_mul_expK hpc hps _ hE)
    (integrable_mul_expK hp'c hp's _ (continuous_expK w))
    (integrable_mul_expK hpc hps _ (continuous_expK w))
  change (∫ u, p u * (-((Real.exp u : ℂ) * w) * expK w u)) = -∫ u, p' u * expK w u at h
  have h2 : (∫ u, p u * (-((Real.exp u : ℂ) * w) * expK w u)) =
      -(w * ∫ u, p u * ((Real.exp u : ℂ) * expK w u)) := by
    rw [← integral_const_mul, ← integral_neg]
    congr 1; funext u; ring
  rw [h2] at h
  have h3 := congrArg Neg.neg h
  simp only [neg_neg] at h3
  exact h3.symm

lemma sq_mul_lapL {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : ℂ) :
    w ^ 2 * lapL f w = ∫ u, ((deriv (deriv f) u - 3 * deriv f u + 2 * f u) *
      (Real.exp (-2 * u) : ℂ)) * expK w u := by
  have hf₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf₁).2
  have hdf : ∀ u, HasDerivAt f (deriv f u) u :=
    fun u => (hf.differentiable (by simp) u).hasDerivAt
  have hddf : ∀ u, HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    fun u => (hf₁.differentiable (by simp) u).hasDerivAt
  have hexp1 : ∀ u : ℝ, HasDerivAt (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ))
      (-(Real.exp (-u) : ℂ)) u := by
    intro u
    have h := ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).ofReal_comp
    have e : ((Real.exp (-u) * -1 : ℝ) : ℂ) = -(Real.exp (-u) : ℂ) := by push_cast; ring
    rw [e] at h
    exact h
  have hexp2 : ∀ u : ℝ, HasDerivAt (fun s : ℝ => ((Real.exp (-2 * s) : ℝ) : ℂ))
      (-2 * (Real.exp (-2 * u) : ℂ)) u := by
    intro u
    have h := ((Real.hasDerivAt_exp (-2 * u)).comp u ((hasDerivAt_id u).const_mul (-2))).ofReal_comp
    have e : ((Real.exp (-2 * u) * (-2 * 1) : ℝ) : ℂ) = -2 * (Real.exp (-2 * u) : ℂ) := by
      push_cast; ring
    rw [e] at h
    exact h

  have s1 := ibp_expK (p := fun u => f u * (Real.exp (-u) : ℂ))
    (p' := fun u => (deriv f u - f u) * (Real.exp (-u) : ℂ))
    (fun u => by
      have := (hdf u).mul (hexp1 u)
      convert this using 1; ring)
    ((hf₁.continuous.sub hf.continuous).mul (by fun_prop))
    hc.mul_right ((hc.deriv.sub hc).mul_right) w
  have e1 : (∫ u, f u * (Real.exp (-u) : ℂ) * ((Real.exp u : ℂ) * expK w u)) = lapL f w := by
    unfold lapL; congr 1; funext u
    have : (Real.exp (-u) : ℂ) * (Real.exp u : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    calc f u * (Real.exp (-u) : ℂ) * ((Real.exp u : ℂ) * expK w u)
        = f u * ((Real.exp (-u) : ℂ) * (Real.exp u : ℂ)) * expK w u := by ring
      _ = f u * expK w u := by rw [this, mul_one]
  rw [e1] at s1

  have s2 := ibp_expK (p := fun u => (deriv f u - f u) * (Real.exp (-2 * u) : ℂ))
    (p' := fun u => (deriv (deriv f) u - 3 * deriv f u + 2 * f u) * (Real.exp (-2 * u) : ℂ))
    (fun u => by
      have := ((hddf u).sub (hdf u)).mul (hexp2 u)
      convert this using 1; simp only [Pi.sub_apply]; ring)
    (((hf₂.continuous.sub (continuous_const.mul hf₁.continuous)).add
      (continuous_const.mul hf.continuous)).mul (by fun_prop))
    ((hc.deriv.sub hc).mul_right)
    ((((hc.deriv.deriv).sub hc.deriv.mul_left).add hc.mul_left).mul_right) w
  have e2 : (∫ u, (deriv f u - f u) * (Real.exp (-2 * u) : ℂ) * ((Real.exp u : ℂ) * expK w u)) =
      ∫ u, (deriv f u - f u) * (Real.exp (-u) : ℂ) * expK w u := by
    congr 1; funext u
    have : (Real.exp (-2 * u) : ℂ) * (Real.exp u : ℂ) = (Real.exp (-u) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    calc (deriv f u - f u) * (Real.exp (-2 * u) : ℂ) * ((Real.exp u : ℂ) * expK w u)
        = (deriv f u - f u) * ((Real.exp (-2 * u) : ℂ) * (Real.exp u : ℂ)) * expK w u := by ring
      _ = _ := by rw [this]
  rw [e2, s1] at s2
  rw [s2]; ring

lemma norm_lapL_le_A2 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) : ‖lapL f w‖ ≤ A2 f / ‖w‖ ^ 2 := by
  have hf₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf₁).2
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  rw [le_div_iff₀ hw2]
  have hg : Continuous (fun u => deriv (deriv f) u - 3 * deriv f u + 2 * f u) :=
    (hf₂.continuous.sub (continuous_const.mul hf₁.continuous)).add (continuous_const.mul hf.continuous)
  have hgc : HasCompactSupport (fun u => deriv (deriv f) u - 3 * deriv f u + 2 * f u) :=
    ((hc.deriv.deriv).sub hc.deriv.mul_left).add hc.mul_left
  have hmaj : Integrable (fun u => ‖deriv (deriv f) u - 3 * deriv f u + 2 * f u‖ *
      Real.exp (-2 * u)) :=
    (hg.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hgc.norm.mul_right
  calc ‖lapL f w‖ * ‖w‖ ^ 2 = ‖w ^ 2 * lapL f w‖ := by rw [norm_mul, norm_pow]; ring
    _ = ‖∫ u, ((deriv (deriv f) u - 3 * deriv f u + 2 * f u) *
          (Real.exp (-2 * u) : ℂ)) * expK w u‖ := by rw [sq_mul_lapL hf hc w]
    _ ≤ A2 f := by
      unfold A2
      apply norm_integral_le_of_norm_le hmaj
      refine Eventually.of_forall (fun u => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖deriv (deriv f) u - 3 * deriv f u + 2 * f u‖ * Real.exp (-2 * u) * ‖expK w u‖
          ≤ ‖deriv (deriv f) u - 3 * deriv f u + 2 * f u‖ * Real.exp (-2 * u) * 1 :=
            mul_le_mul_of_nonneg_left (norm_expK_le_one hw u) (by positivity)
        _ = _ := mul_one _

def wRot (δ v : ℝ) : ℂ := Complex.cos (-(δ : ℂ) + (v : ℂ) * Complex.I)

lemma wRot_re (δ v : ℝ) : (wRot δ v).re = Real.cos δ * Real.cosh v := by
  unfold wRot
  rw [Complex.cos_add_mul_I]
  rw [show -(δ : ℂ) = ((-δ : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_neg]
  ring

lemma wRot_normSq (δ v : ℝ) : ‖wRot δ v‖ ^ 2 = Real.cos δ ^ 2 + Real.sinh v ^ 2 := by
  unfold wRot
  rw [Complex.cos_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
  rw [show -(δ : ℂ) = ((-δ : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  have hc := Real.cosh_sq v
  have hs := Real.sin_sq_add_cos_sq δ
  nlinarith [hc, hs]

lemma sq_le_wRot_normSq (δ v : ℝ) : v ^ 2 ≤ ‖wRot δ v‖ ^ 2 := by
  rw [wRot_normSq]
  have h1 : |v| ≤ |Real.sinh v| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg v)
  have h2 : v ^ 2 ≤ Real.sinh v ^ 2 := by
    rw [← sq_abs v, ← sq_abs (Real.sinh v)]
    exact pow_le_pow_left₀ (abs_nonneg v) h1 2
  nlinarith [sq_nonneg (Real.cos δ)]

lemma wRot_re_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ Real.pi / 2) (v : ℝ) : 0 ≤ (wRot δ v).re := by
  rw [wRot_re]
  exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδ'⟩)
    (Real.cosh_pos v).le

lemma norm_lapL_wRot_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ Real.pi / 2) {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    ‖lapL f (wRot δ v)‖ ≤ 2 * (A0 f * lam ^ 2 + A2 f) / (lam ^ 2 + v ^ 2) := by
  have hA0 : 0 ≤ A0 f := integral_nonneg (fun _ => norm_nonneg _)
  have hA2 : 0 ≤ A2 f := integral_nonneg (fun _ => by positivity)
  have hre := wRot_re_nonneg hδ hδ' v
  have hden : 0 < lam ^ 2 + v ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  rcases le_total (v ^ 2) (lam ^ 2) with hv | hv
  · have h := norm_lapL_le_A0 hf.continuous hc hre
    nlinarith [norm_nonneg (lapL f (wRot δ v))]
  · have hv0 : 0 < v ^ 2 := lt_of_lt_of_le (by positivity) hv
    have hw2 := sq_le_wRot_normSq δ v
    have hwpos : 0 < ‖wRot δ v‖ ^ 2 := lt_of_lt_of_le hv0 hw2
    have hw0 : wRot δ v ≠ 0 := by
      intro h; rw [h, norm_zero] at hwpos; norm_num at hwpos
    have h := norm_lapL_le_A2 hf hc hre hw0
    have h' : ‖lapL f (wRot δ v)‖ * ‖wRot δ v‖ ^ 2 ≤ A2 f := by
      rwa [le_div_iff₀ hwpos] at h
    have h'' : ‖lapL f (wRot δ v)‖ * v ^ 2 ≤ A2 f :=
      le_trans (mul_le_mul_of_nonneg_left hw2 (norm_nonneg _)) h'
    nlinarith [norm_nonneg (lapL f (wRot δ v))]

lemma integral_inv_sq_add_sq {lam : ℝ} (hlam : 0 < lam) :
    ∫ v : ℝ, 1 / (lam ^ 2 + v ^ 2) = Real.pi / lam := by
  have h := Measure.integral_comp_mul_left (fun s : ℝ => (1 + s ^ 2)⁻¹) (1 / lam)
  rw [integral_univ_inv_one_add_sq] at h
  have e : ∀ v : ℝ, 1 / (lam ^ 2 + v ^ 2) = (1 / lam ^ 2) * (1 + (1 / lam * v) ^ 2)⁻¹ := by
    intro v
    field_simp
  simp_rw [e]
  rw [integral_const_mul, h]
  rw [abs_of_pos (by positivity : (0 : ℝ) < (1 / lam)⁻¹), smul_eq_mul]
  field_simp

lemma integrable_inv_sq_add_sq {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun v : ℝ => 1 / (lam ^ 2 + v ^ 2)) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (1 / lam) ≠ 0)).const_mul
    (1 / lam ^ 2)
  refine h.congr (Eventually.of_forall (fun v => ?_))
  field_simp

lemma kRotated_exp_eq (u y : ℝ) (s : ℂ) :
    kRotated (Real.exp u) y s = Complex.exp ((y : ℂ) * s) * expK (Complex.cos s) u := by
  unfold kRotated expK
  rw [← Complex.exp_add]
  congr 1
  ring

lemma kTestIntegral_eq_K (y : ℝ) (f : ℝ → ℂ) :
    kTestIntegral y f = ∫ u, K ((y : ℂ) * Complex.I) (Real.exp u) * f u := by
  unfold kTestIntegral kLog
  congr 1; funext u; rw [K_imag_eq_kCosine]

lemma two_kTestIntegral_eq_shift {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    {y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) :
    2 * kTestIntegral y f = ∫ v : ℝ, Complex.exp ((y : ℂ) * (-(δ : ℂ) + (v : ℂ) * Complex.I)) *
      lapL f (wRot δ v) := by
  obtain ⟨R, hR, hRf⟩ := hc.exists_pos_le_norm
  let F : ℝ → ℝ → ℂ := fun u v =>
    f u * kRotated (Real.exp u) y (-(δ : ℂ) + (v : ℂ) * Complex.I)
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ'⟩
  let a : ℝ := Real.exp (-R) * Real.cos δ
  have ha : 0 < a := by positivity
  have hmaj : ∀ u v, ‖F u v‖ ≤ ‖f u‖ * ((1 + 4 / a) * (1 + v ^ 2)⁻¹) := by
    intro u v
    by_cases hu : f u = 0
    · simp [F, hu]
    · have hu' : |u| < R := by
        by_contra h; push Not at h; exact hu (hRf u (by rwa [Real.norm_eq_abs]))
      have hexp : Real.exp (-R) ≤ Real.exp u :=
        Real.exp_le_exp.mpr (by linarith [neg_abs_le u])
      simp only [F, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hk := norm_kRotated (Real.exp u) y (-δ) v
      rw [show ((-δ : ℝ) : ℂ) = -(δ : ℂ) by push_cast; ring] at hk
      rw [hk, Real.cos_neg, ← div_eq_mul_inv]
      calc Real.exp (-Real.exp u * Real.cos δ * Real.cosh v + y * -δ)
          ≤ Real.exp (-a * Real.cosh v) := by
            apply Real.exp_le_exp.mpr
            have h1 : a * Real.cosh v ≤ Real.exp u * Real.cos δ * Real.cosh v := by
              apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos v).le
              exact mul_le_mul_of_nonneg_right hexp hcos.le
            nlinarith [mul_nonneg hy hδ]
        _ ≤ _ := exp_cosh_cauchy_majorant ha v
  have hFcont : Continuous (Function.uncurry F) := by
    have hk : Continuous (fun p : ℝ × ℝ =>
        kRotated (Real.exp p.1) y (-(δ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      unfold kRotated; fun_prop
    exact (hf.comp continuous_fst).mul hk
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * ((1 + 4 / a) * (1 + p.2 ^ 2)⁻¹))
        (volume.prod volume) :=
      (hf.norm.integrable_of_hasCompactSupport hc.norm).mul_prod
        (integrable_inv_one_add_sq.const_mul (1 + 4 / a))
    exact hm.mono' hFcont.aestronglyMeasurable (Eventually.of_forall (fun p => hmaj p.1 p.2))
  have hswap := integral_integral_swap hint
  calc 2 * kTestIntegral y f
      = ∫ u, (2 * K ((y : ℂ) * Complex.I) (Real.exp u)) * f u := by
        rw [kTestIntegral_eq_K, ← integral_const_mul]
        congr 1; funext u; ring
    _ = ∫ u, ∫ v, F u v := by
        congr 1; funext u
        rw [← integral_kRotated_zero_eq_two_K (Real.exp_pos u) hy,
          kRotated_contour_shift (Real.exp_pos u) hy hδ hδ', ← integral_mul_const]
        congr 1; funext v; simp only [F]; ring
    _ = ∫ v, ∫ u, F u v := hswap
    _ = _ := by
        congr 1; funext v
        simp only [F, kRotated_exp_eq]
        unfold lapL wRot
        rw [← integral_const_mul]
        congr 1; funext u; ring

theorem norm_kTestIntegral_le_shift {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {y δ lam : ℝ} (hy : 0 ≤ y) (hδ : 0 ≤ δ) (hδ' : δ < Real.pi / 2) (hlam : 0 < lam) :
    ‖kTestIntegral y f‖ ≤ Real.pi * Real.exp (-(y * δ)) * (lam * A0 f + A2 f / lam) := by
  have h2 := two_kTestIntegral_eq_shift hf.continuous hc hy hδ hδ'
  set C : ℝ := 2 * (A0 f * lam ^ 2 + A2 f)
  have hmajI : Integrable (fun v : ℝ => Real.exp (-(y * δ)) * (C * (1 / (lam ^ 2 + v ^ 2)))) :=
    ((integrable_inv_sq_add_sq hlam).const_mul _).const_mul _
  have hb : ‖∫ v : ℝ, Complex.exp ((y : ℂ) * (-(δ : ℂ) + (v : ℂ) * Complex.I)) *
      lapL f (wRot δ v)‖ ≤ ∫ v : ℝ, Real.exp (-(y * δ)) * (C * (1 / (lam ^ 2 + v ^ 2))) := by
    apply norm_integral_le_of_norm_le hmajI
    refine Eventually.of_forall (fun v => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : ((y : ℂ) * (-(δ : ℂ) + (v : ℂ) * Complex.I)).re = -(y * δ) := by
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have := norm_lapL_wRot_le hf hc hδ hδ'.le hlam v
    rw [mul_one_div]
    exact this
  have hI : (∫ v : ℝ, Real.exp (-(y * δ)) * (C * (1 / (lam ^ 2 + v ^ 2)))) =
      Real.exp (-(y * δ)) * (C * (Real.pi / lam)) := by
    rw [integral_const_mul, integral_const_mul, integral_inv_sq_add_sq hlam]
  have h3 : 2 * ‖kTestIntegral y f‖ ≤ Real.exp (-(y * δ)) * (C * (Real.pi / lam)) := by
    calc 2 * ‖kTestIntegral y f‖ = ‖2 * kTestIntegral y f‖ := by
          rw [norm_mul]; norm_num
      _ ≤ _ := by rw [h2]; exact hb
      _ = _ := hI
  have e : Real.exp (-(y * δ)) * (C * (Real.pi / lam)) =
      2 * (Real.pi * Real.exp (-(y * δ)) * (lam * A0 f + A2 f / lam)) := by
    simp only [C]; field_simp
  linarith

theorem norm_kTestIntegral_le_of_nonneg {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {y lam : ℝ} (hy : 0 ≤ y) (hlam : 0 < lam) :
    ‖kTestIntegral y f‖ ≤
      Real.pi * Real.exp (-(y * (Real.pi / 2))) * (lam * A0 f + A2 f / lam) := by
  have hcont : Continuous (fun δ : ℝ => Real.pi * Real.exp (-(y * δ)) * (lam * A0 f + A2 f / lam)) := by
    fun_prop
  have ht := (hcont.tendsto (Real.pi / 2)).mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))
  apply ge_of_tendsto ht
  have hev : ∀ᶠ δ in 𝓝[<] (Real.pi / 2), 0 < δ :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ hδ'
  exact norm_kTestIntegral_le_shift hf hc hy hδ.le hδ' hlam

lemma kCosine_neg (y x : ℝ) : kCosine (-y) x = kCosine y x := by
  unfold kCosine
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  simp only [kCosine0, neg_mul, Real.cos_neg]

lemma kTestIntegral_neg (y : ℝ) (f : ℝ → ℂ) : kTestIntegral (-y) f = kTestIntegral y f := by
  unfold kTestIntegral kLog
  simp only [kCosine_neg]

lemma A0_nonneg (f : ℝ → ℂ) : 0 ≤ A0 f := integral_nonneg (fun _ => norm_nonneg _)

lemma A2_nonneg (f : ℝ → ℂ) : 0 ≤ A2 f := integral_nonneg (fun _ => by positivity)

theorem cosh_mul_norm_kTestIntegral_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (y : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Real.cosh (Real.pi * y / 2) * ‖kTestIntegral y f‖ ≤ Real.pi * (lam * A0 f + A2 f / lam) := by
  have key : ∀ y : ℝ, 0 ≤ y →
      Real.cosh (Real.pi * y / 2) * ‖kTestIntegral y f‖ ≤ Real.pi * (lam * A0 f + A2 f / lam) := by
    intro y hy
    have hb := norm_kTestIntegral_le_of_nonneg hf hc hy hlam
    have hP : 0 ≤ lam * A0 f + A2 f / lam :=
      (add_nonneg) (mul_nonneg hlam.le (A0_nonneg f)) (div_nonneg (A2_nonneg f) hlam.le)
    have hz : Real.cosh (Real.pi * y / 2) * Real.exp (-(y * (Real.pi / 2))) ≤ 1 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (Real.pi * y / 2) * Real.exp (-(y * (Real.pi / 2))) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h2 : Real.exp (-(Real.pi * y / 2)) * Real.exp (-(y * (Real.pi / 2))) ≤ 1 := by
        rw [← Real.exp_add]; apply Real.exp_le_one_iff.mpr; nlinarith [Real.pi_pos]
      nlinarith
    calc Real.cosh (Real.pi * y / 2) * ‖kTestIntegral y f‖
        ≤ Real.cosh (Real.pi * y / 2) *
            (Real.pi * Real.exp (-(y * (Real.pi / 2))) * (lam * A0 f + A2 f / lam)) :=
          mul_le_mul_of_nonneg_left hb (Real.cosh_pos _).le
      _ = Real.pi * (lam * A0 f + A2 f / lam) *
            (Real.cosh (Real.pi * y / 2) * Real.exp (-(y * (Real.pi / 2)))) := by ring
      _ ≤ Real.pi * (lam * A0 f + A2 f / lam) * 1 :=
          mul_le_mul_of_nonneg_left hz (mul_nonneg Real.pi_pos.le hP)
      _ = _ := mul_one _
  rcases le_total 0 y with hy | hy
  · exact key y hy
  · have h := key (-y) (by linarith)
    rwa [kTestIntegral_neg, show Real.pi * -y / 2 = -(Real.pi * y / 2) by ring, Real.cosh_neg] at h

end

end BlueMod.FI.Bessel
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/BesselOpp.lean (this project)
section
namespace BlueMod.FI.Bessel

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselTransform BlueMod.FI
open scoped Topology ContDiff

lemma integral_le_of_supp {g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (h0 : ∀ u, u ∉ Icc a b → g u = 0) (hB : ∀ u ∈ Icc a b, ‖g u‖ ≤ B) :
    ∫ u, g u ≤ B * (b - a) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have hfin : volume (Icc a b) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have := norm_setIntegral_le_of_norm_le_const hfin hB
  rw [Real.volume_real_Icc_of_le hab, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

lemma norm_ofNat_mul_le (n : ℕ) [n.AtLeastTwo] {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) :
    ‖(OfNat.ofNat n : ℂ) * z‖ ≤ (OfNat.ofNat n : ℝ) * B := by
  rw [norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left hz (Nat.ofNat_nonneg _)

lemma euler_zero (φ : ℝ → ℂ) : euler 0 φ = φ := rfl

lemma contDiff_euler {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (a : ℕ) : ContDiff ℝ ∞ (euler a φ) := by
  induction a with
  | zero => exact hφ
  | succ a ih =>
    have hd : ContDiff ℝ ∞ (deriv (euler a φ)) := (contDiff_infty_iff_deriv.mp ih).2
    show ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) * deriv (euler a φ) x)
    exact Complex.ofRealCLM.contDiff.mul hd

lemma euler_eq_zero {φ : ℝ → ℂ} {a b : ℝ} (hs : Function.support φ ⊆ Icc a b) (j : ℕ) :
    ∀ x, x ∉ Icc a b → euler j φ x = 0 := by
  induction j with
  | zero => intro x hx; by_contra h; exact hx (hs h)
  | succ j ih =>
    intro x hx
    have hopen : IsOpen (Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    have hev : euler j φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) (fun y hy => ih y hy)
    show (x : ℂ) * deriv (euler j φ) x = 0
    rw [hev.deriv_eq, deriv_const, mul_zero]

def gj (φ : ℝ → ℂ) (j : ℕ) (u : ℝ) : ℂ := euler j φ (Real.exp u)

lemma hasDerivAt_gj {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) (u : ℝ) :
    HasDerivAt (gj φ j) (gj φ (j + 1) u) u := by
  have hd : HasDerivAt (euler j φ) (deriv (euler j φ) (Real.exp u)) (Real.exp u) :=
    ((contDiff_euler hφ j).differentiable (by simp) _).hasDerivAt
  have h := hd.scomp u (Real.hasDerivAt_exp u)
  unfold gj
  convert h using 1
  · rfl
  · show (Real.exp u : ℂ) * deriv (euler j φ) (Real.exp u) =
      Real.exp u • deriv (euler j φ) (Real.exp u)
    rw [Complex.real_smul]

lemma deriv_gj {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) : deriv (gj φ j) = gj φ (j + 1) :=
  funext fun u => (hasDerivAt_gj hφ j u).deriv

lemma contDiff_gj {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) : ContDiff ℝ ∞ (gj φ j) :=
  (contDiff_euler hφ j).comp Real.contDiff_exp

lemma iteratedDeriv_gj {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    iteratedDeriv j (gj φ 0) = gj φ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ, ih, deriv_gj hφ]

lemma mem_log_Icc {a b u : ℝ} (ha : 0 < a) (h : Real.exp u ∈ Icc a b) :
    u ∈ Icc (Real.log a) (Real.log b) := by
  constructor
  · rw [Real.log_le_iff_le_exp ha]; exact h.1
  · rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) h.2

lemma exp_mem_Icc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (h : u ∈ Icc (Real.log a) (Real.log b)) :
    Real.exp u ∈ Icc a b := by
  constructor
  · have := Real.exp_le_exp.mpr h.1; rwa [Real.exp_log ha] at this
  · have := Real.exp_le_exp.mpr h.2; rwa [Real.exp_log hb] at this

lemma gj_eq_zero {φ : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Icc a b) (j : ℕ)
    (u : ℝ) (hu : u ∉ Icc (Real.log a) (Real.log b)) : gj φ j u = 0 :=
  euler_eq_zero hs j _ (fun h => hu (mem_log_Icc ha h))

lemma thpar_eq_zero {r : ℝ} (hr : 1 / 4 ≤ r) : thpar r = 0 :=
  Real.sqrt_eq_zero'.mpr (by linarith)

lemma tpar_eq_zero {r : ℝ} (hr : r ≤ 1 / 4) : tpar r = 0 :=
  Real.sqrt_eq_zero'.mpr (by linarith)

lemma kerK_eq_kCosine {r : ℝ} (hr : 1 / 4 ≤ r) (x : ℝ) : kerK r x = kCosine (2 * tpar r) x := by
  unfold kerK kCosine
  rw [integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  simp only [kCosine0, thpar_eq_zero hr, mul_zero, zero_mul, Real.cosh_zero, one_mul, neg_mul]

lemma multOpp_eq {r : ℝ} (hr : 1 / 4 ≤ r) (φ : ℝ → ℂ) :
    multOpp φ r = 2 * kTestIntegral (2 * tpar r) (gj φ 0) := by
  unfold multOpp
  congr 1
  have h := integral_comp_log_Ioi_zero
    (fun u : ℝ => ((kLog (2 * tpar r) u : ℝ) : ℂ) * gj φ 0 u)
  unfold kTestIntegral
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  simp only [kLog, gj, Real.exp_log hx', kerK_eq_kCosine hr, Complex.real_smul, euler_zero]
  push_cast
  ring

lemma op_two_eq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    kTestOperator (kTestOperator f) = fun u =>
      kMode f 2 0 u - 2 * kMode f 1 2 u - 4 * kMode f 1 1 u - 4 * kMode f 1 0 u + kMode f 0 4 u := by
  have hf0 : kMode f 0 0 = f := by rw [kMode_zero]; simp
  have h1 : kTestOperator f = fun u => kMode f 1 0 u - kMode f 0 2 u := by
    have h := kTestOperator_mode hf 0 0
    rw [hf0] at h
    rw [h]; funext u; simp
  rw [h1, kTestOperator_sub (kMode_smooth hf 1 0) (kMode_smooth hf 0 2),
    kTestOperator_mode hf, kTestOperator_mode hf]
  funext u
  push_cast
  ring_nf

def opH (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  kMode f 2 0 u - 2 * kMode f 1 2 u - 4 * kMode f 1 1 u - 4 * kMode f 1 0 u + kMode f 0 4 u

def opH1 (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  4 * kMode f 2 0 u + kMode f 2 1 u - 8 * kMode f 1 0 u - 12 * kMode f 1 1 u - 8 * kMode f 1 2 u -
    2 * kMode f 1 3 u + kMode f 0 5 u

def opH2 (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  16 * kMode f 2 0 u + 8 * kMode f 2 1 u + kMode f 2 2 u - 16 * kMode f 1 0 u -
    32 * kMode f 1 1 u - 28 * kMode f 1 2 u - 12 * kMode f 1 3 u - 2 * kMode f 1 4 u + kMode f 0 6 u

lemma hasDerivAt_opH {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    HasDerivAt (opH f) (opH1 f u) u := by
  have := ((((hasDerivAt_kMode hf 2 0 u).sub ((hasDerivAt_kMode hf 1 2 u).const_mul 2)).sub
    ((hasDerivAt_kMode hf 1 1 u).const_mul 4)).sub ((hasDerivAt_kMode hf 1 0 u).const_mul 4)).add
    (hasDerivAt_kMode hf 0 4 u)
  unfold opH opH1
  convert this using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, Nat.cast_zero]
  ring

lemma hasDerivAt_opH1 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    HasDerivAt (opH1 f) (opH2 f u) u := by
  have := ((((((hasDerivAt_kMode hf 2 0 u).const_mul 4).add (hasDerivAt_kMode hf 2 1 u)).sub
    ((hasDerivAt_kMode hf 1 0 u).const_mul 8)).sub ((hasDerivAt_kMode hf 1 1 u).const_mul 12)).sub
    ((hasDerivAt_kMode hf 1 2 u).const_mul 8)).sub ((hasDerivAt_kMode hf 1 3 u).const_mul 2) |>.add
    (hasDerivAt_kMode hf 0 5 u)
  unfold opH1 opH2
  convert this using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat, Nat.cast_zero]
  ring

section bounds

variable {y0 c1 N : ℝ} {φ : ℝ → ℂ}

lemma testClass_N_nonneg (hφ : TestClass y0 c1 N φ) : 0 ≤ N :=
  (norm_nonneg _).trans (hφ.2.2 0 (by norm_num) y0)

lemma lo_le_hi (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) : y0 / c1 ≤ c1 * y0 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c1 - 1) (by linarith : (0:ℝ) ≤ y0),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ c1 - 1) (by linarith : (0:ℝ) ≤ y0))
      (by linarith : (0:ℝ) ≤ c1)]

lemma log_lo_le_hi (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) : Real.log (y0 / c1) ≤ Real.log (c1 * y0) :=
  Real.log_le_log (by positivity) (lo_le_hi hy0 hc1)

lemma log_hi_sub_lo (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) :
    Real.log (c1 * y0) - Real.log (y0 / c1) = 2 * Real.log c1 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  ring

lemma exp_facts (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) {u : ℝ}
    (hu : u ∈ Icc (Real.log (y0 / c1)) (Real.log (c1 * y0))) :
    Real.exp u ^ 2 ≤ (c1 * y0) ^ 2 ∧ Real.exp (-2 * u) ≤ c1 ^ 2 / y0 ^ 2 ∧
      Real.exp (-2 * u) * Real.exp u ^ 2 = 1 := by
  have hm := exp_mem_Icc (by positivity) (by positivity) hu
  have hX := Real.exp_pos u
  have he : Real.exp (-2 * u) * Real.exp u ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -2 * u + (u + u) = 0 by ring, Real.exp_zero]
  refine ⟨pow_le_pow_left₀ hX.le hm.2 2, ?_, he⟩
  have hlo : (y0 / c1) ^ 2 ≤ Real.exp u ^ 2 := pow_le_pow_left₀ (by positivity) hm.1 2
  have hc : (0 : ℝ) < c1 := by linarith
  rw [div_pow, div_le_iff₀ (by positivity)] at hlo
  rw [le_div_iff₀ (by positivity)]
  have hE := (Real.exp_pos (-2 * u)).le
  nlinarith [mul_le_mul_of_nonneg_left hlo hE]

lemma norm_kMode_le (hφ : TestClass y0 c1 N φ) (k j : ℕ) (hj : j ≤ 6) (u : ℝ) :
    ‖kMode (gj φ 0) k j u‖ ≤ (Real.exp u ^ 2) ^ k * N := by
  rw [kMode_eq_power, iteratedDeriv_gj hφ.1, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos u).le]
  exact mul_le_mul_of_nonneg_left (hφ.2.2 j hj _) (by positivity)

lemma kMode_eq_zero (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (k j : ℕ) (u : ℝ)
    (hu : u ∉ Icc (Real.log (y0 / c1)) (Real.log (c1 * y0))) : kMode (gj φ 0) k j u = 0 := by
  rw [kMode_eq_power, iteratedDeriv_gj hφ.1, gj_eq_zero (by positivity) hφ.2.1 j u hu, mul_zero]

lemma contDiff_f (hφ : TestClass y0 c1 N φ) : ContDiff ℝ ∞ (gj φ 0) := contDiff_gj hφ.1 0

lemma compact_f (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) :
    HasCompactSupport (gj φ 0) :=
  HasCompactSupport.intro isCompact_Icc
    (fun u hu => gj_eq_zero (by positivity : 0 < y0 / c1) hφ.2.1 0 u hu)

lemma A0_f_le (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) :
    A0 (gj φ 0) ≤ N * (2 * Real.log c1) := by
  rw [← log_hi_sub_lo hy0 hc1]
  unfold A0
  apply integral_le_of_supp (log_lo_le_hi hy0 hc1)
  · intro u hu; rw [gj_eq_zero (by positivity) hφ.2.1 0 u hu, norm_zero]
  · intro u _; rw [norm_norm]; exact hφ.2.2 0 (by norm_num) _

lemma A2_f_le (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) :
    A2 (gj φ 0) ≤ 6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) := by
  have hN := testClass_N_nonneg hφ
  have d1 : deriv (gj φ 0) = gj φ 1 := deriv_gj hφ.1 0
  have d2 : deriv (gj φ 1) = gj φ 2 := deriv_gj hφ.1 1
  rw [← log_hi_sub_lo hy0 hc1]
  unfold A2
  rw [d1, d2]
  apply integral_le_of_supp (log_lo_le_hi hy0 hc1)
  · intro u hu
    simp [gj_eq_zero (by positivity : 0 < y0 / c1) hφ.2.1 _ u hu]
  · intro u hu
    obtain ⟨_, he, _⟩ := exp_facts hy0 hc1 hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hb : ‖gj φ 2 u - 3 * gj φ 1 u + 2 * gj φ 0 u‖ ≤ N + 3 * N + 2 * N :=
      norm_add_le_of_le (norm_sub_le_of_le (hφ.2.2 2 (by norm_num) _)
        (norm_ofNat_mul_le 3 (hφ.2.2 1 (by norm_num) _))) (norm_ofNat_mul_le 2 (hφ.2.2 0 (by norm_num) _))
    calc ‖gj φ 2 u - 3 * gj φ 1 u + 2 * gj φ 0 u‖ * Real.exp (-2 * u)
        ≤ (N + 3 * N + 2 * N) * (c1 ^ 2 / y0 ^ 2) :=
          mul_le_mul hb he (Real.exp_pos _).le (by linarith)
      _ = 6 * N * (c1 ^ 2 / y0 ^ 2) := by ring

lemma norm_opH_le (hφ : TestClass y0 c1 N φ) (u : ℝ) :
    ‖opH (gj φ 0) u‖ ≤ (Real.exp u ^ 2) ^ 2 * N + 10 * ((Real.exp u ^ 2) * N) + N := by
  have b := fun k j hj => norm_kMode_le hφ k j hj u
  have h := norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
    (b 2 0 (by norm_num)) (norm_ofNat_mul_le 2 (b 1 2 (by norm_num))))
    (norm_ofNat_mul_le 4 (b 1 1 (by norm_num)))) (norm_ofNat_mul_le 4 (b 1 0 (by norm_num))))
    (b 0 4 (by norm_num))
  unfold opH
  simp only [pow_zero, pow_one, one_mul] at h
  linarith

lemma norm_opH1_le (hφ : TestClass y0 c1 N φ) (u : ℝ) :
    ‖opH1 (gj φ 0) u‖ ≤ 5 * ((Real.exp u ^ 2) ^ 2 * N) + 30 * ((Real.exp u ^ 2) * N) + N := by
  have b := fun k j hj => norm_kMode_le hφ k j hj u
  have h := norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
    (norm_sub_le_of_le (norm_add_le_of_le (norm_ofNat_mul_le 4 (b 2 0 (by norm_num))) (b 2 1 (by norm_num)))
      (norm_ofNat_mul_le 8 (b 1 0 (by norm_num)))) (norm_ofNat_mul_le 12 (b 1 1 (by norm_num))))
    (norm_ofNat_mul_le 8 (b 1 2 (by norm_num)))) (norm_ofNat_mul_le 2 (b 1 3 (by norm_num))))
    (b 0 5 (by norm_num))
  unfold opH1
  simp only [pow_zero, pow_one, one_mul] at h
  linarith

lemma norm_opH2_le (hφ : TestClass y0 c1 N φ) (u : ℝ) :
    ‖opH2 (gj φ 0) u‖ ≤ 25 * ((Real.exp u ^ 2) ^ 2 * N) + 90 * ((Real.exp u ^ 2) * N) + N := by
  have b := fun k j hj => norm_kMode_le hφ k j hj u
  have h := norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
    (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_ofNat_mul_le 16 (b 2 0 (by norm_num))) (norm_ofNat_mul_le 8 (b 2 1 (by norm_num))))
      (b 2 2 (by norm_num))) (norm_ofNat_mul_le 16 (b 1 0 (by norm_num))))
      (norm_ofNat_mul_le 32 (b 1 1 (by norm_num)))) (norm_ofNat_mul_le 28 (b 1 2 (by norm_num))))
    (norm_ofNat_mul_le 12 (b 1 3 (by norm_num)))) (norm_ofNat_mul_le 2 (b 1 4 (by norm_num))))
    (b 0 6 (by norm_num))
  unfold opH2
  simp only [pow_zero, pow_one, one_mul] at h
  linarith

lemma opH_eq_zero (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (u : ℝ)
    (hu : u ∉ Icc (Real.log (y0 / c1)) (Real.log (c1 * y0))) :
    opH (gj φ 0) u = 0 ∧ opH1 (gj φ 0) u = 0 ∧ opH2 (gj φ 0) u = 0 := by
  simp only [opH, opH1, opH2, kMode_eq_zero hy0 hc1 hφ _ _ u hu]
  norm_num

lemma A0_h_le (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) :
    A0 (kTestOperator (kTestOperator (gj φ 0))) ≤ 12 * N * (c1 * y0) ^ 4 * (2 * Real.log c1) := by
  have hN := testClass_N_nonneg hφ
  have hh : kTestOperator (kTestOperator (gj φ 0)) = opH (gj φ 0) := op_two_eq (contDiff_f hφ)
  rw [hh, ← log_hi_sub_lo hy0 hc1]
  unfold A0
  apply integral_le_of_supp (log_lo_le_hi hy0 hc1)
  · intro u hu; rw [(opH_eq_zero hy0 hc1 hφ u hu).1, norm_zero]
  · intro u hu
    obtain ⟨hX, _, _⟩ := exp_facts hy0 hc1 hu
    rw [norm_norm]
    have hQ : 1 ≤ (c1 * y0) ^ 2 := one_le_pow₀ (by nlinarith)
    have hX0 : 0 ≤ Real.exp u ^ 2 := by positivity
    have h1 := norm_opH_le hφ u
    have h2 : (Real.exp u ^ 2) ^ 2 ≤ ((c1 * y0) ^ 2) ^ 2 := pow_le_pow_left₀ hX0 hX 2
    have h3 : Real.exp u ^ 2 ≤ ((c1 * y0) ^ 2) ^ 2 := hX.trans (by nlinarith)
    have h4 : (1 : ℝ) ≤ ((c1 * y0) ^ 2) ^ 2 := one_le_pow₀ hQ
    have e4 : (c1 * y0) ^ 4 = ((c1 * y0) ^ 2) ^ 2 := by ring
    rw [e4]
    nlinarith [mul_le_mul_of_nonneg_right h2 hN, mul_le_mul_of_nonneg_right h3 hN,
      mul_le_mul_of_nonneg_right h4 hN]

lemma A2_h_le (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) :
    A2 (kTestOperator (kTestOperator (gj φ 0))) ≤ 248 * N * (c1 * y0) ^ 2 * (2 * Real.log c1) := by
  have hN := testClass_N_nonneg hφ
  have hf := contDiff_f hφ
  have hh : kTestOperator (kTestOperator (gj φ 0)) = opH (gj φ 0) := op_two_eq hf
  have d1 : deriv (opH (gj φ 0)) = opH1 (gj φ 0) := funext fun u => (hasDerivAt_opH hf u).deriv
  have d2 : deriv (opH1 (gj φ 0)) = opH2 (gj φ 0) := funext fun u => (hasDerivAt_opH1 hf u).deriv
  rw [hh, ← log_hi_sub_lo hy0 hc1]
  unfold A2
  rw [d1, d2]
  apply integral_le_of_supp (log_lo_le_hi hy0 hc1)
  · intro u hu
    obtain ⟨z0, z1, z2⟩ := opH_eq_zero hy0 hc1 hφ u hu
    simp [z0, z1, z2]
  · intro u hu
    obtain ⟨hX, he, hXe⟩ := exp_facts hy0 hc1 hu
    rw [Real.norm_of_nonneg (by positivity)]
    set X := Real.exp u ^ 2 with hXdef
    set e := Real.exp (-2 * u) with hedef
    have hX0 : 0 ≤ X := by positivity
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hb : ‖opH2 (gj φ 0) u - 3 * opH1 (gj φ 0) u + 2 * opH (gj φ 0) u‖ ≤
        (25 * (X ^ 2 * N) + 90 * (X * N) + N) + 3 * (5 * (X ^ 2 * N) + 30 * (X * N) + N) +
          2 * (X ^ 2 * N + 10 * (X * N) + N) :=
      norm_add_le_of_le (norm_sub_le_of_le (norm_opH2_le hφ u)
        (norm_ofNat_mul_le 3 (norm_opH1_le hφ u))) (norm_ofNat_mul_le 2 (norm_opH_le hφ u))
    have hc2 : c1 ^ 2 / y0 ^ 2 ≤ (c1 * y0) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ y0 ^ 2 := one_le_pow₀ hy0
      have : (1 : ℝ) ≤ y0 ^ 2 * y0 ^ 2 := by nlinarith
      nlinarith [sq_nonneg c1]
    have hQ : 1 ≤ (c1 * y0) ^ 2 := one_le_pow₀ (by nlinarith)
    have key : ((25 * (X ^ 2 * N) + 90 * (X * N) + N) + 3 * (5 * (X ^ 2 * N) + 30 * (X * N) + N) +
          2 * (X ^ 2 * N + 10 * (X * N) + N)) * e = N * (42 * X + 200 + 6 * e) := by
      have : X * e = 1 := by rw [mul_comm]; exact hXe
      linear_combination (N * (42 * X + 200)) * this
    calc ‖opH2 (gj φ 0) u - 3 * opH1 (gj φ 0) u + 2 * opH (gj φ 0) u‖ * e
        ≤ ((25 * (X ^ 2 * N) + 90 * (X * N) + N) + 3 * (5 * (X ^ 2 * N) + 30 * (X * N) + N) +
          2 * (X ^ 2 * N + 10 * (X * N) + N)) * e := mul_le_mul_of_nonneg_right hb he0
      _ = N * (42 * X + 200 + 6 * e) := key
      _ ≤ N * (42 * (c1 * y0) ^ 2 + 200 * (c1 * y0) ^ 2 + 6 * (c1 * y0) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hN
          linarith [he.trans hc2]
      _ = 248 * N * (c1 * y0) ^ 2 := by ring

end bounds

section main

variable {y0 c1 N : ℝ} {φ : ℝ → ℂ}

lemma kTI_size (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (y : ℝ) :
    Real.cosh (Real.pi * y / 2) * ‖kTestIntegral y (gj φ 0)‖ ≤
      Real.pi * ((1 + 6 * c1 ^ 2) * (2 * Real.log c1)) * N / y0 := by
  have hN := testClass_N_nonneg hφ
  have hy : 0 < y0 := by linarith
  have hb := cosh_mul_norm_kTestIntegral_le (contDiff_f hφ) (compact_f hy0 hc1 hφ) y
    (by positivity : (0 : ℝ) < 1 / y0)
  have h0 := A0_f_le hy0 hc1 hφ
  have h2 := A2_f_le hy0 hc1 hφ
  refine hb.trans ?_
  rw [one_div_mul_eq_div, div_div_eq_mul_div, div_one]
  have k1 : A0 (gj φ 0) / y0 ≤ N * (2 * Real.log c1) / y0 := div_le_div_of_nonneg_right h0 hy.le
  have k2 : A2 (gj φ 0) * y0 ≤ 6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) * y0 :=
    mul_le_mul_of_nonneg_right h2 hy.le
  have k3 : 6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) * y0 =
      6 * c1 ^ 2 * (2 * Real.log c1) * N / y0 := by
    field_simp
  have k4 : Real.pi * ((1 + 6 * c1 ^ 2) * (2 * Real.log c1)) * N / y0 =
      Real.pi * (N * (2 * Real.log c1) / y0 + 6 * c1 ^ 2 * (2 * Real.log c1) * N / y0) := by ring
  rw [k4]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  linarith

lemma kTI_decay (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (y : ℝ) :
    Real.cosh (Real.pi * y / 2) * (y ^ 4 * ‖kTestIntegral y (gj φ 0)‖) ≤
      Real.pi * (260 * c1 ^ 4 * (2 * Real.log c1)) * N * y0 ^ 3 := by
  have hN := testClass_N_nonneg hφ
  have hy : 0 < y0 := by linarith
  have hL : 0 ≤ Real.log c1 := Real.log_nonneg hc1
  have hf := contDiff_f hφ
  have hc := compact_f hy0 hc1 hφ
  have hf1 := kTestOperator_smooth hf
  have hcc := kTestOperator_compact hc
  have hb := cosh_mul_norm_kTestIntegral_le (kTestOperator_smooth hf1) (kTestOperator_compact hcc) y
    (by positivity : (0 : ℝ) < 1 / y0)
  have eq : kTestIntegral y (kTestOperator (kTestOperator (gj φ 0))) =
      (y : ℂ) ^ 2 * ((y : ℂ) ^ 2 * kTestIntegral y (gj φ 0)) := by
    rw [kTestIntegral_operator hf hc y, kTestIntegral_operator hf1 hcc y]
  have hn : ‖kTestIntegral y (kTestOperator (kTestOperator (gj φ 0)))‖ =
      y ^ 4 * ‖kTestIntegral y (gj φ 0)‖ := by
    rw [eq, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [← hn]
  refine hb.trans ?_
  rw [one_div_mul_eq_div, div_div_eq_mul_div, div_one]
  have h0 := A0_h_le hy0 hc1 hφ
  have h2 := A2_h_le hy0 hc1 hφ
  have k1 : A0 (kTestOperator (kTestOperator (gj φ 0))) / y0 ≤
      12 * N * (c1 * y0) ^ 4 * (2 * Real.log c1) / y0 := div_le_div_of_nonneg_right h0 hy.le
  have k2 : A2 (kTestOperator (kTestOperator (gj φ 0))) * y0 ≤
      248 * N * (c1 * y0) ^ 2 * (2 * Real.log c1) * y0 := mul_le_mul_of_nonneg_right h2 hy.le
  have k3 : 12 * N * (c1 * y0) ^ 4 * (2 * Real.log c1) / y0 =
      12 * c1 ^ 4 * (2 * Real.log c1) * N * y0 ^ 3 := by
    field_simp
  have hc24 : c1 ^ 2 ≤ c1 ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have k4 : 248 * N * (c1 * y0) ^ 2 * (2 * Real.log c1) * y0 ≤
      248 * c1 ^ 4 * (2 * Real.log c1) * N * y0 ^ 3 := by
    have hpos : 0 ≤ 248 * (2 * Real.log c1) * N * y0 ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hc24 hpos
    have e : 248 * N * (c1 * y0) ^ 2 * (2 * Real.log c1) * y0 =
        248 * (2 * Real.log c1) * N * y0 ^ 3 * c1 ^ 2 := by ring
    rw [e]; linarith
  calc Real.pi * (A0 (kTestOperator (kTestOperator (gj φ 0))) / y0 +
        A2 (kTestOperator (kTestOperator (gj φ 0))) * y0)
      ≤ Real.pi * (12 * c1 ^ 4 * (2 * Real.log c1) * N * y0 ^ 3 +
        248 * c1 ^ 4 * (2 * Real.log c1) * N * y0 ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    _ = _ := by ring

lemma thpar_le_half {r : ℝ} (hr : 0 ≤ r) : thpar r ≤ 1 / 2 := by
  unfold thpar
  calc Real.sqrt (1 / 4 - r) ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

lemma kerK_integrand_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (v : ℝ) :
    ‖Real.exp (-(x * Real.cosh v)) * (Real.cosh (2 * thpar r * v) * Real.cos (2 * tpar r * v))‖ ≤
      2 / x * (1 + 4 / (x / 2)) * (1 + v ^ 2)⁻¹ := by
  have hth0 : 0 ≤ thpar r := Real.sqrt_nonneg _
  have hth := thpar_le_half hr
  have hch : Real.cosh (2 * thpar r * v) ≤ Real.cosh v := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * thpar r)]
    nlinarith [abs_nonneg v]
  have hcv := Real.cosh_pos v
  have hs0 : 0 ≤ x / 2 * Real.cosh v := by positivity
  have hss : x / 2 * Real.cosh v * Real.exp (-(x / 2 * Real.cosh v)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (x / 2 * Real.cosh v)
    have h2 : Real.exp (x / 2 * Real.cosh v) * Real.exp (-(x / 2 * Real.cosh v)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(x / 2 * Real.cosh v))]
  have hmaj := exp_cosh_cauchy_majorant (by positivity : 0 < x / 2) v
  have hcos : ‖Real.cos (2 * tpar r * v)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.cosh_pos _).le]
  set E := Real.exp (-(x / 2 * Real.cosh v)) with hE
  have e1 : Real.exp (-(x * Real.cosh v)) = E * E := by
    rw [hE, ← Real.exp_add]; congr 1; ring
  have e2 : E = Real.exp (-(x / 2) * Real.cosh v) := by rw [hE]; congr 1; ring
  have hx2 : 2 / x * (x / 2) = 1 := by field_simp
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  calc Real.exp (-(x * Real.cosh v)) * (Real.cosh (2 * thpar r * v) * ‖Real.cos (2 * tpar r * v)‖)
      ≤ Real.exp (-(x * Real.cosh v)) * (Real.cosh v * 1) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul hch hcos (norm_nonneg _) hcv.le
    _ = 2 / x * (x / 2 * Real.cosh v * E) * E := by
        rw [e1, show 2 / x * (x / 2 * Real.cosh v * E) * E =
          (2 / x * (x / 2)) * (E * E * (Real.cosh v * 1)) by ring, hx2, one_mul]
    _ ≤ 2 / x * 1 * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hss (by positivity)) hE0
    _ ≤ 2 / x * ((1 + 4 / (x / 2)) / (1 + v ^ 2)) := by
        rw [mul_one, e2]; exact mul_le_mul_of_nonneg_left hmaj (by positivity)
    _ = 2 / x * (1 + 4 / (x / 2)) * (1 + v ^ 2)⁻¹ := by ring

lemma abs_kerK_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    |kerK r x| ≤ 2 / x * (1 + 4 / (x / 2)) * Real.pi := by
  have hG : Integrable (fun v : ℝ => 2 / x * (1 + 4 / (x / 2)) * (1 + v ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  unfold kerK
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hG.integrableOn
    (Eventually.of_forall (kerK_integrand_le hr hx))).trans ?_
  refine (setIntegral_le_integral hG (Eventually.of_forall fun v => by positivity)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

lemma norm_multOpp_exc (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) {r : ℝ}
    (hr : 0 ≤ r) : ‖multOpp φ r‖ ≤ 4 * Real.pi * c1 ^ 3 * (1 + 8 * c1) * N / y0 := by
  have hN := testClass_N_nonneg hφ
  have hy : 0 < y0 := by linarith
  have hc : 0 < c1 := by linarith
  have hlo : 0 < y0 / c1 := by positivity
  have hab := lo_le_hi hy0 hc1
  have hpt : ∀ x ∈ Icc (y0 / c1) (c1 * y0), ‖((kerK r x / x : ℝ) : ℂ) * φ x‖ ≤
      2 * Real.pi * (c1 / y0) ^ 2 * (1 + 8 * c1) * N := by
    intro x hx
    have hx0 : 0 < x := hlo.trans_le hx.1
    have hw : 1 / x ≤ c1 / y0 := by
      rw [div_le_div_iff₀ hx0 hy]
      have := hx.1; rw [div_le_iff₀ hc] at this; linarith
    have hw1 : c1 / y0 ≤ c1 := div_le_self hc.le hy0
    have hw0 : 0 ≤ 1 / x := by positivity
    have hk := abs_kerK_le hr hx0
    have e1 : 2 / x * (1 + 4 / (x / 2)) * Real.pi = 2 * Real.pi * (1 / x) * (1 + 8 * (1 / x)) := by
      field_simp; ring
    have hk' : |kerK r x| / x ≤ 2 * Real.pi * (1 / x) ^ 2 * (1 + 8 * (1 / x)) := by
      rw [div_eq_mul_one_div]
      calc |kerK r x| * (1 / x) ≤ (2 * Real.pi * (1 / x) * (1 + 8 * (1 / x))) * (1 / x) :=
            mul_le_mul_of_nonneg_right (hk.trans e1.le) hw0
        _ = _ := by ring
    have hbd : 2 * Real.pi * (1 / x) ^ 2 * (1 + 8 * (1 / x)) ≤
        2 * Real.pi * (c1 / y0) ^ 2 * (1 + 8 * c1) := by
      have h1 : (1 / x) ^ 2 ≤ (c1 / y0) ^ 2 := pow_le_pow_left₀ hw0 hw 2
      have h2 : 1 + 8 * (1 / x) ≤ 1 + 8 * c1 := by linarith [hw.trans hw1]
      have := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    have hφx : ‖φ x‖ ≤ N := hφ.2.2 0 (by norm_num) x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx0]
    exact mul_le_mul (hk'.trans hbd) hφx (norm_nonneg _) (by positivity)
  unfold multOpp
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t := Ioi (0 : ℝ))
    (s := Icc (y0 / c1) (c1 * y0)) measurableSet_Ioi
    (fun x hx => show x ∈ Ioi (0 : ℝ) from hlo.trans_le hx.1) (fun x hx => ?_)]
  · have hfin : volume (Icc (y0 / c1) (c1 * y0)) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hI := norm_setIntegral_le_of_norm_le_const hfin hpt
    rw [Real.volume_real_Icc_of_le hab] at hI
    have hC : 0 ≤ 2 * Real.pi * (c1 / y0) ^ 2 * (1 + 8 * c1) * N := by positivity
    have h3 : 2 * Real.pi * (c1 / y0) ^ 2 * (1 + 8 * c1) * N * (c1 * y0 - y0 / c1) ≤
        2 * Real.pi * (c1 / y0) ^ 2 * (1 + 8 * c1) * N * (c1 * y0) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    have e : 2 * (2 * Real.pi * (c1 / y0) ^ 2 * (1 + 8 * c1) * N * (c1 * y0)) =
        4 * Real.pi * c1 ^ 3 * (1 + 8 * c1) * N / y0 := by
      field_simp
      ring
    linarith
  · have hφ0 : φ x = 0 := by
      by_contra h
      exact hx.2 (hφ.2.1 h)
    rw [hφ0, mul_zero]

end main

end

end BlueMod.FI.Bessel

namespace BlueMod.FI

open Bessel Erdos287.BesselTransform

theorem fiBessel_opp' (c1 : ℝ) (hc1 : 1 ≤ c1) : ∃ K : ℝ, 0 < K ∧
    ∀ (y0 N : ℝ) (φ : ℝ → ℂ), 1 ≤ y0 → TestClass y0 c1 N φ →
      ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp φ r‖ ≤ K * N / y0 * rho y0 r := by
  have hL : 0 ≤ Real.log c1 := Real.log_nonneg hc1
  have hc : 0 < c1 := by linarith
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 2 * (Real.pi * ((1 + 6 * c1 ^ 2) * (2 * Real.log c1))) :=
    ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = Real.pi * (260 * c1 ^ 4 * (2 * Real.log c1)) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K3 : ℝ, K3 = 4 * Real.pi * c1 ^ 3 * (1 + 8 * c1) := ⟨_, rfl⟩
  have hK1' : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2' : 0 ≤ K2 := by rw [hK2]; positivity
  have hK3' : 0 ≤ K3 := by rw [hK3]; positivity
  refine ⟨K1 + K2 + K3 + 1, by linarith, ?_⟩
  intro y0 N φ hy0 hφ r hr
  have hN := testClass_N_nonneg hφ
  have hy : 0 < y0 := by linarith
  rcases lt_or_ge r (1 / 4) with hr4 | hr4
  · have hrho : rho y0 r = 1 := by
      unfold rho wdec
      rw [tpar_eq_zero hr4.le]
      simp [max_eq_left hy.le, hy.ne']
    rw [hrho, mul_one]
    have h := norm_multOpp_exc hy0 hc1 hφ (r := r) (by linarith)
    rw [← hK3] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hy.le)
    exact mul_le_mul_of_nonneg_right (by linarith) hN
  · have ht0 : 0 ≤ tpar r := Real.sqrt_nonneg _
    have hC : 0 < Real.cosh (Real.pi * tpar r) := Real.cosh_pos _
    have hm : ‖multOpp φ r‖ = 2 * ‖kTestIntegral (2 * tpar r) (gj φ 0)‖ := by
      rw [multOpp_eq hr4, norm_mul]; norm_num
    have harg : Real.pi * (2 * tpar r) / 2 = Real.pi * tpar r := by ring
    have hk0 : 0 ≤ ‖kTestIntegral (2 * tpar r) (gj φ 0)‖ := norm_nonneg _
    rcases le_or_gt (tpar r) y0 with hty | hty
    · have hw : rho y0 r = 1 / Real.cosh (Real.pi * tpar r) := by
        unfold rho wdec
        rw [max_eq_left hty, div_self hy.ne', one_pow, mul_one]
      have hs := kTI_size hy0 hc1 hφ (2 * tpar r)
      rw [harg] at hs
      rw [hw, hm, show (K1 + K2 + K3 + 1) * N / y0 * (1 / Real.cosh (Real.pi * tpar r)) =
        ((K1 + K2 + K3 + 1) * N / y0) / Real.cosh (Real.pi * tpar r) by ring, le_div_iff₀ hC]
      have h1 : 2 * ‖kTestIntegral (2 * tpar r) (gj φ 0)‖ * Real.cosh (Real.pi * tpar r) ≤
          K1 * N / y0 := by
        have e : K1 * N / y0 = 2 * (Real.pi * ((1 + 6 * c1 ^ 2) * (2 * Real.log c1)) * N / y0) := by
          rw [hK1]; ring
        rw [e]; linarith
      have h2 : K1 * N / y0 ≤ (K1 + K2 + K3 + 1) * N / y0 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) hy.le
      linarith
    · have hT : 0 < tpar r := hy.trans hty
      have hw : rho y0 r = 1 / Real.cosh (Real.pi * tpar r) * (y0 / tpar r) ^ 3 := by
        unfold rho wdec
        rw [max_eq_right hty.le]
      have hd := kTI_decay hy0 hc1 hφ (2 * tpar r)
      rw [harg, show (2 * tpar r) ^ 4 = 16 * tpar r ^ 4 by ring, ← hK2] at hd
      rw [hw, hm]
      have hgoal : (K1 + K2 + K3 + 1) * N / y0 * (1 / Real.cosh (Real.pi * tpar r) * (y0 / tpar r) ^ 3) =
          ((K1 + K2 + K3 + 1) * N * y0 ^ 2) / (Real.cosh (Real.pi * tpar r) * tpar r ^ 3) := by
        field_simp
      rw [hgoal, le_div_iff₀ (by positivity)]
      have hK2N : 0 ≤ K2 * N * y0 ^ 2 := by positivity
      have s1 : 16 * Real.cosh (Real.pi * tpar r) * tpar r ^ 4 *
          ‖kTestIntegral (2 * tpar r) (gj φ 0)‖ ≤ K2 * N * y0 ^ 2 * tpar r := by
        have := mul_le_mul_of_nonneg_left hty.le hK2N
        nlinarith
      have s2 : 16 * Real.cosh (Real.pi * tpar r) * tpar r ^ 3 *
          ‖kTestIntegral (2 * tpar r) (gj φ 0)‖ ≤ K2 * N * y0 ^ 2 := by
        have h' : tpar r * (16 * Real.cosh (Real.pi * tpar r) * tpar r ^ 3 *
            ‖kTestIntegral (2 * tpar r) (gj φ 0)‖) ≤ tpar r * (K2 * N * y0 ^ 2) := by
          nlinarith
        exact le_of_mul_le_mul_left h' hT
      have s3 : K2 * N * y0 ^ 2 ≤ (K1 + K2 + K3 + 1) * N * y0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) (by positivity)
      have s4 : 0 ≤ Real.cosh (Real.pi * tpar r) * tpar r ^ 3 *
          ‖kTestIntegral (2 * tpar r) (gj φ 0)‖ := by positivity
      nlinarith

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/BesselHol.lean (this project)
section
namespace BlueMod.FI.BesselHol

noncomputable section

open MeasureTheory Set Filter BlueMod.FI BlueMod.FI.Bessel
open scoped Topology ContDiff

def wS (θ : ℝ) : ℂ := -(Complex.I * (Real.sin θ : ℂ))

lemma wS_re (θ : ℝ) : (wS θ).re = 0 := by
  simp [wS]

lemma wS_sq (θ : ℝ) : ‖wS θ‖ ^ 2 = Real.sin θ ^ 2 := by
  rw [wS, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma norm_lapL_le_cauchy {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {w : ℂ} (hw : 0 ≤ w.re) {s : ℝ} (hs : s ^ 2 ≤ ‖w‖ ^ 2) {lam : ℝ} (hlam : 0 < lam) :
    ‖lapL f w‖ ≤ 2 * (A0 f * lam ^ 2 + A2 f) / (lam ^ 2 + s ^ 2) := by
  have hA0 : 0 ≤ A0 f := A0_nonneg f
  have hA2 : 0 ≤ A2 f := A2_nonneg f
  have hden : 0 < lam ^ 2 + s ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  rcases le_total (s ^ 2) (lam ^ 2) with hv | hv
  · have h := norm_lapL_le_A0 hf.continuous hc hw
    nlinarith [norm_nonneg (lapL f w)]
  · have hv0 : 0 < s ^ 2 := lt_of_lt_of_le (by positivity) hv
    have hwpos : 0 < ‖w‖ ^ 2 := lt_of_lt_of_le hv0 hs
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hwpos; norm_num at hwpos
    have h := norm_lapL_le_A2 hf hc hw hw0
    have h' : ‖lapL f w‖ * ‖w‖ ^ 2 ≤ A2 f := by rwa [le_div_iff₀ hwpos] at h
    have h'' : ‖lapL f w‖ * s ^ 2 ≤ A2 f :=
      le_trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) h'
    nlinarith [norm_nonneg (lapL f w)]

lemma sq_le_jordan {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x ^ 2 ≤ Real.pi ^ 2 / 4 * Real.sin x ^ 2 := by
  have h := Real.mul_le_sin hx0 hx1
  have hp := Real.pi_pos
  have h0 : 0 ≤ 2 / Real.pi * x := by positivity
  have h2 : (2 / Real.pi * x) ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ h0 h 2
  have e : x ^ 2 = Real.pi ^ 2 / 4 * (2 / Real.pi * x) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma inv_le_of_sq_le {lam s d : ℝ} (hlam : 0 < lam) (h : d ^ 2 ≤ Real.pi ^ 2 / 4 * s ^ 2) :
    1 / (lam ^ 2 + s ^ 2) ≤ Real.pi ^ 2 / 4 * (1 / ((Real.pi * lam / 2) ^ 2 + d ^ 2)) := by
  have hp := Real.pi_pos
  have h1 : 0 < lam ^ 2 + s ^ 2 := by positivity
  have h2 : 0 < (Real.pi * lam / 2) ^ 2 + d ^ 2 := by positivity
  rw [mul_one_div, div_le_div_iff₀ h1 h2]
  have e : (Real.pi * lam / 2) ^ 2 = Real.pi ^ 2 / 4 * lam ^ 2 := by ring
  rw [e]
  nlinarith

def tri (mu θ : ℝ) : ℝ :=
  1 / (mu ^ 2 + (θ + Real.pi) ^ 2) + 1 / (mu ^ 2 + θ ^ 2) + 1 / (mu ^ 2 + (θ - Real.pi) ^ 2)

lemma tri_nonneg (mu θ : ℝ) : 0 ≤ tri mu θ := by
  unfold tri; positivity

lemma inv_sin_sq_le {lam θ : ℝ} (hlam : 0 < lam) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    1 / (lam ^ 2 + Real.sin θ ^ 2) ≤ Real.pi ^ 2 / 4 * tri (Real.pi * lam / 2) θ := by
  have hp := Real.pi_pos
  set mu := Real.pi * lam / 2 with hmu
  have t1 : 0 ≤ 1 / (mu ^ 2 + (θ + Real.pi) ^ 2) := by positivity
  have t2 : 0 ≤ 1 / (mu ^ 2 + θ ^ 2) := by positivity
  have t3 : 0 ≤ 1 / (mu ^ 2 + (θ - Real.pi) ^ 2) := by positivity
  have hq : 0 ≤ Real.pi ^ 2 / 4 := by positivity
  unfold tri
  rcases le_total 0 θ with h0 | h0
  · rcases le_total θ (Real.pi / 2) with h1 | h1
    · have h := inv_le_of_sq_le hlam (sq_le_jordan h0 h1)
      calc _ ≤ Real.pi ^ 2 / 4 * (1 / (mu ^ 2 + θ ^ 2)) := h
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hq
    · have hj := sq_le_jordan (x := Real.pi - θ) (by linarith [hθ.2]) (by linarith)
      rw [Real.sin_pi_sub, show (Real.pi - θ) ^ 2 = (θ - Real.pi) ^ 2 by ring] at hj
      have h := inv_le_of_sq_le hlam hj
      calc _ ≤ Real.pi ^ 2 / 4 * (1 / (mu ^ 2 + (θ - Real.pi) ^ 2)) := h
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hq
  · rcases le_total (-(Real.pi / 2)) θ with h1 | h1
    · have hj := sq_le_jordan (x := -θ) (by linarith) (by linarith)
      rw [Real.sin_neg, neg_sq, neg_sq] at hj
      have h := inv_le_of_sq_le hlam hj
      calc _ ≤ Real.pi ^ 2 / 4 * (1 / (mu ^ 2 + θ ^ 2)) := h
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hq
    · have hj := sq_le_jordan (x := θ + Real.pi) (by linarith [hθ.1]) (by linarith)
      rw [Real.sin_add_pi, neg_sq] at hj
      have h := inv_le_of_sq_le hlam hj
      calc _ ≤ Real.pi ^ 2 / 4 * (1 / (mu ^ 2 + (θ + Real.pi) ^ 2)) := h
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hq

lemma integrable_tri {mu : ℝ} (hmu : 0 < mu) : Integrable (tri mu) := by
  have h := Bessel.integrable_inv_sq_add_sq hmu
  exact ((h.comp_add_right Real.pi).add h).add (h.comp_sub_right Real.pi)

lemma integral_tri {mu : ℝ} (hmu : 0 < mu) : ∫ θ, tri mu θ = 3 * Real.pi / mu := by
  have h := Bessel.integrable_inv_sq_add_sq hmu
  have h1 := h.comp_add_right Real.pi
  have h3 := h.comp_sub_right Real.pi
  have h12 : Integrable (fun θ : ℝ => 1 / (mu ^ 2 + (θ + Real.pi) ^ 2) + 1 / (mu ^ 2 + θ ^ 2)) :=
    h1.add h
  unfold tri
  rw [integral_add h12 h3, integral_add h1 h]
  have e1 : ∫ θ : ℝ, 1 / (mu ^ 2 + (θ + Real.pi) ^ 2) = Real.pi / mu :=
    (integral_add_right_eq_self (fun v : ℝ => 1 / (mu ^ 2 + v ^ 2)) Real.pi).trans
      (Bessel.integral_inv_sq_add_sq hmu)
  have e3 : ∫ θ : ℝ, 1 / (mu ^ 2 + (θ - Real.pi) ^ 2) = Real.pi / mu :=
    (integral_sub_right_eq_self (fun v : ℝ => 1 / (mu ^ 2 + v ^ 2)) Real.pi).trans
      (Bessel.integral_inv_sq_add_sq hmu)
  rw [e1, e3, Bessel.integral_inv_sq_add_sq hmu]
  ring

lemma norm_cexp_I_mul_real (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

lemma integral_besselJ_exp_eq (m : ℕ) {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ u, Complex.besselJ (m : ℂ) (Real.exp u : ℂ) * f u =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Ioc (-Real.pi) Real.pi,
        Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) * lapL f (wS θ) := by
  let F : ℝ → ℝ → ℂ := fun u θ => Complex.exp (Complex.I * ((Real.exp u : ℂ) * (Real.sin θ : ℂ) -
    (m : ℂ) * (θ : ℂ))) * f u
  have hFc : Continuous (Function.uncurry F) := by
    show Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * ((Real.exp p.1 : ℂ) *
      (Real.sin p.2 : ℂ) - (m : ℂ) * (p.2 : ℂ))) * f p.1)
    have hf1 : Continuous (fun p : ℝ × ℝ => f p.1) := hf.comp continuous_fst
    fun_prop
  have hint : Integrable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    have hm : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * (1 : ℝ))
        (volume.prod (volume.restrict (Ioc (-Real.pi) Real.pi))) :=
      (hf.norm.integrable_of_hasCompactSupport hc.norm).mul_prod (integrable_const 1)
    refine hm.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖Complex.exp (Complex.I * ((Real.exp p.1 : ℂ) * (Real.sin p.2 : ℂ) -
      (m : ℂ) * (p.2 : ℂ))) * f p.1‖ ≤ ‖f p.1‖ * 1
    have e : Complex.I * ((Real.exp p.1 : ℂ) * (Real.sin p.2 : ℂ) - (m : ℂ) * (p.2 : ℂ)) =
        Complex.I * ((Real.exp p.1 * Real.sin p.2 - m * p.2 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, e, norm_cexp_I_mul_real, one_mul, mul_one]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  calc ∫ u, Complex.besselJ (m : ℂ) (Real.exp u : ℂ) * f u
      = ∫ u, (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Ioc (-Real.pi) Real.pi, F u θ := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        have h := PLBessel.besselJ_int_eq_integral (m : ℤ) (Real.exp u : ℂ)
        simp only [Int.cast_natCast] at h
        rw [h, intervalIntegral.integral_of_le hpi, mul_assoc, ← integral_mul_const]
    _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ u, ∫ θ in Ioc (-Real.pi) Real.pi, F u θ := integral_const_mul _ _
    _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Ioc (-Real.pi) Real.pi, ∫ u, F u θ := by
        rw [integral_integral_swap hint]
    _ = _ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        show ∫ u, F u θ = Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) * lapL f (wS θ)
        unfold lapL
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have e : Complex.exp (Complex.I * ((Real.exp u : ℂ) * (Real.sin θ : ℂ) - (m : ℂ) * (θ : ℂ))) =
            Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) *
              Complex.exp (-((Real.exp u : ℂ) * wS θ)) := by
          rw [← Complex.exp_add]; congr 1; simp only [wS]; ring
        simp only [F, expK, e]
        ring

lemma norm_two_pi_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

theorem norm_integral_besselJ_le (m : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖∫ u, Complex.besselJ (m : ℂ) (Real.exp u : ℂ) * f u‖ ≤
      3 * Real.pi / 2 * (lam * A0 f + A2 f / lam) := by
  rw [integral_besselJ_exp_eq m hf.continuous hc]
  have hp := Real.pi_pos
  have hA0 : 0 ≤ A0 f := A0_nonneg f
  have hA2 : 0 ≤ A2 f := A2_nonneg f
  have hC : 0 ≤ 2 * (A0 f * lam ^ 2 + A2 f) := by positivity
  have hmu : 0 < Real.pi * lam / 2 := by positivity
  have hDint : Integrable (fun θ => 2 * (A0 f * lam ^ 2 + A2 f) *
      (Real.pi ^ 2 / 4 * tri (Real.pi * lam / 2) θ)) :=
    ((integrable_tri hmu).const_mul _).const_mul _
  have hbound : ‖∫ θ in Ioc (-Real.pi) Real.pi,
      Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) * lapL f (wS θ)‖ ≤
      ∫ θ in Ioc (-Real.pi) Real.pi, 2 * (A0 f * lam ^ 2 + A2 f) *
        (Real.pi ^ 2 / 4 * tri (Real.pi * lam / 2) θ) := by
    apply norm_integral_le_of_norm_le hDint.integrableOn
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall (fun θ hθ => ?_)
    have e : -(Complex.I * (m : ℂ) * (θ : ℂ)) = Complex.I * ((-(m * θ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, e, norm_cexp_I_mul_real, one_mul]
    have h1 := norm_lapL_le_cauchy hf hc (le_of_eq (wS_re θ).symm) (wS_sq θ).ge hlam
    have h2 := inv_sin_sq_le hlam ⟨hθ.1.le, hθ.2⟩
    calc ‖lapL f (wS θ)‖ ≤ 2 * (A0 f * lam ^ 2 + A2 f) / (lam ^ 2 + Real.sin θ ^ 2) := h1
      _ = 2 * (A0 f * lam ^ 2 + A2 f) * (1 / (lam ^ 2 + Real.sin θ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC
  have hle : (∫ θ in Ioc (-Real.pi) Real.pi, 2 * (A0 f * lam ^ 2 + A2 f) *
        (Real.pi ^ 2 / 4 * tri (Real.pi * lam / 2) θ)) ≤
      ∫ θ, 2 * (A0 f * lam ^ 2 + A2 f) * (Real.pi ^ 2 / 4 * tri (Real.pi * lam / 2) θ) :=
    setIntegral_le_integral hDint (Eventually.of_forall fun θ => by
      have := tri_nonneg (Real.pi * lam / 2) θ
      positivity)
  have hval : (∫ θ, 2 * (A0 f * lam ^ 2 + A2 f) * (Real.pi ^ 2 / 4 * tri (Real.pi * lam / 2) θ)) =
      2 * (A0 f * lam ^ 2 + A2 f) * (Real.pi ^ 2 / 4 * (3 * Real.pi / (Real.pi * lam / 2))) := by
    rw [integral_const_mul, integral_const_mul, integral_tri hmu]
  rw [norm_mul, norm_two_pi_inv]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in Ioc (-Real.pi) Real.pi,
        Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ))) * lapL f (wS θ)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (A0 f * lam ^ 2 + A2 f) *
          (Real.pi ^ 2 / 4 * (3 * Real.pi / (Real.pi * lam / 2)))) := by
        rw [← hval]
        exact mul_le_mul_of_nonneg_left (hbound.trans hle) (by positivity)
    _ = 3 * Real.pi / 2 * (lam * A0 f + A2 f / lam) := by
        field_simp
        ring

lemma norm_besselJ_le_decay {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (k : ℝ) / 8) :
    ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) (x : ℂ)‖ ≤ 144 / (k : ℝ) ^ 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hK : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast at hx ⊢
  have h1 := PLBessel.norm_besselJ_natCast_le n (x : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hx0] at h1

  have ha : (x / 2) ^ n / (n.factorial : ℝ) ≤ (1 / 4) ^ n * Real.exp (((n : ℝ) + 1) / 4) := by
    have h := Real.pow_div_factorial_le_exp (x := 2 * x) (by positivity) n
    have e : (x / 2) ^ n / (n.factorial : ℝ) = (1 / 4) ^ n * ((2 * x) ^ n / (n.factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow]; congr 2; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact h.trans (Real.exp_le_exp.mpr (by linarith))
  have hb : Real.exp ((x / 2) ^ 2 / ((n : ℝ) + 1)) ≤ Real.exp (((n : ℝ) + 1) / 4) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hK]
    have hxK : x ≤ (n : ℝ) + 1 := by linarith
    nlinarith
  have hJ : ‖Complex.besselJ (n : ℂ) (x : ℂ)‖ ≤
      (1 / 4) ^ n * Real.exp (((n : ℝ) + 1) / 2) := by
    refine h1.trans ?_
    calc (x / 2) ^ n / (n.factorial : ℝ) * Real.exp ((x / 2) ^ 2 / ((n : ℝ) + 1))
        ≤ ((1 / 4) ^ n * Real.exp (((n : ℝ) + 1) / 4)) * Real.exp (((n : ℝ) + 1) / 4) :=
          mul_le_mul ha hb (by positivity) (by positivity)
      _ = (1 / 4) ^ n * Real.exp (((n : ℝ) + 1) / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hK3 : ((n : ℝ) + 1) ^ 3 ≤ 48 * Real.exp (((n : ℝ) + 1) / 2) := by
    have h := Real.pow_div_factorial_le_exp (x := ((n : ℝ) + 1) / 2) (by positivity) 3
    have e : (((n : ℝ) + 1) / 2) ^ 3 / ((3 : ℕ).factorial : ℝ) = ((n : ℝ) + 1) ^ 3 / 48 := by
      norm_num [Nat.factorial]; ring
    rw [e] at h
    linarith
  have hE : Real.exp (((n : ℝ) + 1) / 2) * Real.exp (((n : ℝ) + 1) / 2) =
      Real.exp 1 * Real.exp 1 ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hpow : (1 / 4 : ℝ) ^ n * Real.exp 1 ^ n ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc ‖Complex.besselJ (n : ℂ) (x : ℂ)‖ * ((n : ℝ) + 1) ^ 3
      ≤ ((1 / 4) ^ n * Real.exp (((n : ℝ) + 1) / 2)) * (48 * Real.exp (((n : ℝ) + 1) / 2)) :=
        mul_le_mul hJ hK3 (by positivity) (by positivity)
    _ = 48 * Real.exp 1 * ((1 / 4 : ℝ) ^ n * Real.exp 1 ^ n) := by
        rw [show (1 / 4 : ℝ) ^ n * Real.exp (((n : ℝ) + 1) / 2) *
            (48 * Real.exp (((n : ℝ) + 1) / 2)) =
            48 * (1 / 4 : ℝ) ^ n * (Real.exp (((n : ℝ) + 1) / 2) *
              Real.exp (((n : ℝ) + 1) / 2)) by ring, hE]
        ring
    _ ≤ 48 * 3 * 1 := by
        apply mul_le_mul (by linarith) hpow (by positivity) (by norm_num)
    _ = 144 := by norm_num

lemma multHol_eq (φ : ℝ → ℂ) (k : ℕ) :
    multHol φ k = ∫ u, Complex.besselJ ((k - 1 : ℕ) : ℂ) (Real.exp u : ℂ) * gj φ 0 u := by
  unfold multHol
  have h := integral_comp_log_Ioi_zero
    (fun u : ℝ => Complex.besselJ ((k - 1 : ℕ) : ℂ) (Real.exp u : ℂ) * gj φ 0 u)
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  simp only [gj, Real.exp_log hx', Complex.real_smul, euler_zero]
  push_cast
  rw [div_eq_mul_inv]
  ring

section main

variable {y0 c1 N : ℝ} {φ : ℝ → ℂ}

lemma multHol_size (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (k : ℕ) :
    ‖multHol φ k‖ ≤ 3 * Real.pi / 2 * (2 + 12 * c1 ^ 2) * Real.log c1 * N / y0 := by
  have hy : 0 < y0 := by linarith
  have hp := Real.pi_pos
  have hA0 := A0_f_le hy0 hc1 hφ
  have hA2 := A2_f_le hy0 hc1 hφ
  rw [multHol_eq]
  refine (norm_integral_besselJ_le (k - 1) (contDiff_f hφ) (compact_f hy0 hc1 hφ)
    (lam := 1 / y0) (by positivity)).trans ?_
  have e1 : 1 / y0 * A0 (gj φ 0) ≤ 1 / y0 * (N * (2 * Real.log c1)) :=
    mul_le_mul_of_nonneg_left hA0 (by positivity)
  have e2 : A2 (gj φ 0) / (1 / y0) ≤ 6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) / (1 / y0) :=
    div_le_div_of_nonneg_right hA2 (by positivity)
  have e3 : 1 / y0 * (N * (2 * Real.log c1)) +
      6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) / (1 / y0) =
      (2 + 12 * c1 ^ 2) * Real.log c1 * N / y0 := by
    field_simp
    ring
  have h : 1 / y0 * A0 (gj φ 0) + A2 (gj φ 0) / (1 / y0) ≤
      (2 + 12 * c1 ^ 2) * Real.log c1 * N / y0 := by linarith
  calc 3 * Real.pi / 2 * (1 / y0 * A0 (gj φ 0) + A2 (gj φ 0) / (1 / y0))
      ≤ 3 * Real.pi / 2 * ((2 + 12 * c1 ^ 2) * Real.log c1 * N / y0) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma multHol_decay (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) {k : ℕ} (hk : 2 ≤ k)
    (hky : 8 * c1 * y0 ≤ k) :
    ‖multHol φ k‖ ≤ 144 / (k : ℝ) ^ 3 * N * (2 * Real.log c1) := by
  have hN := testClass_N_nonneg hφ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [multHol_eq, ← log_hi_sub_lo hy0 hc1]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_le_of_supp (log_lo_le_hi hy0 hc1)
  · intro u hu
    rw [gj_eq_zero (by positivity : 0 < y0 / c1) hφ.2.1 0 u hu, mul_zero, norm_zero]
  · intro u hu
    have hm := exp_mem_Icc (by positivity) (by positivity) hu
    have hxk : Real.exp u ≤ (k : ℝ) / 8 := by
      have := hm.2; linarith
    rw [norm_norm, norm_mul]
    have hJ := norm_besselJ_le_decay hk (Real.exp_pos u).le hxk
    have hf : ‖gj φ 0 u‖ ≤ N := hφ.2.2 0 (by norm_num) _
    calc ‖Complex.besselJ ((k - 1 : ℕ) : ℂ) (Real.exp u : ℂ)‖ * ‖gj φ 0 u‖
        ≤ 144 / (k : ℝ) ^ 3 * N := mul_le_mul hJ hf (norm_nonneg _) (by positivity)

end main

end

end BlueMod.FI.BesselHol

namespace BlueMod.FI

open BesselHol

theorem fiBessel_hol' (c1 : ℝ) (hc1 : 1 ≤ c1) : ∃ K : ℝ, 0 < K ∧
    ∀ (y0 N : ℝ) (φ : ℝ → ℂ), 1 ≤ y0 → TestClass y0 c1 N φ →
      ∀ k : ℕ, 2 ≤ k → ‖multHol φ k‖ ≤ K * N / y0 * wdec y0 k := by
  have hL : 0 ≤ Real.log c1 := Real.log_nonneg hc1
  have hc : 0 < c1 := by linarith
  have hp := Real.pi_pos
  have hS : 0 ≤ 3 * Real.pi / 2 * (2 + 12 * c1 ^ 2) * Real.log c1 := by positivity
  refine ⟨3 * Real.pi / 2 * (2 + 12 * c1 ^ 2) * Real.log c1 * (8 * c1) ^ 3 +
    288 * Real.log c1 + 1, by positivity, ?_⟩
  intro y0 N φ hy0 hφ k hk
  have hN := Bessel.testClass_N_nonneg hφ
  have hy : 0 < y0 := by linarith
  set S := 3 * Real.pi / 2 * (2 + 12 * c1 ^ 2) * Real.log c1 with hSdef
  set K := S * (8 * c1) ^ 3 + 288 * Real.log c1 + 1 with hKdef
  have hK0 : 0 ≤ K := by positivity
  by_cases hky : 8 * c1 * y0 ≤ (k : ℝ)
  · have hd := multHol_decay hy0 hc1 hφ hk hky
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hyk : y0 ≤ (k : ℝ) := by nlinarith
    have hw : wdec y0 k = (y0 / k) ^ 3 := by
      unfold wdec; rw [max_eq_right hyk]
    rw [hw]
    have e : K * N / y0 * (y0 / k) ^ 3 = K * N * y0 ^ 2 / (k : ℝ) ^ 3 := by
      field_simp
    rw [e]
    have hy2 : 1 ≤ y0 ^ 2 := by nlinarith
    have h288 : 288 * Real.log c1 ≤ K := by
      have : 0 ≤ S * (8 * c1) ^ 3 := by positivity
      linarith
    calc ‖multHol φ k‖ ≤ 144 / (k : ℝ) ^ 3 * N * (2 * Real.log c1) := hd
      _ = 288 * Real.log c1 * N / (k : ℝ) ^ 3 := by ring
      _ ≤ K * N * y0 ^ 2 / (k : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc 288 * Real.log c1 * N ≤ K * N := mul_le_mul_of_nonneg_right h288 hN
          _ ≤ K * N * y0 ^ 2 := le_mul_of_one_le_right (by positivity) hy2
  · push Not at hky
    have hs := multHol_size hy0 hc1 hφ k
    have hmax : max y0 (k : ℝ) ≤ 8 * c1 * y0 := max_le (by nlinarith) hky.le
    have hmpos : 0 < max y0 (k : ℝ) := lt_of_lt_of_le hy (le_max_left _ _)
    have hw : 1 / (8 * c1) ^ 3 ≤ wdec y0 k := by
      unfold wdec
      have h1 : 1 / (8 * c1) ≤ y0 / max y0 (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hmpos]
        linarith
      calc 1 / (8 * c1) ^ 3 = (1 / (8 * c1)) ^ 3 := by rw [one_div_pow]
        _ ≤ (y0 / max y0 (k : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    calc ‖multHol φ k‖ ≤ S * N / y0 := hs
      _ = S * (8 * c1) ^ 3 * N / y0 * (1 / (8 * c1) ^ 3) := by
        field_simp
      _ ≤ K * N / y0 * wdec y0 k := by
        apply mul_le_mul _ hw (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ hy.le
        apply mul_le_mul_of_nonneg_right _ hN
        linarith

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/BesselSameRep.lean (this project)
section
namespace BlueMod.FI.Bessel

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselTransform
open scoped Topology ContDiff

def Fe (g : ℝ → ℂ) (ε v : ℝ) : ℂ :=
  lapL g (((ε : ℂ) + Complex.I) * (Real.cosh v : ℂ)) +
    lapL g (((ε : ℂ) - Complex.I) * (Real.cosh v : ℂ))

lemma sq_le_sinh_sq (x : ℝ) : x ^ 2 ≤ Real.sinh x ^ 2 := by
  have h1 : |x| ≤ |Real.sinh x| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg x)
  rw [← sq_abs x, ← sq_abs (Real.sinh x)]; exact pow_le_pow_left₀ (abs_nonneg x) h1 2

lemma one_add_sq_le_cosh_sq (v : ℝ) : 1 + v ^ 2 ≤ Real.cosh v ^ 2 := by
  have h2 := sq_le_sinh_sq v
  rw [Real.cosh_sq]; linarith

lemma one_add_sq_le_two_cosh (v : ℝ) : 1 + v ^ 2 ≤ 2 * Real.cosh v := by
  have h := Real.cosh_two_mul (v / 2)
  rw [show 2 * (v / 2) = v by ring] at h
  have h2 := sq_le_sinh_sq (v / 2)
  have h3 := Real.cosh_sq (v / 2)
  have h4 : (v / 2) ^ 2 = v ^ 2 / 4 := by ring
  linarith

lemma inv_cosh_sq_le (v : ℝ) : 1 / Real.cosh v ^ 2 ≤ (1 + v ^ 2)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (by positivity) (one_add_sq_le_cosh_sq v)

lemma inv_cosh_le (v : ℝ) : 1 / Real.cosh v ≤ 2 * (1 + v ^ 2)⁻¹ := by
  have hc := Real.cosh_pos v
  have h := one_div_le_one_div_of_le (by positivity) (one_add_sq_le_two_cosh v)
  have e : 1 / Real.cosh v = 2 * (1 / (2 * Real.cosh v)) := by
    field_simp
  rw [e, ← one_div]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma norm_shift_I_ge (ε : ℝ) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) :
    1 ≤ ‖(ε : ℂ) + s‖ := by
  have h := Complex.abs_im_le_norm ((ε : ℂ) + s)
  have him : |((ε : ℂ) + s).im| = 1 := by
    rcases hs with rfl | rfl
    · rw [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, abs_one]
    · rw [Complex.add_im, Complex.ofReal_im, Complex.neg_im, Complex.I_im, zero_add, abs_neg, abs_one]
  linarith

lemma re_shift_mul_cosh_nonneg {ε : ℝ} (hε : 0 ≤ ε) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I)
    (v : ℝ) : 0 ≤ (((ε : ℂ) + s) * (Real.cosh v : ℂ)).re := by
  have hre : ((ε : ℂ) + s).re = ε := by
    rcases hs with rfl | rfl
    · rw [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
    · rw [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.I_re, neg_zero, add_zero]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre]
  exact mul_nonneg hε (Real.cosh_pos v).le

lemma norm_lapL_shift_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {ε : ℝ}
    (hε : 0 ≤ ε) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) (v : ℝ) :
    ‖lapL g (((ε : ℂ) + s) * (Real.cosh v : ℂ))‖ ≤ A2 g / Real.cosh v ^ 2 := by
  have hcv := Real.cosh_pos v
  have hn := norm_shift_I_ge ε s hs
  have hre := re_shift_mul_cosh_nonneg hε s hs v
  have hw0 : ((ε : ℂ) + s) * (Real.cosh v : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · intro h; rw [h, norm_zero] at hn; linarith
    · exact Complex.ofReal_ne_zero.mpr hcv.ne'
  have hnorm : Real.cosh v ≤ ‖((ε : ℂ) + s) * (Real.cosh v : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcv.le]
    nlinarith
  calc ‖lapL g (((ε : ℂ) + s) * (Real.cosh v : ℂ))‖
      ≤ A2 g / ‖((ε : ℂ) + s) * (Real.cosh v : ℂ)‖ ^ 2 := norm_lapL_le_A2 hg hc hre hw0
    _ ≤ A2 g / Real.cosh v ^ 2 :=
        div_le_div_of_nonneg_left (A2_nonneg g) (by positivity)
          (pow_le_pow_left₀ hcv.le hnorm 2)

lemma norm_Fe_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {ε : ℝ}
    (hε : 0 ≤ ε) (v : ℝ) : ‖Fe g ε v‖ ≤ 2 * A2 g / Real.cosh v ^ 2 := by
  unfold Fe
  have h1 := norm_lapL_shift_le hg hc hε Complex.I (Or.inl rfl) v
  have h2 := norm_lapL_shift_le hg hc hε (-Complex.I) (Or.inr rfl) v
  rw [← sub_eq_add_neg] at h2
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ A2 g / Real.cosh v ^ 2 + A2 g / Real.cosh v ^ 2 := add_le_add h1 h2
    _ = _ := by ring

lemma norm_Fe_le' {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {ε : ℝ}
    (hε : 0 ≤ ε) (v : ℝ) : ‖Fe g ε v‖ ≤ 2 * A2 g * (1 + v ^ 2)⁻¹ := by
  have h := norm_Fe_le hg hc hε v
  have h2 := inv_cosh_sq_le v
  calc ‖Fe g ε v‖ ≤ 2 * A2 g / Real.cosh v ^ 2 := h
    _ = 2 * A2 g * (1 / Real.cosh v ^ 2) := by ring
    _ ≤ 2 * A2 g * (1 + v ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h2 (by have := A2_nonneg g; positivity)

lemma continuousOn_lapL {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ContinuousOn (lapL g) {w : ℂ | 0 ≤ w.re} := by
  unfold lapL
  apply continuousOn_of_dominated (bound := fun u => ‖g u‖)
  · intro w _
    exact (hg.mul (continuous_expK w)).aestronglyMeasurable
  · intro w hw
    exact Eventually.of_forall (fun u => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_expK_le_one hw u))
  · exact hg.norm.integrable_of_hasCompactSupport hc.norm
  · exact Eventually.of_forall (fun u => by
      apply Continuous.continuousOn
      unfold expK
      fun_prop)

lemma continuousWithinAt_Fe {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) (v : ℝ) :
    ContinuousWithinAt (fun ε : ℝ => Fe g ε v) (Ici 0) 0 := by
  have hcv := (Real.cosh_pos v).le
  have hmaps : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I →
      MapsTo (fun ε : ℝ => ((ε : ℂ) + s) * (Real.cosh v : ℂ)) (Ici 0) {w : ℂ | 0 ≤ w.re} := by
    intro s hs ε hε
    exact re_shift_mul_cosh_nonneg hε s hs v
  have hgen : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I →
      ContinuousWithinAt (fun ε : ℝ => lapL g (((ε : ℂ) + s) * (Real.cosh v : ℂ))) (Ici 0) 0 := by
    intro s hs
    have hc' : Continuous (fun ε : ℝ => ((ε : ℂ) + s) * (Real.cosh v : ℂ)) :=
      (Complex.continuous_ofReal.add continuous_const).mul continuous_const
    have h0 := hmaps s hs (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    have hL := continuousOn_lapL hg hc _ h0
    exact ContinuousWithinAt.comp (f := fun ε : ℝ => ((ε : ℂ) + s) * (Real.cosh v : ℂ)) (x := 0)
      hL hc'.continuousWithinAt (hmaps s hs)
  have hp := hgen _ (Or.inl rfl)
  have hm := hgen _ (Or.inr rfl)
  unfold Fe
  simp only [sub_eq_add_neg]
  exact hp.add hm

lemma Fe_neg (g : ℝ → ℂ) (ε v : ℝ) : Fe g ε (-v) = Fe g ε v := by
  simp only [Fe, Real.cosh_neg]

open Erdos287.KuznetsovRadial in

def abelAvg (f : ℝ → ℂ) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, nAtiveKBoundaryKernel ν (ε, u) * f u

open Erdos287.KuznetsovRadial in
lemma continuousAt_abelAvg {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (ν : ℂ) :
    ContinuousAt (abelAvg f ν) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hc |>.exists_bound_of_continuousOn
    (continuous_nAtiveKBoundaryKernel ν).continuousOn
  unfold abelAvg
  apply continuousAt_of_dominated (bound := fun u : ℝ => C * ‖f u‖)
  · exact Eventually.of_forall (fun ε =>
      (((continuous_nAtiveKBoundaryKernel ν).comp (continuous_const.prodMk continuous_id)).mul
        hf).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Icc (-1 : ℝ) 1 from
      Icc_mem_nhds (by norm_num) (by norm_num)] with ε hε
    apply Eventually.of_forall
    intro u
    by_cases hu : f u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (ε, u) ⟨hε, subset_tsupport _ hu⟩) (norm_nonneg _)
  · exact (hf.norm.integrable_of_hasCompactSupport hc.norm).const_mul C
  · exact Eventually.of_forall (fun u =>
      (((continuous_nAtiveKBoundaryKernel ν).comp (continuous_id.prodMk continuous_const)).mul
        continuous_const).continuousAt)

open Erdos287.KuznetsovRadial in
lemma abelAvg_zero_eq (f : ℝ → ℂ) {ν : ℂ} (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) :
    abelAvg f ν 0 = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
      ∫ u : ℝ, (Complex.besselJ (-ν) (Real.exp u : ℂ) - Complex.besselJ ν (Real.exp u : ℂ)) * f u := by
  unfold abelAvg
  rw [← integral_const_mul]
  congr 1
  funext u
  have h := nAtiveKContinuation_rotated_sum hs (Real.exp_pos u)
  simp only [nAtiveKBoundaryKernel, Complex.ofReal_zero, zero_add, zero_sub]
  rw [h]
  ring

lemma norm_coshFe_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {ν : ℂ}
    (hν : |ν.re| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (v : ℝ) :
    ‖Complex.cosh (ν * (v : ℂ)) * Fe g ε v‖ ≤ 4 * A2 g * (1 + v ^ 2)⁻¹ := by
  have hcv := Real.cosh_pos v
  have h1 : ‖Complex.cosh (ν * (v : ℂ))‖ ≤ Real.cosh v := by
    refine (norm_cosh_le_real_cosh _).trans ?_
    rw [Real.cosh_le_cosh]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg v) hν
  have h2 := norm_Fe_le hg hc hε v
  have h3 := inv_cosh_le v
  have hA := A2_nonneg g
  rw [norm_mul]
  calc ‖Complex.cosh (ν * (v : ℂ))‖ * ‖Fe g ε v‖ ≤ Real.cosh v * (2 * A2 g / Real.cosh v ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) hcv.le
    _ = 2 * A2 g * (1 / Real.cosh v) := by field_simp
    _ ≤ 2 * A2 g * (2 * (1 + v ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 4 * A2 g * (1 + v ^ 2)⁻¹ := by ring

lemma continuous_Fe_of_nonneg {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) {ε : ℝ}
    (hε : 0 ≤ ε) : Continuous (Fe g ε) := by
  have hgen : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I →
      Continuous (fun v : ℝ => lapL g (((ε : ℂ) + s) * (Real.cosh v : ℂ))) := by
    intro s hs
    have hc' : Continuous (fun v : ℝ => ((ε : ℂ) + s) * (Real.cosh v : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cosh)
    exact (continuousOn_lapL hg hc).comp_continuous hc'
      (fun v => re_shift_mul_cosh_nonneg hε s hs v)
  unfold Fe
  simp only [sub_eq_add_neg]
  exact (hgen _ (Or.inl rfl)).add (hgen _ (Or.inr rfl))

lemma integrableOn_coshFe {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {ν : ℂ}
    (hν : |ν.re| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (fun v : ℝ => Complex.cosh (ν * (v : ℂ)) * Fe g ε v) := by
  refine (integrable_inv_one_add_sq.const_mul (4 * A2 g)).mono' ?_
    (Eventually.of_forall (norm_coshFe_le hg hc hν hε))
  exact ((by fun_prop : Continuous fun v : ℝ => Complex.cosh (ν * (v : ℂ))).mul
    (continuous_Fe_of_nonneg hg.continuous hc hε)).aestronglyMeasurable

lemma tendsto_integral_coshFe {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe g ε v)
      (𝓝[>] 0) (𝓝 (∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe g 0 v)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun v : ℝ => 4 * A2 g * (1 + v ^ 2)⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integrableOn_coshFe hg hc hν (le_of_lt hε)).aestronglyMeasurable.restrict
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall (norm_coshFe_le hg hc hν (le_of_lt hε))
  · exact (integrable_inv_one_add_sq.const_mul (4 * A2 g)).integrableOn
  · refine Eventually.of_forall (fun v => ?_)
    have h := (continuousWithinAt_Fe hg.continuous hc v).mono (Ioi_subset_Ici_self)
    exact h.tendsto.const_mul _

open Erdos287.KuznetsovRadial Erdos287.BesselTransform in

lemma abelAvg_eq_of_pos {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) {ν : ℂ}
    (hν : ν ∈ Erdos287.BesselConnection.orderStrip) (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    abelAvg f ν ε = ∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe f ε v := by

  set k : ℂ → ℝ → ℝ → ℂ := fun s u v =>
    complexKIntegrand ν (((ε : ℂ) + s) * (Real.exp u : ℂ)) v with hk
  have hre : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I → ∀ u : ℝ,
      (((ε : ℂ) + s) * (Real.exp u : ℂ)).re = ε * Real.exp u := by
    intro s hs u
    rcases hs with rfl | rfl
    · rw [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    · rw [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
  have hpos : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I → ∀ u : ℝ,
      0 < (((ε : ℂ) + s) * (Real.exp u : ℂ)).re := by
    intro s hs u; rw [hre s hs u]; exact mul_pos hε (Real.exp_pos u)

  have hstep1 : abelAvg f ν ε = ∫ u : ℝ, ((∫ v in Ici (0 : ℝ), k Complex.I u v) +
      ∫ v in Ici (0 : ℝ), k (-Complex.I) u v) * f u := by
    unfold abelAvg
    congr 1; funext u
    simp only [nAtiveKBoundaryKernel, hk]
    rw [← complexKIntegral_eq_nAtiveKContinuation hν hs (hpos _ (Or.inl rfl) u),
      sub_eq_add_neg, ← complexKIntegral_eq_nAtiveKContinuation hν hs (hpos _ (Or.inr rfl) u)]
    rfl

  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ u ∈ tsupport f, A ≤ u := by
    obtain ⟨A, hA⟩ := hc.isCompact.bddBelow
    exact ⟨A, fun u hu => hA hu⟩
  have hxA : 0 < ε * Real.exp A := mul_pos hε (Real.exp_pos A)
  have hkn : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I → ∀ u v : ℝ, u ∈ tsupport f →
      ‖k s u v‖ ≤ ‖kIntegrand ν (ε * Real.exp A) v‖ := by
    intro s hs u v hu
    simp only [hk]
    rw [norm_complexKIntegrand, hre s hs u]
    simp only [kIntegrand, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h1 : ε * Real.exp A ≤ ε * Real.exp u :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hA u hu)) hε.le
    have h2 := Real.one_le_cosh v
    nlinarith

  set G : ℝ → ℝ → ℂ := fun u v => (k Complex.I u v + k (-Complex.I) u v) * f u with hG
  have hGcont : Continuous (Function.uncurry G) := by
    simp only [hG, hk, complexKIntegrand]
    fun_prop
  have hGint : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ici (0 : ℝ)))) := by
    have hmaj : Integrable (fun p : ℝ × ℝ => (2 * ‖f p.1‖) * ‖kIntegrand ν (ε * Real.exp A) p.2‖)
        (volume.prod (volume.restrict (Ici (0 : ℝ)))) :=
      Integrable.mul_prod ((hf.norm.integrable_of_hasCompactSupport hc.norm).const_mul 2)
        (integrable_kIntegrand ν hxA).norm
    refine hmaj.mono' hGcont.aestronglyMeasurable (Eventually.of_forall (fun p => ?_))
    obtain ⟨u, v⟩ := p
    simp only [Function.uncurry_apply_pair, hG]
    by_cases hu : u ∈ tsupport f
    · rw [norm_mul]
      have h1 := hkn _ (Or.inl rfl) u v hu
      have h2 := hkn _ (Or.inr rfl) u v hu
      calc ‖k Complex.I u v + k (-Complex.I) u v‖ * ‖f u‖
          ≤ (‖kIntegrand ν (ε * Real.exp A) v‖ + ‖kIntegrand ν (ε * Real.exp A) v‖) * ‖f u‖ :=
            mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
        _ = 2 * ‖f u‖ * ‖kIntegrand ν (ε * Real.exp A) v‖ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hu, mul_zero, norm_zero]
      positivity

  have hstep2 : (∫ u : ℝ, ((∫ v in Ici (0 : ℝ), k Complex.I u v) +
      ∫ v in Ici (0 : ℝ), k (-Complex.I) u v) * f u) = ∫ u : ℝ, ∫ v in Ici (0 : ℝ), G u v := by
    congr 1; funext u
    simp only [hG]
    rw [integral_mul_const, integral_add]
    · exact integrable_complexKIntegrand ν (hpos _ (Or.inl rfl) u)
    · exact integrable_complexKIntegrand ν (hpos _ (Or.inr rfl) u)
  have hswap := integral_integral_swap hGint

  have hinner : ∀ v : ℝ, (∫ u : ℝ, G u v) = Complex.cosh (ν * (v : ℂ)) * Fe f ε v := by
    intro v
    have hexp : ∀ s : ℂ, ∀ u : ℝ, k s u v =
        expK (((ε : ℂ) + s) * (Real.cosh v : ℂ)) u * Complex.cosh (ν * (v : ℂ)) := by
      intro s u
      simp only [hk, complexKIntegrand, expK]
      congr 2; ring
    have hi1 := integrable_mul_expK hf hc _ (continuous_expK (((ε : ℂ) + Complex.I) * (Real.cosh v : ℂ)))
    have hi2 := integrable_mul_expK hf hc _ (continuous_expK (((ε : ℂ) + -Complex.I) * (Real.cosh v : ℂ)))
    have hrw : (fun u => G u v) = fun u => Complex.cosh (ν * (v : ℂ)) *
        (f u * expK (((ε : ℂ) + Complex.I) * (Real.cosh v : ℂ)) u +
          f u * expK (((ε : ℂ) + -Complex.I) * (Real.cosh v : ℂ)) u) := by
      funext u; simp only [hG]; rw [hexp, hexp]; ring
    rw [hrw, integral_const_mul, integral_add hi1 hi2]
    simp only [Fe, lapL, sub_eq_add_neg]
  rw [hstep1, hstep2, hswap]
  exact setIntegral_congr_fun measurableSet_Ici (fun v _ => hinner v)

theorem integral_besselJ_diff_eq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {ν : ℂ} (hν : ν ∈ Erdos287.BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) :
    (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν / 2)) *
      ∫ u : ℝ, (Complex.besselJ (-ν) (Real.exp u : ℂ) - Complex.besselJ ν (Real.exp u : ℂ)) * f u =
    ∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe f 0 v := by
  have hν1 : |ν.re| ≤ 1 := by
    have h := hν
    change -(1 / 2 : ℝ) < ν.re ∧ ν.re < 1 / 2 at h
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hA : Tendsto (abelAvg f ν) (𝓝[>] 0) (𝓝 (abelAvg f ν 0)) :=
    (continuousAt_abelAvg hf.continuous hc ν).tendsto.mono_left nhdsWithin_le_nhds
  have hB := tendsto_integral_coshFe hf hc hν1
  have hAB : Tendsto (abelAvg f ν) (𝓝[>] 0)
      (𝓝 (∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe f 0 v)) := by
    apply hB.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (abelAvg_eq_of_pos hf.continuous hc hν hs hε).symm
  rw [← abelAvg_zero_eq f hs]
  exact tendsto_nhds_unique hA hAB

lemma norm_integral_coshFe_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    ‖∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe f 0 v‖ ≤ 4 * Real.pi * A2 f := by
  have hint : Integrable (fun v : ℝ => 4 * A2 f * (1 + v ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (4 * A2 f)
  calc ‖∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe f 0 v‖
      ≤ ∫ v in Ici (0 : ℝ), 4 * A2 f * (1 + v ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hint.integrableOn
          (Eventually.of_forall (norm_coshFe_le hf hc hν le_rfl))
    _ ≤ ∫ v : ℝ, 4 * A2 f * (1 + v ^ 2)⁻¹ :=
        setIntegral_le_integral hint (Eventually.of_forall (fun v => by
          have := A2_nonneg f; positivity))
    _ = 4 * Real.pi * A2 f := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring

end

end BlueMod.FI.Bessel
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/BesselSameDecay.lean (this project)
section
namespace BlueMod.FI.Bessel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

lemma re_mul_ofReal_eq_zero {c : ℂ} (hc0 : c.re = 0) (x : ℝ) : (c * (x : ℂ)).re = 0 := by
  simp [Complex.mul_re, hc0]

lemma hasDerivAt_expK_mul (c : ℂ) (u x : ℝ) :
    HasDerivAt (fun y : ℝ => expK (c * (y : ℂ)) u)
      (-((Real.exp u : ℂ) * c) * expK (c * (x : ℂ)) u) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun y : ℝ => -((Real.exp u : ℂ) * (c * (y : ℂ))))
      (-((Real.exp u : ℂ) * (c * 1))) x :=
    ((h1.const_mul c).const_mul (Real.exp u : ℂ)).neg
  have h3 := h2.cexp
  unfold expK
  convert h3 using 1
  ring

lemma hasDerivAt_lapL_mul {g : ℝ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) {c : ℂ}
    (hc0 : c.re = 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => lapL g (c * (y : ℂ)))
      (-(c * ∫ u, g u * ((Real.exp u : ℂ) * expK (c * (x : ℂ)) u))) x := by
  have hbint : Integrable (fun u => ‖g u‖ * (Real.exp u * ‖c‖)) :=
    (hg.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hc.norm.mul_right
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (y : ℝ) u => g u * expK (c * (y : ℂ)) u)
    (F' := fun (y : ℝ) u => g u * (-((Real.exp u : ℂ) * c) * expK (c * (y : ℂ)) u))
    (x₀ := x) (bound := fun u => ‖g u‖ * (Real.exp u * ‖c‖)) (s := univ) univ_mem
    (Eventually.of_forall (fun y => (hg.mul (continuous_expK _)).aestronglyMeasurable))
    (integrable_mul_expK hg hc _ (continuous_expK _))
    ((hg.mul (by have := continuous_expK (c * (x : ℂ)); fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall (fun u y _ => by
      have h1 := norm_expK_le_one (w := c * (y : ℂ)) (re_mul_ofReal_eq_zero hc0 y).ge u
      rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos u).le]
      have := norm_nonneg (g u)
      have := Real.exp_pos u
      have := norm_nonneg c
      calc ‖g u‖ * (Real.exp u * ‖c‖ * ‖expK (c * (y : ℂ)) u‖)
          ≤ ‖g u‖ * (Real.exp u * ‖c‖ * 1) := by gcongr
        _ = ‖g u‖ * (Real.exp u * ‖c‖) := by ring))
    hbint
    (Eventually.of_forall (fun u y _ => (hasDerivAt_expK_mul c u y).const_mul (g u)))
  unfold lapL
  convert key.2 using 1
  show _ = ∫ u, g u * (-((Real.exp u : ℂ) * c) * expK (c * (x : ℂ)) u)
  rw [← integral_const_mul, ← integral_neg]
  congr 1; funext u; ring

lemma hasDerivAt_lapL_cosh {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {c : ℂ}
    (hc0 : c.re = 0) (v : ℝ) :
    HasDerivAt (fun w : ℝ => lapL g (c * (Real.cosh w : ℂ)))
      (-(Real.tanh v : ℂ) * lapL (deriv g) (c * (Real.cosh v : ℂ))) v := by
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hdg : ∀ u, HasDerivAt g (deriv g u) u :=
    fun u => (hg.differentiable (by simp) u).hasDerivAt
  have h1 := hasDerivAt_lapL_mul hg.continuous hc hc0 (Real.cosh v)
  have h2 := h1.scomp v (Real.hasDerivAt_cosh v)
  have hibp := ibp_expK hdg hg1.continuous hc hc.deriv (c * (Real.cosh v : ℂ))
  have hcv : (Real.cosh v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos v).ne'
  refine h2.congr_deriv ?_
  rw [Complex.real_smul, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  unfold lapL
  rw [hibp]
  field_simp

theorem hasDerivAt_Fe_zero {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : ℝ) :
    HasDerivAt (fun w : ℝ => Fe g 0 w) (-(Real.tanh v : ℂ) * Fe (deriv g) 0 v) v := by
  have h1 := hasDerivAt_lapL_cosh hg hc (c := ((0 : ℝ) : ℂ) + Complex.I) (by simp) v
  have h2 := hasDerivAt_lapL_cosh hg hc (c := ((0 : ℝ) : ℂ) - Complex.I) (by simp) v
  unfold Fe
  convert h1.add h2 using 1
  ring

lemma continuous_Fe_zero {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (fun w : ℝ => Fe g 0 w) :=
  continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_Fe_zero hg hc v).continuousAt)

lemma hasDerivAt_tanh_real (v : ℝ) : HasDerivAt Real.tanh (Real.cosh v ^ 2)⁻¹ v := by
  have hc := (Real.cosh_pos v).ne'
  have h := (Real.hasDerivAt_sinh v).div (Real.hasDerivAt_cosh v) hc
  have e : Real.sinh / Real.cosh = Real.tanh := by
    funext w; rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  convert h using 1
  rw [← one_div]
  congr 1
  linear_combination -(Real.cosh_sq_sub_sinh_sq v)

lemma hasDerivAt_sech_sq_real (v : ℝ) :
    HasDerivAt (fun w => (Real.cosh w ^ 2)⁻¹) (-2 * Real.tanh v * (Real.cosh v ^ 2)⁻¹) v := by
  have hc := (Real.cosh_pos v).ne'
  have h := ((Real.hasDerivAt_cosh v).pow 2).inv (pow_ne_zero 2 hc)
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  norm_num
  ring

def thC (v : ℝ) : ℂ := (Real.tanh v : ℂ)

def shC (v : ℝ) : ℂ := (((Real.cosh v ^ 2)⁻¹ : ℝ) : ℂ)

lemma hasDerivAt_thC (v : ℝ) : HasDerivAt thC (shC v) v :=
  (hasDerivAt_tanh_real v).ofReal_comp

lemma hasDerivAt_shC (v : ℝ) : HasDerivAt shC (-2 * thC v * shC v) v := by
  have h := (hasDerivAt_sech_sq_real v).ofReal_comp
  unfold shC thC
  convert h using 1
  push_cast; ring

lemma continuous_thC : Continuous thC :=
  continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_thC v).continuousAt)

lemma continuous_shC : Continuous shC :=
  continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_shC v).continuousAt)

lemma norm_thC_le (v : ℝ) : ‖thC v‖ ≤ 1 := by
  unfold thC
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (Real.abs_tanh_lt_one v).le

lemma norm_shC (v : ℝ) : ‖shC v‖ = (Real.cosh v ^ 2)⁻¹ := by
  unfold shC
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma sech_sq_le_one (v : ℝ) : (Real.cosh v ^ 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh v))

lemma sech_sq_le_inv (v : ℝ) : (Real.cosh v ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ := by
  have h := inv_cosh_sq_le v
  rwa [one_div] at h

lemma norm_shC_le_one (v : ℝ) : ‖shC v‖ ≤ 1 := by
  rw [norm_shC]; exact sech_sq_le_one v

lemma norm_Fe_zero_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : ℝ) :
    ‖Fe g 0 v‖ ≤ 2 * A2 g * (Real.cosh v ^ 2)⁻¹ := by
  have h := norm_Fe_le hg hc (le_refl (0 : ℝ)) v
  rwa [div_eq_mul_inv] at h

def P1 (f : ℝ → ℂ) (v : ℝ) : ℂ := -thC v * Fe (deriv f) 0 v

def P2 (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  -shC v * Fe (deriv f) 0 v + thC v * thC v * Fe (deriv (deriv f)) 0 v

def P3 (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  2 * thC v * shC v * Fe (deriv f) 0 v + 3 * thC v * shC v * Fe (deriv (deriv f)) 0 v -
    thC v * thC v * thC v * Fe (deriv (deriv (deriv f))) 0 v

lemma contDiff_deriv_infty {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

lemma hasDerivAt_Fe_P1 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ) :
    HasDerivAt (fun w : ℝ => Fe f 0 w) (P1 f v) v :=
  hasDerivAt_Fe_zero hf hc v

lemma hasDerivAt_P1 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ) :
    HasDerivAt (P1 f) (P2 f v) v := by
  have h1 := hasDerivAt_Fe_zero (contDiff_deriv_infty hf) hc.deriv v
  have h := (hasDerivAt_thC v).neg.mul h1
  unfold P1 P2
  refine h.congr_deriv ?_
  simp only [thC, Pi.neg_apply]
  ring

lemma hasDerivAt_P2 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ) :
    HasDerivAt (P2 f) (P3 f v) v := by
  have h1 := hasDerivAt_Fe_zero (contDiff_deriv_infty hf) hc.deriv v
  have h2 := hasDerivAt_Fe_zero (contDiff_deriv_infty (contDiff_deriv_infty hf)) hc.deriv.deriv v
  have h := ((hasDerivAt_shC v).neg.mul h1).add (((hasDerivAt_thC v).mul (hasDerivAt_thC v)).mul h2)
  unfold P2 P3
  refine h.congr_deriv ?_
  simp only [thC, Pi.neg_apply, Pi.mul_apply]
  ring

lemma continuous_P1 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (P1 f) :=
  continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_P1 hf hc v).continuousAt)

lemma continuous_P2 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (P2 f) :=
  continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_P2 hf hc v).continuousAt)

lemma continuous_P3 {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (P3 f) := by
  have hf1 := contDiff_deriv_infty hf
  have hf2 := contDiff_deriv_infty hf1
  have c1 := continuous_Fe_zero hf1 hc.deriv
  have c2 := continuous_Fe_zero hf2 hc.deriv.deriv
  have c3 := continuous_Fe_zero (contDiff_deriv_infty hf2) hc.deriv.deriv.deriv
  have ct := continuous_thC
  have cs := continuous_shC
  unfold P3
  fun_prop

lemma norm_P1_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ) :
    ‖P1 f v‖ ≤ 2 * A2 (deriv f) * (1 + v ^ 2)⁻¹ := by
  have h1 := norm_Fe_le' (contDiff_deriv_infty hf) hc.deriv (le_refl (0 : ℝ)) v
  have ht := norm_thC_le v
  unfold P1
  rw [norm_mul, norm_neg]
  calc ‖thC v‖ * ‖Fe (deriv f) 0 v‖ ≤ 1 * (2 * A2 (deriv f) * (1 + v ^ 2)⁻¹) := by gcongr
    _ = _ := one_mul _

lemma norm_P2_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ) :
    ‖P2 f v‖ ≤ (2 * A2 (deriv f) + 2 * A2 (deriv (deriv f))) * (1 + v ^ 2)⁻¹ := by
  have hf1 := contDiff_deriv_infty hf
  have h1 := norm_Fe_le' hf1 hc.deriv (le_refl (0 : ℝ)) v
  have h2 := norm_Fe_le' (contDiff_deriv_infty hf1) hc.deriv.deriv (le_refl (0 : ℝ)) v
  have ht := norm_thC_le v
  have hs := norm_shC_le_one v
  unfold P2
  calc ‖-shC v * Fe (deriv f) 0 v + thC v * thC v * Fe (deriv (deriv f)) 0 v‖
      ≤ ‖shC v‖ * ‖Fe (deriv f) 0 v‖ + ‖thC v‖ * ‖thC v‖ * ‖Fe (deriv (deriv f)) 0 v‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_neg, norm_mul, norm_mul]
    _ ≤ 1 * (2 * A2 (deriv f) * (1 + v ^ 2)⁻¹) +
          1 * 1 * (2 * A2 (deriv (deriv f)) * (1 + v ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

lemma norm_P3_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ) :
    ‖P3 f v‖ ≤ (4 * A2 (deriv f) + 6 * A2 (deriv (deriv f)) + 2 * A2 (deriv (deriv (deriv f)))) *
      (Real.cosh v ^ 2)⁻¹ := by
  have hf1 := contDiff_deriv_infty hf
  have hf2 := contDiff_deriv_infty hf1
  have h1 := norm_Fe_zero_le hf1 hc.deriv v
  have h2 := norm_Fe_zero_le hf2 hc.deriv.deriv v
  have h3 := norm_Fe_zero_le (contDiff_deriv_infty hf2) hc.deriv.deriv.deriv v
  have ht := norm_thC_le v
  have hs := (norm_shC v).le
  have hE0 : 0 ≤ (Real.cosh v ^ 2)⁻¹ := by positivity
  have hE1 := sech_sq_le_one v
  have ha1 := A2_nonneg (deriv f)
  have ha2 := A2_nonneg (deriv (deriv f))
  unfold P3
  calc ‖2 * thC v * shC v * Fe (deriv f) 0 v + 3 * thC v * shC v * Fe (deriv (deriv f)) 0 v -
        thC v * thC v * thC v * Fe (deriv (deriv (deriv f))) 0 v‖
      ≤ 2 * ‖thC v‖ * ‖shC v‖ * ‖Fe (deriv f) 0 v‖ +
          3 * ‖thC v‖ * ‖shC v‖ * ‖Fe (deriv (deriv f)) 0 v‖ +
          ‖thC v‖ * ‖thC v‖ * ‖thC v‖ * ‖Fe (deriv (deriv (deriv f))) 0 v‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
        · simp only [norm_mul, Complex.norm_ofNat]
        · simp only [norm_mul]
    _ ≤ 2 * 1 * (Real.cosh v ^ 2)⁻¹ * (2 * A2 (deriv f) * (Real.cosh v ^ 2)⁻¹) +
          3 * 1 * (Real.cosh v ^ 2)⁻¹ * (2 * A2 (deriv (deriv f)) * (Real.cosh v ^ 2)⁻¹) +
          1 * 1 * 1 * (2 * A2 (deriv (deriv (deriv f))) * (Real.cosh v ^ 2)⁻¹) := by gcongr
    _ ≤ _ := by
        nlinarith [mul_nonneg ha1 (mul_nonneg hE0 (sub_nonneg.2 hE1)),
          mul_nonneg ha2 (mul_nonneg hE0 (sub_nonneg.2 hE1))]

lemma norm_P3_le' {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℝ) :
    ‖P3 f v‖ ≤ (4 * A2 (deriv f) + 6 * A2 (deriv (deriv f)) + 2 * A2 (deriv (deriv (deriv f)))) *
      (1 + v ^ 2)⁻¹ := by
  have hK : 0 ≤ 4 * A2 (deriv f) + 6 * A2 (deriv (deriv f)) + 2 * A2 (deriv (deriv (deriv f))) := by
    have := A2_nonneg (deriv f); have := A2_nonneg (deriv (deriv f))
    have := A2_nonneg (deriv (deriv (deriv f))); positivity
  exact (norm_P3_le hf hc v).trans (mul_le_mul_of_nonneg_left (sech_sq_le_inv v) hK)

lemma integrable_mul_bdd {h k : ℝ → ℂ} (hh : Continuous h) (hk : Continuous k) {M B : ℝ}
    (hb : ∀ v, ‖h v‖ ≤ M * (1 + v ^ 2)⁻¹) (hkb : ∀ v, ‖k v‖ ≤ B) : Integrable (h * k) := by
  refine (integrable_inv_one_add_sq.const_mul (M * B)).mono' (hh.mul hk).aestronglyMeasurable
    (Eventually.of_forall (fun v => ?_))
  rw [Pi.mul_apply, norm_mul]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hkb v)
  calc ‖h v‖ * ‖k v‖ ≤ (M * (1 + v ^ 2)⁻¹) * B :=
        mul_le_mul (hb v) (hkb v) (norm_nonneg _) ((norm_nonneg _).trans (hb v))
    _ = M * B * (1 + v ^ 2)⁻¹ := by ring

lemma hasDerivAt_sinC (t x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.sin (2 * t * y) : ℂ))
      (2 * (t : ℂ) * (Real.cos (2 * t * x) : ℂ)) x := by
  have h := (((hasDerivAt_id' x).const_mul (2 * t)).sin).ofReal_comp
  convert h using 1
  push_cast; ring

lemma hasDerivAt_cosC (t x : ℝ) :
    HasDerivAt (fun y : ℝ => (Real.cos (2 * t * y) : ℂ))
      (-(2 * (t : ℂ)) * (Real.sin (2 * t * x) : ℂ)) x := by
  have h := (((hasDerivAt_id' x).const_mul (2 * t)).cos).ofReal_comp
  convert h using 1
  push_cast; ring

lemma norm_sinC_le (t x : ℝ) : ‖(Real.sin (2 * t * x) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _

lemma norm_cosC_le (t x : ℝ) : ‖(Real.cos (2 * t * x) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _

lemma integral_cos_Fe_eq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : ℝ) :
    8 * (t : ℂ) ^ 3 * ∫ v, (Real.cos (2 * t * v) : ℂ) * Fe f 0 v =
      ∫ v, P3 f v * (Real.sin (2 * t * v) : ℂ) := by
  set Sn : ℝ → ℂ := fun y => (Real.sin (2 * t * y) : ℂ) with hSn
  set Cs : ℝ → ℂ := fun y => (Real.cos (2 * t * y) : ℂ) with hCs
  have cS : Continuous Sn := by rw [hSn]; fun_prop
  have cC : Continuous Cs := by rw [hCs]; fun_prop
  have bS : ∀ y, ‖Sn y‖ ≤ 1 := fun y => norm_sinC_le t y
  have bC : ∀ y, ‖Cs y‖ ≤ 1 := fun y => norm_cosC_le t y
  have c2C : Continuous (fun y => 2 * (t : ℂ) * Cs y) := by fun_prop
  have b2C : ∀ y, ‖2 * (t : ℂ) * Cs y‖ ≤ ‖2 * (t : ℂ)‖ * 1 := fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bC y) (norm_nonneg _)
  have c2S : Continuous (fun y => -(2 * (t : ℂ)) * Sn y) := by fun_prop
  have b2S : ∀ y, ‖-(2 * (t : ℂ)) * Sn y‖ ≤ ‖-(2 * (t : ℂ))‖ * 1 := fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bS y) (norm_nonneg _)
  have cF0 := continuous_Fe_zero hf hc
  have bF0 : ∀ y, ‖Fe f 0 y‖ ≤ 2 * A2 f * (1 + y ^ 2)⁻¹ :=
    fun y => norm_Fe_le' hf hc (le_refl (0 : ℝ)) y
  have cP1 := continuous_P1 hf hc
  have cP2 := continuous_P2 hf hc
  have cP3 := continuous_P3 hf hc
  have bP1 := norm_P1_le hf hc
  have bP2 := norm_P2_le hf hc
  have bP3 := norm_P3_le' hf hc

  have e1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun w => Fe f 0 w) (v := Sn)
    (u' := P1 f) (v' := fun y => 2 * (t : ℂ) * Cs y)
    (fun x _ => hasDerivAt_Fe_P1 hf hc x) (fun x _ => hasDerivAt_sinC t x)
    (integrable_mul_bdd cF0 c2C bF0 b2C) (integrable_mul_bdd cP1 cS bP1 bS)
    (integrable_mul_bdd cF0 cS bF0 bS)

  have e2 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := P1 f) (v := Cs)
    (u' := P2 f) (v' := fun y => -(2 * (t : ℂ)) * Sn y)
    (fun x _ => hasDerivAt_P1 hf hc x) (fun x _ => hasDerivAt_cosC t x)
    (integrable_mul_bdd cP1 c2S bP1 b2S) (integrable_mul_bdd cP2 cC bP2 bC)
    (integrable_mul_bdd cP1 cC bP1 bC)

  have e3 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := P2 f) (v := Sn)
    (u' := P3 f) (v' := fun y => 2 * (t : ℂ) * Cs y)
    (fun x _ => hasDerivAt_P2 hf hc x) (fun x _ => hasDerivAt_sinC t x)
    (integrable_mul_bdd cP2 c2C bP2 b2C) (integrable_mul_bdd cP3 cS bP3 bS)
    (integrable_mul_bdd cP2 cS bP2 bS)
  have r1 : (∫ x, Fe f 0 x * (2 * (t : ℂ) * Cs x)) = 2 * (t : ℂ) * ∫ x, Cs x * Fe f 0 x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have r2 : (∫ x, P1 f x * (-(2 * (t : ℂ)) * Sn x)) = -(2 * (t : ℂ)) * ∫ x, P1 f x * Sn x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have r3 : (∫ x, P2 f x * (2 * (t : ℂ) * Cs x)) = 2 * (t : ℂ) * ∫ x, P2 f x * Cs x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [r1] at e1
  rw [r2] at e2
  rw [r3] at e3
  show 8 * (t : ℂ) ^ 3 * ∫ x, Cs x * Fe f 0 x = ∫ x, P3 f x * Sn x
  linear_combination (4 * (t : ℂ) ^ 2) * e1 + (2 * (t : ℂ)) * e2 - e3

lemma norm_integral_cos_Fe_univ_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    ‖∫ v, (Real.cos (2 * t * v) : ℂ) * Fe f 0 v‖ ≤ Real.pi / (8 * t ^ 3) *
      (4 * A2 (deriv f) + 6 * A2 (deriv (deriv f)) + 2 * A2 (deriv (deriv (deriv f)))) := by
  set K := 4 * A2 (deriv f) + 6 * A2 (deriv (deriv f)) + 2 * A2 (deriv (deriv (deriv f))) with hK
  have hI3 : ‖∫ v, P3 f v * (Real.sin (2 * t * v) : ℂ)‖ ≤ K * Real.pi := by
    have hb : ‖∫ v, P3 f v * (Real.sin (2 * t * v) : ℂ)‖ ≤ ∫ v : ℝ, K * (1 + v ^ 2)⁻¹ :=
      norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul K)
      (Eventually.of_forall (fun v => by
        rw [norm_mul]
        calc ‖P3 f v‖ * ‖(Real.sin (2 * t * v) : ℂ)‖ ≤ ‖P3 f v‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_sinC_le t v) (norm_nonneg _)
          _ ≤ K * (1 + v ^ 2)⁻¹ := by rw [mul_one]; exact norm_P3_le' hf hc v))
    rwa [integral_const_mul, integral_univ_inv_one_add_sq] at hb
  have he := integral_cos_Fe_eq hf hc t
  have h8 : ‖8 * (t : ℂ) ^ 3 * ∫ v, (Real.cos (2 * t * v) : ℂ) * Fe f 0 v‖ =
      8 * t ^ 3 * ‖∫ v, (Real.cos (2 * t * v) : ℂ) * Fe f 0 v‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    norm_num
  rw [he] at h8
  have ht3 : 0 < 8 * t ^ 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ ht3]
  nlinarith

lemma integral_Ici_eq_half_of_even {h : ℝ → ℂ} (hint : Integrable h) (heven : ∀ v, h (-v) = h v) :
    ∫ v in Ici (0 : ℝ), h v = (1 / 2 : ℂ) * ∫ v, h v := by
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn
  have hneg : (∫ x in Iic (0 : ℝ), h x) = ∫ x in Ioi (0 : ℝ), h x := by
    have := integral_comp_neg_Iic (0 : ℝ) h
    rw [neg_zero] at this
    rw [← this]
    congr 1; funext x; exact (heven x).symm
  rw [integral_Ici_eq_integral_Ioi, ← hsplit, hneg]
  ring

theorem norm_integral_cos_Fe_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * t * v) : ℂ) * Fe f 0 v‖ ≤
      Real.pi / (16 * t ^ 3) *
        (4 * A2 (deriv f) + 6 * A2 (deriv (deriv f)) + 2 * A2 (deriv (deriv (deriv f)))) := by
  have hint : Integrable (fun v => (Real.cos (2 * t * v) : ℂ) * Fe f 0 v) := by
    have := integrable_mul_bdd (h := fun v => Fe f 0 v) (k := fun v => (Real.cos (2 * t * v) : ℂ))
      (continuous_Fe_zero hf hc) (by fun_prop) (fun y => norm_Fe_le' hf hc (le_refl (0 : ℝ)) y)
      (fun y => norm_cosC_le t y)
    refine this.congr (Eventually.of_forall (fun v => ?_))
    simp only [Pi.mul_apply]; ring
  rw [integral_Ici_eq_half_of_even (h := fun v => (Real.cos (2 * t * v) : ℂ) * Fe f 0 v) hint
    (fun v => by simp only [Fe_neg, mul_neg, Real.cos_neg])]
  have hb := norm_integral_cos_Fe_univ_le hf hc ht
  rw [norm_mul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  have e2 : Real.pi / (16 * t ^ 3) = 1 / 2 * (Real.pi / (8 * t ^ 3)) := by
    field_simp; ring
  rw [e2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

end

end BlueMod.FI.Bessel
end

