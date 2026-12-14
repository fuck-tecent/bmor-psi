import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

open MeasureTheory Complex Real Filter Topology
open scoped FourierTransform

namespace HardyPrefixRefute

noncomputable def alpha (N : ℕ) : ℝ := 1 / Real.log (N : ℝ)
noncomputable def beta : ℝ := 1 / 8
noncomputable def w (N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (2 * alpha N * t) + Real.exp (2 * beta * t)
noncomputable def z_pt (j : ℕ) : ℂ := (1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)
noncomputable def S : ℝ := Real.sqrt (2 * Real.pi)
noncomputable def k (N j : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (star (z_pt j) * (t : ℂ)) / ((S * w N t : ℝ) : ℂ)
noncomputable def y_fn (u : ℝ) : ℝ := 8 * (u - 1 / 2)
noncomputable def b_fn (u : ℝ) : ℝ :=
  if |y_fn u| < 1 then Real.exp (-1 / (1 - (y_fn u) ^ 2)) else 0
noncomputable def bMass : ℝ :=
  MeasureTheory.integral MeasureTheory.volume (fun u : ℝ => b_fn u ^ 2)
noncomputable def f0 (u : ℝ) : ℝ := b_fn u / Real.sqrt bMass
noncomputable def H0 (s : ℝ) : ℝ :=
  let u := Real.exp (-s)
  Real.sqrt u * (f0 u / 2 - u * deriv f0 u)
noncomputable def v0 (N : ℕ) (t : ℝ) : ℂ :=
  let u := Real.exp (-t) / (N : ℝ)
  ((Real.sqrt u * (f0 u / 2 - u * deriv f0 u) / (S * w N t) : ℝ) : ℂ)

/-! ### Section 1: Smoothness, support, and positivity of `b_fn`, `f0`, `H0` -/

lemma exp_neg_inv_le_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-1 / t) ≤ (Nat.factorial k : ℝ) * t ^ k := by
  have h1 : (t⁻¹) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp t⁻¹ :=
    Real.pow_div_factorial_le_exp t⁻¹ (by positivity) k
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hexp : 0 < Real.exp t⁻¹ := Real.exp_pos _
  have hinv : Real.exp (-1 / t) = (Real.exp t⁻¹)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv]
  have h2 : (t⁻¹) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp t⁻¹ := by
    rwa [div_le_iff₀ hfact, mul_comm] at h1
  have htk : 0 < t ^ k := by positivity
  rw [inv_pow] at h2
  have h3 : 1 ≤ t ^ k * ((Nat.factorial k : ℝ) * Real.exp t⁻¹) := by
    have := mul_le_mul_of_nonneg_left h2 htk.le
    rwa [mul_inv_cancel₀ htk.ne'] at this
  rw [inv_le_iff_one_le_mul₀' hexp]
  linarith

lemma b_fn_eq_zero_of_abs_ge {u : ℝ} (hu : 1 ≤ |y_fn u|) : b_fn u = 0 := by
  simp [b_fn, not_lt.mpr hu]

lemma hasDerivAt_b_fn_inner {u : ℝ} (hu : |y_fn u| < 1) :
    HasDerivAt b_fn
      (Real.exp (-1 / (1 - (y_fn u) ^ 2)) * (-16 * y_fn u / (1 - (y_fn u) ^ 2) ^ 2)) u := by
  have hopen : IsOpen {v : ℝ | |y_fn v| < 1} :=
    isOpen_lt (continuous_abs.comp (by unfold y_fn; fun_prop)) continuous_const
  have hnhds : {v : ℝ | |y_fn v| < 1} ∈ 𝓝 u := hopen.mem_nhds hu
  have heq : b_fn =ᶠ[𝓝 u] fun v => Real.exp (-1 / (1 - (y_fn v) ^ 2)) := by
    filter_upwards [hnhds] with v hv
    simp [b_fn, hv]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hdenom : 1 - (y_fn u) ^ 2 ≠ 0 := by
    have h1 : (y_fn u) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]; exact hu
    linarith
  have hy : HasDerivAt y_fn 8 u := by
    unfold y_fn
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
    simpa using h1.const_mul 8
  have hsq : HasDerivAt (fun v => 1 - (y_fn v) ^ 2) (-16 * y_fn u) u := by
    have h1 := hy.pow 2
    have h2 := (hasDerivAt_const u (1 : ℝ)).sub h1
    convert h2 using 1
    ring
  have hdiv : HasDerivAt (fun v => -1 / (1 - (y_fn v) ^ 2))
      (-16 * y_fn u / (1 - (y_fn u) ^ 2) ^ 2) u := by
    have h1 := (hasDerivAt_const u (-1 : ℝ)).div hsq hdenom
    convert h1 using 1
    ring
  exact hdiv.exp

lemma hasDerivAt_b_fn_outer {u : ℝ} (hu : 1 < |y_fn u|) : HasDerivAt b_fn 0 u := by
  have hopen : IsOpen {v : ℝ | 1 < |y_fn v|} :=
    isOpen_lt continuous_const (continuous_abs.comp (by unfold y_fn; fun_prop))
  have hnhds : {v : ℝ | 1 < |y_fn v|} ∈ 𝓝 u := hopen.mem_nhds hu
  have heq : b_fn =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [hnhds] with v hv
    exact b_fn_eq_zero_of_abs_ge hv.le
  exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq

lemma hasDerivAt_b_fn_boundary {u : ℝ} (hu : |y_fn u| = 1) : HasDerivAt b_fn 0 u := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hb0 : b_fn u = 0 := b_fn_eq_zero_of_abs_ge hu.ge
  refine squeeze_zero_norm (a := fun t : ℝ => 512 * |t|) ?_ ?_
  · intro t
    by_cases ht : t = 0
    · simp [ht]
    · simp only [hb0, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs]
      by_cases hlt : |y_fn (u + t)| < 1
      · have hb : b_fn (u + t) = Real.exp (-1 / (1 - (y_fn (u + t)) ^ 2)) := by
          simp [b_fn, hlt]
        rw [hb, abs_of_pos (Real.exp_pos _)]
        have hpos : 0 < 1 - (y_fn (u + t)) ^ 2 := by
          have : (y_fn (u + t)) ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
          linarith
        have hle := exp_neg_inv_le_pow 2 hpos
        simp only [Nat.factorial] at hle
        have hdiff : 1 - (y_fn (u + t)) ^ 2 ≤ 16 * |t| := by
          have h1 : 1 - |y_fn (u + t)| ≤ |y_fn u - y_fn (u + t)| := by
            rw [← hu]
            have := abs_sub_abs_le_abs_sub (y_fn u) (y_fn (u + t))
            linarith
          have h2 : |y_fn u - y_fn (u + t)| = 8 * |t| := by
            unfold y_fn
            have : 8 * (u - 1 / 2) - 8 * (u + t - 1 / 2) = -(8 * t) := by ring
            rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          have h3 : 1 - (y_fn (u + t)) ^ 2 = (1 - |y_fn (u + t)|) * (1 + |y_fn (u + t)|) := by
            rw [← sq_abs (y_fn (u + t))]; ring
          rw [h3]
          nlinarith [abs_nonneg (y_fn (u + t))]
        have hsq : (1 - (y_fn (u + t)) ^ 2) ^ 2 ≤ (16 * |t|) ^ 2 :=
          pow_le_pow_left₀ hpos.le hdiff 2
        have htpos : 0 < |t| := abs_pos.mpr ht
        calc |t|⁻¹ * Real.exp (-1 / (1 - (y_fn (u + t)) ^ 2))
            ≤ |t|⁻¹ * (2 * (1 - (y_fn (u + t)) ^ 2) ^ 2) := by
              gcongr; norm_num at hle; exact hle
          _ ≤ |t|⁻¹ * (2 * (16 * |t|) ^ 2) := by gcongr
          _ = 512 * |t| := by field_simp; ring
      · rw [b_fn_eq_zero_of_abs_ge (not_lt.mp hlt), abs_zero, mul_zero]
        positivity
  · have h : Tendsto (fun t : ℝ => 512 * |t|) (𝓝 0) (𝓝 (512 * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simp only [abs_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds

lemma deriv_b_fn_eq (u : ℝ) :
    deriv b_fn u =
      if |y_fn u| < 1 then
        Real.exp (-1 / (1 - (y_fn u) ^ 2)) * (-16 * y_fn u / (1 - (y_fn u) ^ 2) ^ 2)
      else 0 := by
  by_cases hlt : |y_fn u| < 1
  · simp only [hlt, ↓reduceIte]
    exact (hasDerivAt_b_fn_inner hlt).deriv
  · simp only [hlt, ↓reduceIte]
    rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
    · exact (hasDerivAt_b_fn_boundary heq.symm).deriv
    · exact (hasDerivAt_b_fn_outer hgt).deriv

lemma differentiable_b_fn : Differentiable ℝ b_fn := by
  intro u
  rcases lt_trichotomy |y_fn u| 1 with hlt | heq | hgt
  · exact (hasDerivAt_b_fn_inner hlt).differentiableAt
  · exact (hasDerivAt_b_fn_boundary heq).differentiableAt
  · exact (hasDerivAt_b_fn_outer hgt).differentiableAt

lemma continuous_b_fn : Continuous b_fn := differentiable_b_fn.continuous

lemma continuous_deriv_b_fn : Continuous (deriv b_fn) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy |y_fn u| 1 with hlt | heq | hgt
  · have hopen : IsOpen {v : ℝ | |y_fn v| < 1} :=
      isOpen_lt (continuous_abs.comp (by unfold y_fn; fun_prop)) continuous_const
    have heq' : deriv b_fn =ᶠ[𝓝 u] fun v =>
        Real.exp (-1 / (1 - (y_fn v) ^ 2)) * (-16 * y_fn v / (1 - (y_fn v) ^ 2) ^ 2) := by
      filter_upwards [hopen.mem_nhds hlt] with v hv
      rw [deriv_b_fn_eq]; simp [hv]
    refine ContinuousAt.congr ?_ heq'.symm
    have hdenom : 1 - (y_fn u) ^ 2 ≠ 0 := by
      have : (y_fn u) ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
      linarith
    have hyc : Continuous y_fn := by unfold y_fn; fun_prop
    refine ContinuousAt.mul ?_ ?_
    · exact Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.sub (hyc.continuousAt.pow 2)) hdenom)
    · exact (continuousAt_const.mul hyc.continuousAt).div
        ((continuousAt_const.sub (hyc.continuousAt.pow 2)).pow 2) (pow_ne_zero 2 hdenom)
  · rw [ContinuousAt, deriv_b_fn_eq, ite_eq_right_iff.mpr (fun h => absurd h (by linarith))]
    refine squeeze_zero_norm (a := fun v : ℝ => 1536 * |v - u|) ?_ ?_
    · intro v
      rw [deriv_b_fn_eq]
      by_cases hv : |y_fn v| < 1
      · simp only [hv, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
        have hpos : 0 < 1 - (y_fn v) ^ 2 := by
          have : (y_fn v) ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
          linarith
        have hle := exp_neg_inv_le_pow 3 hpos
        simp only [Nat.factorial] at hle
        have hdiff : 1 - (y_fn v) ^ 2 ≤ 16 * |v - u| := by
          have h1 : 1 - |y_fn v| ≤ |y_fn u - y_fn v| := by
            rw [← heq]
            have := abs_sub_abs_le_abs_sub (y_fn u) (y_fn v)
            linarith
          have h2 : |y_fn u - y_fn v| = 8 * |v - u| := by
            unfold y_fn
            have : 8 * (u - 1 / 2) - 8 * (v - 1 / 2) = -(8 * (v - u)) := by ring
            rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          have h3 : 1 - (y_fn v) ^ 2 = (1 - |y_fn v|) * (1 + |y_fn v|) := by
            rw [← sq_abs (y_fn v)]; ring
          rw [h3]
          nlinarith [abs_nonneg (y_fn v)]
        have h16 : |-16| * |y_fn v| ≤ 16 := by
          rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
          linarith
        have hsq : |(1 - (y_fn v) ^ 2) ^ 2| = (1 - (y_fn v) ^ 2) ^ 2 := abs_of_pos (pow_pos hpos 2)
        rw [hsq]
        calc Real.exp (-1 / (1 - (y_fn v) ^ 2)) * (|-16| * |y_fn v| / (1 - (y_fn v) ^ 2) ^ 2)
            ≤ (6 * (1 - (y_fn v) ^ 2) ^ 3) * (16 / (1 - (y_fn v) ^ 2) ^ 2) := by
              gcongr; norm_num at hle; exact hle
          _ = 96 * (1 - (y_fn v) ^ 2) := by field_simp; ring
          _ ≤ 96 * (16 * |v - u|) := by gcongr
          _ = 1536 * |v - u| := by ring
      · simp only [hv, ↓reduceIte, norm_zero]
        positivity
    · have h : Tendsto (fun v : ℝ => 1536 * |v - u|) (𝓝 u) (𝓝 (1536 * |u - u|)) :=
        (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).continuousAt.tendsto
      simpa using h
  · have hopen : IsOpen {v : ℝ | 1 < |y_fn v|} :=
      isOpen_lt continuous_const (continuous_abs.comp (by unfold y_fn; fun_prop))
    have heq' : deriv b_fn =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with v hv
      rw [deriv_b_fn_eq]; simp [not_lt.mpr hv.le]
    exact continuousAt_const.congr heq'.symm

lemma deriv_f0_eq (u : ℝ) : deriv f0 u = deriv b_fn u / Real.sqrt bMass := by
  unfold f0
  rw [show (fun u => b_fn u / Real.sqrt bMass) = fun u => (Real.sqrt bMass)⁻¹ * b_fn u by
    ext x; rw [div_eq_inv_mul]]
  rw [deriv_const_mul _ (differentiable_b_fn u), div_eq_inv_mul]

lemma continuous_H0 : Continuous H0 := by
  unfold H0
  have h1 : Continuous (fun s : ℝ => Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
  have h2 : Continuous f0 := continuous_b_fn.div_const _
  have h3 : Continuous (deriv f0) := by
    have : deriv f0 = fun u => deriv b_fn u / Real.sqrt bMass := funext deriv_f0_eq
    rw [this]
    exact continuous_deriv_b_fn.div_const _
  exact (Real.continuous_sqrt.comp h1).mul
    (((h2.comp h1).div_const 2).sub (h1.mul (h3.comp h1)))

lemma H0_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : H0 s = 0 := by
  unfold H0
  have hu : 1 ≤ Real.exp (-s) := Real.one_le_exp (by linarith)
  have hy : 1 ≤ |y_fn (Real.exp (-s))| := by
    unfold y_fn
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hb : b_fn (Real.exp (-s)) = 0 := b_fn_eq_zero_of_abs_ge hy
  have hdb : deriv b_fn (Real.exp (-s)) = 0 := by
    rw [deriv_b_fn_eq]; simp [not_lt.mpr hy]
  simp [f0, deriv_f0_eq, hb, hdb]

lemma H0_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : H0 s = 0 := by
  unfold H0
  have hu : Real.exp (-s) ≤ 3 / 8 := by
    have h1 : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) < 3 / 8 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    linarith
  have hy : 1 ≤ |y_fn (Real.exp (-s))| := by
    unfold y_fn
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hb : b_fn (Real.exp (-s)) = 0 := b_fn_eq_zero_of_abs_ge hy
  have hdb : deriv b_fn (Real.exp (-s)) = 0 := by
    rw [deriv_b_fn_eq]; simp [not_lt.mpr hy]
  simp [f0, deriv_f0_eq, hb, hdb]

lemma H0_log_two_pos (hbMass : 0 < bMass) : 0 < H0 (Real.log 2) := by
  unfold H0
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  dsimp only
  rw [hexp]
  have hy : y_fn (1 / 2) = 0 := by unfold y_fn; ring
  have hlt : |y_fn (1 / 2)| < 1 := by rw [hy, abs_zero]; norm_num
  have hb : b_fn (1 / 2) = Real.exp (-1) := by
    unfold b_fn
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hy]
    norm_num
  have hdb : deriv b_fn (1 / 2) = 0 := by
    rw [deriv_b_fn_eq, ite_eq_left_iff.mpr (fun h => absurd hlt h), hy]; simp
  rw [deriv_f0_eq, hdb, zero_div, mul_zero, sub_zero]
  unfold f0
  rw [hb]
  positivity

lemma integrable_H0 : Integrable H0 := by
  have hsupp : HasCompactSupport H0 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro s hs
    simp only [Function.mem_support, ne_eq] at hs
    constructor
    · by_contra h; exact hs (H0_eq_zero_of_le_zero (le_of_not_ge h))
    · by_contra h; exact hs (H0_eq_zero_of_one_le (le_of_not_ge h))
  exact continuous_H0.integrable_of_hasCompactSupport hsupp

lemma v0_eq_H0 {N : ℕ} (hN : 0 < (N : ℝ)) (t : ℝ) :
    v0 N t = ((H0 (t + Real.log (N : ℝ)) / (S * w N t) : ℝ) : ℂ) := by
  unfold v0 H0
  have hu : Real.exp (-t) / (N : ℝ) = Real.exp (-(t + Real.log (N : ℝ))) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hN, div_eq_mul_inv]
  dsimp only
  rw [hu]

/-! ### Section 2: Strip Blaschke product `B m z` -/

def Strip : Set ℂ := {z : ℂ | -(1 / 48 : ℝ) < z.re ∧ z.re < 7 / 48}

lemma isOpen_Strip : IsOpen Strip := by
  change IsOpen ({z : ℂ | -(1 / 48 : ℝ) < z.re} ∩ {z : ℂ | z.re < 7 / 48})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

noncomputable def zeta (z : ℂ) : ℂ :=
  Complex.exp (6 * Real.pi * Complex.I * (z + (1 / 48 : ℂ)))

lemma zeta_arg_eq (z : ℂ) :
    6 * (Real.pi : ℂ) * Complex.I * (z + (1 / 48 : ℂ)) =
      ((-6 * Real.pi * z.im : ℝ) : ℂ) + ((6 * Real.pi * (z.re + 1 / 48) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

lemma zeta_im_pos {z : ℂ} (hz : z ∈ Strip) : 0 < (zeta z).im := by
  unfold zeta
  rw [zeta_arg_eq, Complex.exp_add, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · have := hz.1; nlinarith [Real.pi_pos]
  · have := hz.2; nlinarith [Real.pi_pos]

lemma z_pt_mem_Strip (j : ℕ) : z_pt j ∈ Strip := by
  simp only [Strip, Set.mem_ofPred_eq, z_pt]
  have hre : ((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)).re = 1 / 9 := by
    rw [Complex.add_re, show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
    have hdiv : (Complex.I / ((j : ℂ) + 1)).re = 0 := by
      rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
      simp
    linarith
  rw [hre]
  constructor <;> norm_num

noncomputable def Bfactor (j : ℕ) (z : ℂ) : ℂ :=
  (zeta z - zeta (z_pt j)) / (zeta z - star (zeta (z_pt j)))

noncomputable def B (m : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range m, Bfactor j z

lemma Bfactor_denom_ne_zero (j : ℕ) {z : ℂ} (hz : z ∈ Strip) :
    zeta z - star (zeta (z_pt j)) ≠ 0 := by
  intro h
  have him : (zeta z - star (zeta (z_pt j))).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add] at him
  have h1 := zeta_im_pos hz
  have h2 := zeta_im_pos (z_pt_mem_Strip j)
  linarith

lemma Bfactor_norm_le_one (j : ℕ) {z : ℂ} (hz : z ∈ Strip) : ‖Bfactor j z‖ ≤ 1 := by
  unfold Bfactor
  rw [norm_div, div_le_one (norm_pos_iff.mpr (Bfactor_denom_ne_zero j hz))]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, sub_neg_eq_add]
  have h1 := zeta_im_pos hz
  have h2 := zeta_im_pos (z_pt_mem_Strip j)
  nlinarith

lemma B_norm_le_one (m : ℕ) {z : ℂ} (hz : z ∈ Strip) : ‖B m z‖ ≤ 1 := by
  induction m with
  | zero => simp [B]
  | succ n ih =>
    unfold B at ih ⊢
    rw [Finset.prod_range_succ, norm_mul]
    have h1 := Bfactor_norm_le_one n hz
    have h2 : 0 ≤ ‖∏ j ∈ Finset.range n, Bfactor j z‖ := norm_nonneg _
    nlinarith

lemma B_differentiableOn (m : ℕ) : DifferentiableOn ℂ (B m) Strip := by
  induction m with
  | zero =>
    have : B 0 = fun _ => 1 := by ext z; simp [B]
    rw [this]
    exact differentiableOn_const _
  | succ n ih =>
    have : B (n + 1) = fun z => B n z * Bfactor n z := by
      ext z; unfold B; rw [Finset.prod_range_succ]
    rw [this]
    refine ih.mul ?_
    have hzeta : Differentiable ℂ zeta := by
      unfold zeta; fun_prop
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w => zeta w - zeta (z_pt n)) z :=
      (hzeta z).sub (differentiableAt_const _)
    have h2 : DifferentiableAt ℂ (fun w => zeta w - star (zeta (z_pt n))) z :=
      (hzeta z).sub (differentiableAt_const _)
    exact (h1.div h2 (Bfactor_denom_ne_zero n hz)).differentiableWithinAt

lemma B_eq_zero_of_lt {m j : ℕ} (hj : j < m) : B m (z_pt j) = 0 := by
  unfold B
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
  simp [Bfactor]

lemma norm_zeta (z : ℂ) : ‖zeta z‖ = Real.exp (-6 * Real.pi * z.im) := by
  unfold zeta
  rw [zeta_arg_eq, Complex.norm_exp]
  congr 1
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im]
  ring

lemma Bfactor_sub_one_norm_le (j : ℕ) {y : ℝ} (hy : y ≤ -1) :
    ‖Bfactor j ((y : ℂ) * Complex.I) - 1‖ ≤ 4 * Real.exp (6 * Real.pi * y) := by
  have hz : ((y : ℂ) * Complex.I) ∈ Strip := by
    simp only [Strip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    constructor <;> norm_num
  have hden := Bfactor_denom_ne_zero j hz
  have hsub : Bfactor j ((y : ℂ) * Complex.I) - 1 =
      (star (zeta (z_pt j)) - zeta (z_pt j)) / (zeta ((y : ℂ) * Complex.I) - star (zeta (z_pt j))) := by
    unfold Bfactor
    field_simp [hden]
    ring
  rw [hsub, norm_div]
  have hz1 : ‖zeta ((y : ℂ) * Complex.I)‖ = Real.exp (-6 * Real.pi * y) := by
    rw [norm_zeta]
    simp
  have hz2 : ‖zeta (z_pt j)‖ ≤ 1 := by
    rw [norm_zeta]
    apply Real.exp_le_one_iff.mpr
    have him : 0 < (z_pt j).im := by
      unfold z_pt
      rw [Complex.add_im, show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.ofReal_im,
        zero_add, show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
      simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      positivity
    nlinarith [Real.pi_pos]
  have hstar : ‖star (zeta (z_pt j))‖ = ‖zeta (z_pt j)‖ := norm_star _
  have hnum : ‖star (zeta (z_pt j)) - zeta (z_pt j)‖ ≤ 2 := by
    calc ‖star (zeta (z_pt j)) - zeta (z_pt j)‖
        ≤ ‖star (zeta (z_pt j))‖ + ‖zeta (z_pt j)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [hstar]; linarith
      _ = 2 := by norm_num
  have hbig : 2 ≤ Real.exp (-6 * Real.pi * y) := by
    have h1 : 1 ≤ -6 * Real.pi * y := by nlinarith [Real.two_le_pi]
    have h2 : (-6 * Real.pi * y) + 1 ≤ Real.exp (-6 * Real.pi * y) :=
      Real.add_one_le_exp _
    linarith
  have hden_ge : Real.exp (-6 * Real.pi * y) / 2 ≤ ‖zeta ((y : ℂ) * Complex.I) - star (zeta (z_pt j))‖ := by
    have htri := norm_sub_norm_le (zeta ((y : ℂ) * Complex.I)) (star (zeta (z_pt j)))
    rw [hz1, hstar] at htri
    linarith
  have hpos : 0 < Real.exp (-6 * Real.pi * y) / 2 := by positivity
  calc ‖star (zeta (z_pt j)) - zeta (z_pt j)‖ / ‖zeta ((y : ℂ) * Complex.I) - star (zeta (z_pt j))‖
      ≤ 2 / (Real.exp (-6 * Real.pi * y) / 2) := by
        exact div_le_div₀ (by norm_num) hnum hpos hden_ge
    _ = 4 * Real.exp (6 * Real.pi * y) := by
        rw [show (6 * Real.pi * y : ℝ) = -(-6 * Real.pi * y) by ring, Real.exp_neg]
        field_simp
        ring

lemma B_sub_one_norm_le (m : ℕ) {y : ℝ} (hy : y ≤ -1) :
    ‖B m ((y : ℂ) * Complex.I) - 1‖ ≤ 4 * (m : ℝ) * Real.exp (6 * Real.pi * y) := by
  have hz : ((y : ℂ) * Complex.I) ∈ Strip := by
    simp only [Strip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    constructor <;> norm_num
  induction m with
  | zero => simp [B]
  | succ n ih =>
    have hprod : B (n + 1) ((y : ℂ) * Complex.I) =
        Bfactor n ((y : ℂ) * Complex.I) * B n ((y : ℂ) * Complex.I) := by
      unfold B
      rw [Finset.prod_range_succ, mul_comm]
    rw [hprod]
    have hsplit : Bfactor n ((y : ℂ) * Complex.I) * B n ((y : ℂ) * Complex.I) - 1 =
        (Bfactor n ((y : ℂ) * Complex.I) - 1) * B n ((y : ℂ) * Complex.I) +
        (B n ((y : ℂ) * Complex.I) - 1) := by ring
    rw [hsplit]
    calc ‖(Bfactor n ((y : ℂ) * Complex.I) - 1) * B n ((y : ℂ) * Complex.I) +
            (B n ((y : ℂ) * Complex.I) - 1)‖
        ≤ ‖(Bfactor n ((y : ℂ) * Complex.I) - 1) * B n ((y : ℂ) * Complex.I)‖ +
            ‖B n ((y : ℂ) * Complex.I) - 1‖ := norm_add_le _ _
      _ = ‖Bfactor n ((y : ℂ) * Complex.I) - 1‖ * ‖B n ((y : ℂ) * Complex.I)‖ +
            ‖B n ((y : ℂ) * Complex.I) - 1‖ := by rw [norm_mul]
      _ ≤ ‖Bfactor n ((y : ℂ) * Complex.I) - 1‖ * 1 + ‖B n ((y : ℂ) * Complex.I) - 1‖ := by
            gcongr; exact B_norm_le_one n hz
      _ ≤ 4 * Real.exp (6 * Real.pi * y) + 4 * (n : ℝ) * Real.exp (6 * Real.pi * y) := by
            rw [mul_one]; linarith [Bfactor_sub_one_norm_le n hy, ih]
      _ = 4 * ((n + 1 : ℕ) : ℝ) * Real.exp (6 * Real.pi * y) := by
            push_cast; ring

/-! ### Section 3: Test function `h_test`, contour shift, weighted L2 bound, and orthogonality -/

noncomputable def F_gauss (y₀ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z + (y₀ : ℂ) * Complex.I) ^ 2)

lemma norm_F_gauss (y₀ σ y : ℝ) :
    ‖F_gauss y₀ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp (σ ^ 2 - (y + y₀) ^ 2) := by
  unfold F_gauss
  rw [Complex.norm_exp]
  congr 1
  simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

noncomputable def h_integrand (N m : ℕ) (y₀ t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z * ((t + Real.log (N : ℝ) : ℝ) : ℂ)) * B m z * F_gauss y₀ z

lemma norm_h_integrand_le {N m : ℕ} {y₀ t σ y : ℝ}
    (hσ1 : -(1 / 48 : ℝ) < σ) (hσ2 : σ < 7 / 48) :
    ‖h_integrand N m y₀ t ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-σ * (t + Real.log (N : ℝ)) + σ ^ 2 - (y + y₀) ^ 2) := by
  have hz : ((σ : ℂ) + (y : ℂ) * Complex.I) ∈ Strip := by
    simp only [Strip, Set.mem_ofPred_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> linarith
  unfold h_integrand
  rw [norm_mul, norm_mul, norm_F_gauss]
  have hexp : ‖Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) *
      ((t + Real.log (N : ℝ) : ℝ) : ℂ))‖ = Real.exp (-σ * (t + Real.log (N : ℝ))) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hexp]
  have hB := B_norm_le_one m hz
  calc Real.exp (-σ * (t + Real.log (N : ℝ))) * ‖B m ((σ : ℂ) + (y : ℂ) * Complex.I)‖ *
        Real.exp (σ ^ 2 - (y + y₀) ^ 2)
      ≤ Real.exp (-σ * (t + Real.log (N : ℝ))) * 1 * Real.exp (σ ^ 2 - (y + y₀) ^ 2) := by
        gcongr
    _ = Real.exp (-σ * (t + Real.log (N : ℝ)) + σ ^ 2 - (y + y₀) ^ 2) := by
        rw [mul_one, ← Real.exp_add]; congr 1; ring

lemma integrable_h_integrand_vertical {N m : ℕ} {y₀ t σ : ℝ}
    (hσ1 : -(1 / 48 : ℝ) < σ) (hσ2 : σ < 7 / 48) :
    Integrable (fun y : ℝ => h_integrand N m y₀ t ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hcont : Continuous (fun y : ℝ => h_integrand N m y₀ t ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    have hmap : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    have hB : Continuous (fun y : ℝ => B m ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
      refine (B_differentiableOn m).continuousOn.comp_continuous hmap fun y => ?_
      simp only [Strip, Set.mem_ofPred_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      constructor <;> linarith
    unfold h_integrand F_gauss
    fun_prop
  have hdom : Integrable (fun y : ℝ =>
      Real.exp (-σ * (t + Real.log (N : ℝ)) + σ ^ 2) * Real.exp (-(y + y₀) ^ 2)) := by
    have hgauss : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
    have hshift : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2)) := by
      simpa using hgauss.comp_add_right y₀
    exact hshift.const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  calc ‖h_integrand N m y₀ t ((σ : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ Real.exp (-σ * (t + Real.log (N : ℝ)) + σ ^ 2 - (y + y₀) ^ 2) :=
        norm_h_integrand_le hσ1 hσ2
    _ = Real.exp (-σ * (t + Real.log (N : ℝ)) + σ ^ 2) * Real.exp (-(y + y₀) ^ 2) := by
        rw [← Real.exp_add, sub_eq_add_neg]

noncomputable def h_sigma (N m : ℕ) (y₀ σ t : ℝ) : ℂ :=
  ∫ y : ℝ, h_integrand N m y₀ t ((σ : ℂ) + (y : ℂ) * Complex.I)

lemma h_sigma_eq {N m : ℕ} {y₀ t σ₁ σ₂ : ℝ}
    (h1a : 0 ≤ σ₁) (h1b : σ₁ ≤ 13 / 96) (h2a : 0 ≤ σ₂) (h2b : σ₂ ≤ 13 / 96) :
    h_sigma N m y₀ σ₁ t = h_sigma N m y₀ σ₂ t := by
  have hdiff : DifferentiableOn ℂ (h_integrand N m y₀ t) Strip := by
    unfold h_integrand F_gauss
    have h1 : Differentiable ℂ (fun z : ℂ => Complex.exp (-z * ((t + Real.log (N : ℝ) : ℝ) : ℂ))) := by
      fun_prop
    have h2 : Differentiable ℂ (fun z : ℂ => Complex.exp ((z + (y₀ : ℂ) * Complex.I) ^ 2)) := by
      fun_prop
    exact (h1.differentiableOn.mul (B_differentiableOn m)).mul h2.differentiableOn
  have hrect : ∀ R : ℝ,
      (((∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        ∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) +
        Complex.I • ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₁ : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    intro R
    have hsub : Set.uIcc σ₁ σ₂ ×ℂ Set.uIcc (-R) R ⊆ Strip := by
      intro z hz
      have hx : z.re ∈ Set.uIcc σ₁ σ₂ := hz.1
      rw [Set.mem_uIcc] at hx
      simp only [Strip, Set.mem_ofPred_eq]
      rcases hx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> constructor <;> linarith
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (h_integrand N m y₀ t) ((σ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
      ((σ₂ : ℂ) + ((R : ℝ) : ℂ) * Complex.I) ?_
    · simpa [Complex.add_re, Complex.add_im] using h0
    · refine hdiff.mono ?_
      simpa [Complex.add_re, Complex.add_im] using hsub
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    set C : ℝ := Real.exp (|t + Real.log (N : ℝ)| + 1)
    refine squeeze_zero_norm' (a := fun R : ℝ => C * |σ₂ - σ₁| * Real.exp (-(R - |y₀|) ^ 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop |y₀|] with R hR
      have hbound : ∀ x ∈ Set.uIoc σ₁ σ₂,
          ‖h_integrand N m y₀ t ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤
            C * Real.exp (-(R - |y₀|) ^ 2) := by
        intro x hx
        have hx' := Set.uIoc_subset_uIcc hx
        rw [Set.mem_uIcc] at hx'
        have hx1 : -(1 / 48 : ℝ) < x := by rcases hx' with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have hx2 : x < 7 / 48 := by rcases hx' with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have hx0 : 0 ≤ x := by rcases hx' with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have hxhi : x ≤ 1 := by rcases hx' with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
        have h1 := norm_h_integrand_le (N := N) (m := m) (y₀ := y₀) (t := t) (y := sgn * R) hx1 hx2
        have hsq1 : x ^ 2 ≤ 1 := by nlinarith
        have hlin : -x * (t + Real.log (N : ℝ)) ≤ |t + Real.log (N : ℝ)| := by
          have : |-x * (t + Real.log (N : ℝ))| = x * |t + Real.log (N : ℝ)| := by
            rw [abs_mul, abs_neg, abs_of_nonneg hx0]
          have hle1 : x * |t + Real.log (N : ℝ)| ≤ 1 * |t + Real.log (N : ℝ)| := by
            gcongr
          linarith [le_abs_self (-x * (t + Real.log (N : ℝ)))]
        have hsq2 : (R - |y₀|) ^ 2 ≤ (sgn * R + y₀) ^ 2 := by
          have habs : R - |y₀| ≤ |sgn * R + y₀| := by
            have htri := abs_sub_abs_le_abs_sub (sgn * R) (-y₀)
            rw [sub_neg_eq_add, abs_mul, hsgn, one_mul, abs_neg,
              abs_of_nonneg (le_trans (abs_nonneg y₀) hR)] at htri
            exact htri
          have := pow_le_pow_left₀ (by linarith) habs 2
          rwa [sq_abs] at this
        calc ‖h_integrand N m y₀ t ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖
            ≤ Real.exp (-x * (t + Real.log (N : ℝ)) + x ^ 2 - (sgn * R + y₀) ^ 2) := h1
          _ ≤ Real.exp (|t + Real.log (N : ℝ)| + 1 - (R - |y₀|) ^ 2) := by
              apply Real.exp_le_exp.mpr; linarith
          _ = C * Real.exp (-(R - |y₀|) ^ 2) := by
              rw [← Real.exp_add, sub_eq_add_neg]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      linarith
    · have htend : Tendsto (fun R : ℝ => -(R - |y₀|) ^ 2) atTop atBot := by
        have h1 : Tendsto (fun R : ℝ => R - |y₀|) atTop atTop :=
          tendsto_id.atTop_add tendsto_const_nhds
        exact tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1)
      have hexp : Tendsto (fun R : ℝ => Real.exp (-(R - |y₀|) ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp htend
      simpa using hexp.const_mul (C * |σ₂ - σ₁|)
  have htop : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    simpa using hhoriz 1 (by norm_num)
  have hbot : Tendsto (fun R : ℝ => ∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    simpa using hhoriz (-1) (by norm_num)
  have hv1 : Tendsto (fun R : ℝ => ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (h_sigma N m y₀ σ₁ t)) :=
    intervalIntegral_tendsto_integral (integrable_h_integrand_vertical (by linarith) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have hv2 : Tendsto (fun R : ℝ => ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (h_sigma N m y₀ σ₂ t)) :=
    intervalIntegral_tendsto_integral (integrable_h_integrand_vertical (by linarith) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun R : ℝ =>
      (((∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        ∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) +
        Complex.I • ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (((0 - 0) + Complex.I • h_sigma N m y₀ σ₂ t) - Complex.I • h_sigma N m y₀ σ₁ t)) :=
    ((hbot.sub htop).add (hv2.const_smul Complex.I)).sub (hv1.const_smul Complex.I)
  have hzero : (((0 - 0) + Complex.I • h_sigma N m y₀ σ₂ t) - Complex.I • h_sigma N m y₀ σ₁ t) = 0 := by
    have hconst : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
    have heq : (fun R : ℝ =>
      (((∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        ∫ x in σ₁..σ₂, h_integrand N m y₀ t ((x : ℂ) + ((R : ℝ) : ℂ) * Complex.I)) +
        Complex.I • ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • ∫ y in (-R)..R, h_integrand N m y₀ t ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) = fun _ => 0 :=
      funext hrect
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim hconst
  simp only [sub_zero, zero_add, smul_eq_mul, sub_eq_zero] at hzero
  exact (mul_left_cancel₀ Complex.I_ne_zero hzero).symm

noncomputable def h_test (N m : ℕ) (y₀ t : ℝ) : ℂ := h_sigma N m y₀ 0 t

lemma h_test_norm_le_zero (N m : ℕ) (y₀ t : ℝ) :
    ‖h_test N m y₀ t‖ ≤ Real.sqrt Real.pi := by
  unfold h_test h_sigma
  calc ‖∫ y : ℝ, h_integrand N m y₀ t ((0 : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ∫ y : ℝ, ‖h_integrand N m y₀ t ((0 : ℂ) + (y : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, Real.exp (-(y + y₀) ^ 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun y => ?_)
        · have hgauss : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) :=
            integrable_exp_neg_mul_sq (by norm_num)
          simpa using hgauss.comp_add_right y₀
        · have h1 := norm_h_integrand_le (N := N) (m := m) (y₀ := y₀) (t := t) (σ := 0) (y := y)
            (by norm_num) (by norm_num)
          simpa using h1
    _ = Real.sqrt Real.pi := by
        rw [integral_add_right_eq_self (fun y : ℝ => Real.exp (-y ^ 2))]
        have := integral_gaussian (1 : ℝ)
        simpa using this

lemma h_test_norm_le_right (N m : ℕ) (y₀ t : ℝ) :
    ‖h_test N m y₀ t‖ ≤ 2 * Real.sqrt Real.pi * Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) := by
  unfold h_test
  rw [h_sigma_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num : (13 / 96 : ℝ) ≤ 13 / 96)]
  unfold h_sigma
  have hexp_le : Real.exp ((13 / 96 : ℝ) ^ 2) ≤ 2 := by
    have h1 : (13 / 96 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
    have h2 : Real.exp ((13 / 96 : ℝ) ^ 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (1 / 2) ≤ 2 := by
      have h4 : (-1 / 2 : ℝ) + 1 ≤ Real.exp (-1 / 2) := Real.add_one_le_exp (-1 / 2)
      have h5 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
        rw [← Real.exp_neg]; convert h4 using 1 <;> norm_num
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)] at h5
      linarith
    linarith
  calc ‖∫ y : ℝ, h_integrand N m y₀ t (((13 / 96 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ∫ y : ℝ, ‖h_integrand N m y₀ t (((13 / 96 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, (Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) * Real.exp ((13 / 96 : ℝ) ^ 2)) *
          Real.exp (-(y + y₀) ^ 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun y => ?_)
        · have hgauss : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) :=
            integrable_exp_neg_mul_sq (by norm_num)
          exact (by simpa using hgauss.comp_add_right y₀ : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2))).const_mul _
        · have h1 := norm_h_integrand_le (N := N) (m := m) (y₀ := y₀) (t := t) (σ := 13 / 96) (y := y)
            (by norm_num) (by norm_num)
          calc ‖h_integrand N m y₀ t (((13 / 96 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
              ≤ Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ)) + (13 / 96 : ℝ) ^ 2 - (y + y₀) ^ 2) := h1
            _ = (Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) * Real.exp ((13 / 96 : ℝ) ^ 2)) *
                Real.exp (-(y + y₀) ^ 2) := by
                rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
    _ = (Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) * Real.exp ((13 / 96 : ℝ) ^ 2)) *
          Real.sqrt Real.pi := by
        rw [integral_const_mul, integral_add_right_eq_self (fun y : ℝ => Real.exp (-y ^ 2))]
        have := integral_gaussian (1 : ℝ)
        simpa using this
    _ ≤ 2 * Real.sqrt Real.pi * Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) := by
        have hpos1 : 0 ≤ Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) := (Real.exp_pos _).le
        have hpos2 : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
        have hmul : Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) * Real.exp ((13 / 96 : ℝ) ^ 2) ≤
            Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left hexp_le hpos1
        have hmul2 := mul_le_mul_of_nonneg_right hmul hpos2
        linarith

lemma continuous_h_test (N m : ℕ) (y₀ : ℝ) : Continuous (h_test N m y₀) := by
  unfold h_test h_sigma
  refine continuous_of_dominated (bound := fun y : ℝ => Real.exp (-(y + y₀) ^ 2)) ?_ ?_ ?_ ?_
  · intro t
    exact (integrable_h_integrand_vertical (N := N) (m := m) (y₀ := y₀) (t := t) (σ := 0)
      (by norm_num) (by norm_num)).aestronglyMeasurable
  · intro t
    filter_upwards with y
    have h1 := norm_h_integrand_le (N := N) (m := m) (y₀ := y₀) (t := t) (σ := 0) (y := y)
      (by norm_num) (by norm_num)
    simpa using h1
  · have hgauss : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    simpa using hgauss.comp_add_right y₀
  · filter_upwards with y
    unfold h_integrand F_gauss
    fun_prop

lemma integrableOn_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)

lemma h_weighted_L2_integrable_and_le {N m : ℕ} {y₀ : ℝ} (hN : Real.exp 10 < (N : ℝ)) :
    Integrable (fun t : ℝ => w N t * ‖h_test N m y₀ t‖ ^ 2) ∧
    ∫ t : ℝ, w N t * ‖h_test N m y₀ t‖ ^ 2 ≤ 27 * Real.pi * Real.log (N : ℝ) := by
  have hlog_gt : 10 < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 10) hN
    rwa [Real.log_exp] at this
  have halpha_pos : 0 < alpha N := by unfold alpha; positivity
  have halpha_lt : 2 * alpha N < 1 / 5 := by
    unfold alpha; rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  let bound : ℝ → ℝ := fun s =>
    if s ≤ 0 then Real.pi * (Real.exp (2 * alpha N * s) + Real.exp ((1 / 4 : ℝ) * s))
    else 4 * Real.pi * (Real.exp (-(1 / 15 : ℝ) * s) + Real.exp (-(1 / 48 : ℝ) * s))
  have hbound_int_left : IntegrableOn (fun s : ℝ =>
      Real.pi * (Real.exp (2 * alpha N * s) + Real.exp ((1 / 4 : ℝ) * s))) (Set.Iic 0) := by
    have h1 := integrableOn_exp_mul_Iic (by linarith : 0 < 2 * alpha N) (0 : ℝ)
    have h2 := integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 4) (0 : ℝ)
    exact (h1.add h2).const_mul Real.pi
  have hbound_int_right : IntegrableOn (fun s : ℝ =>
      4 * Real.pi * (Real.exp (-(1 / 15 : ℝ) * s) + Real.exp (-(1 / 48 : ℝ) * s))) (Set.Ioi 0) := by
    have h1 := integrableOn_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 15)
    have h2 := integrableOn_exp_neg_Ioi (by norm_num : (0 : ℝ) < 1 / 48)
    exact (h1.add h2).const_mul (4 * Real.pi)
  have hbound_int : Integrable bound := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine hbound_int_left.congr_fun (fun s hs => ?_) measurableSet_Iic
      simp [bound, Set.mem_Iic.mp hs]
    · refine hbound_int_right.congr_fun (fun s hs => ?_) measurableSet_Ioi
      simp [bound, not_le.mpr (Set.mem_Ioi.mp hs)]
  have hpt : ∀ s : ℝ, w N (s - Real.log (N : ℝ)) * ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2 ≤ bound s := by
    intro s
    have hw_eq : w N (s - Real.log (N : ℝ)) =
        Real.exp (-2) * Real.exp (2 * alpha N * s) +
        Real.exp (-(1 / 4 : ℝ) * Real.log (N : ℝ)) * Real.exp ((1 / 4 : ℝ) * s) := by
      unfold w alpha beta
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      · congr 1; field_simp [show Real.log (N : ℝ) ≠ 0 by linarith]; ring
      · congr 1; ring
    have hw_le : w N (s - Real.log (N : ℝ)) ≤
        Real.exp (2 * alpha N * s) + Real.exp ((1 / 4 : ℝ) * s) := by
      rw [hw_eq]
      have h1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : Real.exp (-(1 / 4 : ℝ) * Real.log (N : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos (2 * alpha N * s), Real.exp_pos ((1 / 4 : ℝ) * s)]
    by_cases hs : s ≤ 0
    · simp only [bound, hs, ↓reduceIte]
      have hh : ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2 ≤ Real.pi := by
        have h1 := h_test_norm_le_zero N m y₀ (s - Real.log (N : ℝ))
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rwa [Real.sq_sqrt Real.pi_pos.le] at this
      have hw_nn : 0 ≤ w N (s - Real.log (N : ℝ)) := by unfold w; positivity
      calc w N (s - Real.log (N : ℝ)) * ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2
          ≤ w N (s - Real.log (N : ℝ)) * Real.pi := by gcongr
        _ ≤ (Real.exp (2 * alpha N * s) + Real.exp ((1 / 4 : ℝ) * s)) * Real.pi := by gcongr
        _ = Real.pi * (Real.exp (2 * alpha N * s) + Real.exp ((1 / 4 : ℝ) * s)) := by ring
    · simp only [bound, hs, ↓reduceIte]
      have hspos : 0 < s := not_le.mp hs
      have hh : ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2 ≤
          4 * Real.pi * Real.exp (-(13 / 48 : ℝ) * s) := by
        have h1 := h_test_norm_le_right N m y₀ (s - Real.log (N : ℝ))
        have h2 : (s - Real.log (N : ℝ)) + Real.log (N : ℝ) = s := by ring
        rw [h2] at h1
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2
            ≤ (2 * Real.sqrt Real.pi * Real.exp (-(13 / 96 : ℝ) * s)) ^ 2 := hsq
          _ = 4 * (Real.sqrt Real.pi) ^ 2 * (Real.exp (-(13 / 96 : ℝ) * s) * Real.exp (-(13 / 96 : ℝ) * s)) := by ring
          _ = 4 * Real.pi * Real.exp (-(13 / 48 : ℝ) * s) := by
              rw [Real.sq_sqrt Real.pi_pos.le, ← Real.exp_add]; congr 2; ring
      have hw_nn : 0 ≤ w N (s - Real.log (N : ℝ)) := by unfold w; positivity
      calc w N (s - Real.log (N : ℝ)) * ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2
          ≤ (Real.exp (2 * alpha N * s) + Real.exp ((1 / 4 : ℝ) * s)) *
              (4 * Real.pi * Real.exp (-(13 / 48 : ℝ) * s)) := by gcongr
        _ = 4 * Real.pi * (Real.exp (2 * alpha N * s) * Real.exp (-(13 / 48 : ℝ) * s) +
              Real.exp ((1 / 4 : ℝ) * s) * Real.exp (-(13 / 48 : ℝ) * s)) := by ring
        _ = 4 * Real.pi * (Real.exp ((2 * alpha N - 13 / 48) * s) +
              Real.exp ((1 / 4 - 13 / 48) * s)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            exact congrArg₂ (· + ·) (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))
        _ ≤ 4 * Real.pi * (Real.exp (-(1 / 15 : ℝ) * s) + Real.exp (-(1 / 48 : ℝ) * s)) := by
            gcongr
            · nlinarith
            · nlinarith
  have hcont_shift : Continuous (fun s : ℝ =>
      w N (s - Real.log (N : ℝ)) * ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2) := by
    have hsub : Continuous (fun s : ℝ => s - Real.log (N : ℝ)) := continuous_id.sub continuous_const
    have hw_c : Continuous (w N) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact (hw_c.comp hsub).mul (((continuous_h_test N m y₀).comp hsub).norm.pow 2)
  have hint_shift : Integrable (fun s : ℝ =>
      w N (s - Real.log (N : ℝ)) * ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2) := by
    refine hbound_int.mono' hcont_shift.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (by unfold w; positivity)]
    exact hpt s
  have hint : Integrable (fun t : ℝ => w N t * ‖h_test N m y₀ t‖ ^ 2) := by
    have := hint_shift.comp_add_right (Real.log (N : ℝ))
    simpa [add_sub_cancel_right] using this
  refine ⟨hint, ?_⟩
  have hshift_eq : ∫ t : ℝ, w N t * ‖h_test N m y₀ t‖ ^ 2 =
      ∫ s : ℝ, w N (s - Real.log (N : ℝ)) * ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2 :=
    (integral_sub_right_eq_self (fun t : ℝ => w N t * ‖h_test N m y₀ t‖ ^ 2) (Real.log (N : ℝ))).symm
  rw [hshift_eq]
  have hbound_val : ∫ s : ℝ, bound s =
      Real.pi * (Real.log (N : ℝ) / 2 + 4) + 4 * Real.pi * (15 + 48) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hbound_int.integrableOn) (hbound_int.integrableOn)]
    have hL : ∫ s in Set.Iic (0 : ℝ), bound s = Real.pi * (Real.log (N : ℝ) / 2 + 4) := by
      have hcongr : ∫ s in Set.Iic (0 : ℝ), bound s =
          ∫ s in Set.Iic (0 : ℝ), Real.pi * (Real.exp (2 * alpha N * s) + Real.exp ((1 / 4 : ℝ) * s)) :=
        setIntegral_congr_fun measurableSet_Iic (fun s hs => by simp [bound, Set.mem_Iic.mp hs])
      rw [hcongr, integral_const_mul, integral_add
        (integrableOn_exp_mul_Iic (by linarith) 0) (integrableOn_exp_mul_Iic (by norm_num) 0)]
      rw [integral_exp_mul_Iic (by linarith : 0 < 2 * alpha N) 0,
        integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 4) 0]
      simp only [mul_zero, Real.exp_zero]
      unfold alpha
      field_simp [show Real.log (N : ℝ) ≠ 0 by linarith]
    have hR : ∫ s in Set.Ioi (0 : ℝ), bound s = 4 * Real.pi * (15 + 48) := by
      have hcongr : ∫ s in Set.Ioi (0 : ℝ), bound s =
          ∫ s in Set.Ioi (0 : ℝ), 4 * Real.pi * (Real.exp (-(1 / 15 : ℝ) * s) + Real.exp (-(1 / 48 : ℝ) * s)) :=
        setIntegral_congr_fun measurableSet_Ioi (fun s hs => by simp [bound, not_le.mpr (Set.mem_Ioi.mp hs)])
      rw [hcongr, integral_const_mul, integral_add
        (integrableOn_exp_neg_Ioi (by norm_num)) (integrableOn_exp_neg_Ioi (by norm_num))]
      rw [integral_exp_mul_Ioi (by norm_num : -(1 / 15 : ℝ) < 0) 0,
        integral_exp_mul_Ioi (by norm_num : -(1 / 48 : ℝ) < 0) 0]
      simp only [mul_zero, Real.exp_zero]
      norm_num
    rw [hL, hR]
  calc ∫ s : ℝ, w N (s - Real.log (N : ℝ)) * ‖h_test N m y₀ (s - Real.log (N : ℝ))‖ ^ 2
      ≤ ∫ s : ℝ, bound s := integral_mono hint_shift hbound_int hpt
    _ = Real.pi * (Real.log (N : ℝ) / 2 + 4) + 4 * Real.pi * (15 + 48) := hbound_val
    _ ≤ 27 * Real.pi * Real.log (N : ℝ) := by nlinarith [Real.pi_pos]

noncomputable def g_inv_fn (N m : ℕ) (y₀ ξ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) *
  B m (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
  F_gauss y₀ (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
  Complex.exp (-(((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * ((Real.log (N : ℝ) : ℝ) : ℂ))

lemma integrable_exp_ninth_mul_h_test (N m : ℕ) (y₀ : ℝ) :
    Integrable (fun t : ℝ => Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) * h_test N m y₀ t) := by
  let dom : ℝ → ℝ := fun s =>
    if s ≤ 0 then Real.sqrt Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) * Real.exp ((1 / 9 : ℝ) * s)
    else 2 * Real.sqrt Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) * Real.exp (-(7 / 288 : ℝ) * s)
  have hdom_int : Integrable dom := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · have hL : IntegrableOn (fun s : ℝ =>
          Real.sqrt Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) * Real.exp ((1 / 9 : ℝ) * s))
          (Set.Iic 0) := (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 9) 0).const_mul _
      exact hL.congr_fun (fun s hs => by simp [dom, Set.mem_Iic.mp hs]) measurableSet_Iic
    · have hR : IntegrableOn (fun s : ℝ =>
          2 * Real.sqrt Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) * Real.exp (-(7 / 288 : ℝ) * s))
          (Set.Ioi 0) := (integrableOn_exp_neg_Ioi (by norm_num : (0 : ℝ) < 7 / 288)).const_mul _
      exact hR.congr_fun (fun s hs => by simp [dom, not_le.mpr (Set.mem_Ioi.mp hs)]) measurableSet_Ioi
  have hdom_shift : Integrable (fun t : ℝ => dom (t + Real.log (N : ℝ))) :=
    hdom_int.comp_add_right (Real.log (N : ℝ))
  have hcont_prod : Continuous (fun t : ℝ => Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) * h_test N m y₀ t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_h_test N m y₀)
  refine hdom_shift.mono' hcont_prod.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : ((1 / 9 : ℂ) * (t : ℂ)).re = (1 / 9 : ℝ) * t := by
    rw [show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  by_cases hs : t + Real.log (N : ℝ) ≤ 0
  · simp only [dom, hs, ↓reduceIte]
    calc Real.exp ((1 / 9 : ℝ) * t) * ‖h_test N m y₀ t‖
        ≤ Real.exp ((1 / 9 : ℝ) * t) * Real.sqrt Real.pi := by
          gcongr; exact h_test_norm_le_zero N m y₀ t
      _ = Real.sqrt Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) *
          Real.exp ((1 / 9 : ℝ) * (t + Real.log (N : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add, mul_comm (Real.sqrt Real.pi)]; congr 2; ring
  · simp only [dom, hs, ↓reduceIte]
    calc Real.exp ((1 / 9 : ℝ) * t) * ‖h_test N m y₀ t‖
        ≤ Real.exp ((1 / 9 : ℝ) * t) *
            (2 * Real.sqrt Real.pi * Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ)))) := by
          gcongr; exact h_test_norm_le_right N m y₀ t
      _ = 2 * Real.sqrt Real.pi *
            (Real.exp ((1 / 9 : ℝ) * t) * Real.exp (-(13 / 96 : ℝ) * (t + Real.log (N : ℝ)))) := by ring
      _ = 2 * Real.sqrt Real.pi *
            (Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) * Real.exp (-(7 / 288 : ℝ) * (t + Real.log (N : ℝ)))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = 2 * Real.sqrt Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) *
            Real.exp (-(7 / 288 : ℝ) * (t + Real.log (N : ℝ))) := by ring

lemma g_inv_fn_continuous (N m : ℕ) (y₀ : ℝ) : Continuous (g_inv_fn N m y₀) := by
  have hmap : Continuous (fun ξ : ℝ => ((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hB : Continuous (fun ξ : ℝ => B m (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    refine (B_differentiableOn m).continuousOn.comp_continuous hmap fun ξ => ?_
    simp only [Strip, Set.mem_ofPred_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> norm_num
  unfold g_inv_fn F_gauss
  exact ((continuous_const.mul hB).mul
    (Complex.continuous_exp.comp ((hmap.add continuous_const).pow 2))).mul
    (Complex.continuous_exp.comp (hmap.neg.mul continuous_const))

lemma g_inv_fn_integrable (N m : ℕ) (y₀ : ℝ) : Integrable (g_inv_fn N m y₀) := by
  have hdom : Integrable (fun ξ : ℝ =>
      (2 * Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ) + (1 / 9 : ℝ) ^ 2)) *
      Real.exp (-(2 * Real.pi * ξ + y₀) ^ 2)) := by
    have h1 : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2)) := by
      have hgauss : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) :=
        integrable_exp_neg_mul_sq (by norm_num)
      simpa using hgauss.comp_add_right y₀
    have h2 := h1.comp_mul_left' (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    exact h2.const_mul _
  refine hdom.mono' (g_inv_fn_continuous N m y₀).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  have hz : (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ∈ Strip := by
    simp only [Strip, Set.mem_ofPred_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> norm_num
  unfold g_inv_fn
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_F_gauss, Complex.norm_exp]
  have hre : (-(((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
      ((Real.log (N : ℝ) : ℝ) : ℂ)).re = -(1 / 9 : ℝ) * Real.log (N : ℝ) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  have hB : ‖B m (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 :=
    B_norm_le_one m hz
  calc 2 * Real.pi * ‖B m (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)‖ *
        Real.exp ((1 / 9 : ℝ) ^ 2 - (2 * Real.pi * ξ + y₀) ^ 2) *
        Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ))
      ≤ 2 * Real.pi * 1 * Real.exp ((1 / 9 : ℝ) ^ 2 - (2 * Real.pi * ξ + y₀) ^ 2) *
        Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ)) := by gcongr
    _ = 2 * Real.pi * (Real.exp ((1 / 9 : ℝ) ^ 2 - (2 * Real.pi * ξ + y₀) ^ 2) *
        Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ))) := by ring
    _ = 2 * Real.pi * (Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ) + (1 / 9 : ℝ) ^ 2) *
        Real.exp (-(2 * Real.pi * ξ + y₀) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = 2 * Real.pi * Real.exp (-(1 / 9 : ℝ) * Real.log (N : ℝ) + (1 / 9 : ℝ) ^ 2) *
        Real.exp (-(2 * Real.pi * ξ + y₀) ^ 2) := by ring

lemma fourier_g_inv_fn_eq (N m : ℕ) (y₀ t : ℝ) :
    𝓕 (g_inv_fn N m y₀) t = Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) * h_test N m y₀ t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold h_test
  rw [h_sigma_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num : (1 / 9 : ℝ) ≤ 13 / 96)]
  unfold h_sigma
  rw [← integral_const_mul]
  have hchg := Measure.integral_comp_mul_left (g := fun y : ℝ =>
    Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) * h_integrand N m y₀ t (((1 / 9 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    (a := 2 * Real.pi)
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)] at hchg
  have hmul : ∫ ξ : ℝ, ((2 * Real.pi : ℝ) : ℂ) *
      (Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) *
        h_integrand N m y₀ t (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) =
      ∫ y : ℝ, Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) *
        h_integrand N m y₀ t (((1 / 9 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    rw [integral_const_mul, hchg, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  rw [← hmul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [smul_eq_mul, g_inv_fn, h_integrand]
  have hexp : Complex.exp (↑(-2 * Real.pi * ξ * t) * Complex.I) *
      Complex.exp (-(((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * ((Real.log (N : ℝ) : ℝ) : ℂ)) =
      Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) *
      Complex.exp (-(((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        ((t + Real.log (N : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp (↑(-2 * Real.pi * ξ * t) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) *
          B m (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          F_gauss y₀ (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * ((Real.log (N : ℝ) : ℝ) : ℂ)))
      = ((2 * Real.pi : ℝ) : ℂ) *
        B m (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        F_gauss y₀ (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (↑(-2 * Real.pi * ξ * t) * Complex.I) *
          Complex.exp (-(((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * ((Real.log (N : ℝ) : ℝ) : ℂ))) := by
        ring
    _ = ((2 * Real.pi : ℝ) : ℂ) *
        (Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) *
          (Complex.exp (-(((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            ((t + Real.log (N : ℝ) : ℝ) : ℂ)) *
            B m (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            F_gauss y₀ (((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))) := by
        rw [hexp]; ring

lemma h_test_orthog {N m j : ℕ} {y₀ : ℝ} (hj : j < m) :
    ∫ t : ℝ, Complex.exp (z_pt j * (t : ℂ)) * h_test N m y₀ t = 0 := by
  have hg_cont : Continuous (g_inv_fn N m y₀) := g_inv_fn_continuous N m y₀
  have hg_int : Integrable (g_inv_fn N m y₀) := g_inv_fn_integrable N m y₀
  have hFg_eq : ∀ t : ℝ, 𝓕 (g_inv_fn N m y₀) t = Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) * h_test N m y₀ t :=
    fourier_g_inv_fn_eq N m y₀
  have hFg_int : Integrable (𝓕 (g_inv_fn N m y₀)) := by
    rw [show 𝓕 (g_inv_fn N m y₀) = fun t : ℝ => Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) * h_test N m y₀ t from
      funext hFg_eq]
    exact integrable_exp_ninth_mul_h_test N m y₀
  have hinv := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) (1 / (2 * Real.pi * ((j : ℝ) + 1)))
  have hRHS : g_inv_fn N m y₀ (1 / (2 * Real.pi * ((j : ℝ) + 1))) = 0 := by
    unfold g_inv_fn
    have harg : ((1 / 9 : ℝ) : ℂ) + ((2 * Real.pi * (1 / (2 * Real.pi * ((j : ℝ) + 1))) : ℝ) : ℂ) * Complex.I =
        z_pt j := by
      unfold z_pt
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hreal : 2 * Real.pi * (1 / (2 * Real.pi * ((j : ℝ) + 1))) = 1 / ((j : ℝ) + 1) := by
        field_simp [hpi, hjpos]
      rw [hreal]
      push_cast
      ring
    rw [harg, B_eq_zero_of_lt hj]
    simp
  rw [hRHS] at hinv
  rw [← hinv]
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [hFg_eq t, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hjpos : ((j : ℝ) + 1) ≠ 0 := by positivity
  unfold z_pt
  have hreal : -2 * Real.pi * t * -(1 / (2 * Real.pi * ((j : ℝ) + 1))) = t / ((j : ℝ) + 1) := by
    field_simp [hpi, hjpos]
  rw [hreal]
  push_cast
  ring

/-! ### Section 4: Cauchy-Schwarz, Fubini, and `Phi` decay bound -/

noncomputable def H0_hat (y : ℝ) : ℂ :=
  ∫ s : ℝ, ((H0 s : ℝ) : ℂ) * Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)

noncomputable def Phi (y₀ : ℝ) : ℂ :=
  ∫ y : ℝ, ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y

lemma norm_H0_hat_le (y : ℝ) : ‖H0_hat y‖ ≤ ∫ s : ℝ, |H0 s| := by
  unfold H0_hat
  calc ‖∫ s : ℝ, ((H0 s : ℝ) : ℂ) * Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)‖
      ≤ ∫ s : ℝ, ‖((H0 s : ℝ) : ℂ) * Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s : ℝ, |H0 s| := by
        congr 1; ext s
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (ae_of_all _ fun t => by simp [Finset.sum_insert ha])

lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ t : ℝ, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum' s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t : ℝ => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma inner_v0_h_le {N m : ℕ} {c : Fin m → ℂ} {y₀ : ℝ}
    (hN : Real.exp 10 < (N : ℝ))
    (herr_int : Integrable (fun t : ℝ => w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2))
    (herr_le : ∫ t : ℝ, w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2 ≤ ((Real.log (N : ℝ)) ^ 8)⁻¹) :
    ‖∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ)‖ ≤
      14 * Real.pi * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
  have hlog_gt : 10 < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 10) hN
    rwa [Real.log_exp] at this
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos 10) hN
  have ⟨hw_int, hw_le⟩ := h_weighted_L2_integrable_and_le (m := m) (y₀ := y₀) hN
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hk_term_int : ∀ j : Fin m,
      Integrable (fun t : ℝ => (c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)) := by
    intro j
    have heq : (fun t : ℝ => (c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)) =
        fun t : ℝ => (c j / (S : ℂ)) * star (Complex.exp (z_pt j.val * (t : ℂ)) * h_test N m y₀ t) := by
      ext t
      unfold k
      have hw_ne : ((w N t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold w; positivity)
      have hS_ne : ((S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
      simp only [Complex.ofReal_mul, star_mul', Complex.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal]
      field_simp [hw_ne, hS_ne]
    rw [heq]
    have hbase : Integrable (fun t : ℝ => Complex.exp (z_pt j.val * (t : ℂ)) * h_test N m y₀ t) := by
      have heq2 : (fun t : ℝ => Complex.exp (z_pt j.val * (t : ℂ)) * h_test N m y₀ t) =
          fun t : ℝ => Complex.exp (((t / ((j.val : ℝ) + 1) : ℝ) : ℂ) * Complex.I) *
            (Complex.exp ((1 / 9 : ℂ) * (t : ℂ)) * h_test N m y₀ t) := by
        ext t
        rw [← mul_assoc, ← Complex.exp_add]
        congr 1
        unfold z_pt
        push_cast
        ring
      rw [heq2]
      refine (integrable_exp_ninth_mul_h_test N m y₀).norm.mono' ?_ (ae_of_all _ fun t => ?_)
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).mul continuous_const)).mul
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (continuous_h_test N m y₀))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hbase).const_mul (c j / (S : ℂ))
  have hk_zero : ∫ t : ℝ, (∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ) = 0 := by
    have hsum_eq : (fun t : ℝ => (∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)) =
        fun t : ℝ => ∑ j : Fin m, (c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ) := by
      ext t; rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_eq]
    rw [integral_finset_sum' Finset.univ _ (fun j _ => hk_term_int j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have heq : (fun t : ℝ => (c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)) =
        fun t : ℝ => (c j / (S : ℂ)) * star (Complex.exp (z_pt j.val * (t : ℂ)) * h_test N m y₀ t) := by
      ext t
      unfold k
      have hw_ne : ((w N t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold w; positivity)
      have hS_ne : ((S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
      simp only [Complex.ofReal_mul, star_mul', Complex.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal]
      field_simp [hw_ne, hS_ne]
    rw [heq, integral_const_mul, Complex.star_def, integral_conj, h_test_orthog j.isLt, map_zero, mul_zero]
  have hv0_int : Integrable (fun t : ℝ => v0 N t * star (h_test N m y₀ t) * (w N t : ℂ)) := by
    have heq : (fun t : ℝ => v0 N t * star (h_test N m y₀ t) * (w N t : ℂ)) =
        fun t : ℝ => ((S : ℂ)⁻¹) * (((H0 (t + Real.log (N : ℝ)) : ℝ) : ℂ) * star (h_test N m y₀ t)) := by
      ext t
      rw [v0_eq_H0 hNpos]
      have hw_ne : ((w N t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold w; positivity)
      have hS_ne : ((S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
      push_cast
      field_simp [hw_ne, hS_ne]
    rw [heq]
    refine Integrable.const_mul ?_ _
    have hdom : Integrable (fun t : ℝ => Real.sqrt Real.pi * |H0 (t + Real.log (N : ℝ))|) :=
      (integrable_H0.norm.comp_add_right (Real.log (N : ℝ))).const_mul (Real.sqrt Real.pi)
    refine hdom.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((Complex.continuous_ofReal.comp (continuous_H0.comp (continuous_id.add continuous_const))).mul
        (Complex.continuous_conj.comp (continuous_h_test N m y₀))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_comm (Real.sqrt Real.pi)]
      gcongr
      exact h_test_norm_le_zero N m y₀ t
  have hsum_int : Integrable (fun t : ℝ => (∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)) := by
    have hsum_eq : (fun t : ℝ => (∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)) =
        fun t : ℝ => ∑ j : Fin m, (c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ) := by
      ext t; rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_eq]
    exact integrable_finset_sum' Finset.univ _ (fun j _ => hk_term_int j)
  have hsub_eq : ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ) =
      ∫ t : ℝ, (v0 N t - ∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ) := by
    have h1 := integral_sub hv0_int hsum_int
    rw [hk_zero, sub_zero] at h1
    rw [← h1]
    congr 1; ext t; ring
  rw [hsub_eq]
  set r : ℝ := ((Real.log (N : ℝ)) ^ 4)⁻¹
  have hr_pos : 0 < r := by positivity
  have hpt_amgm : ∀ t : ℝ,
      ‖(v0 N t - ∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)‖ ≤
        (1 / (2 * r)) * (w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2) +
        (r / 2) * (w N t * ‖h_test N m y₀ t‖ ^ 2) := by
    intro t
    have hw_pos : 0 < w N t := by unfold w; positivity
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    set a : ℝ := ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖
    set b : ℝ := ‖h_test N m y₀ t‖
    have hsq : 0 ≤ (a / Real.sqrt r - b * Real.sqrt r) ^ 2 := sq_nonneg _
    have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
    have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hab : a * b ≤ (1 / (2 * r)) * a ^ 2 + (r / 2) * b ^ 2 := by
      have h1 : 0 ≤ a ^ 2 / r - 2 * (a * b) + r * b ^ 2 := by
        have h2 : (a / Real.sqrt r - b * Real.sqrt r) ^ 2 =
            a ^ 2 / (Real.sqrt r) ^ 2 - 2 * (a * b) + (Real.sqrt r) ^ 2 * b ^ 2 := by
          field_simp [hsr_ne]; ring
        rw [hsr] at h2
        linarith
      rw [div_eq_mul_inv] at h1
      have h3 : (1 / (2 * r)) * a ^ 2 = (a ^ 2 * r⁻¹) / 2 := by field_simp [hr_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hab hw_pos.le
    linarith
  calc ‖∫ t : ℝ, (v0 N t - ∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)‖
      ≤ ∫ t : ℝ, ‖(v0 N t - ∑ j : Fin m, c j * k N j.val t) * star (h_test N m y₀ t) * (w N t : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ((1 / (2 * r)) * (w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2) +
          (r / 2) * (w N t * ‖h_test N m y₀ t‖ ^ 2)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((herr_int.const_mul _).add (hw_int.const_mul _)) (ae_of_all _ hpt_amgm)
    _ = (1 / (2 * r)) * (∫ t : ℝ, w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2) +
        (r / 2) * (∫ t : ℝ, w N t * ‖h_test N m y₀ t‖ ^ 2) := by
        rw [integral_add (herr_int.const_mul _) (hw_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 / (2 * r)) * ((Real.log (N : ℝ)) ^ 8)⁻¹ + (r / 2) * (27 * Real.pi * Real.log (N : ℝ)) := by
        gcongr
    _ ≤ 14 * Real.pi * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
        have hL_pos : 0 < Real.log (N : ℝ) := by linarith
        have h1 : (1 / (2 * r)) * ((Real.log (N : ℝ)) ^ 8)⁻¹ = ((Real.log (N : ℝ)) ^ 4)⁻¹ / 2 := by
          simp only [r]; field_simp [hL_pos.ne']
        have h2 : (r / 2) * (27 * Real.pi * Real.log (N : ℝ)) =
            (27 / 2 : ℝ) * Real.pi * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
          simp only [r]; field_simp [hL_pos.ne']
        rw [h1, h2]
        have h3 : ((Real.log (N : ℝ)) ^ 4)⁻¹ / 2 ≤ (1 / 2 : ℝ) * Real.pi * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
          have hpow : (Real.log (N : ℝ)) ^ 3 ≤ Real.pi * (Real.log (N : ℝ)) ^ 4 := by
            have : (1 : ℝ) ≤ Real.pi * Real.log (N : ℝ) := by nlinarith [Real.two_le_pi]
            have := mul_le_mul_of_nonneg_right this (pow_nonneg hL_pos.le 3)
            linarith [show (Real.pi * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 =
              Real.pi * (Real.log (N : ℝ)) ^ 4 by ring]
          have hinv : ((Real.log (N : ℝ)) ^ 4)⁻¹ ≤ Real.pi * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            have : (Real.pi * ((Real.log (N : ℝ)) ^ 3)⁻¹) * (Real.log (N : ℝ)) ^ 4 =
                Real.pi * Real.log (N : ℝ) := by field_simp [hL_pos.ne']
            rw [this]
            nlinarith [Real.two_le_pi]
          linarith
        linarith

lemma inner_v0_h_eq {N m : ℕ} {y₀ : ℝ} (hN : 0 < (N : ℝ)) :
    ((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ) =
      ∫ y : ℝ, star (B m ((y : ℂ) * Complex.I)) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y := by
  have hS_ne : ((S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← integral_const_mul]
  have h1 : (fun t : ℝ => ((S : ℝ) : ℂ) * (v0 N t * star (h_test N m y₀ t) * (w N t : ℂ))) =
      fun t : ℝ => ((H0 (t + Real.log (N : ℝ)) : ℝ) : ℂ) * star (h_test N m y₀ t) := by
    ext t
    rw [v0_eq_H0 hN]
    have hw_ne : ((w N t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold w; positivity)
    push_cast
    field_simp [hw_ne, hS_ne]
  rw [h1]
  have hshift : (∫ t : ℝ, ((H0 (t + Real.log (N : ℝ)) : ℝ) : ℂ) * star (h_test N m y₀ t)) =
      ∫ s : ℝ, ((H0 (s - Real.log (N : ℝ) + Real.log (N : ℝ)) : ℝ) : ℂ) *
        star (h_test N m y₀ (s - Real.log (N : ℝ))) :=
    (integral_sub_right_eq_self
      (fun t : ℝ => ((H0 (t + Real.log (N : ℝ)) : ℝ) : ℂ) * star (h_test N m y₀ t)) (Real.log (N : ℝ))).symm
  simp only [sub_add_cancel] at hshift
  rw [hshift]
  have hexpand : ∀ s : ℝ, ((H0 s : ℝ) : ℂ) * star (h_test N m y₀ (s - Real.log (N : ℝ))) =
      ∫ y : ℝ, ((H0 s : ℝ) : ℂ) *
        (star (B m ((y : ℂ) * Complex.I)) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)) := by
    intro s
    unfold h_test h_sigma
    rw [Complex.star_def, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    unfold h_integrand F_gauss
    simp only [Complex.ofReal_zero, zero_add, sub_add_cancel, map_mul, ← Complex.exp_conj]
    have harg1 : (starRingEnd ℂ) (-((y : ℂ) * Complex.I)) * (starRingEnd ℂ) (s : ℂ) =
        ((y * s : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_I]; ring
    have harg2 : (starRingEnd ℂ) (((y : ℂ) * Complex.I + (y₀ : ℂ) * Complex.I) ^ 2) =
        ((-(y + y₀) ^ 2 : ℝ) : ℂ) := by
      have : ((y : ℂ) * Complex.I + (y₀ : ℂ) * Complex.I) ^ 2 = ((-(y + y₀) ^ 2 : ℝ) : ℂ) := by
        rw [← add_mul, mul_pow, Complex.I_sq]; push_cast; ring
      rw [this, Complex.conj_ofReal]
    rw [harg1, harg2, Complex.ofReal_exp]
    ring
  simp_rw [hexpand]
  have hint_prod : Integrable (Function.uncurry fun s y : ℝ =>
      ((H0 s : ℝ) : ℂ) * (star (B m ((y : ℂ) * Complex.I)) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((y * s : ℝ) : ℂ) * Complex.I))) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun s y : ℝ =>
        ((H0 s : ℝ) : ℂ) * (star (B m ((y : ℂ) * Complex.I)) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((y * s : ℝ) : ℂ) * Complex.I))) := by
      have hB : Continuous (fun y : ℝ => B m ((y : ℂ) * Complex.I)) := by
        refine (B_differentiableOn m).continuousOn.comp_continuous (Complex.continuous_ofReal.mul continuous_const) fun y => ?_
        simp only [Strip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        constructor <;> norm_num
      change Continuous (fun p : ℝ × ℝ =>
        ((H0 p.1 : ℝ) : ℂ) * (star (B m ((p.2 : ℂ) * Complex.I)) * ((Real.exp (-(p.2 + y₀) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((p.2 * p.1 : ℝ) : ℂ) * Complex.I)))
      exact (Complex.continuous_ofReal.comp (continuous_H0.comp continuous_fst)).mul
        (((Complex.continuous_conj.comp (hB.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (((continuous_snd.add continuous_const).pow 2).neg)))).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_fst)).mul continuous_const)))
    have hgauss : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2)) := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      simpa using h0.comp_add_right y₀
    have hdom : Integrable (fun p : ℝ × ℝ => |H0 p.1| * Real.exp (-(p.2 + y₀) ^ 2)) (volume.prod volume) :=
      integrable_H0.norm.mul_prod hgauss
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hz : ((p.2 : ℂ) * Complex.I) ∈ Strip := by
      simp only [Strip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      constructor <;> norm_num
    simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos (Real.exp_pos _)]
    have hB : ‖B m ((p.2 : ℂ) * Complex.I)‖ ≤ 1 := B_norm_le_one m hz
    calc |H0 p.1| * (‖B m ((p.2 : ℂ) * Complex.I)‖ * Real.exp (-(p.2 + y₀) ^ 2))
        ≤ |H0 p.1| * (1 * Real.exp (-(p.2 + y₀) ^ 2)) := by gcongr
      _ = |H0 p.1| * Real.exp (-(p.2 + y₀) ^ 2) := by ring
  rw [MeasureTheory.integral_integral_swap hint_prod]
  congr 1; ext y
  unfold H0_hat
  rw [← integral_const_mul]
  congr 1; ext s; ring

lemma Phi_eq_gaussian_fourier (y₀ : ℝ) :
    Phi y₀ = ((Real.sqrt Real.pi : ℝ) : ℂ) *
      ∫ s : ℝ, ((H0 s * Real.exp (-s ^ 2 / 4) : ℝ) : ℂ) * Complex.exp (((-(y₀ * s) : ℝ) : ℂ) * Complex.I) := by
  unfold Phi H0_hat
  have hexpand : ∀ y : ℝ, ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) *
      (∫ s : ℝ, ((H0 s : ℝ) : ℂ) * Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)) =
      ∫ s : ℝ, ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * ((H0 s : ℝ) : ℂ) *
        Complex.exp (((y * s : ℝ) : ℂ) * Complex.I) := by
    intro y; rw [← integral_const_mul]; congr 1; ext s; ring
  simp_rw [hexpand]
  have hint_prod : Integrable (Function.uncurry fun y s : ℝ =>
      ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * ((H0 s : ℝ) : ℂ) *
        Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun y s : ℝ =>
        ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * ((H0 s : ℝ) : ℂ) *
          Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)) := by
      change Continuous (fun p : ℝ × ℝ =>
        ((Real.exp (-(p.1 + y₀) ^ 2) : ℝ) : ℂ) * ((H0 p.2 : ℝ) : ℂ) *
          Complex.exp (((p.1 * p.2 : ℝ) : ℂ) * Complex.I))
      exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (((continuous_fst.add continuous_const).pow 2).neg))).mul
        (Complex.continuous_ofReal.comp (continuous_H0.comp continuous_snd))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd)).mul continuous_const))
    have hgauss : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2)) := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      simpa using h0.comp_add_right y₀
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 + y₀) ^ 2) * |H0 p.2|) (volume.prod volume) :=
      hgauss.mul_prod integrable_H0.norm
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos (Real.exp_pos _)]
    exact le_rfl
  rw [MeasureTheory.integral_integral_swap hint_prod, ← integral_const_mul]
  congr 1; ext s
  have hshift : (∫ y : ℝ, ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * ((H0 s : ℝ) : ℂ) *
        Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)) =
      ∫ u : ℝ, ((Real.exp (-(u - y₀ + y₀) ^ 2) : ℝ) : ℂ) * ((H0 s : ℝ) : ℂ) *
        Complex.exp ((((u - y₀) * s : ℝ) : ℂ) * Complex.I) :=
    (integral_sub_right_eq_self (fun y : ℝ =>
      ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * ((H0 s : ℝ) : ℂ) *
        Complex.exp (((y * s : ℝ) : ℂ) * Complex.I)) y₀).symm
  simp only [sub_add_cancel] at hshift
  rw [hshift]
  have hinner : (fun u : ℝ => ((Real.exp (-u ^ 2) : ℝ) : ℂ) * ((H0 s : ℝ) : ℂ) *
        Complex.exp ((((u - y₀) * s : ℝ) : ℂ) * Complex.I)) =
      fun u : ℝ => (((H0 s : ℝ) : ℂ) * Complex.exp (((-(y₀ * s) : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)) := by
    ext u
    rw [Complex.ofReal_exp]
    have h1 : Complex.exp ((((u - y₀) * s : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(y₀ * s) : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((-u ^ 2 : ℝ) : ℂ) = Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2) := by
      congr 1; push_cast; ring
    rw [h1, h2]
    ring
  rw [hinner, integral_const_mul]
  have hfg := fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (s : ℂ)
  rw [hfg]
  have hsqrt : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hexp : Complex.exp (-(s : ℂ) ^ 2 / (4 * 1)) = ((Real.exp (-s ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hsqrt, hexp, Complex.ofReal_mul]
  ring

lemma Phi_neg (y₀ : ℝ) : Phi (-y₀) = star (Phi y₀) := by
  rw [Phi_eq_gaussian_fourier (-y₀), Phi_eq_gaussian_fourier y₀]
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← integral_conj]
  refine congrArg (((Real.sqrt Real.pi : ℝ) : ℂ) * ·) ?_
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_I]

lemma Phi_norm_le_of_hyp {A N m : ℕ} {c : Fin m → ℂ} {y₀ : ℝ}
    (hN : Real.exp 10 < (N : ℝ))
    (hm : (m : ℝ) ≤ (Real.log (N : ℝ)) ^ A)
    (herr_int : Integrable (fun t : ℝ => w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2))
    (herr_le : ∫ t : ℝ, w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2 ≤ ((Real.log (N : ℝ)) ^ 8)⁻¹)
    (hY1 : 1 ≤ ((A + 4 : ℝ) / (6 * Real.pi)) * Real.log (Real.log (N : ℝ)))
    (hy₀ : ((A + 4 : ℝ) / (6 * Real.pi)) * Real.log (Real.log (N : ℝ)) +
      4 * Real.sqrt (Real.log (Real.log (N : ℝ))) ≤ y₀) :
    ‖Phi y₀‖ ≤ (14 * Real.pi * S + 8 * Real.sqrt (2 * Real.pi) * ∫ s : ℝ, |H0 s|) *
      ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
  have hlog_gt : 10 < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 10) hN
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos 10) hN
  set M0 : ℝ := ∫ s : ℝ, |H0 s|
  have hM0_nn : 0 ≤ M0 := integral_nonneg (fun _ => abs_nonneg _)
  set Y : ℝ := ((A + 4 : ℝ) / (6 * Real.pi)) * Real.log (Real.log (N : ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have h1 : ‖((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ)‖ ≤
      14 * Real.pi * S * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    have hle := inner_v0_h_le (c := c) (y₀ := y₀) hN herr_int herr_le
    nlinarith
  have hPhi_int : Integrable (fun y : ℝ => ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y) := by
    have hcont : Continuous (fun y : ℝ => ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y) := by
      have hH_cont : Continuous H0_hat := by
        unfold H0_hat
        refine continuous_of_dominated (bound := fun s => |H0 s|) ?_ ?_ integrable_H0.norm ?_
        · intro y
          exact ((Complex.continuous_ofReal.comp continuous_H0).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))).aestronglyMeasurable
        · intro y; filter_upwards with s
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
        · filter_upwards with s; fun_prop
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (((continuous_id.add continuous_const).pow 2).neg))).mul hH_cont
    have hgauss : Integrable (fun y : ℝ => M0 * Real.exp (-(y + y₀) ^ 2)) := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      exact (by simpa using h0.comp_add_right y₀ : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2))).const_mul M0
    refine hgauss.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm M0]
    gcongr
    exact norm_H0_hat_le y
  have hBPhi_int : Integrable (fun y : ℝ =>
      star (B m ((y : ℂ) * Complex.I)) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y) := by
    have hB_cont : Continuous (fun y : ℝ => star (B m ((y : ℂ) * Complex.I))) := by
      refine Complex.continuous_conj.comp ((B_differentiableOn m).continuousOn.comp_continuous
        (Complex.continuous_ofReal.mul continuous_const) fun y => ?_)
      simp only [Strip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      constructor <;> norm_num
    refine hPhi_int.norm.mono' ((hB_cont.aestronglyMeasurable.mul hPhi_int.aestronglyMeasurable).congr (ae_of_all _ fun y => by dsimp only [Pi.mul_apply]; rw [mul_assoc])) (ae_of_all _ fun y => ?_)
    have hz : ((y : ℂ) * Complex.I) ∈ Strip := by
      simp only [Strip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      constructor <;> norm_num
    rw [mul_assoc, norm_mul, norm_star]
    calc ‖B m ((y : ℂ) * Complex.I)‖ * ‖((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖
        ≤ 1 * ‖((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖ := by
          gcongr; exact B_norm_le_one m hz
      _ = ‖((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖ := one_mul _
  have hdiff_eq : Phi y₀ - ((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ) =
      ∫ y : ℝ, (1 - star (B m ((y : ℂ) * Complex.I))) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y := by
    rw [inner_v0_h_eq hNpos]
    unfold Phi
    rw [← integral_sub hPhi_int hBPhi_int]
    congr 1; ext y; ring
  have hrem_le : ‖Phi y₀ - ((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ)‖ ≤
      8 * Real.sqrt (2 * Real.pi) * M0 * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
    rw [hdiff_eq]
    have hpt : ∀ y : ℝ,
        ‖(1 - star (B m ((y : ℂ) * Complex.I))) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖ ≤
          (4 * M0 * ((Real.log (N : ℝ)) ^ 4)⁻¹) * Real.exp (-(y + y₀) ^ 2 / 2) := by
      intro y
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hH := norm_H0_hat_le y
      by_cases hy : y ≤ -Y
      · have hy1 : y ≤ -1 := by linarith
        have hB1 : ‖1 - star (B m ((y : ℂ) * Complex.I))‖ ≤ 4 * (m : ℝ) * Real.exp (6 * Real.pi * y) := by
          have : 1 - star (B m ((y : ℂ) * Complex.I)) = -star (B m ((y : ℂ) * Complex.I) - 1) := by
            simp
          rw [this, norm_neg, norm_star]
          exact B_sub_one_norm_le m hy1
        have hexpY : Real.exp (6 * Real.pi * y) ≤ ((Real.log (N : ℝ)) ^ (A + 4))⁻¹ := by
          have hle : 6 * Real.pi * y ≤ -((A + 4 : ℝ) * Real.log (Real.log (N : ℝ))) := by
            have hYeq : 6 * Real.pi * Y = (A + 4 : ℝ) * Real.log (Real.log (N : ℝ)) := by
              simp only [Y]; field_simp [Real.pi_pos.ne']
            nlinarith [Real.pi_pos]
          calc Real.exp (6 * Real.pi * y)
              ≤ Real.exp (-((A + 4 : ℝ) * Real.log (Real.log (N : ℝ)))) := Real.exp_le_exp.mpr hle
            _ = ((Real.log (N : ℝ)) ^ (A + 4))⁻¹ := by
                rw [Real.exp_neg, show ((A + 4 : ℝ) * Real.log (Real.log (N : ℝ))) =
                  (((A + 4 : ℕ) : ℝ) * Real.log (Real.log (N : ℝ))) by push_cast; rfl,
                  Real.exp_nat_mul, Real.exp_log hlog_pos]
        have hm_prod : (m : ℝ) * ((Real.log (N : ℝ)) ^ (A + 4))⁻¹ ≤ ((Real.log (N : ℝ)) ^ 4)⁻¹ := by
          calc (m : ℝ) * ((Real.log (N : ℝ)) ^ (A + 4))⁻¹
              ≤ (Real.log (N : ℝ)) ^ A * ((Real.log (N : ℝ)) ^ (A + 4))⁻¹ := by gcongr
            _ = ((Real.log (N : ℝ)) ^ 4)⁻¹ := by
                rw [pow_add]; field_simp [hlog_pos.ne']
        have hB2 : ‖1 - star (B m ((y : ℂ) * Complex.I))‖ ≤ 4 * ((Real.log (N : ℝ)) ^ 4)⁻¹ := by
          calc ‖1 - star (B m ((y : ℂ) * Complex.I))‖
              ≤ 4 * (m : ℝ) * Real.exp (6 * Real.pi * y) := hB1
            _ ≤ 4 * (m : ℝ) * ((Real.log (N : ℝ)) ^ (A + 4))⁻¹ := by gcongr
            _ = 4 * ((m : ℝ) * ((Real.log (N : ℝ)) ^ (A + 4))⁻¹) := by ring
            _ ≤ 4 * ((Real.log (N : ℝ)) ^ 4)⁻¹ := by gcongr
        have hexp_half : Real.exp (-(y + y₀) ^ 2) ≤ Real.exp (-(y + y₀) ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (y + y₀)]
        calc ‖1 - star (B m ((y : ℂ) * Complex.I))‖ * Real.exp (-(y + y₀) ^ 2) * ‖H0_hat y‖
            ≤ (4 * ((Real.log (N : ℝ)) ^ 4)⁻¹) * Real.exp (-(y + y₀) ^ 2 / 2) * M0 := by gcongr
          _ = (4 * M0 * ((Real.log (N : ℝ)) ^ 4)⁻¹) * Real.exp (-(y + y₀) ^ 2 / 2) := by ring
      · have hz : ((y : ℂ) * Complex.I) ∈ Strip := by
          simp only [Strip, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          constructor <;> norm_num
        have hB2 : ‖1 - star (B m ((y : ℂ) * Complex.I))‖ ≤ 2 := by
          calc ‖1 - star (B m ((y : ℂ) * Complex.I))‖
              ≤ ‖(1 : ℂ)‖ + ‖star (B m ((y : ℂ) * Complex.I))‖ := norm_sub_le _ _
            _ = 1 + ‖B m ((y : ℂ) * Complex.I)‖ := by rw [norm_one, norm_star]
            _ ≤ 1 + 1 := by linarith [B_norm_le_one m hz]
            _ = 2 := by norm_num
        have hy_gt : 4 * Real.sqrt (Real.log (Real.log (N : ℝ))) < y + y₀ := by linarith
        have hsq : 16 * Real.log (Real.log (N : ℝ)) ≤ (y + y₀) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hy_gt.le 2
          calc 16 * Real.log (Real.log (N : ℝ))
              = (4 * Real.sqrt (Real.log (Real.log (N : ℝ)))) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hloglog_pos.le]; norm_num
            _ ≤ (y + y₀) ^ 2 := h1
        have hexp_split : Real.exp (-(y + y₀) ^ 2) ≤
            ((Real.log (N : ℝ)) ^ 8)⁻¹ * Real.exp (-(y + y₀) ^ 2 / 2) := by
          have hle : -(y + y₀) ^ 2 ≤ -(8 * Real.log (Real.log (N : ℝ))) + -(y + y₀) ^ 2 / 2 := by linarith
          calc Real.exp (-(y + y₀) ^ 2)
              ≤ Real.exp (-(8 * Real.log (Real.log (N : ℝ))) + -(y + y₀) ^ 2 / 2) := Real.exp_le_exp.mpr hle
            _ = Real.exp (-(8 * Real.log (Real.log (N : ℝ)))) * Real.exp (-(y + y₀) ^ 2 / 2) := Real.exp_add _ _
            _ = ((Real.log (N : ℝ)) ^ 8)⁻¹ * Real.exp (-(y + y₀) ^ 2 / 2) := by
                congr 1
                rw [Real.exp_neg, show (8 * Real.log (Real.log (N : ℝ))) =
                  ((8 : ℕ) : ℝ) * Real.log (Real.log (N : ℝ)) by norm_num,
                  Real.exp_nat_mul, Real.exp_log hlog_pos]
        have hpow_le : ((Real.log (N : ℝ)) ^ 8)⁻¹ ≤ ((Real.log (N : ℝ)) ^ 4)⁻¹ := by
          apply inv_anti₀ (by positivity)
          exact pow_le_pow_right₀ (by linarith) (by norm_num)
        calc ‖1 - star (B m ((y : ℂ) * Complex.I))‖ * Real.exp (-(y + y₀) ^ 2) * ‖H0_hat y‖
            ≤ 2 * (((Real.log (N : ℝ)) ^ 8)⁻¹ * Real.exp (-(y + y₀) ^ 2 / 2)) * M0 := by gcongr
          _ ≤ 4 * (((Real.log (N : ℝ)) ^ 4)⁻¹ * Real.exp (-(y + y₀) ^ 2 / 2)) * M0 := by
              gcongr; norm_num
          _ = (4 * M0 * ((Real.log (N : ℝ)) ^ 4)⁻¹) * Real.exp (-(y + y₀) ^ 2 / 2) := by ring
    have hdom_int : Integrable (fun y : ℝ =>
        (4 * M0 * ((Real.log (N : ℝ)) ^ 4)⁻¹) * Real.exp (-(y + y₀) ^ 2 / 2)) := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
        integrable_exp_neg_mul_sq (by norm_num)
      have h1 : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2 / 2)) := by
        have := h0.comp_add_right y₀
        convert this using 1; ext y; congr 1; ring
      exact h1.const_mul _
    calc ‖∫ y : ℝ, (1 - star (B m ((y : ℂ) * Complex.I))) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖
        ≤ ∫ y : ℝ, ‖(1 - star (B m ((y : ℂ) * Complex.I))) * ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (4 * M0 * ((Real.log (N : ℝ)) ^ 4)⁻¹) * Real.exp (-(y + y₀) ^ 2 / 2) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_int (ae_of_all _ hpt)
      _ = (4 * M0 * ((Real.log (N : ℝ)) ^ 4)⁻¹) * Real.sqrt (2 * Real.pi) := by
          rw [integral_const_mul]
          congr 1
          rw [show (fun y : ℝ => Real.exp (-(y + y₀) ^ 2 / 2)) =
            (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * (y + y₀) ^ 2)) by ext y; congr 1; ring]
          rw [integral_add_right_eq_self (fun y : ℝ => Real.exp (-(1 / 2 : ℝ) * y ^ 2))]
          have := integral_gaussian (1 / 2 : ℝ)
          rw [this]; congr 1; ring
      _ ≤ 8 * Real.sqrt (2 * Real.pi) * M0 * ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
          have hpow : ((Real.log (N : ℝ)) ^ 4)⁻¹ ≤ ((Real.log (N : ℝ)) ^ 3)⁻¹ := by
            apply inv_anti₀ (by positivity)
            exact pow_le_pow_right₀ (by linarith) (by norm_num)
          have h1 : 4 * M0 * ((Real.log (N : ℝ)) ^ 4)⁻¹ * Real.sqrt (2 * Real.pi) ≤
              4 * M0 * ((Real.log (N : ℝ)) ^ 3)⁻¹ * Real.sqrt (2 * Real.pi) := by gcongr
          have h2 : 0 ≤ 4 * M0 * ((Real.log (N : ℝ)) ^ 3)⁻¹ * Real.sqrt (2 * Real.pi) := by positivity
          linarith
  have htri : ‖Phi y₀‖ ≤
      ‖Phi y₀ - ((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ)‖ +
      ‖((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ)‖ := by
    have := norm_add_le (Phi y₀ - ((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ))
      (((S : ℝ) : ℂ) * ∫ t : ℝ, v0 N t * star (h_test N m y₀ t) * (w N t : ℂ))
    simpa using this
  linarith

/-! ### Section 5: Exponential decay of `Phi` and analytic continuation contradiction -/

lemma Phi_exp_decay_of_hyp {A N₀ : ℕ}
    (hN₀ : Real.exp 10 < (N₀ : ℝ))
    (hmain : ∀ N : ℕ, N₀ ≤ N →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (Real.log (N : ℝ)) ^ A ∧
        ∃ c : Fin m → ℂ,
          Integrable (fun t : ℝ => w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2) ∧
          ∫ t : ℝ, w N t * ‖v0 N t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2 ≤ ((Real.log (N : ℝ)) ^ 8)⁻¹) :
    ∃ (η C : ℝ), 0 < η ∧ 0 < C ∧ ∀ y₀ : ℝ, ‖Phi y₀‖ ≤ C * Real.exp (-η * |y₀|) := by
  set η : ℝ := 6 * Real.pi / ((A : ℝ) + 5)
  have hη_pos : 0 < η := by positivity
  set C0 : ℝ := 14 * Real.pi * S + 8 * Real.sqrt (2 * Real.pi) * ∫ s : ℝ, |H0 s|
  have hC0_nn : 0 ≤ C0 := by
    have hM0 : 0 ≤ ∫ s : ℝ, |H0 s| := integral_nonneg (fun _ => abs_nonneg _)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    positivity
  -- Pick Y₀ large enough so that for all y₀ ≥ Y₀, N = ⌊exp(exp(η * y₀))⌋ satisfies all side conditions
  set Y₀ : ℝ := max 100 (max ((Real.log (Real.log ((N₀ : ℝ) + 2)) + 1) / η) ((24 * Real.pi) ^ 2 / η))
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlarge : ∀ y₀ : ℝ, Y₀ ≤ y₀ → ‖Phi y₀‖ ≤ (8 * C0) * Real.exp (-η * y₀) := by
    intro y₀ hy₀
    have hy₀_ge1 : (Real.log (Real.log ((N₀ : ℝ) + 2)) + 1) / η ≤ y₀ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy₀
    have hy₀_ge2 : (24 * Real.pi) ^ 2 / η ≤ y₀ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy₀
    have hηy_ge_sq : (24 * Real.pi) ^ 2 ≤ η * y₀ := by
      rw [div_le_iff₀ hη_pos] at hy₀_ge2
      linarith
    have hηy_ge_10 : 10 ≤ η * y₀ := by
      have h1 : (24 * Real.pi) ^ 2 ≥ 10 := by nlinarith [Real.two_le_pi]
      linarith
    set X : ℝ := Real.exp (Real.exp (η * y₀))
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans (Real.exp_pos 10) hN₀
    have hlogN₀ : 10 < Real.log ((N₀ : ℝ) + 2) := by
      have : Real.exp 10 < (N₀ : ℝ) + 2 := by linarith
      have := Real.log_lt_log (Real.exp_pos 10) this
      rwa [Real.log_exp] at this
    have hX_ge_N₀ : (N₀ : ℝ) + 2 ≤ X := by
      have h1 : Real.log (Real.log ((N₀ : ℝ) + 2)) < η * y₀ := by
        have : Real.log (Real.log ((N₀ : ℝ) + 2)) + 1 ≤ η * y₀ := by
          rwa [div_le_iff₀ hη_pos, mul_comm] at hy₀_ge1
        linarith
      have h2 : Real.log ((N₀ : ℝ) + 2) < Real.exp (η * y₀) := by
        have := Real.exp_lt_exp.mpr h1
        rwa [Real.exp_log (by linarith)] at this
      have h3 : (N₀ : ℝ) + 2 < Real.exp (Real.exp (η * y₀)) := by
        have := Real.exp_lt_exp.mpr h2
        rwa [Real.exp_log (by linarith)] at this
      exact h3.le
    set N : ℕ := Nat.floor X
    have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le (Real.exp_pos _).le
    have hX_lt_N1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have hN_ge_N₀ : N₀ ≤ N := by
      have : (N₀ : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast this.le
    have hN_gt_exp10 : Real.exp 10 < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN_ge_N₀)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos 10) hN_gt_exp10
    have hlogN_le : Real.log (N : ℝ) ≤ Real.exp (η * y₀) := by
      have := Real.log_le_log hN_pos hN_le_X
      rwa [Real.log_exp] at this
    have hlogN_ge_half : (1 / 2 : ℝ) * Real.exp (η * y₀) ≤ Real.log (N : ℝ) := by
      have hX_ge_2 : 2 ≤ X := by linarith
      have hN_ge_halfX : X / 2 ≤ (N : ℝ) := by linarith
      have h1 := Real.log_le_log (by positivity : 0 < X / 2) hN_ge_halfX
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
        have := Real.log_le_log (by norm_num) h2
        rwa [Real.log_exp] at this
      have hexp_ge_2 : 2 ≤ Real.exp (η * y₀) := by
        have := Real.add_one_le_exp (η * y₀)
        linarith
      linarith
    have hloglogN_le : Real.log (Real.log (N : ℝ)) ≤ η * y₀ := by
      have hlogN_pos : 0 < Real.log (N : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos 10) hN_gt_exp10
        rw [Real.log_exp] at this; linarith
      have := Real.log_le_log hlogN_pos hlogN_le
      rwa [Real.log_exp] at this
    have hloglogN_ge : 6 * Real.pi ≤ Real.log (Real.log (N : ℝ)) := by
      have h1 : Real.exp (6 * Real.pi) ≤ (1 / 2 : ℝ) * Real.exp (η * y₀) := by
        have h2 : 6 * Real.pi + 1 ≤ η * y₀ := by
          have : (24 * Real.pi) ^ 2 ≥ 6 * Real.pi + 1 := by nlinarith [Real.two_le_pi]
          linarith
        have h3 : Real.exp (6 * Real.pi + 1) ≤ Real.exp (η * y₀) := Real.exp_le_exp.mpr h2
        rw [Real.exp_add] at h3
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [Real.exp_pos (6 * Real.pi)]
      have h2 := Real.log_le_log (Real.exp_pos _) (le_trans h1 hlogN_ge_half)
      rwa [Real.log_exp] at h2
    have hY1 : 1 ≤ ((A + 4 : ℝ) / (6 * Real.pi)) * Real.log (Real.log (N : ℝ)) := by
      have h1 : (6 * Real.pi : ℝ) ≤ (A + 4 : ℝ) * Real.log (Real.log (N : ℝ)) := by
        have hA4 : (1 : ℝ) ≤ (A : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) A]
        nlinarith [Real.pi_pos]
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      exact h1
    have hy₀_cond : ((A + 4 : ℝ) / (6 * Real.pi)) * Real.log (Real.log (N : ℝ)) +
        4 * Real.sqrt (Real.log (Real.log (N : ℝ))) ≤ y₀ := by
      have hsqrt_le : 4 * Real.sqrt (Real.log (Real.log (N : ℝ))) ≤
          (1 / (6 * Real.pi)) * (η * y₀) := by
        have hsq : (4 * Real.sqrt (Real.log (Real.log (N : ℝ)))) ^ 2 ≤ ((1 / (6 * Real.pi)) * (η * y₀)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith [Real.pi_pos])]
          have h1 : 16 * Real.log (Real.log (N : ℝ)) ≤ 16 * (η * y₀) := by linarith
          have h2 : 16 * (η * y₀) ≤ (1 / (6 * Real.pi)) ^ 2 * (η * y₀) ^ 2 := by
            have h3 : (24 * Real.pi) ^ 2 * (η * y₀) ≤ (η * y₀) ^ 2 := by
              nlinarith [hηy_ge_sq, hηy_ge_10]
            have h4 : (1 / (6 * Real.pi)) ^ 2 * ((24 * Real.pi) ^ 2 * (η * y₀)) = 16 * (η * y₀) := by
              field_simp [Real.pi_pos.ne']; ring
            have h5 : (1 / (6 * Real.pi)) ^ 2 * ((24 * Real.pi) ^ 2 * (η * y₀)) ≤
                (1 / (6 * Real.pi)) ^ 2 * (η * y₀) ^ 2 := by
              gcongr
            linarith
          linarith [show ((1 / (6 * Real.pi)) * (η * y₀)) ^ 2 = (1 / (6 * Real.pi)) ^ 2 * (η * y₀) ^ 2 by ring]
        have hnn : 0 ≤ 1 / (6 * Real.pi) * (η * y₀) := by positivity
        nlinarith [Real.sqrt_nonneg (Real.log (Real.log (N : ℝ))), hnn]
      have hmain_part : ((A + 4 : ℝ) / (6 * Real.pi)) * Real.log (Real.log (N : ℝ)) ≤
          ((A + 4 : ℝ) / (6 * Real.pi)) * (η * y₀) := by
        have hnn : 0 ≤ (A + 4 : ℝ) / (6 * Real.pi) := by positivity
        exact mul_le_mul_of_nonneg_left hloglogN_le hnn
      have hsum_eq : ((A + 4 : ℝ) / (6 * Real.pi)) * (η * y₀) + (1 / (6 * Real.pi)) * (η * y₀) = y₀ := by
        simp only [η]
        have hA5 : ((A : ℝ) + 5) ≠ 0 := by positivity
        field_simp [Real.pi_pos.ne', hA5]
        ring
      linarith
    obtain ⟨m, _, hm_le, c, herr_int, herr_le⟩ := hmain N hN_ge_N₀
    have hPhi := Phi_norm_le_of_hyp hN_gt_exp10 hm_le herr_int herr_le hY1 hy₀_cond
    have hinv_le : ((Real.log (N : ℝ)) ^ 3)⁻¹ ≤ 8 * Real.exp (-η * y₀) := by
      have hpow : ((1 / 2 : ℝ) * Real.exp (η * y₀)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hlogN_ge_half 3
      have hinv1 : ((Real.log (N : ℝ)) ^ 3)⁻¹ ≤ (((1 / 2 : ℝ) * Real.exp (η * y₀)) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) hpow
      have hsimp : (((1 / 2 : ℝ) * Real.exp (η * y₀)) ^ 3)⁻¹ = 8 * Real.exp (-3 * (η * y₀)) := by
        rw [mul_pow, mul_inv, show ((1 / 2 : ℝ) ^ 3)⁻¹ = 8 by norm_num,
          ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 2; push_cast; ring
      rw [hsimp] at hinv1
      have hexp_le : Real.exp (-3 * (η * y₀)) ≤ Real.exp (-η * y₀) := by
        apply Real.exp_le_exp.mpr; linarith
      linarith
    calc ‖Phi y₀‖
        ≤ C0 * ((Real.log (N : ℝ)) ^ 3)⁻¹ := hPhi
      _ ≤ C0 * (8 * Real.exp (-η * y₀)) := by gcongr
      _ = 8 * C0 * Real.exp (-η * y₀) := by ring
  set M0 : ℝ := ∫ s : ℝ, |H0 s|
  have hM0_nn : 0 ≤ M0 := integral_nonneg (fun _ => abs_nonneg _)
  have hPhi_unif : ∀ y₀ : ℝ, ‖Phi y₀‖ ≤ Real.sqrt Real.pi * M0 := by
    intro y₀
    unfold Phi
    calc ‖∫ y : ℝ, ((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖
        ≤ ∫ y : ℝ, ‖((Real.exp (-(y + y₀) ^ 2) : ℝ) : ℂ) * H0_hat y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, M0 * Real.exp (-(y + y₀) ^ 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun y => ?_)
          · have h0 : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
            exact (by simpa using h0.comp_add_right y₀ : Integrable (fun y : ℝ => Real.exp (-(y + y₀) ^ 2))).const_mul M0
          · dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm M0]
            gcongr; exact norm_H0_hat_le y
      _ = M0 * Real.sqrt Real.pi := by
          rw [integral_const_mul, integral_add_right_eq_self (fun y : ℝ => Real.exp (-y ^ 2))]
          have hgi : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
            have := integral_gaussian (1 : ℝ); simpa using this
          rw [hgi]
      _ = Real.sqrt Real.pi * M0 := mul_comm _ _
  set C_all : ℝ := max (8 * C0 + 1) (Real.sqrt Real.pi * M0 * Real.exp (η * Y₀) + 1)
  have hC_pos : 0 < C_all := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨η, C_all, hη_pos, hC_pos, fun y₀ => ?_⟩
  have hnonneg : ∀ t : ℝ, 0 ≤ t → ‖Phi t‖ ≤ C_all * Real.exp (-η * t) := by
    intro t ht
    by_cases hbig : Y₀ ≤ t
    · have h1 := hlarge t hbig
      have h2 : 8 * C0 ≤ C_all := le_trans (by linarith) (le_max_left _ _)
      nlinarith [Real.exp_pos (-η * t)]
    · have hlt : t ≤ Y₀ := le_of_not_ge hbig
      have h1 := hPhi_unif t
      have h2 : Real.sqrt Real.pi * M0 * Real.exp (η * Y₀) ≤ C_all :=
        le_trans (by linarith) (le_max_right _ _)
      have h3 : Real.exp (η * t) ≤ Real.exp (η * Y₀) := Real.exp_le_exp.mpr (by nlinarith)
      have h4 : Real.sqrt Real.pi * M0 ≤ C_all * Real.exp (-η * t) := by
        have h5 : Real.sqrt Real.pi * M0 * Real.exp (η * t) ≤ C_all := by
          have hnn : 0 ≤ Real.sqrt Real.pi * M0 := by positivity
          nlinarith
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-η * t)).le
        rw [mul_assoc, ← Real.exp_add] at h6
        have : η * t + -η * t = 0 := by ring
        rw [this, Real.exp_zero, mul_one] at h6
        exact h6
      linarith
  by_cases hy₀ : 0 ≤ y₀
  · rw [abs_of_nonneg hy₀]; exact hnonneg y₀ hy₀
  · rw [abs_of_neg (lt_of_not_ge hy₀)]
    have hneg : ‖Phi y₀‖ = ‖Phi (-y₀)‖ := by
      rw [Phi_neg, norm_star]
    rw [hneg]
    exact hnonneg (-y₀) (by linarith)

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ => Real.exp (-c * |ξ|)) := by
  have hL : IntegrableOn (fun ξ : ℝ => Real.exp (-c * |ξ|)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic hc (0 : ℝ)).congr_fun (fun ξ hξ => ?_) measurableSet_Iic
    have hle : ξ ≤ 0 := hξ
    rw [abs_of_nonpos hle]
    exact congrArg Real.exp (by ring)
  have hR : IntegrableOn (fun ξ : ℝ => Real.exp (-c * |ξ|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi hc).congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    have hgt : 0 < ξ := hξ
    rw [abs_of_pos hgt]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hL.union hR

set_option maxHeartbeats 400000 in
lemma analytic_contradiction (hbMass : 0 < bMass) {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (hPhi : ∀ y₀ : ℝ, ‖Phi y₀‖ ≤ C * Real.exp (-η * |y₀|)) : False := by
  let g_real : ℝ → ℂ := fun s => ((H0 s * Real.exp (-s ^ 2 / 4) : ℝ) : ℂ)
  have hg_cont : Continuous g_real :=
    Complex.continuous_ofReal.comp
      (continuous_H0.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 4)))
  have hg_int : Integrable g_real := by
    have hdom : Integrable (fun s : ℝ => |H0 s|) := integrable_H0.norm
    refine hdom.mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    simp only [g_real, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-s ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    nlinarith [abs_nonneg (H0 s)]
  have hFg_eq : ∀ ξ : ℝ, 𝓕 g_real ξ = ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * Phi (2 * Real.pi * ξ) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul, Phi_eq_gaussian_fourier]
    have hsp : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hsp, one_mul]
    congr 1; ext s
    simp only [g_real, smul_eq_mul]
    rw [mul_comm]
    congr 1; congr 1; congr 1; push_cast; ring
  have hFg_bound : ∀ ξ : ℝ, ‖𝓕 g_real ξ‖ ≤ (C / Real.sqrt Real.pi) * Real.exp (-(2 * Real.pi * η) * |ξ|) := by
    intro ξ
    rw [hFg_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := hPhi (2 * Real.pi * ξ)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    have h2 : -η * (2 * Real.pi * |ξ|) = -(2 * Real.pi * η) * |ξ| := by ring
    rw [h2] at h1
    have hsp : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
    calc (Real.sqrt Real.pi)⁻¹ * ‖Phi (2 * Real.pi * ξ)‖
        ≤ (Real.sqrt Real.pi)⁻¹ * (C * Real.exp (-(2 * Real.pi * η) * |ξ|)) := by gcongr
      _ = (C / Real.sqrt Real.pi) * Real.exp (-(2 * Real.pi * η) * |ξ|) := by
          rw [div_eq_inv_mul]; ring
  have hint_exp_abs : ∀ c : ℝ, 0 < c → Integrable (fun ξ : ℝ => Real.exp (-c * |ξ|)) :=
    fun c hc => integrable_exp_neg_mul_abs hc
  have hFg_cont : Continuous (𝓕 g_real) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg_int
  have hFg_int : Integrable (𝓕 g_real) := by
    refine ((hint_exp_abs (2 * Real.pi * η) (by positivity)).const_mul (C / Real.sqrt Real.pi)).mono'
      hFg_cont.aestronglyMeasurable (ae_of_all _ hFg_bound)
  let g_ext : ℂ → ℂ := fun z =>
    ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) * 𝓕 g_real ξ
  have hg_ext_real : ∀ s : ℝ, g_ext (s : ℂ) = g_real s := by
    intro s
    have hinv := congr_fun (hg_cont.fourierInv_fourier_eq hg_int hFg_int) s
    rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    unfold g_ext
    congr 1; ext ξ
    simp only [smul_eq_mul]
    congr 2; push_cast; ring
  let U : Set ℂ := {z : ℂ | |z.im| < η / 2}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      simp only [U, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz₁ hz₂ ⊢
      calc |a * z₁.im + b * z₂.im|
          ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
        _ = a * |z₁.im| + b * |z₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (η / 2) + b * (η / 2) := by
            by_cases ha0 : a = 0
            · have hb1 : b = 1 := by linarith
              rw [ha0, hb1]; linarith
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have h1 : a * |z₁.im| < a * (η / 2) := mul_lt_mul_of_pos_left hz₁ ha_pos
              have h2 : b * |z₂.im| ≤ b * (η / 2) := mul_le_mul_of_nonneg_left hz₂.le hb
              linarith
        _ = η / 2 := by rw [← add_mul, hab, one_mul]
    exact hconv.isPreconnected
  have hU_diff : DifferentiableOn ℂ g_ext U := by
    intro z₀ hz₀
    have hball : Metric.ball z₀ ((η / 2 - |z₀.im|) / 2) ∈ 𝓝 z₀ :=
      Metric.ball_mem_nhds z₀ (by simp only [U, Set.mem_ofPred_eq] at hz₀; linarith)
    set δ : ℝ := (η / 2 - |z₀.im|) / 2 with hδ_def
    have hδ_pos : 0 < δ := by simp only [U, Set.mem_ofPred_eq] at hz₀; linarith [hδ_def]
    set c_rem : ℝ := Real.pi * η / 2
    have hc_rem_pos : 0 < c_rem := by positivity
    let bound_fn : ℝ → ℝ := fun ξ =>
      (2 * Real.pi * (C / Real.sqrt Real.pi)) * (|ξ| * Real.exp (-(Real.pi * η) * |ξ|))
    have hbound_int : Integrable bound_fn := by
      have h1 : Integrable (fun ξ : ℝ => Real.exp (-(Real.pi * η / 2) * |ξ|)) :=
        hint_exp_abs (Real.pi * η / 2) (by positivity)
      have hdom : Integrable (fun ξ : ℝ =>
          (2 * Real.pi * (C / Real.sqrt Real.pi) * (2 / (Real.pi * η))) *
          Real.exp (-(Real.pi * η / 2) * |ξ|)) := h1.const_mul _
      have hcont_b : Continuous bound_fn := by
        unfold bound_fn
        exact continuous_const.mul (continuous_abs.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))
      refine hdom.mono' hcont_b.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (by unfold bound_fn; positivity)]
      unfold bound_fn
      have hlin : (Real.pi * η / 2) * |ξ| ≤ Real.exp ((Real.pi * η / 2) * |ξ|) := by
        linarith [Real.add_one_le_exp ((Real.pi * η / 2) * |ξ|)]
      have hmul : |ξ| * Real.exp (-(Real.pi * η) * |ξ|) ≤
          (2 / (Real.pi * η)) * Real.exp (-(Real.pi * η / 2) * |ξ|) := by
        have hpos : 0 < Real.pi * η / 2 := by positivity
        have h2 : |ξ| ≤ (2 / (Real.pi * η)) * Real.exp ((Real.pi * η / 2) * |ξ|) := by
          have := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 / (Real.pi * η))
          have hlhs : 2 / (Real.pi * η) * (Real.pi * η / 2 * |ξ|) = |ξ| := by
            field_simp [Real.pi_pos.ne', hη.ne']
          linarith
        calc |ξ| * Real.exp (-(Real.pi * η) * |ξ|)
            ≤ ((2 / (Real.pi * η)) * Real.exp ((Real.pi * η / 2) * |ξ|)) * Real.exp (-(Real.pi * η) * |ξ|) := by
              gcongr
          _ = (2 / (Real.pi * η)) * Real.exp (-(Real.pi * η / 2) * |ξ|) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hCnn : 0 ≤ 2 * Real.pi * (C / Real.sqrt Real.pi) := by positivity
      calc 2 * Real.pi * (C / Real.sqrt Real.pi) * (|ξ| * Real.exp (-(Real.pi * η) * |ξ|))
          ≤ 2 * Real.pi * (C / Real.sqrt Real.pi) * ((2 / (Real.pi * η)) * Real.exp (-(Real.pi * η / 2) * |ξ|)) := by
            gcongr
        _ = 2 * Real.pi * (C / Real.sqrt Real.pi) * (2 / (Real.pi * η)) * Real.exp (-(Real.pi * η / 2) * |ξ|) := by
            ring
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z ξ => Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) * 𝓕 g_real ξ)
      (F' := fun z ξ => (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) * 𝓕 g_real ξ)
      (bound := bound_fn)
      hball ?_ ?_ ?_ ?_ hbound_int ?_
    · exact hderiv.2.differentiableAt.differentiableWithinAt
    · filter_upwards with z
      exact ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul hFg_cont).aestronglyMeasurable
    · have hcont0 : Continuous (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z₀) * 𝓕 g_real ξ) :=
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul hFg_cont
      have hdom0 : Integrable (fun ξ : ℝ => (C / Real.sqrt Real.pi) * Real.exp (-(Real.pi * η) * |ξ|)) :=
        (hint_exp_abs (Real.pi * η) (by positivity)).const_mul _
      refine hdom0.mono' hcont0.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      rw [norm_mul, Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z₀).re = -2 * Real.pi * ξ * z₀.im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have hle_im : -2 * Real.pi * ξ * z₀.im ≤ Real.pi * η * |ξ| := by
        have h1 : |-2 * Real.pi * ξ * z₀.im| = 2 * Real.pi * |ξ| * |z₀.im| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos]
        have h2 : |z₀.im| < η / 2 := hz₀
        have h3 : 2 * Real.pi * |ξ| * |z₀.im| ≤ Real.pi * η * |ξ| := by
          have hmul := mul_le_mul_of_nonneg_left h2.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi * |ξ|)
          linarith
        linarith [le_abs_self (-2 * Real.pi * ξ * z₀.im)]
      calc Real.exp (-2 * Real.pi * ξ * z₀.im) * ‖𝓕 g_real ξ‖
          ≤ Real.exp (Real.pi * η * |ξ|) * ((C / Real.sqrt Real.pi) * Real.exp (-(2 * Real.pi * η) * |ξ|)) := by
            gcongr; exact hFg_bound ξ
        _ = (C / Real.sqrt Real.pi) * Real.exp (-(Real.pi * η) * |ξ|) := by
            rw [mul_comm (C / Real.sqrt Real.pi), ← mul_assoc, ← Real.exp_add, mul_comm (C / Real.sqrt Real.pi)]
            congr 2; ring
    · exact (((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul hFg_cont).aestronglyMeasurable
    · filter_upwards with ξ
      intro z hz
      have hzim : |z.im| ≤ η / 2 := by
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
        have h2 := abs_sub_abs_le_abs_sub z.im z₀.im
        have hz₀_lt : |z₀.im| < η / 2 := hz₀
        linarith [hδ_def]
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z).re = -2 * Real.pi * ξ * z.im := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have hnorm_pref : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_pref]
      have hle_im : -2 * Real.pi * ξ * z.im ≤ Real.pi * η * |ξ| := by
        have h1 : |-2 * Real.pi * ξ * z.im| = 2 * Real.pi * |ξ| * |z.im| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos]
        have h3 : 2 * Real.pi * |ξ| * |z.im| ≤ Real.pi * η * |ξ| := by
          have hmul := mul_le_mul_of_nonneg_left hzim (by positivity : (0 : ℝ) ≤ 2 * Real.pi * |ξ|)
          linarith
        linarith [le_abs_self (-2 * Real.pi * ξ * z.im)]
      calc 2 * Real.pi * |ξ| * Real.exp (-2 * Real.pi * ξ * z.im) * ‖𝓕 g_real ξ‖
          ≤ 2 * Real.pi * |ξ| * Real.exp (Real.pi * η * |ξ|) *
              ((C / Real.sqrt Real.pi) * Real.exp (-(2 * Real.pi * η) * |ξ|)) := by
            gcongr; exact hFg_bound ξ
        _ = bound_fn ξ := by
            unfold bound_fn
            have : Real.exp (Real.pi * η * |ξ|) * Real.exp (-(2 * Real.pi * η) * |ξ|) =
                Real.exp (-(Real.pi * η) * |ξ|) := by
              rw [← Real.exp_add]; congr 1; ring
            calc 2 * Real.pi * |ξ| * Real.exp (Real.pi * η * |ξ|) *
                  ((C / Real.sqrt Real.pi) * Real.exp (-(2 * Real.pi * η) * |ξ|))
                = 2 * Real.pi * (C / Real.sqrt Real.pi) *
                  (|ξ| * (Real.exp (Real.pi * η * |ξ|) * Real.exp (-(2 * Real.pi * η) * |ξ|))) := by ring
              _ = 2 * Real.pi * (C / Real.sqrt Real.pi) * (|ξ| * Real.exp (-(Real.pi * η) * |ξ|)) := by
                  rw [this]
    · filter_upwards with ξ
      intro z _
      have h1 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * (ξ : ℂ) * w)
          (2 * Real.pi * Complex.I * (ξ : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
      have h2 := h1.cexp.mul_const (𝓕 g_real ξ)
      convert h2 using 1
      ring
  have hU_anal : AnalyticOnNhd ℂ g_ext U := hU_diff.analyticOnNhd hU_open
  have h0_mem : (0 : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.zero_im, abs_zero]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[{(0 : ℂ)}ᶜ] (0 : ℂ), g_ext z = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := hV
    rw [Metric.isOpen_iff] at hW_open
    obtain ⟨r, hr_pos, hrW⟩ := hW_open 0 h0W
    refine ⟨((-(r / 2) : ℝ) : ℂ), hWV ⟨hrW ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith
    · rw [hg_ext_real]
      simp only [g_real, H0_eq_zero_of_le_zero (by linarith : -(r / 2) ≤ 0), zero_mul, Complex.ofReal_zero]
  have hzero_on_U : Set.EqOn g_ext 0 U :=
    hU_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn h0_mem hfreq
  have hlog2_mem : ((Real.log 2 : ℝ) : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]
    linarith
  have hzero_log2 : g_ext ((Real.log 2 : ℝ) : ℂ) = 0 := hzero_on_U hlog2_mem
  rw [hg_ext_real] at hzero_log2
  simp only [g_real, Complex.ofReal_eq_zero] at hzero_log2
  have hpos : 0 < H0 (Real.log 2) * Real.exp (-(Real.log 2) ^ 2 / 4) :=
    mul_pos (H0_log_two_pos hbMass) (Real.exp_pos _)
  linarith

end HardyPrefixRefute

/-! ### Section 6: Final formal refutation theorem matching the frozen statement -/

theorem Conjectures.Cuts.Refute8aac2e918c05ee7323b1e68f : ¬ (by
  let alpha := fun N : ℕ => 1 / Real.log (N : ℝ)
  let beta : ℝ := 1 / 8
  let w := fun (N : ℕ) (t : ℝ) => Real.exp (2 * alpha N * t) + Real.exp (2 * beta * t)
  let z := fun j : ℕ => (1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)
  let S := Real.sqrt (2 * Real.pi)
  let k := fun (N j : ℕ) (t : ℝ) =>
    Complex.exp (star (z j) * (t : ℂ)) / ((S * w N t : ℝ) : ℂ)
  let y := fun u : ℝ => 8 * (u - 1 / 2)
  let b := fun u : ℝ => if |y u| < 1 then Real.exp (-1 / (1 - (y u) ^ 2)) else 0
  let bMass : ℝ := MeasureTheory.integral MeasureTheory.volume (fun u : ℝ => b u ^ 2)
  let mean : ℝ := (MeasureTheory.integral MeasureTheory.volume (fun u : ℝ => (y u) ^ 2 * b u ^ 2)) / bMass
  let g := fun u : ℝ => ((y u) ^ 2 - mean) * b u
  let gMass : ℝ := MeasureTheory.integral MeasureTheory.volume (fun u : ℝ => g u ^ 2)
  let f := fun (i : Fin 2) (u : ℝ) =>
    if i = 0 then b u / Real.sqrt bMass else g u / Real.sqrt gMass
  let v := fun (N : ℕ) (i : Fin 2) (t : ℝ) =>
    let u := Real.exp (-t) / (N : ℝ)
    ((Real.sqrt u * (f i u / 2 - u * deriv (f i) u) / (S * w N t) : ℝ) : ℂ)
  let error := fun (N m : ℕ) (i : Fin 2) (c : Fin m → ℂ) (t : ℝ) =>
    w N t * ‖v N i t - ∑ j : Fin m, c j * k N j.val t‖ ^ 2
  exact 0 < bMass ∧ 0 < gMass ∧ ∃ A : ℕ, 0 < A ∧ ∃ N₀ : ℕ,
    Real.exp 10 < (N₀ : ℝ) ∧
    ∀ N : ℕ, N₀ ≤ N →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (Real.log (N : ℝ)) ^ A ∧
        ∀ i : Fin 2, ∃ c : Fin m → ℂ,
          MeasureTheory.Integrable (error N m i c) MeasureTheory.volume ∧
          MeasureTheory.integral MeasureTheory.volume (error N m i c) ≤
            ((Real.log (N : ℝ)) ^ 8)⁻¹) := by
  rintro ⟨hbMass, _, A, _, N₀, hN₀, hmain⟩
  have hmain0 : ∀ N : ℕ, N₀ ≤ N →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (Real.log (N : ℝ)) ^ A ∧
        ∃ c : Fin m → ℂ,
          MeasureTheory.Integrable
            (fun t : ℝ => HardyPrefixRefute.w N t *
              ‖HardyPrefixRefute.v0 N t - ∑ j : Fin m, c j * HardyPrefixRefute.k N j.val t‖ ^ 2)
            MeasureTheory.volume ∧
          MeasureTheory.integral MeasureTheory.volume
            (fun t : ℝ => HardyPrefixRefute.w N t *
              ‖HardyPrefixRefute.v0 N t - ∑ j : Fin m, c j * HardyPrefixRefute.k N j.val t‖ ^ 2) ≤
            ((Real.log (N : ℝ)) ^ 8)⁻¹ := by
    intro N hN
    obtain ⟨m, hm_pos, hm_le, hi⟩ := hmain N hN
    obtain ⟨c, hint, hle⟩ := hi 0
    exact ⟨m, hm_pos, hm_le, c, hint, hle⟩
  obtain ⟨η, C, hη, hC, hPhi⟩ := HardyPrefixRefute.Phi_exp_decay_of_hyp hN₀ hmain0
  exact HardyPrefixRefute.analytic_contradiction hbMass hη hC hPhi
