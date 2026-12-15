import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part053
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdAnalytic

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`):
Spectral lower bound for the single smooth bump `scsDiProfile T` (`ScsDiSpectral`).

Proves that for the smooth compactly supported profile `F_T(x) = (x / T) * scsDiBump (x / T)`
supported on `[T/2, 4 T]`, we have the uniform spectral lower bound
`1 / (4 * T) ≤ ‖R15Spec.transform (scsDiProfile T) (ordinaryK t)‖`
for all `T ≥ T₀` and `|t| ∈ [T, 2 T]`.

Proof method (100 percent elementary — zero Stirling, zero Mellin, zero complex `Γ`):
1. Cauchy rectangle shift `u ↦ u + i (π/2 - δ)` (`δ = 1 / (100 T)`) on the entire integrand
   `exp(-x cosh z + i t z)` moves `maassBesselKDerivative t 0 x` onto a super-exponentially
   decaying contour where `e^{π t / 2}` cancels `e^{-t (π/2 - δ)}` cleanly.
2. Fubini swaps the `v = x / T` and `u` integrals; `fourier_ck_decay` (`k = 5`) cuts off
   `|u| > T^(-3/5)` with error `O(T^(-13/5))`.
3. On `|u| ≤ T^(-3/5)`, linearizing `sinh u = u + O(|u|^3)` and `cosh u = 1 + O(u^2)` incurs
   error `O(T^(-7/5))` and leaves exact 1D Fourier inversion `Continuous.fourierInv_fourier_eq`,
   evaluating to `(2 π / (T cos δ)) * scsDiBump(t / (T cos δ)) * exp(-t tan δ) ≥ π / T`!
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ContDiff FourierTransform Pointwise Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson

/-! ### 1. Smooth bump `scsDiBump` and scaled profile `scsDiProfile` -/

/-- Smooth bump centered at `2`, equal to `1` on `[1, 3]` and `0` outside `(1/2, 7/2)`. -/
def scsDiBump : ContDiffBump (2 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩

theorem scsDiBump_nonneg (v : ℝ) : 0 ≤ scsDiBump v := scsDiBump.nonneg

theorem scsDiBump_le_one (v : ℝ) : scsDiBump v ≤ 1 := scsDiBump.le_one

theorem scsDiBump_eq_one {v : ℝ} (hv : v ∈ Set.Icc (1 : ℝ) 3) : scsDiBump v = 1 := by
  refine scsDiBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |v - 2| ≤ (1 : ℝ)
  rw [abs_le]; constructor <;> linarith [hv.1, hv.2]

theorem scsDiBump_eq_zero {v : ℝ} (hv : v ∉ Set.Icc (1 / 2 : ℝ) 4) : scsDiBump v = 0 := by
  refine scsDiBump.zero_of_le_dist ?_
  rw [Real.dist_eq]
  change (3 / 2 : ℝ) ≤ |v - 2|
  by_contra hlt; push Not at hlt
  rw [abs_lt] at hlt
  exact hv ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

theorem scsDiBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (scsDiBump v : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp scsDiBump.contDiff

theorem scsDiBump_iteratedDeriv_zero {k : ℕ} {v : ℝ} (hv : v ∉ Set.Icc (1 / 2 : ℝ) 4) :
    iteratedDeriv k (fun t : ℝ => (scsDiBump t : ℂ)) v = 0 := by
  have hev : (fun t : ℝ => (scsDiBump t : ℂ)) =ᶠ[𝓝 v] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hv] with y hy
    simp [scsDiBump_eq_zero hy]
  rw [hev.iteratedDeriv_eq]; simp

theorem scsDiBump_deriv_bounds (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ j ≤ k, ∀ v : ℝ, ‖iteratedDeriv j (fun t : ℝ => (scsDiBump t : ℂ)) v‖ ≤ M := by
  have hper (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, ‖iteratedDeriv j (fun t : ℝ => (scsDiBump t : ℂ)) v‖ ≤ M := by
    have hc : Continuous (iteratedDeriv j (fun t : ℝ => (scsDiBump t : ℂ))) :=
      scsDiBump_contDiff.continuous_iteratedDeriv j (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun v => ?_⟩
    by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
    · exact (hM v hv).trans (le_max_right _ _)
    · rw [scsDiBump_iteratedDeriv_zero hv, norm_zero]; exact le_max_left _ _
  choose M hMnn hMbd using hper
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), M j, by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j := Finset.sum_nonneg fun j _ => hMnn j
    linarith, fun j hj v => ?_⟩
  have hle : M j ≤ ∑ i ∈ Finset.range (k + 1), M i :=
    Finset.single_le_sum (fun i _ => hMnn i) (Finset.mem_range.mpr (by omega))
  linarith [hMbd j v]

/-- Single smooth test profile `F_T(x) = (x / T) * scsDiBump (x / T)` for DI Theorem 2. -/
def scsDiProfile (T : ℝ) (x : ℝ) : ℂ := ((x / T * scsDiBump (x / T) : ℝ) : ℂ)

theorem scsDiProfile_continuous (T : ℝ) : Continuous (scsDiProfile T) := by
  unfold scsDiProfile
  exact Complex.continuous_ofReal.comp
    ((continuous_id.div_const T).mul (scsDiBump.continuous.comp (continuous_id.div_const T)))

theorem scsDiProfile_contDiff (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scsDiProfile T) := by
  unfold scsDiProfile
  have hdiv : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x / T) := contDiff_id.div_const T
  exact Complex.ofRealCLM.contDiff.comp (hdiv.mul (scsDiBump.contDiff.comp hdiv))

theorem scsDiProfile_support {T : ℝ} (hT : 0 < T) :
    ∀ x ∉ Set.Icc (T / 2) (4 * T), scsDiProfile T x = 0 := by
  intro x hx
  have hnot : x / T ∉ Set.Icc (1 / 2 : ℝ) 4 := by
    intro hmem
    exact hx ⟨by have := (le_div_iff₀ hT).mp hmem.1; linarith,
      by have := (div_le_iff₀ hT).mp hmem.2; linarith⟩
  simp [scsDiProfile, scsDiBump_eq_zero hnot]

theorem scsDiProfile_norm_le {T : ℝ} (hT : 0 < T) (x : ℝ) : ‖scsDiProfile T x‖ ≤ 4 := by
  by_cases hx : x ∈ Set.Icc (T / 2) (4 * T)
  · unfold scsDiProfile
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith [hx.1]) hT.le) (scsDiBump_nonneg _))]
    have h1 : x / T ≤ 4 := (div_le_iff₀ hT).mpr (by linarith [hx.2])
    exact (mul_le_mul h1 (scsDiBump_le_one _) (scsDiBump_nonneg _) (by norm_num)).trans_eq (mul_one 4)
  · rw [scsDiProfile_support hT x hx, norm_zero]; norm_num

/-! ### 2. Elementary real hyperbolic/trig and complex-phase inequalities -/

private theorem integrable_exp_neg_mul_cosh {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => Real.exp (-c * Real.cosh u)) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(c / 2) * |u|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (show -(c / 2) < 0 by linarith) 0).congr_fun
      (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
  have h2 : IntegrableOn (fun u : ℝ => Real.exp (-(c / 2) * |u|)) (Iio 0) := by
    have hneg := (integrableOn_exp_mul_Ioi (show -(c / 2) < 0 by linarith) 0).comp_neg
    have hset : -Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    rw [hset] at hneg
    refine hneg.congr_fun (fun u hu => ?_) measurableSet_Iio
    rw [abs_of_neg hu]
  have hdom : Integrable (fun u : ℝ => Real.exp (-(c / 2) * |u|)) := by
    have h2' : IntegrableOn (fun u : ℝ => Real.exp (-(c / 2) * |u|)) (Iic 0) :=
      (integrableOn_Iic_iff_integrableOn_Iio (μ := volume)).mpr h2
    have hcomb := h2'.union h1
    rwa [Iic_union_Ioi, integrableOn_univ] at hcomb
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hcosh_ge : |u| / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    have ha : |u| + 1 ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
    have hb : Real.exp |u| ≤ Real.exp u + Real.exp (-u) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
      · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
    linarith
  nlinarith

private theorem abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := by
  suffices h : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]; exact h u hu
    · have h1 := h (-u) (neg_nonneg.mpr hu)
      rw [Real.sinh_neg] at h1
      rw [abs_of_nonpos hu, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu)]; exact h1
  intro x hx
  have hm : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ => ?_
    have hd : HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]; linarith [Real.one_le_cosh t]
  have h0 := hm (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.sinh_zero, sub_zero] at h0; linarith

private theorem cosh_sub_one_le_sq {u : ℝ} (hu : |u| ≤ 1) : Real.cosh u - 1 ≤ u ^ 2 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.cosh x - 1 ≤ x ^ 2 by
    rcases le_total 0 u with hu0 | hu0
    · exact h u hu0 (by rwa [abs_of_nonneg hu0] at hu)
    · have := h (-u) (neg_nonneg.mpr hu0) (by rwa [abs_of_nonpos hu0] at hu)
      rwa [Real.cosh_neg, neg_sq] at this
  intro x hx0 hx1
  have hsinh_le : ∀ t ∈ Icc (0 : ℝ) 1, Real.sinh t ≤ 2 * t := fun t ht => by
    have hm : MonotoneOn (fun s : ℝ => 2 * s - Real.sinh s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun s hs => ?_
      have hsI := interior_subset hs
      have hd : deriv (fun r : ℝ => 2 * r - Real.sinh r) s = 2 - Real.cosh s := by
        have h1 := ((hasDerivAt_id' s).const_mul (2 : ℝ)).sub (Real.hasDerivAt_sinh s)
        have hfun : ((fun y : ℝ => 2 * y) - Real.sinh) = fun r : ℝ => 2 * r - Real.sinh r := rfl
        rw [hfun] at h1
        simpa using h1.deriv
      rw [hd]
      have hcs : Real.cosh s ≤ 2 := by
        rw [Real.cosh_eq]
        have he1 : Real.exp s ≤ 3 := (Real.exp_le_exp.mpr hsI.2).trans (by linarith [Real.exp_one_lt_d9])
        have he2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hsI.1])
        linarith
      linarith
    have h0 := hm ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [mul_zero, Real.sinh_zero, sub_zero] at h0; linarith
  have hm2 : MonotoneOn (fun s : ℝ => s ^ 2 - (Real.cosh s - 1)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun s hs => ?_
    have hsI := interior_subset hs
    have hd : HasDerivAt (fun r : ℝ => r ^ 2 - (Real.cosh r - 1)) (2 * s - Real.sinh s) s := by
      convert (hasDerivAt_pow 2 s).sub ((Real.hasDerivAt_cosh s).sub_const 1) using 1
      · ring
    rw [hd.deriv]; linarith [hsinh_le s hsI]
  have h0 := hm2 ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [zero_pow (by norm_num : 2 ≠ 0), Real.cosh_zero, sub_self] at h0; linarith

private theorem abs_sinh_sub_self_le_cube {u : ℝ} (hu : |u| ≤ 1) : |Real.sinh u - u| ≤ |u| ^ 3 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ Real.sinh x - x ∧ Real.sinh x - x ≤ x ^ 3 by
    rcases le_total 0 u with hu0 | hu0
    · have h1 := h u hu0 (by rwa [abs_of_nonneg hu0] at hu)
      rw [abs_of_nonneg h1.1, abs_of_nonneg hu0]; exact h1.2
    · have h1 := h (-u) (neg_nonneg.mpr hu0) (by rwa [abs_of_nonpos hu0] at hu)
      rw [Real.sinh_neg, show -Real.sinh u - -u = -(Real.sinh u - u) by ring] at h1
      rw [abs_of_nonpos (by linarith [h1.1]), abs_of_nonpos hu0]; linarith [h1.2]
  intro x hx0 hx1
  refine ⟨by linarith [abs_le_abs_sinh x, abs_of_nonneg hx0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0)], ?_⟩
  have hm : MonotoneOn (fun s : ℝ => s ^ 3 - (Real.sinh s - s)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun s hs => ?_
    have hsI := interior_subset hs
    have hd : HasDerivAt (fun r : ℝ => r ^ 3 - (Real.sinh r - r)) (3 * s ^ 2 - (Real.cosh s - 1)) s := by
      have h1 : HasDerivAt (fun r : ℝ => r ^ 3) (3 * s ^ 2) s := by
        simpa using hasDerivAt_pow 3 s
      exact h1.sub ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
    rw [hd.deriv]
    have hc := cosh_sub_one_le_sq (u := s) (by rw [abs_of_nonneg hsI.1]; exact hsI.2)
    nlinarith [sq_nonneg s]
  have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [zero_pow (by norm_num : 3 ≠ 0), Real.sinh_zero, sub_self] at h0; linarith

private theorem sin_ge_half_of_le_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : δ / 2 ≤ Real.sin δ := by
  have hm : MonotoneOn (fun s : ℝ => Real.sin s - s / 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun s hs => ?_
    have hsI := interior_subset hs
    have hd : HasDerivAt (fun r : ℝ => Real.sin r - r / 2) (Real.cos s - 1 / 2) s :=
      (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).div_const 2)
    rw [hd.deriv]
    have hcs := Real.one_sub_sq_div_two_le_cos (x := s)
    nlinarith [hsI.1, hsI.2]
  have h := hm ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  simp only [Real.sin_zero, zero_div, sub_self] at h; linarith

private theorem norm_cexp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ ≤ |a - b| := by
    set d : ℝ := a - b
    have hftc : Complex.exp (Complex.I * (d : ℂ)) - 1 =
        ∫ s in (0 : ℝ)..d, Complex.I * Complex.exp (Complex.I * (s : ℂ)) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) d,
          HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s _ => by
        have hlin : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
        simpa [mul_comm] using hlin.cexp
      have hi : IntervalIntegrable (fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ))) volume 0 d :=
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      simpa [Complex.exp_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm
    rw [hftc]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (0 : ℝ)) (b := d)
      (f := fun s : ℝ => Complex.I * Complex.exp (Complex.I * (s : ℂ))) fun s _ => by
        rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I (s : ℂ), Complex.norm_exp_ofReal_mul_I]
    simpa [sub_zero, one_mul] using hb
  exact h2

/-! ### 3. Cauchy rectangle contour shift for `maassBesselKDerivative` -/

private theorem cosh_add_mul_I (u y : ℝ) :
    Complex.cosh ((u : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cosh u * Real.cos y : ℝ) : ℂ) + ((Real.sinh u * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast; ring

set_option maxHeartbeats 800000 in
theorem maassBesselK_contour_shift {x t θ : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    ((2 * maassBesselKDerivative t 0 x : ℝ) : ℂ) =
      (Real.exp (-t * θ) : ℂ) *
        ∫ u : ℝ, Complex.exp (-((x * Real.cos θ * Real.cosh u : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * u - x * Real.sin θ * Real.sinh u : ℝ) : ℂ)) := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
  let Φ : ℂ → ℂ := fun z => Complex.exp (-((x : ℂ) * Complex.cosh z) + Complex.I * (t : ℂ) * z)
  have hΦ_diff : Differentiable ℂ Φ := by
    unfold Φ; fun_prop
  have hΦ_norm : ∀ (u y : ℝ), 0 ≤ y → y ≤ θ →
      ‖Φ ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (-x * Real.cos θ * Real.cosh u) := fun u y hy0 hyθ => by
    dsimp only [Φ]
    rw [Complex.norm_exp, cosh_add_mul_I]
    have hre : (-((x : ℂ) * (((Real.cosh u * Real.cos y : ℝ) : ℂ) + ((Real.sinh u * Real.sin y : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (t : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)).re =
        -x * Real.cos y * Real.cosh u - t * y := by
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
      ring
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    have hcos_ge : Real.cos θ ≤ Real.cos y :=
      Real.cos_le_cos_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos]) hyθ
    have h1 : x * Real.cos θ * Real.cosh u ≤ x * Real.cos y * Real.cosh u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_ge hx.le) (Real.cosh_pos u).le
    have h2 : 0 ≤ t * y := mul_nonneg ht hy0
    linarith
  have hΦ_bot_int : Integrable (fun u : ℝ => Φ (u : ℂ)) := by
    refine (integrable_exp_neg_mul_cosh (mul_pos hx hcos_pos)).mono'
      (hΦ_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    have := hΦ_norm u 0 le_rfl hθ0.le
    simpa [mul_assoc] using this
  have hΦ_top_int : Integrable (fun u : ℝ => Φ ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
    refine (integrable_exp_neg_mul_cosh (mul_pos hx hcos_pos)).mono'
      (hΦ_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    have := hΦ_norm u θ hθ0.le le_rfl
    simpa [mul_assoc] using this
  have hrect : ∀ R : ℝ, 0 < R →
      (∫ u in (-R)..R, Φ (u : ℂ)) - (∫ u in (-R)..R, Φ ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.I * (∫ y in (0 : ℝ)..θ, Φ (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..θ, Φ ((R : ℂ) + (y : ℂ) * Complex.I)) := fun R _ => by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ (-R : ℂ) ((R : ℂ) + (θ : ℂ) * Complex.I)
      (hΦ_diff.differentiableOn)
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im,
      sub_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add, smul_eq_mul] at hc
    linear_combination hc
  have hside_tend : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun R : ℝ => Complex.I * ∫ y in (0 : ℝ)..θ, Φ (((s * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := fun s hs => by
    refine squeeze_zero_norm' ?_ (by
      have hneg_c : -(x * Real.cos θ / 2) < 0 := neg_neg_of_pos (by positivity)
      have h1 : Tendsto (fun R : ℝ => Real.exp (-(x * Real.cos θ / 2) * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg_c tendsto_id)
      simpa using h1.const_mul θ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ)
      (C := Real.exp (-x * Real.cos θ * Real.cosh (s * R)))
      (f := fun y : ℝ => Φ (((s * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) fun y hy => by
        rw [Set.uIoc_of_le hθ0.le] at hy
        exact hΦ_norm (s * R) y hy.1.le hy.2
    rw [sub_zero, abs_of_pos hθ0] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hθ0.le |>.trans_eq (mul_comm _ _))
    have hcosh : R / 2 ≤ Real.cosh (s * R) := by
      have h1 : |s * R| / 2 ≤ Real.cosh (s * R) := by
        rw [Real.cosh_eq]
        have ha : |s * R| + 1 ≤ Real.exp |s * R| := by linarith [Real.add_one_le_exp |s * R|]
        have hb' : Real.exp |s * R| ≤ Real.exp (s * R) + Real.exp (-(s * R)) := by
          rcases le_total 0 (s * R) with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-(s * R))]
          · rw [abs_of_nonpos h0]; linarith [Real.exp_pos (s * R)]
        linarith
      rwa [abs_mul, hs, one_mul, abs_of_pos hR] at h1
    nlinarith [mul_pos hx hcos_pos]
  have hdiff_tend : Tendsto (fun R : ℝ =>
      (∫ u in (-R)..R, Φ (u : ℂ)) - (∫ u in (-R)..R, Φ ((u : ℂ) + (θ : ℂ) * Complex.I)))
      atTop (𝓝 ((∫ u : ℝ, Φ (u : ℂ)) - (∫ u : ℝ, Φ ((u : ℂ) + (θ : ℂ) * Complex.I)))) :=
    (intervalIntegral_tendsto_integral hΦ_bot_int tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hΦ_top_int tendsto_neg_atTop_atBot tendsto_id)
  have hzero_tend : Tendsto (fun R : ℝ =>
      (∫ u in (-R)..R, Φ (u : ℂ)) - (∫ u in (-R)..R, Φ ((u : ℂ) + (θ : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    have hsub := (hside_tend (-1) (by norm_num)).sub (hside_tend 1 (by norm_num))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [hrect R hR]; simp only [neg_one_mul, one_mul]
  have hEq : (∫ u : ℝ, Φ (u : ℂ)) = ∫ u : ℝ, Φ ((u : ℂ) + (θ : ℂ) * Complex.I) :=
    sub_eq_zero.mp (tendsto_nhds_unique hdiff_tend hzero_tend)
  have hLHS : (∫ u : ℝ, Φ (u : ℂ)) = ((2 * maassBesselKDerivative t 0 x : ℝ) : ℂ) := by
    have hsplit : ∀ u : ℝ, Φ (u : ℂ) =
        ((Real.exp (-x * Real.cosh u) * Real.cos (t * u) : ℝ) : ℂ) +
        ((Real.exp (-x * Real.cosh u) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I := fun u => by
      dsimp only [Φ]
      rw [Complex.exp_add, ← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I, Complex.exp_mul_I]
      push_cast; ring
    have heven_int : Integrable (fun u : ℝ => Real.exp (-x * Real.cosh u) * Real.cos (t * u)) :=
      (integrable_exp_neg_mul_cosh hx).mono' (by fun_prop) (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    have hodd_int : Integrable (fun u : ℝ => Real.exp (-x * Real.cosh u) * Real.sin (t * u)) :=
      (integrable_exp_neg_mul_cosh hx).mono' (by fun_prop) (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _))
    simp_rw [hsplit]
    have heven_C : Integrable (fun u : ℝ => ((Real.exp (-x * Real.cosh u) * Real.cos (t * u) : ℝ) : ℂ)) :=
      heven_int.ofReal
    have hodd_C : Integrable (fun u : ℝ => ((Real.exp (-x * Real.cosh u) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I) :=
      hodd_int.ofReal.mul_const Complex.I
    rw [integral_add heven_C hodd_C, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
    have hodd0 : (∫ u : ℝ, Real.exp (-x * Real.cosh u) * Real.sin (t * u)) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self (fun u : ℝ => Real.exp (-x * Real.cosh u) * Real.sin (t * u)) volume
      have hfn : (fun u : ℝ => Real.exp (-x * Real.cosh (-u)) * Real.sin (t * (-u))) =
          fun u : ℝ => -(Real.exp (-x * Real.cosh u) * Real.sin (t * u)) := by
        ext u; rw [Real.cosh_neg, mul_neg, Real.sin_neg]; ring
      rw [hfn, integral_neg] at hneg; linarith
    have heven2 : (∫ u : ℝ, Real.exp (-x * Real.cosh u) * Real.cos (t * u)) =
        2 * maassBesselKDerivative t 0 x := by
      have hu := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) heven_int
      have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := Set.compl_Ioi
      rw [hcompl] at hu
      have hneg_eq : (∫ u in Iic (0 : ℝ), Real.exp (-x * Real.cosh u) * Real.cos (t * u)) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) * Real.cos (t * u) := by
        rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
          ← integral_indicator measurableSet_Ioi]
        have hch := MeasureTheory.integral_neg_eq_self
          (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun r => Real.exp (-x * Real.cosh r) * Real.cos (t * r)) u) volume
        rw [← hch]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hu0 : u ∈ Iio (0 : ℝ)
        · have hneg0 : -u ∈ Ioi (0 : ℝ) := by simp only [Set.mem_Iio, Set.mem_Ioi] at hu0 ⊢; linarith
          rw [indicator_of_mem hu0, indicator_of_mem hneg0, Real.cosh_neg, mul_neg, Real.cos_neg]
        · have hneg0 : -u ∉ Ioi (0 : ℝ) := fun h => hu0 (by simp only [Set.mem_Iio, Set.mem_Ioi] at h ⊢; linarith)
          rw [indicator_of_notMem hu0, indicator_of_notMem hneg0]
      rw [hneg_eq] at hu
      unfold maassBesselKDerivative; simp only [pow_zero, one_mul]; linarith
    rw [hodd0, heven2]; simp
  rw [← hLHS, hEq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [Φ]
  rw [cosh_add_mul_I, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((t : ℂ) * (θ : ℂ)) * hI2

/-! ### 4. Rapid decay of the inner `v`-Fourier integral `scsDiJ` -/

/-- Inner `v`-integral `∫ v, scsDiBump v * exp(-α v - i ξ v) dv`. -/
def scsDiJ (α ξ : ℝ) : ℂ :=
  ∫ v : ℝ, (scsDiBump v : ℂ) * Complex.exp (-((α * v : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((ξ * v : ℝ) : ℂ))

theorem scsDiJ_eq_fourier (α ξ : ℝ) :
    scsDiJ α ξ = 𝓕 (fun v : ℝ => (scsDiBump v : ℂ) * Complex.exp (-((α * v : ℝ) : ℂ))) (ξ / (2 * Real.pi)) := by
  unfold scsDiJ
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hph : Complex.exp (↑(-2 * Real.pi * (ξ / (2 * Real.pi) * v)) * Complex.I) =
      Complex.exp (-Complex.I * ((ξ * v : ℝ) : ℂ)) := by
    congr 1
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hr : -2 * Real.pi * (ξ / (2 * Real.pi) * v) = -(ξ * v) := by field_simp [hpi]
    rw [hr]; push_cast; ring
  rw [hph]; ring

theorem scsDiJ_norm_le {α : ℝ} (hα : 0 ≤ α) (ξ : ℝ) :
    ‖scsDiJ α ξ‖ ≤ 4 * Real.exp (-α / 2) := by
  have heq : scsDiJ α ξ =
      ∫ v in Set.Icc (1 / 2 : ℝ) 4,
        (scsDiBump v : ℂ) * Complex.exp (-((α * v : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((ξ * v : ℝ) : ℂ)) := by
    unfold scsDiJ
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, scsDiBump_eq_zero hv]; simp
  rw [heq]
  have h1 := norm_setIntegral_le_of_norm_le_const (s := Set.Icc (1 / 2 : ℝ) 4)
    (C := Real.exp (-α / 2)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (f := fun v : ℝ => (scsDiBump v : ℂ) * Complex.exp (-((α * v : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((ξ * v : ℝ) : ℂ)))
    (fun v hv => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (scsDiBump_nonneg _),
        Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-((α * v : ℝ) : ℂ)).re = -(α * v) := by simp
      have hre2 : (-Complex.I * ((ξ * v : ℝ) : ℂ)).re = 0 := by simp
      rw [hre1, hre2, Real.exp_zero, mul_one]
      have hexp : Real.exp (-(α * v)) ≤ Real.exp (-α / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hv.1, hα])
      exact (mul_le_mul (scsDiBump_le_one v) hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _))
  refine h1.trans ?_
  rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  have : (0 : ℝ) ≤ Real.exp (-α / 2) := (Real.exp_pos _).le
  linarith

private theorem iteratedDeriv_exp_neg_mul (α : ℝ) :
    ∀ n : ℕ, ∀ v : ℝ,
      iteratedDeriv n (fun t : ℝ => Complex.exp (-((α * t : ℝ) : ℂ))) v =
        (-(α : ℂ)) ^ n * Complex.exp (-((α * v : ℝ) : ℂ)) := by
  intro n
  induction n with
  | zero => intro v; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro v
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ => Complex.exp (-((α * t : ℝ) : ℂ))) =
        fun t : ℝ => (-(α : ℂ)) ^ k * Complex.exp (-((α * t : ℝ) : ℂ)) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => (-(α : ℂ)) ^ k * Complex.exp (-((α * t : ℝ) : ℂ)))
        ((-(α : ℂ)) ^ k * ((-(α : ℂ)) * Complex.exp (-((α * v : ℝ) : ℂ)))) v := by
      have h1 : HasDerivAt (fun t : ℝ => -((α * t : ℝ) : ℂ)) (-(α : ℂ)) v := by
        have hc := (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-(α : ℂ))
        convert hc using 1
        · funext t; simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring
        · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
      have h1e := h1.cexp
      have h1e' : HasDerivAt (fun t : ℝ => Complex.exp (-((α * t : ℝ) : ℂ)))
          ((-(α : ℂ)) * Complex.exp (-((α * v : ℝ) : ℂ))) v := by
        convert h1e using 1; ring
      exact h1e'.const_mul _
    rw [hd.deriv, pow_succ]; ring

theorem scsDiJ_decay5 :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ α : ℝ, 0 ≤ α → ∀ ξ : ℝ, ξ ≠ 0 →
      ‖scsDiJ α ξ‖ ≤ C₅ * Real.exp (-α / 4) / |ξ| ^ 5 := by
  obtain ⟨Mb, hMb_pos, hMb⟩ := scsDiBump_deriv_bounds 5
  refine ⟨4 * 6 * 32 * Mb * 1024 * 120, by positivity, fun α hα ξ hξ => ?_⟩
  let g : ℝ → ℂ := fun v => (scsDiBump v : ℂ) * Complex.exp (-((α * v : ℝ) : ℂ))
  have hexp_cd : ContDiff ℝ 5 (fun v : ℝ => Complex.exp (-((α * v : ℝ) : ℂ))) := by
    have hlin : ContDiff ℝ 5 (fun v : ℝ => -((α * v : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).neg
    exact hlin.cexp
  have hg_cd : ContDiff ℝ 5 g := (scsDiBump_contDiff.of_le (by simp)).mul hexp_cd
  have hg_supp : ∀ v ∉ Set.Icc (1 / 2 : ℝ) 4, g v = 0 := fun v hv => by
    simp [g, scsDiBump_eq_zero hv]
  have hg_d5 : ∀ v : ℝ, ‖iteratedDeriv 5 g v‖ ≤ 6 * 32 * Mb * 1024 * 120 * Real.exp (-α / 4) := fun v => by
    by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
    · have h1 : ContDiffAt ℝ 5 (fun t : ℝ => (scsDiBump t : ℂ)) v :=
        (scsDiBump_contDiff.of_le (by simp)).contDiffAt
      have h2 : ContDiffAt ℝ 5 (fun t : ℝ => Complex.exp (-((α * t : ℝ) : ℂ))) v := hexp_cd.contDiffAt
      change ‖iteratedDeriv 5 ((fun t : ℝ => (scsDiBump t : ℂ)) * (fun t : ℝ => Complex.exp (-((α * t : ℝ) : ℂ)))) v‖ ≤ _
      rw [iteratedDeriv_mul h1 h2]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 32 * Mb * 1024 * 120 * Real.exp (-α / 4)) fun j hj => ?_).trans ?_
      · show ‖(Nat.choose 5 j : ℂ) * iteratedDeriv j (fun t => (scsDiBump t : ℂ)) v *
            iteratedDeriv (5 - j) (fun t => Complex.exp (-((α * t : ℝ) : ℂ))) v‖ ≤
            32 * Mb * 1024 * 120 * Real.exp (-α / 4)
        have hj5 : j ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [iteratedDeriv_exp_neg_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
          Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hα, Complex.norm_exp]
        have hre : (-((α * v : ℝ) : ℂ)).re = -(α * v) := by simp
        rw [hre]
        have hch : (Nat.choose 5 j : ℝ) ≤ 32 := by
          have : Nat.choose 5 j ≤ 32 := by interval_cases j <;> decide
          exact_mod_cast this
        have hmb := hMb j hj5 v
        have hpow_exp : α ^ (5 - j) * Real.exp (-(α * v)) ≤ 1024 * 120 * Real.exp (-α / 4) := by
          set m := 5 - j
          have hm5 : m ≤ 5 := by omega
          have hexp_le : Real.exp (-(α * v)) ≤ Real.exp (-α / 4) * Real.exp (-α / 4) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith [hv.1, hα])
          have hpow_fac : (α / 4) ^ m / (m.factorial : ℝ) ≤ Real.exp (α / 4) :=
            Real.pow_div_factorial_le_exp (α / 4) (by positivity) m
          have hpow_m : α ^ m * Real.exp (-α / 4) ≤ 4 ^ m * (m.factorial : ℝ) := by
            have h1' : (α / 4) ^ m * Real.exp (-α / 4) ≤ (m.factorial : ℝ) := by
              have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
              have h2' := mul_le_mul_of_nonneg_right hpow_fac (Real.exp_pos (-α / 4)).le
              rw [show -α / 4 = -(α / 4) by ring] at h2' ⊢
              have h2'' : (α / 4) ^ m * Real.exp (-(α / 4)) / (m.factorial : ℝ) ≤ 1 := by
                rw [← div_mul_eq_mul_div]
                refine h2'.trans_eq ?_
                rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne']
              exact ((div_le_iff₀ hfac_pos).mp h2'').trans_eq (one_mul _)
            have h4m : α ^ m = 4 ^ m * (α / 4) ^ m := by
              rw [div_pow, mul_div_cancel₀ _ (by positivity)]
            rw [h4m, mul_assoc]
            exact mul_le_mul_of_nonneg_left h1' (by positivity)
          have h4m_le : (4 : ℝ) ^ m ≤ 1024 := by
            calc (4 : ℝ) ^ m ≤ (4 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hm5
              _ = 1024 := by norm_num
          have hfac_le : (m.factorial : ℝ) ≤ 120 := by
            have : m.factorial ≤ Nat.factorial 5 := Nat.factorial_le hm5
            have h5f : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
            exact (by exact_mod_cast this : (m.factorial : ℝ) ≤ ((Nat.factorial 5 : ℕ) : ℝ)).trans_eq h5f
          calc α ^ m * Real.exp (-(α * v))
              ≤ α ^ m * (Real.exp (-α / 4) * Real.exp (-α / 4)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (α ^ m * Real.exp (-α / 4)) * Real.exp (-α / 4) := by ring
            _ ≤ (4 ^ m * (m.factorial : ℝ)) * Real.exp (-α / 4) := mul_le_mul_of_nonneg_right hpow_m (Real.exp_pos _).le
            _ ≤ (1024 * 120) * Real.exp (-α / 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h4m_le hfac_le (by positivity) (by norm_num)) (Real.exp_pos _).le
            _ = 1024 * 120 * Real.exp (-α / 4) := by ring
        calc (Nat.choose 5 j : ℝ) * ‖iteratedDeriv j (fun t => (scsDiBump t : ℂ)) v‖ * (α ^ (5 - j) * Real.exp (-(α * v)))
            ≤ 32 * Mb * (1024 * 120 * Real.exp (-α / 4)) :=
              mul_le_mul (mul_le_mul hch hmb (norm_nonneg _) (by norm_num)) hpow_exp (by positivity) (by positivity)
          _ = 32 * Mb * 1024 * 120 * Real.exp (-α / 4) := by ring
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl
    · have hev : g =ᶠ[𝓝 v] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hv] with y hy
        exact hg_supp y hy
      rw [hev.iteratedDeriv_eq]; simp; positivity
  have hdec := (Bfi47Spec.Watt.fourier_ck_decay (k := 5) (a := (1 / 2 : ℝ)) (b := 4)
    (M₀ := 1) (Mk := 6 * 32 * Mb * 1024 * 120 * Real.exp (-α / 4)) (by norm_num) zero_le_one (by positivity)
    hg_cd hg_supp (fun v => by
      by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
      · dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scsDiBump_nonneg _), Complex.norm_exp]
        have hre : (-((α * v : ℝ) : ℂ)).re = -(α * v) := by simp
        rw [hre]
        exact (mul_le_mul (scsDiBump_le_one _) (Real.exp_le_one_iff.mpr (by nlinarith [hv.1, hα]))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      · rw [hg_supp v hv, norm_zero]; exact zero_le_one)
    hg_d5 (ξ / (2 * Real.pi))).2
  rw [← scsDiJ_eq_fourier] at hdec
  have h2pi : 2 * Real.pi * |ξ / (2 * Real.pi)| = |ξ| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_div_cancel₀ _ (by positivity)]
  rw [h2pi] at hdec
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr hξ) 5), mul_comm]
  refine hdec.trans ?_
  have hnn : 0 ≤ 6 * 32 * Mb * 1024 * 120 * Real.exp (-α / 4) := by positivity
  linarith

/-! ### 5. Main spectral lower bound for `transform (scsDiProfile T) (ordinaryK t)` -/

theorem transform_scsDiProfile_eq {T : ℝ} (hT : 0 < T) (t : ℝ) :
    R15Spec.transform (scsDiProfile T) (ordinaryK t) =
      ∫ v : ℝ, (scsDiBump v : ℂ) * (ordinaryK t (T * v) : ℂ) := by
  unfold R15Spec.transform
  have hzero : ∀ u ∉ Set.Ioi (0 : ℝ),
      scsDiProfile T u * (ordinaryK t u : ℂ) / (u : ℂ) = 0 := fun u hu => by
    have hnot : u ∉ Set.Icc (T / 2) (4 * T) := fun h => hu (lt_of_lt_of_le (by positivity) h.1)
    rw [scsDiProfile_support hT u hnot, zero_mul, zero_div]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hsimp : (fun u : ℝ => scsDiProfile T u * (ordinaryK t u : ℂ) / (u : ℂ)) =
      fun u : ℝ => (T⁻¹ : ℂ) * ((scsDiBump (u / T) : ℂ) * (ordinaryK t u : ℂ)) := by
    ext u
    by_cases hu : u ∈ Set.Icc (T / 2) (4 * T)
    · have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by positivity) hu.1).ne'
      have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      unfold scsDiProfile; push_cast; field_simp [hu_ne, hT_ne]
    · have hnot : u / T ∉ Set.Icc (1 / 2 : ℝ) 4 := fun h =>
        hu ⟨by have := (le_div_iff₀ hT).mp h.1; linarith, by have := (div_le_iff₀ hT).mp h.2; linarith⟩
      rw [scsDiProfile_support hT u hu, scsDiBump_eq_zero hnot]
      simp
  rw [hsimp, integral_const_mul]
  have hch := Measure.integral_comp_mul_left (g := fun u : ℝ => (scsDiBump (u / T) : ℂ) * (ordinaryK t u : ℂ)) T
  have hsub : (fun v : ℝ => (scsDiBump (T * v / T) : ℂ) * (ordinaryK t (T * v) : ℂ)) =
      fun v : ℝ => (scsDiBump v : ℂ) * (ordinaryK t (T * v) : ℂ) := by
    ext v; rw [mul_div_cancel_left₀ v hT.ne']
  rw [hsub, abs_of_pos (inv_pos.mpr hT), Complex.real_smul] at hch
  rw [← Complex.ofReal_inv, hch]

private theorem integrable_inv_pow5_tail {U : ℝ} (hU : 0 < U) :
    IntegrableOn (fun u : ℝ => |u| ^ (-(5 : ℝ))) {u : ℝ | U < |u|} ∧
    (∫ u in {u : ℝ | U < |u|}, |u| ^ (-(5 : ℝ))) = (1 / 2 : ℝ) * U ^ (-(4 : ℝ)) := by
  have hpos : IntegrableOn (fun u : ℝ => u ^ (-(5 : ℝ))) (Ioi U) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hU
  have hval_pos : (∫ u in Ioi U, u ^ (-(5 : ℝ))) = (1 / 4 : ℝ) * U ^ (-(4 : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hU]
    have : (-5 : ℝ) + 1 = -4 := by norm_num
    rw [this]; ring
  have hset : {u : ℝ | U < |u|} = Iio (-U) ∪ Ioi U := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]; constructor
    · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
    · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
  have hdisj : Disjoint (Iio (-U)) (Ioi U) := Set.disjoint_left.mpr fun x h1 h2 => by
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  have hneg : IntegrableOn (fun u : ℝ => |u| ^ (-(5 : ℝ))) (Iio (-U)) := by
    have h1 := hpos.comp_neg
    have heq : -Set.Ioi U = Set.Iio (-U) := by ext x; simp [lt_neg]
    rw [heq] at h1
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Iio
    rw [abs_of_neg (lt_trans (Set.mem_Iio.mp hu) (by linarith))]
  have hpos' : IntegrableOn (fun u : ℝ => |u| ^ (-(5 : ℝ))) (Ioi U) :=
    hpos.congr_fun (fun u hu => by rw [abs_of_pos (lt_trans hU hu)]) measurableSet_Ioi
  refine ⟨by rw [hset]; exact hneg.union hpos', ?_⟩
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hneg hpos']
  have hI1 : (∫ u in Iio (-U), |u| ^ (-(5 : ℝ))) = (1 / 4 : ℝ) * U ^ (-(4 : ℝ)) := by
    rw [← integral_indicator measurableSet_Iio, ← hval_pos, ← integral_indicator measurableSet_Ioi]
    have hch := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ => (Set.Ioi U).indicator (fun r : ℝ => r ^ (-(5 : ℝ))) u) volume
    rw [← hch]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    by_cases hu : u ∈ Set.Iio (-U)
    · have hnu : -u ∈ Set.Ioi U := by simp only [Set.mem_Iio, Set.mem_Ioi] at hu ⊢; linarith
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hnu, abs_of_neg (lt_trans (Set.mem_Iio.mp hu) (by linarith))]
    · have hnu : -u ∉ Set.Ioi U := fun h => hu (by simp only [Set.mem_Iio, Set.mem_Ioi] at h ⊢; linarith)
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnu]
  have hI2 : (∫ u in Ioi U, |u| ^ (-(5 : ℝ))) = (1 / 4 : ℝ) * U ^ (-(4 : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos (lt_trans hU hu)]]
    exact hval_pos
  rw [hI1, hI2]; ring

private theorem scs_di_transform_contour_eq {T t δ : ℝ} (hT_pos : 0 < T) (ht_pos : 0 < t)
    (hδ_pos : 0 < δ) (hδ_lt : δ < Real.pi / 2) :
    (∫ v : ℝ, (scsDiBump v : ℂ) * (ordinaryK t (T * v) : ℂ)) =
      ((Real.sqrt (Real.cosh (Real.pi * t)) * Real.exp (-t * (Real.pi / 2 - δ)) / 2 : ℝ) : ℂ) *
        ∫ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
          scsDiJ (T * Real.sin δ * Real.cosh u) (T * Real.cos δ * Real.sinh u) := by
  have hθ_pos : 0 < Real.pi / 2 - δ := by linarith
  have hθ_lt : Real.pi / 2 - δ < Real.pi / 2 := by linarith
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  let P_pref : ℝ := Real.sqrt (Real.cosh (Real.pi * t)) * Real.exp (-t * (Real.pi / 2 - δ)) / 2
  have hpt : ∀ v : ℝ, (scsDiBump v : ℂ) * (ordinaryK t (T * v) : ℂ) =
      (P_pref : ℂ) * ∫ u : ℝ,
        (scsDiBump v : ℂ) * Complex.exp (-((T * v * Real.sin δ * Real.cosh u : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * u - T * v * Real.cos δ * Real.sinh u : ℝ) : ℂ)) := fun v => by
    by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
    · have hTv : 0 < T * v := mul_pos hT_pos (by linarith [hv.1])
      have hsh := maassBesselK_contour_shift hTv ht_pos.le hθ_pos hθ_lt
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hsh
      unfold ordinaryK
      rw [Complex.ofReal_mul]
      have h2k : (maassBesselKDerivative t 0 (T * v) : ℂ) =
          ((Real.exp (-t * (Real.pi / 2 - δ)) / 2 : ℝ) : ℂ) *
            ∫ u : ℝ, Complex.exp (-((T * v * Real.sin δ * Real.cosh u : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((t * u - T * v * Real.cos δ * Real.sinh u : ℝ) : ℂ)) := by
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        have hsh' : (2 : ℂ) * (maassBesselKDerivative t 0 (T * v) : ℂ) =
            (Real.exp (-t * (Real.pi / 2 - δ)) : ℂ) *
              ∫ u : ℝ, Complex.exp (-((T * v * Real.sin δ * Real.cosh u : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((t * u - T * v * Real.cos δ * Real.sinh u : ℝ) : ℂ)) := by
          simpa [Complex.ofReal_mul] using hsh
        rw [show ((Real.exp (-t * (Real.pi / 2 - δ)) / 2 : ℝ) : ℂ) = (Real.exp (-t * (Real.pi / 2 - δ)) : ℂ) / 2 by push_cast; rfl]
        rw [div_mul_eq_mul_div, ← hsh', mul_div_cancel_left₀ _ h2ne]
      rw [h2k, ← mul_assoc, ← mul_assoc, ← integral_const_mul]; symm; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [P_pref]; push_cast; ring
    · rw [scsDiBump_eq_zero hv]; simp
  simp_rw [hpt, integral_const_mul]
  congr 1
  let K2 : ℝ × ℝ → ℂ := fun p =>
    (scsDiBump p.1 : ℂ) * Complex.exp (-((T * p.1 * Real.sin δ * Real.cosh p.2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((t * p.2 - T * p.1 * Real.cos δ * Real.sinh p.2 : ℝ) : ℂ))
  have hK2_int : Integrable K2 (volume.prod volume) := by
    have hdom1 : Integrable (fun v : ℝ => (Set.Icc (1 / 2 : ℝ) 4).indicator (fun _ => (1 : ℝ)) v) :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    have hc_pos : 0 < T * (1 / 2) * Real.sin δ := by positivity
    have hdom2 : Integrable (fun u : ℝ => Real.exp (-(T * (1 / 2) * Real.sin δ) * Real.cosh u)) :=
      integrable_exp_neg_mul_cosh hc_pos
    have hprod := hdom1.mul_prod hdom2
    refine hprod.mono' (by
      have hc : Continuous K2 :=
        ((Complex.continuous_ofReal.comp (scsDiBump.continuous.comp continuous_fst)).mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (by fun_prop)).neg)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))
      exact hc.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    by_cases hv : p.1 ∈ Set.Icc (1 / 2 : ℝ) 4
    · dsimp only [K2]
      rw [Set.indicator_of_mem hv, one_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (scsDiBump_nonneg _), Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-((T * p.1 * Real.sin δ * Real.cosh p.2 : ℝ) : ℂ)).re = -(T * p.1 * Real.sin δ * Real.cosh p.2) := by
        simp only [Complex.neg_re, Complex.ofReal_re]
      have hre2 : (Complex.I * ((t * p.2 - T * p.1 * Real.cos δ * Real.sinh p.2 : ℝ) : ℂ)).re = 0 := by
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self]
      rw [hre1, hre2, Real.exp_zero, mul_one]
      have hle_exp : Real.exp (-(T * p.1 * Real.sin δ * Real.cosh p.2)) ≤
          Real.exp (-(T * (1 / 2) * Real.sin δ) * Real.cosh p.2) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : T * (1 / 2) * Real.sin δ ≤ T * p.1 * Real.sin δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.1 hT_pos.le) hsin_pos.le
        nlinarith [Real.cosh_pos p.2]
      exact (mul_le_mul (scsDiBump_le_one _) hle_exp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    · dsimp only [K2]
      rw [scsDiBump_eq_zero hv, Set.indicator_of_notMem hv]; simp
  rw [MeasureTheory.integral_integral_swap hK2_int]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [K2, scsDiJ]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hph : Complex.exp (Complex.I * ((t * u - T * v * Real.cos δ * Real.sinh u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((T * Real.cos δ * Real.sinh u * v : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hre_eq : T * v * Real.sin δ * Real.cosh u = T * Real.sin δ * Real.cosh u * v := by ring
  rw [hph, hre_eq]; ring

private theorem scs_di_linearized_eq {C₅ T t δ : ℝ} (hC₅_pos : 0 < C₅)
    (hC₅ : ∀ α : ℝ, 0 ≤ α → ∀ ξ : ℝ, ξ ≠ 0 → ‖scsDiJ α ξ‖ ≤ C₅ * Real.exp (-α / 4) / |ξ| ^ 5)
    (hT_pos : 0 < T) (hsin_nn : 0 ≤ Real.sin δ) (hcos_pos : 0 < Real.cos δ) :
    (∫ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * scsDiJ (T * Real.sin δ) (T * Real.cos δ * u)) =
      ((2 * Real.pi / (T * Real.cos δ) : ℝ) : ℂ) *
        ((scsDiBump (t / (T * Real.cos δ)) : ℂ) * Complex.exp (-((T * Real.sin δ * (t / (T * Real.cos δ)) : ℝ) : ℂ))) := by
  let g₀ : ℝ → ℂ := fun v => (scsDiBump v : ℂ) * Complex.exp (-((T * Real.sin δ * v : ℝ) : ℂ))
  have hTcos_pos : 0 < T * Real.cos δ := mul_pos hT_pos hcos_pos
  have hTcos2pi_pos : 0 < T * Real.cos δ / (2 * Real.pi) := by positivity
  have hg₀_cont : Continuous g₀ :=
    (Complex.continuous_ofReal.comp scsDiBump.continuous).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (by fun_prop)).neg)
  have hg₀_supp : ∀ v ∉ Set.Icc (1 / 2 : ℝ) 4, g₀ v = 0 := fun v hv => by simp [g₀, scsDiBump_eq_zero hv]
  have hg₀_int : Integrable g₀ := by
    refine (hg₀_cont.integrableOn_Icc (a := (1 / 2 : ℝ)) (b := 4)).integrable_indicator measurableSet_Icc |>.congr
      (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, hg₀_supp v hv]
  have hFg₀_int : Integrable (𝓕 g₀) := by
    have hcontF : Continuous (𝓕 g₀) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg₀_int
    have hdom : Integrable (fun w : ℝ => (8 + C₅) * (1 + w ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul (8 + C₅)
    refine hdom.mono' hcontF.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    have heq_J : 𝓕 g₀ w = scsDiJ (T * Real.sin δ) (2 * Real.pi * w) := by
      rw [scsDiJ_eq_fourier, mul_div_cancel_left₀ w (by positivity)]
    rw [heq_J]
    have hα_nn : 0 ≤ T * Real.sin δ := mul_nonneg hT_pos.le hsin_nn
    by_cases hw : |w| ≤ 1
    · have h1 : ‖scsDiJ (T * Real.sin δ) (2 * Real.pi * w)‖ ≤ 4 :=
        (scsDiJ_norm_le hα_nn (2 * Real.pi * w)).trans (by
          have : Real.exp (-(T * Real.sin δ) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith)
      have h2 : 1 + w ^ 2 ≤ 2 := by nlinarith [sq_abs w, abs_nonneg w]
      have h3 : (1 / 2 : ℝ) ≤ (1 + w ^ 2)⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by positivity) h2
      nlinarith [hC₅_pos, h1, h3]
    · push Not at hw
      have hw0 : 2 * Real.pi * w ≠ 0 := by
        have : w ≠ 0 := fun h0 => by rw [h0, abs_zero] at hw; linarith
        exact mul_ne_zero (by positivity) this
      have h1 := hC₅ (T * Real.sin δ) hα_nn (2 * Real.pi * w) hw0
      have hexp : Real.exp (-(T * Real.sin δ) / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpi5 : 1 + w ^ 2 ≤ (2 * Real.pi * |w|) ^ 5 := by
        have hw1 : 1 ≤ |w| := hw.le
        have hw2 : w ^ 2 ≤ |w| ^ 5 := by rw [← sq_abs w]; exact pow_le_pow_right₀ hw1 (by decide)
        have h2 : 2 * |w| ^ 5 ≤ (2 * Real.pi * |w|) ^ 5 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by
            calc (2 : ℝ) ≤ 2 ^ 5 := by norm_num
              _ ≤ (2 * Real.pi) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 5) (by positivity)
        linarith [one_le_pow₀ hw1 (n := 5)]
      have hinv : ((2 * Real.pi * |w|) ^ 5)⁻¹ ≤ (1 + w ^ 2)⁻¹ := inv_anti₀ (by positivity) hpi5
      have hbd : ‖scsDiJ (T * Real.sin δ) (2 * Real.pi * w)‖ ≤ C₅ * (1 + w ^ 2)⁻¹ := by
        calc ‖scsDiJ (T * Real.sin δ) (2 * Real.pi * w)‖
            ≤ C₅ * Real.exp (-(T * Real.sin δ) / 4) / |2 * Real.pi * w| ^ 5 := h1
          _ ≤ C₅ * 1 / |2 * Real.pi * w| ^ 5 := by gcongr
          _ = C₅ * ((2 * Real.pi * |w|) ^ 5)⁻¹ := by
              rw [mul_one, div_eq_mul_inv, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          _ ≤ C₅ * (1 + w ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hC₅_pos.le
      exact hbd.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hinv_eq := congrFun (hg₀_cont.fourierInv_fourier_eq hg₀_int hFg₀_int) (t / (T * Real.cos δ))
  rw [Real.fourierInv_eq'] at hinv_eq
  have hch := Measure.integral_comp_mul_left
    (g := fun w : ℝ => Complex.exp (↑(2 * Real.pi * (w * (t / (T * Real.cos δ)))) * Complex.I) * 𝓕 g₀ w)
    (T * Real.cos δ / (2 * Real.pi))
  have hscale : (fun u : ℝ =>
      Complex.exp (↑(2 * Real.pi * ((T * Real.cos δ / (2 * Real.pi) * u) * (t / (T * Real.cos δ)))) * Complex.I) *
        𝓕 g₀ (T * Real.cos δ / (2 * Real.pi) * u)) =
      fun u : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * scsDiJ (T * Real.sin δ) (T * Real.cos δ * u) := by
    ext u
    rw [scsDiJ_eq_fourier]
    have harg1 : T * Real.cos δ / (2 * Real.pi) * u = T * Real.cos δ * u / (2 * Real.pi) := by ring
    have harg2 : 2 * Real.pi * (T * Real.cos δ / (2 * Real.pi) * u * (t / (T * Real.cos δ))) = t * u := by
      field_simp [hTcos_pos.ne', Real.pi_pos.ne']
    rw [harg2, harg1, mul_comm Complex.I]
  rw [hscale, abs_of_pos (inv_pos.mpr hTcos2pi_pos), Complex.real_smul] at hch
  have hinv_eq' : (∫ w : ℝ, Complex.exp (↑(2 * Real.pi * (w * (t / (T * Real.cos δ)))) * Complex.I) * 𝓕 g₀ w) =
      g₀ (t / (T * Real.cos δ)) := by
    refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans hinv_eq
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 3; ring
  rw [hinv_eq'] at hch
  have h1 : (((T * Real.cos δ / (2 * Real.pi))⁻¹ : ℝ) : ℂ) = ((2 * Real.pi / (T * Real.cos δ) : ℝ) : ℂ) := by
    rw [inv_div]
  have h2 : (((T * Real.cos δ / (2 * Real.pi))⁻¹ : ℝ) : ℂ) * g₀ (t / (T * Real.cos δ)) =
      ((2 * Real.pi / (T * Real.cos δ) : ℝ) : ℂ) * g₀ (t / (T * Real.cos δ)) := by rw [h1]
  exact hch.trans h2

private theorem continuous_scsDiJ_comp {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ u, 0 ≤ a u) : Continuous (fun u => scsDiJ (a u) (b u)) := by
  dsimp only [scsDiJ]
  refine continuous_of_dominated
    (F := fun u v : ℝ => (scsDiBump v : ℂ) * Complex.exp (-((a u * v : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((b u * v : ℝ) : ℂ)))
    (bound := fun v : ℝ => (Set.Icc (1 / 2 : ℝ) 4).indicator (fun _ => (1 : ℝ)) v)
    (fun u => by
      have hc : Continuous (fun v : ℝ => (scsDiBump v : ℂ) * Complex.exp (-((a u * v : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((b u * v : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.comp scsDiBump.continuous).mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
      exact hc.aestronglyMeasurable)
    (fun u => Eventually.of_forall fun v => by
      by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
      · rw [Set.indicator_of_mem hv, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (scsDiBump_nonneg _), Complex.norm_exp, Complex.norm_exp]
        have hre1 : (-((a u * v : ℝ) : ℂ)).re = -(a u * v) := by simp
        have hre2 : (-Complex.I * ((b u * v : ℝ) : ℂ)).re = 0 := by simp
        rw [hre1, hre2, Real.exp_zero, mul_one]
        exact (mul_le_mul (scsDiBump_le_one _) (Real.exp_le_one_iff.mpr (by nlinarith [hv.1, ha0 u]))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      · rw [Set.indicator_of_notMem hv, scsDiBump_eq_zero hv]; simp)
    ((continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall fun v =>
      ((continuous_const).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (ha.mul continuous_const)).neg)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hb.mul continuous_const)))))

set_option maxHeartbeats 800000 in
private theorem scs_di_exact_sub_lin_le {C₅ T t δ : ℝ} (hC₅_pos : 0 < C₅)
    (hC₅ : ∀ α : ℝ, 0 ≤ α → ∀ ξ : ℝ, ξ ≠ 0 → ‖scsDiJ α ξ‖ ≤ C₅ * Real.exp (-α / 4) / |ξ| ^ 5)
    (hT_ge10 : 10 ≤ T) (hδ_pos : 0 < δ) (hsin_ge : δ / 2 ≤ Real.sin δ) (hsin_le : Real.sin δ ≤ δ)
    (hTδ_le : T * δ ≤ 1 / 100) (hcos_ge : (7 / 8 : ℝ) ≤ Real.cos δ) (hcos_le : Real.cos δ ≤ 1) :
    ‖(∫ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        scsDiJ (T * Real.sin δ * Real.cosh u) (T * Real.cos δ * Real.sinh u)) -
      (∫ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
        scsDiJ (T * Real.sin δ) (T * Real.cos δ * u))‖ ≤
      (32 * C₅ + 80) * T ^ (-(7 : ℝ) / 5) := by
  have hT_pos : 0 < T := by linarith
  have hcos_pos : 0 < Real.cos δ := by linarith
  set U : ℝ := T ^ (-(3 : ℝ) / 5)
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hT_pos _
  have hU_le1 : U ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  let F_ex : ℝ → ℂ := fun u => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
    scsDiJ (T * Real.sin δ * Real.cosh u) (T * Real.cos δ * Real.sinh u)
  let F_ln : ℝ → ℂ := fun u => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
    scsDiJ (T * Real.sin δ) (T * Real.cos δ * u)
  have hFex_tail : ∀ u : ℝ, U < |u| → ‖F_ex u‖ ≤ 32 * C₅ * T ^ (-(5 : ℝ)) * |u| ^ (-(5 : ℝ)) := fun u hu => by
    dsimp only [F_ex]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hu_pos : 0 < |u| := lt_trans hU_pos hu
    have hsinh_ge : |u| ≤ |Real.sinh u| := abs_le_abs_sinh u
    have hξ_ge : (T / 2) * |u| ≤ |T * Real.cos δ * Real.sinh u| := by
      rw [abs_mul, abs_mul, abs_of_pos hT_pos, abs_of_pos hcos_pos]
      exact mul_le_mul (by nlinarith [hT_pos, hcos_ge]) hsinh_ge (abs_nonneg u) (by positivity)
    have hξ_ne : T * Real.cos δ * Real.sinh u ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hξ_ge; nlinarith [hT_pos, hu_pos]
    have hα_nn : 0 ≤ T * Real.sin δ * Real.cosh u :=
      mul_nonneg (mul_nonneg hT_pos.le (by linarith)) (Real.cosh_pos u).le
    have h1 := hC₅ (T * Real.sin δ * Real.cosh u) hα_nn (T * Real.cos δ * Real.sinh u) hξ_ne
    have hexp : Real.exp (-(T * Real.sin δ * Real.cosh u) / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpow : ((T / 2) * |u|) ^ 5 ≤ |T * Real.cos δ * Real.sinh u| ^ 5 :=
      pow_le_pow_left₀ (by positivity) hξ_ge 5
    calc ‖scsDiJ (T * Real.sin δ * Real.cosh u) (T * Real.cos δ * Real.sinh u)‖
        ≤ C₅ * 1 / ((T / 2) * |u|) ^ 5 :=
          h1.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp hC₅_pos.le) (by positivity) hpow)
      _ = 32 * C₅ * T ^ (-(5 : ℝ)) * |u| ^ (-(5 : ℝ)) := by
          rw [Real.rpow_neg hT_pos.le, Real.rpow_neg (abs_nonneg u),
            show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          field_simp [hT_pos.ne', hu_pos.ne']; ring
  have hFln_tail : ∀ u : ℝ, U < |u| → ‖F_ln u‖ ≤ 32 * C₅ * T ^ (-(5 : ℝ)) * |u| ^ (-(5 : ℝ)) := fun u hu => by
    dsimp only [F_ln]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hu_pos : 0 < |u| := lt_trans hU_pos hu
    have hξ_ge : (T / 2) * |u| ≤ |T * Real.cos δ * u| := by
      rw [abs_mul, abs_mul, abs_of_pos hT_pos, abs_of_pos hcos_pos]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hT_pos, hcos_ge]) (abs_nonneg u)
    have hξ_ne : T * Real.cos δ * u ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hξ_ge; nlinarith [hT_pos, hu_pos]
    have hα_nn : 0 ≤ T * Real.sin δ := mul_nonneg hT_pos.le (by linarith)
    have h1 := hC₅ (T * Real.sin δ) hα_nn (T * Real.cos δ * u) hξ_ne
    have hexp : Real.exp (-(T * Real.sin δ) / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpow : ((T / 2) * |u|) ^ 5 ≤ |T * Real.cos δ * u| ^ 5 :=
      pow_le_pow_left₀ (by positivity) hξ_ge 5
    calc ‖scsDiJ (T * Real.sin δ) (T * Real.cos δ * u)‖
        ≤ C₅ * 1 / ((T / 2) * |u|) ^ 5 :=
          h1.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp hC₅_pos.le) (by positivity) hpow)
      _ = 32 * C₅ * T ^ (-(5 : ℝ)) * |u| ^ (-(5 : ℝ)) := by
          rw [Real.rpow_neg hT_pos.le, Real.rpow_neg (abs_nonneg u),
            show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          field_simp [hT_pos.ne', hu_pos.ne']; ring
  have hdiff_pt : ∀ u : ℝ, |u| ≤ U → ‖F_ex u - F_ln u‖ ≤ 20 * (U ^ 2 + T * U ^ 3) := fun u hu => by
    dsimp only [F_ex, F_ln]
    rw [← mul_sub, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsub_eq : scsDiJ (T * Real.sin δ * Real.cosh u) (T * Real.cos δ * Real.sinh u) -
        scsDiJ (T * Real.sin δ) (T * Real.cos δ * u) =
        ∫ v in Set.Icc (1 / 2 : ℝ) 4,
          (scsDiBump v : ℂ) *
            (Complex.exp (-((T * Real.sin δ * Real.cosh u * v : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((T * Real.cos δ * Real.sinh u * v : ℝ) : ℂ)) -
             Complex.exp (-((T * Real.sin δ * v : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((T * Real.cos δ * u * v : ℝ) : ℂ))) := by
      have hJ_Icc : ∀ α ξ : ℝ, scsDiJ α ξ =
          ∫ v in Set.Icc (1 / 2 : ℝ) 4,
            (scsDiBump v : ℂ) * (Complex.exp (-((α * v : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((ξ * v : ℝ) : ℂ))) := fun α ξ => by
        unfold scsDiJ
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 4
        · rw [Set.indicator_of_mem hv]; ring
        · rw [Set.indicator_of_notMem hv, scsDiBump_eq_zero hv]; simp
      rw [hJ_Icc, hJ_Icc, ← integral_sub]
      · refine setIntegral_congr_fun measurableSet_Icc fun v _ => by ring
      · exact ((Complex.continuous_ofReal.comp scsDiBump.continuous).mul
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (by fun_prop)).neg).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))))).continuousOn.integrableOn_compact isCompact_Icc
      · exact ((Complex.continuous_ofReal.comp scsDiBump.continuous).mul
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (by fun_prop)).neg).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))))).continuousOn.integrableOn_compact isCompact_Icc
    rw [hsub_eq]
    have h1 := norm_setIntegral_le_of_norm_le_const (s := Set.Icc (1 / 2 : ℝ) 4)
      (f := fun v : ℝ => (scsDiBump v : ℂ) *
        (Complex.exp (-((T * Real.sin δ * Real.cosh u * v : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((T * Real.cos δ * Real.sinh u * v : ℝ) : ℂ)) -
         Complex.exp (-((T * Real.sin δ * v : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((T * Real.cos δ * u * v : ℝ) : ℂ))))
      (C := U ^ 2 + 4 * T * U ^ 3) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (fun v hv => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scsDiBump_nonneg _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (scsDiBump_le_one _)).trans ?_
        set e1 : ℂ := Complex.exp (-((T * Real.sin δ * Real.cosh u * v : ℝ) : ℂ))
        set e2 : ℂ := Complex.exp (-((T * Real.sin δ * v : ℝ) : ℂ))
        set p1 : ℂ := Complex.exp (-Complex.I * ((T * Real.cos δ * Real.sinh u * v : ℝ) : ℂ))
        set p2 : ℂ := Complex.exp (-Complex.I * ((T * Real.cos δ * u * v : ℝ) : ℂ))
        have htri : ‖e1 * p1 - e2 * p2‖ ≤ ‖e1 - e2‖ * ‖p1‖ + ‖e2‖ * ‖p1 - p2‖ := by
          have : e1 * p1 - e2 * p2 = (e1 - e2) * p1 + e2 * (p1 - p2) := by ring
          rw [this]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        have hp1_n : ‖p1‖ = 1 := by dsimp only [p1]; rw [Complex.norm_exp]; simp
        have hsin_pos : 0 < Real.sin δ := by linarith
        have hv0 : 0 ≤ v := by linarith [hv.1]
        have hTsv_nn : 0 ≤ T * Real.sin δ * v := by positivity
        have he2_n : ‖e2‖ ≤ 1 := by
          dsimp only [e2]; rw [Complex.norm_exp]
          have : (-((T * Real.sin δ * v : ℝ) : ℂ)).re = -(T * Real.sin δ * v) := by
            simp only [Complex.neg_re, Complex.ofReal_re]
          rw [this]; exact Real.exp_le_one_iff.mpr (by linarith only [hTsv_nn])
        have he_diff : ‖e1 - e2‖ ≤ U ^ 2 := by
          dsimp only [e1, e2]
          rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hge : T * Real.sin δ * v ≤ T * Real.sin δ * Real.cosh u * v := by
            have h1c := Real.one_le_cosh u
            nlinarith [hTsv_nn, h1c]
          have hsub_le : Real.exp (-(T * Real.sin δ * v)) - Real.exp (-(T * Real.sin δ * Real.cosh u * v)) ≤
              T * Real.sin δ * (Real.cosh u - 1) * v := by
            have hd := Real.add_one_le_exp (-(T * Real.sin δ * (Real.cosh u - 1) * v))
            have hfac : Real.exp (-(T * Real.sin δ * Real.cosh u * v)) =
                Real.exp (-(T * Real.sin δ * v)) * Real.exp (-(T * Real.sin δ * (Real.cosh u - 1) * v)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hfac]
            have h2 := mul_le_mul_of_nonneg_left hd (Real.exp_pos (-(T * Real.sin δ * v))).le
            have he2' : Real.exp (-(T * Real.sin δ * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hTsv_nn])
            have hnn : 0 ≤ T * Real.sin δ * (Real.cosh u - 1) * v := by
              have h1c : 0 ≤ Real.cosh u - 1 := sub_nonneg.mpr (Real.one_le_cosh u)
              positivity
            nlinarith
          rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), neg_sub]
          refine hsub_le.trans ?_
          have hcs := cosh_sub_one_le_sq (hu.trans hU_le1)
          have hu2 : u ^ 2 ≤ U ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
          have hTsin : T * Real.sin δ ≤ 1 / 100 :=
            (mul_le_mul_of_nonneg_left hsin_le hT_pos.le).trans hTδ_le
          have hcs_nn : 0 ≤ Real.cosh u - 1 := sub_nonneg.mpr (Real.one_le_cosh u)
          have hprod_le : T * Real.sin δ * (Real.cosh u - 1) * v ≤ (1 / 100) * u ^ 2 * 4 := by
            have h1 : T * Real.sin δ * (Real.cosh u - 1) ≤ (1 / 100) * u ^ 2 :=
              mul_le_mul hTsin hcs hcs_nn (by norm_num)
            exact mul_le_mul h1 hv.2 hv0 (by positivity)
          linarith only [hprod_le, hu2, sq_nonneg u]
        have hp_diff : ‖p1 - p2‖ ≤ 4 * T * U ^ 3 := by
          have hp_eq : p1 - p2 =
              Complex.exp (Complex.I * ((-(T * Real.cos δ * Real.sinh u * v) : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((-(T * Real.cos δ * u * v) : ℝ) : ℂ)) := by
            dsimp only [p1, p2]; congr 2 <;> push_cast <;> ring
          rw [hp_eq]
          refine (norm_cexp_I_sub_le _ _).trans ?_
          have hfac : -(T * Real.cos δ * Real.sinh u * v) - -(T * Real.cos δ * u * v) =
              -(T * Real.cos δ * v * (Real.sinh u - u)) := by ring
          have hv0 : 0 ≤ v := by linarith [hv.1]
          rw [hfac, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
          have hcu := abs_sinh_sub_self_le_cube (hu.trans hU_le1)
          have hu3 : |u| ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu 3
          have hTcv : T * Real.cos δ * v ≤ 4 * T := by
            have hTc : T * Real.cos δ ≤ T := mul_le_of_le_one_right hT_pos.le hcos_le
            nlinarith [hv.1, hv.2, hT_pos, hTc]
          exact mul_le_mul hTcv (hcu.trans hu3) (abs_nonneg _) (by positivity)
        nlinarith [htri, hp1_n, he2_n, he_diff, hp_diff, norm_nonneg (p1 - p2)])
    refine h1.trans ?_
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    nlinarith [sq_nonneg U, pow_nonneg hU_pos.le 3, hT_pos]
  have hFex_cont : Continuous F_ex :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
      (continuous_scsDiJ_comp (continuous_const.mul Real.continuous_cosh) (continuous_const.mul Real.continuous_sinh)
        fun u => mul_nonneg (mul_nonneg hT_pos.le (by linarith)) (Real.cosh_pos u).le)
  have hFln_cont : Continuous F_ln :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
      (continuous_scsDiJ_comp continuous_const (continuous_const.mul continuous_id)
        fun _ => mul_nonneg hT_pos.le (by linarith))
  obtain ⟨htail_int, htail_val⟩ := integrable_inv_pow5_tail hU_pos
  have hSmeas : MeasurableSet {u : ℝ | |u| ≤ U} := isClosed_le continuous_abs continuous_const |>.measurableSet
  have hScompl : {u : ℝ | |u| ≤ U}ᶜ = {u : ℝ | U < |u|} := by ext u; simp
  have hSIcc : {u : ℝ | |u| ≤ U} = Set.Icc (-U) U := by ext u; simp [abs_le]
  have hFex_int : Integrable F_ex := by
    rw [← integrableOn_univ, ← Set.union_compl_self {u : ℝ | |u| ≤ U}]
    refine IntegrableOn.union ?_ ?_
    · rw [hSIcc]; exact hFex_cont.continuousOn.integrableOn_compact isCompact_Icc
    · rw [hScompl]
      exact (htail_int.const_mul (32 * C₅ * T ^ (-(5 : ℝ)))).mono' hFex_cont.aestronglyMeasurable
        ((ae_restrict_mem (hScompl ▸ hSmeas.compl)).mono fun u hu => by
          simpa only [mul_assoc] using hFex_tail u hu)
  have hFln_int : Integrable F_ln := by
    rw [← integrableOn_univ, ← Set.union_compl_self {u : ℝ | |u| ≤ U}]
    refine IntegrableOn.union ?_ ?_
    · rw [hSIcc]; exact hFln_cont.continuousOn.integrableOn_compact isCompact_Icc
    · rw [hScompl]
      exact (htail_int.const_mul (32 * C₅ * T ^ (-(5 : ℝ)))).mono' hFln_cont.aestronglyMeasurable
        ((ae_restrict_mem (hScompl ▸ hSmeas.compl)).mono fun u hu => by
          simpa only [mul_assoc] using hFln_tail u hu)
  change ‖(∫ u : ℝ, F_ex u) - (∫ u : ℝ, F_ln u)‖ ≤ _
  rw [← integral_sub hFex_int hFln_int]
  have hsplit_int : (∫ u : ℝ, F_ex u - F_ln u) =
      (∫ u in {u : ℝ | |u| ≤ U}, (F_ex u - F_ln u)) + (∫ u in {u : ℝ | |u| ≤ U}ᶜ, (F_ex u - F_ln u)) :=
    (integral_add_compl hSmeas (hFex_int.sub hFln_int)).symm
  rw [hsplit_int]
  refine (norm_add_le _ _).trans ?_
  have hmain : ‖∫ u in {u : ℝ | |u| ≤ U}, (F_ex u - F_ln u)‖ ≤ 80 * T ^ (-(7 : ℝ) / 5) := by
    rw [hSIcc]
    have h1 := norm_setIntegral_le_of_norm_le_const (s := Set.Icc (-U) U)
      (C := 20 * (U ^ 2 + T * U ^ 3)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (fun u hu => hdiff_pt u (abs_le.mpr hu))
    refine h1.trans ?_
    rw [Measure.real_def, Real.volume_Icc, show U - -U = 2 * U by ring, ENNReal.toReal_ofReal (by positivity)]
    have hU3 : U ^ 3 ≤ T ^ (-(7 : ℝ) / 5) := by
      dsimp only [U]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hT_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hTU4 : T * U ^ 4 = T ^ (-(7 : ℝ) / 5) := by
      dsimp only [U]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hT_pos.le]
      nth_rw 1 [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos]
      congr 1; norm_num
    calc _ = 40 * U ^ 3 + 40 * (T * U ^ 4) := by ring
      _ ≤ 40 * T ^ (-(7 : ℝ) / 5) + 40 * T ^ (-(7 : ℝ) / 5) := by linarith [hU3, hTU4]
      _ = 80 * T ^ (-(7 : ℝ) / 5) := by ring
  have htail : ‖∫ u in {u : ℝ | |u| ≤ U}ᶜ, (F_ex u - F_ln u)‖ ≤ 32 * C₅ * T ^ (-(7 : ℝ) / 5) := by
    rw [hScompl]
    have hpt_t : ∀ u ∈ {u : ℝ | U < |u|}, ‖F_ex u - F_ln u‖ ≤ (64 * C₅ * T ^ (-(5 : ℝ))) * |u| ^ (-(5 : ℝ)) := fun u hu => by
      refine (norm_sub_le _ _).trans ?_
      have h1 := hFex_tail u hu; have h2 := hFln_tail u hu; linarith
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hFex_int.sub hFln_int).norm.integrableOn
        (htail_int.const_mul (64 * C₅ * T ^ (-(5 : ℝ)))) (hScompl ▸ hSmeas.compl) hpt_t)
    rw [integral_const_mul, htail_val] at h1
    refine h1.trans ?_
    have hTpow : T ^ (-(5 : ℝ)) * U ^ (-(4 : ℝ)) ≤ T ^ (-(7 : ℝ) / 5) := by
      dsimp only [U]
      rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc 64 * C₅ * T ^ (-(5 : ℝ)) * ((1 / 2 : ℝ) * U ^ (-(4 : ℝ)))
        = 32 * C₅ * (T ^ (-(5 : ℝ)) * U ^ (-(4 : ℝ))) := by ring
      _ ≤ 32 * C₅ * T ^ (-(7 : ℝ) / 5) := mul_le_mul_of_nonneg_left hTpow (by positivity)
  linarith

set_option maxHeartbeats 800000 in
/-- Uniform spectral lower bound for the single smooth bump `scsDiProfile T`:
there exists an absolute `T₀ ≥ 10` such that for all `T ≥ T₀` and `|t| ∈ [T, 2 T]`,
`1 / (4 * T) ≤ ‖R15Spec.transform (scsDiProfile T) (ordinaryK t)‖`. -/
theorem scs_di_transform_lower :
    ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∀ {T t : ℝ}, T₀ ≤ T → T ≤ |t| → |t| ≤ 2 * T →
      1 / (4 * T) ≤ ‖R15Spec.transform (scsDiProfile T) (ordinaryK t)‖ := by
  obtain ⟨C₅, hC₅_pos, hC₅⟩ := scsDiJ_decay5
  set T₀ : ℝ := max 10 ((64 * C₅ + 160) ^ 3)
  have hT₀_ge10 : 10 ≤ T₀ := le_max_left _ _
  refine ⟨T₀, hT₀_ge10, fun {T t} hT hlo hhi => ?_⟩
  have hord_even : ∀ s : ℝ, ordinaryK (-s) = ordinaryK s := fun s => by
    funext x; unfold ordinaryK maassBesselKDerivative
    rw [mul_neg, Real.cosh_neg]
    exact congrArg (Real.sqrt (Real.cosh (Real.pi * s)) * ·)
      (setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [show (-s) * u = -(s * u) by ring, Real.cos_neg])
  suffices hpos : ∀ {s : ℝ}, T ≤ s → s ≤ 2 * T →
      1 / (4 * T) ≤ ‖R15Spec.transform (scsDiProfile T) (ordinaryK s)‖ by
    rcases le_total 0 t with ht0 | ht0
    · exact hpos (by rwa [abs_of_nonneg ht0] at hlo) (by rwa [abs_of_nonneg ht0] at hhi)
    · rw [← hord_even t]
      exact hpos (s := -t) (by rwa [abs_of_nonpos ht0] at hlo) (by rwa [abs_of_nonpos ht0] at hhi)
  intro t ht_lo ht_hi
  have hT_ge10 : 10 ≤ T := hT₀_ge10.trans hT
  have hT_pos : 0 < T := by linarith
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht_lo
  set δ : ℝ := 1 / (100 * T)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 1000 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ_lt_pi2 : δ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_ge : δ / 2 ≤ Real.sin δ := sin_ge_half_of_le_one hδ_pos.le (by linarith)
  have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  have hcos_ge : (7 / 8 : ℝ) ≤ Real.cos δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ); nlinarith
  have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hTδ_le : T * δ ≤ 1 / 100 := by
    dsimp only [δ]; rw [show T * (1 / (100 * T)) = 1 / 100 by field_simp [hT_pos.ne']]
  rw [transform_scsDiProfile_eq hT_pos, scs_di_transform_contour_eq hT_pos ht_pos hδ_pos hδ_lt_pi2]
  let P_pref : ℝ := Real.sqrt (Real.cosh (Real.pi * t)) * Real.exp (-t * (Real.pi / 2 - δ)) / 2
  have hP_ge : (1 / 4 : ℝ) ≤ P_pref := by
    have hcosh : Real.exp (Real.pi * t) / 2 ≤ Real.cosh (Real.pi * t) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(Real.pi * t))]
    have hsq : Real.exp (Real.pi * t / 2) / Real.sqrt 2 ≤ Real.sqrt (Real.cosh (Real.pi * t)) := by
      rw [show Real.exp (Real.pi * t / 2) = Real.sqrt (Real.exp (Real.pi * t)) by
        have : Real.exp (Real.pi * t / 2) ^ 2 = Real.exp (Real.pi * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
        rw [← this, Real.sqrt_sq (Real.exp_pos _).le], ← Real.sqrt_div (Real.exp_pos _).le]
      exact Real.sqrt_le_sqrt hcosh
    have hprod : (1 / Real.sqrt 2 : ℝ) ≤ Real.sqrt (Real.cosh (Real.pi * t)) * Real.exp (-t * (Real.pi / 2 - δ)) := by
      have h1 := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-t * (Real.pi / 2 - δ))).le
      have h2 : Real.exp (Real.pi * t / 2) / Real.sqrt 2 * Real.exp (-t * (Real.pi / 2 - δ)) =
          Real.exp (t * δ) / Real.sqrt 2 := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      rw [h2] at h1
      have he1 : (1 : ℝ) ≤ Real.exp (t * δ) := Real.one_le_exp (by positivity)
      exact (div_le_div_of_nonneg_right he1 (Real.sqrt_nonneg 2)).trans h1
    have hrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hinv : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
      rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
    dsimp only [P_pref]; linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let I_exact : ℂ := ∫ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
    scsDiJ (T * Real.sin δ * Real.cosh u) (T * Real.cos δ * Real.sinh u)
  let I_lin : ℂ := ∫ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
    scsDiJ (T * Real.sin δ) (T * Real.cos δ * u)
  have hIlin_eq : I_lin = ((2 * Real.pi / (T * Real.cos δ) : ℝ) : ℂ) *
      ((scsDiBump (t / (T * Real.cos δ)) : ℂ) * Complex.exp (-((T * Real.sin δ * (t / (T * Real.cos δ)) : ℝ) : ℂ))) :=
    scs_di_linearized_eq hC₅_pos hC₅ hT_pos (by linarith) (by linarith)
  have hIlin_norm : Real.pi / T ≤ ‖I_lin‖ := by
    rw [hIlin_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hv_mem : t / (T * Real.cos δ) ∈ Set.Icc (1 : ℝ) 3 := by
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith [ht_lo, hcos_le, hT_pos]
      · rw [div_le_iff₀ (by positivity)]; nlinarith [ht_hi, hcos_ge, hT_pos]
    have hg₀_val : ‖(scsDiBump (t / (T * Real.cos δ)) : ℂ) *
        Complex.exp (-((T * Real.sin δ * (t / (T * Real.cos δ)) : ℝ) : ℂ))‖ =
        Real.exp (-(t * Real.sin δ / Real.cos δ)) := by
      rw [scsDiBump_eq_one hv_mem, Complex.ofReal_one, one_mul, Complex.norm_exp]
      have hre : (-((T * Real.sin δ * (t / (T * Real.cos δ)) : ℝ) : ℂ)).re = -(t * Real.sin δ / Real.cos δ) := by
        simp only [Complex.neg_re, Complex.ofReal_re]
        field_simp [hT_pos.ne', (show Real.cos δ ≠ 0 by linarith)]
      rw [hre]
    rw [hg₀_val]
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(t * Real.sin δ / Real.cos δ)) := by
      have harg : t * Real.sin δ / Real.cos δ ≤ 1 / 10 := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : t * Real.sin δ ≤ (2 * T) * δ := mul_le_mul ht_hi hsin_le (by linarith) (by positivity)
        have h2 : (2 * T) * δ = 1 / 50 := by dsimp only [δ]; field_simp [hT_pos.ne']; ring
        linarith
      linarith [Real.add_one_le_exp (-(t * Real.sin δ / Real.cos δ))]
    have hfac : 2 * Real.pi / T ≤ 2 * Real.pi / (T * Real.cos δ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_of_le_one_right hT_pos.le hcos_le)
    calc Real.pi / T = (2 * Real.pi / T) * (1 / 2) := by ring
      _ ≤ (2 * Real.pi / (T * Real.cos δ)) * Real.exp (-(t * Real.sin δ / Real.cos δ)) :=
          mul_le_mul hfac hexp_ge (by norm_num) (by positivity)
  have hdiff_bd : ‖I_exact - I_lin‖ ≤ (32 * C₅ + 80) * T ^ (-(7 : ℝ) / 5) :=
    scs_di_exact_sub_lin_le hC₅_pos hC₅ hT_ge10 hδ_pos hsin_ge hsin_le hTδ_le hcos_ge hcos_le
  have hsmall : (32 * C₅ + 80) * T ^ (-(7 : ℝ) / 5) ≤ Real.pi / (2 * T) := by
    have hT25 : 64 * C₅ + 160 ≤ T ^ ((2 : ℝ) / 5) := by
      have h1 : (64 * C₅ + 160) ^ 3 ≤ T := (le_max_right 10 _).trans hT
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at h2
      have h3 : (64 * C₅ + 160) ≤ (64 * C₅ + 160) ^ ((3 : ℕ) * ((2 : ℝ) / 5)) :=
        le_trans (le_of_eq (Real.rpow_one _).symm) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      exact h3.trans h2
    have hmul : (32 * C₅ + 80) * T ^ (-(7 : ℝ) / 5) * (2 * T) ≤ 1 := by
      have hT_eq : T ^ (-(7 : ℝ) / 5) * T = (T ^ ((2 : ℝ) / 5))⁻¹ := by
        rw [← Real.rpow_neg hT_pos.le]
        nth_rw 2 [← Real.rpow_one T]
        rw [← Real.rpow_add hT_pos]
        congr 1; norm_num
      calc (32 * C₅ + 80) * T ^ (-(7 : ℝ) / 5) * (2 * T)
          = (64 * C₅ + 160) * (T ^ (-(7 : ℝ) / 5) * T) := by ring
        _ = (64 * C₅ + 160) / T ^ ((2 : ℝ) / 5) := by rw [hT_eq, ← div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (by positivity)).mpr hT25
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have hIex_ge : Real.pi / (2 * T) ≤ ‖I_exact‖ := by
    have htri := norm_sub_norm_le I_lin I_exact
    rw [norm_sub_rev] at htri
    have hpi_half : Real.pi / T - Real.pi / (2 * T) = Real.pi / (2 * T) := by ring
    linarith
  calc 1 / (4 * T) ≤ (1 / 4 : ℝ) * (Real.pi / (2 * T)) := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / 4 : ℝ) * (Real.pi / (2 * T)) * (4 * T) = Real.pi / 2 := by field_simp [hT_pos.ne']
        linarith [Real.pi_gt_three]
    _ ≤ P_pref * ‖I_exact‖ := mul_le_mul hP_ge hIex_ge (by positivity) (by linarith)

end Bfi47Scs
