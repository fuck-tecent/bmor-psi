import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsRegHighOsc
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdSieve

/-!
# Exceptional Bessel Kernel `N = 4` `u`-IBP & Prime-Splitting Infrastructure (`ScsExcKernel`)

Provides the three clean building blocks for `ScsExcSpectral`:
1. Real-order modified Bessel `K` radial ODE (`r7_radial_K_real`) and `C^∞` bootstrap
   (`r7_wave_exc_K_smooth_ode`) for `r7WaveKernel (r7BesselK ((σ : ℂ) * I))` (`0 ≤ σ ≤ 1/4`).
2. Exceptional spectral integral bounds on `Pa.μ_exc 0`:
   - `scs_exc_kernel_triv_le` (low oscillation, `|ε| = 1`),
   - `scs_exc_kernel_ibp4_le` (high oscillation, `ε = -1`, `1 ≤ |lam|`, saving `|lam|^(-4)` via
     `ScsBesselAnalytic.ode_deriv_bounds_le_four` + `ibp_nonstationary_exp_linear_N4`).
3. Exact geometric prime-splitting identity (`geom_prime_split`) and elementary dyadic prime-count
   lower bound (`exists_dyadic_prime_set`, `card_primes_coprime_ge`) via `Chebyshev.pi_ge_of_four_le`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter MeasureTheory Set Real Complex
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window

/-! ### 1. Real-Order Bessel `K` ODE & `C^∞` Bootstrap (`0 ≤ σ ≤ 1/4`) -/

private theorem cosh_mul_le_cosh {s t : ℝ} (hs : |s| ≤ 1) : Real.cosh (s * t) ≤ Real.cosh t := by
  have hab : |s * t| ≤ |t| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg t) hs
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.cosh a ≤ Real.cosh b := fun a b ha hle => by
    rw [Real.cosh_eq, Real.cosh_eq]
    have hsub : (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) =
        (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) := by
      rw [mul_sub, mul_one, sub_mul, ← Real.exp_add, ← Real.exp_add]
      have h1' : b + -(a + b) = -a := by ring
      have h2' : a + -(a + b) = -b := by ring
      rw [h1', h2']; ring
    have he1 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hle)
    have he2 : 0 ≤ 1 - Real.exp (-(a + b)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    linarith [mul_nonneg he1 he2]
  rw [← Real.cosh_abs (s * t), ← Real.cosh_abs t]
  exact h1 |s * t| |t| (abs_nonneg _) hab

private theorem abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have hs := Real.cosh_sq_sub_sinh_sq x
  rw [← sq_abs (Real.sinh x)] at hs
  by_contra hlt; push Not at hlt
  have hsq : Real.cosh x ^ 2 < |Real.sinh x| ^ 2 := pow_lt_pow_left₀ hlt (Real.cosh_pos x).le (by norm_num)
  linarith

private theorem abs_sinh_mul_le_cosh {s t : ℝ} (hs : |s| ≤ 1) : |Real.sinh (s * t)| ≤ Real.cosh t :=
  (abs_sinh_le_cosh (s * t)).trans (cosh_mul_le_cosh hs)

private theorem tendsto_cosh_pow_exp_neg_mul_cosh_local (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => Real.cosh t ^ j * Real.exp (-x * Real.cosh t)) atTop (𝓝 0) := by
  have h1 : ∀ t : ℝ, 1 + t ^ 2 / 2 ≤ Real.cosh t := fun t => by
    have hs := Real.hasSum_cosh t
    rw [← hs.tsum_eq]
    have h := hs.summable.sum_le_tsum (Finset.range 2) (fun m _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))
    simpa [Finset.sum_range_succ, add_comm] using h
  have hdom : ∀ t : ℝ, Real.cosh t ^ j * Real.exp (-x * Real.cosh t) ≤
      ((j.factorial : ℝ) / (x / 2) ^ j) * Real.exp (-(x / 4) * t ^ 2) := fun t => by
    let b : ℝ := x / 2
    have hb : 0 < b := by dsimp only [b]; positivity
    have hC : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
    have hp := (div_le_iff₀ (by positivity : (0 : ℝ) < j.factorial)).mp
      (Real.pow_div_factorial_le_exp (b * Real.cosh t) (mul_nonneg hb.le hC) j)
    rw [mul_pow] at hp
    have hpow : Real.cosh t ^ j ≤ ((j.factorial : ℝ) / b ^ j) * Real.exp (b * Real.cosh t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb j)]; simpa only [mul_comm] using hp
    calc Real.cosh t ^ j * Real.exp (-x * Real.cosh t)
        ≤ (((j.factorial : ℝ) / b ^ j) * Real.exp (b * Real.cosh t)) * Real.exp (-x * Real.cosh t) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = ((j.factorial : ℝ) / b ^ j) * Real.exp (-b * Real.cosh t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [b]; ring
      _ ≤ ((j.factorial : ℝ) / b ^ j) * Real.exp (-(x / 4) * t ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have ht : t ^ 2 / 2 ≤ Real.cosh t := by linarith [h1 t]
          dsimp only [b]; nlinarith
  have hpos : 0 < x / 4 := by positivity
  have hm := (tendsto_const_mul_atTop_of_pos hpos).mpr (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have he : Tendsto (fun t : ℝ => Real.exp (-(x / 4) * t ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)
  exact squeeze_zero (fun _ => by positivity) hdom
    (by simpa only [mul_zero] using he.const_mul ((j.factorial : ℝ) / (x / 2) ^ j))

/-- Real-order Bessel `K` derivatives `∫_0^∞ (-cosh t)^j exp(-x cosh t) cosh(s t) dt`. -/
def scsRealBesselKDeriv (s : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (-Real.cosh t) ^ j * Real.exp (-x * Real.cosh t) * Real.cosh (s * t)

theorem eisensteinBesselK_real {s x : ℝ} (hs : |s| ≤ 1) (hx : 0 < x) :
    eisensteinBesselK (s : ℂ) x = (scsRealBesselKDeriv s 0 x : ℂ) := by
  let g (u : ℝ) : ℝ := Real.exp (s * u - x * Real.cosh u)
  have hnorm : ∀ u : ℝ, ‖g u‖ ≤ 2 * (Real.cosh u * Real.exp (-x * Real.cosh u)) := fun u => by
    dsimp only [g]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), sub_eq_add_neg, Real.exp_add]
    have he : Real.exp (s * u) ≤ 2 * Real.cosh (s * u) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(s * u))]
    have hc : Real.cosh (s * u) ≤ Real.cosh u := cosh_mul_le_cosh hs
    have hnn : 0 ≤ Real.exp (-x * Real.cosh u) := Real.exp_nonneg _
    rw [neg_mul] at *
    nlinarith
  have hExp : Integrable (fun u : ℝ => 2 * (Real.cosh u * Real.exp (-x * Real.cosh u))) := by
    have h1 := integrable_cosh_pow_exp_neg_mul_cosh 1 hx
    simp only [pow_one] at h1
    exact h1.const_mul 2
  have hgMeas : Measurable g := by dsimp only [g]; fun_prop
  have hg : Integrable g := hExp.mono' hgMeas.aestronglyMeasurable (Eventually.of_forall hnorm)
  have hgneg : Integrable (fun u : ℝ => g (-u)) :=
    hExp.mono' (hgMeas.comp measurable_neg).aestronglyMeasurable
      (Eventually.of_forall fun u => by simpa only [Real.cosh_neg] using hnorm (-u))
  have hsplit : (∫ u : ℝ, g u) = (∫ u in Set.Iic (0 : ℝ), g u) + (∫ u in Set.Ioi (0 : ℝ), g u) := by
    have h := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hg
    rw [Set.compl_Iic] at h; exact h.symm
  have hrefl : (∫ u in Set.Iic (0 : ℝ), g u) = ∫ u in Set.Ioi (0 : ℝ), g (-u) := by simp
  have hadd : (∫ u in Set.Ioi (0 : ℝ), g (-u)) + (∫ u in Set.Ioi (0 : ℝ), g u) =
      ∫ u in Set.Ioi (0 : ℝ), (g (-u) + g u) := (integral_add hgneg.integrableOn hg.integrableOn).symm
  have hpair : ∀ u : ℝ, g (-u) + g u = 2 * (Real.exp (-x * Real.cosh u) * Real.cosh (s * u)) := fun u => by
    dsimp only [g]
    rw [Real.cosh_neg, mul_neg, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.cosh_eq (s * u), neg_mul]
    ring
  have hreal : (1 / 2 : ℝ) * (∫ u : ℝ, g u) = scsRealBesselKDeriv s 0 x := by
    rw [hsplit, hrefl, hadd]
    simp_rw [hpair, integral_const_mul]
    unfold scsRealBesselKDeriv
    simp only [pow_zero, one_mul]; ring
  unfold eisensteinBesselK
  have hcast_eq : (fun u : ℝ => Complex.exp ((s : ℂ) * (u : ℂ) - ((x * Real.cosh u : ℝ) : ℂ))) =
      fun u : ℝ => (g u : ℂ) := funext fun u => by
    dsimp only [g]; rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_exp]
  rw [hcast_eq, show (∫ u : ℝ, (g u : ℂ)) = ((∫ u : ℝ, g u : ℝ) : ℂ) from Complex.ofRealCLM.integral_comp_comm hg, ← hreal]
  push_cast; ring

theorem scsRealBesselKDeriv_hasDerivAt {s x : ℝ} (hs : |s| ≤ 1) (j : ℕ) (hx : 0 < x) :
    HasDerivAt (scsRealBesselKDeriv s j) (scsRealBesselKDeriv s (j + 1) x) x := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F (m : ℕ) (y t : ℝ) := (-Real.cosh t) ^ m * Real.exp (-y * Real.cosh t) * Real.cosh (s * t)
  have hm (m : ℕ) (y : ℝ) : Measurable (F m y) := by dsimp only [F]; fun_prop
  have hnorm (m : ℕ) (y t : ℝ) :
      ‖F m y t‖ ≤ Real.cosh t ^ (m + 1) * Real.exp (-y * Real.cosh t) := by
    simp only [F, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.cosh_pos t).le,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hc := cosh_mul_le_cosh (t := t) hs
    rw [pow_succ]
    calc Real.cosh t ^ m * Real.exp (-y * Real.cosh t) * Real.cosh (s * t)
        ≤ Real.cosh t ^ m * Real.exp (-y * Real.cosh t) * Real.cosh t :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Real.cosh t ^ m * Real.cosh t * Real.exp (-y * Real.cosh t) := by ring
  have hd (y t : ℝ) : HasDerivAt (fun y => F j y t) (F (j + 1) y t) y := by
    have h := (((hasDerivAt_id y).mul_const (-Real.cosh t)).exp.const_mul ((-Real.cosh t) ^ j)).mul_const
      (Real.cosh (s * t))
    convert h using 1 <;> simp [F, neg_mul, mul_neg, pow_succ, mul_assoc, mul_left_comm, mul_comm]
  have hleft : Integrable (F j x) μ :=
    (integrable_cosh_pow_exp_neg_mul_cosh (j + 1) hx).integrableOn.mono'
      (hm j x).aestronglyMeasurable (Eventually.of_forall fun t => hnorm j x t)
  let S := Set.Ioi (x / 2)
  have hS : S ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hbound (t y : ℝ) (hy : y ∈ S) :
      ‖F (j + 1) y t‖ ≤ Real.cosh t ^ (j + 2) * Real.exp (-(x / 2) * Real.cosh t) := by
    refine (hnorm (j + 1) y t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hy' : x / 2 < y := hy
    exact mul_le_mul_of_nonneg_right (neg_le_neg hy'.le) (Real.cosh_pos t).le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hS
    (Eventually.of_forall fun y => (hm j y).aestronglyMeasurable) hleft
    (hm (j + 1) x).aestronglyMeasurable (Eventually.of_forall hbound)
    (integrable_cosh_pow_exp_neg_mul_cosh (j + 2) (show 0 < x / 2 by positivity)).integrableOn
    (Eventually.of_forall fun t y _ => hd y t)).2

theorem scsRealBesselK_equation {s x : ℝ} (hs : |s| ≤ 1) (hx : 0 < x) :
    x ^ 2 * scsRealBesselKDeriv s 2 x + x * scsRealBesselKDeriv s 1 x +
      (-(x ^ 2) - s ^ 2) * scsRealBesselKDeriv s 0 x = 0 := by
  let E (t : ℝ) := Real.exp (-x * Real.cosh t)
  let F (j : ℕ) (t : ℝ) := (-Real.cosh t) ^ j * E t * Real.cosh (s * t)
  let G (t : ℝ) := E t * (-x * Real.sinh t * Real.cosh (s * t) - s * Real.sinh (s * t))
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hF (j : ℕ) : Integrable (F j) μ := by
    apply (integrable_cosh_pow_exp_neg_mul_cosh (j + 1) hx).integrableOn.mono'
      (show Measurable (F j) from by dsimp only [F, E]; fun_prop).aestronglyMeasurable
    filter_upwards with t
    simp only [F, E, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.cosh_pos t).le,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.cosh_pos _).le]
    have hc := cosh_mul_le_cosh (t := t) hs
    rw [pow_succ]
    calc Real.cosh t ^ j * Real.exp (-x * Real.cosh t) * Real.cosh (s * t)
        ≤ Real.cosh t ^ j * Real.exp (-x * Real.cosh t) * Real.cosh t :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = Real.cosh t ^ j * Real.cosh t * Real.exp (-x * Real.cosh t) := by ring
  have hG (t : ℝ) : HasDerivAt G (x ^ 2 * F 2 t + x * F 1 t + (-(x ^ 2) - s ^ 2) * F 0 t) t := by
    have hE := ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
    have harg := (hasDerivAt_id t).const_mul s
    have hsh := (Real.hasDerivAt_sinh t).const_mul (-x)
    have hch_s : HasDerivAt (fun u => Real.cosh (s * u)) (Real.sinh (s * t) * s) t := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_cosh (s * t)).comp t harg
    have hsh_s : HasDerivAt (fun u => Real.sinh (s * u)) (Real.cosh (s * t) * s) t := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_sinh (s * t)).comp t harg
    have hpoly := (hsh.mul hch_s).sub (hsh_s.const_mul s)
    convert hE.mul hpoly using 1
    simp only [E, F, Pi.mul_apply, Pi.sub_apply, pow_two, pow_one, pow_zero, one_mul, neg_mul, mul_neg]
    linear_combination
      (x ^ 2 * Real.exp (-(x * Real.cosh t)) * Real.cosh (s * t)) * (Real.cosh_sq_sub_sinh_sq t)
  have hGnorm (t : ℝ) : ‖G t‖ ≤
      x * (Real.cosh t ^ 2 * E t) + |s| * (Real.cosh t ^ 1 * E t) := by
    dsimp only [G]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)).trans ?_
    simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hx,
      abs_of_pos (Real.cosh_pos _), pow_two, pow_one]
    have h1 : x * |Real.sinh t| * Real.cosh (s * t) ≤ x * (Real.cosh t * Real.cosh t) := by
      have hsh := abs_sinh_le_cosh t
      have hch := cosh_mul_le_cosh (t := t) hs
      calc x * |Real.sinh t| * Real.cosh (s * t)
          ≤ x * Real.cosh t * Real.cosh t := by gcongr
        _ = x * (Real.cosh t * Real.cosh t) := by ring
    have h2 : |s| * |Real.sinh (s * t)| ≤ |s| * Real.cosh t :=
      mul_le_mul_of_nonneg_left (abs_sinh_mul_le_cosh hs) (abs_nonneg s)
    dsimp only [E]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.exp_nonneg (-x * Real.cosh t))]
  have hzero : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm hGnorm
    simpa only [E, mul_zero, add_zero] using
      ((tendsto_cosh_pow_exp_neg_mul_cosh_local 2 hx).const_mul x).add
        ((tendsto_cosh_pow_exp_neg_mul_cosh_local 1 hx).const_mul |s|)
  have hInt : IntegrableOn (fun t => x ^ 2 * F 2 t + x * F 1 t + (-(x ^ 2) - s ^ 2) * F 0 t) (Set.Ioi 0) :=
    (((hF 2).const_mul _).add ((hF 1).const_mul _)).add ((hF 0).const_mul _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hG t) hInt hzero
  have hA : Integrable (fun t => x ^ 2 * F 2 t) μ := (hF 2).const_mul _
  have hB : Integrable (fun t => x * F 1 t) μ := (hF 1).const_mul _
  have hC : Integrable (fun t => (-(x ^ 2) - s ^ 2) * F 0 t) μ := (hF 0).const_mul _
  rw [show G 0 = 0 by simp [G], sub_zero] at h
  have hAB : (∫ t, x ^ 2 * F 2 t + x * F 1 t ∂μ) =
      (∫ t, x ^ 2 * F 2 t ∂μ) + (∫ t, x * F 1 t ∂μ) := integral_add hA hB
  have hABC : (∫ t, x ^ 2 * F 2 t + x * F 1 t + (-(x ^ 2) - s ^ 2) * F 0 t ∂μ) =
      (∫ t, x ^ 2 * F 2 t + x * F 1 t ∂μ) + (∫ t, (-(x ^ 2) - s ^ 2) * F 0 t ∂μ) := by
    simpa only [Pi.add_apply] using integral_add (hA.add hB) hC
  change (∫ t, x ^ 2 * F 2 t + x * F 1 t + (-(x ^ 2) - s ^ 2) * F 0 t ∂μ) = 0 at h
  rw [hABC, hAB] at h
  simpa only [integral_const_mul, F, E, μ, scsRealBesselKDeriv] using h

theorem r7_radial_K_real {s : ℝ} (hs : |s| ≤ 1) :
    R7RadialODE (-1) ((s : ℂ) ^ 2) (eisensteinBesselK (s : ℂ)) := by
  refine ⟨fun x => (scsRealBesselKDeriv s 1 x : ℂ), fun x => (scsRealBesselKDeriv s 2 x : ℂ), fun x hx => ?_⟩
  have he : eisensteinBesselK (s : ℂ) =ᶠ[𝓝 x] fun y => (scsRealBesselKDeriv s 0 y : ℂ) := by
    filter_upwards [lt_mem_nhds hx] with y hy using eisensteinBesselK_real hs hy
  refine ⟨(scsRealBesselKDeriv_hasDerivAt hs 0 hx).ofReal_comp.congr_of_eventuallyEq he,
    (scsRealBesselKDeriv_hasDerivAt hs 1 hx).ofReal_comp, ?_⟩
  have h := congrArg Complex.ofReal (scsRealBesselK_equation hs hx)
  push_cast at h
  rw [eisensteinBesselK_real hs hx]
  linear_combination h

/-- `C^∞` smoothness and radial log-ODE for the exceptional wave kernel `r7WaveKernel (r7BesselK ((σ : ℂ) * I))`. -/
theorem r7_wave_exc_K_smooth_ode {σ X : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 4) (hX : 0 < X) :
    let g : ℝ → ℂ := fun u => r7WaveKernel (r7BesselK ((σ : ℂ) * Complex.I)) (X * Real.exp u)
    ContDiff ℝ ∞ g ∧
      ∀ u : ℝ, deriv (deriv g) u = (r7Potential 1 X u + ((2 * σ : ℝ) : ℂ) ^ 2) * g u := by
  intro g
  set s : ℝ := -(2 * σ)
  have hs : |s| ≤ 1 := by dsimp only [s]; rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  have h2is : 2 * Complex.I * ((σ : ℂ) * Complex.I) = (s : ℂ) := by
    dsimp only [s]; push_cast
    calc 2 * Complex.I * ((σ : ℂ) * Complex.I) = 2 * (σ : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 2 * (σ : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = -(2 * (σ : ℂ)) := by ring
  have hK_eq : r7WaveKernel (r7BesselK ((σ : ℂ) * Complex.I)) =
      fun x => ((4 : ℂ)⁻¹ * (8 * Complex.cosh ((Real.pi : ℂ) * ((σ : ℂ) * Complex.I)))) *
        eisensteinBesselK (s : ℂ) x := funext fun x => by
    unfold r7WaveKernel r7BesselK; rw [h2is]; ring
  have hrad : R7RadialODE (-1) ((s : ℂ) ^ 2) (r7WaveKernel (r7BesselK ((σ : ℂ) * Complex.I))) := by
    rw [hK_eq]; exact (r7_radial_K_real hs).const_mul _
  obtain ⟨hg2, hop⟩ := hrad.log hX
  have hsq : (s : ℂ) ^ 2 = ((2 * σ : ℝ) : ℂ) ^ 2 := by dsimp only [s]; push_cast; ring
  have hode : ∀ u : ℝ, deriv (deriv g) u = (r7Potential 1 X u + ((2 * σ : ℝ) : ℂ) ^ 2) * g u := fun u => by
    have h1 := congrFun hop u
    unfold r7Op at h1
    unfold r7Potential at h1 ⊢
    simp only [Pi.add_apply, Pi.mul_apply, neg_one_mul, one_mul] at h1 ⊢
    rw [hsq] at h1
    linear_combination h1
  have hpot_sm : ContDiff ℝ ∞ (fun u : ℝ => r7Potential 1 X u + ((2 * σ : ℝ) : ℂ) ^ 2) :=
    (r7_potential_smooth 1 X).add contDiff_const
  have hboot : ∀ n : ℕ, ContDiff ℝ n g := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => exact hg2.of_le (by norm_num)
      | 1 => exact hg2.of_le (by norm_num)
      | 2 => exact hg2
      | k + 3 =>
        have hgk1 : ContDiff ℝ (k + 1 : ℕ) g := ih (k + 1) (by omega)
        have hdd : ContDiff ℝ (k + 1 : ℕ) (deriv (deriv g)) := by
          have heq : deriv (deriv g) = fun u => (r7Potential 1 X u + ((2 * σ : ℝ) : ℂ) ^ 2) * g u := funext hode
          rw [heq]
          exact (hpot_sm.of_le (WithTop.coe_le_coe.mpr le_top)).mul hgk1
        have hg11 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) g := by
          simpa only [show ((1 : ℕ) + 1 : WithTop ℕ∞) = (2 : WithTop ℕ∞) by norm_num] using hg2
        have hd_diff : Differentiable ℝ (deriv g) :=
          (contDiff_succ_iff_deriv.mp hg11).2.2.differentiable (by simp)
        have hd_cd : ContDiff ℝ (k + 2 : ℕ) (deriv g) :=
          contDiff_succ_iff_deriv.mpr ⟨hd_diff, by simp, hdd⟩
        exact contDiff_succ_iff_deriv.mpr ⟨hg2.differentiable (by simp), by simp, hd_cd⟩
  exact ⟨contDiff_infty.mpr hboot, hode⟩

/-! ### 2. Exceptional Spectral Integral Bounds on `Pa.μ_exc 0` -/

/-- Trivial `L^∞` exceptional spectral integral bound on `Pa.μ_exc 0` (`|ε| = 1`, `0 < X ≤ 1`). -/
theorem scs_exc_kernel_triv_le {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {X M_φ A_res : ℝ}
    {φ : ℝ → ℂ} (Pa : ScsAnyRes r s ε A_res)
    (hX : 0 < X) (hX1 : X ≤ 1) (hMφ : 0 ≤ M_φ) (hAres : 0 ≤ A_res)
    (hφ_bd : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u‖ ≤ M_φ) :
    let _ := Pa.mΩ
    ∀ᵐ i ∂Pa.μ_exc 0, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
      256 * M_φ * A_res * (1 + |Real.log X|) * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i := by
  let _ : MeasurableSpace Pa.Ω := Pa.mΩ
  have hkl := (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_le (Pa.kernel_log 0 X hX)
  filter_upwards [hkl] with i hlog
  change R7LogKernel 0 X (A_res * (1 + |Real.log X|) ^ 1 * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i)
    (fun v => Pa.K i (X * Real.exp v)) at hlog
  rw [pow_one] at hlog
  set B : ℝ := A_res * (1 + |Real.log X|) * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hpt : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u * Pa.K i (X * Real.exp u)‖ ≤ 16 * M_φ * B := fun u hu => by
    rw [norm_mul]
    have hKu : ‖Pa.K i (X * Real.exp u)‖ ≤ 16 * B := by
      rcases hlog with ⟨_, hb⟩ | ⟨_, _, _, _, _, _, hb⟩
      · have h16 : (1 + X) ^ 4 ≤ 16 := by
          calc (1 + X) ^ 4 ≤ (1 + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
            _ = 16 := by norm_num
        exact (hb u hu).trans (by nlinarith)
      · have h1 := hb u hu; simp only [Nat.cast_zero, zero_add, mul_one] at h1; linarith
    calc ‖φ u‖ * ‖Pa.K i (X * Real.exp u)‖ ≤ M_φ * (16 * B) := mul_le_mul (hφ_bd u hu) hKu (norm_nonneg _) hMφ
      _ = 16 * M_φ * B := by ring
  unfold r7SpectralIntegral
  refine (norm_setIntegral_le_of_norm_le_const (by simp) hpt).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by norm_num : (-8 : ℝ) ≤ 8)]; dsimp only [B]; ring

/-- High-oscillation (`ε = -1`, `1 ≤ |lam|`) `N = 4` `u`-IBP exceptional spectral integral bound on `Pa.μ_exc 0`,
saving `|lam|^(-4)` via `ode_deriv_bounds_le_four` + `ibp_nonstationary_exp_linear_N4`! -/
theorem scs_exc_kernel_ibp4_le :
    ∃ C_e4 : ℝ, 0 < C_e4 ∧
      ∀ {r s : ℕ} [NeZero (r * s)] {X M_ψ B_ψ lam A_res : ℝ} {ψ : ℝ → ℂ}
        (Pa : ScsAnyRes r s (-1) A_res),
        0 < X → X ≤ 1 → 0 ≤ M_ψ → 1 ≤ B_ψ → 1 ≤ |lam| → 0 ≤ A_res →
        ContDiff ℝ ∞ ψ → Function.support ψ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 4, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k ψ u‖ ≤ M_ψ * B_ψ ^ k) →
        let φ : ℝ → ℂ := fun u => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ))
        let _ := Pa.mΩ
        ∀ᵐ i ∂Pa.μ_exc 0, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
          C_e4 * M_ψ * B_ψ ^ 4 * A_res * (1 + |Real.log X|) *
            (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i / |lam| ^ 4 := by
  obtain ⟨C_ode, hCode_pos, hode_bd⟩ := ode_deriv_bounds_le_four
  let C_e4 : ℝ := 10 ^ 10 * 16 * (16 * C_ode * 1024) * (Real.exp 56) ^ 4
  refine ⟨C_e4, by positivity, ?_⟩
  intro r s _ X M_ψ B_ψ lam A_res ψ Pa hX hX1 hMψ hBψ hlam1 hAres hψ hsupp hψ_bd φ
  let _ : MeasurableSpace Pa.Ω := Pa.mΩ
  have hX_lo : 0 < X * Real.exp (-1) := mul_pos hX (Real.exp_pos _)
  have hX_hi : 0 < X * Real.exp 1 := mul_pos hX (Real.exp_pos _)
  have hkl_lo := (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_le (Pa.kernel_log 0 (X * Real.exp (-1)) hX_lo)
  have hkl_hi := (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_le (Pa.kernel_log 0 (X * Real.exp 1) hX_hi)
  filter_upwards [Pa.exc_kernel, hkl_lo, hkl_hi] with i hexc hlog_lo hlog_hi
  obtain ⟨ha0, ha_q, hKi⟩ := hexc
  have hKi' : ∀ x : ℝ, Pa.K i x = r7WaveKernel (r7BesselK ((Pa.a i : ℂ) * Complex.I)) x := fun x => by
    have h := hKi x; simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h; exact h
  set g : ℝ → ℂ := fun u => r7WaveKernel (r7BesselK ((Pa.a i : ℂ) * Complex.I)) (X * Real.exp u)
  obtain ⟨hg_sm, hg_ode⟩ := r7_wave_exc_K_smooth_ode ha0 ha_q hX
  -- Step 1: Bound `‖g u‖ ≤ M_K` on ALL of `[-9, 9]` by combining `[-9, 7]` (`hlog_lo`) and `[-7, 9]` (`hlog_hi`)!
  set Y_X : ℝ := max 1 ((4 * Real.pi / X) ^ 2)
  have hYX_ge1 : 1 ≤ Y_X := le_max_left _ _
  have hYX_pos : 0 < Y_X := by linarith
  set M_K : ℝ := 1024 * A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i
  have hMK_nn : 0 ≤ M_K := by dsimp only [M_K]; positivity
  have hlog_shift : ∀ c : ℝ, |c| = 1 → 1 + |Real.log (X * Real.exp c)| ≤ 2 * (1 + |Real.log X|) := fun c hc => by
    rw [Real.log_mul hX.ne' (Real.exp_pos c).ne', Real.log_exp]
    have htri := abs_add_le (Real.log X) c
    linarith [abs_nonneg (Real.log X)]
  have hg_9 : ∀ u ∈ Set.Icc (-9 : ℝ) 9, ‖g u‖ ≤ M_K := fun u hu => by
    by_cases hu7 : u ≤ 7
    · -- `u ∈ [-9, 7]` → `v = u + 1 ∈ [-8, 8]`, `X * exp u = (X * exp (-1)) * exp v`!
      have hv : u + 1 ∈ Set.Icc (-8 : ℝ) 8 := ⟨by linarith [hu.1], by linarith⟩
      have heq_x : X * Real.exp u = (X * Real.exp (-1)) * Real.exp (u + 1) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      change R7LogKernel 0 (X * Real.exp (-1))
        (A_res * (1 + |Real.log (X * Real.exp (-1))|) ^ 1 *
          (max 1 ((4 * Real.pi / (X * Real.exp (-1))) ^ 2)) ^ Pa.a i)
        (fun v => Pa.K i ((X * Real.exp (-1)) * Real.exp v)) at hlog_lo
      rw [pow_one] at hlog_lo
      have harg_le : max 1 ((4 * Real.pi / (X * Real.exp (-1))) ^ 2) ≤ Real.exp 2 * Y_X := by
        have he2_ge1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        refine max_le (by nlinarith) ?_
        have hrew : (4 * Real.pi / (X * Real.exp (-1))) ^ 2 = Real.exp 2 * (4 * Real.pi / X) ^ 2 := by
          rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul, mul_pow, ← Real.exp_nat_mul]
          norm_num; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos 2).le
      have hpow_le : (max 1 ((4 * Real.pi / (X * Real.exp (-1))) ^ 2)) ^ Pa.a i ≤ 2 * Y_X ^ Pa.a i := by
        calc (max 1 ((4 * Real.pi / (X * Real.exp (-1))) ^ 2)) ^ Pa.a i
            ≤ (Real.exp 2 * Y_X) ^ Pa.a i := Real.rpow_le_rpow (by positivity) harg_le ha0
          _ = (Real.exp 2) ^ Pa.a i * Y_X ^ Pa.a i := Real.mul_rpow (Real.exp_pos 2).le hYX_pos.le
          _ ≤ 2 * Y_X ^ Pa.a i := by
              have he_a : (Real.exp 2) ^ Pa.a i ≤ 2 := by
                rw [← Real.exp_mul]
                have hexp1 : Real.exp (2 * Pa.a i) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
                have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
                    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
                  nlinarith [Real.exp_pos (1 / 2 : ℝ)]
                linarith
              exact mul_le_mul_of_nonneg_right he_a (by positivity)
      have hB_le : A_res * (1 + |Real.log (X * Real.exp (-1))|) *
          (max 1 ((4 * Real.pi / (X * Real.exp (-1))) ^ 2)) ^ Pa.a i ≤
          4 * A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by
        have h1 := hlog_shift (-1) (by norm_num)
        calc A_res * (1 + |Real.log (X * Real.exp (-1))|) *
                (max 1 ((4 * Real.pi / (X * Real.exp (-1))) ^ 2)) ^ Pa.a i
            ≤ A_res * (2 * (1 + |Real.log X|)) * (2 * Y_X ^ Pa.a i) := by gcongr
          _ = 4 * A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by ring
      have hXlo_le : X * Real.exp (-1) ≤ 1 := by
        have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith
      have h16 : (1 + X * Real.exp (-1)) ^ 4 ≤ 16 := by
        calc (1 + X * Real.exp (-1)) ^ 4 ≤ (1 + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = 16 := by norm_num
      have hKu : ‖Pa.K i ((X * Real.exp (-1)) * Real.exp (u + 1))‖ ≤ M_K := by
        rcases hlog_lo with ⟨_, hb⟩ | ⟨_, _, _, _, _, _, hb⟩
        · have h1 := hb (u + 1) hv
          have hnn : 0 ≤ A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by positivity
          calc ‖Pa.K i _‖ ≤ _ * (1 + X * Real.exp (-1)) ^ 4 := h1
            _ ≤ (4 * A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i) * 16 :=
                mul_le_mul hB_le h16 (by positivity) (by positivity)
            _ ≤ M_K := by dsimp only [M_K]; linarith
        · have h1 := hb (u + 1) hv; simp only [Nat.cast_zero, zero_add, mul_one] at h1
          have hnn : 0 ≤ A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by positivity
          dsimp only [M_K]; linarith
      dsimp only [g]; rw [← hKi', heq_x]; exact hKu
    · -- `u ∈ (7, 9]` → `v = u - 1 ∈ [-8, 8]`, `X * exp u = (X * exp 1) * exp v`!
      have hv : u - 1 ∈ Set.Icc (-8 : ℝ) 8 := ⟨by linarith, by linarith [hu.2]⟩
      have heq_x : X * Real.exp u = (X * Real.exp 1) * Real.exp (u - 1) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      change R7LogKernel 0 (X * Real.exp 1)
        (A_res * (1 + |Real.log (X * Real.exp 1)|) ^ 1 *
          (max 1 ((4 * Real.pi / (X * Real.exp 1)) ^ 2)) ^ Pa.a i)
        (fun v => Pa.K i ((X * Real.exp 1) * Real.exp v)) at hlog_hi
      rw [pow_one] at hlog_hi
      have harg_le : max 1 ((4 * Real.pi / (X * Real.exp 1)) ^ 2) ≤ Y_X := by
        refine max_le (le_max_left _ _) ((?_ : (4 * Real.pi / (X * Real.exp 1)) ^ 2 ≤ (4 * Real.pi / X) ^ 2).trans (le_max_right _ _))
        have h1 : 4 * Real.pi / (X * Real.exp 1) ≤ 4 * Real.pi / X :=
          div_le_div_of_nonneg_left (by positivity) hX (le_mul_of_one_le_right hX.le (Real.one_le_exp (by norm_num)))
        exact pow_le_pow_left₀ (by positivity) h1 2
      have hB_le : A_res * (1 + |Real.log (X * Real.exp 1)|) *
          (max 1 ((4 * Real.pi / (X * Real.exp 1)) ^ 2)) ^ Pa.a i ≤
          2 * A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by
        have h1 := hlog_shift 1 (by norm_num)
        have h2 : (max 1 ((4 * Real.pi / (X * Real.exp 1)) ^ 2)) ^ Pa.a i ≤ Y_X ^ Pa.a i :=
          Real.rpow_le_rpow (by positivity) harg_le ha0
        calc A_res * (1 + |Real.log (X * Real.exp 1)|) *
                (max 1 ((4 * Real.pi / (X * Real.exp 1)) ^ 2)) ^ Pa.a i
            ≤ A_res * (2 * (1 + |Real.log X|)) * Y_X ^ Pa.a i := by gcongr
          _ = 2 * A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by ring
      have hXhi_le : X * Real.exp 1 ≤ 3 := by nlinarith [Real.exp_one_lt_d9]
      have h256 : (1 + X * Real.exp 1) ^ 4 ≤ 256 := by
        calc (1 + X * Real.exp 1) ^ 4 ≤ (1 + 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = 256 := by norm_num
      have hKu : ‖Pa.K i ((X * Real.exp 1) * Real.exp (u - 1))‖ ≤ M_K := by
        rcases hlog_hi with ⟨_, hb⟩ | ⟨_, _, _, _, _, _, hb⟩
        · have h1 := hb (u - 1) hv
          have hnn : 0 ≤ A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by positivity
          calc ‖Pa.K i _‖ ≤ _ * (1 + X * Real.exp 1) ^ 4 := h1
            _ ≤ (2 * A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i) * 256 :=
                mul_le_mul hB_le h256 (by positivity) (by positivity)
            _ ≤ M_K := by dsimp only [M_K]; linarith
        · have h1 := hb (u - 1) hv; simp only [Nat.cast_zero, zero_add, mul_one] at h1
          have hnn : 0 ≤ A_res * (1 + |Real.log X|) * Y_X ^ Pa.a i := by positivity
          dsimp only [M_K]; linarith
      dsimp only [g]; rw [← hKi', heq_x]; exact hKu
  -- Step 2: Apply `ode_deriv_bounds_le_four` to `g`!
  have hΛ_bd : ‖((2 * Pa.a i : ℝ) : ℂ) ^ 2‖ ≤ 16 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith
  have hg_d4 : ∀ k ≤ 4, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k g u‖ ≤ C_ode * M_K :=
    hode_bd (by simp) hX.le hX1 hΛ_bd hMK_nn (hg_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hg_ode hg_9
  -- Step 3: Leibniz bound on `h := ψ * g` up to order `k ≤ 4`!
  let h : ℝ → ℂ := fun u => ψ u * g u
  have hh_sm : ContDiff ℝ ∞ h := hψ.mul hg_sm
  have hh_supp : Function.support h ⊆ Set.Icc (-8 : ℝ) 8 := fun u hu => by
    apply hsupp; intro h0; exact hu (by dsimp only [h]; rw [h0, zero_mul])
  have hh_d4 : ∀ k ≤ 4, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k h u‖ ≤ 16 * C_ode * M_ψ * B_ψ ^ 4 * M_K := fun k hk u hu => by
    have hmul : iteratedDeriv k h u = ∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) * iteratedDeriv r ψ u * iteratedDeriv (k - r) g u :=
      iteratedDeriv_mul (hψ.contDiffAt.of_le (by simp)) (hg_sm.contDiffAt.of_le (by simp))
    rw [hmul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.range (k + 1), ‖(k.choose r : ℂ) * iteratedDeriv r ψ u * iteratedDeriv (k - r) g u‖
        ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (M_ψ * B_ψ ^ 4) * (C_ode * M_K) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 : ‖iteratedDeriv r ψ u‖ ≤ M_ψ * B_ψ ^ 4 :=
            (hψ_bd r (by omega) u hu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBψ (by omega)) hMψ)
          have h2 : ‖iteratedDeriv (k - r) g u‖ ≤ C_ode * M_K := hg_d4 (k - r) (by omega) u hu
          gcongr
      _ = (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) * (C_ode * M_ψ * B_ψ ^ 4 * M_K) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = (2 : ℝ) ^ k * (C_ode * M_ψ * B_ψ ^ 4 * M_K) := by congr 1; exact_mod_cast Nat.sum_range_choose k
      _ ≤ (2 : ℝ) ^ 4 * (C_ode * M_ψ * B_ψ ^ 4 * M_K) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = 16 * C_ode * M_ψ * B_ψ ^ 4 * M_K := by norm_num; ring
  -- Step 4: Apply `ibp_nonstationary_exp_linear_N4` with `a = -8, b = 8, α = 0, Λ = |lam| * exp (-8), C₀ = exp 16`!
  have hΛ_pos : 0 < |lam| * Real.exp (-8) := mul_pos (by linarith) (Real.exp_pos _)
  have hC₀_ge1 : 1 ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
  have hφ'_lo : ∀ w ∈ Set.Icc (-8 : ℝ) 8, |lam| * Real.exp (-8) ≤ |-(lam * Real.exp w) + 0| := fun w hw => by
    rw [add_zero, abs_neg, abs_mul, abs_of_pos (Real.exp_pos w)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.1) (abs_nonneg lam)
  have hlam_hi : |lam| * Real.exp 8 ≤ Real.exp 16 * (|lam| * Real.exp (-8)) := by
    have : Real.exp 16 * Real.exp (-8) = Real.exp 8 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hibp := ibp_nonstationary_exp_linear_N4 (a := -8) (b := 8) (lam := lam) (α := 0)
    (Λ := |lam| * Real.exp (-8)) (C₀ := Real.exp 16) (M := 16 * C_ode * M_ψ * B_ψ ^ 4 * M_K)
    (by norm_num) le_rfl le_rfl hΛ_pos hC₀_ge1 (by positivity) hh_sm hh_supp hh_d4 hφ'_lo hlam_hi
  have hint_eq : r7SpectralIntegral X φ (Pa.K i) =
      ∫ w in (-8 : ℝ)..(8 : ℝ), h w * Complex.exp (Complex.I * ((-(lam * Real.exp w) + 0 * w : ℝ) : ℂ)) := by
    unfold r7SpectralIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8), MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    dsimp only [φ, h, g]; rw [hKi', zero_mul, add_zero]; ring
  rw [hint_eq]
  refine hibp.trans_eq ?_
  have hratio : Real.exp 16 ^ 3 / (|lam| * Real.exp (-8)) = Real.exp 56 / |lam| := by
    rw [← Real.exp_nat_mul, Real.exp_neg]
    have hmul : Real.exp ((3 : ℕ) * (16 : ℝ)) * Real.exp 8 = Real.exp 56 := by
      rw [← Real.exp_add]; congr 1; norm_num
    field_simp [(Real.exp_pos 8).ne', (show (0 : ℝ) < |lam| by linarith).ne']
    linarith
  rw [hratio, div_pow]
  dsimp only [C_e4, M_K, Y_X]; ring

/-! ### 3. Exact Geometric Prime-Splitting Identity (`geom_prime_split`) -/

private theorem geomTerm_mul_one_eq (r p c' : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) :
    BilateralLocal.geomTerm r p c' ε Φ m n = BilateralLocal.geomTerm r 1 (p * c') ε Φ m n := by
  have h : ∀ q₁ q₂ : ℕ, q₁ = q₂ →
      (if h : r.Coprime q₁ ∧ q₁ ≠ 0 then
        haveI : NeZero q₁ := ⟨h.2⟩
        let q := (q₁ : ℝ) * Real.sqrt r
        Φ (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / q) *
          kloostermanSum q₁ m ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod q₁) * ((ε : ZMod q₁) * n)) / q
      else 0) =
      (if h : r.Coprime q₂ ∧ q₂ ≠ 0 then
        haveI : NeZero q₂ := ⟨h.2⟩
        let q := (q₂ : ℝ) * Real.sqrt r
        Φ (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / q) *
          kloostermanSum q₂ m ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod q₂) * ((ε : ZMod q₂) * n)) / q
      else 0) := fun q₁ q₂ hq => by subst hq; rfl
  exact h (p * c') (1 * (p * c')) (one_mul _).symm

/-- Exact geometric prime-splitting identity on `BilateralLocal.geom`:
for any prime `p` coprime to `r`,
`geom r 1 ε Φ m n = √p * geom (p * r) 1 ε Φ (p * m) n + geom r p ε Φ m n`! -/
theorem geom_prime_split {r p m n : ℕ} {ε : ℤ} {X : ℝ} {φ : ℝ → ℂ}
    (hp : Nat.Prime p) (_hcop : r.Coprime p) (hr : 0 < r) (hm : 0 < m) (hn : 0 < n)
    (hX : 0 < X) (hsupp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8) :
    let Φ : ℝ → ℂ := fun w => φ (Real.log (w / X))
    BilateralLocal.geom r 1 ε Φ m n =
      (Real.sqrt (p : ℝ) : ℂ) * BilateralLocal.geom (p * r) 1 ε Φ (p * m) n +
      BilateralLocal.geom r p ε Φ m n := by
  intro Φ
  have hp_pos : 0 < p := hp.pos
  -- Step 1: Finite support cutoff `C_max` for `c` in all three `geom` sums!
  set C_max : ℕ := ⌈4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8))⌉₊ + 1
  have hΦ_zero : ∀ w : ℝ, 0 < w → w < X * Real.exp (-8) → Φ w = 0 := fun w hw hlt => by
    dsimp only [Φ]
    by_contra hne
    have hmem := hsupp hne
    have hlog_lt : Real.log (w / X) < -8 := by
      rw [Real.log_lt_iff_lt_exp (div_pos hw hX), div_lt_iff₀ hX]; linarith
    linarith [hmem.1]
  have hvan1 : ∀ c : ℕ, C_max < c → BilateralLocal.geomTerm r 1 c ε Φ m n = 0 := fun c hc => by
    unfold BilateralLocal.geomTerm
    split_ifs with h
    · dsimp only
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1c_pos : (0 : ℝ) < ((1 * c : ℕ) : ℝ) := by rw [one_mul]; exact hc_pos
      have hr_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
      have hq_ge : (c : ℝ) ≤ ((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ) := by
        rw [one_mul]; exact le_mul_of_one_le_right hc_pos.le hr_ge1
      have harg_pos : 0 < 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
        positivity
      have hc_gt : 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8)) < (c : ℝ) := by
        have h1 : 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8)) ≤ (⌈4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8))⌉₊ : ℝ) :=
          Nat.le_ceil _
        have h2 : (⌈4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8))⌉₊ : ℝ) < (c : ℝ) := by
          exact_mod_cast (show ⌈4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8))⌉₊ < c by dsimp only [C_max] at hc; omega)
        linarith
      have harg_lt : 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)) < X * Real.exp (-8) := by
        rw [div_lt_iff₀ (by linarith)]
        have h2 := (div_lt_iff₀ (mul_pos hX (Real.exp_pos (-8)))).mp hc_gt
        nlinarith [mul_pos hX (Real.exp_pos (-8))]
      rw [hΦ_zero _ harg_pos harg_lt, zero_mul, zero_div]
    · rfl
  have hvan2 : ∀ c : ℕ, C_max < c → BilateralLocal.geomTerm (p * r) 1 c ε Φ (p * m) n = 0 := fun c hc => by
    unfold BilateralLocal.geomTerm
    split_ifs with h
    · dsimp only
      have harg_eq : 4 * Real.pi * Real.sqrt (((p * m : ℕ) : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt ((p * r : ℕ) : ℝ)) =
          4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)) := by
        push_cast
        rw [mul_assoc (p : ℝ), Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_mul (Nat.cast_nonneg p)]
        have hp_sq : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)).ne'
        field_simp [hp_sq]
      rw [harg_eq]
      have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1c_pos : (0 : ℝ) < ((1 * c : ℕ) : ℝ) := by rw [one_mul]; exact hc_pos
      have hr_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
      have hq_ge : (c : ℝ) ≤ ((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ) := by
        rw [one_mul]; exact le_mul_of_one_le_right hc_pos.le hr_ge1
      have harg_pos : 0 < 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
        positivity
      have hc_gt : 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8)) < (c : ℝ) := by
        have h1 : 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8)) ≤ (⌈4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8))⌉₊ : ℝ) :=
          Nat.le_ceil _
        have h2 : (⌈4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8))⌉₊ : ℝ) < (c : ℝ) := by
          exact_mod_cast (show ⌈4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (X * Real.exp (-8))⌉₊ < c by dsimp only [C_max] at hc; omega)
        linarith
      have harg_lt : 4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)) < X * Real.exp (-8) := by
        rw [div_lt_iff₀ (by linarith)]
        have h2 := (div_lt_iff₀ (mul_pos hX (Real.exp_pos (-8)))).mp hc_gt
        nlinarith [mul_pos hX (Real.exp_pos (-8))]
      rw [hΦ_zero _ harg_pos harg_lt, zero_mul, zero_div]
    · rfl
  have hvan3 : ∀ c' : ℕ, C_max < c' → BilateralLocal.geomTerm r p c' ε Φ m n = 0 := fun c' hc' => by
    rw [geomTerm_mul_one_eq]
    exact hvan1 (p * c') (lt_of_lt_of_le hc' (Nat.le_mul_of_pos_left c' hp_pos))
  -- Step 2: Termwise identities for `p ∣ c` and `¬ p ∣ c`!
  have hterm_cop : ∀ c : ℕ, ¬ p ∣ c →
      BilateralLocal.geomTerm r 1 c ε Φ m n =
        (Real.sqrt (p : ℝ) : ℂ) * BilateralLocal.geomTerm (p * r) 1 c ε Φ (p * m) n := fun c hndvd => by
    have hpc : p.Coprime c := hp.coprime_iff_not_dvd.mpr hndvd
    unfold BilateralLocal.geomTerm
    have hiff : (r.Coprime (1 * c) ∧ 1 * c ≠ 0) ↔ ((p * r).Coprime (1 * c) ∧ 1 * c ≠ 0) := by
      simp only [one_mul]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hpc.mul_left h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.coprime_dvd_left (dvd_mul_left r p), h2⟩⟩
    by_cases h1 : r.Coprime (1 * c) ∧ 1 * c ≠ 0
    · have h2 : (p * r).Coprime (1 * c) ∧ 1 * c ≠ 0 := hiff.mp h1
      rw [dite_eq_left h1, dite_eq_left h2]
      dsimp only
      have : NeZero (1 * c) := ⟨h1.2⟩
      have harg_eq : 4 * Real.pi * Real.sqrt (((p * m : ℕ) : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt ((p * r : ℕ) : ℝ)) =
          4 * Real.pi * Real.sqrt ((m : ℝ) * (n : ℝ)) / (((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ)) := by
        push_cast
        rw [mul_assoc (p : ℝ), Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_mul (Nat.cast_nonneg p)]
        have hp_sq : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)).ne'
        field_simp [hp_sq]
      have hkl_eq : kloostermanSum (1 * c) (p * m : ℕ)
          ((↑(ZMod.unitOfCoprime (p * r) h2.1)⁻¹ : ZMod (1 * c)) * ((ε : ZMod (1 * c)) * n)) =
          kloostermanSum (1 * c) m ((↑(ZMod.unitOfCoprime r h1.1)⁻¹ : ZMod (1 * c)) * ((ε : ZMod (1 * c)) * n)) := by
        have hpc1 : p.Coprime (1 * c) := by simpa only [one_mul] using hpc
        let up : (ZMod (1 * c))ˣ := ZMod.unitOfCoprime p hpc1
        have hpm : ((p * m : ℕ) : ZMod (1 * c)) = (up : ZMod (1 * c)) * (m : ZMod (1 * c)) := by
          rw [Nat.cast_mul]; simp only [up, ZMod.coe_unitOfCoprime]
        rw [hpm, ← kloostermanSum_transfer_unit]
        congr 1
        have hu_mul : ZMod.unitOfCoprime (p * r) h2.1 = up * ZMod.unitOfCoprime r h1.1 := by
          ext; simp only [up, Units.val_mul, ZMod.coe_unitOfCoprime, Nat.cast_mul]
        have hup_inv : (up : ZMod (1 * c)) * (↑up⁻¹ : ZMod (1 * c)) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hu_mul, mul_inv_rev, Units.val_mul]
        calc (up : ZMod (1 * c)) * (((↑(ZMod.unitOfCoprime r h1.1)⁻¹ : ZMod (1 * c)) * (↑up⁻¹ : ZMod (1 * c))) * ((ε : ZMod (1 * c)) * n))
            = ((up : ZMod (1 * c)) * (↑up⁻¹ : ZMod (1 * c))) * ((↑(ZMod.unitOfCoprime r h1.1)⁻¹ : ZMod (1 * c)) * ((ε : ZMod (1 * c)) * n)) := by ring
          _ = 1 * ((↑(ZMod.unitOfCoprime r h1.1)⁻¹ : ZMod (1 * c)) * ((ε : ZMod (1 * c)) * n)) := by rw [hup_inv]
          _ = (↑(ZMod.unitOfCoprime r h1.1)⁻¹ : ZMod (1 * c)) * ((ε : ZMod (1 * c)) * n) := one_mul _
      rw [harg_eq, hkl_eq]
      have hq_eq : ((((1 * c : ℕ) : ℝ) * Real.sqrt ((p * r : ℕ) : ℝ) : ℝ) : ℂ) =
          (Real.sqrt (p : ℝ) : ℂ) * ((((1 * c : ℕ) : ℝ) * Real.sqrt (r : ℝ) : ℝ) : ℂ) := by
        rw [Nat.cast_mul p r, Real.sqrt_mul (Nat.cast_nonneg p)]; push_cast; ring
      rw [hq_eq]
      have hp_C : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)).ne'
      field_simp [hp_C]
    · have h2 : ¬ ((p * r).Coprime (1 * c) ∧ 1 * c ≠ 0) := fun h => h1 (hiff.mpr h)
      rw [dite_eq_right h1, dite_eq_right h2, mul_zero]
  have hterm_dvd : ∀ c : ℕ, p ∣ c → BilateralLocal.geomTerm (p * r) 1 c ε Φ (p * m) n = 0 := fun c hdvd => by
    unfold BilateralLocal.geomTerm
    refine dite_eq_right fun h => ?_
    have h1 : (p * r).Coprime c := by simpa only [one_mul] using h.1
    have h2 : p ∣ Nat.gcd (p * r) c := Nat.dvd_gcd (dvd_mul_right p r) hdvd
    rw [h1.gcd_eq_one] at h2
    exact hp.not_dvd_one h2
  -- Step 3: Reduce all three `geom` `tsum`s to `Finset.range (C_max + 1)` and split by `p ∣ c`!
  unfold BilateralLocal.geom
  rw [tsum_eq_sum (s := Finset.range (C_max + 1)) (fun c hc => hvan1 c (by rw [Finset.mem_range] at hc; omega)),
    tsum_eq_sum (s := Finset.range (C_max + 1)) (fun c hc => hvan2 c (by rw [Finset.mem_range] at hc; omega)),
    tsum_eq_sum (s := Finset.range (C_max + 1)) (fun c hc => hvan3 c (by rw [Finset.mem_range] at hc; omega))]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (C_max + 1)) (fun c => p ∣ c)]
  rw [add_comm]
  congr 1
  · -- Non-multiples of `p`:
    rw [Finset.mul_sum]
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not (Finset.range (C_max + 1)) (fun c => p ∣ c)
      (fun c => (Real.sqrt (p : ℝ) : ℂ) * BilateralLocal.geomTerm (p * r) 1 c ε Φ (p * m) n)).symm
    rw [hsplit2]
    have hzero : ∑ c ∈ (Finset.range (C_max + 1)).filter (fun c => p ∣ c),
        (Real.sqrt (p : ℝ) : ℂ) * BilateralLocal.geomTerm (p * r) 1 c ε Φ (p * m) n = 0 :=
      Finset.sum_eq_zero fun c hc => by rw [hterm_dvd c (Finset.mem_filter.mp hc).2, mul_zero]
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun c hc => hterm_cop c (Finset.mem_filter.mp hc).2
  · -- Multiples of `p`: reindex `c = p * c'`!
    have hbij : (Finset.range (C_max + 1)).filter (fun c => p ∣ c) =
        ((Finset.range (C_max + 1)).filter (fun c' => p * c' < C_max + 1)).image (fun c' => p * c') := by
      ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hc, k, rfl⟩
        refine ⟨k, ⟨?_, hc⟩, rfl⟩
        have : k ≤ p * k := Nat.le_mul_of_pos_left k hp_pos
        omega
      · rintro ⟨k, ⟨_, hpk⟩, rfl⟩
        exact ⟨hpk, dvd_mul_right p k⟩
    rw [hbij, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
    have hsub : (Finset.range (C_max + 1)).filter (fun c' => p * c' < C_max + 1) ⊆ Finset.range (C_max + 1) :=
      Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun c' _ => (geomTerm_mul_one_eq r p c' ε Φ m n).symm
    · intro c' hc' hnot
      have hge : C_max + 1 ≤ p * c' := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨hc', hlt⟩)
      rw [geomTerm_mul_one_eq]
      exact hvan1 (p * c') (by omega)

/-! ### 4. Elementary Dyadic Prime-Count & Coprime Prime-Count Lower Bounds -/

/-- For every `P ≥ 256`, there exists a dyadic scale `P₀` with `2 ≤ P₀`, `P / (4 log(2P)) ≤ P₀ ≤ 2 P`,
and `#(primes in [P₀, 2 P₀]) ≥ P / (6 (log(2P))^2)` (via `Chebyshev.pi_ge_of_four_le` + pigeonhole). -/
theorem exists_dyadic_prime_set {P : ℕ} (hP : 256 ≤ P) :
    ∃ P₀ : ℕ, 2 ≤ P₀ ∧
      (P : ℝ) / (4 * Real.log (2 * (P : ℝ))) ≤ (P₀ : ℝ) ∧ P₀ ≤ 2 * P ∧
      (P : ℝ) / (6 * (Real.log (2 * (P : ℝ))) ^ 2) ≤
        (((Finset.Icc P₀ (2 * P₀)).filter Nat.Prime).card : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have h2P_ge : (512 : ℝ) ≤ 2 * (P : ℝ) := by
    have : (256 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h1
    linarith
  have hlog2P_ge1 : (1 : ℝ) ≤ Real.log (2 * (P : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (P : ℝ)) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2P_pos : 0 < Real.log (2 * (P : ℝ)) := by linarith
  have hpi : (P : ℝ) / Real.log (2 * (P : ℝ)) ≤ (Nat.primeCounting (2 * P) : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le (n := 2 * P) (by omega)
    push_cast at hcheb
    refine (?_ : (P : ℝ) / Real.log (2 * (P : ℝ)) ≤ 2 * (P : ℝ) * Real.log 2 / Real.log (2 * (P : ℝ))).trans hcheb
    refine div_le_div_of_nonneg_right ?_ hlog2P_pos.le
    nlinarith
  -- Let `L := ⌊P / (2 log(2P))⌋₊`, verify `2 ≤ L`!
  set L : ℕ := ⌊(P : ℝ) / (2 * Real.log (2 * (P : ℝ)))⌋₊
  have hL_ge2 : 2 ≤ L := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have hlog_sq : Real.log (2 * (P : ℝ)) ≤ 2 * Real.sqrt (2 * (P : ℝ)) := by
      have h1 : Real.log (2 * (P : ℝ)) = 2 * Real.log (Real.sqrt (2 * (P : ℝ))) := by
        rw [Real.log_sqrt (by linarith)]; ring
      rw [h1]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < 2 * (P : ℝ)))]
    have hsq_le : Real.sqrt (2 * (P : ℝ)) ≤ (P : ℝ) / 11 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hP256 : (256 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      nlinarith
    push_cast; nlinarith
  have hL_le : (L : ℝ) ≤ (P : ℝ) / (2 * Real.log (2 * (P : ℝ))) := Nat.floor_le (by positivity)
  have hL1_ge : (P : ℝ) / (2 * Real.log (2 * (P : ℝ))) ≤ ((L + 1 : ℕ) : ℝ) := by
    have := (Nat.lt_floor_add_one ((P : ℝ) / (2 * Real.log (2 * (P : ℝ))))).le
    simpa only [Nat.cast_add, Nat.cast_one] using this
  -- Count primes in `S := (Icc (L + 1) (2 * P)).filter Nat.Prime`!
  set S : Finset ℕ := (Finset.Icc (L + 1) (2 * P)).filter Nat.Prime
  have hS_card : (P : ℝ) / (2 * Real.log (2 * (P : ℝ))) ≤ (S.card : ℝ) := by
    have htot : (Nat.primesLE (2 * P)).card = Nat.primeCounting (2 * P) := Nat.primesLE_card_eq_primeCounting (2 * P)
    have hsub : Nat.primesLE (2 * P) ⊆ Finset.Icc 1 L ∪ S := by
      intro q hq
      rw [Nat.primesLE, Nat.mem_primesBelow] at hq
      rcases le_or_gt q L with hle | hgt
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hq.2.one_lt.le, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq.2⟩)
    have hcard_le : Nat.primeCounting (2 * P) ≤ L + S.card := by
      rw [← htot]
      calc (Nat.primesLE (2 * P)).card ≤ (Finset.Icc 1 L ∪ S).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 L).card + S.card := Finset.card_union_le _ _
        _ = L + S.card := by rw [Nat.card_Icc]; omega
    have hcard_R : (Nat.primeCounting (2 * P) : ℝ) ≤ (L : ℝ) + (S.card : ℝ) := by exact_mod_cast hcard_le
    have hhalf : (P : ℝ) / Real.log (2 * (P : ℝ)) - (P : ℝ) / (2 * Real.log (2 * (P : ℝ))) =
        (P : ℝ) / (2 * Real.log (2 * (P : ℝ))) := by ring
    linarith
  -- Partition `S` by `k = Nat.log 2 q ∈ Kset := Icc (Nat.log 2 (L + 1)) (Nat.log 2 (2 * P))`!
  set Kset : Finset ℕ := Finset.Icc (Nat.log 2 (L + 1)) (Nat.log 2 (2 * P))
  have hK_ne : Kset.Nonempty := by
    have hL1_le : L + 1 ≤ 2 * P := by
      have : (L : ℝ) < (P : ℝ) := hL_le.trans_lt (by
        rw [div_lt_iff₀ (by positivity)]; nlinarith)
      have hLn : L < P := by exact_mod_cast this
      omega
    exact ⟨Nat.log 2 (L + 1), Finset.mem_Icc.mpr ⟨le_rfl, Nat.log_mono_right hL1_le⟩⟩
  have hK_card : (Kset.card : ℝ) ≤ 3 * Real.log (2 * (P : ℝ)) := by
    have hlog_bd : (Nat.log 2 (2 * P) : ℝ) ≤ 2 * Real.log (2 * (P : ℝ)) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 (2 * P)) ≤ 2 * (P : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * P ≠ 0)
      have h2 : (Nat.log 2 (2 * P) : ℝ) * Real.log 2 ≤ Real.log (2 * (P : ℝ)) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      nlinarith
    have hc : Kset.card ≤ Nat.log 2 (2 * P) + 1 := by
      dsimp only [Kset]; rw [Nat.card_Icc]; omega
    have hcR : (Kset.card : ℝ) ≤ (Nat.log 2 (2 * P) : ℝ) + 1 := by exact_mod_cast hc
    linarith
  let shell (k : ℕ) : Finset ℕ := S.filter (fun q => Nat.log 2 q = k)
  have hcover : S ⊆ Kset.biUnion shell := fun q hq => by
    have hqI := (Finset.mem_filter.mp hq).1
    have hq_lo := (Finset.mem_Icc.mp hqI).1
    have hq_hi := (Finset.mem_Icc.mp hqI).2
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 q,
      Finset.mem_Icc.mpr ⟨Nat.log_mono_right hq_lo, Nat.log_mono_right hq_hi⟩,
      Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  obtain ⟨k_max, hk_mem, hk_max⟩ := Finset.exists_max_image Kset (fun k => (shell k).card) hK_ne
  have hsum_le : S.card ≤ Kset.card * (shell k_max).card := by
    calc S.card ≤ (Kset.biUnion shell).card := Finset.card_le_card hcover
      _ ≤ ∑ k ∈ Kset, (shell k).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Kset, (shell k_max).card := Finset.sum_le_sum fun k hk => hk_max k hk
      _ = Kset.card * (shell k_max).card := by rw [Finset.sum_const, smul_eq_mul]
  have hshell_card : (P : ℝ) / (6 * (Real.log (2 * (P : ℝ))) ^ 2) ≤ ((shell k_max).card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (Kset.card : ℝ) * ((shell k_max).card : ℝ) := by exact_mod_cast hsum_le
    have h2 : (Kset.card : ℝ) * ((shell k_max).card : ℝ) ≤ (3 * Real.log (2 * (P : ℝ))) * ((shell k_max).card : ℝ) :=
      mul_le_mul_of_nonneg_right hK_card (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (2 * (P : ℝ)))).mp hS_card
    have h4 : (S.card : ℝ) * (2 * Real.log (2 * (P : ℝ))) ≤
        ((shell k_max).card : ℝ) * (6 * Real.log (2 * (P : ℝ)) ^ 2) := by
      have : (3 * Real.log (2 * (P : ℝ))) * ((shell k_max).card : ℝ) * (2 * Real.log (2 * (P : ℝ))) =
          ((shell k_max).card : ℝ) * (6 * Real.log (2 * (P : ℝ)) ^ 2) := by ring
      nlinarith
    linarith
  -- Choose `P₀ := 2 ^ k_max`!
  refine ⟨2 ^ k_max, ?_, ?_, ?_, ?_⟩
  · have hk1 : 1 ≤ k_max := by
      have h1 : 1 ≤ Nat.log 2 (L + 1) := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
      exact h1.trans (Finset.mem_Icc.mp hk_mem).1
    exact (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by norm_num) hk1)
  · have hlt : L + 1 < 2 ^ (Nat.log 2 (L + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L + 1)
    have hpow : 2 ^ (Nat.log 2 (L + 1) + 1) ≤ 2 * 2 ^ k_max := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hk_mem).1)
    have hcast : ((L + 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ k_max : ℕ) : ℝ) := by exact_mod_cast (hlt.le.trans hpow)
    have hdiv : (P : ℝ) / (4 * Real.log (2 * (P : ℝ))) = ((P : ℝ) / (2 * Real.log (2 * (P : ℝ)))) / 2 := by ring
    rw [hdiv]; linarith
  · exact (Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hk_mem).2).trans
      (Nat.pow_log_le_self 2 (by omega : 2 * P ≠ 0))
  · refine hshell_card.trans ?_
    exact_mod_cast Finset.card_le_card (show shell k_max ⊆ (Finset.Icc (2 ^ k_max) (2 * 2 ^ k_max)).filter Nat.Prime from
      fun q hq => by
        obtain ⟨hqS, hk⟩ := Finset.mem_filter.mp hq
        have hqp : Nat.Prime q := (Finset.mem_filter.mp hqS).2
        have hlo : 2 ^ k_max ≤ q := by rw [← hk]; exact Nat.pow_log_le_self 2 hqp.ne_zero
        have hhi : q ≤ 2 * 2 ^ k_max := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
          rw [hk, pow_succ'] at this; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hqp⟩)

/-- Losing at most `Nat.log 2 M` primes when filtering a prime set by `M.Coprime p`. -/
theorem card_primes_coprime_ge {M P₀ : ℕ} (hM : 0 < M) :
    (((Finset.Icc P₀ (2 * P₀)).filter Nat.Prime).card : ℝ) - (Nat.log 2 M : ℝ) ≤
      (((Finset.Icc P₀ (2 * P₀)).filter (fun p => Nat.Prime p ∧ M.Coprime p)).card : ℝ) := by
  set Pr := (Finset.Icc P₀ (2 * P₀)).filter Nat.Prime
  set PrC := (Finset.Icc P₀ (2 * P₀)).filter (fun p => Nat.Prime p ∧ M.Coprime p)
  have hsub : Pr ⊆ PrC ∪ M.primeFactors := fun p hp => by
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    by_cases hc : M.Coprime p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpI, hpp, hc⟩)
    · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp, ?_, hM.ne'⟩)
      exact not_not.mp ((hpp.coprime_iff_not_dvd.not.mp fun h => hc h.symm))
  have hpf_le : M.primeFactors.card ≤ Nat.log 2 M := by
    have h2 : 2 ^ M.primeFactors.card ≤ M := by
      calc 2 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ M.primeFactors, p := Finset.prod_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ M := Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
    exact (Nat.le_log_iff_pow_le (by norm_num) hM.ne').mpr h2
  have hcard : Pr.card ≤ PrC.card + Nat.log 2 M := by
    calc Pr.card ≤ (PrC ∪ M.primeFactors).card := Finset.card_le_card hsub
      _ ≤ PrC.card + M.primeFactors.card := Finset.card_union_le _ _
      _ ≤ PrC.card + Nat.log 2 M := Nat.add_le_add_left hpf_le _
  have hcardR : (Pr.card : ℝ) ≤ (PrC.card : ℝ) + (Nat.log 2 M : ℝ) := by exact_mod_cast hcard
  linarith

end Bfi47Scs
